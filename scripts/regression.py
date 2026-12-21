"""Run all suites manually, or only Go tests for Git's pre-push hook."""

import argparse
import os
from pathlib import Path
import subprocess
import sys


def git(*args):
    return subprocess.check_output(["git", *args], text=True).rstrip("\n")


def check_checkout(head):
    if git("rev-parse", "HEAD") != head:
        sys.exit("HEAD changed during regression checks. Retry the push.")
    dirty = git("status", "--porcelain", "--untracked-files=normal", "--ignore-submodules=none")
    if dirty:
        sys.exit("Regression checks need a clean checkout. Commit or stash changes first:\n" + dirty)


def push_changes(head):
    """Require the checked-out revision for every non-deletion update."""
    updates = False
    for line in sys.stdin:
        _, new, ref, _ = line.split()
        if not new.strip("0"):  # deletion
            continue
        updates = True
        if git("rev-parse", new + "^{commit}") != head:
            sys.exit(f"Cannot check {ref} against this checkout. Push from its own worktree.")
    if not updates:
        sys.exit(0)


def run(*args, cwd="."):
    print(f"[{cwd}] {' '.join(args)}", flush=True)
    # Lake runs Git in dependency clones. An inherited absolute GIT_DIR
    # would redirect their Git operations to the repository being pushed.
    env = os.environ.copy()
    for name in git("rev-parse", "--local-env-vars").splitlines():
        env.pop(name, None)
    result = subprocess.run(args, cwd=cwd, stdin=subprocess.DEVNULL, env=env)
    if result.returncode:
        sys.exit(f"Regression failed in {cwd}: {' '.join(args)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pre-push", action="store_true")
    args = parser.parse_args()
    head = git("rev-parse", "HEAD")
    if args.pre_push:
        push_changes(head)
        check_checkout(head)
        run("go", "test", "-short", "./...")
        check_checkout(head)
        return

    if not git("submodule", "status", "foundation/three-body-lean").startswith(" "):
        sys.exit("Run git submodule update --init foundation/three-body-lean before checking.")
    if not any(Path(".lake").glob("lean-pool-*/LeanPool/FixedSunPlanetaryKAM")):
        sys.exit("Run sh kam/fetch.sh before checking the spatial KAM proof.")

    # Hold one lock across the entire run, including Lean-backed Go tests.
    # Standalone audit commands acquire the same lock at their CLI boundary.
    import audit_lean
    from lean_workspace import audit_lock

    with audit_lock():
        run("go", "test", "./...")
        run(sys.executable, "scripts/label_rank.py")
        audit_lean.main(["--claims", "main"])
        root = Path.cwd()
        try:
            os.chdir("foundation")
            audit_lean.main(["--claims", "foundation"])
        finally:
            os.chdir(root)
        audit_lean.main(["--lakefile", "lakefile.kam.toml", "--root", "kam", "--claims", "kam"])
    print(f"Regression checks passed for {head[:12]}.")


if __name__ == "__main__":
    main()

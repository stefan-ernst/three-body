"""Run from the repository root. Git supplies ref updates on stdin to --pre-push."""

import argparse
import os
from pathlib import Path
import re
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
    """Check one source tree per push. An unknown remote base needs every suite."""
    changed = set()
    full = False
    updates = False
    for line in sys.stdin:
        _, new, ref, old = line.split()
        if not new.strip("0"):  # deletion
            continue
        updates = True
        if git("rev-parse", new + "^{commit}") != head:
            sys.exit(f"Cannot check {ref} against this checkout. Push from its own worktree.")
        if not old.strip("0") or subprocess.run(
            ["git", "cat-file", "-e", old + "^{tree}"], stderr=subprocess.DEVNULL
        ).returncode:
            full = True
        else:
            changed.update(git("diff", "--no-renames", "--name-only", "-z", old, head).split("\0"))
    if not updates:
        sys.exit(0)
    return None if full else changed


def local_imports(roots):
    """Follow the local ThreeBody imports used by the two extra Lake builds."""
    pending = list(roots)
    seen = set()
    while pending:
        path = pending.pop()
        if path in seen:
            continue
        seen.add(path)
        for name in re.findall(r"\bimport\s+(ThreeBody(?:\.\w+)*)", Path(path).read_text()):
            pending.append(name.replace(".", "/") + ".lean")
    return seen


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
    changes = push_changes(head) if args.pre_push else None
    if args.pre_push:
        check_checkout(head)

    shared = {"ThreeBody.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json"}
    full = changes is None or bool(changes & shared) or any(
        p.startswith(("scripts/", ".githooks/")) for p in changes
    )
    foundation = full or any(p.startswith("foundation/") for p in changes) or bool(
        changes & local_imports(["CheckBlock.lean", "ThreeBody/BlockReplay.lean",
                                 "ThreeBody/EndpointSwitch.lean"])
    )
    kam = full or any(p.startswith(("kam/", "lakefile.kam.toml")) for p in changes) or bool(
        changes & local_imports(str(p) for p in Path("kam").rglob("*.lean"))
    )
    if foundation and not git("submodule", "status", "foundation/three-body-lean").startswith(" "):
        sys.exit("Run git submodule update --init foundation/three-body-lean before checking.")
    if kam and not any(Path(".lake").glob("lean-pool-*/LeanPool/FixedSunPlanetaryKAM")):
        sys.exit("Run sh kam/fetch.sh before checking the spatial KAM proof.")

    run("go", "test", "./...")
    run(sys.executable, "scripts/audit_lean.py", "--claims", "main")
    if foundation:
        run(sys.executable, "../scripts/audit_lean.py", "--claims", "foundation", cwd="foundation")
    if kam:
        run(sys.executable, "scripts/audit_lean.py", "--lakefile", "lakefile.kam.toml",
            "--root", "kam", "--claims", "kam")
    if args.pre_push:
        check_checkout(head)
    print(f"Regression checks passed for {head[:12]}.")


if __name__ == "__main__":
    main()

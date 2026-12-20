"""Clone-wide resources for manual Lean verification."""

from contextlib import contextmanager
import fcntl
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile


def git(*args, cwd="."):
    return subprocess.check_output(["git", *args], cwd=cwd, text=True).strip()


def common_dir():
    return Path(git("rev-parse", "--git-common-dir")).resolve()


@contextmanager
def audit_lock():
    # Use the common directory, not the per-worktree Git directory. The OS
    # releases the lock on exit, including a failed or interrupted audit.
    with (common_dir() / "lean-audit.lock").open("a") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            print("Waiting for another Lean check in this clone...", flush=True)
            fcntl.flock(lock, fcntl.LOCK_EX)
        yield


def pinned_packages():
    manifest = json.loads(Path("lake-manifest.json").read_text())
    # The foundation has its own path dependency and inherits the same
    # external packages. Never override a path dependency or project output.
    packages = sorted((p for p in manifest["packages"] if p["type"] == "git"),
                      key=lambda p: p["name"])
    pins = [{k: v for k, v in p.items() if k != "inherited"} for p in packages]
    toolchain = Path("lean-toolchain").read_text().strip() + "\n"
    key = json.dumps([toolchain, pins], sort_keys=True)
    dest = common_dir() / "lean-packages" / hashlib.sha256(key.encode()).hexdigest()
    return dest, packages


def verify_packages(root, packages):
    for p in packages:
        path = root / p["name"]
        if (not (path / ".git").is_dir() or path.is_symlink() or p.get("subDir")
                or git("rev-parse", "HEAD", cwd=path) != p["rev"]
                or git("status", "--porcelain", cwd=path)):
            raise SystemExit(f"Expected a clean standalone checkout of {p['rev']} at {path}")


def seed_packages():
    """Publish a private snapshot, never a link to a mutable worktree."""
    dest, packages = pinned_packages()
    if not dest.exists():
        source = Path(".lake/packages")
        verify_packages(source, packages)
        dest.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
            # Copy-on-write where supported; hard links would let a later
            # lake update or cache refresh modify another checkout's files.
            copy = ["cp", "-cR"] if sys.platform == "darwin" else ["cp", "-a", "--reflink=auto"]
            for p in packages:
                subprocess.run([*copy, source / p["name"], tmp], check=True)
            verify_packages(Path(tmp), packages)
            Path(tmp).rename(dest)
    else:
        verify_packages(dest, packages)
    print(f"Shared Lean dependencies: {dest}")


def package_args():
    dest, packages = pinned_packages()
    if not dest.exists():
        return []
    verify_packages(dest, packages)
    overrides = [{"type": "path", "dir": str(dest / p["name"]),
                  "name": p["name"], "scope": p["scope"], "inherited": p["inherited"],
                  "configFile": p["configFile"], "manifestFile": p["manifestFile"]}
                 for p in packages]
    path = Path(".lake/audit/packages.json")
    path.write_text(json.dumps({"version": "1.3.0", "packages": overrides}))
    return ["--packages", str(path)]


if __name__ == "__main__":
    with audit_lock():
        seed_packages()

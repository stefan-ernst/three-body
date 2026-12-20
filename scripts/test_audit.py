"""Exercise real Lake traces on a small, Mathlib-free package."""

import fcntl
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

import lean_workspace


class AuditTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = root = Path(tmp.name)
        scripts = Path(__file__).resolve().parent
        subprocess.run(["git", "init", "-q"], cwd=root, check=True)
        shutil.copy(scripts.parent / "lean-toolchain", root)
        (root / "scripts/contracts").mkdir(parents=True)
        for name in ["audit_lean.py", "lean_workspace.py", "Review.lean"]:
            shutil.copy(scripts / name, root / "scripts")
        (root / "lakefile.toml").write_text(
            'name = "sample"\ndefaultTargets = ["ThreeBody"]\n'
            '[[lean_lib]]\nname = "ThreeBody"\n[[lean_lib]]\nname = "Outside"\n')
        subprocess.run(["lake", "update"], cwd=root, check=True)
        (root / "Outside").mkdir()
        (root / "Outside/Input.lean").write_text("module\npublic axiom outside : True\n")
        (root / "ThreeBody.lean").write_text(
            "module\nimport Outside.Input\npublic def answer : Nat := 42\n"
            "private theorem hidden : True := trivial\n")
        (root / "Play.lean").write_text("import ThreeBody\n#check answer\n")
        (root / "scripts/contracts/Newton.lean").write_text(
            "import ThreeBody\nexample : answer = 42 := rfl\n")
        (root / "scripts/contracts/Ordinary.lean").write_text("example : True := trivial\n")

    def audit(self, *args, failure=None):
        result = subprocess.run([sys.executable, "scripts/audit_lean.py", "--claims", "core", *args],
                                cwd=self.root, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        if failure:
            self.assertNotEqual(result.returncode, 0, result.stdout)
            self.assertIn(failure, result.stdout)
        else:
            self.assertEqual(result.returncode, 0, result.stdout)

    def test_invalidation(self):
        self.audit()
        lib = self.root / ".lake/build/lib/lean"
        targets = ["Play", "Newton", "Ordinary", "ProofAuditClaimsCore", "ProofAuditProject"]
        times = {n: (lib / f"{n}.olean").stat().st_mtime_ns for n in targets}
        self.audit()
        for n in targets:
            self.assertEqual((lib / f"{n}.olean").stat().st_mtime_ns, times[n])

        proof = self.root / "ThreeBody.lean"
        text = proof.read_text()
        proof.write_text(text.replace("42", "43"))
        self.audit("--contracts-only", failure="Newton.lean")
        self.assertEqual((lib / "Ordinary.olean").stat().st_mtime_ns, times["Ordinary"])
        proof.write_text(text)
        self.audit("--review", "review.jsonl")
        inventory = [json.loads(line) for line in (self.root / "review.jsonl").read_text().splitlines()]
        self.assertTrue(any("hidden" in row["name"] for row in inventory))

        # The public interface is identical, but the private proof now uses
        # a disallowed dependency from outside the scanned source tree.
        proof.write_text(text.replace(":= trivial", ":= outside"))
        self.audit(failure="unexpected axioms")
        proof.write_text(text)
        (self.root / "scripts/contracts/Ordinary.lean").write_text(
            'import Lean\nopen Lean\nrun_cmd logWarning "contract warning"\n')
        self.audit("--contracts-only", failure="contract warning")

    def test_linked_worktree(self):
        # A second worktree must see the same lock and pinned snapshot,
        # but never the first tree's own build products or changed pins.
        root = self.root

        def git(*args, cwd=root):
            return lean_workspace.git("-c", "user.name=Test", "-c", "user.email=t@example.org",
                                      *args, cwd=cwd)

        pkg = root / ".lake/packages/mathlib"
        pkg.mkdir(parents=True)
        git("init", "-q", cwd=pkg)
        (pkg / "source").write_text("clean")
        git("add", "source", cwd=pkg)
        git("commit", "-qm", "dependency", cwd=pkg)
        entry = {"type": "git", "name": "mathlib", "scope": "", "inherited": False,
                 "rev": git("rev-parse", "HEAD", cwd=pkg), "configFile": "lakefile.toml",
                 "manifestFile": "lake-manifest.json"}
        (root / "lake-manifest.json").write_text(json.dumps({"packages": [entry]}))
        git("add", "lean-toolchain", "lake-manifest.json")
        git("commit", "-qm", "pins")
        other = root / "other"
        git("worktree", "add", "--detach", "-q", str(other))
        (other / ".lake/audit").mkdir(parents=True)
        before = Path.cwd()
        try:
            os.chdir(root)
            with lean_workspace.audit_lock():
                lean_workspace.seed_packages()
                (pkg / "source").write_text("edited locally")
                os.chdir(other)
                with (lean_workspace.common_dir() / "lean-audit.lock").open("a") as second:
                    with self.assertRaises(BlockingIOError):
                        fcntl.flock(second, fcntl.LOCK_EX | fcntl.LOCK_NB)
                _, path = lean_workspace.package_args()
                shared = Path(json.loads(Path(path).read_text())["packages"][0]["dir"])
                self.assertEqual((shared / "source").read_text(), "clean")
                Path("lean-toolchain").write_text("different")
                self.assertEqual(lean_workspace.package_args(), [])
        finally:
            os.chdir(before)


if __name__ == "__main__":
    unittest.main()

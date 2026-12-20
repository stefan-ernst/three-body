"""Audit a Lake build, including private declarations and transitive axioms.

Run from the project root: python3 scripts/audit_lean.py
Run again from foundation/: python3 ../scripts/audit_lean.py
Optional: --extra CheckPaperLib.lean with PaperLib on LEAN_PATH, or
--lakefile lakefile.kam.toml --root kam after setting up LeanPool.
"""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


# A non-module import loads private declarations too. Select by defining
# module, not namespace: names can be private, generated or outside ThreeBody.
AUDIT = r"""
open Lean
run_cmd do
  let env ← getEnv
  let mut total : Nat := 0
  let mut thms : Nat := 0
  let mut priv : Nat := 0
  let mut failures : Nat := 0
  for mod in "MODULES".splitOn " " do
    let modName := mod.toName
    let some idx := env.getModuleIdx? modName | throwError "missing module {modName}"
    for decl in env.header.moduleData[idx.toNat]!.constants do
      total := total + 1
      if decl.isTheorem then
        thms := thms + 1
        if isPrivateName decl.name then priv := priv + 1
      let axs ← collectAxioms decl.name
      let bad := axs.filter fun a =>
        a != ``propext && a != ``Classical.choice && a != ``Quot.sound
      if !bad.isEmpty || decl.isAxiom then
        IO.println s!"FAIL {modName}: {decl.name} uses {axs}"
        failures := failures + 1
  IO.println s!"AUDIT: {total} declarations, {thms} theorems (including {priv} private)"
  if failures > 0 then throwError "unexpected axioms in {failures} declarations"
"""


HERE = Path(__file__).resolve().parent
CORE = ["Newton", "Ordinary"]
MAIN = CORE + ["Certificate", "Spectrum"]
SUITES = {
    "core": CORE,
    "main": MAIN + ["Machine", "Grid", "Endpoints", "Direct", "Discovery", "Rigidity", "ProbeArea",
                    "Returns", "FixedLaunch", "TidalClock", "KickClock", "KickWindow",
                    "SplitClock", "RotationGrid", "Lambert", "Synchronized", "ScalarJet",
                    "ImplicitGate", "ReturnIdentity", "ScalarGate", "EightSuspension", "CellScale",
                    "BinaryClearance", "TriangleSpectrum", "ResonanceLayer", "SexticExchange",
                    "SaddleBand", "SaddleEnds", "MassSplit", "LunarGrid", "SectionClock", "StripGrid",
                    "PlanetaryReturn", "ShiftWidth", "ScalarSamples", "EncounterAudit",
                    "PhaseAmplitude", "TidalTilt"],
    "foundation": ["Exit", "EulerOrder"],
    "kam": ["Newton", "Planetary", "Ordinary", "Certificate", "Grid", "Direct", "VerifiedGrid",
            "ClosedCells", "CellDegree", "FormatRows"],
    "grid": MAIN + ["Grid"],
}


def audit(lake, modules, env, review=None):
    imports = "".join(f"import {m}\n" for m in modules)
    names = " ".join(modules)
    preamble = "import Lean\n" if review is None else (HERE / "Review.lean").read_text()
    code = imports + preamble + "\n" + AUDIT.replace("MODULES", names)
    if review is not None:
        code += f'\nrun_cmd StatementReview.report "{names}"\n'
    print(f"Checking {len(modules)} modules starting with {modules[0]}", flush=True)
    result = subprocess.run([*lake, "env", "lean", "--stdin"], input=code, text=True,
                            env=env, stdout=subprocess.PIPE)
    rows = []
    for line in result.stdout.splitlines():
        if line.startswith("STATEMENT "):
            rows.append(json.loads(line.removeprefix("STATEMENT ")))
        else:
            print(line)
    if result.returncode:
        raise SystemExit(result.returncode)
    totals = re.search(r"^AUDIT: \d+ declarations, (\d+) theorems", result.stdout, re.M)
    if not totals:
        raise SystemExit("Lean did not report an audit result")
    if review is not None:
        if len(rows) != int(totals[1]):
            raise SystemExit("Incomplete theorem inventory")
        review.extend(rows)


def contracts(lake, suite, tmp, env):
    # Fail if a required result disappears. Do not silently drop checks by
    # discovering which of the claimed theorems happen to be available.
    root = HERE / "contracts"
    modules = SUITES[suite]
    for name in modules:
        print(f"Checking contract {name}", flush=True)
        subprocess.run([*lake, "env", "lean", "-DwarningAsError=true", "-R", root,
                        "-o", Path(tmp) / f"{name}.olean", root / f"{name}.lean"],
                       env=env, check=True)
    audit(lake, modules, env)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lakefile", help="alternative Lake configuration")
    parser.add_argument("--root", type=Path, default=Path("."),
                        help="module source root, e.g. kam")
    parser.add_argument("--extra", type=Path, action="append", default=[],
                        help="additional standalone file, e.g. CheckPaperLib.lean with LEAN_PATH set")
    parser.add_argument("--review", type=Path, help="write theorem statements and review flags as JSONL")
    parser.add_argument("--claims", choices=SUITES, help="also verify the selected mathematical contracts")
    args = parser.parse_args()
    lake = ["lake"] + (["-f", args.lakefile] if args.lakefile else [])
    root = args.root
    files = set(root.glob("*.lean"))
    for folder in ("ThreeBody", "SpatialKAM"):
        files.update((root / folder).rglob("*.lean"))
    files.update(args.extra)
    if not files:
        raise SystemExit("No Lean source files found")

    # Also flag source-only examples, which need not survive in the environment.
    # This is deliberately conservative and can flag mentions in comments.
    suspect = re.compile(
        r"\b(?:sorry|sorryAx|admit|axiom|axioms|native_decide|mkSorry|warn\.sorry)\b|#exit\b"
    )
    findings = []
    sources = files.copy()
    if args.claims:
        sources.update(HERE / "contracts" / f"{m}.lean" for m in SUITES[args.claims])
    for path in sorted(sources):
        for i, line in enumerate(path.read_text().splitlines(), 1):
            if "set_option" in line:
                print(f"OPTION {path}:{i}: {line.strip()}")
            if suspect.search(line.replace("#print axioms", "")):
                findings.append(f"{path}:{i}: {line.strip()}")
    if findings:
        raise SystemExit("Review source occurrences:\n" + "\n".join(findings))

    paper = Path("CheckPaperLib.lean")
    if paper in files and paper not in args.extra:
        files.remove(paper)
        print("CheckPaperLib.lean: source only; use --extra to check its compiled declarations.")
    # Joint proofs combine two libraries under disjoint module names.
    if Path("CheckWindow.lean") in files:
        subprocess.run([sys.executable, "window_sources.py"], check=True)
        subprocess.run([*lake, "build", "EscapeWindow", "CheckEscape", "EulerSwitch"], check=True)

    group, executables = [], []
    standalone = {"Play.lean", "Check.lean", "CheckArc.lean", "CheckWindow.lean", "Prediction.lean"}
    with tempfile.TemporaryDirectory() as tmp:
        subprocess.run([*lake, "build"], check=True)
        for path in sorted(files):
            name = ".".join(path.relative_to(root).with_suffix("").parts)
            if not re.fullmatch(r"\w+(?:\.\w+)*", name):
                raise SystemExit(f"Unsupported module path: {path}")
            # Check entry points not built by Lake without modifying its cache.
            if path in args.extra or path.relative_to(root).as_posix() in standalone:
                out = Path(tmp) / path.relative_to(root).with_suffix(".olean")
                out.parent.mkdir(parents=True, exist_ok=True)
                run = subprocess.run([*lake, "env", "lean", "-R", root, "-o", out, path],
                                     text=True, stdout=subprocess.PIPE)
                if run.returncode:
                    raise SystemExit(run.stdout or f"Failed to elaborate {path}")
            (executables if re.search(r"^def main\b", path.read_text(), re.M) else group).append(name)
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(filter(None, [tmp, env.get("LEAN_PATH")]))
        review = [] if args.review else None
        if group:
            audit(lake, group, env, review)
        # Executables each define a different `main`, so import them separately.
        for name in executables:
            audit(lake, [name], env, review)
        if args.claims:
            contracts(lake, args.claims, tmp, env)
        if review is not None:
            review.sort(key=lambda r: (r["module"], r["name"]))
            with args.review.open("w") as out:
                for row in review:
                    print(json.dumps(row, ensure_ascii=False), file=out)
                    if row["flags"]:
                        print(f"REVIEW {row['name']}: {', '.join(row['flags'])}")
            print(f"{len(review)} theorem statements; {sum(bool(r['flags']) for r in review)} flagged.")
    print(f"PASS: {len(files)} files; only propext, Classical.choice and Quot.sound allowed.")


if __name__ == "__main__":
    main()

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

from lean_workspace import audit_lock, package_args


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
                    "PhaseAmplitude", "TidalTilt", "RowLabel", "ShortLabel", "FixedLabel",
                    "SharpLabel", "LabelCount", "AdaptiveLabel", "HistoryFit", "HistorySecant",
                    "EndpointPrice", "EndpointSign", "EndpointTurn", "OrderExchange",
                    "DelayFit", "ReturnClosure", "EncounterAddress", "EncounterBlock",
                    "ReturnGrid", "RadialTransport", "EulerBatch", "ProjectedClock", "PointPrediction",
                    "CoOrbital", "HistoryBranch", "HistoryMetric", "HistoryFold", "HistoryPhase",
                    "KickReturn", "PairClock", "CommonClock", "ReturnSwing", "DelayTransport",
                    "GramNormal", "ReturnReuse", "RelativeLength", "PerimeterClock", "TurnBudget",
                    "MeanTransfer", "GermGrid", "PrefixStrip", "DigitalTrace", "DigitPeriod",
                    "WordCarry", "ColumnSign", "MomentDual", "ClockMinor"],
    "foundation": ["Exit", "EulerOrder"],
    "kam": ["Newton", "Planetary", "Ordinary", "Certificate", "Grid", "Direct", "VerifiedGrid",
            "ClosedCells", "CellDegree", "FormatRows"],
    "grid": MAIN + ["Grid"],
}


def audit_source(modules, review=False):
    imports = "".join(f"import {m}\n" for m in modules)
    names = " ".join(modules)
    preamble = (HERE / "Review.lean").read_text() if review else "import Lean\n"
    code = imports + preamble + "\n" + AUDIT.replace("MODULES", names)
    if review:
        code += f'\nrun_cmd StatementReview.report "{names}"\n'
    return code


def report(lake, modules, env, review):
    # A requested statement inventory or external module must be fresh.
    code = audit_source(modules, review is not None)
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


def library(name, root, modules):
    # These checks intentionally use plain imports, including of Mathlib.
    return (f"\n[[lean_lib]]\nname = {json.dumps(name)}\n"
            f"srcDir = {json.dumps(str(root))}\nroots = {json.dumps(modules)}\n"
            "allowNonModules = true\n")


def write_changed(path, text):
    if not path.exists() or path.read_text() != text:
        path.write_text(text)


def build(args, groups, standalone, window):
    # Extend the checkout's own package, even when the independent statements
    # come from a different revision. Keep default targets and manifests intact.
    out = Path(".lake/audit")
    out.mkdir(parents=True, exist_ok=True)
    config = Path(args.lakefile or "lakefile.toml").read_text()
    targets = [] if args.contracts_only else ["@/"]
    if window and not args.contracts_only:
        targets.extend(["EscapeWindow", "CheckEscape", "EulerSwitch"])
    if standalone:
        # Executable roots normally aren't importable by other Lake targets.
        config += library("AuditEntries", args.root, standalone)
        targets.append("AuditEntries:elabArts")
    checks = {}
    if args.claims:
        modules = SUITES[args.claims]
        config += library("AuditContracts", HERE / "contracts", modules)
        config += "leanOptions = { warningAsError = true }\n"
        checks["Claims" + args.claims.capitalize()] = modules
    if not args.review and not args.extra:
        checks.update(groups)

    # Separate executable audits because their `main` declarations collide.
    # A plain (non-module) import tracks private as well as public proofs.
    audits = []
    for label, modules in checks.items():
        name = "ProofAudit" + label
        write_changed(out / (name + ".lean"), audit_source(modules))
        audits.append(name)
    if audits:
        config += library("ProofAudits", out, audits)
        targets.append("ProofAudits:elabArts")
    file = out / "lakefile.toml"
    write_changed(file, config)
    lake = ["lake", "-f", str(file), *package_args()]
    env = os.environ.copy()
    env.setdefault("LEAN_NUM_THREADS", "3")
    print(f"Checking {', '.join(checks) or 'project for review'}", flush=True)
    # Don't replay thousands of informational #print lines from Play on
    # each hit. Keep the complete Lake output, including audit totals.
    log = out / f"{args.claims or 'project'}.log"
    with log.open("w") as output:
        result = subprocess.run([*lake, "--no-ansi", "build", *targets], env=env,
                                stdout=output, stderr=subprocess.STDOUT)
    text = log.read_text()
    print(f"Lake output: {log.resolve()}")
    if result.returncode:
        errors = [line for line in text.splitlines() if line.startswith(("error:", "✖"))]
        print("\n".join(errors) if errors else text[-4000:], file=sys.stderr)
        raise SystemExit(result.returncode)
    # Lake replays run_cmd output on a cache hit. Require a result for
    # every requested audit, even if a target was accidentally omitted.
    reported = set(re.findall(r"/(ProofAudit\w+)\.lean:\d+:\d+: AUDIT: \d+ declarations,", text))
    missing = set(audits) - reported
    if missing:
        raise SystemExit(f"Missing Lean audit results: {', '.join(sorted(missing))}")
    for line in text.splitlines():
        if "AUDIT:" in line or line.startswith(("warning:", "Build completed", "✔")):
            print(line)
    return lake


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lakefile", help="alternative Lake configuration")
    parser.add_argument("--root", type=Path, default=Path("."),
                        help="module source root, e.g. kam")
    parser.add_argument("--extra", type=Path, action="append", default=[],
                        help="additional standalone file, e.g. CheckPaperLib.lean with LEAN_PATH set")
    parser.add_argument("--review", type=Path, help="write theorem statements and review flags as JSONL")
    parser.add_argument("--claims", choices=SUITES, help="also verify the selected mathematical contracts")
    parser.add_argument("--contracts-only", action="store_true",
                        help="build just --claims and its dependencies for development")
    args = parser.parse_args(argv)
    if args.contracts_only and (not args.claims or args.review or args.extra):
        parser.error("--contracts-only requires --claims and excludes --review and --extra")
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
    window = Path("CheckWindow.lean") in files
    if window:
        subprocess.run([sys.executable, "window_sources.py"], check=True)

    group, entries, groups = [], [], {}
    if not args.contracts_only:
        for path in sorted(files):
            name = ".".join(path.relative_to(root).with_suffix("").parts)
            if not re.fullmatch(r"\w+(?:\.\w+)*", name):
                raise SystemExit(f"Unsupported module path: {path}")
            exe = re.search(r"^def main\b", path.read_text(), re.M)
            if exe:
                groups["Exe" + name.replace(".", "_")] = [name]
            else:
                group.append(name)
            if path not in args.extra and (exe or name in {"Play", "Check", "CheckWindow"}):
                entries.append(name)
        if group:
            groups["Project" if root == Path(".") else "Spatial"] = group
    lake = build(args, groups, entries, window)
    if args.contracts_only:
        print(f"PASS: {args.claims} contracts and their dependencies (development check).")
        return
    if args.review or args.extra:
        with tempfile.TemporaryDirectory() as tmp:
            for path in args.extra:
                out = Path(tmp) / path.relative_to(root).with_suffix(".olean")
                out.parent.mkdir(parents=True, exist_ok=True)
                subprocess.run([*lake, "env", "lean", "-R", root, "-o", out, path], check=True)
            env = os.environ.copy()
            env["LEAN_PATH"] = os.pathsep.join(filter(None, [tmp, env.get("LEAN_PATH")]))
            review = [] if args.review else None
            for modules in groups.values():
                report(lake, modules, env, review)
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
    with audit_lock():
        main()

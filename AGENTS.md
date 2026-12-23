# Three-body research

Start with [the active working set](ACTIVE.md). Look up the relevant
item headings in the long reference files as needed. Load [archived
routes](archive/README.md) only when a task depends on them.

Theory first. The target is an exact general representation of spatial
Newtonian motion from positive masses, initial state and physical time,
with a way to evaluate it without reconstructing the intervening orbit.
Start with the literature and a precise mathematical question. State
what existing theorems already imply, the missing implication, and the
proposed derivation or proof before implementation. Preserve the goal
of complete Lean proofs. Apply these priorities to parallel work too.

Use experiments only for limited verification of a stated theoretical
step. Record the claim, what would falsify it and when to stop before
running one. Do not launch approximation, benchmark, precision or
special-family projects as substitutes for the general theory. A
restricted case must prove or refute a named step in the
[general endpoint argument](ACTIVE.md#the-open-question-for-tb-1).
Write that step and the stopping condition before starting. Once
decided, return to the general argument. Extending a sufficient test
to another family alone is not a reason to start a follow-up.

Read the local [Windshift guide](WINDSHIFT.md) before working on tracked items.
This repository uses workspace **TB** (Three Body), epic **TB-1**. If the guide
is missing, configure `ws` for TB and run `ws -w TB config docs`. Keep the
generated guide and `ws.toml` local.

File defects in existing work, including proof gaps and overstated claims,
as **Bug** items under the affected Story (`--type Bug --parent <story-key>`).
Use **Story** for new research under TB-1 so progress and quality are tracked
separately.

Read the item with `ws -w TB task get <key>`, update its status, and record
the result, sources, checks and upstream commit in a comment before closing it.
Include the key in the commit subject.

Before starting a research direction or materially changing methods, check
established research and relevant software and formal proofs, including the
pinned foundation. Read primary sources and compare their hypotheses, inputs,
guarantees and costs with our question. Record the sources, what is already
known, what remains to verify and the resulting decision in `PRIOR_WORK.md`
and the Windshift item before implementation. Recheck the comparison when
interpreting results. A search that finds no exact match does not establish
novelty.

Give each useful, potentially new missing concept a stable entry in
[the public problem register](RESEARCH.md). State the precise question,
its role in the general solution, closest sources, what is proved and
what would resolve it. Use versioned research notes with a commit permalink
as the citable record. Retain the ID and link the proof when resolved.

Run `lake build` and `lake env lean Play.lean` for proof changes. Keep the
domain and quantifiers explicit, distinguish simulations from proofs, and
update [the prior-work comparison](PRIOR_WORK.md) when making research claims.

Protect shared results with [independent Lean contracts](scripts/README.md#manual-lean-checks).
During development use `python3 scripts/audit_lean.py --claims main --contracts-only`
for incremental checks. Reserve `python3 scripts/regression.py` for full checkpoints.
Keep paper-only dependencies explicit until proved. Enable the versioned
Go-only pre-push hook once per clone with `git config --local core.hooksPath .githooks`.

For upstream comparisons, initialize `foundation/three-body-lean` with
`git submodule update --init foundation/three-body-lean`. Run `lake build`
and `lake env lean Check.lean` inside `foundation/` after changing the bridge,
the core `ThreeBody.lean` or the upstream pin. Keep local work outside the
submodule. Check that Lean and Mathlib pins still match before upgrading it.

# Three-body research

Start with [the active working set](ACTIVE.md). Look up the relevant
item headings in the long reference files as needed. Load [archived
routes](archive/README.md) only when a task depends on them.

Read the local [Windshift guide](WINDSHIFT.md) before working on tracked items.
This repository uses workspace **TB** (Three Body), epic **TB-1**. If the guide
is missing, configure `ws` for TB and run `ws -w TB config docs`. Keep the
generated guide and `ws.toml` local.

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

Run `lake build` and `lake env lean Play.lean` for proof changes. Keep the
domain and quantifiers explicit, distinguish simulations from proofs, and
update [the prior-work comparison](PRIOR_WORK.md) when making research claims.

For upstream comparisons, initialize `foundation/three-body-lean` with
`git submodule update --init foundation/three-body-lean`. Run `lake build`
and `lake env lean Check.lean` inside `foundation/` after changing the bridge,
the core `ThreeBody.lean` or the upstream pin. Keep local work outside the
submodule. Check that Lean and Mathlib pins still match before upgrading it.

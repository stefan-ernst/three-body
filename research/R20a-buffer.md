# R20a-h · Simultaneous room for the endpoint rules

Version 1 · TB-121 · 18 December 2026 · [Comparison](../PRIOR_WORK.md#tb-121--simultaneous-margins-for-endpoint-rules)

**Lean result.** Let `L` be query wire length **plus** the shortest
unrestricted passing record length. If any record passes, the rules of
[§14](R20a.md#14-r20a-h--discovering-inequalities-from-rule-failures)
hold with

```
m ≤ L+15,    r ≤ L+2,    t ≤ 32769 L+262146,    h = L,
e = 2^−(t+m+2),    D = H = 2,    N = 2^(2(t+m+2+r)+10).
```

Every allowed predicate contains the entire `e`-neighborhood of its
target in lifted sup distance, with a witnessing center. This holds
**simultaneously** in every premise, including both successive links.
`N` is exponential. Whether some other choices make *all* seven costs
polynomial remains open. This is an existence bound, not a proposed
implementation of the tensor search.

## Arbitrary starts and unrelated link centers

First take a chain of domains `Dⱼ` and links `Sⱼ` satisfying launch,
nesting, middle, doubling and final readout. Write `wⱼ=2^−(t+j)`.
Use domains within `wⱼ` of **some** old domain point. For a target
link `(x,y)` require `‖x‖≤2^r`, `‖y‖+wⱼ≤2^r` and

```
∀ u∈Dⱼ, ∀ valid v,  dist(x,u), dist(y,v) ≤ wⱼ  ⇒  Sⱼ(u,v).
```

Enlarge both targets by `e`. In the middle rule the old domain
witness lies within `wⱼ₊₁+2e≤wⱼ` of the link's start center. The
actual valid middle point therefore belongs to the old domain. In
doubling, take **any** old start and valid end demanded by the new
conclusion. Apply the first old link to that start and the actual
middle, then the second from that same middle to the demanded end.
The two centers need not coincide. At the top use the actual launch
and valid end, so no readout slack was assumed.
[Proof](../ThreeBody/EndpointBufferRules.lean).

## Paying for the base

Take a shortest record of radius `R`. Round `4R` up to a dyadic power,
at most `8R`. Split each old step into `2^15=8^5` equal signed steps:
this pays exactly for fifth-power safety, even at equality. There are
15 additional levels. For every old base start take its genuine cell
as a reference track. At index `k` allow distance

```
bₖ = 2^−(L+2+(r+6)(2^15−k)),     2^−t = b₀.
```

A fine domain requires some reference with enough remaining steps;
a link must advance **every** compatible reference. These quantifiers
compose by using the same reference twice. At the old boundary
`b_final≤2^−L`, within [§11](R20a.md#11-what-a-short-record-must-tolerate)'s
noise budget. [Splice](../ThreeBody/EndpointBufferSplit.lean).

For the enlarged base start the distance to the track is at most
`3bₖ`. The truncated jet has gain at most `10·2^r` independent of order.
Including the cell test, true tail and end reserve gives distance at
most `64·2^r bₖ=bₖ₊₁`. This also gives the box bounds. The cost is
per **substep of one old cell**, not per step of the whole orbit.
[Scale and minimum](../ThreeBody/EndpointBufferScale.lean).

## What the value gap costs

In normalized coordinates an excluded point `a` outside twice the
unit cube is separated by a coordinate. Otherwise take
`1+2/N−Σᵢ(Xᵢ−aᵢ)²/512`. On a target the sum is at most `42·9` and
greater than `1024/N` by metric exclusion. Coefficient mass is at
most four. [Quadratic proof](../ThreeBody/EndpointBufferPeak.lean) ·
[Contracts `joint_buffer`, `buffer_scan`](../scripts/contracts/Discovery.lean).
The scan receives only the query, cap and decision replies. The
first accepting prefix has the §14 decision and message bounds at
the displayed parameters. Neither local construction nor elimination
and storage are priced by this conclusion.

**Adversarial check (paper).** Even a single target interval `[-1,1]`
with allowed interval `[-1−e,1+e]` illustrates the problem. At `1+2e`
the [Chebyshev extremal bound](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Chebyshev/Extremal.lean#L283-L292)
(order zero, both signs) gives at most `cosh(2D√e)`, since
`cosh u≥1+u²/2`. For `e=2^−L` and polynomial `D` the excess is
`O(D²e)`, regardless of coefficient height. This defeats an inference
from the metric buffer alone. The interval is not forced on arbitrary
replacement Newtonian ladders.

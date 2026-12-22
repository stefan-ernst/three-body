# R7-ray · One frequency for every turn after escape

Version 1 · TB-230 · [Comparison](../PRIOR_WORK.md#tb-230--one-frequency-for-all-turns-after-escape)
· [Lean](https://github.com/stefan-ernst/three-body-lean/tree/abe5eed43391fdf3c1af1175641a23ece2405cad/forecasts/ray)

**Question.** From the first 72 units of Burrau’s motion alone, how
much can the next million half-turns differ in total duration from
the following million? What can be said for every starting index and
every stride? This asks for a correlation between dates. It has a
better error law than subtracting separately predicted times.

## Statement

Take gravity one, masses 3,4,5, positions (1,3,0), (−2,−1,0),
(1,−1,0) and zero velocities. Allow every one of those 18 coordinates
to vary independently by at most $2^{-1200}$. In either direction of
time enumerate the stationary points of the separation of masses 4
and 5 in order of absolute time from 72 onward. Write $t_i$ for their
absolute times, starting with $i=0$. There is one infinite strictly
increasing sequence per direction. The even entries are strict peaks
in (1.0976,1.0999), the odd ones strict troughs in (0.00519,0.00730).
There are exactly **10,251 of each** from 72 through 8,889 on each
side. Cutting the observation interval creates no extra turn.

For all natural $i,k$, put $d_i=32.6+0.9i$. Then

```math
|(t_{i+2k}-t_{i+k})-(t_{i+k}-t_i)|\le 2/d_i^2.
```

At the first turn this is less than 0.001883 for **any** stride.
The bound decreases to zero with the starting index. The number of
turns in a run does not multiply the error. The input for evaluating
this bound is just the index. It requires neither a limiting ellipse
nor a later snapshot.

## Derivation

[Duff's forecast](https://github.com/flyryan/three-body-lean/tree/8f22ebf4c4/forecasts)
uses a tidal escape test at time $T$. Write $d$ for the protected
outer gap, $v>0$ for its lower recession speed, $E$ for the specific
inner energy, $H$ for that energy minus the disturbing potential,
and $\mu$ for the inner gravitational parameter. Retain Duff's
launch constants $J$ (`Cost`) and $A$ (upper bound on $\sqrt{-2E}$).
The same upper speed bound applies on every later subinterval. For
$T\le s\le t$ integrate the corrected-energy inequality between the
two later dates:

```math
|H(t)-H(s)|\le J(d(s)^{-3}-d(t)^{-3}),\quad
|E(t)-E(s)|\le 2Jd(s)^{-3}.
```

Compare the cubes of two nonnegative roots $x,y\le A$ using
$|x^3-y^3|\le 2A|x^2-y^2|$. Passing to the existing frequency limit
$\nu$ shows that at **every** $s\ge T$,

```math
|(-2E(s))^{3/2}/\mu-\nu|\le 8AJ/(\mu d(s)^3).
```

One integration of this error costs at most
$8AJ/(2v\mu d(T)^2)$. Add the two frame costs from the existing
rotating-coordinate estimates. `Ephem.Settings.joint` puts the
frequency quantifier before the observation time and gives the
joint mean and radius test at every future date. There is no
uniform eccentricity cutoff in that comparison. The numerical turn
theorem additionally uses the 3–4–5 input bounds below.

**The index.** For each direction there is a single
$|\nu-7.305105|\le 0.000174$ such that

```math
|\nu(t_i-72)-(\pi/3-0.0941+i\pi+0.8060134)|\le 0.016.
```

Rescale the original comparison grid about 72 by $7.305105/\nu$.
The uniform mean error is at most 0.007; the two rotating coordinates
each have error at most 0.0017. The signed sine component crosses
downward exactly once per cell, and the cells cover the ray. At the
zero the phase allowance is 0.010 plus an angular discrepancy at most
0.006. For the cut at 8,889, even the lowest admissible frequency
puts row 20,501 before the cut, and the highest puts row 20,502
after it. Only those two inequalities are needed. The count does not
come from rounding a nominal phase.

**The error between turns.** The grid gives $d(t_i)\ge d_i$.
Integrate the rotating-frame and mean derivatives only between turns
$i$ and $i+k$. For the change in anomaly $x$ and the elapsed mean
phase $y=\nu(t_{i+k}-t_i)$ this gives

```math
|x-y|\le 4.8/d_i^2,\qquad
|\sin x|\,|C(t_i)|\le 1.8/d_i^2.
```

Both sine components vanish exactly; the cosine magnitude at the
first turn is at least 0.98. Small sine alone would not identify
the winding. The global tube gives $|y-k\pi|\le 0.032$, hence
$|x-k\pi|\le 0.04$. Inverting sine on that neighbourhood gives
$|y-k\pi|\le 7/d_i^2$. Subtract the bounds for two adjacent runs
and use $\nu>7$. The frequency is now absent from the conclusion.

## Inputs, costs and scope

* The setup is the [3,896-step proof](https://github.com/flyryan/three-body-lean/blob/8f22ebf4c4/docs/Kernel.md)
  and the tightened last eight steps. The separate 410-step triangle
  is part of the combined upstream verification, not an input to this
  theorem. The past uses the launch with negated velocity.
* The original windows and exact count through 1,000 remain on the
  same motion. For a requested row, dividing the target phase plus
  or minus 0.016 by the appropriate interval endpoint gives a time
  enclosure. This requires a fixed number of operations including
  enclosing π, with bit costs dependent on index and precision. For
  a proposed cut, inconclusive inequalities do not certify a count.
  There is no search over the preceding turns in these checks.
* The absolute time widths still grow. The correlation does not
  shrink the launch-frequency interval or prove the fifth-order
  residual proposed in [R7-Burrau](R7-burrau.md). The external
  distance calculation at 1,000 and its failed width test at
  10,000 remain separate. TB-1 gains a way to bound time differences
  over arbitrarily many revolutions, not a general state evaluator.

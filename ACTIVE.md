# Direct prediction: working set

**Goal (TB-1).** Given masses, initial positions and velocities, binary
physical time and a tolerance, certify one observation without stepping
through all intervening motion. Charge launch processing, precision,
clock inversion and checking. See [the contract](COST.md#contract-tb-10).

**Confined baseline (TB-52).** For masses `(6,4,4)/7` and an independent
axial speed `0<b≤1/256`, [two cosines](foundation/Axial.lean) predict
a side within `512(1+|t|)b⁴` for `|t|b²≤2⁻¹⁶`. All separations stay
bounded above and away from zero forever; collinear and triangular shapes
both recur arbitrarily late. [Two 41-bit checks](foundation/AxialExample.lean)
resolve the small signal at `b=2⁻¹⁸`. Nonperiodicity is unproved.

**Surviving binary (TB-51, TB-53–54).** One body escapes; two keep
orbiting. The [launch clock](foundation/Survivor.lean) predicts their
separation using one Kepler inverse. The [corrected work estimate](foundation/CorrectedTide.lean)
improves the gap dependence to inverse-cubic for bounded coefficients.
The [Go evaluator and replay](cmd/keplercert/) pass 44 bits instead
of 13 on the same two dates. Both bounds grow at fixed launch.

## Next questions for parallel work

1. **Priority: broaden confined launches.** Can the signal still be
   resolved with independent radial and axial initial data? Start with
   [the reduced equations](foundation/AxialSystem.lean); charge every
   new coefficient and avoid fitted phases.
2. **Longer dates.** Can the axial horizon improve at *fixed* launch?
   Compare against [the current error](COST.md#confined-axial-motion-tb-52)
   at equal tolerance. An exact second frequency cannot be inferred
   from the two-cosine approximation.
3. **Numerical verification.** Can the Go residual and elementary
   function bounds be replayed by Lean from a short certificate?

Review [prior work](PRIOR_WORK.md#parallel-constructive-leads-tb-5254)
before starting. For an earlier direct benchmark with **all** bodies
separating see [TB-16](COST.md#matched-spatial-horizons-tb-16).

Use the relevant item headings in `PRIOR_WORK.md` and `COST.md` when
needed. [Archived routes](archive/README.md) have explicit conditions
for reopening. Keep new investigations focused on constructive readouts.

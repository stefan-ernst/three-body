# Direct prediction: working set

**Goal (TB-1).** Given masses, initial positions and velocities, binary
physical time and a tolerance, certify one observation without stepping
through all intervening motion. Charge launch processing, precision,
clock inversion and checking. See [the contract](COST.md#contract-tb-10).

**Current experiment (TB-51).** One body escapes; the other two keep
orbiting. Predict their separation from the launch ellipse and a single
physical-time Kepler inversion. Test how long tidal phase error remains
small. The target is a finite-date guarantee, not a fitted limiting orbit.

- Start with the pinned [clock](foundation/three-body-lean/docs/Kepler.md),
  `SpatialTidalEscape`, `SpatialTidalTransfer` and `SpatialKeplerRates`.
- For an earlier direct benchmark with **all** bodies separating see
  [TB-16](COST.md#matched-spatial-horizons-tb-16).
- A fully bound triple with persistent nonperiodic shape changes is
  still open here. A decaying Euler perturbation is a useful control.

Use the relevant item headings in `PRIOR_WORK.md` and `COST.md` when
needed. [Archived routes](archive/README.md) have explicit conditions
for reopening. Keep new investigations focused on constructive readouts.

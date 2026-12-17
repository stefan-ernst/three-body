# Direct prediction: working set

**Goal (TB-1).** Given masses, initial positions and velocities, binary
physical time and a tolerance, certify one observation without stepping
through all intervening motion. Charge launch processing, precision,
clock inversion and checking. See [the contract](COST.md#contract-tb-10).

**Baseline (TB-51).** One body escapes; two keep orbiting. The
[launch clock](foundation/Survivor.lean) predicts their separation using
one scalar Kepler inverse. [Two verified jumps](foundation/SurvivorExample.lean)
use the same rational launch. The bound grows with the date.

## Independent work packages

| Item | Own files | Next proof or test | Stop or revise if |
| --- | --- | --- | --- |
| TB-52 · wholly bound axial family | `foundation/Axial*.lean` | Bound the raw remainders in [the corrected oscillator](foundation/AxialCorrection.lean); then close the radial bootstrap. | Error swamps the order `b²` distance change, or requires fitted frequencies. |
| TB-53 · longer binary horizon | `foundation/CorrectedTide*.lean` | Use the pin's corrected potential to replace the inverse-square work allowance with inverse-cubic. | Constants fail to separate the two proposed dates at gap `2²⁰`. |
| TB-54 · numerical prediction | `cmd/keplercert/` | Produce and independently replay Go interval certificates for TB-51, including argument reduction. | Width exceeds tolerance after charging tidal error and rounding. |

TB-52 can proceed without either binary task. TB-53 and TB-54 share
`Clock.read` and `Launch.certify` as interfaces; keep the energy allowance
separate from inversion error. One integrator maintains the Lake roots,
`Check.lean`, shared docs and publication. Record comparisons in
[prior work](PRIOR_WORK.md#parallel-constructive-leads-tb-5254) before
changing methods.

- Start with the pinned [clock](foundation/three-body-lean/docs/Kepler.md),
  `SpatialTidalEscape`, `SpatialTidalTransfer` and `SpatialKeplerRates`.
- For an earlier direct benchmark with **all** bodies separating see
  [TB-16](COST.md#matched-spatial-horizons-tb-16).
- A fully bound triple with persistent nonperiodic shape changes is
  still open here. A decaying Euler perturbation is a useful control.

Use the relevant item headings in `PRIOR_WORK.md` and `COST.md` when
needed. [Archived routes](archive/README.md) have explicit conditions
for reopening. Keep new investigations focused on constructive readouts.

module

public import Prediction
meta import Lean.Util.CollectAxioms

/-! The optional build must reject the unsolved LeanPool challenge and
nonstandard transitive dependencies, even when the verbose `Check.lean`
report isn't requested. Check the compiled exports of `Prediction`. -/

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut required := #[``KAM.Planetary.properlyDegenerateKAM,
    ``SpatialKAM.RPS.Hierarchy.spatial_quartic, ``SpatialKAM.RPS.Hierarchy.five_tori,
    ``ThreeBody.PredictionTarget.r16c, ``ThreeBody.PredictionTarget.full_grid,
    ``ThreeBody.PredictionTarget.inverse_grid, ``ThreeBody.PredictionTarget.full_inverse_grid]
  let mut checked : Nat := 0
  let mut modules : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod == `LeanPool.FixedSunPlanetaryKAM.Challenge then
      throwError "LeanPool challenge statement imported"
    if (`LeanPool).isPrefixOf mod || (`SpatialKAM).isPrefixOf mod || mod == `Prediction then
      modules := modules + 1
      for decl in data.constNames do
        if env.contains decl then
          let extra := (← collectAxioms decl).filter fun ax => !allowed.contains ax
          unless extra.isEmpty do
            throwError "{decl} from {mod} depends on {extra}"
          required := required.erase decl
          checked := checked + 1
  unless required.isEmpty do
    throwError "Missing from the KAM dependency audit: {required}"
  logInfo m!"Checked {checked} declarations from {modules} LeanPool, SpatialKAM and Prediction modules"

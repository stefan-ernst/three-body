module

public import SpatialKAM.Regular
public import SpatialKAM.Secular
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The unnormalized spatial chart at fixed unit Kepler masses.
Input order: two fast pairs, two eccentricity pairs, mutual and passive
inclination pairs. In each pair position precedes momentum. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS
open ThreeBody KAM.Planetary Set

abbrev Input := Active × Node

def split : Input →L[ℝ] Flat :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    { toFun := fun z : Input =>
        (( (![z.1.1 0, z.1.1 2], ![z.1.2 0, z.1.2 2]),
           (![z.1.1 1, z.1.1 3], ![z.1.2 1, z.1.2 3]) ),
          (z.1.1 4, z.1.2 4), z.2)
      map_add' := by
        intro x y
        ext i <;> first | rfl | (fin_cases i <;> rfl)
      map_smul' := by
        intro c x
        ext i <;> first | rfl | (fin_cases i <;> rfl) }

theorem split_injective : Function.Injective split := by
  intro x y h
  have h1 := congrArg (fun t : Flat => t.1.1) h
  have h2 := congrArg (fun t : Flat => t.1.2) h
  have h3 := congrArg (fun t : Flat => t.2.1) h
  have h4 := congrArg (fun t : Flat => t.2.2) h
  refine Prod.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) h4
  · fin_cases i
    · exact congrArg (fun t : Phase 2 => t.1 0) h1
    · exact congrArg (fun t : Phase 2 => t.1 0) h2
    · exact congrArg (fun t : Phase 2 => t.1 1) h1
    · exact congrArg (fun t : Phase 2 => t.1 1) h2
    · exact congrArg Prod.fst h3
  · fin_cases i
    · exact congrArg (fun t : Phase 2 => t.2 0) h1
    · exact congrArg (fun t : Phase 2 => t.2 0) h2
    · exact congrArg (fun t : Phase 2 => t.2 1) h1
    · exact congrArg (fun t : Phase 2 => t.2 1) h2
    · exact congrArg Prod.snd h3

def planes (w : Flat) : Flat :=
  ((poincare 1 1 w.1.1, poincare 1 1 w.1.2), w.2)

def raw := mount ∘ planes ∘ split

def admissible (x : Input) :=
  (split x).1.1 ∈ poincareDom ∧ (split x).1.2 ∈ poincareDom ∧ regular (planes (split x))

theorem momentum_eq {z : Phase 2} (hz : z ∈ poincareDom) :
    momentum (poincare 1 1 z) = z.2 0 - poincareGamma z :=
  (poincare_elements one_pos one_pos hz).2.2.2.2.1

private theorem planar_rank {z : Phase 2} (hz : z ∈ poincareDom) :
    Function.Injective (fderiv ℝ (poincare 1 1) z) := by
  apply (LinearMap.ker_eq_bot (f := (fderiv ℝ (poincare 1 1) z).toLinearMap)).mp
  rw [LinearMap.ker_eq_bot']
  intro u hu
  refine eq_zero_of_symplecticForm fun v => ?_
  have he := poincare_symplectic one_pos one_pos z hz u v
  rw [one_mul] at he
  change fderiv ℝ (poincare 1 1) z u = 0 at hu
  rw [← he, hu]
  simp [KAM.symplecticForm]

theorem planes_derivative {w : Flat} (h₁ : w.1.1 ∈ poincareDom)
    (h₂ : w.1.2 ∈ poincareDom) (u : Flat) :
    fderiv ℝ planes w u =
      ((fderiv ℝ (poincare 1 1) w.1.1 u.1.1, fderiv ℝ (poincare 1 1) w.1.2 u.1.2), u.2) := by
  have ha : AnalyticAt ℝ (poincare 1 1) w.1.1 := analyticOnNhd_poincare _ h₁
  have hb : AnalyticAt ℝ (poincare 1 1) w.1.2 := analyticOnNhd_poincare _ h₂
  let L := ContinuousLinearMap.fst ℝ (Phase 2 × Phase 2) (Node × Node)
  let R := ContinuousLinearMap.snd ℝ (Phase 2 × Phase 2) (Node × Node)
  let l := ContinuousLinearMap.fst ℝ (Phase 2) (Phase 2)
  let r := ContinuousLinearMap.snd ℝ (Phase 2) (Phase 2)
  have hd := ((ha.differentiableAt.hasFDerivAt.comp w (l.comp L).hasFDerivAt).prodMk
    (hb.differentiableAt.hasFDerivAt.comp w (r.comp L).hasFDerivAt)).prodMk R.hasFDerivAt
  exact DFunLike.congr_fun hd.fderiv u

theorem planes_regular {w : Flat} (h₁ : w.1.1 ∈ poincareDom)
    (h₂ : w.1.2 ∈ poincareDom) :
    AnalyticAt ℝ planes w ∧ Function.Injective (fderiv ℝ planes w) := by
  have ha : AnalyticAt ℝ (poincare 1 1) w.1.1 := analyticOnNhd_poincare _ h₁
  have hb : AnalyticAt ℝ (poincare 1 1) w.1.2 := analyticOnNhd_poincare _ h₂
  have hp := (analyticAt_fst (𝕜 := ℝ) (p := w))
  have hq := (analyticAt_snd (𝕜 := ℝ) (p := w))
  have h1 := (analyticAt_fst (𝕜 := ℝ) (p := w.1)).comp hp
  have h2 := (analyticAt_snd (𝕜 := ℝ) (p := w.1)).comp hp
  refine ⟨((ha.comp (f := fun t : Flat => t.1.1) h1).prod
    (hb.comp (f := fun t : Flat => t.1.2) h2)).prod hq, ?_⟩
  intro u v he
  rw [planes_derivative h₁ h₂, planes_derivative h₁ h₂] at he
  have hs := congrArg (fun z : Flat => z.2) he
  exact Prod.ext (Prod.ext (planar_rank h₁ (congrArg (fun z : Flat => z.1.1) he))
    (planar_rank h₂ (congrArg (fun z : Flat => z.1.2) he))) hs

def move (k : ℤ) (z : Phase 2) : Phase 2 :=
  (![z.1 0 + 2 * Real.pi * k, z.1 1], z.2)

theorem split_shift (x : Input) (k : Fin 2 → ℤ) :
    split (x.1 + shift k, x.2) =
      ((move (k 0) (split x).1.1, move (k 1) (split x).1.2), (split x).2) := by
  have he : (x.1 + shift k, x.2) = x + (shift k, (0 : Node)) := Prod.ext rfl (add_zero x.2).symm
  rw [he, map_add]
  have hk : split (shift k, 0) =
      (( (![2 * Real.pi * k 0, 0], 0), (![2 * Real.pi * k 1, 0], 0) ), 0) := by
    ext i <;> first | rfl | (fin_cases i <;> rfl)
  rw [hk]
  ext i <;> first | (fin_cases i <;> simp [move]) | simp

namespace admissible
variable {x : Input} (h : admissible x)
include h

theorem chart : AnalyticAt ℝ raw x ∧ Function.Injective (fderiv ℝ raw x) := by
  obtain ⟨ha, hi⟩ := planes_regular h.1 h.2.1
  have ht := regular.analytic h.2.2
  refine ⟨ht.comp (f := planes ∘ split) (ha.comp (split.analyticAt x)), ?_⟩
  unfold raw
  rw [fderiv_comp x ht.differentiableAt (ha.comp (split.analyticAt x)).differentiableAt,
    fderiv_comp x ha.differentiableAt split.differentiableAt, split.hasFDerivAt.fderiv]
  exact (regular.rank h.2.2).comp (hi.comp split_injective)

theorem periodic (k : Fin 2 → ℤ) : raw (x.1 + shift k, x.2) = raw x := by
  simp only [raw, Function.comp_apply, split_shift, planes, move,
    poincare_periodic h.1, poincare_periodic h.2.1]

theorem fibers {y : Input} (hy : admissible y) (he : raw x = raw y) :
    x.2 = y.2 ∧ ∃ k, y.1 = x.1 + shift k := by
  have hh := congrArg unmount he
  simp only [raw, Function.comp_apply, regular.recover h.2.2, regular.recover hy.2.2] at hh
  obtain ⟨ha, hb⟩ := Prod.mk.inj hh
  obtain ⟨k, hk, hk'⟩ := (poincare_eq_iff one_pos one_pos h.1 hy.1).mp (congrArg Prod.fst ha)
  obtain ⟨l, hl, hl'⟩ := (poincare_eq_iff one_pos one_pos h.2.1 hy.2.1).mp (congrArg Prod.snd ha)
  have hp := congrArg Prod.snd hb
  refine ⟨hp, ![k, l], congrArg Prod.fst (split_injective (a₁ := y)
    (a₂ := (x.1 + shift ![k, l], x.2)) ?_)⟩
  rw [split_shift]
  exact Prod.ext (Prod.ext (Prod.ext hk hk') (Prod.ext hl hl')) hb.symm

theorem axial :
    scaledAxial (raw x) = x.1.2 0 + x.1.2 1 -
      (action (x.1.1 2, x.1.2 2) + action (x.1.1 3, x.1.2 3) +
        action (x.1.1 4, x.1.2 4) + action x.2) := by
  rw [raw, Function.comp_apply, Function.comp_apply, regular.axial h.2.2]
  simp only [planes, momentum_eq h.1, momentum_eq h.2.1]
  change x.1.2 0 - action (x.1.1 2, x.1.2 2) + (x.1.2 1 - action (x.1.1 3, x.1.2 3)) -
    action (x.1.1 4, x.1.2 4) - action x.2 = _
  ring

end admissible
end SpatialKAM.RPS

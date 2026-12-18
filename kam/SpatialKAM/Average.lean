module

public import SpatialKAM.RelativeTilt
public import LeanPool.FixedSunPlanetaryKAM.Planetary.SecularForm.Momentum
public import LeanPool.FixedSunPlanetaryKAM.Planetary.SecularForm.Symmetry
import Mathlib.Tactic.Ring

/-! The literal two-longitude mean in the fixed Kepler splitting.
The tilted cross term is a planar cross term minus a product of
projections. Both factors are centered and depend on separate angles. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS
open KAM.Planetary MeasureTheory Set Real

def unitData : SecularForm.Data 2 :=
  ⟨1, 1, fun _ => 1, one_pos, one_pos, fun _ => one_pos, by decide⟩

/-- Only the eccentricity pairs belong to the planar input. -/
def planar (I : Fast) (p q : Slow) : SecularForm.Slow 2 :=
  (![q 0, q 1], I, ![p 0, p 1])

def orbitalSpin (I : Fast) (p q : Slow) (i : Fin 2) :=
  I i - action (q i.castSucc, p i.castSucc)

def ellipse (I : Fast) (p q : Slow) (i : Fin 2) (s : ℝ) :=
  poincare 1 1 (![s, q i.castSucc], ![I i, p i.castSucc])

/-- Squared spatial distance using only two planar positions. -/
def radicand (I : Fast) (p q : Slow) (t : Fast) :=
  distanceSq (orbitalSpin I p q 0) (orbitalSpin I p q 1) (q 2, p 2)
    (ellipse I p q 0 (t 0)).1 (ellipse I p q 1 (t 1)).1

def potential (I : Fast) (p q : Slow) (t : Fast) := -1 / √(radicand I p q t)

def potentialMean (I : Fast) (p q : Slow) := SecularForm.avg (potential I p q)

def recoilMean (I : Fast) := (1 / (I 0) ^ 2 + 1 / (I 1) ^ 2) / 2

def recoilTerm (I : Fast) (p q : Slow) (t : Fast) :=
  let y := raw (assemble I t p q, 0) 1
  ThreeBody.dot (y 0 + y 1) (y 0 + y 1) / 2

theorem admissible.distance {I t : Fast} {p q : Slow}
    (h : admissible (assemble I t p q, 0)) :
    let z := raw (assemble I t p q, 0)
    ThreeBody.dot (z 0 1 - z 0 0) (z 0 1 - z 0 0) = radicand I p q t := by
  have hd := (regular.relative_metrics h.2.2).1
  simp only [planes, momentum_eq h.1, momentum_eq h.2.1] at hd
  exact hd

theorem admissible.planar_mem {I t : Fast} {p q : Slow}
    (h : admissible (assemble I t p q, 0)) :
    planar I p q ∈ SecularForm.slowDom unitData := by
  rw [SecularForm.mem_slowDom_iff]
  intro i
  fin_cases i
  · exact h.1
  · exact h.2.1

theorem admissible.decompose {I t : Fast} {p q : Slow}
    (h : admissible (assemble I t p q, 0)) :
    perturbation (assemble I t p q) = potential I p q t + recoilTerm I p q t := by
  have hd := h.distance
  unfold perturbation interaction ThreeBody.length3
  rw [hd]
  unfold potential recoilTerm
  ring

private def projL (u : Node) : Fast →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    { toFun := project u
      map_add' := by intros; simp [project]; ring
      map_smul' := by intros; simp [project]; ring }

private theorem avg_projected {x : SecularForm.Slow 2} (hx : x ∈ SecularForm.slowDom unitData)
    (u : Node) :
    SecularForm.avg (fun t : Fast =>
      project u (SecularForm.pmom unitData x 0 (t 0)) *
      project u (SecularForm.pmom unitData x 1 (t 1))) = 0 := by
  let f := fun i s => projL u (SecularForm.pmom unitData x i s)
  have h0 : ∫ s in (0 : ℝ)..2 * π, f 0 s = 0 := by
    unfold f
    rw [(projL u).intervalIntegral_comp_comm
      ((SecularForm.continuous_pmom hx 0).intervalIntegrable _ _),
      SecularForm.integral_pmom hx 0, map_zero]
  exact (SecularForm.avg_two (by decide : (0 : Fin 2) ≠ 1) (f 0) (f 1)).trans
    (by rw [h0, mul_zero, zero_mul])

private def planarTerm (x : SecularForm.Slow 2) (t : Fast) :=
  (2 : ℝ)⁻¹ * planeSq (∑ i, SecularForm.momentum unitData x t i)

private def extra (x : SecularForm.Slow 2) (a b : ℝ) (u : Node) (t : Fast) :=
  -relativeCoeff a b u * (project u (SecularForm.pmom unitData x 0 (t 0)) *
    project u (SecularForm.pmom unitData x 1 (t 1)))

private theorem kinetic_split {I t : Fast} {p q : Slow}
    (h : admissible (assemble I t p q, 0)) :
    recoilTerm I p q t = planarTerm (planar I p q) t +
      extra (planar I p q) (orbitalSpin I p q 0) (orbitalSpin I p q 1) (q 2, p 2) t := by
  have hk := (regular.relative_metrics h.2.2).2
  simp only [planes, momentum_eq h.1, momentum_eq h.2.1] at hk
  simp only [planarTerm, Fin.sum_univ_two, SecularForm.momentum_eq_pmom, extra, neg_mul,
    ← sub_eq_add_neg, ← div_eq_inv_mul]
  simpa only [SecularForm.pmom, unitData, one_mul] using! hk

private theorem planar_mean {x : SecularForm.Slow 2} (hx : x ∈ SecularForm.slowDom unitData)
    (a b : ℝ) (u : Node) :
    Continuous (fun t => planarTerm x t + extra x a b u t) ∧
    SecularForm.avg (fun t => planarTerm x t + extra x a b u t) = recoilMean x.2.1 := by
  have hc : Continuous (planarTerm x) := continuous_const.mul
    (SecularForm.continuous_planeSq_comp (continuous_finsetSum _ fun i _ =>
      SecularForm.continuous_momentum hx i))
  have hd (i : Fin 2) : Continuous (fun t : Fast => project u (SecularForm.pmom unitData x i (t i))) :=
    (projL u).continuous.comp ((SecularForm.continuous_pmom hx i).comp (continuous_apply i))
  have he : Continuous (extra x a b u) := continuous_const.mul ((hd 0).mul (hd 1))
  refine ⟨hc.add he, ?_⟩
  rw [SecularForm.avg_add (hc.continuousOn.integrableOn_compact SecularForm.isCompact_cell) he]
  unfold planarTerm extra
  rw [SecularForm.avg_const_mul, SecularForm.avg_const_mul, avg_projected hx,
    (SecularForm.lemma64 unitData hx).2.2.2.2]
  simp [unitData, Fin.sum_univ_two, recoilMean, div_eq_inv_mul]

theorem recoil_average {I : Fast} {p q : Slow}
    (h : ∀ t, admissible (assemble I t p q, 0)) :
    Continuous (recoilTerm I p q) ∧ SecularForm.avg (recoilTerm I p q) = recoilMean I := by
  rw [show recoilTerm I p q = _ from funext fun t => kinetic_split (h t)]
  exact planar_mean (h 0).planar_mem _ _ _

theorem continuous_longitudes (I : Fast) (p q : Slow) :
    Continuous (fun t : Fast => assemble I t p q) := by
  refine Continuous.prodMk (continuous_pi fun j => ?_) continuous_const
  induction j using Fin.addCases with
  | left i => simpa [Fin.append_left] using (continuous_apply i (A := fun _ => ℝ))
  | right j => simp [Fin.append_right, continuous_const]

namespace Window
variable {l u : Fast} {R : ℝ} (h : Window l u R) {I : Fast} {p q : Slow}
include h

theorem radicand_pos {t : Fast} (hz : assemble I t p q ∈ closure (tube (box l u) R)) :
    0 < radicand I p q t := by
  obtain ⟨ha, hp⟩ := h.safe hz (v := 0) (by simpa [sq] using sq_nonneg R)
  rw [← ha.distance]
  apply Real.sqrt_pos.mp
  change 0 < ThreeBody.length3 (_ - _)
  rw [ThreeBody.edge_length]
  exact hp 1 2 (by decide)

theorem average (hz : ∀ t : Fast, assemble I t p q ∈ closure (tube (box l u) R)) :
    Continuous (potential I p q) ∧
    secularAverage (fun _ => perturbation) 0 I p q = potentialMean I p q + recoilMean I := by
  have ha (t : Fast) := (h.safe (hz t) (v := 0) (by simpa [sq] using sq_nonneg R)).1
  obtain ⟨hc, hk⟩ := recoil_average ha
  have he : (fun t : Fast => perturbation (assemble I t p q)) =
      fun t => potential I p q t + recoilTerm I p q t := funext fun t => (ha t).decompose
  have hp : Continuous (fun t : Fast => perturbation (assemble I t p q)) :=
    continuous_iff_continuousAt.mpr fun t => (h.analytic _ (hz t)).continuousAt.comp
      (f := fun t => assemble I t p q) (continuous_longitudes I p q).continuousAt
  have hv : Continuous (potential I p q) := (hp.sub hc).congr fun t => by
    rw [Pi.sub_apply, (ha t).decompose, add_sub_cancel_right]
  refine ⟨hv, ?_⟩
  change SecularForm.avg (fun t : Fast => perturbation (assemble I t p q)) = _
  rw [he, SecularForm.avg_add (hv.continuousOn.integrableOn_compact SecularForm.isCompact_cell)
    hc, hk]
  rfl

end Window
end SpatialKAM.RPS

module

public import SpatialKAM.Axial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Reflection splits the two horizontal blocks. Rotation aligns an
arbitrary pole with the fixed projector, including the zero pole. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS.Axial
open KAM.Planetary KAM.Kepler Real Filter Set
open scoped Topology

variable {I : Fast}

def safe (I : Fast) (w : W) :=
  ∀ (i : Fin 2) (u : ℝ), (![u, w.2.1 i], ![I i, w.1 i]) ∈ poincareDom

theorem local_safe (h : separated I) (w : W) : ∀ᶠ s : ℝ in 𝓝 0, safe I (s • w) := by
  refine eventually_all.mpr fun i => ?_
  have he : ContinuousAt (fun s : ℝ => ((s * w.2.1 i)^2 + (s * w.1 i)^2) / 2) 0 := by
    fun_prop
  filter_upwards [he.eventually (gt_mem_nhds (by simpa using positive h i :
    ((0 * w.2.1 i)^2 + (0 * w.1 i)^2) / 2 < I i))] with s hs
  exact fun _ => ⟨positive h i, hs⟩

theorem periodic {w : W} (hw : safe I w) (k : Fin 2 → ℤ) (φ : Fast) :
    kernel I w (φ + fun i => 2 * π * k i) = kernel I w φ := by
  have hp (i : Fin 2) : pos I w i (φ + fun i => 2 * π * k i) = pos I w i φ :=
    congrArg Prod.fst (poincare_periodic (m := 1) (κ := 1) (hw i (φ i)) (k i))
  simp only [kernel, weight, hp]

theorem reflected (h : separated I) (p q : Fast) (r : ℝ) :
    jet I (-p,q,r) = jet I (p,q,r) := by
  rw [← line h, ← line h]
  suffices he : (fun s : ℝ => mean (I,s • ((-p,q,r) : W))) =ᶠ[𝓝 0]
      fun s => mean (I,s • ((p,q,r) : W)) from by rw [he.iteratedDeriv_eq]
  filter_upwards [local_safe h (p,q,r), local_safe h (-p,q,r)] with s hs hs'
  let w := s • ((p,q,r) : W)
  let v := s • ((-p,q,r) : W)
  have hp (i : Fin 2) (φ : Fast) : pos I v i (-φ) = sigmaRefl (pos I w i φ) := by
    have he := congrArg Prod.fst (poincare_reflect (m := 1) (κ := 1) (hs i (φ i)))
    simpa [v, w, pos] using he
  have hw (i : Fin 2) : spin I v i = spin I w i := by simp [v, w, spin, action, sq]
  have he : (fun φ => kernel I v (-φ)) = kernel I w := by
    funext φ
    simp only [kernel, weight, hp, hw, planeSq_fin2, sigmaRefl, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, show v.2.2 = w.2.2 from rfl]
    simp only [neg_sub_neg, sub_sq_comm (pos I w 1 φ 1) (pos I w 0 φ 1)]
  change SecularForm.avg (kernel I v) = SecularForm.avg (kernel I w)
  rw [SecularForm.avg, SecularForm.avg, ← cell_integral_neg (periodic hs'), he]

theorem reversed (h : separated I) (p q : Fast) (r : ℝ) :
    jet I (p,q,-r) = jet I (p,q,r) := by
  rw [← line h, ← line h]
  have he : (fun s : ℝ => mean (I,s • ((p,q,-r) : W))) =
      fun s => mean (I,s • ((p,q,r) : W)) := by
    funext s
    unfold mean
    apply congrArg SecularForm.avg
    funext φ
    simp [kernel, weight, spin, pos, relativeCoeff, action, sq]
  rw [he]

def vector (z : Phase 3) (i : Fin 3) : Fast := ![z.2 i, z.1 i]

def align (g r : ℝ) (z : Phase 3) : W :=
  (fun i => rot g (vector z i.castSucc) 1, fun i => rot g (vector z i.castSucc) 0, r)

theorem exists_axis (z : Phase 3) : ∃ g r : ℝ, rot g (vector z 2) = ![r,0] := by
  let r := planeLength (vector z 2)
  have he : planeLength (vector z 2) = planeLength ![r,0] := by
    change r = √(planeSq ![r,0])
    simp [planeSq_fin2, sqrt_sq (show 0 ≤ r from planeLength_nonneg _)]
  obtain ⟨g,hg⟩ := exists_rot_eq he
  exact ⟨g,r,hg⟩

theorem dot_rot (z : Phase 3) (g : ℝ) (i j : Fin 3) :
    Modes.dot z i j = rot g (vector z i) 1 * rot g (vector z j) 1 +
      rot g (vector z i) 0 * rot g (vector z j) 0 := by
  rw [add_comm, ← planeDot_fin2, planeDot_rot, planeDot_fin2]
  exact add_comm _ _

private theorem pos_rot {z : Phase 3} {s : ℝ}
    (hs : safe I (s • (Frame.firstTwo z.1,Frame.firstTwo z.2,(0 : ℝ))))
    (g r : ℝ) (i : Fin 2) (φ : Fast) :
    pos I (s • align g r z) i (φ + fun _ => g) = rot g (Ray.pos I z i s φ) := by
  have he := congrArg Prod.fst (poincare_rotate (m := 1) (κ := 1) g (hs i (φ i)))
  simp only [rotBlock, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.smul_fst,
    Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Frame.firstTwo] at he
  unfold pos Ray.pos ellipse
  refine Eq.trans ?_ he
  have h0 (a b : ℝ) : s * (cos g * a - sin g * b) = cos g * (s*a) - sin g * (s*b) := by ring
  have h1 (a b : ℝ) : s * (sin g * a + cos g * b) = sin g * (s*a) + cos g * (s*b) := by ring
  simp [align, vector, rot, h0, h1]

private theorem quotient {z : Phase 3} {g r s : ℝ}
    (hg : rot g (vector z 2) = ![r,0])
    (hs : safe I (s • (Frame.firstTwo z.1,Frame.firstTwo z.2,(0 : ℝ)))) (φ : Fast) :
    Ray.quotient I z s φ = r^2 * kernel I (s • align g r z) (φ + fun _ => g) := by
  let w := s • align g r z
  let ψ := φ + fun _ => g
  have hp (i : Fin 2) : pos I w i ψ = rot g (Ray.pos I z i s φ) := pos_rot hs g r i φ
  have hb : planeSq (pos I w 0 ψ - pos I w 1 ψ) = Ray.base I z s φ := by
    rw [hp, hp, Ray.base]
    have hd (x y : Fast) : rot g x - rot g y = rot g (x-y) := by
      funext i; fin_cases i <;> simp [rot] <;> ring
    rw [hd, ← planeLength_sq, planeLength_rot, planeLength_sq]
  have hproj (i : Fin 2) : project (Ray.pole z) (Ray.pos I z i s φ) = r * pos I w i ψ 0 := by
    have he (x : Fast) : project (Ray.pole z) x = planeDot (vector z 2) x := by
      rw [planeDot_fin2]; rfl
    rw [he, ← planeDot_rot g, hg, ← hp, planeDot_fin2]
    simp
  have hspin (i : Fin 2) : orbitalSpin I (s • z.1) (s • z.2) i = spin I w i := by
    have he := dot_rot z g i.castSucc i.castSucc
    simp only [orbitalSpin, spin, action, sq, w, align, Prod.smul_fst, Prod.smul_snd,
      Pi.smul_apply, smul_eq_mul]
    unfold Modes.dot at he
    linear_combination -s^2/2 * he
  have hr : action (s • Ray.pole z) = action (w.2.2, 0) := by
    have he := dot_rot z g 2 2
    rw [hg] at he
    simp only [Modes.dot, Matrix.cons_val_zero, Matrix.cons_val_one] at he
    simp only [action, sq, Ray.pole, w, align, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
    linear_combination s^2/2 * he
  have hu : Ray.weight I z s φ = r^2 * weight I w ψ := by
    simp only [Ray.weight, weight, relativeCoeff, hr, hspin, hproj]
    ring
  have hd : Ray.tilted I z s φ = Ray.base I z s φ + 2 * w.2.2^2 * weight I w ψ := by
    rw [Ray.tilted, hu, show w.2.2 = s*r from rfl]; ring
  change Ray.quotient I z s φ = r^2 * kernel I w ψ
  simp only [Ray.quotient, kernel, hb, hd, hu]
  ring

theorem reduction (h : separated I) {z : Phase 3} {g r : ℝ}
    (hg : rot g (vector z 2) = ![r,0]) :
    iteratedDeriv 2 (Ray.coeff I z) 0 / 2 = r^2 * jet I (align g r z) := by
  have he : Ray.coeff I z =ᶠ[𝓝 0] fun s => r^2 * mean (I, s • align g r z) := by
    filter_upwards [local_safe h (Frame.firstTwo z.1, Frame.firstTwo z.2, 0),
      local_safe h (align g r z)] with s hs hs'
    unfold Ray.coeff mean
    rw [funext (quotient hg hs), SecularForm.avg_const_mul, SecularForm.avg,
      SecularForm.avg, cell_integral_add (periodic hs')]
  rw [he.iteratedDeriv_eq, iteratedDeriv_const_mul_field, ← line h, mul_div_assoc]

end SpatialKAM.RPS.Axial

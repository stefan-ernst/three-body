module

public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One rational comparison function for the whole unit interval.
The degree here controls amplification, not the degree of the trial path. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Foundation.Envelope
open Set Filter Topology

def height (δ : ℝ) (n : ℕ) (x : ℝ) := δ * (1+x)^(n+2)
def pace (δ : ℝ) (n : ℕ) (x : ℝ) := δ * (n+2) * (1+x)^(n+1)
def bend (δ : ℝ) (n : ℕ) (x : ℝ) := δ * (n+2) * (n+1) * (1+x)^n

variable {δ C x : ℝ} {n : ℕ}

theorem height_diff (δ : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (height δ n) (pace δ n x) x := by
  apply ((((hasDerivAt_id' x).const_add 1).pow (n+2)).const_mul δ).congr_deriv
  simp [pace,mul_assoc]

theorem pace_diff (δ : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (pace δ n) (bend δ n x) x := by
  apply ((((hasDerivAt_id' x).const_add 1).pow (n+1)).const_mul (δ*(n+2))).congr_deriv
  simp [bend,mul_assoc]

theorem height_le (hd : 0 ≤ δ) (hx : x ∈ Icc (0:ℝ) 1) :
    height δ n x ≤ δ * 2^(n+2) := by
  have := hx.1
  unfold height
  gcongr
  linarith [hx.2]

theorem pace_le (hd : 0 ≤ δ) (hx : x ∈ Icc (0:ℝ) 1) :
    pace δ n x ≤ δ * (n+2) * 2^(n+1) := by
  have := hx.1
  unfold pace
  gcongr
  linarith [hx.2]

theorem dominates (hd : 0 ≤ δ) (hc : 0 ≤ C)
    (h : 4*(C+1) ≤ (n+2:ℝ)*(n+1)) (hx : x ∈ Icc (0:ℝ) 1) :
    δ + C * height δ n x ≤ bend δ n x := by
  have lo : 1 ≤ 1+x := by linarith [hx.1]
  have hi : (1+x)^2 ≤ 4 := by nlinarith [hx.1,hx.2]
  have m : 1 + C*(1+x)^2 ≤ (n+2:ℝ)*(n+1) := by
    linarith [mul_le_mul_of_nonneg_left hi hc]
  have hp : 1 ≤ (1+x)^n := one_le_pow₀ lo
  unfold height bend
  rw [pow_add]
  linarith only [mul_le_mul_of_nonneg_left hp hd,
    mul_le_mul_of_nonneg_left m (mul_nonneg hd (zero_le_one.trans hp))]

theorem order_exists (C : ℝ) : ∃ n : ℕ, 4*(C+1) ≤ (n+2:ℝ)*(n+1) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (4*(C+1))
  exact ⟨n,by nlinarith [Nat.cast_nonneg (α:=ℝ) n]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f v a : ℝ → E}

/-- Derivatives are required only where the position error is within
the proposed tube. The strict initial slack rules out a first contact. -/
theorem compare (hd : 0 ≤ δ) (hc : 0 ≤ C)
    (order : 4*(C+1) ≤ (n+2:ℝ)*(n+1))
    (cont : Continuous f) (start : ‖f 0‖ < δ) (speed : ‖v 0‖ ≤ δ*(n+2))
    (laws : ∀ x ∈ Icc (0:ℝ) 1, ‖f x‖ ≤ δ*2^(n+2) →
      HasDerivAt f (v x) x ∧ HasDerivAt v (a x) x ∧ ‖a x‖ ≤ δ + C*‖f x‖)
    (hx : x ∈ Icc (0:ℝ) 1) :
    ‖f x‖ < δ*2^(n+2) ∧ ‖v x‖ ≤ δ*(n+2)*2^(n+1) := by
  let S := {u | ‖f u‖ ≤ height δ n u}
  have hb : Continuous (height δ n) := continuous_iff_continuousAt.mpr
    fun u => (height_diff δ n u).continuousAt
  have closed : IsClosed (S ∩ Icc 0 1) := (isClosed_le cont.norm hb).inter isClosed_Icc
  have initial : 0 ∈ S := by simpa [S,height] using start.le
  have improve (t : ℝ) (ht : t ∈ Icc 0 1) (past : Icc 0 t ⊆ S) :
      ‖f t‖ < height δ n t ∧ ‖v t‖ ≤ pace δ n t := by
    have sub : Icc 0 t ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right ht.2
    have eq (u : ℝ) (hu : u ∈ Icc 0 t) :=
      laws u (sub hu) (le_trans (past hu) (height_le hd (sub hu)))
    have vel : ∀ u ∈ Icc 0 t, ‖v u‖ ≤ pace δ n u := by
      intro u hu
      apply image_norm_le_of_norm_deriv_right_le_deriv_boundary
        (f':=a) (fun s hs => (eq s hs).2.1.continuousAt.continuousWithinAt)
        (fun s hs => (eq s (Ico_subset_Icc_self hs)).2.1.hasDerivWithinAt)
        (by simpa [pace] using speed) (pace_diff δ n) _ hu
      intro s hs
      have w := Ico_subset_Icc_self hs
      exact (eq s w).2.2.trans ((add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (past w) hc)).trans (dominates hd hc order (sub w)))
    have endpt := right_mem_Icc.mpr ht.1
    have d (u : ℝ) := (height_diff δ n u).sub_const (δ-‖f 0‖)
    have l := image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f':=v) (f:=f) cont.continuousOn
      (fun s hs => (eq s (Ico_subset_Icc_self hs)).1.hasDerivWithinAt)
      (by simp [height]) d (fun s hs => vel s (Ico_subset_Icc_self hs)) endpt
    exact ⟨l.trans_lt (sub_lt_self _ (sub_pos.mpr start)),vel _ endpt⟩
  have all : Icc (0:ℝ) 1 ⊆ S := by
    apply closed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset initial
    intro t ht past
    apply mem_nhdsWithin_of_mem_nhds
    exact mem_of_superset (isOpen_lt cont.norm hb |>.mem_nhds
      (improve t (Ico_subset_Icc_self ht) past).1) (fun _ h => le_of_lt h)
  have both := improve x hx ((Icc_subset_Icc_right hx.2).trans all)
  exact ⟨both.1.trans_le (height_le hd hx),both.2.trans (pace_le hd hx)⟩

end ThreeBody.Foundation.Envelope

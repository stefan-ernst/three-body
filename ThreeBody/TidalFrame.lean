module

public import ThreeBody.ShapeDrift
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-179. Signed edge data and a short-step energy for the full
centered vertical equation, including the two non-rotation directions. -/
@[expose] public noncomputable section
namespace ThreeBody.TidalFrame

section Edges
variable {ι : Type*}

/-- After removing the known scalar factors from a labelled tidal block:
the position dyad and its physical time derivative. -/
def sameJet (d v e w : ι → ℝ) : Prop :=
  (∀ i j, d i * d j = e i * e j) ∧
  (∀ i j, v i * d j + d i * v j = w i * e j + e i * w j)

private theorem oriented {d v e w : ι → ℝ} (h : sameJet d v e w)
    (i : ι) (nz : d i ≠ 0) (align : d i = e i) : d = e ∧ v = w := by
  have pos : d = e := by
    funext j
    exact mul_left_cancel₀ nz (by rw [h.1 i j,align])
  subst e
  have vi : v i = w i := by
    apply mul_right_cancel₀ nz
    linarith [h.2 i i]
  refine ⟨rfl,?_⟩
  funext j
  apply mul_left_cancel₀ nz
  have hj := h.2 i j
  rw [vi] at hj
  exact add_left_cancel hj

theorem edge {d v e w : ι → ℝ} (nz : d ≠ 0) (h : sameJet d v e w) :
    (d = e ∧ v = w) ∨ (d = -e ∧ v = -w) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  change d i ≠ 0 at hi
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show d i ^ 2 = e i ^ 2 by
    simpa only [sq] using h.1 i i) with hp | hn
  · exact .inl (oriented h i hi hp)
  · right
    apply oriented _ i hi hn
    simpa only [sameJet, Pi.neg_apply, neg_mul_neg] using h

/-- The third edge synchronizes the signs even at an alignment.
No lower bound on an angle or a velocity is used. -/
theorem triangle {d e v w p q u z : ι → ℝ}
    (hd : d ≠ 0) (he : e ≠ 0) (hs : d+e ≠ 0)
    (a : sameJet d v p u) (b : sameJet e w q z)
    (c : sameJet (d+e) (v+w) (p+q) (u+z)) :
    (d = p ∧ e = q ∧ v = u ∧ w = z) ∨
    (d = -p ∧ e = -q ∧ v = -u ∧ w = -z) := by
  have nz {x y : ι → ℝ} (hx : x ≠ 0) (eq : x = y) (h : x = -y) : False := by
    subst y
    apply hx
    funext i
    have hi : x i = -x i := congrFun h i
    change x i = 0
    linarith
  have sync : (d+e = p+q) ∨ (d+e = -p + -q) := by
    rcases edge hs c with h | h
    · exact .inl h.1
    · exact .inr (by rw [h.1, neg_add])
  rcases edge hd a with ⟨hp,hu⟩ | ⟨hp,hu⟩ <;>
    rcases edge he b with ⟨hq,hz⟩ | ⟨hq,hz⟩
  · exact .inl ⟨hp,hq,hu,hz⟩
  · rcases sync with h | h
    · rw [← hp] at h
      exact (nz he (add_left_cancel h) hq).elim
    · rw [← hq] at h
      exact (nz hd hp (add_right_cancel h)).elim
  · rcases sync with h | h
    · rw [← hq] at h
      exact (nz hd (add_right_cancel h) hp).elim
    · rw [← hp] at h
      exact (nz he hq (add_left_cancel h)).elim
  · exact .inr ⟨hp,hq,hu,hz⟩
end Edges

open ShapeDrift

/-- Gram determinant minus spin squared. The missing two directions
are measured in phase space, not by the area in position space. -/
theorem separation (u v : Row) :
    pair u u * pair v v - pair u v ^ 2 - skew u v ^ 2 =
      pair (side u) v ^ 2 + skew (side u) v ^ 2 := by
  simp [skew, pair, quarter, side, Fin.sum_univ_four]
  ring

/-- Read the first two coefficients of `F a + JF b` from its Euclidean
and symplectic pairings. `g,h,k` are the three entries of `FᵀF`.
The denominator uses the *phase* Gram determinant and the spin `j`. -/
theorem coefficients (g h k j x y z w : ℝ) (gap : 0 < g*k-h^2-j^2) :
    let p := g*x+h*y-j*w
    let q := h*x+k*y+j*z
    let s := j*y+g*z+h*w
    let t := -j*x+h*z+k*w
    (k*p-h*q+j*t)/(g*k-h^2-j^2) = x ∧
    (g*q-h*p-j*s)/(g*k-h^2-j^2) = y := by
  dsimp only
  constructor <;> rw [div_eq_iff gap.ne'] <;> ring

/-- Two solutions of the same symmetric two-coordinate oscillator.
This covers a horizontal row paired with a vertical perturbation. -/
theorem wronskian {x y p q z w u v : ℝ → ℝ} {a b c t : ℝ}
    (dx : HasDerivAt x (p t) t) (dy : HasDerivAt y (q t) t)
    (dp : HasDerivAt p (a*x t + b*y t) t) (dq : HasDerivAt q (b*x t + c*y t) t)
    (dz : HasDerivAt z (u t) t) (dw : HasDerivAt w (v t) t)
    (du : HasDerivAt u (a*z t + b*w t) t) (dv : HasDerivAt v (b*z t + c*w t) t) :
    HasDerivAt (fun s => x s*u s + y s*v s - (p s*z s + q s*w s)) 0 t := by
  apply (((dx.mul du).add (dy.mul dv)).sub ((dp.mul dz).add (dq.mul dw))).congr_deriv
  ring

/-- A short displacement paid for by a second, conserved reading. -/
theorem budget {x y z d : ℝ} (hz : 0 ≤ z)
    (hd : 0 ≤ d) (small : d ≤ 1) (step : z ≤ x + d*(x+y)) :
    z^2 + y^2 ≤ (1+8*d)*(x^2+y^2) := by
  have h₁ := pow_le_pow_left₀ hz step 2
  have h₂ := mul_le_mul_of_nonneg_right (show d^2 ≤ d by nlinarith) (sq_nonneg (x+y))
  have h₃ := mul_nonneg hd (sq_nonneg (x-y))
  nlinarith only [h₁, h₂, h₃, mul_nonneg hd (sq_nonneg x), mul_nonneg hd (sq_nonneg y)]

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The weighted form cannot miss a nonzero vertical direction. -/
theorem positive (F B : P →L[ℝ] E) (A W : E →L[ℝ] P)
    (span : ∀ x, ∃ a b, x = F a + B b)
    (read : ∀ a b, A (F a + B b) = a)
    (dual : ∀ b, W (B b) = b) {R : ℝ} (hr : 0 < R) {x : E} (hx : x ≠ 0) :
    0 < ‖A x‖^2 + (R * ‖W x‖)^2 := by
  obtain ⟨a,b,rfl⟩ := span x
  rw [read]
  by_cases h : a = 0
  · subst a
    simp only [map_zero, zero_add, dual, norm_zero] at hx ⊢
    have hb : b ≠ 0 := fun h => hx (by rw [h, map_zero])
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (mul_pos hr (norm_pos_iff.mpr hb)))
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr h)) (sq_nonneg _)

/-- `F` contains the rotation columns, `B` the complementary columns.
`W` pairs against the rotations and `A` reads their coefficients.
`U` is just one signed physical step. No long product is given. -/
theorem gain (F B : P →L[ℝ] E) (A W A' W' : E →L[ℝ] P) (U : E →L[ℝ] E)
    {N C : ℝ} (hn : 1 ≤ N) (hc : 0 < C)
    (span : ∀ x, ∃ a b, x = F a + B b)
    (read : ∀ a b, A (F a + B b) = a)
    (dual : ∀ b, W (B b) = b)
    (rotation : ∀ a, A' (U (F a)) = a)
    (pairing : ∀ x, W' (U x) = W x)
    (localBound : ∀ b, ‖A' (U (B b))‖ ≤ C*‖b‖)
    (spin : ∀ a, 64*C*N * ‖W (F a)‖ ≤ ‖a‖) (x : E) :
    ‖A' (U x)‖^2 + (64*C*N * ‖W' (U x)‖)^2 ≤
      (1+1/(8*N)) * (‖A x‖^2 + (64*C*N * ‖W x‖)^2) := by
  obtain ⟨a,b,rfl⟩ := span x
  rw [pairing, read]
  have np : 0 < N := by linarith
  have db : 1/(64*N) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  rw [show 1/(8*N) = 8*(1/(64*N)) by ring]
  apply budget (norm_nonneg _) (by positivity) db
  rw [map_add U, map_add A', rotation]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((localBound b).trans ?_))
  have hb : ‖b‖ ≤ ‖W (F a + B b)‖ + ‖W (F a)‖ := by
    simpa only [map_add,dual,add_sub_cancel_left] using
      (norm_sub_le (W (F a + B b)) (W (F a)))
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith only [spin a, mul_le_mul_of_nonneg_left hb (show 0 ≤ 64*C*N by positivity)]

end ThreeBody.TidalFrame

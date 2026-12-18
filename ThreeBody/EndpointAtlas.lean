module

public import ThreeBody.ReturnSource
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-112. Pinned graph refinement. Transport only the error in
the constrained normal quotient. The sample path witnesses a bound;
no list of visits is needed by the fit. -/
@[expose] public section
namespace ThreeBody.EndpointAtlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {δ ε K M : ℝ}

/-- Only the slope of the old graph enters the row. For the true
competitor the short gap is tangent to first order. -/
theorem chord (P C : E →L[ℝ] E) {a : E} {η : ℝ}
    (bend : ‖C a‖ ≤ ε) (slope : ‖C-P‖ ≤ η)
    (small : ‖a‖ ≤ δ) (pos : 0 ≤ η) :
    ‖P a‖ ≤ η*δ + ε := by
  apply (norm_le_norm_sub_add _ (C a)).trans
  rw [norm_sub_rev]
  exact add_le_add (((C-P).le_opNorm a).trans
    (mul_le_mul slope small (norm_nonneg _) pos)) bend

/-- At a true matching pair, `a` is the tested affine expression.
`P` is the frozen vertical projection, `C` the true one, and `Q`
the orthogonal normal-quotient projection at the target. The source
error not captured by `w` contributes only through the constraint
defect, because tangent displacements transport into tangents. -/
theorem match_step (P C Q D : E →L[ℝ] E) {a x y w : E} {η : ℝ}
    (contract : ‖Q‖ ≤ 1) (kill : ∀ u, Q (C u) = Q u)
    (tilt : ‖C-P‖ ≤ η) (pos : 0 ≤ η) (size : ‖a‖ ≤ δ)
    (cut : ‖P a‖ ≤ ε) (linear : ‖(y-D x)-a‖ ≤ ε)
    (leaf : ‖Q (D (x-w))‖ ≤ ε) :
    ‖Q y-Q (D w)‖ ≤ 3*ε + η*δ := by
  have norm (v : E) : ‖Q v‖ ≤ ‖v‖ :=
    (Q.le_opNorm v).trans (by simpa using mul_le_mul_of_nonneg_right contract (norm_nonneg v))
  have diff : ‖C a-P a‖ ≤ η*δ :=
    ((C-P).le_opNorm a).trans (mul_le_mul tilt size (norm_nonneg _) pos)
  have mid : ‖Q a‖ ≤ η*δ + ε := by
    rw [← kill a]
    exact (norm _).trans ((norm_le_norm_sub_add _ _).trans (add_le_add diff cut))
  have decomp : Q y-Q (D w) = (Q ((y-D x)-a) + Q a) + Q (D (x-w)) := by
    simp only [map_sub]
    abel
  rw [decomp]
  apply (norm_add_le ..).trans
  linarith [norm_add_le (Q ((y-D x)-a)) (Q a), (norm _).trans linear]

/-- A vertical vector is recovered from the normal projection up
to its off-kernel component. `C` annihilates the tangent. -/
theorem restore (C : E →L[ℝ] E) {x w t : E}
    (fix : C x = x) (kill : C t = 0) (bound : ‖C‖ ≤ K)
    (small : ‖x-w-t‖ ≤ ε) : ‖x‖ ≤ K*(‖w‖+ε) := by
  have iden : C (w+(x-w-t)) = x := by rw [map_add,map_sub,map_sub,fix,kill]; abel
  calc
    ‖x‖ = ‖C (w+(x-w-t))‖ := by rw [iden]
    _ ≤ _ := (C.le_opNorm _).trans (mul_le_mul bound
      ((norm_add_le ..).trans (add_le_add le_rfl small)) (norm_nonneg _)
      ((norm_nonneg _).trans bound))

/-- Use one suffix for each local defect rather than multiplying
separate growth estimates. Only their actions on this word matter. -/
theorem transport (k : ℕ) (w : ℕ → E) (B T : ℕ → E →L[ℝ] E)
    (hm : 0 ≤ M) (pin : ‖w 0‖ ≤ ε)
    (last : T k (w k) = w k)
    (chain : ∀ i < k, T (i+1) (B i (w i)) = T i (w i))
    (cost : ∀ i ≤ k, ‖T i‖ ≤ M)
    (step : ∀ i < k, ‖w (i+1)-B i (w i)‖ ≤ ε) :
    ‖w k‖ ≤ (k+1 : ℝ)*M*ε := by
  have drift := ReturnSource.sweep (fun i => T i (w i)) k (ε := M*ε) (by
    intro i hi
    rw [dist_comm,dist_eq_norm,← chain i hi,← map_sub]
    exact ((T (i+1)).le_opNorm _).trans
      (mul_le_mul (cost _ hi) (step i hi) (norm_nonneg _) hm))
  have init := ((T 0).le_opNorm _).trans
    (mul_le_mul (cost _ (Nat.zero_le _)) pin (norm_nonneg _) hm)
  rw [last,dist_comm,dist_eq_norm] at drift
  linarith [norm_le_norm_sub_add (w k) (T 0 (w 0))]

omit [NormedSpace ℝ E] in
/-- `x` is the worst chart error, possibly at a face. `y` is the
error at the same point in an interior chart. Only the latter
chart has to contain a nearby sample. -/
theorem refine_bound {x y z u v : E} {A : ℝ}
    (hk : 1 ≤ K) (he : 0 ≤ ε) (ha : ε ≤ A)
    (worst : ‖x‖ ≤ K*(‖u‖+ε))
    (seam : ‖u‖ ≤ ‖y‖+ε) (near : 2*K*‖y-z‖ ≤ ‖x‖)
    (sample : ‖z‖ ≤ K*(‖v‖+ε)) (visit : ‖v‖ ≤ A) :
    ‖x‖ ≤ 8*K^2*A := by
  have kp := zero_le_one.trans hk
  have s : ‖z‖ ≤ K*(2*A) := sample.trans (mul_le_mul_of_nonneg_left (by linarith) kp)
  have a : ‖u‖+ε ≤ ‖y-z‖+K*(2*A)+2*A := by
    linarith [norm_le_norm_sub_add y z]
  have b := worst.trans (mul_le_mul_of_nonneg_left a kp)
  have c := mul_le_mul_of_nonneg_right hk (show 0 ≤ K*A from mul_nonneg kp (he.trans ha))
  linarith

/-- The sample and its path may depend on the worst patch. The
relative interior estimate is needed only above the new error goal. -/
theorem refine (k : ℕ) (w : ℕ → E) (B T : ℕ → E →L[ℝ] E)
    {x y z u : E} (hk : 1 ≤ K) (hm : 1 ≤ M) (he : 0 ≤ ε)
    (pin : ‖w 0‖ ≤ ε) (last : T k (w k) = w k)
    (chain : ∀ i < k, T (i+1) (B i (w i)) = T i (w i))
    (cost : ∀ i ≤ k, ‖T i‖ ≤ M)
    (step : ∀ i < k, ‖w (i+1)-B i (w i)‖ ≤ ε)
    (worst : ‖x‖ ≤ K*(‖u‖+ε)) (seam : ‖u‖ ≤ ‖y‖+ε)
    (near : δ < ‖x‖ → 2*K*‖y-z‖ ≤ ‖x‖)
    (sample : ‖z‖ ≤ K*(‖w k‖+ε))
    (budget : 8*K^2*((k+1 : ℝ)*M*ε) ≤ δ) : ‖x‖ ≤ δ := by
  by_contra! bad
  have visit := transport k w B T (zero_le_one.trans hm) pin last chain cost step
  have ha : ε ≤ (k+1 : ℝ)*M*ε := le_mul_of_one_le_left he
    (one_le_mul_of_one_le_of_one_le (by simp) hm)
  exact bad.not_ge ((refine_bound hk he ha worst seam (near bad) sample visit).trans budget)

end ThreeBody.EndpointAtlas

module

public import ThreeBody.PredictionFlag
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-73. Weighted first exit for a sequence of holomorphic shears.
The weights are chosen before the cell, even for varying coefficients. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget.Flag

variable {R M l p : ℝ} {x : Frame}

structure Fits (l p : ℝ) (x : Frame) : Prop where
  whole : ‖x‖ ≤ p
  normal : ‖x.2‖ ≤ l*p
  offset : ‖x.2.2‖ ≤ l^2*p

theorem start (hl : 0 < l) (small : l ≤ 1) (hx : ‖x‖ ≤ l^3/2) :
    Fits l (l/2) x := by
  have h2 := pow_le_of_le_one hl.le small (by decide : 2 ≠ 0)
  have h3 := pow_le_of_le_one hl.le small (by decide : 3 ≠ 0)
  refine ⟨hx.trans (by linarith),(norm_snd_le x).trans (hx.trans ?_),
    (norm_snd_le x.2).trans ((norm_snd_le x).trans (hx.trans (by ring_nf; exact le_rfl)))⟩
  nlinarith [mul_le_mul_of_nonneg_right h2 hl.le]

theorem advance {f : Frame → Frame} (s : Flag f R M) (hl : 0 < l)
    (small : l ≤ 1) (room : l ≤ R/2) (hp : p ≤ l) (hx : Fits l p x) :
    Fits l (p+2*cost R M*l^2) (f x) := by
  let C := cost R M
  have hc : 0 ≤ C := zero_le_one.trans (cost_ge s.pos s.size)
  have normal : ‖x.2‖ ≤ l^2 :=
    hx.normal.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left hp hl.le)
  have off : ‖x.2.2‖ ≤ l^3 :=
    hx.offset.trans (by rw [pow_succ]; exact mul_le_mul_of_nonneg_left hp (sq_nonneg _))
  have sqn : ‖x.2‖^2 ≤ l^4 := (pow_le_pow_left₀ (norm_nonneg _) normal 2).trans_eq (by ring)
  have h4 : l^4 ≤ l^3 := pow_le_pow_of_le_one hl.le small (by decide)
  have h := hx.whole.trans hp
  have hr := s.pos
  obtain ⟨top,mid,bot⟩ := s.step (a := x.1) (y := x.2)
    ((norm_fst_le _).trans (h.trans (by linarith)))
    ((norm_snd_le _).trans (h.trans room)) ((norm_snd_le _).trans (h.trans small))
  let q := p+2*C*l^2
  have hq : 0 ≤ q := by
    have := (norm_nonneg _).trans hx.whole
    unfold q
    positivity
  have top' : ‖(f x).1‖ ≤ q := by
    apply top.trans
    unfold q
    apply (add_le_add ((norm_fst_le x).trans hx.whole)
      (mul_le_mul_of_nonneg_left normal hc)).trans
    nlinarith [mul_nonneg hc (sq_nonneg l)]
  have bot' : ‖(f x).2.2‖ ≤ l^2*q := by
    apply bot.trans
    apply (add_le_add hx.offset (mul_le_mul_of_nonneg_left sqn hc)).trans
    unfold q
    linarith [show 0 ≤ C*l^4 by positivity]
  have mid' : ‖(f x).2‖ ≤ l*q := by
    refine norm_prod_le_iff.mpr ⟨mid.trans ?_,bot'.trans
      (mul_le_mul_of_nonneg_right (pow_le_of_le_one hl.le small (by decide : 2 ≠ 0)) hq)⟩
    apply (add_le_add ((norm_fst_le x.2).trans hx.normal)
      (mul_le_mul_of_nonneg_left (add_le_add off (sqn.trans h4)) hc)).trans
    unfold q
    exact le_of_eq (by ring)
  exact ⟨norm_prod_le_iff.mpr ⟨top',mid'.trans (mul_le_of_le_one_left hq small)⟩,mid',bot'⟩

def width (R M : ℝ) := min (R/2) (1/(4*cost R M))

theorem width_pos (hr : 0 < R) (hm : 1 ≤ M) : 0 < width R M := by
  have := zero_lt_one.trans_le (cost_ge hr hm)
  unfold width
  positivity

/-- No bound on past iterates is assumed. The chart is used only
inside its uniform radius, even though the functions are total. -/
theorem control {N : ℝ} (hn : 1 ≤ N) (hr : 0 < R) (hm : 1 ≤ M)
    {u : ℕ → Frame} {f : ℕ → Frame → Frame} (flags : ∀ j, Flag (f j) R M)
    (init : ‖u 0‖ ≤ (width R M/N)^3/2) (step : ∀ j, u (j+1) = f j (u j))
    {i : ℕ} (hi : (i:ℝ) ≤ N) : ‖u i‖ ≤ R := by
  let l := width R M/N
  let C := cost R M
  have hc : 1 ≤ C := cost_ge hr hm
  have hn' := zero_lt_one.trans_le hn
  have hl : 0 < l := div_pos (width_pos hr hm) hn'
  have le : l ≤ width R M := div_le_self (width_pos hr hm).le hn
  have room : l ≤ R/2 := le.trans (min_le_left ..)
  have hC : 0 < 4*C := by linarith
  have cap : width R M ≤ 1/(4*C) := min_le_right ..
  have small : l ≤ 1 := le.trans (cap.trans ((div_le_one hC).mpr (by linarith)))
  let q := fun j : ℕ => l/2 + j*(2*C*l^2)
  have bound (j : ℕ) (hj : (j:ℝ) ≤ N) : q j ≤ l := by
    have limit : N*l*(4*C) ≤ 1 := by
      rw [show N*l = width R M by unfold l; field_simp]
      exact (le_div_iff₀ hC).mp cap
    have pos : 0 < C := by linarith
    unfold q
    linarith [mul_le_mul_of_nonneg_right limit hl.le,
      mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ 2*C*l^2)]
  have all : Fits l (q i) (u i) := by
    induction i with
    | zero => simpa [q] using start hl small init
    | succ j ih =>
      have hj : (j:ℝ) ≤ N := by push_cast at hi; linarith
      rw [step,show q (j+1) = q j + 2*C*l^2 by unfold q; push_cast; ring]
      exact advance (flags j) hl small room (bound j hj) (ih hj)
  exact all.whole.trans ((bound i hi).trans (room.trans (by linarith)))

end ThreeBody.PredictionTarget.Flag

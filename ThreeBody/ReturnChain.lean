module

public import ThreeBody.ReturnStrip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! TB-80 / R18 v3. Distortion of normalized rank-one products and
counting a phase arc on the *initial* grid, without equidistribution. -/
@[expose] public section
noncomputable section
namespace ThreeBody.ReturnChain
open Finset

/-- In a basis adapted to the limiting projection, divide each step by
its scalar multiplier. `x` is the transmitted component and `y` the
transverse one. A row error is measured in the maximum norm. -/
theorem product {x y : ℕ → ℝ} {N : ℕ} {ε : ℝ}
    (he : 0 ≤ ε) (budget : N * ε ≤ 1/20)
    (start : x 0 = 1) (side : |y 0| ≤ 1)
    (step : ∀ i < N, max |x (i+1) - x i| |y (i+1)| ≤ ε * max |x i| |y i|) :
    ∀ i ≤ N, |x i - 1| ≤ 2 * i * ε ∧ max |x i| |y i| ≤ 2 := by
  intro i hi
  induction i with
  | zero =>
    rw [start]
    constructor
    · simp
    · exact max_le (by norm_num) (by linarith)
  | succ i ih =>
    obtain ⟨err, bound⟩ := ih (Nat.le_of_succ_le hi)
    have h := (step i hi).trans (mul_le_mul_of_nonneg_left bound he)
    have small : ((i+1 : ℕ) : ℝ) * ε ≤ 1/20 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi : ((i+1 : ℕ) : ℝ) ≤ N) he).trans budget
    obtain ⟨dx,dy⟩ := max_le_iff.mp h
    have next : |x (i+1) - 1| ≤ 2 * ((i+1 : ℕ) : ℝ) * ε := by
      rw [Nat.cast_succ]
      linarith [abs_sub_le (x (i+1)) (x i) 1]
    refine ⟨next, max_le ?_ ?_⟩
    · rw [abs_le] at next ⊢
      constructor <;> linarith
    · rw [Nat.cast_succ] at small
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) he]

/-- One unit of progress per turn, made entirely inside a smaller
subarc. The gap on each side allows a discrete step. -/
def ramp (x : ℝ) : ℝ :=
  (⌊x⌋ : ℝ) + min 1 (max 0 (8 * (x - ⌊x⌋) - 3/2))

def hit (x : ℝ) : Prop := 1/8 ≤ x - ⌊x⌋ ∧ x - ⌊x⌋ ≤ 3/8

theorem ramp_bound (x : ℝ) : |ramp x - x| ≤ 1 := by
  have lo := Int.floor_le x
  have hi := Int.lt_floor_add_one x
  unfold ramp
  rw [abs_le]
  constructor
  · linarith [le_min (by norm_num : (0:ℝ) ≤ 1)
      (le_max_left (0:ℝ) (8 * (x - ⌊x⌋) - 3/2))]
  · linarith [min_le_left (1:ℝ) (max 0 (8 * (x - ⌊x⌋) - 3/2))]

theorem ramp_step {x y : ℝ} (inc : x ≤ y) (gap : y-x ≤ 1/16) :
    ramp y - ramp x ≤ 8 * (y-x) ∧ (¬ hit x → ramp y = ramp x) := by
  have lo := Int.floor_le x
  have hi := Int.lt_floor_add_one x
  have ly := Int.floor_le y
  by_cases eq : ⌊x⌋ = ⌊y⌋
  · unfold ramp hit
    rw [← eq]
    constructor
    · simp only [min_def, max_def]
      split_ifs <;> linarith
    · intro h
      by_cases early : 1/8 ≤ x - (⌊x⌋ : ℝ)
      · have late : 3/8 < x - (⌊x⌋ : ℝ) := lt_of_not_ge (fun h' => h ⟨early,h'⟩)
        rw [min_eq_left (le_max_of_le_right (by linarith)),
          min_eq_left (le_max_of_le_right (by linarith))]
      · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  · have up : ⌊x⌋ + 1 ≤ ⌊y⌋ := Int.add_one_le_of_lt (lt_of_le_of_ne (Int.floor_mono inc) eq)
    have dn : ⌊y⌋ < ⌊x⌋ + 2 := by
      have : (⌊y⌋ : ℝ) < (⌊x⌋ : ℝ) + 2 := by linarith
      exact_mod_cast this
    have e : (⌊y⌋ : ℝ) = (⌊x⌋ : ℝ) + 1 := by
      exact_mod_cast (show ⌊y⌋ = ⌊x⌋ + 1 by omega)
    have flat : ramp y = ramp x := by
      unfold ramp
      rw [e, max_eq_left (by linarith), min_eq_right (by norm_num),
        min_eq_left (le_max_of_le_right (by linarith))]
      ring
    exact ⟨by rw [flat]; linarith, fun _ => flat⟩

/-- A sweep of four turns suffices. Neither the initial phase nor the
integer part of any subsequent phase has to be specified. -/
theorem fraction (f : ℕ → ℝ) (N : ℕ) {h : ℝ} (pos : 0 < h)
    (fine : 4*h ≤ 1/16) (long : 4 ≤ N*h)
    (steps : ∀ i < N, h ≤ f (i+1) - f i ∧ f (i+1) - f i ≤ 4*h) :
    ∃ G : Finset ℕ, G ⊆ range N ∧ (N : ℝ)/64 ≤ G.card ∧ ∀ i ∈ G, hit (f i) := by
  classical
  let G := (range N).filter fun i => hit (f i)
  have dist : (N : ℝ)*h ≤ f N - f 0 := by
    rw [← sum_range_sub f N]
    simpa using (sum_le_sum (s := range N) (f := fun _ => h)
      (g := fun i => f (i+1) - f i) (fun i hi => (steps i (mem_range.mp hi)).1))
  have gain : ramp (f N) - ramp (f 0) ≤ G.card * (32*h) := by
    rw [← sum_range_sub (fun i => ramp (f i)) N]
    calc
      _ ≤ ∑ i ∈ range N, if hit (f i) then 32*h else 0 := by
        apply sum_le_sum
        intro i hi
        obtain ⟨a,b⟩ := steps i (mem_range.mp hi)
        obtain ⟨c,d⟩ := ramp_step (x := f i) (y := f (i+1)) (by linarith) (b.trans fine)
        by_cases yes : hit (f i)
        · simp only [yes, ↓reduceIte]
          linarith
        · simp [yes, d yes]
      _ = _ := by rw [← sum_filter]; simp [G]
  refine ⟨G, filter_subset _ _, ?_, fun _ hi => (mem_filter.mp hi).2⟩
  apply le_of_mul_le_mul_right _ pos
  linarith [(abs_le.mp (ramp_bound (f N))).1, (abs_le.mp (ramp_bound (f 0))).2]

end ThreeBody.ReturnChain

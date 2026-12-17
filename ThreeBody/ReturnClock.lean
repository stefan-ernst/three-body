module

public import ThreeBody.SpatialPrediction
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Random access in physical time to a compressed sequence of returns.
Only the finite code and rational times are inputs to `jump`. The real
return dates and the expanded word occur exclusively in the specification. -/
@[expose] public section
namespace ThreeBody.ReturnClock
open Set

variable {w : ℕ}

structure Code (w : ℕ) where
  root : Fin w
  left : Fin w → Fin w
  right : Fin w → Fin w
  span : Vector ℚ w

/-- One materialized vector per level. No recursive evaluation of a
duration on demand: that would visit every earlier return. -/
inductive Book (w : ℕ) where
  | base (spans : Vector ℚ w)
  | layer (spans : Vector ℚ w) (below : Book w)

def Book.time (b : Book w) (a : Fin w) : ℚ :=
  match b with
  | .base v | .layer v _ => v[a.val]

namespace Code
variable (c : Code w)

def build : ℕ → Book w
  | 0 => .base c.span
  | d+1 =>
    let b := build d
    .layer (Vector.ofFn fun a => b.time (c.left a) + b.time (c.right a)) b

def seek : Book w → Fin w → ℚ → Fin w × ℚ
  | .base v, a, t => (a, t / v[a.val])
  | .layer _ b, a, t =>
    let h := b.time (c.left a)
    if t ≤ h then seek b (c.left a) t else seek b (c.right a) (t-h)

/-- Evaluate just one leaf, with phase in [0,1]. A boundary is assigned
to the left leaf. `none` means the table does not cover the query. -/
def jump (d : ℕ) (t : ℚ) (readout : Fin w → ℚ → ℚ) : Option ℚ :=
  let b := c.build d
  if 0 ≤ t ∧ t ≤ b.time c.root then
    let p := c.seek b c.root t
    some (readout p.1 p.2)
  else none

theorem time_step (d : ℕ) (a : Fin w) :
    (c.build (d+1)).time a =
      (c.build d).time (c.left a) + (c.build d).time (c.right a) := by
  simp [build,Book.time]

theorem coverage {m : ℚ} (floor : ∀ a : Fin w, m ≤ c.span[a.val])
    (d : ℕ) (a : Fin w) : 2^d * m ≤ (c.build d).time a := by
  induction d generalizing a with
  | zero => simpa [build,Book.time] using floor a
  | succ d ih =>
    rw [time_step,pow_succ]
    linarith only [ih (c.left a),ih (c.right a)]

/-- `s` labels the actual segments; `τ` is their true boundary clock.
Occurrences of the same label need not have identical durations. -/
structure Tracks (s : ℕ → Fin w) (τ : ℕ → ℝ) (ε : ℝ) : Prop where
  positive : ∀ a : Fin w, 0 < c.span[a.val]
  start : s 0 = c.root
  even : ∀ i, s (2*i) = c.left (s i)
  odd : ∀ i, s (2*i+1) = c.right (s i)
  origin : τ 0 = 0
  rising : StrictMono τ
  error : ∀ i, |τ (i+1) - τ i - (c.span[(s i).val] : ℝ)| ≤ ε

namespace Tracks
variable {c} {s : ℕ → Fin w} {τ : ℕ → ℝ} {ε : ℝ}
  (h : c.Tracks s τ ε)
include h

theorem positive_time (d : ℕ) (a : Fin w) : 0 < (c.build d).time a := by
  induction d generalizing a with
  | zero => exact h.positive a
  | succ d ih => rw [time_step]; exact add_pos (ih _) (ih _)

omit h in
private theorem split (d i : ℕ) :
    i * 2^(d+1) = 2*i * 2^d ∧ (i+1) * 2^(d+1) = (2*i+1+1) * 2^d := by
  constructor <;> ring

theorem elapsed (d i : ℕ) :
    |τ ((i+1)*2^d) - τ (i*2^d) - ((c.build d).time (s i) : ℝ)| ≤ 2^d * ε := by
  induction d generalizing i with
  | zero => simpa [build,Book.time] using h.error i
  | succ d ih =>
    obtain ⟨l,r⟩ := split d i
    rw [time_step,← h.even,← h.odd,Rat.cast_add,l,r,pow_succ]
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (ih (2*i)),abs_le.mp (ih (2*i+1))]

/-- At the selected phase there is a genuine nearby physical instant.
We do not claim that the selected segment contains the true target. -/
theorem locate (d i : ℕ) {t : ℚ} (ht : 0 ≤ t) (hi : t ≤ (c.build d).time (s i)) :
    ∃ j : ℕ, ∃ u : ℚ, c.seek (c.build d) (s i) t = (s j,u) ∧ u ∈ Icc (0:ℚ) 1 ∧
      |τ j + (u:ℝ)*(τ (j+1)-τ j) - (τ (i*2^d) + t)| ≤ 2^d * ε := by
  have he : 0 ≤ ε := (abs_nonneg _).trans (h.error 0)
  induction d generalizing i t with
  | zero =>
    let a := c.span[(s i).val]
    have ha : 0 < a := h.positive _
    have low := div_nonneg ht ha.le
    have high : t/a ≤ 1 := (div_le_one ha).mpr hi
    refine ⟨i,t/a,rfl,⟨low,high⟩,?_⟩
    have hl : 0 ≤ ((t/a:ℚ):ℝ) := by exact_mod_cast low
    have hh : ((t/a:ℚ):ℝ) ≤ 1 := by exact_mod_cast high
    have eql : ((t/a:ℚ):ℝ)*a = t := by exact_mod_cast div_mul_cancel₀ t ha.ne'
    simp only [pow_zero,mul_one,one_mul]
    have err : |τ (i+1)-τ i-(a:ℝ)| ≤ ε := h.error i
    rw [show τ i + ((t/a:ℚ):ℝ)*(τ (i+1)-τ i) - (τ i + t) =
      ((t/a:ℚ):ℝ)*(τ (i+1)-τ i-a) by linarith only [eql],abs_mul,abs_of_nonneg hl]
    exact (mul_le_of_le_one_left (abs_nonneg _) hh).trans err
  | succ d ih =>
    have ne : 0 ≤ (2:ℝ)^d * ε := by positivity
    rw [time_step] at hi
    rw [build,seek,(split d i).1,pow_succ]
    split
    next left =>
      rw [← h.even] at left ⊢
      obtain ⟨j,u,eq,hu,err⟩ := ih (2*i) ht left
      exact ⟨j,u,eq,hu,by linarith only [ne,err]⟩
    next right =>
      have lo := sub_nonneg.mpr (le_of_not_ge right)
      have up := sub_le_iff_le_add'.mpr hi
      rw [← h.even] at lo up ⊢
      rw [← h.odd] at up ⊢
      obtain ⟨j,u,eq,hu,err⟩ := ih (2*i+1) lo up
      refine ⟨j,u,eq,hu,?_⟩
      rw [Rat.cast_sub] at err
      rw [abs_le]
      constructor <;> linarith only [abs_le.mp err,abs_le.mp (h.elapsed d (2*i))]

theorem jump_error {t : ℚ} {d : ℕ} (ht : 0 ≤ t) (hi : t ≤ (c.build d).time c.root)
    {f : ℝ → ℝ} {K η : ℝ} (hk : 0 ≤ K)
    (lip : ∀ x ≥ 0, ∀ y ≥ 0, |f x - f y| ≤ K * |x-y|)
    {readout : Fin w → ℚ → ℚ}
    (localError : ∀ j, ∀ u ∈ Icc (0:ℚ) 1,
      |(readout (s j) u : ℝ) - f (τ j + (u:ℝ)*(τ (j+1)-τ j))| ≤ η) :
    ∃ q, c.jump d t readout = some q ∧ |(q:ℝ) - f t| ≤ η + K * (2^d * ε) := by
  obtain ⟨j,u,eq,hu,err⟩ := h.locate d 0 ht (h.start.symm ▸ hi)
  rw [h.start] at eq
  rw [zero_mul,h.origin,zero_add] at err
  refine ⟨readout (s j) u,by simp [jump,ht,hi,eq],?_⟩
  have a := h.rising.monotone (Nat.zero_le j)
  rw [h.origin] at a
  have b : 0 ≤ (u:ℝ) := by exact_mod_cast hu.1
  have hc := add_nonneg a (mul_nonneg b (sub_nonneg.mpr (h.rising.monotone (Nat.le_succ j))))
  exact (abs_sub_le _ _ _).trans (add_le_add (localError j u hu)
    ((lip _ hc _ (by exact_mod_cast ht)).trans (mul_le_mul_of_nonneg_left err hk)))

/-- A bound on Cartesian speeds suffices for the labeled distance clock.
No derivative of a local decoder or correct return-index test is needed. -/
theorem distance {t : ℚ} {d : ℕ} {m : Body → ℝ} {x v : Path 3} {V η : ℝ}
    (ht : 0 ≤ t) (hi : t ≤ (c.build d).time c.root)
    (sol : Solves m (Ici 0) x v) (hv : 0 ≤ V)
    (speed : ∀ u ≥ 0, ∀ i k, |v u i k| ≤ V)
    (a b : Body) {readout : Fin w → ℚ → ℚ}
    (localError : ∀ j, ∀ u ∈ Icc (0:ℚ) 1,
      let z := τ j + (u:ℝ)*(τ (j+1)-τ j)
      |(readout (s j) u : ℝ) - separation (x z a) (x z b)| ≤ η) :
    ∃ q, c.jump d t readout = some q ∧
      |(q:ℝ) - separation (x t a) (x t b)| ≤ η + 4*V * (2^d * ε) := by
  apply h.jump_error (f:=fun z => separation (x z a) (x z b)) ht hi
    (by positivity) _ localError
  intro u hu z hz
  rw [mul_assoc]
  apply Spatial.change_bound _ _ _ _ (by positivity)
  intro i k
  have est := (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t h => (sol.velocity t h i k).hasDerivWithinAt)
    (fun t h => by simpa only [Real.norm_eq_abs] using speed t h i k) hz hu
  simpa only [Real.norm_eq_abs] using est

end Tracks
end Code
end ThreeBody.ReturnClock

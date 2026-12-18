module
public import ThreeBody.BlockRun
public import ThreeBody.BlockCheck
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-70. No real radical oracle. Take an integer square root after
scaling the *inverse squared* separation. -/
@[expose] public section
namespace ThreeBody.BlockLearn
open BlockArc BlockCheck

def radical (p : ℕ) (q : ℚ) : ℚ := (Nat.sqrt ⌊(2^p)^2 * q⁻¹⌋₊ : ℚ) / 2^p

theorem radical_error (p : ℕ) (q : ℚ) (hq : 0 < q) :
    |(radical p q:ℝ) - (Real.sqrt (q:ℝ))⁻¹| ≤ ulp p := by
  let z : ℚ := (2^p)^2 * q⁻¹
  let m := Nat.sqrt ⌊z⌋₊
  have lower : (m:ℚ)^2 ≤ z :=
    le_trans (by exact_mod_cast Nat.sqrt_le' ⌊z⌋₊) (Nat.floor_le (by unfold z; positivity))
  have upper : z < ((m:ℚ)+1)^2 :=
    (Nat.floor_lt (by unfold z; positivity)).mp (Nat.lt_succ_sqrt' ⌊z⌋₊) |>.trans_le
      (by push_cast; exact le_rfl)
  have eq : Real.sqrt (z:ℝ) = 2^p * (Real.sqrt (q:ℝ))⁻¹ := by
    simp only [z,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_inv,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity : (0:ℝ) ≤ 2^p),Real.sqrt_inv]
  have l : (m:ℝ) ≤ Real.sqrt (z:ℝ) :=
    (Real.le_sqrt (by positivity) (by unfold z; positivity)).mpr (by exact_mod_cast lower)
  have u : Real.sqrt (z:ℝ) ≤ m+1 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast upper.le⟩
  rw [eq] at l u
  change |((↑m / 2^p:ℚ):ℝ) - _| ≤ _
  push_cast
  rw [ulp,abs_le,← neg_div]
  have hd : (0:ℝ) < 2^p := by positivity
  constructor
  · rw [le_sub_iff_add_le,div_add' _ _ _ hd.ne',div_le_div_iff_of_pos_right hd]
    linarith
  · rw [sub_le_iff_le_add,div_add' _ _ _ hd.ne',div_le_div_iff_of_pos_right hd]
    linarith

def launch (q : Query) (bits : ℕ) : Start := BlockTrain.Net.tabulate fun
  | .inl i => chop bits (physical q.x q.v i)
  | .inr e => radical bits (q.square (left e) (right e))

theorem launch_error (q : Query) (bits : ℕ) (apart : ∀ i j, i ≠ j → 0 < q.square i j)
    (j : Coord) :
    |(launch q bits j:ℝ) - graph q.input.p q.input.v j| ≤ ulp bits := by
  rw [launch,BlockTrain.Net.tabulate_eq]
  rcases j with (⟨i,k⟩|⟨i,k⟩)|e
  · exact chop_error bits (q.x i k)
  · exact chop_error bits (q.v i k)
  · rw [graph,square_eq]
    exact radical_error bits _ (apart _ _ (by fin_cases e <;> decide))

end ThreeBody.BlockLearn

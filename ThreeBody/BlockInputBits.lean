module
public import ThreeBody.BlockTraceBits
public import ThreeBody.BlockAttempt
import Mathlib.Tactic.Positivity

/-! TB-70. Rational query sizes and the integer square-root seed.
The bounds also cover a zero squared distance, since the bad branches
still have to be costed before rejection. -/
@[expose] public section
namespace ThreeBody.BlockLearn
open BlockArc BlockCheck
variable {h k : ℕ} {x : ℚ}

namespace Bits
theorem nat {j : ℕ} (hj : j ≤ 2^h) : Bits h j :=
  ⟨by simpa using hj,by simp [Nat.one_le_two_pow]⟩
theorem two (p : ℕ) : Bits p (2^p) := by
  simpa using nat (le_refl ((2:ℕ)^p))
theorem pow (hx : Bits h x) (p : ℕ) : Bits (h*p) (x^p) := by
  constructor
  · rw [Rat.num_pow,Int.natAbs_pow,pow_mul]
    exact Nat.pow_le_pow_left hx.num _
  · rw [Rat.den_pow,pow_mul]
    exact Nat.pow_le_pow_left hx.den _
theorem inv (hx : Bits h x) : Bits h x⁻¹ := by
  simpa using (one 0).div hx
theorem absolute (hx : Bits h x) : Bits h |x| := by
  rcases abs_choice x with e|e
  · rwa [e]
  · rw [e]; exact hx.neg
theorem floor (hx : Bits h x) : ⌊x⌋₊ ≤ 2^h := by
  apply Nat.floor_le_of_le
  push_cast
  exact (le_abs_self _).trans hx.mag
theorem chopped (hx : Bits h x) (p : ℕ) : Bits (h+1+p) (chop p x) :=
  (chop_grid hx.mag _).bits (by positivity) le_rfl
theorem root (hx : Bits h x) (p : ℕ) : Bits (p*2+h+p) (radical p x) :=
  (nat ((Nat.sqrt_le_self _).trans (((two p).pow 2).mul hx.inv).floor)).div (two _)
end Bits

structure InputBits (q : Query) (h : ℕ) : Prop where
  mass : ∀ i, Bits h (q.m i)
  pos : ∀ i j, Bits h (q.x i j)
  vel : ∀ i j, Bits h (q.v i j)
  date : Bits h q.T

namespace InputBits
variable {q : Query}
def squareSize (h : ℕ) := 3*((h+h+1)*2+1)
def seed (h p : ℕ) := h+1+p+(p*2+squareSize h+p)

theorem square (m : InputBits q h) (i j : Body) :
    Bits (squareSize h) (q.square i j) := by
  simpa only [Finset.card_univ,Fintype.card_fin,Body,squareSize,Query.square] using
    Bits.sum Finset.univ _ (fun k _ => ((m.pos j k).sub (m.pos i k)).pow 2)

theorem launch_bits (m : InputBits q h) (p : ℕ) (i : Coord) :
    Bits (seed h p) (launch q p i) := by
  rw [launch,BlockTrain.Net.tabulate_eq]
  rcases i with (⟨i,j⟩|⟨i,j⟩)|e
  · exact ((m.pos i j).chopped p).mono (Nat.le_add_right _ _)
  · exact ((m.vel i j).chopped p).mono (Nat.le_add_right _ _)
  · exact ((m.square _ _).root p).mono (Nat.le_add_left _ _)

theorem sign (q : Query) : Bits 0 q.σ := by
  unfold Query.σ
  split
  · exact (Bits.one _).neg
  · exact Bits.one _

end InputBits
end ThreeBody.BlockLearn

module

public import ThreeBody.PredictionInterval
public import ThreeBody.BlockOutput
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-73. From mathematical horizon data to the first checked binary
answer. The grid depth and the maximum reduced input height are different
parameters. Only the latter is used in TB-70's scheduling proof. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockLearn BlockCheck BlockArc Polynomial

def height (h B : ℕ) := 3*(h+B)+2*h+4

structure Fixed (μ : ℚ) (a : Anchor) (h : ℕ) : Prop where
  scale : Bits h μ
  cube : ‖origin a‖ + 1 ≤ (2:ℝ)^h

theorem fixed (μ : ℚ) (a : Anchor) : ∃ h, Fixed μ a h := by
  obtain ⟨n,hn⟩ := exists_nat_gt (‖origin a‖ + 1)
  let h := n + μ.num.natAbs + μ.den
  have bound : h ≤ 2^h := Nat.lt_two_pow_self.le
  refine ⟨h,⟨⟨le_trans ?_ bound,le_trans ?_ bound⟩,hn.le.trans ?_⟩⟩
  · unfold h; omega
  · unfold h; omega
  · exact_mod_cast (show n ≤ 2^h from le_trans (by unfold h; omega) bound)

variable {μ T : ℚ} {a : Anchor} {B h p : ℕ} {y : Launch}

theorem Fixed.relative_bits (f : Fixed μ a h) (inside : embed y ∈ box a)
    (grid : dyadic B y) (k : Fin 12) : Bits (h+B) (y k) := by
  apply Grid.bits (d := 2^B) _ (by positivity) le_rfl
  constructor
  · obtain ⟨z,hz⟩ := grid k
    have hd := Rat.den_dvd z ((2:ℤ)^B)
    rw [Rat.divInt_eq_div] at hd
    rw [hz]
    apply Int.natCast_dvd_natCast.mp
    simpa using hd
  · have bounds : origin a k ≤ (y k:ℝ) ∧ (y k:ℝ) < origin a k + 1 := inside k trivial
    have le := norm_le_pi_norm (origin a) k
    rw [Real.norm_eq_abs] at le
    have e : |(y k:ℝ)| ≤ 2^h := by
      obtain ⟨hl,hu⟩ := abs_le.mp le
      exact abs_le.mpr ⟨by linarith [f.cube],by linarith [f.cube]⟩
    exact_mod_cast e

theorem Fixed.center_bits (f : Fixed μ a h) (inside : embed y ∈ box a)
    (grid : dyadic B y) (b : Fin 2) (i k : Body) :
    Bits (height h B) (centered μ y b i k) := by
  let u := fun j => y (index ((b,j),k))
  have row (j) : Bits (h+B) (u j) := f.relative_bits inside grid _
  have two : Bits 1 2 := by constructor <;> decide
  have base := (f.scale.neg.mul ((row 0).add (row 1))).div
    ((Bits.one 0).add (two.mul f.scale))
  fin_cases i
  · exact base.mono (by unfold height; omega)
  · exact ((row 0).add base).mono (by unfold height; omega)
  · exact ((row 1).add base).mono (by unfold height; omega)

theorem Fixed.promised (f : Fixed μ a h) (hm : 0 < μ) (inside : embed y ∈ box a)
    (grid : dyadic B y) {r d : ℕ}
    (apart : ∀ i j, i ≠ j → 0 < (query μ y T p).square i j)
    (theory : ∀ t, (Uniform.inputSize B (query μ y T p)+4)^d ≤ t →
      Uniform.Horizon (query μ y T p) r t) :
    Uniform.Promised r d (height h B) (query μ y T p) := by
  refine ⟨?_,f.center_bits inside grid 0,f.center_bits inside grid 1,?_,apart,?_⟩
  · intro i
    fin_cases i
    · exact Bits.one _
    · exact f.scale.mono (by unfold height; omega)
    · exact f.scale.mono (by unfold height; omega)
  · intro i
    fin_cases i <;> first | exact hm | exact one_pos
  · intro t ht
    exact theory t ((Nat.pow_le_pow_left (by unfold Uniform.inputSize height; omega) d).trans ht)

private theorem same_first {q : Query} {i j : ℕ}
    (a : Search.First q 0 i) (b : Search.First q 0 j) : i = j := by
  rcases lt_trichotomy i j with lt|eq|gt
  · exact absurd ((b.skipped i (Nat.zero_le _) lt).symm.trans a.accepted) (by simp)
  · exact eq
  · exact absurd ((a.skipped j (Nat.zero_le _) gt).symm.trans b.accepted) (by simp)

/-- One polynomial chosen before depth and query. The independent
time and cumulative length proofs must refer to the same stopping index. -/
theorem paid_query (A : Algorithm) (h r d : ℕ) :
    ∃ Q : ℕ[X], ∀ (B : ℕ) (q : Query), Uniform.Promised r d (height h B) q →
      ∃ c, PaidQuery A Q B q c := by
  obtain ⟨P,machine⟩ := A.engine.compose A.implements r d
  obtain ⟨W,wire⟩ := Binary.written r d
  let R := P + (22*(4*X+7)+(X+1)) + W
  refine ⟨R.comp (3*X+C (5*h+4)),?_⟩
  intro B q good
  let N := Uniform.inputSize (height h B) q
  obtain ⟨j,res,run⟩ := machine _ q good
  obtain ⟨k,other,_,bytes⟩ := wire _ q good
  obtain rfl := same_first res.1 other.1
  refine ⟨_,res.1.accepted,j,P.eval N,res.1,rfl,run,?_⟩
  have linear (x : ℕ) : (3*X+C (5*h+4)).eval x = 3*x+(5*h+4) := by
    simp only [eval_add,eval_mul,eval_ofNat,eval_X,eval_C]
  rw [eval_comp,linear]
  have size : N ≤ 3*Uniform.inputSize B q + (5*h+4) := by
    unfold N Uniform.inputSize height
    omega
  apply le_trans _ (Binary.Engine.monotone R size)
  have input : Binary.query.len q ≤ 22*(4*N+7)+(N+1) :=
     (Binary.query_len good.bits).trans (Nat.add_le_add_left (by unfold N Uniform.inputSize; omega) _)
  simp only [R,eval_add,eval_mul,eval_ofNat,eval_X,eval_one]
  exact Nat.add_le_add (Nat.add_le_add le_rfl input) bytes

theorem paid_search (A : Algorithm) (h r d : ℕ) :
    ∃ Q : ℕ[X], ∀ (B : ℕ) (μ : ℚ) (y : Launch) (T : ℚ) (p : ℕ),
      Uniform.Promised r d (height h B) (query μ y T p) →
      ∃ c, Paid A Q B μ y T p c := by
  obtain ⟨Q,run⟩ := paid_query A h r d
  exact ⟨Q,fun B μ y T p => run B (query μ y T p)⟩

end ThreeBody.PredictionTarget

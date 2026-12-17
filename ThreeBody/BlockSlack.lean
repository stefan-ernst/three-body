module
public import ThreeBody.BlockCheck
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-69. Sufficient per-coefficient bounds for the constructor.
These are implications, not extra checks performed by the verifier. -/
@[expose] public section
namespace ThreeBody.BlockCheck
open BlockArc BlockTrain BlockTrain.Poly BlockColumns
variable {n : ℕ}

theorem encode (w : Fin n → Bit) : ∃ i < 2^n, binary n i = w := by
  induction n with
  | zero => exact ⟨0,by simp,Subsingleton.elim _ _⟩
  | succ n ih =>
    obtain ⟨i,hi,h⟩ := ih (Fin.tail w)
    refine ⟨(w 0).val + 2*i,by rw [pow_succ]; omega,?_⟩
    rw [binary,show ((w 0).val+2*i)/2 = i by omega,h]
    have e : (⟨((w 0).val+2*i)%2,by omega⟩ : Bit) = w 0 := Fin.ext (by simp; omega)
    rw [e,Fin.cons_self_tail]

theorem addresses (w : Word n) :
    ∃ i < 2^n, ∃ j < 2^n, ∃ k < 2^n, word n i j k = w := by
  obtain ⟨i,hi,a⟩ := encode (fun l => (w l).1)
  obtain ⟨j,hj,b⟩ := encode (fun l => (w l).2.1)
  obtain ⟨k,hk,d⟩ := encode (fun l => (w l).2.2)
  exact ⟨i,hi,j,hj,k,hk,by funext l; rw [word,a,b,d]⟩

/-- A third address allows a predecessor check. Paying for all three
even on two-address tests costs only `3n/2` bits in the norm. -/
def Small (p : Poly n) (b : ℚ) : Prop :=
  0 ≤ b ∧ ∀ i < 2^n, ∀ j ≤ i, ∀ k < 2^n, ∀ e ∈ keys p,
    (8:ℚ)^n * ((keys p).card : ℚ)^2 * ((coeff e p).read (word n i j k))^2 ≤ b^2

def Match (p : Poly n) : Prop :=
  ∀ i < 2^n, ∀ k < i, ∀ e ∈ keys (sub (boundary p true) (boundary p false)),
    (coeff e (sub (boundary p true) (boundary p false))).read (word n i (k+1) k) = 0

theorem Small.tested {p : Poly n} {b : ℚ} (h : Small p b) : test order p b = true := by
  apply decide_eq_true
  refine ⟨h.1,fun e he => ?_⟩
  rw [Net.energy_eq,Finset.mul_sum]
  have hn : (0:ℚ) < 8^n := by positivity
  apply (Finset.sum_le_sum (g := fun _ => b^2 / 8^n) ?_).trans
  · have card : Fintype.card (Word n) = 8^n := by
      simp [Word,Digit,Bit]
    rw [Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul]
    push_cast
    exact (mul_div_cancel₀ _ hn.ne').le
  intro w _
  obtain ⟨i,hi,j,hj,k,hk,rfl⟩ := addresses w
  rw [Net.read_times,order,read_le _ _ _ hi hj]
  by_cases le : j ≤ i
  · simp only [Fin.val_zero,Nat.add_zero,ite_eq_left le,one_mul]
    rw [le_div_iff₀' hn,← mul_assoc]
    exact h.2 i hi j le k hk e he
  · simp [le]
    positivity

theorem Match.tested {p : Poly n} (h : Match p) : joins p = true := by
  apply decide_eq_true
  refine ⟨le_rfl,fun e he => ?_⟩
  rw [Net.energy_eq,Finset.sum_eq_zero,mul_zero,sq,zero_mul]
  intro w _
  obtain ⟨i,hi,j,hj,k,hk,rfl⟩ := addresses w
  rw [Net.read_times,neighbor,Net.read_times,order,read_le _ _ _ hi hj,read_next _ _ _ hj hk]
  by_cases next : k+1 = j
  · subst j
    by_cases lt : k < i
    · simp [h i hi k lt e he]
    · simp [show ¬ k+1 ≤ i by omega]
  · simp [next]

def Slack (q : Query) (c : Candidate) : Prop :=
  (∀ l, Match (line (c.cores.Y l))) ∧
  (∀ l b, Match (pair (c.cores.K l b))) ∧
  (∀ l, Small (c.cores.defect q.m q.σ c.rate c.r l) c.B) ∧
  (∀ l b, Small (pair (c.cores.K l b)) (c.M/21)) ∧
  (∀ l b, Small (c.cores.backward c.rate l b) (c.ε/21)) ∧
  (∀ l b, Small (c.cores.diagonal l b) (1/2/21))

theorem accepts (q : Query) (c : Candidate)
    (bounds : budget q c) (launch : launchTest q c) (output : rounding q c)
    (h : Slack q c) : check q c = some c.answer := by
  unfold check
  exact ite_eq_left ⟨bounds,launch,output,fun l => (h.1 l).tested,fun l b => (h.2.1 l b).tested,
    fun l => (h.2.2.1 l).tested, fun l b => (h.2.2.2.1 l b).tested,
    fun l b => (h.2.2.2.2.1 l b).tested,fun l b => (h.2.2.2.2.2 l b).tested⟩

end ThreeBody.BlockCheck

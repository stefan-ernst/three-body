module
public import ThreeBody.CellLie
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-154. The affine contact problems are padded to the charged size.
The two external estimates are separate from the properness assumption
for each problem. Jet equations do not introduce new variables. -/
@[expose] public noncomputable section
namespace ThreeBody.FormatGrid
open MvPolynomial Finset

abbrev Poly (s : ℕ) := MvPolynomial (Fin s) ℂ
abbrev Row := Fin 12 → ℂ

def cutoff (s : ℕ) := 2^(s+1) * (s+s*s^2)^s
def ceiling (s : ℕ) := (s+1)^(8*s)
def budget (s : ℕ) := (s+1)^(9*s^2)
def threshold (B : ℕ) := Nat.sqrt (B / (18*(B.log2+1)))

structure Problem (s : ℕ) where
  launch : Fin 12 → Fin s
  initial : Finset (Poly s)
  field : Fin s → Poly s
  output : Poly s
  bounds : (∀ p ∈ initial, p.totalDegree ≤ s^2) ∧
    (∀ i, (field i).totalDegree ≤ s^2) ∧ output.totalDegree ≤ s
  regular : ∀ z : Fin s → ℂ, (∀ p ∈ initial, eval z p = 0) →
    ∃ i, eval z (field i) ≠ 0

variable {s : ℕ}

def Problem.jet (F : Problem s) : ℕ → Poly s
  | 0 => F.output
  | k+1 => mkDerivation ℂ F.field (F.jet k)

def image (π : Fin 12 → Fin s) (E : Set (Poly s)) (x : Row) :=
  ∃ z : Fin s → ℂ, z ∘ π = x ∧ ∀ p ∈ E, eval z p = 0

def Problem.hits (F : Problem s) (x : Row) :=
  ∃ z : Fin s → ℂ, z ∘ F.launch = x ∧ (∀ p ∈ F.initial, eval z p = 0) ∧
    ∀ k, eval z (F.jet k) = 0

def Proper (X : Row → Prop) := ∃ p : Poly 12, p ≠ 0 ∧ ∀ x, X x → eval x p = 0

/-- Paper: the first nonzero Lie derivative at a regular point has
bounded index. No finite multiplicity is assumed for an exact germ. -/
def Contact : Prop :=
  ∀ {s : ℕ} (F : Problem s) (z : Fin s → ℂ), (∃ i, eval z (F.field i) ≠ 0) →
    ∀ k, (∀ j < k, eval z (F.jet j) = 0) → eval z (F.jet k) ≠ 0 → k ≤ cutoff s

/-- Paper: affine Bézout and a linear coordinate projection. -/
def Eliminate : Prop :=
  ∀ {s D : ℕ}, 0 < D → ∀ (π : Fin 12 → Fin s) (E : Finset (Poly s)),
    (∀ p ∈ E, p.totalDegree ≤ D) → Proper (image π E) →
    ∃ p : Poly 12, p ≠ 0 ∧ p.totalDegree ≤ D^s ∧ ∀ x, image π E x → eval x p = 0

theorem Problem.jet_degree (F : Problem s) (k : ℕ) :
    (F.jet k).totalDegree ≤ s+k*s^2 := by
  induction k with
  | zero => simpa [jet] using F.bounds.2.2
  | succ k ih =>
    rw [jet,Nat.succ_mul,← add_assoc]
    exact (CellLie.lie_degree F.bounds.2.1 _).trans (Nat.add_le_add_right ih _)

theorem cap (hs : 0 < s) : s+cutoff s*s^2 ≤ ceiling s := by
  have two : 2 ≤ s+1 := by omega
  have base : s+s*s^2 ≤ (s+1)^3 := by nlinarith [sq_nonneg s]
  have jet : cutoff s ≤ (s+1)^(5*s) := by
    unfold cutoff
    apply (Nat.mul_le_mul (Nat.pow_le_pow_left two (s+1)) (Nat.pow_le_pow_left base s)).trans
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have sq : s ≤ (s+1)^2 := by nlinarith
  calc
    _ ≤ (1+(s+1)^(5*s))*(s+1)^2 := by
      rw [add_mul,one_mul]
      exact Nat.add_le_add sq (Nat.mul_le_mul jet (Nat.pow_le_pow_left (by omega) _))
    _ ≤ ((s+1)*(s+1)^(5*s))*(s+1)^2 := by
      have one := Nat.one_le_pow (5*s) (s+1) (by omega)
      exact Nat.mul_le_mul_right _ (by nlinarith)
    _ ≤ ceiling s := by
      rw [← pow_succ',← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)

theorem Problem.finite_test (contact : Contact) (F : Problem s) :
    ∃ E : Finset (Poly s), (∀ p ∈ E, p.totalDegree ≤ ceiling s) ∧
      image F.launch E = F.hits := by
  classical
  have hs := (F.launch 0).pos
  let E := F.initial ∪ (range (cutoff s+1)).image F.jet
  refine ⟨E,?_,?_⟩
  · intro p hp
    apply le_trans _ (cap hs)
    rcases mem_union.mp hp with hi|hj
    · have one : 1 ≤ cutoff s := by unfold cutoff; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      exact (F.bounds.1 p hi).trans ((Nat.le_mul_of_pos_left _ one).trans (Nat.le_add_left ..))
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    exact (F.jet_degree k).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (mem_range.mp hk))) _)
  funext x
  apply propext
  constructor
  · rintro ⟨z,hz,all⟩
    have init : ∀ p ∈ F.initial, eval z p = 0 := fun p hp => all p (mem_union_left _ hp)
    refine ⟨z,hz,init,?_⟩
    by_contra! fail
    let k := Nat.find fail
    have nz : eval z (F.jet k) ≠ 0 := Nat.find_spec fail
    have le := contact F z (F.regular z init) k
      (fun j hj => not_not.mp (Nat.find_min fail hj)) nz
    exact nz (all _ (mem_union_right _ (mem_image.mpr ⟨k,mem_range.mpr (Nat.lt_succ_of_le le),rfl⟩)))
  · rintro ⟨z,hz,init,all⟩
    refine ⟨z,hz,fun p hp => ?_⟩
    rcases mem_union.mp hp with hi|hj
    · exact init p hi
    obtain ⟨k,_,rfl⟩ := mem_image.mp hj
    exact all k

theorem exceptional (contact : Contact) (elim : Eliminate) (F : Finset (Problem s))
    (codes : F.card ≤ 2^s) (proper : ∀ f ∈ F, Proper f.hits) :
    ∃ p : Poly 12, p ≠ 0 ∧ p.totalDegree ≤ budget s ∧
      ∀ f ∈ F, ∀ x, f.hits x → eval x p = 0 := by
  classical
  have per (f : Problem s) (hf : f ∈ F) :
      ∃ p : Poly 12, p ≠ 0 ∧ p.totalDegree ≤ (ceiling s)^s ∧ ∀ x, f.hits x → eval x p = 0 := by
    obtain ⟨E,small,eq⟩ := f.finite_test contact
    rw [← eq]
    exact elim (by unfold ceiling; positivity) _ E small (eq.symm ▸ proper f hf)
  choose! p hp using per
  refine ⟨∏ f ∈ F, p f,prod_ne_zero_iff.mpr fun f hf => (hp f hf).1,?_,?_⟩
  · apply (totalDegree_finsetProd ..).trans
    apply (sum_le_sum fun f hf => (hp f hf).2.1).trans
    rw [sum_const,smul_eq_mul]
    have h : 2^s ≤ (s+1)^s := by
      by_cases z : s = 0
      · simp [z]
      exact Nat.pow_le_pow_left (by omega) _
    apply (Nat.mul_le_mul_right _ (codes.trans h)).trans
    unfold budget ceiling
    rw [← pow_mul,← pow_add]
    apply Nat.pow_le_pow_right (by omega)
    nlinarith [Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) s]
  intro f hf x hx
  rw [map_prod]
  exact prod_eq_zero hf ((hp f hf).2.2 x hx)

theorem threshold_size (B : ℕ) :
    B < (threshold B + 1)^2 * (18*(B.log2+1)) :=
  (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_sqrt' _)

theorem threshold_budget (B : ℕ) : budget (threshold B) ≤ 2^(B/2) := by
  let s := threshold B
  have le : s ≤ B := (Nat.sqrt_le_self _).trans (Nat.div_le_self ..)
  have base : s+1 ≤ 2^(B.log2+1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.succ_le_of_lt (le.trans_lt (Nat.lt_pow_succ_log_self (by decide) B))
  have small : s^2 * (18*(B.log2+1)) ≤ B :=
    (Nat.le_div_iff_mul_le (by positivity)).mp (Nat.sqrt_le' _)
  apply (Nat.pow_le_pow_left base (9*s^2)).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.le_div_iff_mul_le (by decide)]
  exact le_trans (le_of_eq (by ring)) small

end ThreeBody.FormatGrid

module

public import ThreeBody.BinaryClearance
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! TB-168. Fixed *physical* horizontal displacement and rotating
velocity at zero third mass. The two signs of the off-diagonal
Hessian entry must be tested on the same jet. -/
@[expose] public noncomputable section
namespace ThreeBody.MassSplit
open MeasureTheory Filter Set

/-- `P = 16 u (1-u)`; A and B are four times Y''+Y and Y'''+Y'.
`I` is the vertical action. -/
def traceForm {R : Type*} [CommRing R] (P A B y v I : R) :=
  let L := 16*P*(A^2-P*y^2)+256*B^2-128*P*B*v
  let M := 16*P*(16*y^2-8*A*y+16*v^2)-256*B^2
  (264+4*P)*L+(96+11*P)*M-64*I*P*(P+21)*(4-P)

def test {R : Type*} [CommRing R] (s x y u v I : R) :=
  traceForm (27-s^2) (s*x-8*u+13*y) (s*(u-2*y)-6*x-3*v) y v I

private def part (a b A B y v : ℝ) :=
  (3+a)*(4*b+3)*(a*b*(A-4*a*y)^2+b*(B-4*a*v)^2)

/-- Clear the two projected real cosine/sine amplitudes. -/
theorem clear {a b A B y v I : ℝ} (ha : 0 < a) (hb : 0 < b)
    (sum : a+b = 1)
    (balance :
      8*(3+a)/(4*a+3)*((A-4*a*y)^2+(B-4*a*v)^2/a) +
      8*(3+b)/(4*b+3)*((A-4*b*y)^2+(B-4*b*v)^2/b) = 16*(a-b)^2*I) :
    traceForm (16*a*b) A B y v I = 0 := by
  have h : part a b A B y v + part b a A B y v =
      2*a*b*(4*a+3)*(4*b+3)*(a-b)^2*I := by
    unfold part
    field_simp at balance
    linear_combination balance / 8
  rw [show b = 1-a by linarith] at h ⊢
  unfold traceForm
  dsimp only
  unfold part at h
  linear_combination 2048*h

private theorem collision {s x y u v I : ℝ} (hs : s^2 = 23)
    (h : test s x y u v I = 0) :
    s*x-8*u+11*y = 0 ∧ s*(u-2*y)-6*x-5*v = 0 := by
  unfold test traceForm at h
  rw [hs] at h
  dsimp only at h
  have z : (s*x-8*u+11*y)^2 + 2*(s*(u-2*y)-6*x-5*v)^2 = 0 := by
    linear_combination h / 17920
  constructor <;> nlinarith [sq_nonneg (s*x-8*u+11*y),
    sq_nonneg (s*(u-2*y)-6*x-5*v)]

/-- Infinite mass cancellation of the cleared split forces a pure
radial perturbation. No premise on derivatives at the two collisions. -/
theorem common (x y u v I : ℝ) (h : Set.Infinite {s | test s x y u v I = 0}) :
    x = 0 ∧ y = 0 ∧ u = 0 ∧ v = 0 ∧ I = 0 := by
  let p := test Polynomial.X (Polynomial.C x) (Polynomial.C y)
    (Polynomial.C u) (Polynomial.C v) (Polynomial.C I)
  have ev (s : ℝ) : Polynomial.eval s p = test s x y u v I := by
    simp [p,test,traceForm,mul_comm x s]
  have vanish : p = 0 := Polynomial.eq_of_infinite_eval_eq p 0
    (h.mono fun s hs => by rw [mem_ofPred,ev,Polynomial.eval_zero]; exact hs)
  have all (s : ℝ) : test s x y u v I = 0 := by rw [← ev,vanish,Polynomial.eval_zero]
  let s := Real.sqrt 23
  have sq : s^2 = 23 := Real.sq_sqrt (by norm_num)
  have nz : s ≠ 0 := by intro h0; rw [h0] at sq; norm_num at sq
  obtain ⟨a,b⟩ := collision sq (all s)
  obtain ⟨c,d⟩ := collision (show (-s)^2 = 23 by rw [neg_sq,sq]) (all (-s))
  have hx : x = 0 := (mul_eq_zero.mp (show s*x = 0 by linarith)).resolve_left nz
  have eq : u-2*y = 0 := (mul_eq_zero.mp (show s*(u-2*y) = 0 by linarith)).resolve_left nz
  have hy : y = 0 := by linarith
  have hu : u = 0 := by linarith
  have hv : v = 0 := by linarith
  refine ⟨hx,hy,hu,hv,?_⟩
  have t := all 0
  rw [hx,hy,hu,hv] at t
  norm_num [test,traceForm] at t
  linarith

/-- The physical split cannot vanish on an interval of the restricted
edge unless both the horizontal and vertical internal data vanish. -/
theorem restricted (x y u v I : ℝ) {D : Set ℝ} (many : D.Infinite)
    (balance : ∀ s ∈ D, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a+b = 1 ∧ 16*a*b = 27-s^2 ∧
      let A := s*x-8*u+13*y
      let B := s*(u-2*y)-6*x-3*v
      8*(3+a)/(4*a+3)*((A-4*a*y)^2+(B-4*a*v)^2/a) +
      8*(3+b)/(4*b+3)*((A-4*b*y)^2+(B-4*b*v)^2/b) = 16*(a-b)^2*I) :
    x = 0 ∧ y = 0 ∧ u = 0 ∧ v = 0 ∧ I = 0 := by
  apply common
  apply many.mono
  intro s hs
  obtain ⟨a,b,ha,hb,sum,prod,h⟩ := balance s hs
  change test s x y u v I = 0
  unfold test
  rw [← prod]
  exact clear ha hb sum h

/-- Union over a whole code book *inside* the eventual quantifier.
`K` bounds exponential code growth per bit, not the number of inputs. -/
theorem simultaneous {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (codes : ℕ → Finset ℕ) (bad : ℕ → ℕ → Set X)
    {K C : ℝ} (hk : 0 < K) (hc : 0 ≤ C)
    (count : ∀ n, ((codes n).card : ℝ) ≤ K^n)
    (small : ∀ n, ∀ i ∈ codes n, μ (bad n i) ≤ ENNReal.ofReal (C/(2*K)^n)) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, ∀ i ∈ codes n, x ∉ bad n i := by
  let B n := ⋃ i ∈ codes n, bad n i
  have h : (∑' n, μ (B n)) ≠ ⊤ := by
    have sum : Summable (fun n : ℕ => C*((1:ℝ)/2)^n) :=
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _
    have fin : (∑' n : ℕ, ENNReal.ofReal (C*((1:ℝ)/2)^n)) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) sum]
      exact ENNReal.ofReal_ne_top
    refine ne_top_of_le_ne_top fin (tsum_le_tsum fun n => ?_)
    refine (measure_biUnion_finset_le (codes n) (bad n)).trans ?_
    refine (Finset.sum_le_sum (s := codes n) (small n)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_right (count n) (by positivity : 0 ≤ C/(2*K)^n)).trans_eq ?_
    rw [mul_pow,div_pow,one_pow]
    field_simp
  filter_upwards [ae_eventually_notMem h] with x hx
  filter_upwards [hx] with n hn i hi hbad
  exact hn (mem_iUnion₂.mpr ⟨i,hi,hbad⟩)

end ThreeBody.MassSplit

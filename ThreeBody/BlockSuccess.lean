module
public import ThreeBody.BlockReference
import Mathlib.Tactic.Positivity

/-! TB-70. Successful finite-budget branch. All smallness conditions
are inequalities in the integer budgets and analytic majorants.
There are no assumptions on computed columns, tests or bit costs. -/
@[expose] public section
noncomputable section
namespace ThreeBody.BlockLearn.Form
open BlockArc BlockCheck BlockColumns BlockTrain Chart
variable {c : Setup} {q : Query} {F : c.Data} {V : Variation c} {H : ℝ} {k : ℕ}

def radius (k : ℕ) : ℚ := 1/((2:ℚ)^k)^4
def allowance (k : ℕ) : ℚ := 1/(16*((2:ℚ)^k)^6)
def price (n W : ℕ) := (4:ℝ)^n * W

def defectBound (c : Setup) (k : ℕ) (E H : ℝ) :=
  (stateSize (H+E) + |(rate c:ℝ)| * (H+E))*E + (H*(radius k:ℝ)^2 + H*ulp c.D)
def backwardBound (c : Setup) (E H : ℝ) :=
  (|(rate c:ℝ)| * Near.kernelSize (H+E) + backSize (H+E))*E +
    many Coord (H * (H * ulp c.D))
def diagonalBound (c : Setup) (E H : ℝ) :=
  H * ulp c.D + Near.kernelSize (H+E)*E

structure Funding (c : Setup) (k : ℕ) (E H : ℝ) : Prop where
  state : price c.n (Size.defectSize (Size.base c)) * defectBound c k E H ≤ allowance k
  kernel : price c.n (Size.kernelSize (Size.base c)) * Near.kernelSize (H+E) ≤
    (((2:ℚ)^k/21:ℚ):ℝ)
  backward : price c.n (Size.backwardSize (Size.base c)) * backwardBound c E H ≤
    ((1/(16*(2:ℚ)^k)/21:ℚ):ℝ)
  diagonal : price c.n (2+Size.kernelSize (Size.base c)) * diagonalBound c E H ≤
    ((1/2/21:ℚ):ℝ)

theorem paid {p : Poly c.n} {b : ℚ} {B : ℕ} {L : ℝ} (hb : 0 ≤ b)
    (fit : Size.Fits order p B) (fund : price c.n B * L ≤ b)
    (h : ∀ i < 2^c.n, ∀ j ≤ i, ∀ k < 2^c.n, mass (form dst (word c.n i j k) p) ≤ L) :
    Small p b :=
  small hb fit.2.1 fun i hi j hj k hk =>
    (mul_le_mul_of_nonneg_left (h i hi j hj k hk) (by positivity)).trans fund

theorem tests (loc : Local F V q H)
    (near : Close c.n q (error F H) (H+error F H) (learned c q) (reference F V))
    (fund : Funding c k (error F H) H) : Setup.Tests q (c.candidate q k) := by
  have sites := Size.verifier c q k
  have hr : |(radius k:ℝ)| ≤ 1 := by
    simp only [radius,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat]
    rw [abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ (one_le_pow₀ (by norm_num)))
      |>.trans (by norm_num)
  have hb : 0 ≤ allowance k := by unfold allowance; positivity
  refine ⟨fun l => paid hb (sites.state l) fund.state ?_,
    fun l b => paid (by positivity : 0 ≤ (2:ℚ)^k/21) (sites.kernel l b) fund.kernel ?_,
    fun l b => paid (by positivity : 0 ≤ 1/(16*(2:ℚ)^k)/21)
      (sites.backward l b) fund.backward ?_,
    fun l b => paid (by norm_num : (0:ℚ) ≤ 1/2/21) (sites.diagonal l b) fund.diagonal ?_⟩
  · intro i hi j hj v _
    have lt := hj.trans_lt hi
    change mass (form dst (word c.n i j v)
      ((c.arrays q).defect q.m q.σ (rate c) (radius k) l)) ≤ _
    rw [learned_defect,← sub_add_cancel ((learned c q).defect q (rate c) (radius k) j l)
      ((reference F V).defect q (rate c) (radius k) j l)]
    exact (mass_add _ _).trans
      (add_le_add (near.defect hr lt _ _) (loc.defect lt l hr))
  · intro i hi j hj v _
    change mass (form dst (word c.n i j v) (pair ((c.arrays q).K l b))) ≤ _
    rw [learned_K]
    exact (value_le _).trans (near.kernel hi (hj.trans_lt hi) dst l b).left
  · intro i hi j hj v _
    have lt := hj.trans_lt hi
    change mass (form dst (word c.n i j v) ((c.arrays q).backward (rate c) l b)) ≤ _
    rw [learned_backward,← sub_add_cancel ((learned c q).backward q (rate c) i j l b)
      ((reference F V).backward q (rate c) i j l b)]
    exact (mass_add _ _).trans
      (add_le_add (near.backward hi lt _ _ _) (loc.backward hi lt _ _))
  · intro i hi j hj v _
    have lt := hj.trans_lt hi
    change mass (form dst (word c.n i j v) ((c.arrays q).diagonal l b)) ≤ _
    rw [learned_diagonal,← sub_sub_cancel ((reference F V).diagonal j l b)
      ((learned c q).diagonal j l b)]
    exact (mass_sub _ _).trans (add_le_add (loc.inverse j lt l b) (near.diagonal lt _ _))

/-- A single rational attempt from fixed integer budgets. The variation,
local and promise data are proof inputs only. -/
theorem success (s : c.Scale q k) (h : F.Bounds q) (hv : F.Variation V)
    (loc : Local F V q H) (fund : Funding c k (error F H) H)
    (positive : ∀ i, 0 < q.m i) (apart : ∀ i j, i ≠ j → 0 < q.square i j) :
    c.attempt q k = some (c.candidate q k).answer :=
  Setup.of_tests s h positive apart (tests loc
    (close h hv loc (by have := s.precision; omega) apart) fund)

end ThreeBody.BlockLearn.Form

module
public import ThreeBody.BlockResidual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-69. Finite, rational R16 verifier. Every dimension is intrinsic
to the data, including the depth and the two boundaries of each column.
No real number, proof, or trajectory is a field of a candidate. -/
@[expose] public section
namespace ThreeBody.BlockCheck
open BlockArc BlockTrain BlockColumns BlockMesh Set

abbrev Points := Body → Body → ℚ
abbrev Answer := Physical → ℚ

structure Query where
  m : Body → ℚ
  x : Points
  v : Points
  T : ℚ
  p : ℕ

noncomputable def Query.input (q : Query) : Spatial.Input :=
  ⟨fun i => q.m i,fun i k => q.x i k,fun i k => q.v i k⟩
def Query.square (q : Query) (i j : Body) := ∑ k, (q.x j k - q.x i k)^2
def Query.σ (q : Query) : ℚ := if q.T < 0 then -1 else 1
def Query.tolerance (q : Query) : ℚ := 1/(10*2^q.p)

structure Candidate where
  n : ℕ
  d : ℕ
  cores : Arrays n
  r : ℚ
  δ : ℚ
  M : ℚ
  ε : ℚ
  B : ℚ
  answer : Answer

variable (q : Query) (c : Candidate)
namespace Candidate
def rate : ℚ := 2^c.d
def horizon : ℚ := 2^c.n / c.rate
def sample (t : ℚ) (i : Coord) : ℚ :=
  let s := t * c.rate
  let j := min ⌊s⌋₊ (2^c.n-1)
  Poly.atPoint (line (c.cores.Y i)) (word c.n 0 j 0) 0 (s-j)
end Candidate

/-- Squaring only nonnegative endpoints avoids accepting a negative
branch. The squared gap is tested separately on the original input. -/
def bracket (d w δ : ℚ) : Prop :=
  0 ≤ w+δ ∧ (max 0 (w-δ))^2 * d ≤ 1 ∧ 1 ≤ (w+δ)^2 * d

instance (d w δ : ℚ) : Decidable (bracket d w δ) := by unfold bracket; infer_instance

def launchTest : Prop :=
  (∀ i, 0 < q.m i) ∧ (∀ i j, i ≠ j → 0 < q.square i j) ∧
  (∀ i, |physical q.x q.v i - c.sample 0 (.inl i)| ≤ c.δ) ∧
  (∀ e, bracket (q.square (left e) (right e)) (c.sample 0 (.inr e)) c.δ)

instance : Decidable (launchTest q c) := by unfold launchTest; infer_instance

def budget : Prop :=
  |q.T| ≤ c.horizon ∧ 0 < c.r ∧ c.r ≤ q.tolerance ∧
  0 ≤ c.δ ∧ 0 ≤ c.M ∧ 0 ≤ c.ε ∧ 0 ≤ c.B ∧
  2 * (c.M*c.δ + c.horizon*(c.ε*c.r+c.M*c.B)) < c.r

instance : Decidable (budget q c) := by unfold budget; infer_instance

def rounding : Prop :=
  ∀ i, |c.sample |q.T| (.inl i) - c.answer i| ≤ q.tolerance

instance : Decidable (rounding q c) := by unfold rounding; infer_instance

def check : Option Answer :=
  if budget q c ∧ launchTest q c ∧ rounding q c ∧
      c.cores.passes q.m q.σ c.rate c.r c.M c.ε c.B then some c.answer else none

theorem bracket_sound {d w δ : ℚ} (hd : 0 < (d : ℝ)) (ok : bracket d w δ) :
    |(Real.sqrt (d : ℝ))⁻¹ - w| ≤ δ := by
  obtain ⟨hp,hl,hu⟩ := ok
  let s := Real.sqrt (d : ℝ)
  have hs := Real.sqrt_pos.mpr hd
  have low : ((max 0 ((w:ℝ)-δ))*s)^2 ≤ 1^2 := by
    rw [mul_pow,show s^2 = _ from Real.sq_sqrt hd.le,one_pow]
    exact_mod_cast hl
  have high : (1:ℝ)^2 ≤ (((w:ℝ)+δ)*s)^2 := by
    rw [mul_pow,show s^2 = _ from Real.sq_sqrt hd.le,one_pow]
    exact_mod_cast hu
  have nn : 0 ≤ (w:ℝ)+δ := by exact_mod_cast hp
  have l := le_of_sq_le_sq low zero_le_one
  have u := le_of_sq_le_sq high (mul_nonneg nn hs.le)
  have a := (le_max_right _ _).trans ((le_div_iff₀ hs).mpr l)
  have b := (div_le_iff₀ hs).mpr u
  rw [one_div] at a b
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem square_eq (i j : Body) : separation (q.input.p i) (q.input.p j) =
    Real.sqrt (q.square i j : ℝ) := by
  simp [Query.input,Query.square,separation]

theorem sample_eq (t : ℚ) (ht : 0 ≤ t) (i : Coord) :
    (c.sample t i : ℝ) = c.cores.state c.rate t i := by
  have nn : 0 ≤ t*c.rate := mul_nonneg ht (by unfold Candidate.rate; positivity)
  have eq : ⌊(t:ℝ) * (c.rate:ℝ)⌋₊ = ⌊t*c.rate⌋₊ := by
    apply (Nat.floor_eq_iff (by exact_mod_cast nn : 0 ≤ (t:ℝ)*c.rate)).mpr
    exact_mod_cast (Nat.floor_eq_iff nn).mp rfl
  simp only [Candidate.sample,Poly.atPoint_eq,Arrays.state,glue,frac,idx,Arrays.y,one,
    Rat.cast_sub,Rat.cast_mul,Rat.cast_natCast,Rat.cast_zero,eq]

theorem launch_bound (ok : launchTest q c) (nn : 0 ≤ c.δ) :
    ‖graph q.input.p q.input.v - c.cores.state c.rate 0‖ ≤ (c.δ:ℝ) := by
  apply (pi_norm_le_iff_of_nonneg (by exact_mod_cast nn)).mpr
  intro i
  have start := sample_eq c 0 le_rfl i
  rw [Rat.cast_zero] at start
  rw [Real.norm_eq_abs,Pi.sub_apply,← start]
  rcases i with (i|e)
  · have h := ok.2.2.1 i
    rcases i with ⟨i,k⟩|⟨i,k⟩ <;>
      simp only [graph,physical,Query.input] at * <;> exact_mod_cast h
  · have ne : left e ≠ right e := by fin_cases e <;> decide
    rw [graph,square_eq]
    exact bracket_sound (by exact_mod_cast ok.2.1 _ _ ne) (ok.2.2.2 e)

/-- Retain the lift certificate for clients that need the reciprocal
coordinates as well as the physical readout. -/
theorem evidence {answer : Answer} (ok : check q c = some answer) :
    budget q c ∧ launchTest q c ∧ rounding q c ∧ answer = c.answer ∧
    Nonempty (Residual q.input (decide ((q.T : ℝ) < 0)) c.horizon c.r
      (c.cores.state c.rate)) := by
  unfold check at ok
  split at ok
  · rename_i h
    obtain ⟨⟨date,hr,rad,nn,hm,he,hb,test⟩,start,round,tests⟩ := h
    obtain rfl := Option.some.inj ok
    have rate : 0 < (c.rate:ℝ) := by unfold Candidate.rate; positivity
    have len : (c.horizon:ℝ)*c.rate ≤ (↑(2^c.n:ℕ):ℝ) := by
      simp [Candidate.horizon,div_mul_cancel₀ _ rate.ne']
    have σ : sign (decide ((q.T:ℝ) < 0)) = (q.σ:ℝ) := by
      by_cases ht : q.T < 0
      · simp [Query.σ,sign,ht]
      · simp [Query.σ,sign,ht]
    exact ⟨⟨date,hr,rad,nn,hm,he,hb,test⟩,start,round,rfl,
      ⟨c.cores.residual tests (input := q.input) rfl σ rate len
      (by exact_mod_cast hr) (by exact_mod_cast hm) (by exact_mod_cast he)
      (by exact_mod_cast hb) (launch_bound q c start nn) (by exact_mod_cast test)⟩⟩
  · contradiction

/-- The only premise is the actual return value of a decidable test.
Uniqueness means agreement everywhere on the signed closed segment. -/
theorem sound {answer : Answer} (ok : check q c = some answer) :
    ∃ x v, Spatial.Clip.Arc q.input x v (q.T : ℝ) ∧
      (∀ y u, Spatial.Clip.Arc q.input y u (q.T : ℝ) →
        ∀ s ∈ uIcc 0 (q.T : ℝ), x s = y s ∧ v s = u s) ∧
      Real.sqrt (∑ i, (physical (x q.T) (v q.T) i - (answer i:ℝ))^2) ≤ 1/2^q.p := by
  obtain ⟨⟨date,_,rad,_⟩,start,round,rfl,⟨cert⟩⟩ := evidence q c ok
  have tol : (q.tolerance:ℝ) = 1/(10*2^q.p) := by simp [Query.tolerance]
  refine BlockArc.sound ?_ ?_ (by exact_mod_cast date) cert
    (by rw [← tol]; exact_mod_cast rad) ?_
  · intro i
    change 0 < (q.m i:ℝ)
    exact_mod_cast start.1 i
  · intro i j ij
    rw [square_eq]
    exact Real.sqrt_pos.mpr (by exact_mod_cast start.2.1 i j ij)
  · intro i
    rw [← Rat.cast_abs,← sample_eq c _ (abs_nonneg _)]
    rw [← tol]
    exact_mod_cast round i

end ThreeBody.BlockCheck

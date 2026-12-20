module

public import ThreeBody.PredictionGrid
public import ThreeBody.BlockLaunch
public import ThreeBody.BlockPromise
import ThreeBody.SpatialPrediction
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-73. From the nested relative coordinates of TB-71 to the exact
graph of TB-69 and the rounded first row of TB-70. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc BlockCheck MeasureTheory Set

abbrev Pair3 := Fin 2 → Vec 3
abbrev Relative := Fin 2 → Pair3

def flatten : Relative ≃L[ℝ] Space :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x k => x (index.symm k).1.1 (index.symm k).1.2 (index.symm k).2
    invFun := fun z b i k => z (index ((b,i),k))
    left_inv := by intro x; funext b i k; simp
    right_inv := by intro z; funext k; simp
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

theorem flatten_positive {S : Set Relative} (h : 0 < volume S) :
    0 < volume (flatten '' S) := by
  have : (volume : Measure Pair3).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 2 => (volume : Measure (Vec 3)))
  have : (volume : Measure Relative).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 2 => (volume : Measure Pair3))
  have : (volume.map flatten).IsAddHaarMeasure := flatten.isAddHaarMeasure_map volume
  have sub : S ⊆ flatten ⁻¹' (flatten '' S) := subset_preimage_image _ _
  have pos := h.trans_le ((measure_mono sub).trans
    (Measure.le_map_apply flatten.continuous.measurable.aemeasurable _))
  exact pos_of_ne_zero fun zero =>
    pos.ne' (Measure.absolutelyContinuous_isAddHaarMeasure _ volume zero)

/-- Definitionally the physical moving-Sun reconstruction of TB-71. -/
def absolute (μ : ℝ) (x : Pair3) : Body → Vec 3 :=
  let a := fun k => -μ * (x 0 k + x 1 k) / (1 + 2 * μ)
  ![a, x 0 + a, x 1 + a]

def reference (μ : ℚ) (x : Relative) := graph (absolute μ (x 0)) (absolute μ (x 1))

theorem cast_center (μ : ℚ) (y : Launch) (b : Fin 2) :
    (fun i k => (centered μ y b i k : ℝ)) = absolute μ (flatten.symm (embed y) b) := by
  funext i k
  fin_cases i <;> simp [absolute,centered,flatten,embed]

theorem center_bound {μ : ℚ} (hm : 0 < μ) (x : Relative) (y : Launch)
    (b : Fin 2) (i k : Body) :
    |absolute μ (x b) i k - (centered μ y b i k : ℝ)| ≤ 2 * ‖flatten x - embed y‖ := by
  let r := ‖flatten x - embed y‖
  have nn : 0 ≤ r := norm_nonneg _
  have pos : (0:ℝ) < μ := by exact_mod_cast hm
  let u := flatten.symm (embed y)
  have h (j : Fin 2) : |x b j k - u b j k| ≤ r := by
    have e := norm_le_pi_norm (flatten x - embed y) (index ((b,j),k))
    simpa [Real.norm_eq_abs,r,u,flatten] using e
  have sun : |absolute μ (x b) 0 k - absolute μ (u b) 0 k| ≤ r := by
    change |- (μ:ℝ) * _ / _ - -(μ:ℝ) * _ / _| ≤ r
    rw [← sub_div,← mul_sub,abs_div,abs_mul,abs_neg,abs_of_pos pos,
      abs_of_pos (by positivity : 0 < 1 + 2 * (μ:ℝ)),div_le_iff₀ (by positivity)]
    have d : |x b 0 k + x b 1 k - (u b 0 k + u b 1 k)| ≤ 2*r := by
      rw [add_sub_add_comm]
      exact (abs_add_le _ _).trans ((add_le_add (h 0) (h 1)).trans_eq (by ring))
    exact (mul_le_mul_of_nonneg_left d pos.le).trans (by linarith)
  have planet (j : Fin 2) :
      |absolute μ (x b) j.succ k - absolute μ (u b) j.succ k| ≤ 2*r := by
    have eq (z : Relative) : absolute μ (z b) j.succ k =
        z b j k + absolute μ (z b) 0 k := by fin_cases j <;> rfl
    rw [eq,eq,add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add (h j) sun).trans_eq (by ring))
  have cast := congrFun (congrFun (cast_center μ y b) i) k
  rw [cast]
  fin_cases i
  · exact sun.trans (by change r ≤ 2*r; linarith)
  · exact planet 0
  · exact planet 1

def Clear (μ : ℚ) (x : Relative) (δ : ℝ) : Prop :=
  ∀ i j : Body, i ≠ j → δ ≤ separation (absolute μ (x 0) i) (absolute μ (x 0) j)

def loss (δ : ℝ) := 2 + 16/δ^2

theorem input_graph_transfer {x v : Body → Vec 3} {δ r : ℝ} {q : Query}
    (hd : 0 < δ) (safe : ∀ i j : Body, i ≠ j → δ ≤ separation (x i) (x j))
    (nn : 0 ≤ r) (near : 16*r ≤ δ)
    (px : ∀ i k, |x i k - q.input.p i k| ≤ 2*r)
    (pv : ∀ i k, |v i k - q.input.v i k| ≤ 2*r) :
    (∀ i j, i ≠ j → 0 < q.square i j) ∧
    ‖graph x v - graph q.input.p q.input.v‖ ≤ loss δ * r := by
  let a := fun i j => separation (x i) (x j)
  let b := fun i j => separation (q.input.p i) (q.input.p j)
  have diff (i j) : |a i j - b i j| ≤ 8*r :=
    (Spatial.change_bound _ _ _ _ (by positivity) px).trans_eq (by ring)
  have gap (i j) (h : i ≠ j) : δ/2 ≤ b i j := by
    have lo : δ ≤ a i j := safe i j h
    change 16*r ≤ δ at near
    linarith [(abs_le.mp (diff i j)).2]
  have big : 2*r ≤ loss δ * r := by
    unfold loss
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) nn
  constructor
  · intro i j ij
    have h : 0 < separation (q.input.p i) (q.input.p j) :=
      lt_of_lt_of_le (by positivity) (gap i j ij)
    rw [square_eq,Real.sqrt_pos] at h
    change 0 < q.square i j
    exact_mod_cast h
  · apply (pi_norm_le_iff_of_nonneg ((by positivity : 0 ≤ 2*r).trans big)).mpr
    rintro ((⟨i,k⟩|⟨i,k⟩)|e)
    · exact (px i k).trans big
    · exact (pv i k).trans big
    have ne : left e ≠ right e := by fin_cases e <;> decide
    have lo : δ ≤ a (left e) (right e) := safe _ _ ne
    have hi := gap _ _ ne
    have hp := hd.trans_le lo
    have hq := lt_of_lt_of_le (by positivity) hi
    rw [Real.norm_eq_abs]
    change |(a (left e) (right e))⁻¹ - (b (left e) (right e))⁻¹| ≤ loss δ * r
    rw [inv_sub_inv hp.ne' hq.ne',abs_div,abs_sub_comm,abs_of_pos (mul_pos hp hq)]
    calc
      _ ≤ (8*r)/(δ*(δ/2)) := by gcongr; exact diff _ _
      _ = 16/δ^2*r := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) nn

theorem graph_transfer {μ : ℚ} {x : Relative} {δ : ℝ} (hm : 0 < μ)
    (hd : 0 < δ) (safe : Clear μ x δ) {y : Launch}
    (near : 16 * ‖flatten x - embed y‖ ≤ δ) (T : ℚ) (p : ℕ) :
    let q := query μ y T p
    (∀ i j, i ≠ j → 0 < q.square i j) ∧
    ‖reference μ x - graph q.input.p q.input.v‖ ≤ loss δ * ‖flatten x - embed y‖ :=
  input_graph_transfer (q := query μ y T p) (v := absolute μ (x 1)) hd safe
    (norm_nonneg _) near (center_bound hm x y 0) (center_bound hm x y 1)

open BlockLearn in
/-- Apply the same functional to the computed first row at every
admissible rounding depth, without changing the approximating polynomial. -/
theorem first_row {q : Query} {z : ℕ → Z} {flow : ℕ → Z → Z} {n s box d A k : ℕ}
    (h : Promise z flow n s box d A) (hk : k ≤ 2^n)
    (init : z 0 = graph q.input.p q.input.v) (size : ‖z 0‖ + ulp s ≤ 2^box)
    (apart : ∀ i j, i ≠ j → 0 < q.square i j) (u : Coord) :
    ∃ f : (Fin (width d) → ℝ) →ₗ[ℝ] ℝ, (∀ j, |f (Pi.single j 1)| ≤ 2^A) ∧
      ∀ bits ≥ s, let x := BlockLearn.launch q bits
        |f (realRow (unitRow (features box d x))) - flow k (lift x) u| ≤ ulp (4*s) := by
  obtain ⟨f,bound,fit⟩ := h.fit hk u
  refine ⟨f,bound,?_⟩
  intro bits hb
  let x := BlockLearn.launch q bits
  have err : ‖lift x - z 0‖ ≤ ulp s := by
    rw [init]
    apply (pi_norm_le_iff_of_nonneg (by unfold ulp; positivity)).mpr
    intro j
    apply (launch_error q bits apart j).trans
    unfold ulp
    gcongr
    norm_num
  apply fit 0 (by simpa using hk) x err
  intro j
  rw [← Real.norm_eq_abs]
  refine (norm_le_pi_norm _ j).trans ((norm_le_norm_sub_add _ (z 0)).trans ?_)
  exact (add_le_add err le_rfl).trans (by rw [add_comm]; exact size)

structure LiftBudget extends Budget where
  gap : ℝ
  gap_pos : 0 < gap

/-- Success need only be proved on the exact lift, with a positive
squared gap for the integer-root initialization. -/
def Constructs (μ : ℚ) (b : Budget) (x : Relative) : Prop :=
  ∀ B ≥ b.start, ∀ y : Launch, dyadic B y → ∀ (T : ℚ) (p : ℕ),
    let q := query μ y T p
    (∀ i j, i ≠ j → 0 < q.square i j) →
    (max 1 |(T:ℝ)|)^4 * ‖reference μ x - graph q.input.p q.input.v‖ < b.radius →
    ∃ c, Paid b.algorithm b.cost B μ y T p c ∧ (p = 0 → TrialBound b.bound T c)

def LiftLocal (μ : ℚ) (b : LiftBudget) (x : Relative) : Prop :=
  Clear μ x b.gap ∧ Constructs μ b.toBudget x

def LiftBudget.shrink (b : LiftBudget) : Budget :=
  { b.toBudget with
    radius := min (b.gap/16) (b.radius/loss b.gap)
    positive := lt_min (by have := b.gap_pos; positivity)
      (by have := b.positive; unfold loss; positivity) }

theorem LiftLocal.transfer {μ : ℚ} (hm : 0 < μ) {b : LiftBudget} {x : Relative}
    (h : LiftLocal μ b x) : Local μ b.shrink (flatten x) := by
  intro B hB y grid T near p
  let H := max 1 |(T:ℝ)|
  have lo : 1 ≤ H := le_max_left _ _
  have small := (lt_min_iff.mp near).1
  have init : 16 * ‖flatten x - embed y‖ ≤ b.gap := by
    have le := le_mul_of_one_le_left (norm_nonneg (flatten x - embed y)) (one_le_pow₀ lo (n := 4))
    have : ‖flatten x - embed y‖ < b.gap/16 := le.trans_lt small
    linarith
  obtain ⟨apart,bd⟩ := graph_transfer hm b.gap_pos h.1 init T p
  apply h.2 B hB y grid T p apart
  refine (mul_le_mul_of_nonneg_left bd (by positivity : 0 ≤ H^4)).trans_lt ?_
  rw [mul_left_comm]
  exact (lt_div_iff₀' (by unfold loss; positivity)).mp (lt_min_iff.mp near).2

/-- Input set in precisely the nested relative space of `spatial_five_tori`.
The cover is still open. No uniform initial clearance or measurable
selection of budgets is required. -/
theorem of_spatial_family {μ : ℚ} (hm : 0 < μ) {S : Set Relative} (pos : 0 < volume S)
    (ordinary : ∀ x ∈ S, ∀ i j : Body, i ≠ j →
      0 < separation (absolute μ (x 0) i) (absolute μ (x 0) j))
    (plans : ℕ → Budget) (cover : ∀ x ∈ S, ∃ j, Constructs μ (plans j) x) : R16c := by
  obtain ⟨f,onto⟩ := exists_surjective_nat (ℕ × ℕ)
  let b : ℕ → LiftBudget := fun j =>
    ⟨plans (f j).1,1/((f j).2+1),by positivity⟩
  apply of_local_family
  refine ⟨μ,hm,flatten '' S,fun j => (b j).shrink,flatten_positive pos,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨j,hj⟩ := cover x hx
  obtain ⟨n,hn⟩ := exists_nat_gt ‖reference μ x‖
  obtain ⟨l,hl⟩ := onto (j,n)
  refine ⟨l,LiftLocal.transfer hm ?_⟩
  simp only [LiftLocal,b,hl]
  refine ⟨?_,hj⟩
  intro i k ik
  have gap := ordinary x hx i k ik
  have inv := (norm_le_pi_norm (reference μ x) (.inr (edgeId i k))).trans hn.le
  rw [reference,reciprocal _ _ i k ik,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr gap),
    ← one_div,div_le_iff₀ gap] at inv
  rw [div_le_iff₀ (by positivity)]
  linarith

end ThreeBody.PredictionTarget

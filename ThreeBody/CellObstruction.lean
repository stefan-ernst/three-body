module
public import ThreeBody.CellInterior
public import ThreeBody.CellVisits
public import ThreeBody.CellScaleNodes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-159. Common selection for the inverse-mesh upper bound
and the all-date lower bound on total polynomial degree. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget.CellDegree
open Set MeasureTheory Filter CellScale

private theorem shift {x : Space} {s : ℝ} (hs : 1 ≤ s) (small : s ≤ 2) (i : Fin 12) :
    |scale x s i - x i| ≤ |x i| * (3*(s-1)) := by
  have pos := zero_lt_one.trans_le hs
  unfold scale weight
  split
  · rw [show x i * s^3 / s - x i = x i * (s^2-1) by field_simp,
      abs_mul,abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ hs : 1 ≤ s^2))]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
  · rw [pow_zero,mul_one,show x i / s - x i = x i * ((1-s)/s) by field_simp,
      abs_mul,abs_div,abs_of_pos pos,abs_of_nonpos (sub_nonpos.mpr hs)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (div_le_self (by linarith) hs).trans (by linarith)

private theorem arc_width (a : Anchor) {τ : ℝ} (ht : 0 < τ) (st : τ ≤ 1/4) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ {x y : Space} {h : ℝ}, 0 < h → h ≤ 1 →
      x ∈ box a → x ∈ core y h τ → ∀ s ∈ Icc 1 (1+r*h), ∀ i,
        scale x s i ∈ Ioo (y i) (y i+h) := by
  let M := ‖origin a‖+1
  have one : 1 ≤ M := le_add_of_nonneg_left (norm_nonneg _)
  have pos := zero_lt_one.trans_le one
  let r := τ/(6*M)
  have hr : 0 < r := by unfold r; positivity
  have sr : r ≤ 1 := (div_le_iff₀ (by positivity : 0 < 6*M)).mpr (by linarith)
  refine ⟨r,hr,sr,?_⟩
  intro x y h hh sh ha hx s hs i
  have le : |x i| ≤ M := by
    have b : |origin a i| ≤ ‖origin a‖ := by simpa using norm_le_pi_norm (origin a) i
    obtain ⟨lo,hi⟩ := ha i trivial
    unfold M
    exact abs_le.mpr ⟨by linarith [(abs_le.mp b).1],by linarith [(abs_le.mp b).2]⟩
  have near : |scale x s i-x i| ≤ τ*h/2 := by
    have top : s ≤ 2 := by linarith [hs.2,mul_le_of_le_one_left hh.le sr]
    apply (shift hs.1 top i).trans
    calc
      _ ≤ M*(3*(r*h)) := mul_le_mul le (by linarith [hs.2]) (by linarith [hs.1]) pos.le
      _ = τ*h/2 := by unfold r; field_simp; ring
  obtain ⟨lo,hi⟩ := margins hx i
  obtain ⟨l,u⟩ := abs_le.mp near
  constructor <;> nlinarith

/-- The arc and its complete ordinary histories are fixed before the
date. Only the polynomial is allowed to depend on the date. -/
def Hard (μ : ℚ) (j k : Body) (ε r c : ℝ) (B : ℕ) (y : Space) :=
  ∃ (x : Space) (q v : ℝ → Path 3),
    (∀ s ∈ Icc 1 (1+r/2^B), (∀ i, scale x s i ∈ Ioo (y i) (y i+1/2^B)) ∧
      Motion μ (scale x s) (q s) (v s)) ∧
    ∀ (T : ℝ) (P : MvPolynomial (Fin 12) ℝ),
      (∀ s ∈ Icc 1 (1+r/2^B), |MvPolynomial.eval (scale x s) P - q s T j k| ≤ ε) →
      c * (|T| / 2^B) ≤ P.totalDegree + (1:ℝ)

private theorem hard {μ : ℚ} {d : Label} {x y : Space} {B : ℕ} {r : ℝ}
    (hr : 0 < r) (sr : r ≤ 1) (signal : Signal μ d x)
    (inside : ∀ s ∈ Icc 1 (1+r/2^B), ∀ i, scale x s i ∈ Ioo (y i) (y i+1/2^B)) :
    Hard μ d.1 d.2.1 (1/(d.2.2.2.1+1:ℝ)) r (r/(96*(d.2.2.2.2+1:ℝ))) B y := by
  obtain ⟨q,v,sol,hits⟩ := signal
  refine ⟨x,fun s => PhaseDrift.pos q s⁻¹,fun s => PhaseDrift.vel v s⁻¹,
    fun s hs => ⟨inside s hs,scaled_motion sol (zero_lt_one.trans_le hs.1)⟩,?_⟩
  intro T P fit
  have b := degree hits (by positivity) (show 0 < r/2^B by positivity)
    ((div_le_self hr.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans sr) x T P
    (fun s hs => by
      simpa only [PhaseDrift.pos,Pi.smul_apply,smul_eq_mul,inv_pow,inv_inv,div_eq_inv_mul]
        using fit s hs)
  rw [div_mul_eq_mul_div,(div_le_iff₀ (by positivity))]
  convert b using 1 <;> ring

def Joint (μ : ℚ) :=
  ∃ (a : Anchor) (b : ℕ) (j k : Body) (η ε r c M δ : ℝ),
    0 < η ∧ 0 < ε ∧ 0 < r ∧ 0 < c ∧ 0 < M ∧ 0 < δ ∧
    ∃ (A : Algorithm) (Q : Polynomial ℕ),
    ∀ᶠ B : ℕ in atTop, ∃ G : Finset (Address B), η * ((2:ℝ)^B)^12 ≤ G.card ∧
      ∀ i ∈ G, Prepared μ b B (embed (point a B i)) ∧
        Through A Q μ M δ B (point a B i) (2^(B-b)) ∧
        Hard μ j k ε r c B (embed (point a B i))

theorem select (A : Algorithm) {μ : ℚ} (hm : 0 < μ) {S : Set Relative} (pos : 0 < volume S)
    (cover : ∀ x ∈ S, (∃ d, Signal μ d (flatten x)) ∧
      (∃ b C N : ℕ, GridReady (fun B => 2^(B-b)) μ C N (flatten x)) ∧
      ∀ l : ℕ, ∃ b ≥ l, ∀ᶠ B : ℕ in atTop, ∀ y, ‖flatten x-y‖ ≤ 1/2^B → Prepared μ b B y) :
    Joint μ := by
  obtain ⟨f,onto⟩ := exists_surjective_nat (Anchor × Label × ℕ × ℕ × ℕ)
  let classes := fun i => box (f i).1 ∩ {x | Signal μ (f i).2.1 x ∧
    GridReady (fun B => 2^(B-(f i).2.2.1)) μ (f i).2.2.2.1 (f i).2.2.2.2 x ∧
    ∀ B ≥ (f i).2.2.2.2, ∀ y, ‖x-y‖ ≤ 1/2^B → Prepared μ (f i).2.2.1 B y}
  have sub : flatten '' S ⊆ ⋃ i, classes i := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨⟨d,h⟩,⟨l,C,J,grid⟩,train⟩ := cover x hx
    obtain ⟨b,large,ready⟩ := train l
    obtain ⟨N,hN⟩ := eventually_atTop.1 ready
    obtain ⟨i,hi⟩ := onto (fun k => ⌊flatten x k⌋,d,b,C,max J N)
    refine mem_iUnion.mpr ⟨i,?_⟩
    unfold classes
    rw [hi]
    refine ⟨fun _ _ => ⟨Int.floor_le _,Int.lt_floor_add_one _⟩,h,?_,
      fun B hB => hN B ((le_max_right ..).trans hB)⟩
    intro B hB y dy near T ht
    exact grid B ((le_max_left ..).trans hB) y dy near T
      (ht.trans (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (Nat.sub_le_sub_left large B)))
  obtain ⟨j,hj⟩ := PlanetaryBlocks.budget (flatten_positive pos) classes sub
  let a := (f j).1
  let d := (f j).2.1
  obtain ⟨η,τ,hη,ht,small,all⟩ := interior (S := classes j) (a := a) inter_subset_left
    (hj.trans_le (measure_mono inter_subset_right))
  obtain ⟨r,hr,sr,inside⟩ := arc_width a ht small
  let M := (((f j).2.2.2.1+1:ℕ):ℝ)+1
  have mpos : 0 < M := by unfold M; positivity
  obtain ⟨Q,paid⟩ := ready_through A hm a
  refine ⟨a,(f j).2.2.1,d.1,d.2.1,η,1/(d.2.2.2.1+1:ℝ),r,r/(96*(d.2.2.2.2+1:ℝ)),
    M,1/M,hη,by positivity,hr,by positivity,mpos,by positivity,A,Q,?_⟩
  filter_upwards [eventually_ge_atTop (f j).2.2.2.2] with B large
  obtain ⟨G,big,good⟩ := all B
  refine ⟨G,big,fun i hi => ?_⟩
  obtain ⟨x,⟨ha,signal,grid,ready⟩,hx⟩ := good i hi
  have hh : 0 < (1:ℝ)/2^B := by positivity
  have near : ‖x-embed (point a B i)‖ ≤ 1/2^B := by
    apply (pi_norm_le_iff_of_nonneg hh.le).mpr
    intro k
    rw [Pi.sub_apply,Real.norm_eq_abs]
    obtain ⟨lo,up⟩ := margins hx k
    exact abs_le.mpr ⟨by linarith [mul_pos ht hh],by linarith [mul_pos ht hh]⟩
  obtain ⟨mem,dy⟩ := (mem_mesh a B (point a B i)).mp
    (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  refine ⟨ready B large _ near,paid grid B large (by positivity) _ mem dy near,
    hard hr sr signal ?_⟩
  have sh := div_le_self zero_le_one (one_le_pow₀ (n := B) (by norm_num : (1:ℝ) ≤ 2))
  simpa only [← mul_div_assoc,mul_one] using inside hh sh ha hx

end ThreeBody.PredictionTarget.CellDegree

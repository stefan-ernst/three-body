module

public import ThreeBody.EndpointFifthRoom
public import ThreeBody.EndpointJetGrid
public import ThreeBody.BlockTrial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-108. The precise launch obstruction for a single stage.
Compute the squared lift norm over the rationals. The gate needs no
square root and includes the equality case. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.OneStage
open BlockArc BlockCheck BlockLearn.Binary EndpointDomain
open BlockLearn (Bits InputBits)
open EndpointRelation (start)

variable (q : Query)

def coordSquare : Coord → ℚ
  | .inl i => (EndpointForms.launch q i)^2
  | .inr e => (q.square (left e) (right e))⁻¹

def u := Finset.univ.sup' Finset.univ_nonempty (coordSquare q)
def A := 20 * |q.T| * Signs.scale q.m
def fits := decide ((∀ i, 0 < q.m i) ∧ (∀ i j, i ≠ j → 0 < q.square i j) ∧
  0 ≤ Fifth.a (A q) (u q) ∧ 0 ≤ Fifth.gap (A q) (u q))

def height := InputBits.squareSize (query.len q)
def width := 4*Fifth.bits (height q)+height q+2
def radius := 1 + Fifth.upper (A q) (u q) (height q)

theorem fields (i : Physical) : Bits (query.len q) (EndpointForms.launch q i) := by
  have h := (BlockLearn.Binary.Trial.fields q).1
  rcases i with (⟨j,k⟩|⟨j,k⟩)
  · exact h.pos j k
  · exact h.vel j k

private theorem selected : ∃ i, u q = coordSquare q i := by
  obtain ⟨i,_,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (coordSquare q)
  exact ⟨i,e⟩

private theorem u_bits : Bits (height q) (u q) := by
  obtain ⟨i,e⟩ := selected q
  rw [e]
  cases i with
  | inl i => exact ((fields q i).pow 2).mono (by unfold height InputBits.squareSize; omega)
  | inr i => exact ((BlockLearn.Binary.Trial.fields q).1.square _ _).inv

variable {q}

theorem squared (apart : ∀ i j, i ≠ j → 0 < q.square i j) :
    0 < ‖start q‖ ∧ ‖start q‖^2 = (u q:ℝ) := by
  have eq (i : Coord) : ‖start q i‖^2 = (coordSquare q i:ℝ) := by
    rw [Real.norm_eq_abs,sq_abs]
    cases i with
    | inl i => rw [coordSquare,Rat.cast_pow]; cases i <;> rfl
    | inr e =>
      have pos : 0 < (q.square (left e) (right e):ℝ) := by
        exact_mod_cast apart _ _ (by fin_cases e <;> decide : left e ≠ right e)
      rw [start,graph,square_eq,inv_pow,Real.sq_sqrt pos.le,coordSquare,Rat.cast_inv]
  have p : 0 < ‖start q (.inr 0)‖ := by
    rw [Real.norm_eq_abs,start,graph,square_eq]
    exact abs_pos.mpr (inv_pos.mpr (Real.sqrt_pos.mpr
      (by exact_mod_cast apart (left 0) (right 0) (by decide)))).ne'
  refine ⟨p.trans_le (norm_le_pi_norm _ _),?_⟩
  obtain ⟨i,hi⟩ := selected q
  rw [hi,← eq]
  apply congrArg (fun r : ℝ => r^2)
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_)
    (norm_le_pi_norm _ _)
  have le : coordSquare q j ≤ u q := Finset.le_sup' _ (Finset.mem_univ j)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [eq,eq,← hi]
  exact_mod_cast le

theorem nonneg (q : Query) : 0 ≤ (A q:ℝ) := by
  have sc : 0 ≤ Signs.scale q.m := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  exact_mod_cast (show 0 ≤ A q by unfold A; positivity)

private theorem A_bits (small : (A q:ℝ) ≤ 1) : Bits (height q) (A q) := by
  let k := query.len q
  let D := ∏ i, (q.m i).den
  have sc : (Signs.scale q.m).den ∣ D := by
    refine Signs.On.sum_den fun i _ => Signs.On.sum_den fun e _ => ?_
    rw [Rat.den_abs_eq_den]
    simpa [Signs.base,Signs.vector,D] using Signs.field_grid q.m 1 i e
  have input := (BlockLearn.Binary.Trial.fields q).1
  have d : D ≤ 2^(k*3) := by
    simpa [Body,pow_mul,k,D] using Finset.prod_le_prod (s := Finset.univ) fun i _ =>
      (input.mass i).den
  have den : (A q).den ∣ q.T.den * D := by
    refine (Rat.mul_den_dvd ..).trans (Nat.mul_dvd_mul ?_ sc)
    apply (Rat.mul_den_dvd ..).trans
    simp [Rat.den_abs_eq_den]
  have grid : BlockLearn.Grid (q.T.den * D) 0 (A q) := by
    refine ⟨den,?_⟩
    rw [pow_zero,abs_of_nonneg (by exact_mod_cast nonneg q)]
    exact_mod_cast small
  have pos : 0 < D := Finset.prod_pos fun _ _ => Rat.den_pos _
  exact (grid.bits (Nat.mul_pos q.T.den_pos pos) (k := k+k*3)
    (by rw [pow_add]; exact Nat.mul_le_mul input.date.den d)).mono
      (by unfold height InputBits.squareSize k; omega)

theorem fits_iff (q : Query) : fits q = true ↔ (∀ i, 0 < q.m i) ∧
    (∀ i j, i ≠ j → 0 < q.square i j) ∧
    (A q:ℝ)*(1+‖start q‖)^5 ≤ 1 := by
  rw [fits,decide_eq_true_eq]
  refine and_congr_right fun _ => and_congr_right fun apart => ?_
  obtain ⟨p,sq⟩ := squared apart
  have slack := Fifth.split_slack sq (A q)
  let a : ℝ := Fifth.a (A q) (u q)
  let b : ℝ := Fifth.b (A q) (u q)
  have up : 0 < (u q:ℝ) := by rw [← sq]; positivity
  have bp : 0 ≤ b := by
    have := nonneg q
    unfold b Fifth.b
    push_cast
    positivity
  have prod : (Fifth.gap (A q) (u q):ℝ) = a^2 - (b*‖start q‖)^2 := by
    rw [Fifth.gap,Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,Rat.cast_pow,← sq,mul_pow]
  change a - b*‖start q‖ = _ at slack
  constructor
  · rintro ⟨ha,hg⟩
    have g : 0 ≤ a^2 - (b*‖start q‖)^2 := by rw [← prod]; exact_mod_cast hg
    linarith [le_of_sq_le_sq (sub_nonneg.mp g) (by unfold a; exact_mod_cast ha : 0 ≤ a)]
  · intro le
    have lo : b*‖start q‖ ≤ a := by linarith
    have nn := mul_nonneg bp p.le
    have g : 0 ≤ (Fifth.gap (A q) (u q):ℝ) := by
      rw [prod]
      exact sub_nonneg.mpr (pow_le_pow_left₀ nn lo _)
    have ha := nn.trans lo
    unfold a at ha
    exact ⟨by exact_mod_cast ha, by exact_mod_cast g⟩

theorem launch_room (ok : fits q = true) :
    ‖start q‖ + 1 ≤ (radius q:ℝ) ∧ BlockLearn.Cell.Safe q.m q.T (radius q) ∧
    Bits (width q) (radius q) := by
  obtain ⟨_,apart,safe⟩ := (fits_iff q).mp ok
  obtain ⟨pos,sq⟩ := squared apart
  have le : (A q:ℝ) ≤ 1 := (le_mul_of_one_le_right (nonneg q)
    (one_le_pow₀ (by linarith : 1 ≤ 1 + ‖start q‖) (n := 5))).trans safe
  obtain ⟨lo,hi,short⟩ := Fifth.enclose (A_bits le) (u_bits q) (nonneg q) pos sq safe
  have eq : (radius q:ℝ) = 1 + (Fifth.upper (A q) (u q) (height q):ℝ) := by
    rw [radius,Rat.cast_add,Rat.cast_one]
  refine ⟨by linarith,⟨by linarith,?_⟩,((Bits.one 0).add short).mono (by unfold width; omega)⟩
  rw [← eq,A,Rat.cast_mul,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_abs,Signs.scale_eq] at hi
  linarith

private theorem sufficient {R : ℚ} (mass : ∀ i, 0 < q.m i)
    (apart : ∀ i j, i ≠ j → 0 < q.square i j)
    (room : ‖start q‖ + 1 ≤ (R:ℝ)) (safe : BlockLearn.Cell.Safe q.m q.T R) :
    fits q = true := by
  refine (fits_iff q).mpr ⟨mass,apart,?_⟩
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by linarith : 1+‖start q‖ ≤ (R:ℝ)) 5) (nonneg q)).trans
  rw [A,Rat.cast_mul,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_abs,Signs.scale_eq]
  linarith [safe.2]

theorem first_cell {d : Data} (pass : Pass q d) (p : ℕ) :
    fits {q with T := step q d, p := p} = true :=
  sufficient (R := d.R) pass.mass pass.apart pass.launch_room pass.small

theorem necessary {d : Data} (pass : Pass q d) (single : top d = 0) : fits q = true := by
  simpa only [step,single,pow_zero,div_one] using first_cell pass q.p

end ThreeBody.EndpointDiscovery.OneStage

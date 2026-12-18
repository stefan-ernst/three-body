module

public import ThreeBody.EndpointLocal
public import ThreeBody.EndpointSignBits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-108. A one-stage certificate for any sufficiently short signed
date. Both boxes are on all 21 lifted coordinates. This record need
not arise from any discovery trial. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.ShortStage
open BlockCheck BlockArc EndpointDomain PredictionTarget Storage MvPolynomial
open EndpointForms (box box_iff launch)
open EndpointRelation (start holds)
open BlockLearn (Bits)

def source (i : Coord) : SignPoly := X (.inl i)
def displacement (i : Coord) : SignPoly := X (.inr i) - X (.inl i)

def make (q : Query) (R : ℚ) (d : ℕ) : Data :=
  ⟨R,d,[([box (R-1) source],[box q.tolerance displacement])],launch q⟩

variable {q : Query} {R : ℚ} {d : ℕ}

private theorem first (x : Z) :
    domain (make q R d) 0 x ↔ valid x ∧ ‖x‖ + 1 ≤ (R:ℝ) := by
  change (valid x ∧ holds [box (R-1) source] x x) ↔ _
  simp only [holds,List.mem_singleton,exists_eq_left,box_iff,source,map_X,eval_X,
    Sum.elim_inl,Rat.cast_sub,Rat.cast_one]
  rw [← le_sub_iff_add_le]
  constructor
  · rintro ⟨v,h⟩
    exact ⟨v,(pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (h (.inr 0)))).mpr
      fun i => by simpa only [Real.norm_eq_abs] using h i⟩
  · rintro ⟨v,h⟩
    exact ⟨v,fun i => by simpa only [Real.norm_eq_abs] using (norm_le_pi_norm x i).trans h⟩

private theorem near (x y : Z) :
    link (make q R d) 0 x y ↔ valid y ∧ ∀ i, |y i - x i| ≤ 1/(10*2^q.p) := by
  change (valid y ∧ holds [box q.tolerance displacement] x y) ↔ _
  simp only [holds,List.mem_singleton,exists_eq_left,box_iff,displacement,map_sub,map_X,
    eval_X,Sum.elim_inl,Sum.elim_inr,Query.tolerance,Rat.cast_div,Rat.cast_one,
    Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]

theorem pass (mass : ∀ i, 0 < q.m i) (apart : ∀ i j, i ≠ j → 0 < q.square i j)
    (room : ‖start q‖+1 ≤ (R:ℝ)) (safe : BlockLearn.Cell.Safe q.m q.T R)
    (budget : |(q.T:ℝ)| * BlockLearn.Cell.scale q.m * (R:ℝ)^5 +
      2*((R:ℝ)*(1/2^d)) ≤ 1/(10*2^q.p)) : Pass q (make q R d) := by
  have depth : top (make q R d) = 0 := rfl
  have step_eq : step q (make q R d) = q.T := by rw [step,depth,pow_zero,div_one]
  refine { mass, apart, launch := ?_, small := ?_, room := fun x hx => ((first x).mp hx).2,
           nest := ?_, middle := ?_, double := ?_, last := ?_, base := ?_ }
  · rw [depth,first]
    refine ⟨⟨?_,rfl⟩,room⟩
    intro i j ne
    change 0 < separation (q.input.p i) (q.input.p j)
    rw [square_eq]
    exact Real.sqrt_pos.mpr (by exact_mod_cast apart i j ne)
  · rw [step_eq]; exact safe
  · rw [depth]; exact fun j h => (Nat.not_lt_zero j h).elim
  · rw [depth]; exact fun j h => (Nat.not_lt_zero j h).elim
  · rw [depth]; exact fun j h => (Nat.not_lt_zero j h).elim
  · rw [depth]
    intro y hy i
    have eq := congrFun (EndpointForms.launch_eq q) i
    change |y (.inl i) - (launch q i : ℝ)| ≤ _
    rw [show (launch q i : ℝ) = start q (.inl i) from eq]
    exact ((near _ _).mp hy).2 _
  · intro x y hx vy dy
    refine (near x y).mpr ⟨vy,fun i => ?_⟩
    have bound := ((first x).mp hx).2
    let z := realStep q.m q.T x
    let w := jet q (make q R d) x i
    have h₁ : |w - y i| ≤ (R:ℝ)*(1/2^d) := dy i
    have h₂ : |w - z i| ≤ (R:ℝ)*(1/2^d) := by
      simp only [w,jet,step_eq,show (make q R d).order = d from rfl]
      simpa only [z,← BlockLearn.Cell.coeff_poly,BlockLearn.ulp] using
        (safe.expansion (step_arc safe bound)).tail i d
    have move := (dist_le_pi_dist x z i).trans (lift_drift safe le_rfl bound)
    rw [Real.dist_eq] at move
    linarith [abs_sub_comm w (y i),abs_sub_comm (x i) (z i),abs_sub_le (y i) w (z i),
      abs_sub_le (y i) (z i) (x i)]

theorem length {h : ℕ} (boxSize : Bits h R) (tolerance : Bits h q.tolerance)
    (answer : ∀ i, Bits h (launch q i)) (d : ℕ) :
    recordWire.len (make q R d) ≤ recordCost 0 d 1 42 1 (h+2) h := by
  refine record_len (d := make q R d) (boxSize.mono (by omega)) ?_ answer
  refine ⟨le_rfl,?_⟩
  intro z hz
  obtain rfl := List.mem_singleton.mp hz
  constructor
  · refine ⟨le_rfl,?_⟩
    intro row mem
    obtain rfl := List.mem_singleton.mp mem
    exact line_mono (boxed (boxSize.sub (Bits.one 0)) (fun i => Short.var (Sum.inl i : Vars)))
      (by simp [Coord,Physical,Body]) le_rfl (by omega)
  · refine ⟨le_rfl,?_⟩
    intro row mem
    obtain rfl := List.mem_singleton.mp mem
    exact line_mono (boxed tolerance (fun i =>
      (Short.var (Sum.inr i : Vars)).sub (Short.var (Sum.inl i : Vars))))
      (by simp [Coord,Physical,Body]) le_rfl (by omega)

end ThreeBody.EndpointDiscovery.ShortStage

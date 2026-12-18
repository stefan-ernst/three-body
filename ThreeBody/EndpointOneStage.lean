module

public import ThreeBody.EndpointLaunchRoom
public import ThreeBody.EndpointSignBits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-108. Direct recovery of a certificate whenever *any* one-stage
record suffices. Only the proof uses the exact lifted launch and flow. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.OneStage
open BlockArc BlockCheck BlockLearn.Binary EndpointDomain PredictionTarget Storage MvPolynomial
open EndpointForms (box box_iff view launch)
open EndpointRelation (start holds)
open BlockLearn (Bits ulp ulp_pos)

variable (q : Query)

def precision := q.p+5
def order := precision q + width q + 2
def answer := Taylor.leaf q.m q.T (width q) (precision q) (launch q)
def output (i : Physical) : SignPoly := X (.inr (.inl i)) - C (answer q i)
def record : Data :=
  ⟨radius q,order q,
    [(EndpointForms.maskForm (EndpointForms.seed (launch q)),[box q.tolerance (output q)])],
    answer q⟩

variable {q}

private theorem pin (apart : ∀ i j, i ≠ j → 0 < q.square i j) (x : Z) :
    domain (record q) 0 x ↔ x = start q := by
  simpa only [Signs.pin,Signs.both_iff,Signs.graphTest_iff,Signs.table_iff] using!
    Signs.pin_iff (fun _ => x) apart

private theorem link_iff (x y : Z) :
    link (record q) 0 x y ↔ valid y ∧
      ∀ i, |y (.inl i) - (answer q i:ℝ)| ≤ 1/(10*2^q.p) := by
  change (valid y ∧ holds [box q.tolerance (output q)] x y) ↔ _
  simp only [holds,List.mem_singleton,exists_eq_left,box_iff,output,map_sub,map_X,map_C,
    eval_X,eval_C,Sum.elim_inr,Query.tolerance,Rat.cast_div,Rat.cast_one,
    Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]
  rfl

private theorem large (ok : fits q = true) : (radius q:ℝ) ≤ 2^width q := by
  exact_mod_cast (le_abs_self _).trans (launch_room ok).2.2.mag

private theorem accurate (ok : fits q = true) (i : Physical) :
    |(answer q i:ℝ) - realStep q.m q.T (start q) (.inl i)| ≤ ulp (precision q) := by
  obtain ⟨room,safe,_⟩ := launch_room ok
  have valid := ((pin ((fits_iff q).mp ok).2.1 _).mpr rfl).1
  have eq : inflate (EndpointForms.cast (launch q)) = start q := by
    rw [EndpointForms.launch_eq,inflate_view,valid.2]
  have e := Taylor.accurate (precision q) safe (large ok) (launch q)
    (by rw [eq]; exact valid.1) (by rwa [eq])
  rw [eq] at e
  simpa only [Real.dist_eq] using! (dist_le_pi_dist _ _ i).trans e

theorem accepted (ok : fits q = true) : Pass q (record q) := by
  obtain ⟨mass,apart,_⟩ := (fits_iff q).mp ok
  obtain ⟨room,safe,_⟩ := launch_room ok
  have depth : top (record q) = 0 := rfl
  have step_eq : step q (record q) = q.T := by rw [step,depth,pow_zero,div_one]
  refine { mass,apart,launch := ?_,small := ?_,room := ?_,nest := ?_,
           middle := ?_,double := ?_,last := ?_,base := ?_ }
  · rw [depth,pin apart]
  · rw [step_eq]; exact safe
  · intro x hx
    rw [(pin apart x).mp hx]
    exact room
  · rw [depth]; exact fun j h => (Nat.not_lt_zero j h).elim
  · rw [depth]; exact fun j h => (Nat.not_lt_zero j h).elim
  · rw [depth]; exact fun j h => (Nat.not_lt_zero j h).elim
  · rw [depth]
    exact fun _ h => ((link_iff _ _).mp h).2
  · intro x y hx vy dy
    rw [(pin apart x).mp hx] at dy
    refine (link_iff _ _).mpr ⟨vy,fun i => ?_⟩
    let z := realStep q.m q.T (start q) (.inl i)
    let w := jet q (record q) (start q) (.inl i)
    have tol : (radius q:ℝ)*ulp (order q) ≤ ulp (precision q) := by
      apply (mul_le_mul_of_nonneg_right (large ok) (ulp_pos _).le).trans
      rw [ulp,ulp,order,pow_add,pow_add]
      field_simp
      norm_num
    have h₁ : |w - y (.inl i)| ≤ ulp (precision q) := (dy _).trans tol
    have h₂ : |w - z| ≤ ulp (precision q) := by
      apply le_trans _ tol
      simp only [w,jet,step_eq,show (record q).order = order q from rfl]
      simpa only [z,← BlockLearn.Cell.coeff_poly] using
        (safe.expansion (step_arc safe room)).tail (.inl i) (order q)
    have h₃ : |(answer q i:ℝ) - z| ≤ ulp (precision q) := accurate ok i
    have sum : 3*ulp (precision q) ≤ 1/(10*2^q.p) := by
      rw [ulp,precision,pow_add]
      field_simp
      norm_num
    linarith [abs_sub_comm w (y (.inl i)),abs_sub_comm (answer q i:ℝ) z,
      abs_sub_le (y (.inl i)) w z,abs_sub_le (y (.inl i)) z (answer q i:ℝ)]

theorem complete (q : Query) : fits q = true ↔ ∃ d, Pass q d ∧ top d = 0 :=
  ⟨fun ok => ⟨record q,accepted ok,rfl⟩,fun ⟨_,pass,single⟩ => necessary pass single⟩

def cost (q : Query) := width q+1+(order q+order q+4)

private theorem answer_bits (ok : fits q = true) (i : Physical) :
    Bits (cost q) (answer q i) := by
  obtain ⟨room,safe,_⟩ := launch_room ok
  have bound : |realStep q.m q.T (start q) (.inl i)| ≤ (radius q:ℝ) := by
    obtain ⟨z,_,endpt,dz⟩ := step_arc safe room
    rw [← endpt]
    exact (norm_le_pi_norm _ _).trans (dz 1 ⟨zero_le_one,le_rfl⟩).1
  have one : ulp (precision q) ≤ 1 := div_le_self zero_le_one (one_le_pow₀ (by norm_num))
  have mag : |(answer q i:ℝ)| ≤ 2^(width q+1) := by
    rw [pow_succ]
    have tri := abs_sub_le (answer q i:ℝ) (realStep q.m q.T (start q) (.inl i)) 0
    rw [sub_zero,sub_zero] at tri
    linarith [accurate ok i,large ok,safe.1]
  refine BlockLearn.Grid.bits (d := 2^(order q+order q+4)) (h := width q+1)
    ⟨?_,by exact_mod_cast mag⟩ (by positivity) le_rfl
  simp only [answer,Taylor.leaf,BlockLearn.Cell.endpoint,BlockTrain.Net.tabulate_eq]
  exact BlockLearn.Grid.chop_den ..

theorem linear (ok : fits q = true) :
    recordWire.len (record q) ≤ 10^22*(query.len q+1) := by
  have le : query.len q + 4 ≤ cost q := by
    unfold cost order width height Fifth.bits BlockLearn.InputBits.squareSize
    omega
  have prec := (BlockLearn.Binary.Trial.fields q).2
  have boxSize := (launch_room ok).2.2
  have tol : Bits (cost q) q.tolerance := by
    have ten : Bits 4 10 := by constructor <;> decide
    exact ((Bits.one 0).div (ten.mul (Bits.two _))).mono (by omega)
  have stages : Many (0+1) (fun z => FormSize 1 36 1 (guardHeight (cost q)) z.1 ∧
      FormSize 1 36 1 (guardHeight (cost q)) z.2) (record q).stages := by
    refine ⟨le_rfl,?_⟩
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    refine ⟨mask (Storage.singleton fun i => (fields q i).mono (by omega)),le_rfl,?_⟩
    intro row mem
    obtain rfl := List.mem_singleton.mp mem
    exact line_mono (boxed tol fun i =>
      (Short.var (Sum.inr (Sum.inl i) : Vars)).sub (Short.const (answer_bits ok i)))
      (by simp [Physical,Body]) le_rfl le_rfl
  apply (record_len (d := record q) (boxSize.mono (by unfold guardHeight cost; omega))
    stages (answer_bits ok)).trans
  rw [show (record q).order = order q from rfl]
  simp only [recordCost,formCost,polyCost,listCost,guardHeight,cost,order,precision,width,
    height,Fifth.bits,BlockLearn.InputBits.squareSize]
  norm_num
  omega

end ThreeBody.EndpointDiscovery.OneStage

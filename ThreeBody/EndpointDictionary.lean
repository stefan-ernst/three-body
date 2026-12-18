module

public import ThreeBody.EndpointPatternCost
public import ThreeBody.EndpointRounding
import Mathlib.Tactic.Linarith

/-! A signed multistage trial given only the numerical plan, signs
and height and iteration caps. No proposed answer or grouping of
signs is supplied. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Patterns
open BlockArc BlockCheck Storage Signs EndpointDomain
open EndpointRelation (start)
open Request (Solver)
open BlockLearn (Bits)

def cut (q : Query) (d : Data) (i : Physical) (high : Bool) (x : ℚ) :=
  let z := coord 1 (.inl i)
  let p := if high then MvPolynomial.C (x+q.tolerance) - z
                   else z - MvPolynomial.C (x-q.tolerance)
  (pin q).both ((rel d (top d) 0 1).both (ge p).neg)

def select (q : Query) (d : Data) (o : Solver) (b : ℕ) : Answer := fun i =>
  Rounding.recover (fun x => askBit o (cut q d i true x))
    (fun x => askBit o (cut q d i false x)) b

def candidate (c : Plan) (q : Query) (o : Solver) (b fuel : ℕ) :=
  let s := tables c q o fuel
  c.data s (select q (c.data s 0) o b)

def solve (c : Plan) (q : Query) (b fuel : ℕ) (o : Solver) : Option Data :=
  if gate q (c.data [] 0) then
    let d := candidate c q o b fuel
    if askBit o (violation q d) then none else some d
  else none

variable {q : Query} {d e : Data} {c : Plan} {o : Solver} {b fuel : ℕ}

theorem cut_iff (ok : Answers o) (apart : ∀ i j, i ≠ j → 0 < q.square i j)
    (d : Data) (i : Physical) (high : Bool) (x : ℚ) :
    askBit o (cut q d i high x) = true ↔
      ∃ y, link d (top d) (start q) y ∧
        (if high then (x:ℝ) + 1/(10*2^q.p) < y (.inl i)
         else y (.inl i) < (x:ℝ) - 1/(10*2^q.p)) := by
  rw [askBit,ok,Sat]
  cases high <;>
    simp [cut,pin_iff _ apart,coord,val,Function.uncurry,Query.tolerance,lt_sub_iff_add_lt] <;>
    constructor
  all_goals
    first
    | rintro ⟨v,hv,hy,h⟩; rw [hv] at hy; exact ⟨_,hy,h⟩
    | rintro ⟨y,hy,h⟩; exact ⟨![start q,y,0],rfl,hy,h⟩

theorem select_on {Y : Z → Prop}
    (cuts : ∀ i high x, askBit o (cut q d i high x) = true ↔
      ∃ y, Y y ∧ (if high then (x:ℝ) + 1/(10*2^q.p) < y (.inl i)
        else y (.inl i) < (x:ℝ) - 1/(10*2^q.p)))
    (last : ∀ y, Y y → ∀ i, |y (.inl i) - (d.answer i:ℝ)| ≤ 1/(10*2^q.p))
    (small : ∀ i, Bits b (d.answer i)) :
    ∀ y, Y y → ∀ i, |y (.inl i) - (select q d o b i:ℝ)| ≤ 1/(10*2^q.p) := by
  intro y hy i
  have bit := cuts i
  have hi (x) (h : askBit o (cut q d i true x) = true) : x < d.answer i := by
    obtain ⟨z,hz,lt⟩ := (bit true x).mp h
    simp only [↓reduceIte] at lt
    exact_mod_cast (show (x:ℝ) < d.answer i by linarith [(abs_le.mp (last z hz i)).2])
  have lo (x) (h : askBit o (cut q d i false x) = true) : d.answer i < x := by
    obtain ⟨z,hz,lt⟩ := (bit false x).mp h
    simp only [Bool.false_eq_true,↓reduceIte] at lt
    exact_mod_cast (show (d.answer i:ℝ) < x by linarith [(abs_le.mp (last z hz i)).1])
  obtain ⟨up,down⟩ := Rounding.recover_ok (small i) hi lo
  let a := select q d o b i
  have left : ¬ (a:ℝ) + 1/(10*2^q.p) < y (.inl i) := fun lt =>
    Bool.false_ne_true (up.symm.trans ((bit true a).mpr ⟨y,hy,lt⟩))
  have right : ¬ y (.inl i) < (a:ℝ) - 1/(10*2^q.p) := fun lt =>
    Bool.false_ne_true (down.symm.trans ((bit false a).mpr ⟨y,hy,lt⟩))
  change |y (.inl i) - (a:ℝ)| ≤ _
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem select_ok (ok : Answers o) (pass : Pass q d) (small : ∀ i, Bits b (d.answer i)) :
    Pass q {d with answer := select q d o b} :=
  { pass with last := select_on (cut_iff ok pass.apart d) pass.last small }

theorem success (ok : Answers o) (enough : budget c < fuel)
    (fit : Fits c e) (pass : Pass q e) (small : ∀ i, Bits b (e.answer i)) :
    solve c q b fuel o = some (candidate c q o b fuel) ∧
    Pass q (candidate c q o b fuel) ∧ Below (candidate c q o b fuel) e := by
  obtain ⟨g,all⟩ := complete (q := q) ok enough
  have gateOk : gate q (c.data [] 0) = true := by
    apply (gate_iff ..).mpr
    refine ⟨pass.mass,pass.apart,?_⟩
    have h := pass.small
    rw [step,fit.1,fit.2.1] at h
    rw [step,depth]
    exact h
  have found : Pass q (candidate c q o b fuel) := select_ok ok (all e fit pass) small
  refine ⟨?_,found,g.least _ fit pass⟩
  rw [solve,ite_eq_left gateOk]
  exact ite_eq_right (fun h => (violation_iff ..).mp ((ok _).mp h) found)

theorem sound (ok : Answers o) (hit : solve c q b fuel o = some d) :
    Fits c d ∧ Pass q d ∧ Correct q.input q.T q.p (fun i => (d.answer i:ℝ)) := by
  simp only [solve] at hit
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  rename_i no
  obtain rfl := Option.some.inj hit
  have pass : Pass q (candidate c q o b fuel) := by
    by_contra bad
    exact no ((ok _).mpr ((violation_iff ..).mpr bad))
  have g := (saturation ok (q := q) (c := c) (s := []) ⟨.nil,by simp,by simp⟩ fuel).1
  exact ⟨g.fits _,pass,pass.certified.sound⟩

end ThreeBody.EndpointDiscovery.Patterns

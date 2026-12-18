module

public import ThreeBody.EndpointJetGrid
public import ThreeBody.EndpointSignLength

/-! TB-108. The entire counterexample question is polynomial in the
binary query and candidate, including the jet, launch pin, three graph
tests and repeated tables. No hypothesis about how the data were found. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Signs.Sized
open BlockArc BlockCheck BlockLearn.Binary Storage Polynomial EndpointDomain
open BlockLearn (Bits)
open BlockLearn.Cell (Safe)

variable {k : ℕ} {q : Query} {d : Data}

def graphCost : ℕ[X] := C (Finset.univ.sup fun a => wire.len (graphTest a))

theorem graph (a : Slot) : Sized k graphCost (graphTest a) := by
  rw [Sized,graphCost,eval_C]
  exact Finset.le_sup (f := fun a => wire.len (graphTest a)) (Finset.mem_univ a)

def list (n : ℕ) (p : ℕ[X]) := C n + 1 + C n * p

/-- Account for the initial physical singleton as a rational table.
Its height grows with the launch fields; the number of signs is fixed. -/
def seedCost :=
  list 1 (list 36 (list ((1+1)^42) (42*(1+1) + (4*(X+(0+X+1)+1)+7))))

private theorem seed {q : Query} (input : BlockLearn.InputBits q k) :
    formWire.len (EndpointForms.maskForm (EndpointForms.seed (EndpointForms.launch q))) ≤
      seedCost.eval k := by
  have fields : ∀ i, Bits k (EndpointForms.launch q i) := by
    rintro (⟨i,j⟩|⟨i,j⟩)
    · exact input.pos i j
    · exact input.vel i j
  simp only [seedCost,list,eval_add,eval_C,eval_mul,eval_ofNat,eval_X,eval_zero,eval_one]
  exact form_len (mask (Storage.singleton fields))

def pinCost := join graphCost (tableCost.comp seedCost)

theorem pinned (r : Record q d k) : Sized k pinCost (pin q) := by
  apply (graph 0).both
  rw [Sized,eval_comp]
  exact form (seed r.input) 0 0

def branch := join graphCost tableCost

theorem domain (r : Record q d k) (j a) : Sized k branch (dom d j a) :=
  (graph a).both (form (r.stages j).1 a a)

theorem relation (r : Record q d k) (j a b) : Sized k branch (rel d j a b) :=
  (graph b).both (form (r.stages j).2 a b)

def levelCost := arrow branch
  (join branch (arrow branch (join branch (arrow branch branch))))

theorem doubling (r : Record q d k) (j) : Sized k levelCost (level d j) :=
  (domain r (j+1) 0).imp ((domain r j 0).both ((relation r j 0 1).imp
    ((domain r j 1).both ((relation r j 1 2).imp (relation r (j+1) 0 2)))))

def roomCost := allCost (C (Fintype.card Coord)) (boxCost 1 0 (X+0+1))

theorem space (r : Record q d k) : Sized k roomCost (room d) := by
  apply univ
  intro i
  apply box
  · rw [eval_one,eval_zero]
    exact Short.var _
  · rw [eval_add,eval_add,eval_X,eval_zero,eval_one]
    exact r.radius.sub (Bits.one _)

def outputCost := allCost (C (Fintype.card Physical)) (boxCost 1 (0+X+1) (0+(4+X)))

theorem answer (r : Record q d k) : Sized k outputCost (output q d) := by
  apply univ
  intro i
  apply box
  · simp only [eval_one,eval_add,eval_zero,eval_X]
    exact (Short.var _).sub (Short.const (r.answer i))
  · simp only [eval_add,eval_zero,eval_ofNat,eval_X]
    have ten : Bits 4 10 := ⟨by decide,by decide⟩
    exact (Bits.one 0).div (ten.mul ((Bits.two _).mono r.precision))

def jetCost :=
  let H := X+1+(X*X+5*X*X)
  allCost (C (Fintype.card Coord)) (boxCost (5*X+1) (H+0+1) (X+(0+X)))

theorem jet (r : Record q d k) (safe : Safe q.m (step q d) d.R) :
    Sized k jetCost (near q d) := by
  apply univ
  intro i
  apply box
  · simp only [eval_add,eval_one,eval_zero,eval_mul,eval_X,eval_ofNat]
    have s := series_short r.input r.depth r.order safe i
    exact (s.renameTo (f := Prod.mk (0 : Slot)) (fun _ _ h => (Prod.mk.inj h).2)).sub
      ((Short.var _).mono (by omega) le_rfl)
  · simp only [eval_add,eval_zero,eval_X]
    exact r.radius.mul ((Bits.one 0).div ((Bits.two _).mono r.order))

def testCost :=
  join (arrow pinCost (join branch (arrow branch outputCost)))
    (join (arrow branch (join roomCost (arrow graphCost (arrow jetCost branch))))
      (allCost X levelCost))

theorem tests_size (r : Record q d k) (safe : Safe q.m (step q d) d.R) :
    Sized k testCost (tests q d) := by
  have launch := (pinned r).imp ((domain r (top d) 0).both
    ((relation r (top d) 0 1).imp (answer r)))
  have base := (domain r 0 0).imp ((space r).both
    ((graph 1).imp ((jet r safe).imp (relation r 0 0 1))))
  exact launch.both (base.both (all (N := X) (f := level d) (by simpa using r.depth)
    (fun j _ => doubling r j)))

def checkCost := testCost + 4 + empty

theorem verification (q : Query) (d : Data) (le : Request.checkWire.len (q,d) ≤ k) :
    Sized k checkCost (violation q d) := by
  unfold violation
  split
  · rename_i ok
    have t := (tests_size (record_input le) ((gate_iff q d).mp ok).2.2).neg
    exact t.enlarge (by simp only [checkCost,eval_add]; exact Nat.le_add_right ..)
  · rw [Sized,checkCost,eval_add,empty,eval_C]
    exact Nat.le_add_left ..

end ThreeBody.EndpointDiscovery.Signs.Sized

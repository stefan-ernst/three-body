module

public import ThreeBody.EndpointSignGraph

/-! TB-108. The complement of acceptance is a single existential
integer-sign question. This includes the empty-stage default, both
time directions, and data with no discovery or safety promise. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Signs
open BlockArc BlockCheck BlockLearn EndpointDomain MvPolynomial
open EndpointRelation (start)

variable (q : Query) (d : Data)

/-- Every comparison here is on rationals. -/
def gate : Bool := decide (
  (∀ i, 0 < q.m i) ∧ (∀ i j, i ≠ j → 0 < q.square i j) ∧
  1 ≤ d.R ∧ 5*(|step q d| * scale q.m)*d.R^5 ≤ 1/4)

theorem gate_iff : gate q d = true ↔ (∀ i, 0 < q.m i) ∧
    (∀ i j, i ≠ j → 0 < q.square i j) ∧ Cell.Safe q.m (step q d) d.R := by
  rw [gate,decide_eq_true_eq,Cell.Safe,← scale_eq]
  rw [← show ((1/4 : ℚ) : ℝ) = 1/4 by norm_num]
  norm_cast

def room (d : Data) := each fun i => within (coord 0 i) (d.R-1)
def near := each fun i => within (rename (Prod.mk 0) (series q d i) - coord 1 i)
  (d.R * (1/2^d.order))
def output := each fun i => within (coord 1 (.inl i) - C (d.answer i)) q.tolerance

def level (d : Data) (j : ℕ) := implies (dom d (j+1) 0)
  ((dom d j 0).both (implies (rel d j 0 1)
    ((dom d j 1).both (implies (rel d j 1 2) (rel d (j+1) 0 2)))))

def tests :=
  (implies (pin q) ((dom d (top d) 0).both (implies (rel d (top d) 0 1) (output q d)))).both
    ((implies (dom d 0 0) ((room d).both
      (implies (graphTest 1) (implies (near q d) (rel d 0 0 1))))).both
      (every (level d) (List.range (top d))))

def violation := if gate q d then (tests q d).neg else ge 0

variable (v : Point)
theorem room_iff (hr : 1 ≤ (d.R:ℝ)) :
    meaning v (room d) ↔ ‖v 0‖ + 1 ≤ (d.R:ℝ) := by
  rw [← le_sub_iff_add_le,pi_norm_le_iff_of_nonneg (sub_nonneg.mpr hr)]
  simp [room,val,coord,Function.uncurry,Real.norm_eq_abs]

theorem near_iff : meaning v (near q d) ↔
    ∀ i, |jet q d (v 0) i - v 1 i| ≤ (d.R:ℝ) * (1/2^d.order) := by
  have eq : Function.uncurry v ∘ Prod.mk 0 = v 0 := rfl
  simp only [near,each_iff,within_iff,val,coord,map_sub,map_rename,eval_rename,eq,
    series_eq,map_X,eval_X]
  push_cast
  rfl

theorem output_iff : meaning v (output q d) ↔
    ∀ i, |v 1 (.inl i) - (d.answer i:ℝ)| ≤ 1/(10*2^q.p) := by
  simp [output,val,coord,Function.uncurry,Query.tolerance]

private theorem tests_iff (ok : gate q d = true) :
    meaning v (tests q d) ↔
    (v 0 = start q → domain d (top d) (v 0) ∧
      (link d (top d) (v 0) (v 1) →
        ∀ i, |v 1 (.inl i) - (d.answer i:ℝ)| ≤ 1/(10*2^q.p))) ∧
    (domain d 0 (v 0) → ‖v 0‖ + 1 ≤ (d.R:ℝ) ∧
      (valid (v 1) → (∀ i, |jet q d (v 0) i - v 1 i| ≤ (d.R:ℝ) * (1/2^d.order)) →
        link d 0 (v 0) (v 1))) ∧
    (∀ j < top d, domain d (j+1) (v 0) → domain d j (v 0) ∧
      (link d j (v 0) (v 1) → domain d j (v 1) ∧
        (link d j (v 1) (v 2) → link d (j+1) (v 0) (v 2)))) := by
  obtain ⟨_,apart,small⟩ := (gate_iff q d).mp ok
  simp only [tests,level,both_iff,implies_iff,pin_iff v apart,dom_iff,rel_iff,output_iff,
    room_iff d v small.1,graphTest_iff,near_iff,every_iff,List.mem_range]

private theorem all_iff (ok : gate q d = true) :
    (∀ w, meaning w (tests q d)) ↔ Pass q d := by
  simp only [tests_iff q d _ ok]
  constructor
  · intro h
    obtain ⟨mass,apart,small⟩ := (gate_iff q d).mp ok
    refine { mass, apart, small
             launch := ((h ![start q,0,0]).1 rfl).1
             last := fun y => ((h ![start q,y,0]).1 rfl).2
             room := fun x hx => ((h ![x,0,0]).2.1 hx).1
             base := fun x y hx => ((h ![x,y,0]).2.1 hx).2
             nest := fun j hj x hx => ((h ![x,0,0]).2.2 j hj hx).1
             middle := fun j hj x y hx hy => (((h ![x,y,0]).2.2 j hj hx).2 hy).1
             double := fun j hj x y z hx hy => (((h ![x,y,z]).2.2 j hj hx).2 hy).2 }
  · intro a w
    refine ⟨?_,fun hx => ⟨a.room _ hx,a.base _ _ hx⟩,
      fun j hj hx => ⟨a.nest j hj _ hx,fun hy =>
        ⟨a.middle j hj _ _ hx hy,a.double j hj _ _ _ hx hy⟩⟩⟩
    intro eq
    rw [eq]
    exact ⟨a.launch,a.last _⟩

theorem violation_iff : Sat (violation q d) ↔ ¬ Pass q d := by
  unfold violation
  split
  · rename_i ok
    rw [← all_iff q d ok]
    simp [Sat]
  · rename_i bad
    have no : ¬ Pass q d := fun a => bad ((gate_iff q d).mpr ⟨a.mass,a.apart,a.small⟩)
    exact ⟨fun _ => no,fun _ => ⟨0,by simp [val]⟩⟩

end ThreeBody.EndpointDiscovery.Signs

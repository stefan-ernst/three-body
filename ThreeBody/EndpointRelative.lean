module

public import ThreeBody.EndpointEquations
public import ThreeBody.EndpointSignCheck
public import ThreeBody.EndpointComplete
import Mathlib.Tactic.FinCases

/-! TB-108, R20a-i. Restrict all three free state slots of the existing
integer-sign checker. Unused slots can always be filled by the launch. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Equations
open BlockArc BlockCheck EndpointDomain Signs MvPolynomial
open EndpointRelation (start)

variable {q : Query} {c : Data} {n d b : ℕ}

def equations (g : Fin n → LocalPoly) (a : Slot) :=
  each fun i => equal (rename (Prod.mk a) (g i)) 0

def check (q : Query) (c : Data) (g : Fin n → LocalPoly) :=
  (each (equations g)).both (violation q c)

theorem equations_iff (v : Point) (g : Fin n → LocalPoly) (a : Slot) :
    meaning v (equations g a) ↔ ∀ i, aeval (v a) (g i) = 0 := by
  have eq : Function.uncurry v ∘ Prod.mk a = v a := rfl
  simp only [equations,each_iff,equal_iff,val,map_rename,eval_rename,eq,map_zero,eval_map,aeval_def]

theorem check_iff (g : Fin n → LocalPoly) (E : Z → Prop)
    (eq : ∀ x, E x ↔ ∀ i, aeval x (g i) = 0) (init : E (start q)) :
    ¬ Sat (check q c g) ↔ Relative q c E := by
  have law (v : Point) : meaning v (each (equations g)) ↔ ∀ a, E (v a) := by
    simp only [each_iff,equations_iff,eq]
  by_cases ok : gate q c = true
  · obtain ⟨mass,apart,small⟩ := (gate_iff q c).mp ok
    simp only [check,Sat,both_iff,law,violation,ok,↓reduceIte,neg_iff,not_exists,not_and,not_not]
    simp only [tests_iff q c _ ok]
    constructor
    · intro h
      have one (x) (hx : E x) := h ![x,x,x] (by intro i; fin_cases i <;> exact hx)
      have two (x y) (hx : E x) (hy : E y) :=
        h ![x,y,y] (by intro i; fin_cases i <;> first | exact hx | exact hy)
      refine { mass,apart,small
               launch := ⟨((one _ init).1 rfl).1,init⟩
               last := fun y hy => ((two _ _ init hy.2).1 rfl).2 hy.1
               room := fun x hx => ((one _ hx.2).2.1 hx.1).1
               base := fun x y hx vy hy => ((two _ _ hx.2 hy).2.1 hx.1).2 vy
               nest := fun j hj x hx => ⟨((one _ hx.2).2.2 j hj hx.1).1,hx.2⟩
               middle := fun j hj x y hx hy =>
                 ⟨(((two _ _ hx.2 hy.2).2.2 j hj hx.1).2 hy.1).1,hy.2⟩
               double := ?_ }
      intro j hj x y z hx hy hz
      have all : ∀ a, E (![x,y,z] a) := by
        intro a; fin_cases a
        · exact hx.2
        · exact hy.2
        · exact hz.2
      exact ⟨(((h _ all).2.2 j hj hx.1).2 hy.1).2 hz.1,hz.2⟩
    · intro t v hv
      refine ⟨?_,fun hx => ⟨t.room _ ⟨hx,hv 0⟩,fun vy => t.base _ _ ⟨hx,hv 0⟩ vy (hv 1)⟩,?_⟩
      · intro e
        rw [e]
        exact ⟨t.launch.1,fun hy => t.last _ ⟨hy,hv 1⟩⟩
      · intro j hj hx
        exact ⟨(t.nest j hj _ ⟨hx,hv 0⟩).1,fun hy =>
          ⟨(t.middle j hj _ _ ⟨hx,hv 0⟩ ⟨hy,hv 1⟩).1,fun hz =>
            (t.double j hj _ _ _ ⟨hx,hv 0⟩ ⟨hy,hv 1⟩ ⟨hz,hv 2⟩).1⟩⟩
  · have no : ¬ Relative q c E := fun a => ok ((gate_iff ..).mpr ⟨a.mass,a.apart,a.small⟩)
    have bad : Sat (check q c g) := by
      refine ⟨fun _ => start q,(both_iff ..).mpr ⟨(law _).mpr (fun _ => init),?_⟩⟩
      simp [violation,ok,val]
    simp [bad,no]

def Supported (q : Query) (c : Data) (d b : ℕ) : Prop :=
  ∃ (k : ℕ) (g : Fin k → LocalPoly) (U : Fin k → Fin k → LocalPoly),
    (∀ i, (g i).totalDegree ≤ d) ∧ (∀ i j, (U i j).totalDegree ≤ b) ∧
    (∀ i, mkDerivation ℚ (vector q.m (step q c)) (g i) = ∑ j, U i j * g j) ∧
    Relative q c (fun x => ∀ i, aeval x (g i) = 0)

/-- One restriction works for every table at that step, including
failed tables. The comparison quantifies over arbitrary system sizes. -/
theorem uniform (q : Query) (h : ℚ) (d b : ℕ) :
    ∃ n ≤ (d+1)^21, ∃ g : Fin n → LocalPoly, (∀ i, (g i).totalDegree ≤ d) ∧
      (∀ x, zeroSet (learn q h d b) x ↔ ∀ i, aeval x (g i) = 0) ∧
      ∀ c : Data, step q c = h →
        (¬ Sat (check q c g) ↔ Supported q c d b) ∧
        (¬ Sat (check q c g) → Correct q.input q.T q.p (fun i => (c.answer i : ℝ))) := by
  obtain ⟨n,small,g,U,deg,mult,rule,eq⟩ := presentation q h d b
  refine ⟨n,small,g,deg,eq,fun c he => ?_⟩
  subst h
  have iff := check_iff (q := q) (c := c) g _ eq (launch q (step q c) d b)
  refine ⟨iff.trans ⟨fun t => ?_,?_⟩,fun ok => (certified (iff.mp ok)).sound⟩
  · exact ⟨n,g,U,deg,mult,rule,t.restrict ((eq _).mp t.launch.2) (fun x => (eq x).mpr)⟩
  · rintro ⟨k,f,A,df,da,r,t⟩
    exact (transfer f A df da r t).1

theorem supported_iff :
    Supported q c d b ↔ Relative q c (guard q c d b) := by
  obtain ⟨n,_,g,_,eq,works⟩ := uniform q (step q c) d b
  exact (works c rfl).1.symm.trans (check_iff g _ eq (launch q (step q c) d b))

theorem scale (q : Query) (h : ℚ) (p : LocalPoly) : lie q h p = h • lie q 1 p := by
  have vec : vector q.m h = h • vector q.m 1 := by
    funext i; simp [vector,smul_eq_C_mul]
  have eq : mkDerivation ℚ (vector q.m h) = h • mkDerivation ℚ (vector q.m 1) := by
    rw [vec]
    exact map_smul (mkDerivationEquiv ℚ) _ _
  change mkDerivation ℚ (vector q.m h) p = h • mkDerivation ℚ (vector q.m 1) p
  rw [eq]; rfl

theorem unit_le (q : Query) (h : ℚ) (d b : ℕ) : learn q 1 d b ≤ learn q h d b := by
  apply greatest (fixed q 1 d b).1
  intro p hp
  refine ⟨hp,?_⟩
  change lie q h p ∈ products b (learn q 1 d b)
  rw [scale]
  exact (products ..).smul_mem h ((fixed q 1 d b).2 hp).2

theorem rescale (q : Query) (d b : ℕ) (ne : h ≠ 0) :
    learn q h d b = learn q 1 d b := by
  have same : cut q h b = cut q 1 b := by
    funext W
    ext p
    change (p ∈ W ∧ lie q h p ∈ products b W) ↔ (p ∈ W ∧ lie q 1 p ∈ products b W)
    rw [scale]
    exact and_congr_right fun _ => ⟨fun hp => by
      simpa only [inv_smul_smul₀ ne] using (products b W).smul_mem h⁻¹ hp,
      (products b W).smul_mem _⟩
  rw [learn,same]; rfl

/-- Choose equations once at unit step. They work for all precisions,
dates of either sign and depths. At zero time the scaled field vanishes,
so comparison with *all* systems for that field is separate. -/
theorem all_dates (q : Query) (d b : ℕ) :
    ∃ n ≤ (d+1)^21, ∃ g : Fin n → LocalPoly, (∀ i, (g i).totalDegree ≤ d) ∧
      (∀ x, zeroSet (learn q 1 d b) x ↔ ∀ i, aeval x (g i) = 0) ∧
      ∀ (T : ℚ), T ≠ 0 → ∀ (p : ℕ) (c : Data), let r := {q with T := T, p := p}
        (¬ Sat (check r c g) ↔ Supported r c d b) ∧
        (¬ Sat (check r c g) → Correct r.input T p (fun i => (c.answer i : ℝ))) := by
  obtain ⟨n,small,g,_,deg,_,_,eq⟩ := presentation q 1 d b
  refine ⟨n,small,g,deg,eq,?_⟩
  intro T ne p c r
  have nz : step r c ≠ 0 := div_ne_zero ne (by positivity)
  have same : learn r (step r c) d b = learn q 1 d b := rescale r d b nz
  have iff : ¬ Sat (check r c g) ↔ Relative r c (guard r c d b) :=
    check_iff g _ (by rw [guard,same]; exact eq) (launch r (step r c) d b)
  exact ⟨iff.trans supported_iff.symm,fun t => (certified (iff.mp t)).sound⟩

/-- With every choice of degree caps, the new test can accept all
ordinary signed queries. It need not use any prescribed table. -/
theorem complete (q : Query) (d b : ℕ) :
    (∃ x v, Spatial.Clip.Arc q.input x v q.T) ↔ ∃ c, Relative q c (guard q c d b) := by
  constructor
  · rintro ⟨x,v,arc⟩
    obtain ⟨i,t⟩ := Mesh.complete truth_exact arc
    let c := Mesh.trial truth q i
    exact ⟨c,{
      mass := t.mass
      apart := t.apart
      launch := ⟨t.launch,launch q (step q c) d b⟩
      small := t.small
      room := fun x hx => t.room x hx.1
      nest := fun j hj x hx => ⟨t.nest j hj x hx.1,hx.2⟩
      middle := fun j hj x y hx hy => ⟨t.middle j hj x y hx.1 hy.1,hy.2⟩
      double := fun j hj x y z hx hy hz => ⟨t.double j hj x y z hx.1 hy.1 hz.1,hz.2⟩
      last := fun y hy => t.last y hy.1
      base := fun x y hx vy _ => t.base x y hx.1 vy }⟩
  · rintro ⟨c,t⟩
    obtain ⟨x,v,a,_⟩ := (certified t).sound
    exact ⟨x,v,a⟩

end ThreeBody.EndpointDiscovery.Equations

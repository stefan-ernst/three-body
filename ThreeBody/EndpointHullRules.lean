module

public import ThreeBody.EndpointHull

/-! A geometric promise on the actual positive rule conclusions.
The targets can be arbitrary sets. There is no membership oracle,
endpoint approximant, nor supplied relation between adjacent dates. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Hull
open BlockArc BlockCheck EndpointDomain Patterns Signs

structure Job (b : ℕ) where
  m : ℕ
  R : ℚ
  order : ℕ
  height : ℕ
  features : Family b

abbrev Bank (b : ℕ) := Key → Samples b
abbrev Targets := Key → Target

variable {b : ℕ} (c : Job b) (U : Targets)

def Job.plan : Plan := ⟨c.m,c.R,c.order,[]⟩
def Job.data (s : Bank b) (z : Answer) : Data :=
  ⟨c.R,c.order,List.ofFn fun i : Fin (c.m+1) =>
    (form c.features (s (i.val,false)),form c.features (s (i.val,true))),z⟩

@[simp] theorem Job.depth (s : Bank b) (z) : top (c.data s z) = c.m := by
  simp [top,Job.data]

theorem Job.entry (s : Bank b) (z) (k : Key) (le : k.1 ≤ c.m) :
    field (c.data s z) k = form c.features (s k) := by
  obtain ⟨j,t⟩ := k
  have lt : j < c.m+1 := Nat.lt_succ_of_le le
  cases t <;> simp only [Patterns.field,Job.data,List.getElem?_ofFn,dite_eq_left lt,
    Option.getD_some,Bool.false_eq_true,↓reduceIte]

def D (j : ℕ) (x : Z) := valid x ∧ outer c.features c.height (U (j,false)) x x
def S (j : ℕ) (x y : Z) := valid y ∧ outer c.features c.height (U (j,true)) x y

def GoodBank (s : Bank b) := ∀ k, Good c.features c.height (U k) (s k)

/-- Apply the rules to enlarged sets; demand their conclusions
in the smaller targets. The answer z is only a proof witness. -/
structure Margin (q : Query) (z : Answer) : Prop where
  mass : ∀ i, 0 < q.m i
  apart : ∀ i j, i ≠ j → 0 < q.square i j
  safe : BlockLearn.Cell.Safe q.m (q.T / 2^c.m) c.R
  unit : ∀ k, ∀ x y, U k x y → ∀ i, |φ c.features x y i| ≤ 1
  launch : U (c.m,false) (EndpointRelation.start q) (EndpointRelation.start q)
  room : ∀ x, D c U 0 x → ‖x‖ + 1 ≤ (c.R:ℝ)
  nest : ∀ j < c.m, ∀ x, D c U (j+1) x → U (j,false) x x
  middle : ∀ j < c.m, ∀ x y, D c U (j+1) x → S c U j x y → U (j,false) y y
  double : ∀ j < c.m, ∀ x y w, D c U (j+1) x →
    S c U j x y → S c U j y w → U (j+1,true) x w
  base : ∀ x y, D c U 0 x → valid y →
    (∀ i, |(∑ l ∈ Finset.range (c.order+1),
      MvPolynomial.eval x (BlockLearn.Cell.poly q.m (q.T / 2^c.m) l i)) - y i| ≤
        (c.R:ℝ) * (1/2^c.order)) → U (0,true) x y
  last : ∀ y, S c U c.m (EndpointRelation.start q) y →
    ∀ i, |y (.inl i) - (z i:ℝ)| ≤ 1/(10*2^q.p)

variable {c U} {q : Query} {z : Answer} {s : Bank b}

theorem GoodBank.dom (g : GoodBank c U s) {j : ℕ} (le : j ≤ c.m) {x : Z}
    (h : domain (c.data s z) j x) : D c U j x := by
  have r : EndpointRelation.holds (field (c.data s z) (j,false)) x x := h.2
  rw [c.entry _ _ _ le] at r
  exact ⟨h.1,(g _).inside r⟩

theorem GoodBank.rel (g : GoodBank c U s) {j : ℕ} (le : j ≤ c.m) {x y : Z}
    (h : link (c.data s z) j x y) : S c U j x y := by
  have r : EndpointRelation.holds (field (c.data s z) (j,true)) x y := h.2
  rw [c.entry _ _ _ le] at r
  exact ⟨h.1,(g _).inside r⟩

theorem Margin.required (m : Margin c U q z) (g : GoodBank c U s)
    (k : Key) (le : k.1 ≤ c.m) (v : Point) (h : meaning v (need q (c.data s 0) k)) :
    U k (v 0) (v (slot k)) := by
  obtain ⟨j,t⟩ := k
  change j ≤ c.m at le
  cases t
  · change U (j,false) (v 0) (v 0)
    by_cases eq : j = c.m
    · simp only [need,Job.depth,eq,Bool.false_eq_true,↓reduceIte,pin_iff v m.apart] at h
      rw [eq,h]
      exact m.launch
    · have lt := lt_of_le_of_ne le eq
      simp only [need,Job.depth,eq,Bool.false_eq_true,↓reduceIte,either_iff,dom_iff,
        both_iff,rel_iff] at h
      rcases h with hx | ⟨hy,hyx⟩
      · exact m.nest j lt _ (g.dom lt hx)
      · exact m.middle j lt _ _ (g.dom lt hy) (g.rel le hyx)
  · change U (j,true) (v 0) (v 1)
    cases j with
    | zero =>
      simp only [need,↓reduceIte,both_iff,dom_iff,graphTest_iff,near_iff,jet,step,Job.depth] at h
      exact m.base _ _ (g.dom le h.1) h.2.1 h.2.2
    | succ j =>
      simp only [need,↓reduceIte,Nat.succ_ne_zero,Nat.add_sub_cancel,both_iff,
        dom_iff,rel_iff] at h
      exact m.double j le _ _ _ (g.dom le h.1) (g.rel (by omega) h.2.1) (g.rel (by omega) h.2.2)

theorem Margin.pass (m : Margin c U q z) (g : GoodBank c U s)
    (cl : Closed q (c.data s 0)) : Pass q (c.data s z) := by
  have cl' : Closed q (c.data s z) := cl
  apply cl'.of_bounds
  · refine (gate_iff ..).mpr ⟨m.mass,m.apart,?_⟩
    rw [step,Job.depth]
    exact m.safe
  · exact fun x hx => m.room x (g.dom (Nat.zero_le _) hx)
  · rw [Job.depth]
    exact fun y hy => m.last y (g.rel le_rfl hy)

end ThreeBody.EndpointDiscovery.Hull

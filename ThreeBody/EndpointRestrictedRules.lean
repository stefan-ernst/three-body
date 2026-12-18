module

public import ThreeBody.EndpointRestricted

/-! TB-108. The solver can use a smaller set than the hidden one.
Rules and separation are needed only for valid points on the hidden set. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Restricted
open BlockArc BlockCheck EndpointDomain Signs Patterns Hull
open EndpointRelation (start)
open Request (Solver)

def onSet (K : Z → Prop) (x : Z) := valid x ∧ K x

structure Rules (K : Z → Prop) (q : Query) (m t : ℕ) (R : ℝ)
    (A E : Targets) (z : Answer) : Prop where
  mass : ∀ i, 0 < q.m i
  apart : ∀ i j, i ≠ j → 0 < q.square i j
  safe : BlockLearn.Cell.Safe q.m (q.T/2^m) R
  launch : A (m,false) (start q) (start q)
  room : ∀ x, onSet K x → E (0,false) x x → ‖x‖+1 ≤ R
  nest : ∀ j < m, ∀ x, onSet K x → E (j+1,false) x x → A (j,false) x x
  mid : ∀ j < m, ∀ x y, onSet K x → onSet K y → E (j+1,false) x x → E (j,true) x y →
    A (j,false) y y
  join : ∀ j < m, ∀ x y w, onSet K x → onSet K y → onSet K w → E (j+1,false) x x →
    E (j,true) x y → E (j,true) y w → A (j+1,true) x w
  base : ∀ x y, onSet K x → E (0,false) x x → onSet K y →
    (∀ i, |(∑ l ∈ Finset.range (t+1), MvPolynomial.eval x
      (BlockLearn.Cell.poly q.m (q.T/2^m) l i)) - y i| ≤ R * (1/2^t)) → A (0,true) x y
  last : ∀ y, onSet K y → E (m,true) (start q) y →
    ∀ i, |y (.inl i) - (z i:ℝ)| ≤ 1/(10*2^q.p)

structure Bounds {b : ℕ} (K : Z → Prop) (c : Job b) (q : Query)
    (A E : Targets) (z : Answer) : Prop where
  rules : Rules K q c.m c.order c.R A E z
  unit : ∀ k x y, A k x y → ∀ i, |φ c.features x y i| ≤ 1
  inside : ∀ k x y, onSet K x → onSet K y → (k.2 = false → x = y) →
    Hull.outer c.features c.height (A k) x y → E k x y

variable {b d h m t r D₀ H N : ℕ} {K : Z → Prop} {c : Job b} {q : Query}
  {A E : Targets} {z : Answer} {o : Solver}

theorem Bounds.training (a : Bounds K c q A E z) (sub : ∀ x, zone q d x → K x) :
    Training (points (zone q d)) c A q := by
  refine ⟨a.unit,?_⟩
  intro s g k le w h
  let v := points (zone q d) w
  have mem (i) (hv : valid (v i)) : onSet K (v i) := ⟨hv,sub _ (w.property i)⟩
  have dom {j i} (l : j ≤ c.m) (hx : domain (c.data s 0) j (v i)) :=
    a.inside (j,false) _ _ (mem i hx.1) (mem i hx.1) (fun _ => rfl) (g.dom l hx).2
  have rel {j i u} (l : j ≤ c.m) (hx : valid (v i)) (hy : link (c.data s 0) j (v i) (v u)) :=
    a.inside (j,true) _ _ (mem i hx) (mem u hy.1) (by simp) (g.rel l hy).2
  change meaning v _ at h
  obtain ⟨j,f⟩ := k
  change j ≤ c.m at le
  cases f
  · change A (j,false) (v 0) (v 0)
    by_cases eq : j = c.m
    · simp only [need,Job.depth,eq,Bool.false_eq_true,↓reduceIte,pin_iff v a.rules.apart] at h
      rw [eq,h]
      exact a.rules.launch
    · have lt := lt_of_le_of_ne le eq
      simp only [need,Job.depth,eq,Bool.false_eq_true,↓reduceIte,either_iff,dom_iff,
        both_iff,rel_iff] at h
      rcases h with hx | ⟨hy,hyx⟩
      · exact a.rules.nest j lt _ (mem 0 hx.1) (dom lt hx)
      · exact a.rules.mid j lt _ _ (mem 1 hy.1) (mem 0 hyx.1) (dom lt hy) (rel le hy.1 hyx)
  · change A (j,true) (v 0) (v 1)
    cases j with
    | zero =>
      simp only [need,↓reduceIte,both_iff,dom_iff,graphTest_iff,near_iff,jet,step,Job.depth] at h
      exact a.rules.base _ _ (mem 0 h.1.1) (dom le h.1) (mem 1 h.2.1) h.2.2
    | succ j =>
      simp only [need,↓reduceIte,Nat.succ_ne_zero,Nat.add_sub_cancel,both_iff,
        dom_iff,rel_iff] at h
      exact a.rules.join j le _ _ _ (mem 0 h.1.1) (mem 2 h.2.1.1) (mem 1 h.2.2.1)
        (dom le h.1) (rel (by omega) h.1.1 h.2.1) (rel (by omega) h.2.1.1 h.2.2)

theorem Bounds.generated (a : Bounds K c q A E z) (sub : ∀ x, zone q d x → K x)
    (ok : AnswersAt (points (zone q d)) o) :
    Equations.Relative q (c.data (train c q o) z) (zone q d) := by
  obtain ⟨g,cl⟩ := finish_at ok (a.training sub)
    (s := fun _ => BlockLearn.Table.initial c.height none) (fun _ => Hull.start)
    (c.limit+1) (by omega)
  have init := Restricted.initial q d
  apply close (e := c.data (train c q o) z) cl _ init
  · intro x hx
    have vx : onSet K x := ⟨hx.1.1,sub _ hx.2⟩
    exact a.rules.room x vx (a.inside (0,false) _ _ vx vx (fun _ => rfl)
      (g.dom (Nat.zero_le _) hx.1).2)
  · rw [Job.depth]
    intro y hy
    have v := (pin_iff (triple init init init).val a.rules.apart).mpr rfl
    have vs : onSet K (start q) := ⟨(graphTest_iff ..).mp v.1,sub _ init⟩
    have vy : onSet K y := ⟨hy.1.1,sub _ hy.2⟩
    exact a.rules.last y vy (a.inside (c.m,true) _ _ vs vy (by simp) (g.rel le_rfl hy.1).2)
  · refine (gate_iff ..).mpr ⟨a.rules.mass,a.rules.apart,?_⟩
    rw [step,Job.depth]
    exact a.rules.safe

theorem Bounds.recover (a : Bounds K c q A E z) (sub : ∀ x, zone q d x → K x)
    (ok : Answers o) (sz : ∀ i, BlockLearn.Bits h (z i)) :
    ∃ e, trial c q h (restrict (mask q d) o) = some e := by
  have yes : gate q (c.plan.data [] 0) = true := by
    refine (gate_iff ..).mpr ⟨a.rules.mass,a.rules.apart,?_⟩
    rw [step,Patterns.depth]
    exact a.rules.safe
  have good := answers ok q d
  have pass : Equations.Relative q (proposal c q (restrict (mask q d) o) h) (zone q d) :=
    select good (a.generated sub good) sz
  rw [trial,ite_eq_left yes,Hull.run,ite_eq_right ((accepts ok q d _).mpr pass)]
  exact ⟨_,rfl⟩

def Separated (K : Z → Prop) (r D₀ H N : ℕ) (A E : Targets) :=
  ∀ k x y, onSet K x → onSet K y → (k.2 = false → x = y) → ¬ E k x y →
    ∃ P : MvPolynomial Storage.Vars ℝ, P.totalDegree ≤ D₀ ∧ Chart.mass P ≤ 2^H ∧
      (∀ u v, A k u v → |MvPolynomial.eval (scaled r u v) P| ≤ 1) ∧
      1+1/(N:ℝ) < |MvPolynomial.eval (scaled r x y) P|

theorem recover (ok : Answers o) (sub : ∀ x, zone q d x → K x)
    (rules : Rules K q m t (2^r) A E z) (ans : ∀ i, BlockLearn.Bits h (z i)) (pos : 0 < N)
    (cube : ∀ l x y, A l x y → ‖x‖ ≤ 2^r ∧ ‖y‖ ≤ 2^r)
    (sep : Separated K r D₀ H N A E) {n : ℕ} (le : allowance m r t D₀ H N h ≤ n) :
    ∃ e, Hull.scan q n (restrict (mask q d) o) = some e := by
  let a := allowance m r t D₀ H N h
  let f := boost D₀ N * D₀
  have bounds : Bounds K (grid m r t f a) q A E z := by
    refine ⟨by simpa only [grid,Rat.cast_pow,Rat.cast_ofNat] using rules,
      fun l x y u => unit_cube (cube l x y u).1 (cube l x y u).2,?_⟩
    intro l x y vx vy diag ho
    by_contra no
    obtain ⟨P,deg,ht,small,big⟩ := sep _ _ _ vx vy diag no
    exact big.not_ge (attenuate pos deg ht small (a := a) (by unfold a allowance; omega) ho)
  apply first_hit (Nat.lt_succ_of_le le)
  apply first_hit (j := m) (by unfold allowance; omega)
  apply first_hit (j := r) (by unfold allowance; omega)
  apply first_hit (j := t) (by unfold allowance; omega)
  apply first_hit (j := f) (by unfold f allowance; omega)
  exact bounds.recover sub ok (fun i => (ans i).mono (by unfold allowance; omega))

end ThreeBody.EndpointDiscovery.Restricted

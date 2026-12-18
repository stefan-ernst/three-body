module

public import ThreeBody.EndpointRelative

/-! TB-108, R20a-jet. A finite successful derivative test certifies
its own seeds. Only the seeds occur in the three-state test. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.JetSeeds
open BlockArc BlockCheck EndpointDomain Equations Signs MvPolynomial
open EndpointRelation (start)

def row (q : Query) (p : LocalPoly) (i : ℕ) := (lie q 1)^[i] p

def Closes (q : Query) (p : LocalPoly) (l : ℕ) (u : Fin (l+1) → LocalPoly) :=
  (∀ i : Fin (l+1), aeval (start q) (row q p i) = 0) ∧
    row q p (l+1) = ∑ i, u i * row q p i

def shift {l : ℕ} (u : Fin (l+1) → LocalPoly) (i j : Fin (l+1)) : LocalPoly :=
  if h : i.val+1 < l+1 then if j = ⟨i.val+1,h⟩ then 1 else 0 else u j

variable {q : Query} {p : LocalPoly} {l : ℕ} {u : Fin (l+1) → LocalPoly}

theorem next (q : Query) (p : LocalPoly) (i : ℕ) :
    row q p (i+1) = mkDerivation ℚ (vector q.m 1) (row q p i) := by
  rw [row,Function.iterate_succ_apply']; rfl

theorem Closes.system (a : Closes q p l u) (i : Fin (l+1)) :
    mkDerivation ℚ (vector q.m 1) (row q p i) = ∑ j, shift u i j * row q p j := by
  rw [← next]
  by_cases h : i.val+1 < l+1
  · simp [shift,h,ite_mul]
  · simp only [shift,dite_eq_right h]
    rw [show i.val+1 = l+1 by omega]
    exact a.2

def cost (q : Query) (p : LocalPoly) {l : ℕ} (u : Fin (l+1) → LocalPoly) :=
  Finset.univ.sup fun i : Fin (l+1) =>
    max (row q p i).totalDegree (Finset.univ.sup fun j => (shift u i j).totalDegree)

theorem Closes.member (a : Closes q p l u) {d : ℕ} (le : cost q p u ≤ d) (h : ℚ) :
    p ∈ learn q h d d := by
  have bound (i : Fin (l+1)) := (Finset.le_sup (s := Finset.univ)
    (f := fun i : Fin (l+1) =>
      max (row q p i).totalDegree (Finset.univ.sup fun j => (shift u i j).totalDegree))
    (Finset.mem_univ i)).trans le
  have inc := captures (q := q) (h := 1) (d := d) (b := d)
    (fun i : Fin (l+1) => row q p i) (shift u)
    (fun i => (max_le_iff.mp (bound i)).1)
    (fun i j => (Finset.le_sup (f := fun j => (shift u i j).totalDegree)
      (Finset.mem_univ j)).trans (max_le_iff.mp (bound i)).2) a.1 a.system
  exact unit_le q h d d (inc 0)

/-- The polynomial multiples of the shift list form a differential
ideal. This implication is algebraic; no analytic contact bound. -/
theorem Closes.all (a : Closes q p l u) (n : ℕ) : aeval (start q) (row q p n) = 0 := by
  let f := fun i : Fin (l+1) => row q p i
  let W := Submodule.span LocalPoly (Set.range f)
  have mem (i) : f i ∈ W := Submodule.subset_span (Set.mem_range_self i)
  have stable (g : LocalPoly) (hg : g ∈ W) :
      mkDerivation ℚ (vector q.m 1) g ∈ W := by
    induction hg using Submodule.span_induction with
    | mem g h =>
      obtain ⟨i,rfl⟩ := h
      rw [show f i = row q p i from rfl,a.system]
      exact Submodule.sum_mem _ fun j _ => W.smul_mem _ (mem j)
    | zero => rw [map_zero]; exact W.zero_mem
    | add g t _ _ x y => rw [map_add]; exact W.add_mem x y
    | smul c g hg ih =>
      rw [smul_eq_mul,Derivation.leibniz]
      exact W.add_mem (W.smul_mem _ ih) (by
        rw [smul_eq_mul,mul_comm]; exact W.smul_mem _ hg)
  have hn : row q p n ∈ W := by
    induction n with
    | zero => exact mem 0
    | succ j ih => rw [next]; exact stable _ ih
  have vanish (g : LocalPoly) (hg : g ∈ W) : aeval (start q) g = 0 := by
    induction hg using Submodule.span_induction with
    | mem g h => obtain ⟨i,rfl⟩ := h; exact a.1 i
    | zero => exact map_zero _
    | add g t _ _ x y => rw [map_add,x,y,add_zero]
    | smul c g _ ih => rw [smul_eq_mul,map_mul,ih,mul_zero]
  exact vanish _ hn

variable {b : ℕ} {g : Fin b → LocalPoly} {length : Fin b → ℕ}
  {U : ∀ i, Fin (length i+1) → LocalPoly}

def budget (q : Query) (g : Fin b → LocalPoly) {length : Fin b → ℕ}
    (U : ∀ i, Fin (length i+1) → LocalPoly) := Finset.univ.sup fun i => cost q (g i) (U i)

theorem seeds (closed : ∀ i, Closes q (g i) (length i) (U i)) {d : ℕ}
    (le : budget q g U ≤ d) (h : ℚ) (i) : g i ∈ learn q h d d :=
  (closed i).member ((Finset.le_sup (f := fun i => cost q (g i) (U i))
    (Finset.mem_univ i)).trans le) h

theorem sound (closed : ∀ i, Closes q (g i) (length i) (U i)) (c : Data)
    (ok : ¬ Sat (check q c g)) :
    Correct q.input q.T q.p (fun i => (c.answer i:ℝ)) := by
  have t := (check_iff g (fun x => ∀ i, aeval x (g i) = 0) (fun _ => Iff.rfl)
    (fun i => (closed i).1 0)).mp ok
  let d := budget q g U
  have r : Relative q c (Equations.guard q c d d) :=
    t.restrict (launch q (step q c) d d) (fun _ hx i => hx _ (seeds closed le_rfl _ i))
  exact (certified r).sound

/-- A span check against the finite kernel is needed for completeness
only. The all-order condition is on formal derivatives at the launch. -/
theorem kernel (closed : ∀ i, Closes q (g i) (length i) (U i)) {D k : ℕ}
    (covers : ∀ f : LocalPoly, f.totalDegree ≤ D →
      (∀ j ≤ k, aeval (start q) (row q f j) = 0) → f ∈ Submodule.span ℚ (Set.range g))
    (deg : p.totalDegree ≤ D) :
    (∀ j ≤ k, aeval (start q) (row q p j) = 0) ↔
      ∀ n, aeval (start q) (row q p n) = 0 := by
  refine ⟨fun h n => ?_,fun h j _ => h j⟩
  let L := (aeval (R := ℚ) (start q)).toLinearMap.comp ((lie q 1)^n)
  have sub : Submodule.span ℚ (Set.range g) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker]
    simp only [L,LinearMap.comp_apply,pow_apply_eq_iterate]
    exact (closed i).all n
  have hp := LinearMap.mem_ker.mp (sub (covers p deg h))
  simp only [L,LinearMap.comp_apply,pow_apply_eq_iterate] at hp
  exact hp

/-- Compare every table with every list of degree-bounded identities
in the formal sense. The guard sent to the solver uses only `g`. -/
theorem equivalent (closed : ∀ i, Closes q (g i) (length i) (U i)) {D k : ℕ}
    (degree : ∀ i, (g i).totalDegree ≤ D)
    (covers : ∀ f : LocalPoly, f.totalDegree ≤ D →
      (∀ j ≤ k, aeval (start q) (row q f j) = 0) → f ∈ Submodule.span ℚ (Set.range g))
    (c : Data) :
    ¬ Sat (check q c g) ↔
      ∃ n, ∃ f : Fin n → LocalPoly, (∀ i, (f i).totalDegree ≤ D) ∧
        (∀ i j, aeval (start q) (row q (f i) j) = 0) ∧
        Relative q c (fun x => ∀ i, aeval x (f i) = 0) := by
  have init : ∀ i, aeval (start q) (g i) = 0 := fun i => (closed i).1 0
  rw [check_iff _ _ (fun _ => Iff.rfl) init]
  refine ⟨fun t => ⟨b,g,degree,fun i => (closed i).all,t⟩,?_⟩
  rintro ⟨n,f,deg,vanish,t⟩
  apply t.restrict init
  intro x hx i
  have sub : Submodule.span ℚ (Set.range g) ≤ LinearMap.ker (aeval (R := ℚ) x).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact hx j
  exact sub (covers _ (deg i) (fun j _ => vanish i j))

end ThreeBody.EndpointDiscovery.JetSeeds

module

public import ThreeBody.EndpointRationalJet
public import ThreeBody.EndpointAlgebraic
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! TB-108, R20a-i. Refine a space of rational launch equations by linear
preimages. Only the generators have to stay in the degree window;
their Lie derivatives may involve polynomial multiples. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Equations
open BlockArc BlockCheck EndpointDomain Signs MvPolynomial Module

abbrev Space := Submodule ℚ LocalPoly
abbrev window (d : ℕ) : Space := restrictTotalDegree Coord ℚ d

def seed (q : Query) (d : ℕ) : Space :=
  window d ⊓ LinearMap.ker (aeval (R := ℚ) (EndpointRelation.start q)).toLinearMap

def products (b : ℕ) (W : Space) : Space :=
  Submodule.span ℚ {p | ∃ u ∈ window b, ∃ g ∈ W, p = u*g}

def lie (q : Query) (h : ℚ) := (mkDerivation ℚ (vector q.m h)).toLinearMap

def cut (q : Query) (h : ℚ) (b : ℕ) (W : Space) : Space :=
  W ⊓ (products b W).comap (lie q h)

def rounds (d : ℕ) := finrank ℚ (window d)

theorem round_bound (d : ℕ) : rounds d ≤ (d+1)^21 := by
  let I := {p : Coord →₀ ℕ | ∀ i, p i ≤ d}
  let idx : I → Coord → Fin (d+1) := fun p i => ⟨p.val i,Nat.lt_succ_of_le (p.property i)⟩
  have inj : Function.Injective idx := by
    intro x y e
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun e i)
  let : Fintype I := Fintype.ofInjective idx inj
  apply (Submodule.finrank_mono (restrictTotalDegree_le_restrictDegree Coord ℚ d)).trans
  change finrank ℚ (restrictSupport ℚ I) ≤ _
  rw [finrank_eq_card_basis (basisRestrictSupport ℚ I)]
  exact (Fintype.card_le_of_injective idx inj).trans (by
    simp [Coord,Physical,Body])

def learn (q : Query) (h : ℚ) (d b : ℕ) : Space :=
  (cut q h b)^[rounds d] (seed q d)

def zeroSet (W : Space) (x : Z) : Prop := ∀ p ∈ W, aeval x p = 0

variable {q : Query} {h : ℚ} {d b : ℕ} {W V : Space}

theorem shrink : cut q h b W ≤ W := inf_le_left

theorem mono (le : V ≤ W) : cut q h b V ≤ cut q h b W := by
  have inc : products b V ≤ products b W := by
    apply Submodule.span_mono
    rintro _ ⟨u,hu,g,hg,rfl⟩
    exact ⟨u,hu,g,le hg,rfl⟩
  exact fun _ hx => ⟨le hx.1,inc hx.2⟩

private theorem stable (le : W ≤ window d) (k : ℕ) (bound : finrank ℚ W ≤ k) :
    (cut q h b)^[k] W ≤ W ∧ (cut q h b)^[k] W ≤ cut q h b ((cut q h b)^[k] W) := by
  induction k generalizing W with
  | zero =>
    refine ⟨le_rfl,?_⟩
    change W ≤ cut q h b W
    by_contra ne
    have := Submodule.finiteDimensional_of_le le
    have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge shrink ne)
    omega
  | succ k ih =>
    by_cases eq : cut q h b W = W
    · rw [Function.iterate_fixed eq]
      exact ⟨le_rfl,eq.ge⟩
    have := Submodule.finiteDimensional_of_le le
    have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne shrink eq)
    rw [Function.iterate_succ_apply]
    obtain ⟨a,c⟩ := ih (W := cut q h b W) (shrink.trans le) (by omega)
    exact ⟨a.trans shrink,c⟩

theorem fixed (q : Query) (h : ℚ) (d b : ℕ) :
    learn q h d b ≤ seed q d ∧ learn q h d b ≤ cut q h b (learn q h d b) :=
  stable (show seed q d ≤ window d from inf_le_left) _
    (Submodule.finrank_mono (show seed q d ≤ window d from inf_le_left))

theorem greatest (pin : W ≤ seed q d) (closed : W ≤ cut q h b W) :
    W ≤ learn q h d b := by
  unfold learn
  induction rounds d with
  | zero => exact pin
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact closed.trans (mono ih)

theorem launch (q : Query) (h : ℚ) (d b : ℕ) :
    zeroSet (learn q h d b) (EndpointRelation.start q) :=
  fun _ hp => ((fixed q h d b).1 hp).2

/-- No bound on the number of equations in the hidden presentation. -/
theorem captures {n : ℕ} (g : Fin n → LocalPoly) (U : Fin n → Fin n → LocalPoly)
    (deg : ∀ i, (g i).totalDegree ≤ d) (mult : ∀ i j, (U i j).totalDegree ≤ b)
    (pin : ∀ i, aeval (EndpointRelation.start q) (g i) = 0)
    (rule : ∀ i, mkDerivation ℚ (vector q.m h) (g i) = ∑ j, U i j * g j) :
    ∀ i, g i ∈ learn q h d b := by
  let S := Submodule.span ℚ (Set.range g)
  have mem (i) : g i ∈ S := Submodule.subset_span (Set.mem_range_self i)
  have le : S ≤ seed q d := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨(mem_restrictTotalDegree ..).mpr (deg i),pin i⟩
  have closed : S ≤ cut q h b S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨mem i,?_⟩
    change mkDerivation ℚ (vector q.m h) (g i) ∈ products b S
    rw [rule]
    exact Submodule.sum_mem _ fun j _ => Submodule.subset_span
      ⟨U i j,(mem_restrictTotalDegree ..).mpr (mult i j),g j,mem j,rfl⟩
  exact fun i => greatest le closed (mem i)

variable {n : ℕ}

private theorem expand (e : Basis (Fin n) ℚ W) (p : W) :
    ∑ i, C (e.repr p i) * (e i).val = p.val := by
  simpa only [Submodule.coe_sum,Submodule.coe_smul,smul_eq_C_mul] using
    congrArg Subtype.val (e.sum_repr p)

theorem rows (e : Basis (Fin n) ℚ W) {x : Z} :
    zeroSet W x ↔ ∀ i, aeval x (e i).val = 0 := by
  refine ⟨fun hx i => hx _ (e i).property,fun hx p hp => ?_⟩
  change aeval x (⟨p,hp⟩ : W).val = 0
  rw [← expand e]
  simp [map_sum,hx]

theorem decompose (e : Basis (Fin n) ℚ W) {p : LocalPoly} (mem : p ∈ products b W) :
    ∃ u : Fin n → LocalPoly, (∀ i, u i ∈ window b) ∧ p = ∑ i, u i * (e i).val := by
  induction mem using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨v,hv,g,hg,rfl⟩ := hp
    let a := e.repr ⟨g,hg⟩
    refine ⟨fun i => a i • v,fun i => (window b).smul_mem _ hv,?_⟩
    have ex : ∑ i, C (a i) * (e i).val = g := expand e ⟨g,hg⟩
    conv_lhs => rw [← ex,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [smul_eq_C_mul]
    ring
  | zero => exact ⟨fun _ => 0,fun _ => (window b).zero_mem,by simp⟩
  | add p r _ _ a c =>
    obtain ⟨u,hu,rfl⟩ := a
    obtain ⟨v,hv,rfl⟩ := c
    exact ⟨fun i => u i + v i,fun i => (window b).add_mem (hu i) (hv i),
      by simp only [add_mul,Finset.sum_add_distrib]⟩
  | smul k p _ a =>
    obtain ⟨u,hu,rfl⟩ := a
    exact ⟨fun i => k • u i,fun i => (window b).smul_mem _ (hu i),
      by simp only [Finset.smul_sum,smul_mul_assoc]⟩

theorem presentation (q : Query) (h : ℚ) (d b : ℕ) :
    ∃ n ≤ (d+1)^21, ∃ (g : Fin n → LocalPoly) (U : Fin n → Fin n → LocalPoly),
      (∀ i, (g i).totalDegree ≤ d) ∧ (∀ i j, (U i j).totalDegree ≤ b) ∧
      (∀ i, mkDerivation ℚ (vector q.m h) (g i) = ∑ j, U i j * g j) ∧
      ∀ x, zeroSet (learn q h d b) x ↔ ∀ i, aeval x (g i) = 0 := by
  let W := learn q h d b
  have le : W ≤ window d := (fixed q h d b).1.trans inf_le_left
  have := Submodule.finiteDimensional_of_le le
  let e := finBasis ℚ W
  have row (i) : mkDerivation ℚ (vector q.m h) (e i).val ∈ products b W :=
    ((fixed q h d b).2 (e i).property).2
  choose U bound eq using fun i => decompose e (row i)
  exact ⟨_,(Submodule.finrank_mono le).trans (round_bound d),fun i => (e i).val,U,
    fun i => (mem_restrictTotalDegree ..).mp (le (e i).property),
    fun i j => (mem_restrictTotalDegree ..).mp (bound i j),eq,fun _ => rows e⟩

open EndpointAlgebraic (squares leaf_squares preserve_squares)

theorem propagate {R : ℚ} {x y : Z} (one : 1 ≤ (R:ℝ))
    (arc : BlockLearn.Cell.Arc q.m h R x y) (pin : zeroSet (learn q h d b) x) :
    zeroSet (learn q h d b) y := by
  obtain ⟨n,_,g,U,_,_,rule,zeros⟩ := presentation q h d b
  let G (i) := (g i).map (algebraMap ℚ ℝ)
  let A (i j) := (U i j).map (algebraMap ℚ ℝ)
  have law (i) : mkDerivation ℝ (BlockLearn.Cell.vector q.m h) (G i) = ∑ j, A i j * G j := by
    simp only [A,G,← Signs.transport,rule,map_sum,map_mul]
  have eq (z : Z) : zeroSet (learn q h d b) z ↔ eval z (squares G) = 0 := by
    rw [zeros,← show EndpointAlgebraic.leaf (squares G) z ↔ eval z (squares G) = 0 from Iff.rfl,
      leaf_squares]
    simp only [G,eval_map,aeval_def]
  let cost (i j) := Chart.mass (A i j) * (R:ℝ)^(A i j).totalDegree
  have nn (i j) : 0 ≤ cost i j :=
    mul_nonneg (Chart.mass_nonneg _) (pow_nonneg (zero_le_one.trans one) _)
  apply (eq y).mpr
  apply EndpointLeaf.propagate arc _ (2*n*(∑ i, ∑ j, cost i j)) ((eq x).mp pin)
  intro z hz
  apply preserve_squares _ G A law
  intro i j
  exact (CellLie.eval_box one hz _).trans
    ((Finset.single_le_sum (f := cost i) (fun j _ => nn i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun k => ∑ j, cost k j)
        (fun k _ => Finset.sum_nonneg fun j _ => nn k j) (Finset.mem_univ i)))

def starts (c : Data) (E : Z → Prop) (j : ℕ) (x : Z) := domain c j x ∧ E x
def ends (c : Data) (E : Z → Prop) (j : ℕ) (x y : Z) := link c j x y ∧ E y

/-- The raw table obligations, interpreted only on the given set.
Invariance of that set is deliberately not a field. -/
structure Relative (q : Query) (c : Data) (E : Z → Prop) : Prop extends
    Tests q c (starts c E) (ends c E) where
  base : ∀ x y, starts c E 0 x → valid y → E y →
    (∀ i, |jet q c x i - y i| ≤ (c.R:ℝ) * (1/2^c.order)) → link c 0 x y

variable {c : Data} {E F : Z → Prop}

theorem Relative.restrict (t : Relative q c E) (init : F (EndpointRelation.start q))
    (sub : ∀ x, F x → E x) : Relative q c F where
  mass := t.mass
  apart := t.apart
  launch := ⟨t.launch.1,init⟩
  small := t.small
  room x hx := t.room x ⟨hx.1,sub x hx.2⟩
  nest j lt x hx := ⟨(t.nest j lt x ⟨hx.1,sub x hx.2⟩).1,hx.2⟩
  middle j lt x y hx hy :=
    ⟨(t.middle j lt x y ⟨hx.1,sub x hx.2⟩ ⟨hy.1,sub y hy.2⟩).1,hy.2⟩
  double j lt x y z hx hy hz :=
    ⟨(t.double j lt x y z ⟨hx.1,sub x hx.2⟩ ⟨hy.1,sub y hy.2⟩ ⟨hz.1,sub z hz.2⟩).1,hz.2⟩
  last y hy := t.last y ⟨hy.1,sub y hy.2⟩
  base x y hx vy hy := t.base x y ⟨hx.1,sub x hx.2⟩ vy (sub y hy)

def guard (q : Query) (c : Data) (d b : ℕ) := zeroSet (learn q (step q c) d b)

theorem certified (t : Relative q c (guard q c d b)) :
    Certified q c (starts c (guard q c d b)) (ends c (guard q c d b)) := by
  refine ⟨t.toTests,fun _ hx => hx.1.1,?_⟩
  intro x y hx vy arc near
  have hy := propagate (q := q) (d := d) (b := b) t.small.1 arc hx.2
  exact ⟨t.base x y hx vy hy near,hy⟩

theorem transfer (g : Fin n → LocalPoly) (U : Fin n → Fin n → LocalPoly)
    (deg : ∀ i, (g i).totalDegree ≤ d) (mult : ∀ i j, (U i j).totalDegree ≤ b)
    (rule : ∀ i, mkDerivation ℚ (vector q.m (step q c)) (g i) = ∑ j, U i j * g j)
    (t : Relative q c (fun x => ∀ i, aeval x (g i) = 0)) :
    Relative q c (guard q c d b) ∧ Correct q.input q.T q.p (fun i => (c.answer i : ℝ)) := by
  have inc := captures g U deg mult t.launch.2 rule
  have ok : Relative q c (guard q c d b) :=
    t.restrict (launch q (step q c) d b) (fun _ hx i => hx _ (inc i))
  exact ⟨ok,(certified ok).sound⟩

end ThreeBody.EndpointDiscovery.Equations

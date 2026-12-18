module

public import ThreeBody.ReturnRigidity
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.DenseEmbedding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-98. Construct a continuous abelian group law on the carrier
from one forward mesh and finite forward Lipschitz bounds. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnGroup
open Set Function

variable {X : Type*} [MetricSpace X] [CompactSpace X] {S : X → X} {x : X}

/-- The topology and the points are those of the original carrier.
The neutral element is the launch. -/
structure Rotation (S : X → X) (x : X) where
  add : X → X → X
  neg : X → X
  joint : Continuous (uncurry add)
  inverse : Continuous neg
  zero : ∀ a, add x a = a
  cancel : ∀ a, add a (neg a) = x
  comm : ∀ a b, add a b = add b a
  assoc : ∀ a b c, add (add a b) c = add a (add b c)
  orbit : DenseRange (fun k : ℕ => S^[k] x)
  shift : ∀ (k : ℕ) y, add (S^[k] x) y = S^[k] y
  translates : ∀ f : X → X, Continuous f → Function.Commute f S → ∀ y, f y = add (f x) y

private theorem project {Y : Type*} [TopologicalSpace Y] {R : Y → X → Prop}
    (h : IsClosed {p : Y × X | R p.1 p.2}) :
    IsClosed {y | ∃ z, R y z} := by
  convert isClosedMap_fst_of_compactSpace _ h using 1
  ext y
  exact ⟨fun ⟨z,hz⟩ => ⟨(y,z),hz,rfl⟩, by rintro ⟨⟨w,z⟩,h,rfl⟩; exact ⟨z,h⟩⟩

private theorem select {Y : Type*} [TopologicalSpace Y] {R : Y → X → Prop}
    (h : IsClosed {p : Y × X | R p.1 p.2})
    (ex : ∀ y, ∃ z, R y z) (uniq : ∀ y z w, R y z → R y w → z = w) :
    ∃ f : Y → X, Continuous f ∧ ∀ y, R y (f y) := by
  choose f hf using ex
  refine ⟨f,continuous_of_isClosed_graph ?_,hf⟩
  convert h using 1
  ext ⟨y,z⟩
  change f y = z ↔ R y z
  exact ⟨by rintro rfl; apply hf,uniq y _ z (hf y)⟩

private theorem finish (onto : Surjective S) (hs : Continuous S)
    (dense : DenseRange (fun k : ℕ => S^[k] x))
    (A : X × X → X) (ha : Continuous A)
    (law : ∀ i j : ℕ, A (S^[i] x,S^[j] x) = S^[i+j] x) :
    Nonempty (Rotation S x) := by
  have shift (i : ℕ) (y : X) : A (S^[i] x,y) = S^[i] y := by
    apply dense.induction_on y (p := fun b => A (S^[i] x,b) = S^[i] b)
    · exact isClosed_eq (ha.comp (continuous_const.prodMk continuous_id)) (hs.iterate i)
    · intro j
      exact (law i j).trans (iterate_add_apply S i j x)
  have comm : ∀ a b, A (a,b) = A (b,a) := by
    refine dense.induction_on₂ (p := fun a b => A (a,b) = A (b,a))
      (isClosed_eq ha (ha.comp continuous_swap)) ?_
    intro i j
    rw [law,law,Nat.add_comm]
  have assoc : ∀ a b c, A (A (a,b),c) = A (a,A (b,c)) := by
    refine dense.induction_on₃ (p := fun a b c => A (A (a,b),c) = A (a,A (b,c)))
      (isClosed_eq ?_ ?_) ?_
    · exact ha.comp ((ha.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd)
    · exact ha.comp (continuous_fst.prodMk (ha.comp continuous_snd))
    · intro i j k
      rw [law,law,law,law,Nat.add_assoc]
  have zero (a : X) : A (x,a) = a := shift 0 a
  have h : IsClosed {p : X × X | A p = x} := isClosed_eq ha continuous_const
  have ex (a : X) : ∃ b, A (a,b) = x := by
    apply dense.induction_on a (p := fun a => ∃ b, A (a,b) = x)
    · exact project (R := fun a b => A (a,b) = x) h
    · intro i
      obtain ⟨b,hb⟩ := onto.iterate i x
      exact ⟨b,(shift i b).trans hb⟩
  have uniq (a b c : X) (ab : A (a,b) = x) (ac : A (a,c) = x) : b = c := by
    calc
      b = A (A (a,c),b) := by rw [ac,zero]
      _ = A (A (a,b),c) := by rw [assoc,comm c b,← assoc]
      _ = c := by rw [ab,zero]
  obtain ⟨neg,hn,inv⟩ := select (R := fun a b => A (a,b) = x) h ex uniq
  refine ⟨⟨fun a b => A (a,b),neg,ha,hn,zero,inv,comm,assoc,dense,shift,?_⟩⟩
  intro f hf commute y
  apply dense.induction_on y (p := fun b => f b = A (f x,b))
  · exact isClosed_eq hf (ha.comp (continuous_const.prodMk continuous_id))
  · intro i
    exact (commute.iterate_right i x).trans ((shift i (f x)).symm.trans (comm _ _))

/-- Extend addition of visit indices. The closed constraints for a
candidate sum compare it with *every* pair of visits. Density lets
us compare two candidates at their common arguments, eliminating
the entire Lipschitz term before sending `n` to infinity. -/
theorem of_modulus (onto : Surjective S) (hs : Continuous S)
    (dense : DenseRange (fun k : ℕ => S^[k] x)) (N : ℕ) (B : ℕ → ℝ)
    (bound : ∀ n ≥ N, ∀ (k : ℕ) a b,
      dist (S^[k] a) (S^[k] b) ≤ B n * dist a b + 2/(n+1:ℝ)) :
    Nonempty (Rotation S x) := by
  let v (i : ℕ) := S^[i] x
  let R (p : X × X) (z : X) := ∀ n ≥ N, ∀ i j : ℕ,
    dist z (v (i+j)) ≤ B n * (dist p.1 (v i) + dist p.2 (v j)) + 4/(n+1:ℝ)
  have closed : IsClosed {p : (X × X) × X | R p.1 p.2} := by
    simp only [R,ofPred_forall]
    exact isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_iInter fun i =>
      isClosed_iInter fun j => isClosed_le (by fun_prop) (by fun_prop)
  have basic (a b : ℕ) : R (v a,v b) (v (a+b)) := by
    intro n hn i j
    have l := bound n hn b (v a) (v i)
    have r := bound n hn i (v b) (v j)
    simp only [v,← iterate_add_apply] at l r
    rw [Nat.add_comm b a,Nat.add_comm b i] at l
    apply (dist_triangle _ (v (i+b)) _).trans
    simp only [v]
    rw [show 4/(n+1:ℝ) = 2/(n+1:ℝ) + 2/(n+1:ℝ) by ring]
    linarith
  have ex : ∀ p, ∃ z, R p z := by
    intro p
    exact dense.induction_on₂ (p := fun a b => ∃ z, R (a,b) z)
      (project closed) (fun i j => ⟨_,basic i j⟩) p.1 p.2
  have uniq (p : X × X) (z w : X) (hz : R p z) (hw : R p w) : z = w := by
    by_contra ne
    have pos := dist_pos.mpr ne
    obtain ⟨m,hm⟩ := exists_nat_gt (8 / dist z w)
    let n := m+N
    have hn : N ≤ n := Nat.le_add_left _ _
    let D (a b : X) := B n * (dist p.1 a + dist p.2 b) + 4/(n+1:ℝ)
    have h : dist z w ≤ D p.1 p.2 + D p.1 p.2 := by
      refine dense.induction_on₂ (p := fun a b => dist z w ≤ D a b + D a b)
        (isClosed_le continuous_const (by unfold D; fun_prop)) ?_ _ _
      intro i j
      exact (dist_triangle_right z w (v (i+j))).trans (add_le_add (hz n hn i j) (hw n hn i j))
    simp only [D,dist_self,add_zero,mul_zero,zero_add] at h
    have big : 8 / dist z w < (n:ℝ) + 1 := hm.trans (by unfold n; push_cast; linarith)
    rw [div_lt_iff₀ pos] at big
    field_simp at h
    nlinarith
  obtain ⟨A,ha,hA⟩ := select closed ex uniq
  exact finish onto hs dense A ha fun i j => uniq _ _ _ (hA _) (basic i j)

omit [CompactSpace X] in
theorem dense_visits (z : ℕ → X) (N : ℕ) (B : ℕ → ℝ) (hb : ∀ n ≥ N, 1 ≤ B n)
    (visits : ∀ n ≥ N, ∀ y, ∃ i ≤ 2^n, 3*B n*(n+2:ℝ)^2 * dist (z i) y ≤ 1) :
    DenseRange z := by
  rw [Metric.denseRange_iff]
  intro y ε he
  obtain ⟨m,hm⟩ := exists_nat_gt (1/ε)
  let n := m+N
  have hn : N ≤ n := Nat.le_add_left _ _
  obtain ⟨i,_,hi⟩ := visits n hn y
  have hc := hb n hn
  have pos := zero_lt_one.trans_le hc
  refine ⟨i,?_⟩
  rw [dist_comm]
  apply lt_of_le_of_lt ((le_div_iff₀' (by positivity)).mpr hi)
  apply (one_div_lt (by positivity) he).mpr
  have h : 1 ≤ (n+2:ℝ) := by linarith
  have p : (n+2:ℝ) ≤ (n+2:ℝ)^2 := le_self_pow₀ h (by omega)
  have big : 1/ε < (n+2:ℝ) := hm.trans (by unfold n; push_cast; linarith)
  exact (big.trans_le p).trans_le (le_mul_of_one_le_left (by positivity) (by linarith))

/-- Only one mesh rate is needed, even for density. The step need
not come with a continuous inverse or a bound on negative powers. -/
theorem of_visits (onto : Surjective S) (N : ℕ) (B : ℕ → ℝ) (hb : ∀ n ≥ N, 1 ≤ B n)
    (lip : ∀ n ≥ N, ∀ k ≤ 2^(n+1), ∀ a b,
      dist (S^[k] a) (S^[k] b) ≤ B n * dist a b)
    (visits : ∀ n ≥ N, ∀ y, ∃ i ≤ 2^n,
      3*B n*(n+2:ℝ)^2 * dist (S^[i] x) y ≤ 1) :
    Nonempty (Rotation S x) := by
  let δ (n : ℕ) := 1 / (3*B n*(n+2:ℝ)^2)
  have net (n : ℕ) (hn : N ≤ n) (y : X) : ∃ i ≤ 2^n, dist (S^[i] x) y ≤ δ n := by
    have pos := zero_lt_one.trans_le (hb n hn)
    obtain ⟨i,hi,h⟩ := visits n hn y
    refine ⟨i,hi,(le_div_iff₀ (by positivity)).mpr ?_⟩
    rwa [mul_comm]
  have scale (n : ℕ) (hn : N ≤ n) :
      0 ≤ B n ∧ 3*B n*δ n * (n+1:ℝ) * (n+2:ℝ) ≤ 1 := by
    have pos := zero_lt_one.trans_le (hb n hn)
    refine ⟨pos.le,?_⟩
    unfold δ
    field_simp
    linarith
  have dense := dense_visits (fun k : ℕ => S^[k] x) N B hb visits
  have hs : Continuous S := by
    have l : LipschitzWith ⟨B N,(scale N le_rfl).1⟩ S := by
      apply lipschitzWith_iff_dist_le_mul.mpr
      exact lip N le_rfl 1 (one_le_pow₀ (by decide))
    exact l.continuous
  exact of_modulus onto hs dense N B fun n hn =>
    ReturnRigidity.modulus S x B δ (fun m hm => scale m (hn.trans hm))
      (fun m hm => net m (hn.trans hm)) (fun m hm => lip m (hn.trans hm))

/-- Use Mathlib's group API locally, without changing the algebra
on the ambient coordinates. -/
@[instance_reducible] def Rotation.group (r : Rotation S x) : AddCommGroup X where
  add := r.add
  zero := x
  neg := r.neg
  add_assoc := r.assoc
  add_comm := r.comm
  zero_add := r.zero
  add_zero a := (r.comm a x).trans (r.zero a)
  neg_add_cancel a := (r.comm (r.neg a) a).trans (r.cancel a)
  nsmul := @nsmulRec X ⟨x⟩ ⟨r.add⟩
  zsmul := @zsmulRec X ⟨x⟩ ⟨r.add⟩ ⟨r.neg⟩ (@nsmulRec X ⟨x⟩ ⟨r.add⟩)

omit [CompactSpace X] in
theorem Rotation.topological (r : Rotation S x) :
    letI := r.group
    IsTopologicalAddGroup X :=
  letI := r.group
  { continuous_add := r.joint, continuous_neg := r.inverse }

/-- The same group law works for *all* real times, and the dense
one-parameter subgroup is the original launch trajectory. -/
theorem physical_time (φ : Flow ℝ X) (h : ℝ) (x : X) (N : ℕ) (B : ℕ → ℝ)
    (hb : ∀ n ≥ N, 1 ≤ B n)
    (lip : ∀ n ≥ N, ∀ k : ℕ, k ≤ 2^(n+1) → ∀ a b,
      dist (φ (k*h) a) (φ (k*h) b) ≤ B n * dist a b)
    (visits : ∀ n ≥ N, ∀ y, ∃ i : ℕ, i ≤ 2^n ∧
      3*B n*(n+2:ℝ)^2 * dist (φ (i*h) x) y ≤ 1) :
    ∃ _g : AddCommGroup X, IsTopologicalAddGroup X ∧ x = 0 ∧
      ∃ v : ContinuousAddMonoidHom ℝ X, DenseRange (fun i : ℕ => v (i*h)) ∧
        (∀ t, v t = φ t x) ∧ ∀ t y, φ t y = v t + y := by
  have onto : Surjective (φ h) := by
    intro y
    exact ⟨φ (-h) y, by rw [← φ.map_add,add_neg_cancel,φ.map_zero_apply]⟩
  have step (i : ℕ) (y : X) : (φ h)^[i] y = φ (i*h) y := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [iterate_succ_apply',ih,← φ.map_add,Nat.cast_succ,add_mul,one_mul,add_comm h]
  obtain ⟨r⟩ := of_visits (x := x) onto N B hb
    (fun n hn k hk a b => by rw [step,step]; exact lip n hn k hk a b)
    (fun n hn y => by simpa only [step] using visits n hn y)
  let _ := r.group
  have acts (t : ℝ) (y : X) : φ t y = φ t x + y := by
    apply r.translates _ (φ.continuous_toFun t) _ y
    intro z
    rw [← φ.map_add,← φ.map_add,add_comm]
  let v : ContinuousAddMonoidHom ℝ X := {
    toFun := fun t => φ t x
    map_zero' := φ.map_zero_apply x
    map_add' := fun t u => (φ.map_add t u x).trans (acts t _)
    continuous_toFun := φ.continuous continuous_id continuous_const }
  refine ⟨r.group,r.topological,rfl,v,?_,fun _ => rfl,acts⟩
  change DenseRange (fun i : ℕ => φ (i*h) x)
  simpa only [step] using r.orbit

end ThreeBody.ReturnGroup

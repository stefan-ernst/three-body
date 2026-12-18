module

public import ThreeBody.BlockReference
public import ThreeBody.CellVariation

/-! TB-75. The same polynomial expressions must survive three changes:
passing to a finite jet, evaluation at a seam, and dilation of the
source variable. Evaluation at one is only a partial operation on
formal series, so we use a relation rather than a total homomorphism. -/
@[expose] public noncomputable section
namespace ThreeBody.BlockLearn
open BlockArc

structure JetMap {A B : Type} [CommRing A] [CommRing B] (R : A → B → Prop) : Prop where
  zero : R 0 0
  one : R 1 1
  add : ∀ {a b x y}, R a x → R b y → R (a+b) (x+y)
  sub : ∀ {a b x y}, R a x → R b y → R (a-b) (x-y)
  mul : ∀ {a b x y}, R a x → R b y → R (a*b) (x*y)

namespace JetMap
variable {A B : Type} [CommRing A] [CommRing B] {R : A → B → Prop}
  {a : A} {x : B} (h : JetMap R)

theorem of_hom (f : A →+* B) : JetMap (fun a b => f a = b) := by
  refine ⟨map_zero f, map_one f, ?_, ?_, ?_⟩ <;> intros <;> simp_all

include h
theorem neg (ha : R a x) : R (-a) (-x) := by simpa using h.sub h.zero ha

theorem pow (ha : R a x) (n : ℕ) : R (a^n) (x^n) := by
  induction n with
  | zero => simpa using h.one
  | succ n ih => rw [pow_succ, pow_succ]; exact h.mul ih ha

theorem sum {ι : Type} [Fintype ι] {f : ι → A} {g : ι → B}
    (e : ∀ i, R (f i) (g i)) : R (∑ i, f i) (∑ i, g i) := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simpa using h.zero
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact h.add (e i) ih

theorem prod {ι : Type} [Fintype ι] {f : ι → A} {g : ι → B}
    (e : ∀ i, R (f i) (g i)) : R (∏ i, f i) (∏ i, g i) := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simpa using h.one
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi]; exact h.mul (e i) ih

theorem basis (i j : Coord) : R ((Pi.single i 1 : Coord → A) j) ((Pi.single i 1 : Coord → B) j) := by
  by_cases e : j = i
  · simpa [e] using h.one
  · simpa [e] using h.zero

variable {M : Matrix Coord Coord A} {N : Matrix Coord Coord B}
  {v z : Coord → A} {u w : Coord → B} {m : Body → A} {μ : Body → B}

theorem det (e : ∀ i j, R (M i j) (N i j)) : R M.det N.det := by
  rw [Matrix.det_apply', Matrix.det_apply']
  refine h.sum fun σ => h.mul ?_ (h.prod fun i => e (σ i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with s | s
  · simpa [s] using h.one
  · simpa [s] using h.neg h.one

theorem adj (e : ∀ i j, R (M i j) (N i j)) (i j : Coord) : R (M.adjugate i j) (N.adjugate i j) := by
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply]
  apply h.det
  intro l k
  simp only [Matrix.updateRow_apply]
  split
  · exact h.basis i k
  · exact e l k

theorem gaps (hz : ∀ i, R (z i) (w i)) (e : Body) :
    R (BlockVolume.gaps z e) (BlockVolume.gaps w e) :=
  h.sum fun _ => h.pow (h.sub (hz _) (hz _)) 2

theorem weight (hz : ∀ i, R (z i) (w i)) :
    R (BlockVolume.weight z) (BlockVolume.weight w) := h.prod fun _ => h.pow (hz _) 3

theorem mult (hv : ∀ i, R (v i) (u i)) (hz : ∀ i, R (z i) (w i)) :
    R (BlockVolume.multiplier v z) (BlockVolume.multiplier u w) :=
  h.prod fun e => h.pow (h.mul (h.mul (hv _) (hz _)) (h.gaps hz e)) 3

theorem inv (hv : ∀ i, R (v i) (u i)) (hz : ∀ i, R (z i) (w i))
    (e : ∀ i j, R (M i j) (N i j)) (i j : Coord) :
    R ((BlockVolume.multiplier v z • M.adjugate) i j)
      ((BlockVolume.multiplier u w • N.adjugate) i j) :=
  h.mul (h.mult hv hz) (h.adj e i j)

theorem rhs (hm : ∀ i, R (m i) (μ i)) (hz : ∀ i, R (z i) (w i)) (l : Coord) :
    R (field m z l) (field μ w l) := by
  rcases l with (⟨i,k⟩|⟨i,k⟩)|e
  · exact hz _
  · rw [field,field]
    apply h.sum
    intro j
    split
    · exact h.zero
    exact h.mul (h.mul (hm j) (h.sub (hz _) (hz _))) (h.pow (hz _) 3)
  · rw [field,field]
    exact h.mul (h.neg (h.pow (hz _) 3)) (h.sum fun _ =>
      h.mul (h.sub (hz _) (hz _)) (h.sub (hz _) (hz _)))

theorem direction (hm : ∀ i, R (m i) (μ i)) (hz : ∀ i, R (z i) (w i))
    (hv : ∀ i, R (v i) (u i)) (l : Coord) :
    R (Flat.directional m z v l) (Flat.directional μ w u l) := by
  have three : R 3 3 := by
    have H := h.add (h.add h.one h.one) h.one
    norm_num at H
    exact H
  rcases l with (⟨i,k⟩|⟨i,k⟩)|e
  · exact hv _
  · rw [Flat.directional,Flat.directional]
    apply h.sum
    intro j
    split
    · exact h.zero
    exact h.mul (hm j) (h.add (h.mul (h.sub (hv _) (hv _)) (h.pow (hz _) 3))
      (h.mul (h.sub (hz _) (hz _)) (h.mul three (h.mul (h.mul (hz _) (hz _)) (hv _)))))
  · rw [Flat.directional,Flat.directional]
    exact h.neg (h.add (h.mul (h.mul three (h.mul (h.mul (hz _) (hz _)) (hv _)))
      (h.sum fun _ => h.mul (h.sub (hz _) (hz _)) (h.sub (hz _) (hz _))))
      (h.mul (h.pow (hz _) 3) (h.sum fun _ => h.add
        (h.mul (h.sub (hv _) (hv _)) (h.sub (hz _) (hz _)))
        (h.mul (h.sub (hz _) (hz _)) (h.sub (hv _) (hv _))))))

end JetMap
end ThreeBody.BlockLearn

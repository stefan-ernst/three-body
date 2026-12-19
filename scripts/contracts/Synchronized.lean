import ThreeBody.Synchronized

/- R24: require actual independence of products of functions of the
launch, first state, second state and date. No test on a larger product
is available before the smaller multiplication maps are injective. -/
noncomputable section
namespace Review.Synchronized
open ThreeBody.Synchronized

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

def check (D : Derivation k E E) (A : IntermediateField k E) :=
  ∀ x ∈ A, D x ∈ A ∧ (D x = 0 → x ∈ (⊥ : IntermediateField k E))

private theorem unpack {D : Derivation k E E} {A : IntermediateField k E}
    (h : check D A) : NoNew D A :=
  ⟨fun x hx => (h x hx).1, fun x hx hd => (h x hx).2 hd⟩

set_option maxHeartbeats 800000 in
theorem mixed (L X Y C : IntermediateField k E) (S T : Derivation k E E)
    (seed : ∀ x ∈ L, T x = 0) (one : ∀ x ∈ X, T x = S x)
    (two : ∀ x ∈ Y, T x = S x + S x) (clock : ∀ x ∈ C, S x = 0)
    (h : check S L)
    (p : X.LinearDisjoint L → check (T - (S + S)) (L ⊔ X))
    (q : X.LinearDisjoint L → Y.LinearDisjoint (L ⊔ X : IntermediateField k E) →
      check S (L ⊔ X ⊔ Y))
    {I J K R : Type*} {l : I → L} {x : J → X} {y : K → Y} {t : R → C}
    (hl : LinearIndependent k l) (hx : LinearIndependent k x)
    (hy : LinearIndependent k y) (ht : LinearIndependent k t) :
    LinearIndependent k fun a : R × K × J × I =>
      (t a.1 : E) * ((y a.2.1 : E) * ((x a.2.2.1 : E) * (l a.2.2.2 : E))) := by
  obtain ⟨u,v,w⟩ := doubling L X Y C S T seed one two clock (unpack h)
    (fun m => unpack (p m)) (fun m n => unpack (q m n))
  let A : IntermediateField k E := L ⊔ X
  let B : IntermediateField k E := A ⊔ Y
  let a : J × I → A := fun j => ⟨(x j.1 : E) * (l j.2 : E),
    A.mul_mem ((le_sup_right : X ≤ A) (x j.1).property)
      ((le_sup_left : L ≤ A) (l j.2).property)⟩
  have ha : LinearIndependent k a :=
    LinearIndependent.of_comp A.val.toLinearMap (u.linearIndependent_mul hx hl)
  let b : K × J × I → B := fun j => ⟨(y j.1 : E) * (a j.2 : E),
    B.mul_mem ((le_sup_right : Y ≤ B) (y j.1).property)
      ((le_sup_left : A ≤ B) (a j.2).property)⟩
  have hb : LinearIndependent k b :=
    LinearIndependent.of_comp B.val.toLinearMap (v.linearIndependent_mul hy ha)
  exact w.linearIndependent_mul ht hb

theorem infinity (D : Derivation k E E) (M : Submodule k E)
    (proper : (1 : E) ∉ M) (u : E) (hu : u ≠ 0) (du : D u / u ∈ M)
    (factor : ∀ f : E, f ≠ 0 → ∃ (n : ℤ) (w : E), f = u ^ n * w ∧ D w / w ∈ M)
    (c : k) (hc : c ≠ 0) (f : E) (eig : D f = c • f) : f = 0 := by
  by_contra hf
  exact hc (noEigen M proper hu du factor hf eig)

end Review.Synchronized

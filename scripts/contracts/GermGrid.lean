import ThreeBody.GermGrid

noncomputable section
namespace Review.GermGrid
open ThreeBody Matrix

/-- The n rows are actual iterates of one derivation. -/
theorem wronskian {k E : Type*} [Field k] [Field E] [Algebra k E]
    (D : Derivation k E E) (fixed : ∀ x, D x = 0 → x ∈ (algebraMap k E).range)
    {n : ℕ} (f : Fin n → E) (ind : LinearIndependent k f) :
    (Matrix.of fun i j : Fin n => D^[i.val] (f j)).det ≠ 0 := by
  let e := finCongr (Fintype.card_fin n).symm
  exact ThreeBody.GermGrid.determinant D fixed ind e

/-- Given the tower relation in chart germs and the jets of its
lowest coefficient, a lost identity would force a singular matrix.
The orbit restriction itself is allowed to have a nontrivial kernel. -/
theorem restrict {R S : Type*} [CommRing R] [IsDomain R] [CommRing S]
    (orbit : R →+* S) (f a b : R) (j : ℕ) (tower : f^j * (a + f*b) = 0)
    (along : orbit f = 0) {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (regular : W.det ≠ 0) (v : Fin n → ℝ) (nz : v ≠ 0)
    (jets : orbit a = 0 → ∀ i, ∑ k, W i k * v k = 0) : f = 0 := by
  apply ThreeBody.GermGrid.lowest orbit j tower along
  intro h
  exact regular (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,nz,funext (jets h)⟩)

/-- The date and physical witness may depend on the pin. For a set
of separated launches larger than the exception budget, at least one
competitor satisfies all the specified tests simultaneously. -/
theorem competitor {B : ℕ} (a : Fin 12 → ℤ)
    (G : Finset (Fin 12 → Fin (2^B))) (D C : ℕ)
    (p : MvPolynomial (Fin 12) ℂ) (nz : p ≠ 0) (deg : p.totalDegree ≤ C*(1+D)^16)
    (many : C*(1+D)^16 * (2^B)^11 < G.card)
    {X I : Type*} (bad : (Fin 12 → Fin (2^B)) → ℚ → X → Prop)
    (accept : (Fin 12 → Fin (2^B)) → ℚ → X → I → Prop)
    (separate : ∀ i ∈ G, ∃ t x, bad i t x)
    (exception : ∀ i ∈ G, ∀ t x, bad i t x → ∀ j, ¬accept i t x j →
      MvPolynomial.eval (fun k => (a k : ℂ) + (i k).val / (2:ℂ)^B) p = 0) :
    ∃ i ∈ G, ∃ t x, bad i t x ∧ ∀ j, accept i t x j := by
  let test := fun i (w : ℚ × X × I) => bad i w.1 w.2.1 → accept i w.1 w.2.1 w.2.2
  have big := lt_of_le_of_lt (Nat.mul_le_mul_right _ deg) many
  have hit : ∀ i ∈ G, ∀ j, ¬test i j → MvPolynomial.eval (FormatGrid.row a B i) p = 0 := by
    rintro i hi ⟨t,x,j⟩ h
    simp only [test, not_imp] at h
    have eq : FormatGrid.row a B i =
        fun k => (a k : ℂ) + (i k).val / (2:ℂ)^B := by
      funext k
      simp [FormatGrid.row, PredictionTarget.point]
    rw [eq]
    exact exception i hi t x h.1 j h.2
  obtain ⟨i,hi,all⟩ := ThreeBody.GermGrid.select a G nz big test hit
  obtain ⟨t,x,h⟩ := separate i hi
  exact ⟨i,hi,t,x,h,fun j => all (t,x,j) h⟩

/-- Conclude vanishing on the patch, given finite-order detection by
its tangent arcs and the separate variational order along the orbit. -/
theorem patch {P W A : Type*} (size : P → ℕ) (germ patchZero : P → Prop)
    (V : A → P → P) (d n l u v : ℕ)
    (growth : ∀ a f, size (V a f) ≤ size f + u)
    (normalJet : P → W → ℕ → ℝ) (normalZero : P → W → Prop)
    (sameRank : ∀ f, germ f → ∀ w i,
      size f + i*v ≤ d + n*u + v*l → normalJet f w i = 0)
    (along : ∀ f, size f ≤ d+n*u → ∀ w,
      (∀ i ≤ l, normalJet f w i = 0) → normalZero f w)
    (basis : ∀ f, (∀ w, normalZero f w) → ∀ a, germ (V a f))
    (value : P → ℝ) (pin : ∀ f, germ f → value f = 0)
    (across : ∀ f, size f ≤ d →
      (∀ a j, j ≤ n → value ((V a)^[j] f) = 0) → patchZero f) :
    ∀ f, size f ≤ d → germ f → patchZero f := by
  intro f df h
  apply across f df
  intro a j hj
  apply pin
  exact GermPatch.tangent size germ (V a) v n l d u (growth a)
    normalJet normalZero sameRank along (fun p hp => basis p hp a) f df h j hj

end Review.GermGrid

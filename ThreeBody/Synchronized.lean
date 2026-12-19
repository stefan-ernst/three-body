module

public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! TB-140 / R24. Separate samples in a common differential field.
The constants tests are on products *after* independence is known.
Their Newtonian verification uses Bruns and Jaoui–Moosa on paper. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Synchronized

variable {k E : Type*} [Field k] [Field E] [Algebra k E]
  {A B : IntermediateField k E} {D : Derivation k E E}

/-- At infinity, the logarithmic derivatives of a uniformizer and of
all units lie in the maximal ideal `M`. This excludes exponential clocks,
even for rational functions with poles or zeros on that divisor. -/
theorem noEigen (M : Submodule k E) (proper : (1 : E) ∉ M)
    {u : E} (hu : u ≠ 0) (du : D u / u ∈ M)
    (factor : ∀ f : E, f ≠ 0 → ∃ (n : ℤ) (w : E), f = u ^ n * w ∧ D w / w ∈ M)
    {f : E} (hf : f ≠ 0) {c : k} (eig : D f = c • f) : c = 0 := by
  have hm : D f / f ∈ M := by
    obtain ⟨n, w, rfl, hw⟩ := factor f hf
    have nw := right_ne_zero_of_mul hf
    have h : D (u ^ n * w) / (u ^ n * w) = n • (D u / u) + D w / w := by
      rw [D.leibniz, D.leibniz_zpow, zpow_sub₀ hu, zpow_one]
      simp only [smul_eq_mul, zsmul_eq_mul]
      field_simp
      ring
    rw [h]
    exact M.add_mem (M.toAddSubgroup.zsmul_mem du n) hw
  by_contra hc
  apply proper
  rw [eig, smul_div_assoc, div_self hf] at hm
  simpa [hc] using M.smul_mem c⁻¹ hm

/-- Stability and absence of nontrivial rational first integrals. -/
def NoNew (D : Derivation k E E) (A : IntermediateField k E) : Prop :=
  (∀ x ∈ A, D x ∈ A) ∧ ∀ x ∈ A, D x = 0 → ∃ c : k, algebraMap k E c = x

/-- A relation of minimal support can be normalized to have one coefficient
one. Differentiating deletes that index, so every normalized coefficient
is constant. This works for arbitrary finite subsets of an infinite basis. -/
theorem independent {ι : Type*} {f : ι → E} (hf : LinearIndependent k f)
    (fixed : ∀ i, D (f i) = 0) (test : NoNew D A) : LinearIndependent A f := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro g rel a ha
    by_contra nz
    let b : ι → A := fun i => g i / g a
    have one : b a = 1 := div_self nz
    have sum : ∑ i ∈ s, b i • f i = 0 := by
      simpa only [b, div_eq_inv_mul, mul_smul, Finset.smul_sum, smul_zero] using
        congrArg (fun x : E => (g a)⁻¹ • x) rel
    let d : ι → A := fun i => ⟨D (b i), test.1 _ (b i).property⟩
    have da : d a = 0 := by
      ext
      simp [d, one]
    have ds : ∑ i ∈ s.erase a, d i • f i = 0 := by
      have hdel := Finset.sum_erase_add (s := s) (fun i => d i • f i) ha
      rw [da, zero_smul, add_zero] at hdel
      rw [hdel]
      have h := congrArg D sum
      simpa only [d, IntermediateField.smul_def, smul_eq_mul, map_sum, map_zero,
        Derivation.leibniz, fixed, mul_zero, zero_add, add_zero, mul_comm] using h
    have dc : ∀ i ∈ s, D (b i) = 0 := by
      intro i hi
      have h : d i = 0 := by
        by_cases e : i = a
        · exact e ▸ da
        exact ih _ (Finset.erase_ssubset ha) d ds i (Finset.mem_erase.mpr ⟨e, hi⟩)
      exact congrArg (fun x : A => (x : E)) h
    choose! c hc using fun i hi => test.2 _ (b i).property (dc i hi)
    have cs : ∑ i ∈ s, c i • f i = 0 := by
      refine (Finset.sum_congr rfl fun i hi => ?_).trans sum
      rw [Algebra.smul_def, hc i hi]
      rfl
    have h := hc a ha
    rw [linearIndependent_iff'.mp hf s c cs a ha, map_zero, one] at h
    exact zero_ne_one h

/-- In particular the multiplication map out of the tensor product
is injective. The ambient field itself may have many other constants. -/
theorem separate (fixed : ∀ x ∈ B, D x = 0) (test : NoNew D A) :
    B.LinearDisjoint A := by
  let b := Module.Free.chooseBasis k B
  apply IntermediateField.LinearDisjoint.of_basis_left b
  exact independent (b.linearIndependent.map' B.val.toLinearMap
    (LinearMap.ker_eq_bot.mpr B.val.injective)) (fun i => fixed _ (b i).property) test

/-- The three samples `0,t,2t`, followed by the optional date. On
the first two copies `T - 2S` has speeds `-2,-1`. -/
theorem doubling (L X Y C : IntermediateField k E) (S T : Derivation k E E)
    (launch : ∀ x ∈ L, T x = 0) (first : ∀ x ∈ X, T x = S x)
    (second : ∀ x ∈ Y, T x = S x + S x) (date : ∀ x ∈ C, S x = 0)
    (single : NoNew S L)
    (pair : X.LinearDisjoint L → NoNew (T - (S + S)) (L ⊔ X))
    (triple : X.LinearDisjoint L → Y.LinearDisjoint (L ⊔ X : IntermediateField k E) →
      NoNew S (L ⊔ X ⊔ Y)) :
    X.LinearDisjoint L ∧ Y.LinearDisjoint (L ⊔ X : IntermediateField k E) ∧
      C.LinearDisjoint (L ⊔ X ⊔ Y : IntermediateField k E) := by
  have h₀ : NoNew (T - S) L := by
    constructor
    · intro x hx
      simpa [launch x hx] using L.neg_mem (single.1 x hx)
    · intro x hx h
      exact single.2 x hx (by simpa [launch x hx] using h)
  have h₁ : X.LinearDisjoint L := separate (by
    intro x hx
    simp [first x hx]) h₀
  have h₂ : Y.LinearDisjoint (L ⊔ X : IntermediateField k E) := separate (by
    intro x hx
    simp [second x hx]) (pair h₁)
  exact ⟨h₁, h₂, separate date (triple h₁ h₂)⟩

variable {ι : Type*} [DecidableEq ι]

/-- The field generated by the indicated samples, including the launch
if the zero rate is present. -/
def joint (V : ι → IntermediateField k E) (s : Finset ι) : IntermediateField k E :=
  ⨆ i ∈ s, V i

def Free (V : ι → IntermediateField k E) (s : Finset ι) : Prop :=
  ∀ i ∈ s, (V i).LinearDisjoint (joint V (s.erase i))

/-- `S` moves the launch, `T` moves the date. Freeze one copy, so the
remaining copies run at their relative rates. The constants premise
only applies to already separated copies, never to a conjecturally
independent larger family. -/
theorem samples (V : ι → IntermediateField k E) (r : ι → k)
    (S T : Derivation k E E)
    (rates : ∀ i, ∀ x ∈ V i, T x = r i • S x)
    (products : ∀ i t, i ∉ t → Free V t → NoNew (T - r i • S) (joint V t))
    (s : Finset ι) : Free V s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro i hi
    apply separate _ (products i _ (Finset.notMem_erase i s) (ih _ (Finset.erase_ssubset hi)))
    intro x hx
    simp [rates i x hx]

/-- The date field can be attached last: the launch derivation fixes
time and moves *all* state copies at unit speed. -/
theorem withDate (V : ι → IntermediateField k E) (r : ι → k)
    (S T : Derivation k E E)
    (rates : ∀ i, ∀ x ∈ V i, T x = r i • S x)
    (products : ∀ i t, i ∉ t → Free V t → NoNew (T - r i • S) (joint V t))
    (s : Finset ι) (clock : ∀ x ∈ B, S x = 0)
    (unit : Free V s → NoNew S (joint V s)) :
    Free V s ∧ B.LinearDisjoint (joint V s) := by
  have h := samples V r S T rates products s
  exact ⟨h, separate clock (unit h)⟩

end ThreeBody.Synchronized

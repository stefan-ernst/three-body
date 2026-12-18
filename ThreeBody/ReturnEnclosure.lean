module

public import ThreeBody.ReturnBranches

/-! TB-98. Pass from any compact invariant enclosure to the exact
orbit closure without needing to recognize which states are visited. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open PredictionTarget BlockArc Set

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {k N : ℕ}
  {x : M} {g : Slide → Z} {a : M → Slide} {U : Set M}

theorem Window.enclosure [CompactSpace M] (w : Window p h S x U N g a) (m : Mesh p h S k) :
    ∃ (L : Set Z) (_ : CompactSpace L) (T : L → L) (z : L) (V : Set L) (b : L → Slide),
      z.val = x.val ∧ DenseRange (fun i : ℕ => T^[i] z) ∧
      Mesh p h T k ∧ Window p h T z V N g b := by
  let v (i : ℕ) := (S^[i] x).val
  let L := closure (range v)
  have cm := isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace M)
  have sub : L ⊆ M := closure_minimal (range_subset_iff.mpr fun i => (S^[i] x).property)
    cm.isClosed
  have inv : MapsTo (realStep p h) L L := by
    have maps : MapsTo (realStep p h) (range v) (range v) := by
      rintro _ ⟨i,rfl⟩
      exact ⟨i+1,by unfold v; rw [Function.iterate_succ_apply']; exact (m.step _).symm⟩
    exact maps.closure_of_continuousOn fun y hy =>
      (analyticStep m.safe (m.small ⟨y,sub hy⟩).le).continuousAt.continuousWithinAt
  let T : L → L := fun y => ⟨_,inv y.property⟩
  let z : L := ⟨x.val,subset_closure ⟨0,rfl⟩⟩
  let f := inclusion sub
  have c : Continuous f := continuous_inclusion sub
  have commute : Function.Semiconj f T S := fun y => Subtype.ext (m.step (f y))
  have along (i : ℕ) : f (T^[i] z) = S^[i] x := commute.iterate_right i z
  have dense : DenseRange (fun i : ℕ => T^[i] z) := by
    intro y
    apply closure_subtype.mpr
    apply closure_mono _ y.property
    rintro _ ⟨i,rfl⟩
    exact ⟨T^[i] z,⟨i,rfl⟩,congrArg Subtype.val (along i)⟩
  refine ⟨L,isCompact_iff_compactSpace.mp (cm.of_isClosed_subset isClosed_closure sub),
    T,z,f ⁻¹' U,a ∘ f,rfl,dense,⟨m.safe,fun y => m.inside (f y),fun y => m.regular (f y),
    fun _ => rfl⟩,w.opened.preimage c,w.start,w.zero,?_,fun y hy =>
      (w.offset _ hy).comp c.continuousAt,fun _ hy => w.value _ hy,
      fun _ hy => w.hol _ hy,fun _ hy => w.graph _ hy,?_⟩
  · intro y
    obtain ⟨i,hi,mem⟩ := w.reach (f y)
    exact ⟨i,hi,show f (T^[i] y) ∈ U by rwa [commute.iterate_right i y]⟩
  intro n j hj bd first last mid
  simp only [mem_preimage,commute.iterate_right _ _,show f z = x from rfl] at first last mid
  filter_upwards [w.next n j hj bd first last mid] with u eq
  simp only [atOffset,Function.comp_apply,commute.iterate_right _ _,show f z = x from rfl]
  exact eq

end ThreeBody.ReturnRows

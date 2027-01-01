module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! TB-249. Learning a causal binary trace from its first local
defect. All ranks are of the target, never of a proposed witness. -/
@[expose] public noncomputable section
namespace ThreeBody.DigitalTrace
open Module Submodule Set

/-- All arguments of the update at `i` occur strictly earlier. -/
def Causal {I A : Type*} [LinearOrder I] (rule : (I → A) → I → A) :=
  ∀ i f g, (∀ j < i, f j = g j) → rule f i = rule g i

theorem first {I A : Type*} [LinearOrder I] [WellFoundedLT I]
    {rule : (I → A) → I → A} (causal : Causal rule)
    {trueRow : I → A} (solve : ∀ i, rule trueRow i = trueRow i)
    (guess : I → A) (i : I) (before : ∀ j < i, rule guess j = guess j) :
    (∀ j < i, guess j = trueRow j) ∧ rule guess i = trueRow i := by
  have agree : ∀ j < i, guess j = trueRow j := by
    intro j
    have wf : WellFounded ((· < ·) : I → I → Prop) := wellFounded_lt
    refine wf.induction (C := fun k => k < i → guess k = trueRow k) j ?_
    intro k ih hk
    exact (before k hk).symm.trans ((causal k guess trueRow
      (fun l hl => ih l hl (hl.trans hk))).trans (solve k))
  exact ⟨agree,(causal i guess trueRow agree).trans (solve i)⟩

variable {K J : Type*} [Field K]

def past (rows : ℕ → J → K) (p : ℕ) : Submodule K (J → K) :=
  span K (rows '' Iio p)

/-- An infeasible fit on any part of a row permanently certifies
the row as independent of all its predecessors. -/
theorem promote (rows : ℕ → J → K) (p : ℕ) (seen : Set J)
    (fail : ¬∃ v ∈ past rows p, ∀ j ∈ seen, v j = rows p j) :
    rows p ∉ past rows p :=
  fun h => fail ⟨rows p,h,fun _ _ => rfl⟩

/-- An omitted dependent parent cannot hide a new basis child. -/
theorem inherit_row {J' : Type*} (rows : ℕ → J → K) (children : ℕ → J' → K)
    (slice : (J → K) →ₗ[K] (J' → K)) (bit : ℕ)
    (link : ∀ q, slice (rows q) = children (2*q+bit))
    (p : ℕ) (dep : rows p ∈ past rows p) :
    children (2*p+bit) ∈ past children (2*p+bit) := by
  have sub : past rows p ≤ (past children (2*p+bit)).comap slice := by
    apply span_le.mpr
    rintro _ ⟨q,hq,rfl⟩
    change q < p at hq
    change slice (rows q) ∈ past children (2*p+bit)
    rw [link]
    exact subset_span ⟨2*q+bit,show 2*q+bit < 2*p+bit by omega,rfl⟩
  simpa only [mem_comap,link] using sub dep

theorem parent_order [Fintype J] {rows : ℕ → J → K} {p q : ℕ} (lt : p < q)
    (newRow : rows p ∉ past rows p) :
    finrank K (past rows p) < finrank K (past rows q) := by
  have sub : past rows p ≤ past rows q :=
    span_mono (image_mono (Iio_subset_Iio lt.le))
  apply finrank_lt_finrank_of_lt (lt_of_le_not_ge sub ?_)
  exact fun h => newRow (h (subset_span ⟨p,lt,rfl⟩))

variable [Fintype J] [LinearOrder J]

/-- Directions invisible before suffix `j`. -/
def unseen (W : Submodule K (J → K)) (j : J) : Submodule K (J → K) where
  carrier := {v | v ∈ W ∧ ∀ i < j, v i = 0}
  zero_mem' := ⟨W.zero_mem, fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨hx,zx⟩ ⟨hy,zy⟩
    exact ⟨W.add_mem hx hy, fun i hi => by simp [zx i hi,zy i hi]⟩
  smul_mem' := by
    rintro a x ⟨hx,zx⟩
    exact ⟨W.smul_mem a hx, fun i hi => by simp [zx i hi]⟩

theorem suffix_order {W : Submodule K (J → K)} {f g : J → K} {j k : J}
    (hf : f ∈ W) (hg : g ∈ W) (before : ∀ i < j, f i = g i)
    (miss : f j ≠ g j) (lt : j < k) :
    finrank K (unseen W k) < finrank K (unseen W j) := by
  have sub : unseen W k ≤ unseen W j :=
    fun _ h => ⟨h.1, fun i hi => h.2 i (hi.trans lt)⟩
  have r : f - g ∈ unseen W j :=
    ⟨W.sub_mem hf hg, fun i hi => sub_eq_zero.mpr (before i hi)⟩
  apply finrank_lt_finrank_of_lt (lt_of_le_not_ge sub ?_)
  exact fun h => miss (sub_eq_zero.mp ((h r).2 j lt))

/-- Each wrong word stops at a dependent child of a promoted parent.
Encode the parent by its earlier row rank and the suffix by its
remaining rank. Indices are padded to common spaces across levels.
The root can use a dummy nonzero row. -/
theorem charges {E : Type*} [Fintype E] {b R : ℕ}
    (P : Fin b → ℕ → J → K) (W : Fin b → Submodule K (J → K))
    (rankP : ∀ l p, finrank K (past (P l) p) ≤ R)
    (rankW : ∀ l, finrank K (W l) ≤ R)
    (level : E → Fin b) (parent : E → ℕ) (bit : E → Bool) (suffix : E → J)
    (word : Function.Injective fun e => (level e,parent e,bit e,suffix e))
    (active : ∀ e, P (level e) (parent e) ∉ past (P (level e)) (parent e))
    (f g : E → J → K) (target : ∀ e, f e ∈ W (level e))
    (predict : ∀ e, g e ∈ W (level e))
    (before : ∀ e, ∀ j < suffix e, f e j = g e j)
    (miss : ∀ e, f e (suffix e) ≠ g e (suffix e)) :
    Fintype.card E ≤ b * ((R+1) * (2 * (R+1))) := by
  let a := fun e => past (P (level e)) (parent e)
  let d := fun e => unseen (W (level e)) (suffix e)
  have bound (e) : finrank K (d e) ≤ R :=
    (finrank_mono (show d e ≤ W (level e) from fun _ h => h.1)).trans (rankW _)
  let code : E → Fin b × Fin (R+1) × Bool × Fin (R+1) := fun e =>
    (level e,⟨finrank K (a e),Nat.lt_succ_of_le (rankP _ _)⟩,bit e,
      ⟨finrank K (d e),Nat.lt_succ_of_le (bound e)⟩)
  have inj : Function.Injective code := by
    intro x y eq
    simp only [code, Prod.mk.injEq, Fin.mk.injEq,a,d] at eq
    obtain ⟨hl,hp,hb,hs⟩ := eq
    change finrank K (past (P (level x)) (parent x)) =
      finrank K (past (P (level y)) (parent y)) at hp
    change finrank K (unseen (W (level x)) (suffix x)) =
      finrank K (unseen (W (level y)) (suffix y)) at hs
    have sameP : parent x = parent y := by
      rcases lt_trichotomy (parent x) (parent y) with h|h|h
      · rw [← hl] at hp
        exact False.elim ((parent_order h (active x)).ne hp)
      · exact h
      · rw [hl] at hp
        exact False.elim ((parent_order h (active y)).ne hp.symm)
    have sameS : suffix x = suffix y := by
      rcases lt_trichotomy (suffix x) (suffix y) with h|h|h
      · rw [← hl] at hs
        exact False.elim ((suffix_order (target x) (predict x) (before x) (miss x) h).ne hs.symm)
      · exact h
      · rw [hl] at hs
        exact False.elim ((suffix_order (target y) (predict y) (before y) (miss y) h).ne hs)
    apply word
    simp only [hl,sameP,hb,sameS]
  simpa using Fintype.card_le_of_injective code inj

end ThreeBody.DigitalTrace

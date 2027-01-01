import ThreeBody.DigitalTrace
import Mathlib.Algebra.Field.ZMod

noncomputable section
namespace Review.DigitalTrace
open ThreeBody Module Submodule Set
abbrev F := ZMod 2

/-- On the first bad address the *local update* gives the true bit.
There is no call to the unknown trace in that update. -/
theorem teacher {n : ℕ} (step : (Fin n → F) → Fin n → F)
    (reads : ∀ i u v, (∀ j < i, u j = v j) → step u i = step v i)
    (trace trial : Fin n → F) (run : step trace = trace)
    (i : Fin n) (past : ∀ j < i, step trial j = trial j)
    (defect : step trial i ≠ trial i) :
    (∀ j < i, trial j = trace j) ∧ trial i ≠ trace i ∧ step trial i = trace i := by
  obtain ⟨agree,update⟩ := DigitalTrace.first (rule := step) reads (congrFun run) trial i past
  exact ⟨agree,fun eq => defect (update.trans eq.symm),update⟩

theorem slice {n : ℕ} (A : ℕ → Bool × Fin n → F) (B : ℕ → Fin n → F)
    (c : Bool) (edge : ∀ i j, A i (c,j) = B (2*i+c.toNat) j)
    (i : ℕ) (dep : A i ∈ span F (A '' Iio i)) :
    B (2*i+c.toNat) ∈ span F (B '' Iio (2*i+c.toNat)) := by
  let L : (Bool × Fin n → F) →ₗ[F] (Fin n → F) :=
    ⟨⟨fun v j => v (c,j),by intros; rfl⟩,by intros; rfl⟩
  exact DigitalTrace.inherit_row A B L c.toNat (fun q => funext (edge q)) i dep

/-- Each event is specified by its actual block row and the first
bad position in that block. Use the ranks of the complete target
tables, with no hypothesis about the ranks of erroneous guesses. -/
theorem errors {n b R count : ℕ} (A B : Fin b → ℕ → Fin n → F)
    (ra : ∀ l, finrank F (span F (range (A l))) ≤ R)
    (rb : ∀ l, finrank F (span F (range (B l))) ≤ R)
    (l : Fin count → Fin b) (p : Fin count → ℕ)
    (c : Fin count → Bool) (j : Fin count → Fin n)
    (distinct : Function.Injective fun i => (l i,p i,c i,j i))
    (seen : Fin count → Set (Fin n))
    (fail : ∀ i, ¬∃ v ∈ span F (A (l i) '' Iio (p i)),
      ∀ k ∈ seen i, v k = A (l i) (p i) k)
    (g : Fin count → Fin n → F)
    (fit : ∀ i, g i ∈ span F (B (l i) '' Iio (2*p i+(c i).toNat)))
    (agree : ∀ i, ∀ k < j i, B (l i) (2*p i+(c i).toNat) k = g i k)
    (bad : ∀ i, B (l i) (2*p i+(c i).toNat) (j i) ≠ g i (j i)) :
    count ≤ b * ((R+1) * (2*(R+1))) := by
  have small (t : ℕ → Fin n → F) (q : ℕ) :
      span F (t '' Iio q) ≤ span F (range t) := span_mono (image_subset_range _ _)
  have h := DigitalTrace.charges (R := R) A (fun k => span F (range (B k)))
    (fun k q => (finrank_mono (small (A k) q)).trans (ra k)) rb l p c j distinct
    (fun i => DigitalTrace.promote _ _ (seen i) (fail i))
    (fun i => B (l i) (2*p i+(c i).toNat)) g
    (fun i => subset_span (mem_range_self _)) (fun i => small _ _ (fit i)) agree bad
  simpa using h

end Review.DigitalTrace

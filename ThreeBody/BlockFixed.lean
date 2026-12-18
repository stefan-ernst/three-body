module
public import ThreeBody.BlockRoot

/-! TB-70. Fixed finite products, sums and tests on the binary stacks.
The index type here is fixed independently of the machine input. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Fast
open Wire
variable {α β ι : Type} {w : Wire α} {v : Wire β} {n : ℕ}

theorem tab (s : Scan w) {f : α → Fin n → β}
    (h : ∀ i, Fast w v (fun x => f x i)) : Fast w (v.table n) f := by
  induction n with
  | zero => exact (const s (v.table 0) Fin.elim0).congr fun _ => funext fun i => Fin.elim0 i
  | succ n ih =>
    have t := ih (f := fun x => Fin.tail (f x)) (fun i => h i.succ)
    refine ((h 0).pair t s).recode ?_
    intro x; rw [Wire.table]; rfl

theorem atFin (s : Scan v) (i : Fin n) : Fast (v.table n) v (fun a => a i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have u : Fast (v.table (n+1)) (v.pair (v.table n)) (fun a => (a 0,Fin.tail a)) :=
      view fun a => by rw [Wire.table]; rfl
    cases i using Fin.cases with
    | zero => exact ((fst s (s.table n)).comp u).congr fun _ => rfl
    | succ i => exact ((ih i).comp ((snd s (v.table n)).comp u)).congr fun _ => rfl

theorem tabIndex (s : Scan w) (e : ι ≃ Fin n) {f : α → ι → β}
    (h : ∀ i, Fast w v (fun x => f x i)) : Fast w (v.indexed e) f :=
  (tab (f := fun x => f x ∘ e.symm) s (fun i => h (e.symm i))).recode fun _ => rfl

theorem atIndex (s : Scan v) (e : ι ≃ Fin n) (i : ι) :
    Fast (v.indexed e) v (fun a => a i) := by
  have u : Fast (v.indexed e) (v.table n) (fun a => a ∘ e.symm) := view fun _ => rfl
  exact ((atFin s (e i)).comp u).congr fun _ => by simp

theorem indexed_scan (s : Scan v) (e : ι ≃ Fin n) : Scan (v.indexed e) := by
  unfold indexed; exact (s.table _).via _ _ _

variable {f g : α → ℚ}
theorem qadd (a : Fast w rat f) (b : Fast w rat g) (s : Scan w) :
    Fast w rat (fun x => f x + g x) := (Fraction.plus.comp (a.pair b s)).congr fun _ => rfl
theorem qsub (a : Fast w rat f) (b : Fast w rat g) (s : Scan w) :
    Fast w rat (fun x => f x - g x) := (Fraction.minus.comp (a.pair b s)).congr fun _ => rfl
theorem qmul (a : Fast w rat f) (b : Fast w rat g) (s : Scan w) :
    Fast w rat (fun x => f x * g x) := (Fraction.times.comp (a.pair b s)).congr fun _ => rfl
theorem qdiv (a : Fast w rat f) (b : Fast w rat g) (s : Scan w) :
    Fast w rat (fun x => f x / g x) := (Fraction.divide.comp (a.pair b s)).congr fun _ => rfl
theorem qle (a : Fast w rat f) (b : Fast w rat g) (s : Scan w) :
    Fast w bit (fun x => decide (f x ≤ g x)) := (Fraction.le.comp (a.pair b s)).congr fun _ => rfl
theorem qlt (a : Fast w rat f) (b : Fast w rat g) (s : Scan w) :
    Fast w bit (fun x => decide (f x < g x)) := (Fraction.less.comp (a.pair b s)).congr fun _ => rfl

theorem qmax (a : Fast w rat f) (b : Fast w rat g) (s : Scan w) :
    Fast w rat (fun x => max (f x) (g x)) := by
  refine (Fast.ite s (a.qle b s) b a).congr ?_
  intro x; simp only [decide_eq_true_eq,max_def]
theorem qmin (a : Fast w rat f) (b : Fast w rat g) (s : Scan w) :
    Fast w rat (fun x => min (f x) (g x)) := by
  refine (Fast.ite s (a.qle b s) a b).congr ?_
  intro x; simp only [decide_eq_true_eq,min_def]

theorem sum (s : Scan w) (t : Finset ι) {u : α → ι → ℚ}
    (h : ∀ i, Fast w rat (fun x => u x i)) : Fast w rat (fun x => ∑ i ∈ t, u x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using const s rat 0
  | @insert i t hi ih =>
    exact ((h i).qadd ih s).congr fun x => (Finset.sum_insert hi).symm

theorem both {P Q : α → Prop} [DecidablePred P] [DecidablePred Q]
    (a : Fast w bit (fun x => decide (P x))) (b : Fast w bit (fun x => decide (Q x)))
    (s : Scan w) : Fast w bit (fun x => decide (P x ∧ Q x)) := by
  refine (Fast.ite s a b (const s bit false)).congr ?_
  intro x; by_cases h : P x <;> simp [h]

theorem all [Fintype ι] {P : α → ι → Prop} [∀ x, DecidablePred (P x)]
    [∀ x, Decidable (∀ i, P x i)] (s : Scan w)
    (h : ∀ i, Fast w bit (fun x => decide (P x i))) :
    Fast w bit (fun x => decide (∀ i, P x i)) := by
  classical
  have aux (t : Finset ι) : Fast w bit (fun x => decide (∀ i ∈ t, P x i)) := by
    induction t using Finset.induction_on with
    | empty => simpa using const s bit true
    | @insert i t hi ih =>
      refine (both (P := fun x => P x i) (Q := fun x => ∀ j ∈ t, P x j) (h i) ih s).congr ?_
      intro x; simp
  exact (aux Finset.univ).congr fun x => by simp

end ThreeBody.BlockLearn.Binary.Fast

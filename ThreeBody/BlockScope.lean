module
public import ThreeBody.BlockFilter

/-! TB-70. Programs with a shared input. The family can contain
dependent mathematical objects. Only the indicated word is available
to the machine. All instances share the same finite code. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary
open Wire

structure Scope (ι : Type) where
  space : Type
  wire : Wire space
  scan : Scan wire
  input : ι → space

namespace Scope
variable {ι κ α β γ : Type} {w : Wire α} {v : Wire β} {z : Wire γ}
  {s : Scope ι} {f : ι → α} {g : ι → β}
def word (s : Scope ι) (i : ι) := s.wire.put (s.input i)
def Has (s : Scope ι) (w : Wire α) (f : ι → α) := Pass s.word (fun i => w.put (f i))
def Checks (s : Scope ι) (P : ι → Prop) [DecidablePred P] :=
  s.Has bit (fun i => decide (P i))

theorem start (s : Scope ι) : s.Has s.wire s.input := Pass.refl _
theorem constant (s : Scope ι) (w : Wire α) (a : α) : s.Has w (fun _ => a) :=
  Pass.fast (Fast.const s.scan w a) s.input
theorem Has.congr (h : s.Has w f) {f' : ι → α} (e : ∀ i, f i = f' i) :
    s.Has w f' := funext e ▸ h
theorem Has.map (h : s.Has w f) {a : α → β} (k : Fast w v a) :
    s.Has v (fun i => a (f i)) := Pass.finish h k
theorem Has.pair (h : s.Has w f) (k : s.Has v g) :
    s.Has (w.pair v) (fun i => (f i,g i)) := by
  have d := Pass.fast (Fast.dup s.scan) s.input
  exact d.seq ((Pass.under k s.scan s.input).seq (Pass.tail h (fun i => v.put (g i))))
theorem Has.apply₂ (h : s.Has w f) (k : s.Has v g) {a : α × β → γ}
    (b : Fast (w.pair v) z a) : s.Has z (fun i => a (f i,g i)) := (h.pair k).map b
theorem Has.head (t : Scan w) (r : Scan v) {a : ι → α × β} (h : s.Has (w.pair v) a) :
    s.Has w (fun i => (a i).1) := h.map (Fast.fst t r)
theorem Has.tail (t : Scan w) {a : ι → α × β} (h : s.Has (w.pair v) a) :
    s.Has v (fun i => (a i).2) := h.map (Fast.snd t v)
theorem Has.tab {n : ℕ} {a : ι → Fin n → α} (h : ∀ j, s.Has w (fun i => a i j)) :
    s.Has (w.table n) a := by
  induction n with
  | zero => exact (s.constant (w.table 0) Fin.elim0).congr fun _ => funext fun i => Fin.elim0 i
  | succ n ih =>
    have k := ih (a := fun i => Fin.tail (a i)) (fun j => h j.succ)
    exact Pass.congr ((h 0).pair k) (fun _ => rfl) (fun _ => rfl)
theorem Has.index {n : ℕ} (e : κ ≃ Fin n) {a : ι → κ → α}
    (h : ∀ j, s.Has w (fun i => a i j)) : s.Has (w.indexed e) a :=
  tab (a := fun i => a i ∘ e.symm) (fun j => h (e.symm j))

theorem Has.qmul {x y : ι → ℚ} (a : s.Has rat x) (b : s.Has rat y) :
    s.Has rat (fun i => x i*y i) := a.apply₂ b Fraction.times
theorem Has.qdiv {x y : ι → ℚ} (a : s.Has rat x) (b : s.Has rat y) :
    s.Has rat (fun i => x i/y i) := a.apply₂ b Fraction.divide
theorem Has.qadd {x y : ι → ℚ} (a : s.Has rat x) (b : s.Has rat y) :
    s.Has rat (fun i => x i+y i) := a.apply₂ b Fraction.plus
theorem Has.qsub {x y : ι → ℚ} (a : s.Has rat x) (b : s.Has rat y) :
    s.Has rat (fun i => x i-y i) := a.apply₂ b Fraction.minus

theorem Checks.and {P Q : ι → Prop} [DecidablePred P] [DecidablePred Q]
    (a : s.Checks P) (b : s.Checks Q) : s.Checks (fun i => P i ∧ Q i) := by
  have c := Fast.branch (Fast.identity bit) (Fast.const Scan.bit bit false)
  refine Has.congr (Has.apply₂ a b c) ?_
  intro i; by_cases h : P i <;> simp [h]

theorem Checks.all [Fintype κ] {P : ι → κ → Prop} [∀ i, DecidablePred (P i)]
    [∀ i, Decidable (∀ j, P i j)] (h : ∀ j, s.Checks (fun i => P i j)) :
    s.Checks (fun i => ∀ j, P i j) := by
  classical
  have aux (a : Finset κ) : s.Checks (fun i => ∀ j ∈ a, P i j) := by
    induction a using Finset.induction_on with
    | empty => exact Has.congr (s.constant bit true) fun _ => by simp
    | @insert j t hj ih =>
      exact Has.congr ((h j).and ih) fun _ => by simp
  exact Has.congr (aux Finset.univ) fun _ => by simp

theorem Checks.ofBool {a : ι → Bool} (h : s.Has bit a) :
    s.Checks (fun i => a i = true) := h.congr fun _ => by simp
end Scope
end ThreeBody.BlockLearn.Binary

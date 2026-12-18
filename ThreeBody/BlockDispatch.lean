module
public import ThreeBody.BlockBranch

/-! TB-70. Branch on one bit computed from a common input. The
branches may have different shapes and different proof domains. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary
open Wire Code Polynomial

theorem Pass.select {ι : Type} {u v : ι → Tape} {t : ι → Bool}
    (h : Pass (fun i : {i // t i = true} => u i.val) (fun i => v i.val))
    (g : Pass (fun i : {i // t i = false} => u i.val) (fun i => v i.val)) :
    Pass (fun i => t i :: u i) v := by
  obtain ⟨a,p,f⟩ := h
  obtain ⟨b,q,k⟩ := g
  refine ⟨pop .src (fun r => if r then a else b),1+p+q,fun i => ?_⟩
  dsimp only
  rw [List.length_cons,eval_add,eval_add,eval_one]
  have l := Engine.monotone p (Nat.le_add_right (u i).length 1)
  have m := Engine.monotone q (Nat.le_add_right (u i).length 1)
  cases e : t i with
  | true =>
    have z := f ⟨i,e⟩
    exact ⟨z.1.trans (l.trans (by omega)),fun s x n =>
      Runs.mono (n := 1+p.eval (u i).length)
        (Code.read (b := true) (x' := u i ++ x) rfl (z.2 s x n)) (by omega)⟩
  | false =>
    have z := k ⟨i,e⟩
    exact ⟨z.1.trans (m.trans (by omega)),fun s x n =>
      Runs.mono (n := 1+q.eval (u i).length)
        (Code.read (b := false) (x' := u i ++ x) rfl (z.2 s x n)) (by omega)⟩

namespace Scope
variable {ι κ α : Type} {s : Scope ι} {w : Wire α} {x : ι → α}
def on (s : Scope ι) (f : κ → ι) : Scope κ := ⟨_,s.wire,s.scan,s.input ∘ f⟩
theorem Has.on (f : κ → ι) (h : s.Has w x) :
    (s.on f).Has w (fun i => x (f i)) := Pass.pull h f

theorem dispatch {t : ι → Bool} (d : s.Has bit t) {v : ι → Tape}
    (h : Pass (fun i : {i // t i = true} => s.word i.val) (fun i => v i.val))
    (g : Pass (fun i : {i // t i = false} => s.word i.val) (fun i => v i.val)) :
    Pass s.word v := Pass.seq (d.pair s.start) (Pass.select (t := t) (u := s.word) h g)

theorem Has.flag (r : Bool) (h : s.Has w x) :
    Pass s.word (fun i => r :: w.put (x i)) := (s.constant bit r).pair h

theorem separate {a : ι → α} {b : κ → α} {u : ι → Tape} {v : κ → Tape}
    {pred : α → Bool} (r : Scan w) (test : Fast w bit pred)
    (yes : ∀ i, pred (a i) = true) (no : ∀ j, pred (b j) = false)
    (left : Pass (fun i => w.put (a i)) u) (right : Pass (fun j => w.put (b j)) v) :
    Pass (fun i => w.put (Sum.elim a b i)) (Sum.elim u v) := by
  let t : Scope (ι ⊕ κ) := ⟨α,w,r,Sum.elim a b⟩
  have e := t.start.map test
  let flag := fun i : ι ⊕ κ => pred (Sum.elim a b i)
  apply dispatch (s := t) (t := flag) e
  · have lift (i : {i // flag i = true}) : ∃ k, i.val = Sum.inl k := by
      rcases i with ⟨k|k,h⟩
      · exact ⟨_,rfl⟩
      · exact absurd h (by simp [flag,no])
    choose f hf using lift
    exact (left.pull f).congr (fun i => by rw [word]; dsimp [t]; rw [hf i]; rfl)
      (fun i => by rw [hf i]; rfl)
  · have lift (i : {i // flag i = false}) : ∃ k, i.val = Sum.inr k := by
      rcases i with ⟨k|k,h⟩
      · exact absurd h (by simp [flag,yes])
      · exact ⟨_,rfl⟩
    choose f hf using lift
    exact (right.pull f).congr (fun i => by rw [word]; dsimp [t]; rw [hf i]; rfl)
      (fun i => by rw [hf i]; rfl)
end Scope
end ThreeBody.BlockLearn.Binary

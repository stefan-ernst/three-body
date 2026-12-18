module
public import ThreeBody.BlockSampling

/-! TB-70. Polynomial transformations on families of prefixes. The
family index is used in the proof only; the same code runs on every
word. This permits dimensions shared by several successive fields. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary
open Wire Polynomial Code

def Pass {ι : Type} (u v : ι → Tape) :=
  ∃ (a : Code) (p : ℕ[X]), ∀ i, (v i).length ≤ p.eval (u i).length ∧
    Acts a (u i) (v i) (p.eval (u i).length)

namespace Pass
variable {ι κ α β : Type} {u v z : ι → Tape} {w : Wire α} {r : Wire β}

theorem refl (u : ι → Tape) : Pass u u := by
  refine ⟨skip,X+1,fun i => ?_⟩
  rw [eval_add,eval_X,eval_one]
  exact ⟨by omega,fun _ _ _ => (idle _).mono (by omega)⟩

theorem congr (h : Pass u v) {a b : ι → Tape} (e : ∀ i, u i = a i) (g : ∀ i, v i = b i) :
    Pass a b := funext g ▸ funext e ▸ h

theorem pull (h : Pass u v) (f : κ → ι) : Pass (fun i => u (f i)) (fun i => v (f i)) := by
  obtain ⟨a,p,g⟩ := h; exact ⟨a,p,fun i => g _⟩

theorem seq (h : Pass u v) (g : Pass v z) : Pass u z := by
  obtain ⟨a,p,t⟩ := h
  obtain ⟨b,q,k⟩ := g
  refine ⟨a.seq b,p+q.comp p,fun i => ?_⟩
  rw [eval_add,eval_comp]
  have le := Engine.monotone q (t i).1
  exact ⟨((k i).1.trans le).trans (Nat.le_add_left ..),
    ((t i).2.seq (k i).2).mono (Nat.add_le_add_left le _)⟩

theorem fast {f : α → β} (h : Fast w r f) (x : ι → α) :
    Pass (fun i => w.put (x i)) (fun i => r.put (f (x i))) := by
  obtain ⟨a,p,t⟩ := h
  exact ⟨a,p,fun i => t _⟩

theorem finish {f : α → β} {x : ι → α} (h : Pass u (fun i => w.put (x i)))
    (g : Fast w r f) : Pass u (fun i => r.put (f (x i))) := h.seq (fast g x)

theorem tail (h : Pass u v) (x : ι → Tape) :
    Pass (fun i => u i ++ x i) (fun i => v i ++ x i) := by
  obtain ⟨a,p,t⟩ := h
  refine ⟨a,p+X,fun i => ?_⟩
  rw [List.length_append,List.length_append,eval_add,eval_X]
  have le := Engine.monotone p (Nat.le_add_right (u i).length (x i).length)
  exact ⟨Nat.add_le_add ((t i).1.trans le) (Nat.le_add_left ..),
    ((t i).2.tail _).mono (le.trans (Nat.le_add_right ..))⟩

theorem under (h : Pass u v) (s : Scan w) (x : ι → α) :
    Pass (fun i => w.put (x i) ++ u i) (fun i => w.put (x i) ++ v i) := by
  obtain ⟨a,p,t⟩ := h
  obtain ⟨b,c,k⟩ := s Sink.save
  refine ⟨((push .tmp false).seq b).seq (a.seq Sink.restore),C c*(X+1)+p+3*X+3,fun i => ?_⟩
  simp only [List.length_append,eval_add,eval_mul,eval_C,eval_X,eval_one,eval_ofNat]
  have le := Engine.monotone p (Nat.le_add_left (u i).length (w.put (x i)).length)
  have d := Nat.mul_le_mul_left c (show (w.put (x i)).length+1 ≤
    (w.put (x i)).length+(u i).length+1 by omega)
  constructor
  · have := (t i).1; omega
  · refine (Acts.under (k (x i)) (t i).2).mono ?_
    unfold len; omega

theorem swap (s : Scan w) (t : Scan r) : Fast (w.pair r) (r.pair w) Prod.swap :=
  (Fast.snd s r).pair (Fast.fst s t) (s.pair t)

/-- Split one shared parameter into two copies. Parse the first field
above the second, then the second under the first result. -/
theorem pair {x : ι → α} {y : ι → β} (s : Scan w) (t : Scan r)
    (h : Pass (fun i => w.put (x i) ++ u i) (fun i => r.put (y i)))
    (g : Pass (fun i => w.put (x i) ++ v i) z) :
    Pass (fun i => w.put (x i) ++ (u i ++ v i)) (fun i => r.put (y i) ++ z i) := by
  have a := (fast (Fast.dup s) x).tail (fun i => u i ++ v i)
  have b := ((h.tail v).under s x)
  have c := (fast (swap s t) (fun i => (x i,y i))).tail v
  refine a.seq ((b.congr ?_ ?_).seq (c.seq ((g.under t y).congr ?_ (fun _ => rfl))))
  all_goals intro i; simp only [Trial.put_pair,Prod.swap,List.append_assoc]

theorem ignore (s : Scan w) (x : ι → α) (v : ι → Tape) :
    Pass (fun i => w.put (x i) ++ v i) v := by
  obtain ⟨a,c,h⟩ := s Sink.discard
  refine ⟨a,C c*(X+1)+X,fun i => ?_⟩
  simp only [List.length_append,eval_add,eval_mul,eval_C,eval_X,eval_one]
  refine ⟨by omega,((Acts.drop (h (x i))).tail (v i)).mono ?_⟩
  exact (Nat.mul_le_mul_left _ (by unfold len; omega)).trans (Nat.le_add_right ..)

end Pass
end ThreeBody.BlockLearn.Binary

module
public import ThreeBody.BlockMove

/-! TB-70. Polynomial-time prefix maps on typed binary wires.
Both the time and the output length are bounded in the input length. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary
open Code Wire Polynomial

def Fast {α β : Type} (w : Wire α) (v : Wire β) (f : α → β) :=
  ∃ (a : Code) (p : ℕ[X]), ∀ x, v.len (f x) ≤ p.eval (w.len x) ∧
    Acts a (w.put x) (v.put (f x)) (p.eval (w.len x))

namespace Fast
variable {α β γ : Type} {w : Wire α} {v : Wire β} {z : Wire γ}
  {f : α → β} {g : β → γ}

theorem ofActs {a : Code} (p : ℕ[X]) (h : ∀ x, v.len (f x) ≤ p.eval (w.len x))
    (run : ∀ x, Acts a (w.put x) (v.put (f x)) (p.eval (w.len x))) : Fast w v f :=
  ⟨a,p,fun x => ⟨h x,run x⟩⟩

theorem congr (h : Fast w v f) {f' : α → β} (e : ∀ x, f x = f' x) :
    Fast w v f' := funext e ▸ h

theorem identity (w : Wire α) : Fast w w (fun x => x) := by
  refine ⟨skip,X+1,fun x => ?_⟩
  rw [eval_add,eval_X,eval_one]
  exact ⟨Nat.le_succ _,fun _ _ _ => (idle _).mono (by omega)⟩

theorem comp (hg : Fast v z g) (hf : Fast w v f) : Fast w z (fun x => g (f x)) := by
  obtain ⟨a,p,h⟩ := hf
  obtain ⟨b,q,k⟩ := hg
  refine ⟨a.seq b,p+q.comp p,fun x => ?_⟩
  rw [eval_add,eval_comp]
  have le := Engine.monotone q (h x).1
  exact ⟨((k _).1.trans le).trans (Nat.le_add_left ..),
    ((h x).2.seq (k _).2).mono (Nat.add_le_add_left le _)⟩

theorem left (h : Fast w v f) (z : Wire γ) :
    Fast (w.pair z) (v.pair z) (fun x => (f x.1,x.2)) := by
  obtain ⟨a,p,k⟩ := h
  refine ⟨a,p+X,fun x => ?_⟩
  rw [pair_len,pair_len,eval_add,eval_X]
  have le := Engine.monotone p (Nat.le_add_right (w.len x.1) (z.len x.2))
  exact ⟨Nat.add_le_add ((k x.1).1.trans le) (Nat.le_add_left ..),
    ((k x.1).2.tail _).mono (le.trans (Nat.le_add_right ..))⟩

theorem right (h : Fast v z g) (s : Scan w) :
    Fast (w.pair v) (w.pair z) (fun x => (x.1,g x.2)) := by
  obtain ⟨a,p,k⟩ := h
  obtain ⟨b,c,t⟩ := s Sink.save
  refine ⟨((push .tmp false).seq b).seq (a.seq Sink.restore),C c*(X+1)+p+3*X+3,fun x => ?_⟩
  simp only [pair_len,eval_add,eval_mul,eval_C,eval_X,eval_one,eval_ofNat]
  have le := Engine.monotone p (Nat.le_add_left (v.len x.2) (w.len x.1))
  have d := Nat.mul_le_mul_left c (show w.len x.1+1 ≤ w.len x.1+v.len x.2+1 by omega)
  constructor
  · have := (k x.2).1; omega
  · refine (Acts.under (t x.1) (k x.2).2).mono ?_
    change 1+_+(_+(3*w.len x.1+2)) ≤ _
    omega

theorem dup (s : Scan w) : Fast w (w.pair w) (fun x => (x,x)) := by
  obtain ⟨a,c,h⟩ := s Sink.twice
  refine ⟨(((push .tmp false).seq (push .idx false)).seq a).seq
    (Sink.restore.seq Sink.restore₂),C c*(X+1)+6*X+6,fun x => ?_⟩
  simp only [pair_len,eval_add,eval_mul,eval_C,eval_X,eval_one,eval_ofNat]
  exact ⟨by omega,(Acts.copy (h x)).mono (by unfold len; omega)⟩

theorem pair {j : α → γ} (h : Fast w v f) (k : Fast w z j) (s : Scan w) :
    Fast w (v.pair z) (fun x => (f x,j x)) :=
  (h.left z).comp ((k.right s).comp (dup s))

theorem snd (s : Scan w) (v : Wire β) : Fast (w.pair v) v Prod.snd := by
  obtain ⟨a,c,h⟩ := s Sink.discard
  refine ⟨a,C c*(X+1)+X,fun x => ?_⟩
  simp only [pair_len,eval_add,eval_mul,eval_C,eval_X,eval_one]
  refine ⟨by omega,((Acts.drop (h x.1)).tail (v.put x.2)).mono ?_⟩
  exact (Nat.mul_le_mul_left c (by omega)).trans (Nat.le_add_right ..)

theorem fst (s : Scan w) (r : Scan v) : Fast (w.pair v) w Prod.fst := by
  obtain ⟨a,c,h⟩ := s Sink.save
  obtain ⟨b,d,k⟩ := r Sink.discard
  refine ⟨((push .tmp false).seq a).seq (b.seq Sink.restore),
    (C c+C d)*(X+1)+3*X+3,fun x => ?_⟩
  simp only [pair_len,eval_add,eval_mul,eval_C,eval_X,eval_one,eval_ofNat,add_mul]
  have t := Acts.under (h x.1) (Acts.drop (k x.2))
  rw [List.append_nil] at t
  refine ⟨by omega,t.mono ?_⟩
  have := Nat.mul_le_mul_left c (show w.len x.1+1 ≤ w.len x.1+v.len x.2+1 by omega)
  have := Nat.mul_le_mul_left d (show v.len x.2+1 ≤ w.len x.1+v.len x.2+1 by omega)
  unfold len at *
  omega

def literal : Tape → Code
  | [] => skip
  | b::s => (literal s).seq (push .src b)

theorem literal_run (l : Tape) : Acts (literal l) [] l (1+l.length) := by
  intro s x n
  induction l with
  | nil => exact idle _
  | cons b l ih =>
    rw [List.length_cons,← add_assoc]
    exact ih.seq (write .src b _)

theorem const (s : Scan w) (v : Wire β) (b : β) : Fast w v (fun _ => b) := by
  obtain ⟨a,c,h⟩ := s Sink.discard
  refine ⟨a.seq (literal (v.put b)),C c*(X+1)+C (1+v.len b),fun x => ?_⟩
  simp only [eval_add,eval_mul,eval_C,eval_X,eval_one]
  exact ⟨by omega,(Acts.drop (h x)).seq (literal_run _)⟩

theorem branch {f₁ f₀ : α → β} (h : Fast w v f₁) (g : Fast w v f₀) :
    Fast (bit.pair w) v (fun x => if x.1 then f₁ x.2 else f₀ x.2) := by
  obtain ⟨a,p,k⟩ := h
  obtain ⟨b,q,t⟩ := g
  refine ⟨pop .src (fun r => if r then a else b),1+p+q,fun ⟨r,x⟩ => ?_⟩
  simp only [pair_len,eval_add,eval_one]
  have le := Nat.le_add_left (w.len x) (bit.len r)
  have l := Engine.monotone p le
  have m := Engine.monotone q le
  cases r
  · refine ⟨(t x).1.trans (by omega),fun s y n => ?_⟩
    apply Runs.mono (n := 1+q.eval (w.len x))
    · exact Code.read (b := false) (x' := w.put x ++ y) rfl ((t x).2 s y n)
    · omega
  · refine ⟨(k x).1.trans (by omega),fun s y n => ?_⟩
    apply Runs.mono (n := 1+p.eval (w.len x))
    · exact Code.read (b := true) (x' := w.put x ++ y) rfl ((k x).2 s y n)
    · omega

theorem ite {t : α → Bool} {f₁ f₀ : α → β} (s : Scan w) (c : Fast w bit t)
    (h : Fast w v f₁) (g : Fast w v f₀) :
    Fast w v (fun x => if t x then f₁ x else f₀ x) :=
  (branch h g).comp (c.pair (identity w) s)

end Fast
end ThreeBody.BlockLearn.Binary

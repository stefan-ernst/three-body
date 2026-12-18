module
public import ThreeBody.BlockCode

/-! TB-70. Linear-time prefix traversal on the actual wire format.
Each nested length field is a unary loop counter on the `num` stack. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary
open Code Wire

structure Rest where
  aux : Tape
  tmp : Tape
  saved : Tape
  idx : Tape

def Rest.bank (s : Rest) (x n : Tape) : Bank := ⟨x,s.aux,s.tmp,n,s.saved,s.idx⟩

structure Sink where
  act : Bool → Code
  put : Rest → Bool → Rest
  step : ∀ b s x n, (act b).Runs (s.bank x n) ((put s b).bank x n) 4

namespace Sink
variable (d : Sink)

def send (s : Rest) (w : Tape) := w.foldl d.put s

theorem append (s : Rest) (u v : Tape) :
    d.send s (u++v) = d.send (d.send s u) v := List.foldl_append

def Takes (a : Code) (w : Tape) (cost : ℕ) :=
  ∀ (s : Rest) x n, a.Runs (s.bank (w++x) n) ((d.send s w).bank x n) cost

variable {d} {a b : Code} {u v : Tape} {k l : ℕ}

theorem Takes.mono (h : d.Takes a u k) (le : k ≤ l) : d.Takes a u l :=
  fun s x n => (h s x n).mono le

theorem Takes.seq (h : d.Takes a u k) (g : d.Takes b v l) :
    d.Takes (a.seq b) (u++v) (k+l) := by
  intro s x n
  rw [List.append_assoc,append]
  exact (h s _ n).seq (g _ x n)

variable (d)

theorem one (b : Bool) : d.Takes (pop .src d.act) [b] 5 := by
  intro s x n
  exact Code.read (b := b) (x' := x) (n := 4) rfl (d.step b s x n)

def header := dispatch .src (fun v => v.getD false) fun v =>
  if v.getD false then (d.act true).seq (push .num true) else d.act false

theorem headRun (k : ℕ) (s : Rest) (x n : Tape) :
    d.header.Runs (s.bank (unary.put k ++ x) n)
      ((d.send s (unary.put k)).bank x (List.replicate k true ++ n)) (6*k+5) := by
  induction k generalizing s n with
  | zero =>
    exact Code.exit (v := some false) (n := 4) rfl rfl (d.step false s x n)
  | succ k ih =>
    have e : unary.put (k+1) = true::unary.put k := by simp [unary,List.replicate_succ]
    rw [e,List.replicate_succ,List.cons_append,List.cons_append]
    rw [show true::(List.replicate k true ++ n) = List.replicate k true ++ true::n by
      rw [← List.cons_append,← List.replicate_succ,List.replicate_succ',List.append_assoc]; rfl]
    rw [show 6*(k+1)+5 = 1+(4+1)+(6*k+5) by omega]
    refine repeatStep (v := some true) (by rfl) (by rfl) ?_ (ih (d.put s true) (true::n))
    exact (d.step true s (unary.put k ++ x) n).seq (write .num true _)

def counted (a : Code) := ((push .num false).seq d.header).seq (loop .num a)

theorem countedRun (k : ℕ) (w : Tape) {a : Code} {cost : ℕ}
    (body : ∀ (s : Rest) x n, (loop .num a).Runs (s.bank (w++x) (unary.put k ++ n))
      ((d.send s w).bank x n) cost) :
    d.Takes (d.counted a) (unary.put k ++ w) (1+(6*k+5)+cost) := by
  intro s x n
  rw [List.append_assoc,append]
  have h := d.headRun k s (w++x) (false::n)
  have g := body (d.send s (unary.put k)) x n
  rw [show unary.put k ++ n = List.replicate k true ++ false::n by
    simp [unary]] at g
  exact ((write .num false (s.bank _ n)).seq h).seq g

theorem payload (w : Tape) (s : Rest) (x n : Tape) :
    (loop .num (pop .src d.act)).Runs (s.bank (w++x) (unary.put w.length ++ n))
      ((d.send s w).bank x n) (6*w.length+2) := by
  induction w generalizing s with
  | nil => exact done _ (x' := n) rfl
  | cons b w ih =>
    rw [List.length_cons,show unary.put (w.length+1) = true::unary.put w.length by
      simp [unary,List.replicate_succ],show 6*(w.length+1)+2 = 1+5+(6*w.length+2) by omega]
    exact Code.next (x' := unary.put w.length ++ n) rfl
      (d.one b s (w++x) _) (ih (d.put s b))

end Sink

def Scan {α : Type} (w : Wire α) :=
  ∀ d : Sink, ∃ (a : Code) (c : ℕ), ∀ x, d.Takes a (w.put x) (c*(w.len x+1))

namespace Scan
variable {α β : Type} {w : Wire α} {v : Wire β}

theorem via (h : Scan w) (f : β → α) (g : α → β) (e : ∀ b, g (f b) = b) :
    Scan (w.via f g e) := by
  intro d
  obtain ⟨a,c,p⟩ := h d
  exact ⟨a,c,fun x => p (f x)⟩

theorem pair (h : Scan w) (g : Scan v) : Scan (w.pair v) := by
  intro d
  obtain ⟨a,c,p⟩ := h d
  obtain ⟨b,k,q⟩ := g d
  refine ⟨a.seq b,c+k,fun x => ((p x.1).seq (q x.2)).mono ?_⟩
  rw [pair_len,add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))

theorem table (h : Scan w) (n : ℕ) : Scan (w.table n) := by
  induction n with
  | zero =>
    intro d
    exact ⟨skip,1,fun _ _ _ _ => idle _⟩
  | succ n ih => rw [Wire.table]; exact (h.pair ih).via _ _ _

theorem bit : Scan Wire.bit := fun d => ⟨pop .src d.act,5,fun b => (d.one b).mono (by omega)⟩

theorem unary : Scan Wire.unary := by
  intro d
  refine ⟨d.counted skip,8,fun k => ?_⟩
  have g (s : Rest) (x n : Tape) :
      (loop .num skip).Runs (s.bank ([]++x) (Wire.unary.put k ++ n))
        ((d.send s []).bank x n) (2*k+2) := by
    induction k with
    | zero => exact done _ (x' := n) rfl
    | succ k ih =>
      rw [show Wire.unary.put (k+1) = true::Wire.unary.put k by
        simp [Wire.unary,List.replicate_succ],show 2*(k+1)+2 = 1+1+(2*k+2) by omega]
      exact Code.next (x' := Wire.unary.put k ++ n) rfl (idle _) ih
  have p := d.countedRun k [] g
  rw [List.append_nil] at p
  exact p.mono (by rw [unary_len]; omega)

theorem nat : Scan Wire.nat := by
  intro d
  refine ⟨d.counted (pop .src d.act),8,fun k =>
    (d.countedRun k.bits.length k.bits (d.payload k.bits)).mono ?_⟩
  rw [nat_len,Nat.size_eq_bits_len]; omega

theorem int : Scan Wire.int := by unfold Wire.int; exact (bit.pair nat).via _ _ _
theorem rat : Scan Wire.rat := by unfold Wire.rat; exact (int.pair nat).via _ _ _

theorem query : Scan Binary.query := by
  have pts := (rat.table 3).table 3
  unfold Binary.query
  exact ((rat.table 3).pair (pts.pair (pts.pair (rat.pair unary)))).via _ _ _

end Scan
end ThreeBody.BlockLearn.Binary

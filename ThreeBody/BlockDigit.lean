module
public import ThreeBody.BlockRecur

/-! TB-70. Constructors and projections for canonical binary naturals.
The empty magnitude is zero. Only the size uses the unary wire. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary
open Code Wire Polynomial

namespace Fast

theorem prefixField {α β : Type} {w : Wire α} {v : Wire β} {f : α → β}
    (s : Scan w) (t : Scan v) (e : ∀ x, ∃ u, w.put x = v.put (f x) ++ u) : Fast w v f := by
  obtain ⟨a,p,h⟩ := dup t
  have g : Fast w (v.pair w) (fun x => (f x,x)) := by
    refine ⟨a,p+2*X,fun x => ?_⟩
    obtain ⟨u,r⟩ := e x
    have le : v.len (f x) ≤ w.len x := by
      rw [len,len,r,List.length_append]
      exact Nat.le_add_right ..
    simp only [pair_len,eval_add,eval_mul,eval_X,eval_ofNat]
    refine ⟨by omega,?_⟩
    have k := ((h (f x)).2.tail u).mono ((Engine.monotone p le).trans
      (Nat.le_add_right _ (2*w.len x)))
    change Acts _ _ (v.put (f x) ++ w.put x) _
    change Acts _ _ ((v.put (f x) ++ v.put (f x)) ++ u) _ at k
    rw [List.append_assoc,← r] at k
    exact k
  exact (fst t s).comp g

theorem size : Fast nat unary Nat.size := by
  apply prefixField Scan.nat Scan.unary
  intro n
  exact ⟨n.bits,by rw [← Nat.size_eq_bits_len]; rfl⟩

theorem pos : Fast nat bit (fun n => decide (0 < n)) :=
  (positive.comp size).congr fun n => by simp [Nat.size_pos]

theorem bits : Fast nat bit.list Nat.bits :=
  (identity nat).recode fun x => by rw [bit_list]; rfl

def unpack := pop .src fun b => if b then
    ((push .num false).seq Sink.discard.header).seq
      (pop .src fun v => putCount.seq (push .src v))
  else (push .src false).seq (push .src false)

theorem unpack_run (b : Bool) (u : Tape) :
    Acts unpack (unary.put (u.length+1) ++ b::u) (b::(unary.put u.length ++ u))
      (1+(1+(6*u.length+5)+(1+(1+(2*u.length+2)+1)))) := by
  intro s x n
  rw [unary_succ,List.cons_append,List.cons_append,List.append_assoc,
    List.cons_append,List.cons_append,List.append_assoc]
  have h := Sink.discard.headRun u.length s (b::(u++x)) (false::n)
  rw [Sink.dropBits,show List.replicate u.length true ++ false::n = unary.put u.length ++ n by
    simp [unary]] at h
  refine Code.read (b := true) (x' := unary.put u.length ++ b::(u++x)) (by rfl) ?_
  refine Runs.seq ((write .num false (s.bank _ n)).seq h) ?_
  exact Code.read (b := b) (x' := u++x) rfl
    ((count_run u.length s (u++x) n).seq (write .src b _))

theorem unbit : Fast nat (bit.pair nat) (fun n => (n.bodd,n.div2)) := by
  refine ⟨unpack,8*X+14,fun n => ?_⟩
  simp only [pair_len,nat_len,eval_add,eval_mul,eval_X,eval_ofNat]
  induction n using Nat.binaryRec' with
  | zero =>
    refine ⟨by decide,fun s x t => Runs.mono (n := 1+(1+1)) ?_ (by decide)⟩
    exact Code.read (b := false) (x' := x) rfl
      ((write .src false _).seq (write .src false _))
  | bit b n h _ =>
    rw [Nat.div2_bit,Nat.bodd_bit,Nat.size_bit (Nat.bit_ne_zero_iff.mpr h)]
    refine ⟨by change 1+_ ≤ _; omega,?_⟩
    change Acts _ (unary.put (Nat.bit b n).bits.length ++ (Nat.bit b n).bits)
      (b::(unary.put n.bits.length ++ n.bits)) _
    rw [Nat.bits_append_bit _ _ h,List.length_cons]
    exact (unpack_run b n.bits).mono (by rw [Nat.size_eq_bits_len]; omega)

theorem odd : Fast nat bit Nat.bodd := (fst Scan.bit Scan.nat).comp unbit
theorem half : Fast nat nat Nat.div2 := (snd Scan.bit nat).comp unbit

theorem digit (b : Bool) : Fast nat nat (Nat.bit b) := by
  have raw := (cons Scan.bit).comp ((const Scan.nat bit b).pair bits Scan.nat)
  cases b
  · refine (ite Scan.nat pos raw (const Scan.nat bit.list [])).recode ?_
    intro x
    rw [bit_list]
    by_cases h : x = 0
    · subst x; rfl
    simp only [nat,decide_eq_true_eq,Nat.pos_of_ne_zero h,↓reduceIte,
      Nat.bits_append_bit x false (fun z => (h z).elim)]
  · refine raw.recode ?_
    intro x
    rw [bit_list]
    simp only [nat,Nat.bits_append_bit x true (fun _ => rfl)]

theorem pack : Fast (bit.pair nat) nat (fun x => Nat.bit x.1 x.2) :=
  (branch (digit true) (digit false)).congr fun ⟨b,_⟩ => by cases b <;> rfl

theorem half_size (n : ℕ) (h : n.size ≠ 0) : n.div2.size+1 = n.size := by
  have e : Nat.bit n.bodd n.div2 ≠ 0 := by
    rw [Nat.bit_bodd_div2]; exact mt Nat.size_eq_zero.mpr h
  exact (Nat.size_bit e).symm.trans (congrArg Nat.size (Nat.bit_bodd_div2 n))

theorem half_le (n : ℕ) : nat.len n.div2 ≤ nat.len n := by
  rw [nat_len,nat_len]
  have := Nat.size_le_size (show n.div2 ≤ n from Nat.div_le_self n 2)
  omega

end Fast
end ThreeBody.BlockLearn.Binary

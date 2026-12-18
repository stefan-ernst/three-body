module
public import ThreeBody.BlockList
public import ThreeBody.BlockDecode
import Mathlib.Tactic.NormNum

/-! TB-70. Exact serialization of powers of two and the five scalar
certificate fields, including the reduced denominators. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary
open Wire Polynomial

theorem Wire.bit_list (s : Tape) : bit.list.put s = unary.put s.length ++ s := by
  rw [list_put]
  have e : s.flatMap bit.put = s := by
    induction s with
    | nil => rfl
    | cons b s ih => rw [List.flatMap_cons,ih]; rfl
  rw [e]

theorem Wire.bit_list_len (s : Tape) : bit.list.len s = s.length+1+s.length := by
  rw [len,bit_list,List.length_append,← len,unary_len]

namespace Fast

theorem pad (t : Tape) :
    Fast unary bit.list (fun n => List.replicate n false ++ t) := by
  have init := (identity unary).pair (const Scan.unary bit.list t) Scan.unary
  have step := (cons Scan.bit).comp
    ((const Scan.bit.list bit false).pair (identity bit.list) Scan.bit.list)
  refine iterate (N := fun n => n) (fun _ i => List.replicate i false ++ t)
    init step ?_ (2*X+C (2*t.length+1)) ?_
  · intro n i _
    simp only [List.replicate_succ,List.cons_append]
  · intro n i h
    rw [bit_list_len,List.length_append,List.length_replicate,unary_len,
      eval_add,eval_mul,eval_ofNat,eval_C,eval_X]
    omega

theorem shifted {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (m*2^n).bits = List.replicate n false ++ m.bits := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a : Nat.bit false (m*2^n) = m*2^(n+1) := by
      rw [Nat.bit_false,pow_succ,← mul_assoc]
      exact mul_comm ..
    rw [← a,Nat.bits_append_bit _ _ (by
      intro h; exact False.elim ((Nat.mul_pos hm (Nat.pow_pos (by decide))).ne' h)),
      ih,List.replicate_succ,List.cons_append]

theorem shift {m : ℕ} (hm : 0 < m) : Fast unary nat (fun n => m*2^n) := by
  refine (pad m.bits).recode ?_
  intro n
  rw [bit_list,← shifted hm]; rfl

theorem asRat {α : Type} {w : Wire α} {f : α → ℕ} (s : Scan w) (h : Fast w nat f) :
    Fast w rat (fun x => (f x : ℚ)) := by
  refine (((const s bit false).pair h s).pair (const s nat 1) s).recode ?_
  intro x
  simp [rat,int,via,Wire.pair]
  exact congrArg bit.put (decide_eq_false (not_lt.mpr (Nat.cast_nonneg (α := ℚ) (f x)))).symm

theorem reciprocal {α : Type} {w : Wire α} {f : α → ℕ} (s : Scan w)
    (h : Fast w nat f) (pos : ∀ x, 0 < f x) : Fast w rat (fun x => 1/(f x : ℚ)) := by
  refine ((const s int 1).pair h s).recode ?_
  intro x
  have a : 0 < (f x : ℤ) := by exact_mod_cast pos x
  simp [rat,via,Wire.pair,one_div,Rat.num_inv,Rat.den_inv,Int.sign_eq_one_of_pos a,(pos x).ne']

theorem powTwo : Fast unary rat (fun n => (2:ℚ)^n) :=
  (asRat Scan.unary (shift (m := 1) (by decide))).congr fun _ => by simp

theorem invShift {m : ℕ} (hm : 0 < m) :
    Fast unary rat (fun n => 1/((m:ℚ)*2^n)) :=
  (reciprocal Scan.unary (shift hm) fun _ => Nat.mul_pos hm (Nat.pow_pos (by decide))).congr
    fun _ => by simp

theorem mulConst (m : ℕ) : Fast unary unary (fun n => n*m) := by
  induction m with
  | zero => simpa using const Scan.unary unary 0
  | succ m ih =>
    exact (add.comp ((identity unary).pair ih Scan.unary)).congr fun _ => (Nat.mul_succ ..).symm

end Fast

namespace Budget

def scalars := rat.pair (rat.pair (rat.pair (rat.pair rat)))
def values (k : ℕ) :=
  let R := (2:ℚ)^k
  (1/R^4,1/(16*R^6),R,1/(16*R),1/(16*R^6))

theorem emit : Fast unary scalars values := by
  have r := (Fast.invShift (m := 1) (by decide)).comp (Fast.mulConst 4)
  have e := Fast.invShift (m := 16) (by decide)
  have d := e.comp (Fast.mulConst 6)
  refine (r.pair (d.pair (Fast.powTwo.pair (e.pair d Scan.unary) Scan.unary)
    Scan.unary) Scan.unary).congr ?_
  intro k
  simp [values,pow_mul]

end Budget
end ThreeBody.BlockLearn.Binary

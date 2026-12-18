module

public import ThreeBody.EndpointPolynomial

/-! TB-117. Compare with the actual Newtonian leaf of R20f. This
counts list entries, including duplicates and zero coefficients. -/
@[expose] public section
namespace ThreeBody.EndpointPolynomial
open BlockArc

variable (e : Body)

private def hits : Poly → ℕ
  | [] => 0
  | (_,w)::p => (if Sum.inr e ∈ w then 1 else 0) + hits p

private theorem hits_add (p q : Poly) : hits e (p ++ q) = hits e p + hits e q := by
  induction p <;> simp_all [hits,add_assoc]

private theorem keep (a : ℚ) (l : List Coord) (p : Poly) :
    hits e p ≤ hits e (mul [(a,l)] p) := by
  induction p with
  | nil => simp [hits,mul]
  | cons t p ih =>
    simp only [mul,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_cons,hits,
      List.mem_append] at *
    exact Nat.add_le_add (by split_ifs <;> first | omega | tauto) ih

variable (m : Body → ℚ) (h : ℚ)

private def v (i : Coord) := mul (num h) (raw m i)

private theorem dozen (l : List Coord) :
    hits e (mul (v m h (.inr e)) [(1,l)]) = 12 := by
  simp [hits,v,raw,mul,sub,power,var,num,sum3,pos,vel]

private theorem word (w : List Coord) (inw : Sum.inr e ∈ w) :
    12 ≤ hits e (diffWord (v m h) w) := by
  induction w with
  | nil => simp at inw
  | cons i w ih =>
    rw [diffWord,hits_add]
    rcases List.mem_cons.mp inw with rfl|tail
    · rw [dozen]; exact Nat.le_add_right ..
    · exact ((ih tail).trans (keep e 1 [i] _)).trans (Nat.le_add_left ..)

private theorem grow (p : Poly) :
    12 * hits e p ≤ hits e (diff (v m h) p) := by
  induction p with
  | nil => simp [diff,hits]
  | cons t p ih =>
    rw [hits,diff,hits_add,mul_add]
    apply Nat.add_le_add _ ih
    split
    · rename_i he
      rw [mul_one]
      exact (word e m h _ he).trans (keep e _ [] _)
    · simp

theorem reciprocal_length (d : ℕ) : 12^d ≤ (jet m h d (.inr e)).length := by
  have bound (p : Poly) : hits e p ≤ p.length := by
    induction p with
    | nil => exact le_rfl
    | cons t p ih => rw [hits,List.length_cons]; split <;> omega
  have term_le (n : ℕ) : 12^n ≤ hits e (term (v m h) (.inr e) n) := by
    induction n with
    | zero => simp [term,var,hits]
    | succ n ih =>
      rw [term,pow_succ']
      exact ((Nat.mul_le_mul_left 12 ih).trans (grow e m h _)).trans (keep e _ [] _)
  apply (le_trans (term_le d) (bound _)).trans
  cases d with
  | zero => exact le_rfl
  | succ n =>
    rw [jet,series,List.length_append]
    exact Nat.le_add_left ..

end ThreeBody.EndpointPolynomial

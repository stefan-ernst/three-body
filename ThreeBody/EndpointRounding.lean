module

public import ThreeBody.BlockBits
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.FieldSimp

/-! Recover an unknown feasible rational from directional cuts.
No open interval of feasible answers is required. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Rounding
open BlockLearn (Bits)

def conv (x : ℚ) : ℕ → ℚ
  | 0 => ⌊x⌋
  | i+1 => ⌊x⌋ + (conv (Int.fract x)⁻¹ i)⁻¹

private theorem conv_eq (x : ℚ) (i : ℕ) : conv x i = Real.convergent x i := by
  induction i generalizing x with
  | zero => simp [conv]
  | succ i ih =>
    simp only [conv,ih,Real.convergent_succ,Rat.cast_inv,Int.fract,Rat.cast_sub,
      Rat.cast_intCast,Rat.floor_cast]

private theorem twice (m d : ℕ) : 2*(d % (m%d)) ≤ d ∨ m%d = 0 := by
  by_cases z : d = 0
  · simp [z]
  by_cases h : m%d = 0
  · exact Or.inr h
  have lt := Nat.mod_lt d (Nat.pos_of_ne_zero h)
  have sub := Nat.mod_lt m (Nat.pos_of_ne_zero z)
  have one : 1 ≤ d / (m%d) := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero h)).mpr (by omega)
  have bound := Nat.mul_le_mul_left (m%d) one
  have eq := Nat.mod_add_div d (m%d)
  omega

private theorem cap (k m d : ℕ) (le : d ≤ 2^k) (i : ℕ) :
    ∃ j ≤ 2*k, conv (m/d : ℚ) i = conv (m/d : ℚ) j := by
  induction k generalizing m d i with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    have hd : d = 0 ∨ d = 1 := by simpa using Nat.le_one_iff_eq_zero_or_eq_one.mp le
    rcases hd with rfl | rfl <;> simp [conv_eq]
    simpa using Real.convergent_of_int (ξ := (m:ℤ)) i
  | succ k ih =>
    rcases i with _|_|i
    · exact ⟨0,Nat.zero_le _,rfl⟩
    · exact ⟨1,by omega,rfl⟩
    by_cases h : m%d = 0
    · refine ⟨0,Nat.zero_le _,?_⟩
      rw [conv.eq_2,Int.fract_div_natCast_eq_div_natCast_mod,h]
      have zero : conv 0 (i+1) = 0 := by simp [conv_eq]
      simp only [Nat.cast_zero,zero_div,inv_zero,zero,add_zero,conv.eq_1]
    have bound := (twice m d).resolve_right h
    rw [pow_succ] at le
    obtain ⟨j,hj,eq⟩ := ih (m%d) (d%(m%d)) (by omega) i
    refine ⟨j+2,by omega,?_⟩
    simp only [conv,Int.fract_div_natCast_eq_div_natCast_mod,inv_div,eq]

def scale (b : ℕ) : ℕ := 2^(2*b+2)
def grid (b : ℕ) (u : ℤ) : ℚ := u / (scale b : ℚ)

def candidates (b : ℕ) (u : ℤ) : List ℚ :=
  ((List.range (2*(2*b+2)+2)).map (conv (grid b u))).filter fun r =>
    decide (r.num.natAbs ≤ 2^b ∧ r.den ≤ 2^b)

theorem near {b : ℕ} {u : ℤ} {r : ℚ} (small : Bits b r)
    (close : |(grid b u:ℝ) - r| ≤ 1/(scale b:ℝ)) : r ∈ candidates b u := by
  have strict : 2 * (r.den:ℝ)^2 < (scale b:ℝ) := by
    have le : (r.den:ℝ) ≤ 2^b := by exact_mod_cast small.den
    calc
      _ ≤ 2*((2:ℝ)^b)^2 := by gcongr
      _ < _ := by
        unfold scale
        push_cast
        rw [pow_add]
        rw [mul_comm 2 b,pow_mul]
        nlinarith [show 0 < ((2:ℝ)^b)^2 by positivity]
  obtain ⟨i,eq⟩ := Real.exists_rat_eq_convergent (close.trans_lt
    (one_div_lt_one_div_of_lt (by positivity) strict))
  rw [← conv_eq] at eq
  simp only [candidates,List.mem_filter,List.mem_map,List.mem_range,decide_eq_true_eq]
  refine ⟨?_,small.num,small.den⟩
  cases i with
  | zero => exact ⟨0,by omega,eq.symm⟩
  | succ i =>
    let d := scale b
    have pos : (0:ℤ) < d := by unfold d scale; positivity
    have le : (u % d).toNat ≤ 2^(2*b+2) := by
      change (u % d).toNat ≤ d
      have lt := Int.emod_lt_of_pos u pos
      omega
    obtain ⟨j,hj,e⟩ := cap _ d _ le i
    refine ⟨j+1,by omega,?_⟩
    have cast : (((u % d).toNat:ℕ):ℚ) = ((u % d:ℤ):ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.emod_nonneg u pos.ne')
    rw [cast] at e
    rw [eq,grid,conv,conv,Int.fract_div_intCast_eq_div_intCast_mod,inv_div]
    rw [show scale b = d from rfl,e]

def pick (up down : ℚ → Bool) (b : ℕ) : ℕ → ℤ → ℚ
  | 0,u => ((candidates b u).find? fun r => !(up r || down r)).getD 0
  | n+1,u =>
    let x := grid b u
    if up x then pick up down b n (u+2^n)
    else if down x then pick up down b n (u-2^n)
    else x

variable {up down : ℚ → Bool} {b : ℕ} {r : ℚ}

theorem pick_ok (small : Bits b r) (hi : ∀ x, up x = true → x < r)
    (lo : ∀ x, down x = true → r < x) (n : ℕ) (u : ℤ)
    (close : |(grid b u:ℝ) - r| ≤ 2^n/(scale b:ℝ)) :
    let x := pick up down b n u
    up x = false ∧ down x = false := by
  induction n generalizing u with
  | zero =>
    rw [pow_zero] at close
    rw [pick]
    cases e : (candidates b u).find? fun x => !(up x || down x) with
    | none =>
      have no := List.find?_eq_none.mp e r (near small close)
      have a : up r ≠ true := fun h => (hi _ h).false
      have z : down r ≠ true := fun h => (lo _ h).false
      simp [a,z] at no
    | some x => simpa using List.find?_some e
  | succ n ih =>
    simp only [pick]
    have nn : 0 ≤ (2:ℝ)^n/(scale b:ℝ) := by positivity
    rw [pow_succ',mul_div_assoc] at close
    obtain ⟨left,right⟩ := abs_le.mp close
    split
    · rename_i e
      have lt : (grid b u:ℝ) < r := by exact_mod_cast hi _ e
      apply ih
      simp only [grid,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,Int.cast_add,Int.cast_pow,
        Int.cast_ofNat,add_div,Rat.cast_add,Rat.cast_pow,Rat.cast_ofNat] at *
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · split
      · rename_i e
        have lt : (r:ℝ) < grid b u := by exact_mod_cast lo _ e
        apply ih
        simp only [grid,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,Int.cast_sub,Int.cast_pow,
          Int.cast_ofNat,sub_div,Rat.cast_sub,Rat.cast_pow,Rat.cast_ofNat] at *
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      · simp_all

def recover (up down : ℚ → Bool) (b : ℕ) := pick up down b (3*b+2) 0

theorem recover_ok (small : Bits b r) (hi : ∀ x, up x = true → x < r)
    (lo : ∀ x, down x = true → r < x) :
    let x := recover up down b
    up x = false ∧ down x = false := by
  apply pick_ok small hi lo
  rw [show 3*b+2 = b+(2*b+2) by omega,pow_add]
  simpa [grid,scale] using (show |(r:ℝ)| ≤ 2^b by exact_mod_cast small.mag)

end ThreeBody.EndpointDiscovery.Rounding

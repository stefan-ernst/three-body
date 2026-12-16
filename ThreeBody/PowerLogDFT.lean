module

public import ThreeBody.PowerLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact packed products for the triangular power-log tables.
At force order n < m the two factors have orders a + b = n. Thus
both digits of the product fit even though the transform length is
only m². The numerical realization of the transform is separate. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Escape.Coupling.Deform.Grid
open Finset

structure Slot (a : ℕ) where
  j : ℕ
  k : ℕ
  log_le : k ≤ j
  row_le : j ≤ a

variable {a b m : ℕ}

def pack (m j k : ℕ) := m*(j-k)+k

private theorem digits {j k : ℕ} (hk : k ≤ j) (hj : j < m) :
    pack m j k < m*m ∧ pack m j k / m = j-k ∧ pack m j k % m = k := by
  have p : 0 < m := by omega
  have lt : m*(j-k)+k < m*m := calc
    _ < m*(j-k)+m := by omega
    _ = m*(j-k+1) := by ring
    _ ≤ m*m := Nat.mul_le_mul_left _ (by omega)
  rw [pack,Nat.mul_add_mod,Nat.mul_add_div p,
    Nat.div_eq_of_lt (hk.trans_lt hj),Nat.mod_eq_of_lt (hk.trans_lt hj),add_zero]
  exact ⟨lt,rfl,rfl⟩

private theorem plus (m : ℕ) (x : Slot a) (y : Slot b) :
    pack m x.j x.k + pack m y.j y.k = pack m (x.j+y.j) (x.k+y.k) := by
  have hx := x.log_le
  have hy := y.log_le
  unfold pack
  rw [show x.j+y.j-(x.k+y.k) = x.j-x.k+(y.j-y.k) by omega]
  ring

theorem no_wrap (h : a+b < m) (x : Slot a) (y : Slot b) (z : Slot (a+b)) :
    pack m x.j x.k + pack m y.j y.k = pack m z.j z.k ↔
      x.j+y.j = z.j ∧ x.k+y.k = z.k := by
  have hx := x.log_le
  have hy := y.log_le
  have hz := z.log_le
  rw [plus]
  constructor
  · intro e
    have d := digits (Nat.add_le_add hx hy) ((Nat.add_le_add x.row_le y.row_le).trans_lt h)
    rw [e] at d
    have u := digits hz (z.row_le.trans_lt h)
    omega
  · rintro ⟨e,f⟩
    rw [e,f]

def phase (N : ℕ) (i : ℂ) := (i/N)*(2*Real.pi*Complex.I)

private theorem ortho {N i j : ℕ} (hi : i < N) (hj : j < N) :
    (∑ k ∈ range N, Complex.exp (phase N (j-i)) ^ k) / (N:ℂ) =
      if i = j then 1 else 0 := by
  have hn : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  split
  · subst j
    simp [phase,hn]
  · rename_i ne
    let r := Complex.exp (phase N (j-i))
    have pow : r^N = 1 := by
      rw [← Complex.exp_nat_mul]
      convert Complex.exp_int_mul_two_pi_mul_I ((j:ℤ)-i) using 2
      unfold phase
      push_cast
      field_simp
    have nr : r ≠ 1 := by
      intro hr
      obtain ⟨l,e⟩ := Complex.exp_eq_one_iff.mp hr
      have p : (2*(Real.pi:ℂ)*Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
          Complex.I_ne_zero
      have eq : (j:ℤ)-i = l*N := by
        apply Int.cast_injective (α:=ℂ)
        push_cast
        exact (div_eq_iff hn).mp (mul_right_cancel₀ p e)
      rcases lt_trichotomy l 0 with lt | eq0 | gt
      · have := mul_le_mul_of_nonneg_right (by omega : l ≤ -1) (Int.natCast_nonneg N)
        omega
      · rw [eq0,zero_mul] at eq
        omega
      · have := mul_le_mul_of_nonneg_right (by omega : 1 ≤ l) (Int.natCast_nonneg N)
        omega
    have s := geom_sum_mul r N
    rw [pow,sub_self] at s
    rw [(mul_eq_zero.mp s).resolve_right (sub_ne_zero.mpr nr),zero_div]

variable {ι κ : Type}

def encode (m : ℕ) (s : Finset ι) (x : ι → Slot a) (f : ι → ℂ) (k : ℕ) :=
  ∑ i ∈ s, f i * Complex.exp (phase (m*m) (-↑(pack m (x i).j (x i).k))) ^ k

def decode (m : ℕ) (z : Slot a) (v : ℕ → ℂ) :=
  (∑ k ∈ range (m*m), v k * Complex.exp (phase (m*m) (pack m z.j z.k)) ^ k) /
    (↑(m*m:ℕ):ℂ)

/-- Inverse-transforming pointwise products gives precisely the direct
coefficient sum, even when the input lists contain repeated slots. -/
theorem product (h : a+b < m) (s : Finset ι) (t : Finset κ)
    (x : ι → Slot a) (y : κ → Slot b) (f : ι → ℂ) (g : κ → ℂ) (z : Slot (a+b)) :
    decode m z (encode m s x f * encode m t y g) =
      ∑ i ∈ s, ∑ j ∈ t, if (x i).j+(y j).j = z.j ∧ (x i).k+(y j).k = z.k
        then f i*g j else 0 := by
  let u i := pack m (x i).j (x i).k
  let v j := pack m (y j).j (y j).k
  let l := pack m z.j z.k
  simp only [decode,Pi.mul_apply,encode,sum_mul]
  simp only [mul_sum,sum_mul]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun j _ => ?_
  have lt : u i+v j < m*m := by
    unfold u v
    rw [plus]
    exact (digits (Nat.add_le_add (x i).log_le (y j).log_le)
      ((Nat.add_le_add (x i).row_le (y j).row_le).trans_lt h)).1
  have o := ortho lt (digits z.log_le (z.row_le.trans_lt h)).1
  have e : phase (m*m) (↑l-↑(u i+v j:ℕ)) =
      phase (m*m) (-↑(u i)) + phase (m*m) (-↑(v j)) + phase (m*m) l := by
    unfold phase
    push_cast
    ring
  rw [e,Complex.exp_add,Complex.exp_add] at o
  simp only [u,v,l,no_wrap h] at o
  convert congrArg (fun c => f i*g j*c) o using 1
  · rw [← mul_div_assoc,mul_sum]
    refine congrArg (· / (↑(m*m:ℕ):ℂ)) (sum_congr rfl fun k _ => ?_)
    rw [mul_pow,mul_pow]
    ring
  · simp only [mul_ite,mul_one,mul_zero]

end ThreeBody.Escape.Coupling.Deform.Grid

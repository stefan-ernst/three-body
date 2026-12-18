module
public import ThreeBody.BlockTrain
public import ThreeBody.BitBlocks
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-70. A rational dictionary with a cached dual. The algorithm never
expands a determinant. The exchange proof and the Cramer identity use
determinants only to bound the number of splits and the size of solves. -/
@[expose] public section
namespace ThreeBody.BlockLearn
open Matrix BlockTrain.Net

abbrev Row (b : ℕ) := Fin b → ℚ
abbrev Basis (b : ℕ) := Matrix (Fin b) (Fin b) ℚ
variable {b : ℕ}

def mix (A : Basis b) (x : Row b) : Row b := ∑ i, x i • A i

theorem mix_apply (A : Basis b) (x : Row b) (j : Fin b) :
    mix A x j = ∑ i, x i * A i j := by simp [mix]

theorem exchange (A : Basis b) (j : Fin b) (x : Row b) :
    (A.updateRow j (mix A x)).det = x j * A.det := det_updateRow_sum A j x

def pivot (x : Row b) (j : Fin b) (u : Row b) : Row b :=
  fun i => u i - u j / x j * x i + if i = j then u j / x j else 0

theorem pivot_eq (A : Basis b) (x u : Row b) (j : Fin b) (h : x j ≠ 0) :
    mix (A.updateRow j (mix A x)) (pivot x j u) = mix A u := by
  funext k
  have term (i : Fin b) :
      pivot x j u i * (A.updateRow j (mix A x)) i k =
        u i * A i k - u j / x j * (x i * A i k) +
          if i = j then u j / x j * mix A x k else 0 := by
    by_cases e : i = j
    · subst i
      simp [pivot,h]
      field_simp
      ring
    · simp [pivot,e,updateRow_ne,mul_assoc,sub_mul]
  rw [mix_apply]
  simp_rw [term]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← mix_apply,
    ← mix_apply]
  simp

theorem mix_assoc (A D : Basis b) (v : Row b) (dual : ∀ i, mix A (D i) = Pi.single i 1) :
    mix A (mix D v) = v := by
  funext j
  simp only [mix_apply,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,← mix_apply,dual]
  simp [Pi.single_apply]

def unitRow (x : Row b) : Row b := tabulate fun i => max (-1) (min 1 (x i))

theorem bounded (x : Row b) (i : Fin b) : |unitRow x i| ≤ 1 := by
  rw [unitRow,tabulate_eq]
  exact abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem unitRow_eq (x : Row b) (h : ∀ i, |x i| ≤ 1) : unitRow x = x := by
  rw [unitRow,tabulate_eq]
  funext i
  exact (congrArg (max (-1)) (min_eq_right (abs_le.mp (h i)).2)).trans
    (max_eq_right (abs_le.mp (h i)).1)

def pick (x : Row b) := (List.finRange b).find? fun j => decide (2 < |x j|)

theorem large {x : Row b} {j} (h : pick x = some j) : 2 < |x j| := by
  unfold pick at h
  exact of_decide_eq_true (show decide (2 < |x j|) = true from
    List.find?_some (p := fun i => decide (2 < |x i|)) h)

theorem small {x : Row b} (h : pick x = none) (j : Fin b) : |x j| ≤ 2 :=
  le_of_not_gt fun gt => List.find?_eq_none.mp h j (by simp) (decide_eq_true gt)

structure Table (b : ℕ) (L : Type) where
  rows : Basis b
  dual : Basis b
  saved : Fin b → L
  stamp : Fin b → Option ℕ
  used : ℕ

namespace Table
variable {L : Type} (t : Table b L) (v : Row b)

def initial (a : ℕ) (zero : L) : Table b L :=
  ⟨((2:ℚ)^a)⁻¹ • 1,(2:ℚ)^a • 1,fun _ => zero,fun _ => none,0⟩

def solve : Row b := tabulate (mix t.dual v)

def replace (j : Fin b) (label : L) : Table b L :=
  let x := t.solve v
  let d := tabulate (fun p : Fin b × Fin b => pivot x j (t.dual p.1) p.2)
  ⟨t.rows.updateRow j v,Matrix.of fun k i => d (k,i),Function.update t.saved j label,
    Function.update t.stamp j (some t.used),t.used + 1⟩

structure Valid (a : ℕ) : Prop where
  duality : ∀ i, mix t.rows (t.dual i) = Pi.single i 1
  box : ∀ i j, |t.rows i j| ≤ 1
  volume : (2:ℚ)^t.used ≤ |t.rows.det| * 2^(a*b)

theorem start (a : ℕ) (zero : L) : (initial (b := b) a zero).Valid a := by
  have h : (1:ℚ) ≤ 2^a := one_le_pow₀ (by norm_num)
  constructor
  · intro i
    funext j
    simp [initial,mix_apply,Matrix.one_apply,Pi.single_apply,ite_mul,eq_comm,
      mul_inv_cancel₀ (by positivity : (2:ℚ)^a ≠ 0)]
  · intro i j
    by_cases e : i = j <;> simp [initial,e,abs_of_pos (by positivity : (0:ℚ)<2^a),
      inv_le_one_of_one_le₀ h]
  · simp [initial,pow_mul,abs_of_pos (by positivity : (0:ℚ)<2^a)]

variable {t} {a : ℕ}
theorem exact_solve (h : t.Valid a) : mix t.rows (t.solve v) = v := by
  rw [solve,tabulate_eq]
  exact mix_assoc _ _ _ h.duality

theorem cramer (h : t.Valid a) (j : Fin b) :
    t.solve v j = t.rowsᵀ.cramer v j / t.rows.det := by
  have nz : t.rows.det ≠ 0 := by
    intro e
    have := h.volume
    rw [e,abs_zero,zero_mul] at this
    exact (by positivity : (0:ℚ) < 2^t.used).not_ge this
  rw [eq_div_iff nz,cramer_transpose_apply,← exchange,exact_solve v h]

theorem valid_replace (h : t.Valid a) (hv : ∀ i, |v i| ≤ 1) {j : Fin b}
    (p : pick (t.solve v) = some j) (label : L) : (t.replace v j label).Valid a := by
  have e := exact_solve v h
  have lo := large p
  have nz : t.solve v j ≠ 0 := by intro z; rw [z,abs_zero] at lo; norm_num at lo
  constructor
  · intro i
    simp only [replace,tabulate_eq]
    have pivoted := pivot_eq t.rows _ (t.dual i) j nz
    rw [e,h.duality] at pivoted
    exact pivoted
  · intro i k
    simp only [replace,updateRow_apply]
    split
    · exact hv _
    · exact h.box _ _
  · have vol := exchange t.rows j (t.solve v)
    rw [e] at vol
    simp only [replace,vol,abs_mul,pow_succ',mul_assoc]
    exact mul_le_mul lo.le h.volume (by positivity) (by positivity)

theorem det_unit {A : Basis b} (h : ∀ i j, |A i j| ≤ 1) : |A.det| ≤ (b.factorial:ℚ) := by
  rw [det_apply']
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply (Finset.sum_le_sum (g := fun _ => (1:ℚ)) ?_).trans
  · simp [Fintype.card_perm]
  intro σ _
  have e : |((↑(Equiv.Perm.sign σ) : ℤ) : ℚ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
  rw [abs_mul,e,one_mul,Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => h _ _)

theorem det_bound (h : t.Valid a) : |t.rows.det| ≤ (b.factorial:ℚ) := det_unit h.box

theorem limit (h : t.Valid a) : t.used ≤ b*b + a*b := by
  have bd : (b.factorial:ℚ) ≤ 2^(b*b) := by
    rw [pow_mul]
    exact_mod_cast (Nat.factorial_le_pow b).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le b)
  apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℚ) < 2)).mp
  rw [pow_add]
  exact h.volume.trans (mul_le_mul_of_nonneg_right ((det_bound h).trans bd) (by positivity))

end Table
end ThreeBody.BlockLearn

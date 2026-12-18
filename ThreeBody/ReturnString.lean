module

public import ThreeBody.ReturnBoxes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-! TB-58 / R14e. Local checks for a string of nearly repeated turns.
All subproducts are ordered as in `List.prod`: later steps at the left.
No inverse bound or commutation of adjacent matrices is assumed. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnString
open List

section Transfer
variable {R : Type*} [NormedRing R] {M ε : ℝ}

private theorem telescope (l : List (R × R)) (a : R)
    (hm : 1 ≤ M) (he : 0 ≤ ε)
    (left : ∀ u, u <+: l → ‖a * (u.map Prod.fst).prod‖ ≤ M)
    (right : ∀ u, u <:+ l → u.length < l.length → ‖(u.map Prod.snd).prod‖ ≤ 2*M)
    (close : ∀ x ∈ l, ‖x.1 - x.2‖ ≤ ε) :
    ‖a * (l.map Prod.fst).prod - a * (l.map Prod.snd).prod‖ ≤
      2 * l.length * M^2 * ε := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    have ha : ‖a‖ ≤ M := by simpa using left [] nil_prefix
    have lt : l.length < (x::l).length := by simp
    have t := right l (suffix_cons x l) lt
    have step := ih (a * x.1)
      (fun u hu => by simpa [mul_assoc] using left (x :: u) (cons_prefix_cons.mpr ⟨rfl,hu⟩))
      (fun u hu _ => right u (hu.trans (suffix_cons x l)) (lt_of_le_of_lt hu.length_le lt))
      (fun y hy => close y (mem_cons_of_mem _ hy))
    simp only [map_cons, prod_cons, ← mul_assoc, length_cons, Nat.cast_add, Nat.cast_one]
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add step (show _ ≤ M*ε*(2*M) from ?_)).trans ?_)
    · rw [← sub_mul, ← mul_sub]
      exact (norm_mul_le ..).trans (mul_le_mul
        ((norm_mul_le ..).trans (mul_le_mul ha (close x (by simp)) (norm_nonneg _) (by linarith)))
        t (norm_nonneg _) (by positivity))
    · exact le_of_eq (by ring)

/-- The same test transfers a promise to a rounded string or a checked
bound back to the true string. The loss is linear in length. -/
theorem transfer (l : List (R × R)) (hm : 1 ≤ M) (he : 0 ≤ ε)
    (stable : ∀ u, u <:+: l → ‖(u.map Prod.fst).prod‖ ≤ M)
    (close : ∀ x ∈ l, ‖x.1 - x.2‖ ≤ ε)
    (small : 2 * l.length * M * ε ≤ 1) :
    ∀ u, u <:+: l → ‖(u.map Prod.snd).prod‖ ≤ 2*M ∧
      ‖(u.map Prod.fst).prod - (u.map Prod.snd).prod‖ ≤ 2 * u.length * M^2 * ε := by
  intro u hu
  induction u using WellFounded.induction (measure (@List.length (R × R))).wf with
  | h u ih =>
    have diff := telescope u 1 hm he
      (fun v hv => by simpa using stable v (hv.isInfix.trans hu))
      (fun v hv h => (ih v h (hv.isInfix.trans hu)).1)
      (fun x hx => close x (hu.subset hx))
    rw [one_mul, one_mul] at diff
    have budget : 2 * u.length * M * ε ≤ 1 := by
      refine le_trans ?_ small
      have len := hu.length_le
      gcongr
    refine ⟨?_, diff⟩
    have t := norm_sub_le ((u.map Prod.fst).prod)
      ((u.map Prod.fst).prod - (u.map Prod.snd).prod)
    rw [sub_sub_cancel] at t
    nlinarith [stable u hu, mul_le_mul_of_nonneg_right budget (by linarith : 0 ≤ M)]

end Transfer

/-- A change of frame on *steps* costs just the two endpoint changes
on any run. The intermediate steps need not themselves be invertible.
`A` is the string before changing coordinates, `D` the exact transformed
string, to which `transfer` can then compare the computed blocks. -/
theorem frame_run {R : Type*} [Monoid R] (A D P : ℕ → R) (k n : ℕ)
    (step : ∀ i, k ≤ i → i < k+n → A i * P i = P (i+1) * D i) :
    ((range' k n).reverse.map A).prod * P k =
      P (k+n) * ((range' k n).reverse.map D).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (fun i lo hi => step i lo (by omega))
    simp only [range'_1_concat, reverse_append, reverse_singleton, singleton_append,
      map_cons, prod_cons, mul_assoc, h, ← Nat.add_assoc]
    rw [← mul_assoc, step _ (by omega) (by omega), mul_assoc]

/-- The noncommutative residual after centering. `l` represents
`(c/s)I`, `b` the diagonal part of `e*(1+z)`. -/
theorem split_defect {R : Type*} [Ring R] (l d e z next b off : R)
    (central : l*z = z*l) (parts : e*(1+z) = b+off) :
    (l+d+e)*(1+z) - (1+next)*(l+d+b) =
      d*z - z*d + off - z*b - (next-z)*(d+b+l) := by
  rw [add_mul, parts, add_mul, mul_add l 1 z, central]
  noncomm_ring

/-- A previous section start in the small box is available in fewer
than `q` turns. The Bezout witness can come from either convergent
orientation. -/
theorem cover (p q r s : ℤ) (hq : 0 < q) (bezout : p*r - q*s = 1)
    (β x : ℝ) (near : |(q:ℝ)*β - p| ≤ 1/q) :
    ∃ k z : ℤ, 0 ≤ k ∧ k < q ∧ |x - k*β - z| ≤ 2/(q:ℝ) := by
  let n := ⌊(q:ℝ)*x⌋
  let k := r*n % q
  let z := p*(r*n / q) - s*n
  have hk : 0 ≤ k := Int.emod_nonneg _ hq.ne'
  have lt : k < q := Int.emod_lt_of_pos _ hq
  have id : p*k + q*z = n := by
    unfold k z
    rw [Int.emod_def]
    linear_combination n * bezout
  have eq : (p:ℝ)*k + q*z = n := by exact_mod_cast id
  have pos : 0 < (q:ℝ) := by exact_mod_cast hq
  have kn : 0 ≤ (k:ℝ) := by exact_mod_cast hk
  have kq : (k:ℝ) ≤ q := by exact_mod_cast lt.le
  have drift : |(k:ℝ)*((q:ℝ)*β-p)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg kn]
    exact (mul_le_mul kq near (abs_nonneg _) pos.le).trans (by rw [mul_one_div, div_self pos.ne'])
  have lo : (n:ℝ) ≤ q*x := Int.floor_le _
  have hi : (q:ℝ)*x < n+1 := Int.lt_floor_add_one _
  refine ⟨k,z,hk,lt, (le_div_iff₀ pos).mpr ?_⟩
  rw [← abs_of_pos pos, ← abs_mul, abs_le]
  rw [abs_le] at drift
  constructor <;> linarith

/-- `W` is a finite, initially unknown global norm. `C` ranges over
complete child runs of length at most the parent denominator in two
adjacent copies. Only one boundary factor is paid at a prefix. -/
theorem absorb {W C B F ε : ℝ} (hw : 0 ≤ W) (hf : 1 ≤ F)
    (he : 0 ≤ ε) (runs : C ≤ F + ε*W) (cut : W ≤ max (B^2) (B^2*C))
    (small : 2 * B^2 * ε ≤ 1) :
    C ≤ 2*F ∧ W ≤ 2*B^2*F ∧ W ≤ (2*F*B)^2 := by
  have t : W ≤ B^2 * (F+ε*W) := by
    apply cut.trans
    apply max_le
    · exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith)
    · exact mul_le_mul_of_nonneg_left runs (sq_nonneg _)
  have bound : W ≤ 2*B^2*F := by linarith [mul_le_mul_of_nonneg_right small hw]
  refine ⟨?_, bound, bound.trans ?_⟩
  · linarith [mul_le_mul_of_nonneg_right bound he,
      mul_le_mul_of_nonneg_right small (by linarith : 0 ≤ F)]
  · nlinarith [mul_le_mul_of_nonneg_right (show 2*F ≤ (2*F)^2 by nlinarith) (sq_nonneg B)]

/-- Joining a complete run with two partial blocks. At a prefix one
partial block is empty, so that loss occurs only once. -/
theorem join {R : Type*} [NormedRing R] {B C : ℝ}
    {x y z : R} (left : ‖x‖ ≤ B) (middle : ‖y‖ ≤ C) (right : ‖z‖ ≤ B) :
    ‖x*y*z‖ ≤ B^2*C ∧ ‖x*y‖ ≤ B*C := by
  have h := (norm_mul_le ..).trans (mul_le_mul left middle (norm_nonneg _)
    ((norm_nonneg _).trans left))
  refine ⟨(norm_mul_le ..).trans ?_,h⟩
  rw [show B^2*C = B*C*B by ring]
  exact mul_le_mul h right (norm_nonneg _) ((norm_nonneg _).trans h)

/-- A graph section above an angle clock changes a full string of
roof times by just the difference of its endpoint heights. -/
theorem roof (h : ℕ → ℝ) (period : ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (period + h (i+1) - h i) = n*period + h n - h 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Either side of an ambiguous turn boundary gives the same
enclosure up to the speed bound and the two evaluation errors. -/
theorem seam {E : Type*} [PseudoMetricSpace E] {x y u v : E} {e L δ : ℝ}
    (first : dist x u ≤ e) (last : dist y v ≤ e) (time : dist u v ≤ L*δ) :
    dist x y ≤ 2*e + L*δ := by
  rw [dist_comm y v] at last
  linarith [dist_triangle x u y, dist_triangle u v y]

end ThreeBody.ReturnString

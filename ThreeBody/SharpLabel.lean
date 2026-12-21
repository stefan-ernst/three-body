module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! TB-203. Finite loss on a Baire space of differences, and a
shared-carrier induction that only uses bounds inside the passband. -/
@[expose] public noncomputable section
namespace ThreeBody.SharpLabel
open Set
open scoped Topology

/-- Pointwise divisibility estimates on a closed smooth ideal imply one
finite seminorm estimate. No division at pairs with identical jets. -/
theorem finiteLoss {E I : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [BaireSpace E]
    (p : ℕ → Seminorm ℝ E)
    (basis : ∀ U ∈ 𝓝 (0 : E), ∃ m : ℕ, ∃ r : ℝ, 0 < r ∧ ∀ f, p m f < r → f ∈ U)
    (ev : I → E →L[ℝ] ℝ) (size : I → ℝ) (nn : ∀ i, 0 ≤ size i)
    (point : ∀ f, ∃ C : ℝ, ∀ i, |ev i f| ≤ C * size i) :
    ∃ m : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ f i (w : ℝ), 0 < w →
      p m f ≤ w → |ev i f| ≤ K * size i * w := by
  let A (n : ℕ) := {f : E | ∀ i, |ev i f| ≤ n * size i}
  have closed (n : ℕ) : IsClosed (A n) := by
    unfold A
    rw [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (ev i).continuous.abs continuous_const
  have cover : (⋃ n, A n) = univ := by
    refine eq_univ_of_forall fun f => ?_
    obtain ⟨C,hC⟩ := point f
    obtain ⟨n,hn⟩ := exists_nat_ge C
    exact mem_iUnion.mpr ⟨n,fun i => (hC i).trans (mul_le_mul_of_nonneg_right hn (nn i))⟩
  obtain ⟨n,x,hx⟩ := nonempty_interior_of_iUnion_of_closed closed cover
  have hx' : x ∈ A n := interior_subset hx
  rw [mem_interior_iff_mem_nhds,← map_add_left_nhds_zero] at hx
  obtain ⟨m,r,hr,ball⟩ := basis ((x + ·) ⁻¹' A n) hx
  refine ⟨m,(4*n+1)/r,by positivity,?_⟩
  intro f i w hw bound
  let a := r/(2*w)
  have ha : 0 < a := by unfold a; positivity
  have small : p m (a • f) < r := by
    rw [map_smul_eq_mul,Real.norm_eq_abs,abs_of_pos ha]
    refine (mul_le_mul_of_nonneg_left bound ha.le).trans_lt ?_
    unfold a
    field_simp
    linarith
  have hy : x + a • f ∈ A n := ball _ small
  have tri := abs_sub_le (ev i (x + a • f)) 0 (ev i x)
  rw [sub_zero,zero_sub,abs_neg,map_add,add_sub_cancel_left,map_smul,
    smul_eq_mul,abs_mul,abs_of_pos ha] at tri
  have u : a * |ev i f| ≤ (n:ℝ)*size i + n*size i := by
    have h := hy i
    rw [map_add,map_smul,smul_eq_mul] at h
    exact tri.trans (add_le_add h (hx' i))
  unfold a at u
  field_simp at u ⊢
  nlinarith [mul_nonneg (nn i) hw.le]

/-- A summable budget for changes in the error between two readings. -/
def weight (k : ℕ) : ℝ := 1/((k:ℝ)+1) - 1/((k:ℝ)+2)

theorem weight_pos (k : ℕ) : 0 < weight k :=
  sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) (by linarith))

/-- Even the band condition needed for the next comparison is a
consequence of the bounds at previous scales. `x` is the true estimate,
`y` the trial estimate and `g` the carrier chosen from the trial. -/
theorem track {N : ℕ} {δ freq : ℝ} (hd : 0 < δ)
    (x y g width : ℕ → ℝ)
    (init : |g 0 - freq| ≤ width 0)
    (base : |x 0 - y 0| ≤ δ/16)
    (wide : ∀ k < N, δ ≤ width (k+1))
    (near : ∀ k < N, |g k - freq| ≤ width k → |x k - freq| ≤ width (k+1)/4)
    (update : ∀ k < N, |g (k+1) - y k| ≤ width (k+1)/4)
    (inc : ∀ k < N, |g k - freq| ≤ width k → |g (k+1) - freq| ≤ width (k+1) →
      |(x (k+1)-x k) - (y (k+1)-y k)| ≤ δ/16 * weight k) :
    ∀ k ≤ N, |g k - freq| ≤ width k ∧ |x k - y k| ≤ δ/16 * (2 - 1/((k:ℝ)+1)) := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨init,by simpa [show (2:ℝ)-1 = 1 by linarith] using base⟩
  | succ k ih =>
    intro hk
    obtain ⟨band,err⟩ := ih (by omega)
    have next : |g (k+1) - freq| ≤ width (k+1) := by
      have a := abs_sub_le (g (k+1)) (y k) freq
      have b := abs_sub_le (y k) (x k) freq
      rw [abs_sub_comm (y k) (x k)] at b
      linarith [wide k hk,near k hk band,update k hk,
        show 0 < δ * (1/((k:ℝ)+1)) by positivity]
    refine ⟨next,?_⟩
    have d := inc k hk band next
    rw [sub_sub_sub_comm] at d
    unfold weight at d
    rw [Nat.cast_succ]
    have h := abs_sub_le (x (k+1) - y (k+1)) (x k - y k) 0
    rw [sub_zero,sub_zero] at h
    rw [show (k:ℝ)+1+1 = k+2 by linarith]
    linarith

theorem nearest {j k : ℕ} {δ a z : ℝ} (hd : 0 < δ)
    (small : |z - (a + δ*j)| < δ/2)
    (best : |z - (a + δ*k)| ≤ |z - (a + δ*j)|) : k = j := by
  obtain ⟨s,t⟩ := abs_lt.mp small
  obtain ⟨u,v⟩ := abs_lt.mp (best.trans_lt small)
  rcases lt_trichotomy k j with h|h|h
  · have gap : (k:ℝ)+1 ≤ j := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_left gap hd.le]
  · exact h
  · have gap : (j:ℝ)+1 ≤ k := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_left gap hd.le]

end ThreeBody.SharpLabel

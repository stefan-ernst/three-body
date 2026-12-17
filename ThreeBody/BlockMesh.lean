module
public import ThreeBody.BlockArc
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-69. Continuous joins, right derivatives and the physical clock.
The last cell owns the final endpoint. Only source joins are necessary. -/
@[expose] public section
noncomputable section
namespace ThreeBody.BlockMesh
open Set Filter Topology BlockArc

def idx (N : ℕ) (s : ℝ) := min ⌊s⌋₊ (N-1)
def frac (N : ℕ) (s : ℝ) := s - idx N s

variable {N i j : ℕ} {s t a : ℝ}

theorem index (hn : 0 < N) (s : ℝ) : idx N s < N :=
  lt_of_le_of_lt (min_le_right _ _) (by omega)

theorem mono (N : ℕ) (h : s ≤ t) : idx N s ≤ idx N t :=
  min_le_min (Nat.floor_mono h) le_rfl

theorem lower (N : ℕ) (hs : 0 ≤ s) : (idx N s : ℝ) ≤ s :=
  (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hs)

theorem upper (h : s ≤ N) : s ≤ (idx N s : ℝ)+1 := by
  unfold idx
  rw [Nat.cast_min,← min_add_add_right]
  refine le_min (Nat.lt_floor_add_one s).le (h.trans ?_)
  exact_mod_cast (by omega : N ≤ N-1+1)

theorem unit (h : s ∈ Icc 0 (N:ℝ)) : frac N s ∈ Icc 0 1 :=
  ⟨sub_nonneg.mpr (lower N h.1),by unfold frac; linarith [upper h.2]⟩

theorem in_cell (hj : j < N) (lo : (j : ℝ) ≤ s) (hi : s < (j : ℝ)+1) :
    idx N s = j := by
  have eq := Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) lo) |>.mpr ⟨lo,hi⟩
  exact (congrArg (fun k => min k (N-1)) eq).trans (min_eq_left (by omega))

variable {E : Type*}

def glue (N : ℕ) (f : ℕ → ℝ → E) (s : ℝ) := f (idx N s) (frac N s)

theorem on_cell {f : ℕ → ℝ → E} (hi : i < N)
    (join : ∀ k < i, f k 1 = f (k+1) 0)
    (hj : j ≤ i) (lo : (j : ℝ) ≤ s) (up : s ≤ (j : ℝ)+1)
    (last : s = (i : ℝ)+1 → i+1 = N) :
    glue N f s = f j (s-j) := by
  unfold glue frac
  rcases up.eq_or_lt with h|h
  · subst s
    rcases lt_or_eq_of_le hj with lt|rfl
    · rw [in_cell (show j+1 < N by omega) (by simp : (↑(j+1 : ℕ) : ℝ) ≤ j+1)
        (by push_cast; linarith)]
      simp [← join j lt]
    · have e := last rfl
      subst N
      have eq : idx (j+1) ((j:ℝ)+1) = j := by
        rw [idx, Nat.add_sub_cancel,min_eq_right]
        exact (Nat.le_floor (by simp))
      rw [eq]
  · rw [in_cell (hj.trans_lt hi) lo h]

theorem joined [NormedAddCommGroup E] [NormedSpace ℝ E] {f df : ℕ → ℝ → E} (hi : i < N)
    (join : ∀ k < i, f k 1 = f (k+1) 0)
    (d : ∀ k s, HasDerivAt (fun u => f k (u-k)) (df k (s-k)) s)
    (ht : t ≤ N) (stop : idx N t ≤ i) :
    ContinuousOn (glue N f) (Icc 0 t) ∧
    ∀ s ∈ Ico 0 t, HasDerivWithinAt (glue N f) (glue N df s) (Ici s) s := by
  have endpt : t ≤ (i:ℝ)+1 := (upper ht).trans (by gcongr)
  have last (s) (hs : s ≤ t) (eq : s = (i:ℝ)+1) : i+1 = N := by
    by_contra h
    have bad : idx N s = i+1 := in_cell (by omega) (by push_cast; linarith)
      (by push_cast; linarith)
    have := (mono N hs).trans stop
    omega
  constructor
  · have cell (j) (hj : j ≤ i) :
        ContinuousOn (glue N f) (Icc (j:ℝ) (j+1) ∩ Icc 0 t) := by
      apply (show Continuous (fun s => f j (s-j)) from
        continuous_iff_continuousAt.mpr fun s => (d j s).continuousAt).continuousOn.congr
      intro s hs
      exact on_cell hi join hj hs.1.1 hs.1.2 (last s hs.2.2)
    have part (j) (hj : j ≤ i) :
        ContinuousOn (glue N f) (Icc 0 ((j:ℝ)+1) ∩ Icc 0 t) := by
      induction j with
      | zero => simpa using cell 0 hj
      | succ j ih =>
        have h := (ih (by omega)).union_of_isClosed (cell (j+1) hj)
          (isClosed_Icc.inter isClosed_Icc) (isClosed_Icc.inter isClosed_Icc)
        rw [← union_inter_distrib_right,Nat.cast_add,Nat.cast_one,
          Icc_union_Icc_eq_Icc (by positivity) (by linarith)] at h
        simpa using h
    exact (part i le_rfl).mono (subset_inter (Icc_subset_Icc_right endpt) Subset.rfl)
  · intro s hs
    have lo := lower N hs.1
    have up : s < (idx N s : ℝ)+1 := by
      unfold idx
      rw [Nat.cast_min,← min_add_add_right]
      refine lt_min (Nat.lt_floor_add_one _) ((hs.2.trans_le ht).trans_le ?_)
      exact_mod_cast (by omega : N ≤ N-1+1)
    apply (d (idx N s) s).hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ le_rfl
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds up)] with u hu h
    simp only [glue,frac,in_cell (index (by omega : 0 < N) s) (lo.trans hu) h]

theorem clock [NormedAddCommGroup E] [NormedSpace ℝ E] {f df : ℕ → ℝ → E}
    (hi : i < N) (join : ∀ k < i, f k 1 = f (k+1) 0)
    (d : ∀ k s, HasDerivAt (fun u => f k (u-k)) (df k (s-k)) s)
    (ha : 0 < a) (ht : t*a ≤ N) (stop : idx N (t*a) ≤ i) :
    ContinuousOn (fun s => glue N f (s*a)) (Icc 0 t) ∧
    ∀ s ∈ Ico 0 t, HasDerivWithinAt (fun y => glue N f (y*a))
      (a • glue N df (s*a)) (Ici s) s := by
  obtain ⟨c,h⟩ := joined hi join d ht stop
  refine ⟨c.comp (continuous_id.mul continuous_const).continuousOn
    (fun s hs => ⟨mul_nonneg hs.1 ha.le,mul_le_mul_of_nonneg_right hs.2 ha.le⟩),?_⟩
  intro s hs
  have m : HasDerivAt (fun y => y*a) a s := by simpa using (hasDerivAt_id' s).mul_const a
  exact (h _ ⟨mul_nonneg hs.1 ha.le,mul_lt_mul_of_pos_right hs.2 ha⟩).scomp s
    (m.hasDerivWithinAt (s := Ici s)) (fun _ hu => mul_le_mul_of_nonneg_right hu ha.le)

/-- Mapping matrices to operators once by a continuous linear map lets
entrywise polynomial derivatives pass through without a regularity premise. -/
abbrev Mat := Coord → Coord → ℝ
def op : Mat →L[ℝ] Op :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => (Matrix.of A).mulVecLin.toContinuousLinearMap
      map_add' := by
        intro A B
        ext x i
        simp [Matrix.mulVec,dotProduct,add_mul,Finset.sum_add_distrib]
      map_smul' := by
        intro c A
        ext x i
        simp [Matrix.mulVec,dotProduct,mul_assoc,mul_add,Finset.mul_sum] }

theorem apply_op (A : Mat) (x : Z) (i : Coord) : op A x i = ∑ j, A i j * x j := rfl

theorem op_bound (A : Op) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ x i, |A x i| ≤ b * ‖x‖) : ‖A‖ ≤ b := by
  apply ContinuousLinearMap.opNorm_le_bound _ hb
  intro x
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => by
    rw [Real.norm_eq_abs]; exact h x i

theorem matrix_bound (A : Mat) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ i j, |A i j| ≤ b / 21) : ‖op A‖ ≤ b := by
  apply op_bound _ _ hb
  intro x i
  rw [apply_op]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply (Finset.sum_le_sum (g := fun _ => b / 21 * ‖x‖) ?_).trans
  · simp [Coord,Physical,Body]; linarith
  intro j _
  rw [abs_mul]
  apply mul_le_mul (h i j) _ (abs_nonneg _) (by positivity)
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm _ _

end ThreeBody.BlockMesh

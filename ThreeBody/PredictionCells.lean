module

public import ThreeBody.PredictionInterval
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-73. A bound on the exact one-cell IVPs suffices for confinement
even if the winning trial uses a different partition and different cores. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc BlockCheck Spatial Spatial.Clip Set

private theorem smooth (m : Body → ℝ) (a : ℝ) :
    ContDiff ℝ 1 (fun z : Z => a • field m z) := by
  change ContDiff ℝ 1 ((fun _ : Z => a) • field m)
  apply contDiff_const.smul
  apply contDiff_pi.mpr
  rintro ((⟨i,k⟩|⟨i,k⟩)|e)
  · simp only [field,BlockArc.vel]; fun_prop
  · simp only [field,pos]
    apply ContDiff.sum
    intro j _
    split <;> fun_prop
  · simp only [field,pos,BlockArc.vel]; fun_prop

private theorem unique_cell {f : Z → Z} (hf : ContDiff ℝ 1 f)
    {z w : ℝ → Z} {u : ℝ} (hu : 0 ≤ u)
    (dz : ∀ s ∈ Icc 0 u, HasDerivAt z (f (z s)) s)
    (dw : ∀ s ∈ Icc 0 u, HasDerivAt w (f (w s)) s)
    (start : z 0 = w 0) : z u = w u := by
  have cz : ContinuousOn z (Icc 0 u) := fun s hs => (dz s hs).continuousAt.continuousWithinAt
  have cw : ContinuousOn w (Icc 0 u) := fun s hs => (dw s hs).continuousAt.continuousWithinAt
  have compact := (isCompact_Icc.image_of_continuousOn cz).union
    (isCompact_Icc.image_of_continuousOn cw)
  obtain ⟨K,lip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact compact
    hf.locallyLipschitz.locallyLipschitzOn
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => f) (s := fun _ =>
    z '' Icc 0 u ∪ w '' Icc 0 u) (fun _ _ => lip)
    cz (fun s hs => (dz s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (fun s hs => Or.inl ⟨s,Ico_subset_Icc_self hs,rfl⟩)
    cw (fun s hs => (dw s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (fun s hs => Or.inr ⟨s,Ico_subset_Icc_self hs,rfl⟩)
    start (right_mem_Icc.mpr hu)

/-- Only the exact mesh starts, in increasing cell time. The physical
direction is carried by the signed step. -/
def Cells (q : Query) (n d : ℕ) (z : ℕ → Z) (R : ℝ) : Prop :=
  z 0 = graph q.input.p q.input.v ∧
  ∀ i < 2^n, ∃ w : ℝ → Z, w 0 = z i ∧ w 1 = z (i+1) ∧ ∀ s ∈ Icc (0:ℝ) 1,
    ‖w s‖ ≤ R ∧ HasDerivAt w (((q.σ / 2^d : ℚ):ℝ) • field q.input.m (w s)) s

variable {q : Query} {n d : ℕ} {z : ℕ → Z} {R : ℝ}

private theorem Cells.bound (cells : Cells q n d z R) {t : ℝ} (ht : 0 ≤ t)
    (le : t ≤ 2^n) {y : ℝ → Z} (start : y 0 = graph q.input.p q.input.v)
    (dy : ∀ s ∈ Icc 0 t, HasDerivAt y (((q.σ / 2^d : ℚ):ℝ) • field q.input.m (y s)) s) :
    ‖y t‖ ≤ R := by
  have step (i : ℕ) (hi : i < 2^n) (init : y i = z i) (u : ℝ)
      (hu : u ∈ Icc (0:ℝ) 1) (endpt : i+u ≤ t) :
      ‖y (i+u)‖ ≤ R ∧ (u = 1 → y (i+u) = z (i+1)) := by
    obtain ⟨w,hw,hw',dw⟩ := cells.2 i hi
    have eq : y (i+u) = w u := by
      apply unique_cell (smooth q.input.m ((q.σ / 2^d : ℚ):ℝ)) (z := fun s => y (i+s)) hu.1
      · intro s hs
        have ds := dy (i+s) ⟨add_nonneg (by positivity) hs.1,
          (add_le_add_right hs.2 _).trans endpt⟩
        simpa using! ds.scomp s ((hasDerivAt_id' s).const_add (i:ℝ))
      · exact fun s hs => (dw s (Icc_subset_Icc_right hu.2 hs)).2
      · simpa using init.trans hw.symm
    rw [eq]
    exact ⟨(dw u hu).1,fun e => e ▸ hw'⟩
  have at_mesh (i : ℕ) (hi : i ≤ 2^n) (it : (i:ℝ) ≤ t) : y i = z i := by
    induction i with
    | zero => simpa using start.trans cells.1.symm
    | succ i ih =>
      push_cast at it ⊢
      exact (step i hi (ih (by omega) (by linarith)) 1 ⟨zero_le_one,le_rfl⟩ it).2 rfl
  let i := min ⌊t⌋₊ (2^n-1)
  have hi : i < 2^n := by
    have : 0 < (2:ℕ)^n := by positivity
    unfold i
    omega
  have it := (Nat.cast_le.mpr (show i ≤ ⌊t⌋₊ from min_le_left ..)).trans (Nat.floor_le ht)
  have last : t ≤ i + (1:ℝ) := by
    by_cases h : ⌊t⌋₊ ≤ 2^n-1
    · simpa [i,min_eq_left h] using (Nat.lt_floor_add_one t).le
    · have eq : i+1 = 2^n := by unfold i; omega
      have e : (i:ℝ)+1 = 2^n := by exact_mod_cast eq
      exact le.trans_eq e.symm
  simpa using (step i hi (at_mesh i hi.le it) (t-i) ⟨by linarith,by linarith⟩ (by linarith)).1

theorem Cells.arc_bound (cells : Cells q n d z R) (date : |q.T| ≤ (2:ℚ)^n / 2^d)
    {x v : Path 3} (arc : Arc q.input x v q.T) : ‖graph (x q.T) (v q.T)‖ ≤ R := by
  let t := |(q.T:ℝ)| * 2^d
  have le : t ≤ 2^n := by
    unfold t
    rw [← le_div_iff₀ (by positivity)]
    simpa using (Rat.cast_le (K := ℝ)).mpr date
  have bound {rev : Bool} {u w : Path 3}
      (flight : Flight (BlockArc.launch q.input rev) u w |(q.T:ℝ)|)
      (sg : (q.σ:ℝ) = sign rev) : ‖trace rev u w |(q.T:ℝ)|‖ ≤ R := by
    let y := fun s : ℝ => trace rev u w (s / 2^d)
    have init : y 0 = graph q.input.p q.input.v := by simp [y,trace_start flight]
    have endpt : y t = trace rev u w |(q.T:ℝ)| := by simp [y,t]
    rw [← endpt]
    apply cells.bound (by unfold t; positivity) le init
    intro s hs
    have ds := trace_deriv flight (t := s / 2^d) ⟨div_nonneg hs.1 (by positivity),
      (div_le_iff₀ (by positivity)).mpr hs.2⟩
    rw [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,sg]
    simpa only [y,smul_smul,div_eq_inv_mul,mul_one] using!
      ds.scomp s ((hasDerivAt_id' s).div_const ((2:ℝ)^d))
  by_cases h : (q.T:ℝ) < 0
  · have f := (arc_iff (neg_nonneg.mpr h.le)).mp arc.reverse
    rw [← abs_of_neg h] at f
    have neg : q.T < 0 := by exact_mod_cast h
    simpa [trace,sign,abs_of_neg h] using bound (rev := true) f (by simp [Query.σ,sign,neg])
  · have f := (arc_iff (le_of_not_gt h)).mp arc
    have nn : ¬q.T < 0 := by exact_mod_cast h
    have fl : Flight q.input x v |(q.T:ℝ)| := by rwa [abs_of_nonneg (le_of_not_gt h)]
    simpa [trace,sign,abs_of_nonneg (le_of_not_gt h)] using
      bound (rev := false) fl (by simp [Query.σ,sign,nn])

end ThreeBody.PredictionTarget

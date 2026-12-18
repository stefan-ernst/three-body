module

public import SpatialKAM.Parity
import LeanPool.FixedSunPlanetaryKAM.Planetary.PlanarTorsion.NormalForm.Remainder
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At each action the angular cell and the closed three-disc domain
are compact. The literal averaged perturbation is C⁶ on a neighborhood.
As in LeanPool's planar remainder proof, restrict to rays; in this
dimension only the diagonal second and fourth derivatives are needed. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS
open KAM.Planetary Set MeasureTheory Metric
open scoped Topology ContDiff

def discs (r : ℝ) : Set (Phase 3) := {z | ∀ j, z.1 j ^ 2 + z.2 j ^ 2 < r ^ 2}

theorem discs_nhds {r : ℝ} (hr : 0 < r) : discs r ∈ 𝓝 0 := by
  have ho : IsOpen (discs r) := by
    unfold discs
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) continuous_const
  exact ho.mem_nhds fun j => by simpa using pow_pos hr 2

private theorem compact_discs {r : ℝ} (hr : 0 < r) : IsCompact (closure (discs r)) := by
  refine (isCompact_closedBall (0 : Phase 3) r).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ isClosed_closedBall)
  intro z hz
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
  constructor <;> apply (pi_norm_le_iff_of_nonneg hr.le).mpr <;> intro j <;>
    rw [Real.norm_eq_abs, abs_le] <;> constructor <;>
    nlinarith [hz j, sq_nonneg (z.1 j), sq_nonneg (z.2 j)]

private theorem ray_mem {r : ℝ} {z : Phase 3} (hz : z ∈ discs r)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : s • z ∈ discs r := by
  intro j
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_add]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity)
    (by nlinarith [hs.1, hs.2])) (hz j)

/-- Finite homogeneous conditions, tested along arbitrary slow directions. -/
def EvenJet (f : Phase 3 → ℝ) :=
  ∀ z : Phase 3, iteratedFDeriv ℝ 2 f 0 (fun _ => z) = 0 ∧
    iteratedFDeriv ℝ 4 f 0 (fun _ => z) = 0

private theorem sixth_bound {r : ℝ} (hr : 0 < r) {f : Phase 3 → ℝ}
    {U : Set (Phase 3)} (ho : IsOpen U) (hu : closure (discs r) ⊆ U)
    (hd : ContDiffOn ℝ 6 f U) (h0 : f 0 = 0)
    (he : f =ᶠ[𝓝 0] fun z => f (-z)) (hj : EvenJet f) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ discs r, |f z| ≤ C * ‖z‖ ^ 6 := by
  have hc : ContinuousOn (iteratedFDeriv ℝ 6 f) (closure (discs r)) :=
    (ContinuousOn.continuousOn_iteratedFDeriv hd ho (by norm_num)).mono hu
  obtain ⟨B, hB⟩ := (compact_discs hr).exists_bound_of_continuousOn hc
  refine ⟨(|B| + 1) / 120, by positivity, fun z hz => ?_⟩
  let F := fun t : ℝ => f (0 + t • z)
  have hm (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : (0 : Phase 3) + s • z ∈ U := by
    rw [zero_add]; exact hu (subset_closure (ray_mem hz hs))
  have hcd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ 6 F s :=
    (hd.contDiffAt (ho.mem_nhds (hm s hs))).comp s
      (contDiffAt_const.add (contDiff_id.smul contDiff_const).contDiffAt)
  have hline (k : ℕ) (hk : k ≤ 6) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      iteratedDerivWithin k F (Icc 0 1) s = iteratedFDeriv ℝ k f (s • z) (fun _ => z) := by
    have hle : (k : ℕ∞ω) ≤ 6 := by exact_mod_cast hk
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      ((hcd s hs).of_le hle) hs, iteratedDeriv_eq_iteratedFDeriv]
    unfold F
    rw [p11cN_iteratedFDeriv_line ho k (hd.of_le hle) 0 z (hm s hs)]
    simp
  have hv (k : ℕ) (hk : k ≤ 5) : iteratedDerivWithin k F (Icc 0 1) 0 = 0 := by
    rw [hline k (by omega) 0 (left_mem_Icc.mpr zero_le_one), zero_smul]
    by_cases hodd : Odd k
    · rw [iteratedFDeriv_odd_eq_zero he hodd]; simp
    have hk' : k = 0 ∨ k = 2 ∨ k = 4 := by
      rw [Nat.odd_iff] at hodd
      omega
    rcases hk' with rfl | rfl | rfl
    · simpa using h0
    · exact (hj z).1
    · exact (hj z).2
  have ht : taylorWithinEval F 5 (Icc 0 1) 0 1 = 0 := by
    rw [taylor_within_apply]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [hv k (by simpa [Nat.lt_succ_iff] using hk), smul_zero]
  have hb : ∀ s ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin (5+1) F (Icc 0 1) s‖ ≤
      (|B| + 1) * ‖z‖ ^ 6 := by
    intro s hs
    rw [hline 6 le_rfl s hs]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right
      ((hB _ (subset_closure (ray_mem hz hs))).trans (by linarith [le_abs_self B])) (by positivity)
  have hF : ContDiffOn ℝ (5+1 : ℕ) F (Icc 0 1) := fun s hs => (hcd s hs).contDiffWithinAt
  have H := taylor_mean_remainder_bound hF (x := 1) (right_mem_Icc.mpr zero_le_one) hb
  rw [ht, sub_zero, show F 1 = f z by simp [F], Real.norm_eq_abs] at H
  refine H.trans (le_of_eq ?_)
  norm_num [Nat.factorial]
  ring

namespace Change
variable (N : Change)

/-- The mean of the actual composed perturbation is smooth even across
the boundary of the small discs. No differentiation of a formal average. -/
theorem smooth_average {I : Fast} (hI : I ∈ box N.l N.u) :
    ∃ U : Set (Phase 3), IsOpen U ∧ closure (discs N.r) ⊆ U ∧
      ContDiffOn ℝ 6 (fun z : Phase 3 =>
        secularAverage (fun _ => perturbation ∘ N.ψ) 0 I z.1 z.2) U := by
  let A := fun w : Phase 3 × Fast => assemble I w.2 w.1.1 w.1.2
  let F := fun z : Phase 3 => fun t : Fast => perturbation (N.ψ (A (z, t)))
  have ha : ContDiff ℝ ω A := by
    unfold A assemble
    refine ContDiff.prodMk (contDiff_pi.mpr fun i => ?_) (contDiff_pi.mpr fun i => ?_)
    · induction i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right] <;> fun_prop
    · induction i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right] <;> fun_prop
  have hm (t : Fast) : MapsTo (fun z => A (z, t)) (closure (discs N.r))
      (closure (tube (box N.l N.u) N.r)) :=
    MapsTo.closure (fun _ hz => assemble_mem_tube hI hz t)
      (ha.continuous.comp (continuous_id.prodMk continuous_const))
  have hs : closure (discs N.r) ×ˢ SecularForm.cell 2 ⊆
      {w | AnalyticAt ℝ (Function.uncurry F) w} := by
    intro w hw
    have hx : A w ∈ closure (tube (box N.l N.u) N.r) := hm w.2 hw.1
    exact (N.window.analytic _ (N.into hx)).comp (f := N.ψ ∘ A)
      ((N.analytic _ hx).comp (ha.contDiffAt.analyticAt))
  obtain ⟨U, V, ho, _, hu, hv, hsub⟩ := generalized_tube_lemma
    (compact_discs N.pos) SecularForm.isCompact_cell (isOpen_analyticAt ℝ (Function.uncurry F)) hs
  have hc : ContDiffOn ℝ 6 (Function.uncurry F) (U ×ˢ SecularForm.cell 2) := by
    intro x hx
    have han : AnalyticAt ℝ (Function.uncurry F) x := hsub ⟨hx.1, hv hx.2⟩
    exact han.contDiffAt.contDiffWithinAt
  have hi := ContDiffOn.parametric_integral (𝕜 := ℝ) (μ := volume) (f := F)
    (n := 6) ho SecularForm.isCompact_cell (Set.Subset.refl _) hc
    SecularForm.isCompact_cell.measure_lt_top.ne
  exact ⟨U, ho, hu, contDiffOn_const.mul hi⟩

def residual (I : Fast) (ν : Slow) (B : Matrix (Fin 3) (Fin 3) ℝ) (z : Phase 3) :=
  N.normalizedPotential I z.1 z.2 - jet (N.normalizedPotential I 0 0) ν B z.1 z.2

theorem remainder {I : Fast} (hI : I ∈ box N.l N.u) (ν : Slow) (B : Matrix (Fin 3) (Fin 3) ℝ)
    (hj : EvenJet (N.residual I ν B)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ discs N.r, |N.residual I ν B z| ≤ C * ‖z‖ ^ 6 := by
  obtain ⟨U, ho, hu, hd⟩ := N.smooth_average hI
  let f := fun z : Phase 3 => secularAverage (fun _ => perturbation ∘ N.ψ) 0 I z.1 z.2 -
    recoilMean I - jet (N.normalizedPotential I 0 0) ν B z.1 z.2
  have hc : ContDiffOn ℝ 6 f U := by
    refine (hd.sub contDiffOn_const).sub ?_
    unfold jet oscillatorAction
    fun_prop
  have eq (z : Phase 3) (hz : z ∈ discs N.r) : f z = N.residual I ν B z := by
    unfold f residual
    rw [N.average hI hz, add_sub_cancel_right]
  have ev : ∀ᶠ z in 𝓝 0, z ∈ discs N.r := discs_nhds N.pos
  have heq : f =ᶠ[𝓝 0] N.residual I ν B := ev.mono eq
  have h0 : f 0 = 0 := by
    rw [heq.eq_of_nhds]
    simp [residual, jet, oscillatorAction]
  have he : f =ᶠ[𝓝 0] fun z => f (-z) := by
    refine ev.mono fun z hz => ?_
    have hn : -z ∈ discs N.r := fun j => by simpa using hz j
    change f z = f (-z)
    rw [eq z hz, eq (-z) hn]
    simp [residual, N.even hI hz, jet, oscillatorAction]
  have hj' : EvenJet f := by
    intro z
    rw [(heq.iteratedFDeriv ℝ 2).eq_of_nhds, (heq.iteratedFDeriv ℝ 4).eq_of_nhds]
    exact hj z
  obtain ⟨C, hp, hb⟩ := sixth_bound N.pos ho hu hc h0 he hj'
  exact ⟨C, hp, fun z hz => by rw [← eq z hz]; exact hb z hz⟩

end Change
end SpatialKAM.RPS

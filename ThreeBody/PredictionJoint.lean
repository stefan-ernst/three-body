module

public import ThreeBody.PredictionGround
public import ThreeBody.LaunchVariation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-73. Insert a continuous time parameter in the signed Lie series.
Both initial point and time vary on the same complex neighborhood. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc BlockLearn Metric Filter Topology Set MvPolynomial
open Chart (CZ)

def joint (m : Body → ℚ) (h : ℚ) (x : ℂ × CZ) : CZ :=
  fun i => ∑' n, x.1^n * eval₂Hom Complex.ofRealHom x.2 (Cell.poly m h n i)

def slice (m : Body → ℚ) (h : ℚ) (x : ℝ × Z) : Z :=
  fun i => ∑' n, x.1^n * eval x.2 (Cell.poly m h n i)

variable {m : Body → ℚ} {h : ℚ} {R : ℝ}

theorem joint_real (t : ℝ) (x : Z) :
    joint m h (t,Chart.embed x) = Chart.embed (slice m h (t,x)) := by
  funext i
  simp [joint,slice,Complex.ofReal_tsum,Cell.poly_real]

@[simp] theorem slice_one (x : Z) : slice m h (1,x) = realStep m h x := by
  funext i; simp [slice,realStep]

@[simp] theorem slice_zero (x : Z) : slice m h (0,x) = x := by
  funext i
  rw [slice,tsum_eq_single 0]
  · simp [Cell.poly]
  · intro n hn; simp [zero_pow hn]

theorem joint_term (safe : Cell.Safe m h R) {y : ℂ × CZ} {r : ℝ}
    (ht : ‖y.1‖ ≤ r) (hx : ‖y.2‖ ≤ R) (i : Coord) (n : ℕ) :
    ‖y.1^n * eval₂Hom Complex.ofRealHom y.2 (Cell.poly m h n i)‖ ≤ R * (r/4)^n := by
  rw [norm_mul,norm_pow]
  apply (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ht n)
    ((CellLie.eval_box_hom Complex.ofRealHom (fun b => by simp) safe.1 hx _).trans
      (safe.small.weighted i n)) (norm_nonneg _)
      (pow_nonneg ((norm_nonneg _).trans ht) n)).trans_eq
  rw [mul_left_comm,← mul_pow,mul_one_div]

theorem joint_disk (safe : Cell.Safe m h R) {t : ℂ} (ht : ‖t‖ ≤ 2)
    {x : CZ} (small : ‖x‖+1 ≤ R) :
    AnalyticAt ℂ (joint m h) (t,x) := by
  have hr := zero_le_one.trans safe.1
  refine analyticAt_pi_iff.mpr fun i => ?_
  apply analytic_series (f := fun n (y : ℂ × CZ) =>
    y.1^n * eval₂Hom Complex.ofRealHom y.2 (Cell.poly m h n i))
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).mul_left R)
    (fun _ => by positivity)
  · intro n y _
    exact (analyticAt_fst.pow n).mul ((Cell.poly_hol _ y.2).comp (f := Prod.snd) analyticAt_snd)
  intro n y hy
  obtain ⟨first,second⟩ := norm_prod_le_iff.mp (mem_closedBall_iff_norm.mp hy)
  change ‖y.1 - t‖ ≤ 1 at first
  change ‖y.2 - x‖ ≤ 1 at second
  exact joint_term safe (y := y) (by linarith [norm_le_norm_sub_add y.1 t])
    (by linarith [norm_le_norm_sub_add y.2 x]) i n

theorem joint_hol (safe : Cell.Safe m h R) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    {x : Z} (small : ‖x‖+1 ≤ R) :
    AnalyticAt ℂ (joint m h) (t,Chart.embed x) :=
  joint_disk safe (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]; linarith [ht.2])
    (by rwa [Chart.norm_embed])

theorem slice_smooth (safe : Cell.Safe m h R) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    {x : Z} (small : ‖x‖+1 ≤ R) :
    ContDiffAt ℝ 2 (slice m h) (t,x) := by
  let E := fun p : ℝ × Z => ((p.1:ℂ),Chart.embed p.2)
  have smooth : ContDiff ℝ 2 E := by
    unfold E
    refine ContDiff.prodMk ?_ (contDiff_pi.mpr fun j => ?_)
    · exact Complex.ofRealCLM.contDiff.comp contDiff_fst
    · exact Complex.ofRealCLM.contDiff.comp ((contDiff_apply ℝ (fun _ : Coord => ℝ) j).comp
        (contDiff_snd (E := ℝ)))
  have hol : AnalyticAt ℂ (joint m h) (E (t,x)) := joint_hol safe ht small
  have comp := ((hol.restrictScalars (𝕜 := ℝ)).contDiffAt (n := 2)).comp (t,x)
    smooth.contDiffAt
  refine contDiffAt_pi' fun i => ?_
  have real := Complex.reCLM.contDiff.contDiffAt.comp (t,x) (contDiffAt_pi.mp comp i)
  simpa [Function.comp_def,E,joint_real] using real

end ThreeBody.PredictionTarget

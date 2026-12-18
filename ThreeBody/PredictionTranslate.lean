module

public import ThreeBody.PredictionStrip
public import ThreeBody.PredictionGerm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-73. The complex phase center follows the exact signed series
for arbitrarily many cells. This does not assume a complex IVP. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc BlockLearn Metric Filter Topology Set
open Chart (CZ)

def Turns (μ : ℚ) (K : Five → Relative) (w : Five) : Prop :=
  ∀ θ, Solves (fun j => (masses μ j:ℝ)) univ
    (fun t => absolute μ (K (θ+t • w) 0)) (fun t => absolute μ (K (θ+t • w) 1))

namespace Strip
variable {μ h : ℚ} {k : ℕ} {K : Five → Relative} {w : Five} {r : ℝ}
  {F : Five → CTrack → CZ} (s : Strip (angles μ k K) r F)
include s

theorem margin (θ : Five) {v} (hv : v ∈ ball 0 r) :
    ‖(2:ℂ)^k • F θ v‖ ≤ 2^k * (3/4:ℝ) := by
  rw [norm_smul,norm_pow,Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left (s.cap θ v hv) (by positivity)

theorem real_bound (θ : Five) : ‖reference μ (K θ)‖ ≤ 2^k := by
  have e := s.margin θ (mem_ball_self s.pos)
  have eq : F θ 0 = inputPoint k (reference μ (K θ)) := by
    have zero : Chart.embed (0:Five) = 0 := by funext i; simp
    simpa only [zero,add_zero,angles,inputPoint] using (s.real θ).self_of_nhds
  rw [eq] at e
  change ‖longMap (masses μ) 0 k 0 (inputPoint k (reference μ (K θ)))‖ ≤ _ at e
  rw [longMap_real,Chart.norm_embed,samples,Function.iterate_zero_apply] at e
  exact e.trans (mul_le_of_le_one_right (by positivity) (by norm_num))

theorem shift (turn : Turns μ K w) (safe : Cell.Safe (masses μ) h (2^k+1)) (θ : Five)
    {v} (hv : v ∈ ball 0 r) :
    complexStep (masses μ) h ((2:ℂ)^k • F θ v) = (2:ℂ)^k • F (θ+(h:ℝ) • w) v := by
  let X := fun t z => (2:ℂ)^k • F t z
  have hol (t) : AnalyticOnNhd ℂ (X t) (ball 0 r) :=
    fun z hz => (show AnalyticAt ℂ (fun _ : CTrack => (2:ℂ)^k) z from analyticAt_const).smul
      (s.hol t z hz)
  have next : AnalyticOnNhd ℂ (complexStep (masses μ) h ∘ X θ) (ball 0 r) := by
    intro z hz
    have small : ‖X θ z‖ ≤ 2^k :=
      (s.margin θ hz).trans (mul_le_of_le_one_right (by positivity) (by norm_num))
    exact (step_analytic safe (add_le_add_left small 1)).comp (hol θ z hz)
  refine phase_identity s.pos next (hol _) ?_ hv
  filter_upwards [s.real θ,s.real (θ+(h:ℝ) • w)] with y hy ht
  have eq := sample_orbit safe (turn (θ+y)) (fun t => s.real_bound _) 1
  simp only [Nat.cast_one,one_mul,zero_smul,add_zero] at eq
  simp only [Function.comp_apply,X,hy,ht,add_right_comm θ ((h:ℝ) • w) y]
  change longMap (masses μ) h k 1 (inputPoint k (reference μ (K (θ+y)))) =
    longMap (masses μ) h k 0 (inputPoint k (reference μ (K (θ+y+(h:ℝ) • w))))
  rw [longMap_real,longMap_real]
  exact congrArg Chart.embed eq

theorem translate (turn : Turns μ K w) (safe : Cell.Safe (masses μ) h (2^k+1))
    (θ : Five) {v} (hv : v ∈ ball 0 r) (i : ℕ) :
    longMap (masses μ) h k i (F θ v) = (2:ℂ)^k • F (θ+((i:ℝ)*h) • w) v := by
  induction i with
  | zero => simp [longMap]
  | succ i ih =>
    rw [longMap,Function.iterate_succ_apply',← longMap,ih,s.shift turn safe _ hv]
    rw [Nat.cast_succ,add_mul,one_mul,add_smul,add_assoc]

theorem centers (turn : Turns μ K w) {θ : Five} {G : CTrack → CZ}
    (g : ExtendsPhase (angles μ k K) θ G) :
    ∀ᶠ u in 𝓝 (Chart.embed θ), ∀ h : ℚ, Cell.Safe (masses μ) h (2^k+1) →
      ∀ i, ‖longMap (masses μ) h k i (G u)‖ ≤ 2^k * (3/4:ℝ) := by
  filter_upwards [s.unique g,ball_mem_nhds (Chart.embed θ) s.pos] with u eq hu
  have mem : u - Chart.embed θ ∈ ball 0 r := by rwa [mem_ball_zero_iff,← dist_eq_norm]
  intro h safe i
  rw [eq,s.translate turn safe _ mem]
  exact s.margin _ mem

end Strip
end ThreeBody.PredictionTarget

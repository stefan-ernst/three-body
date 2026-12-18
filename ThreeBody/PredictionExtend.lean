module

public import ThreeBody.PredictionSeries
public import ThreeBody.ChartMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! TB-73. Local complex extension of real analytic coordinate maps.
Expand the multilinear forms before summing, allowing a dimension
loss in the radius. No globally defined complex chart is needed. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open Metric Finset Filter Topology
open scoped NNReal

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] {j : ℕ}

private def extendTerm (A : (ι → ℝ) [×j]→L[ℝ] ℝ) (z : ι → ℂ) : ℂ :=
  ∑ b : Fin j → ι, (∏ i, z (b i)) * (A (fun i => Pi.single (b i) 1) : ℂ)

private theorem term_real (A : (ι → ℝ) [×j]→L[ℝ] ℝ) (x : ι → ℝ) :
    extendTerm A (Chart.embed x) = (A (fun _ => x) : ℂ) := by
  have exp : ∑ i, x i • (Pi.single i 1 : ι → ℝ) = x := by
    funext k
    simp [Pi.single_apply,mul_ite]
  have eq := A.map_sum (α := fun _ => ι) (fun _ i => x i • (Pi.single i 1 : ι → ℝ))
  simp only [exp] at eq
  rw [eq,Complex.ofReal_sum,extendTerm]
  refine sum_congr rfl fun b _ => ?_
  rw [A.map_smul_univ (fun i => x (b i)) (fun i => Pi.single (b i) 1)]
  simp

private theorem term_bound (A : (ι → ℝ) [×j]→L[ℝ] ℝ) {s : ℝ} {z : ι → ℂ}
    (hz : ‖z‖ ≤ s) :
    ‖extendTerm A z‖ ≤ ‖A‖ * (Fintype.card ι * s)^j := by
  have hs := (norm_nonneg _).trans hz
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Fin j → ι, s^j * ‖A‖ := by
      refine sum_le_sum fun b _ => ?_
      rw [norm_mul,Complex.norm_real,norm_prod]
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · simpa using prod_le_prod₀ (s := (univ : Finset (Fin j)))
          (fun i _ => norm_nonneg (z (b i))) (fun i _ => (norm_le_pi_norm z (b i)).trans hz)
      · simpa [Pi.norm_single] using A.le_opNorm (fun i => Pi.single (b i) 1)
    _ = _ := by simp [mul_pow,mul_comm,mul_left_comm,mul_assoc]

private theorem extend_scalar {f : (ι → ℝ) → ℝ} {x : ι → ℝ} (hf : AnalyticAt ℝ f x) :
    ∃ F : (ι → ℂ) → ℂ, AnalyticAt ℂ F (Chart.embed x) ∧
      ∀ᶠ y in 𝓝 x, F (Chart.embed y) = (f y : ℂ) := by
  obtain ⟨p,R,h⟩ := hf
  obtain ⟨r,hr,lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h.r_pos
  have rp : 0 < (r:ℝ) := by exact_mod_cast hr
  let s := (r:ℝ) / (Fintype.card ι + 1 : ℝ)
  have sp : 0 < s := by unfold s; positivity
  have room : Fintype.card ι * s ≤ (r:ℝ) := by
    apply (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) sp.le).trans
    unfold s
    rw [mul_div_cancel₀ _ (by positivity)]
  let g := fun z : ι → ℂ => ∑' n, extendTerm (p n) ((s:ℂ) • z)
  have hol : AnalyticAt ℂ g 0 := by
    apply analytic_series (f := fun n z => extendTerm (p n) ((s:ℂ) • z))
      (p.summable_norm_mul_pow (lt.trans_le h.r_le)) (fun _ => by positivity)
    · intro n z _
      unfold extendTerm
      refine univ.analyticAt_fun_sum fun b _ => AnalyticAt.mul ?_ analyticAt_const
      refine univ.analyticAt_fun_prod fun i _ => ?_
      exact analyticAt_const.mul ((ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : ι => ℂ) (b i)).analyticAt z)
    · intro n z hz
      have small : ‖(s:ℂ) • z‖ ≤ s := by
        rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos sp]
        exact mul_le_of_le_one_right sp.le (mem_closedBall_zero_iff.mp hz)
      exact (term_bound (p n) small).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) room n) (norm_nonneg _))
  let t := fun z : ι → ℂ => (s:ℂ)⁻¹ • (z - Chart.embed x)
  refine ⟨g ∘ t,AnalyticAt.comp (by simpa [t] using hol : AnalyticAt ℂ g (t (Chart.embed x)))
    (by unfold t; fun_prop),?_⟩
  filter_upwards [ball_mem_nhds x rp] with y hy
  have mem : y-x ∈ eball (0 : ι → ℝ) R :=
    eball_subset_eball lt.le (by rwa [eball_coe,mem_ball_zero_iff,← dist_eq_norm])
  have sum := h.hasSum mem
  rw [add_sub_cancel] at sum
  have cancel : (s:ℂ) • t (Chart.embed y) = Chart.embed (y-x) := by
    rw [Chart.embed_sub]
    exact smul_inv_smul₀ (by exact_mod_cast sp.ne' : (s:ℂ) ≠ 0) _
  simp only [Function.comp_apply,g,cancel,term_real,← Complex.ofReal_tsum,sum.tsum_eq]

theorem extend_real [Fintype κ] {f : (ι → ℝ) → κ → ℝ} {x : ι → ℝ}
    (hf : AnalyticAt ℝ f x) :
    ∃ F : (ι → ℂ) → κ → ℂ, AnalyticAt ℂ F (Chart.embed x) ∧
      ∀ᶠ y in 𝓝 x, F (Chart.embed y) = Chart.embed (f y) := by
  choose F hol eq using fun i => extend_scalar (analyticAt_pi_iff.mp hf i)
  refine ⟨fun z i => F i z,analyticAt_pi_iff.mpr hol,?_⟩
  exact (eventually_all.mpr eq).mono fun _ h => funext h

end ThreeBody.PredictionTarget

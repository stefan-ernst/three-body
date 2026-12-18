module

public import SpatialKAM.ProjectedGram
import Mathlib.Tactic.Positivity

/-! TB-73. The Newtonian inclination jet now needs only a single
nonsingular action. Two mixed limits suffice to produce one. -/
@[expose] public noncomputable section
namespace SpatialKAM.RPS.Projected
open KAM.Planetary Gram Filter Set Topology
open scoped ContDiff

variable {I : Fast}

theorem analytic_tilt (hi : ∀ i, 0 < I i) (ha : unitPlanets.axes I ∈ p11cAxes)
    (i : Fin 7) : AnalyticAt ℝ (fun J => tilt J i) I := by
  have gap : I 0^2 < I 1^2 := by
    simpa [PlanarData.axes,PlanarData.kappa,unitPlanets] using ha.2
  have h₀ := hi 0
  have h₁ := hi 1
  have h (j : Fin 2) : AnalyticAt ℝ (fun J : Fast => J j) I :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).analyticAt _
  have hl {s : ℝ} (hs : 0 < s) (k : ℕ) : AnalyticAt ℝ
      (fun J : Fast => SecularForm.laplaceDef s k (J 0^2 / J 1^2)) I :=
    (SecularForm.analyticOnNhd_laplace_def hs k _
      ⟨div_pos (pow_pos h₀ _) (pow_pos h₁ _),(div_lt_one (pow_pos h₁ _)).mpr gap⟩).comp
        (f := fun J : Fast => J 0^2 / J 1^2)
        (((h 0).pow 2).div ((h 1).pow 2) (pow_ne_zero _ h₁.ne'))
  have hs : AnalyticAt ℝ Ray.scale I := by
    unfold Ray.scale relativeCoeff
    exact ((analyticAt_const.mul ((h 0).add (h 1))).sub analyticAt_const).div
      ((analyticAt_const.mul (h 0)).mul (h 1)) (by change 4 * I 0 * I 1 ≠ 0; positivity)
  have hf : AnalyticAt ℝ Ray.firstMode I := by
    have h3 := hl (s := 3/2) (by norm_num) 1
    unfold Ray.firstMode
    exact ((((h 0).pow 2).mul ((h 1).pow 2)).mul
      ((((h 1).pow 2).pow 3).inv (pow_ne_zero _ (pow_ne_zero _ h₁.ne')))).mul h3
  have hv : AnalyticAt ℝ Ray.vertical I := by
    have h5 := hl (s := 5/2) (by norm_num) 0
    have h7 := hl (s := 5/2) (by norm_num) 2
    unfold Ray.vertical fifthMode
    have h8 : AnalyticAt ℝ (fun J : Fast => ((J 1 ^ 2) ^ 5)⁻¹) I :=
      (((h 1).pow 2).pow 5).inv (pow_ne_zero _ (pow_ne_zero _ h₁.ne'))
    have h9 : AnalyticAt ℝ (fun J : Fast => -Ray.firstMode J / (2 * J 0 * J 1)) I :=
      hf.neg.div ((analyticAt_const.mul (h 0)).mul (h 1))
        (by change 2 * I 0 * I 1 ≠ 0; positivity)
    exact h9.sub ((analyticAt_const.mul
      ((hs.mul (((h 0).pow 2).mul ((h 1).pow 2))).pow 2)).mul
        (h8.mul (h5.add (h7.div analyticAt_const (by norm_num)))))
  have hc (j : Fin 2) : AnalyticAt ℝ (fun J => col J j) I :=
    AnalyticAt.pi (f := fun k J => col J j k) fun k =>
      (p11c_frame_analyticAt _ unit_valid ha k j).comp (p11c_axes_map_analyticAt _ unit_valid I)
  have hq (b : Bool) {v : Fast → Fast} (hv : AnalyticAt ℝ v I) :
      AnalyticAt ℝ (fun J => Q J b (v J)) I := by
    have hp : AnalyticAt ℝ (fun J => pack b (v J)) I := by
      cases b <;> simp only [pack,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
    have he : AnalyticAt ℝ (fun J => Hessian J axis (pack b (v J)) (pack b (v J))) I := by
      have hd : ContDiffAt ℝ ω (fun J => Hessian J axis) I :=
        (analytic_hessian hi gap axis).contDiffAt
      exact ((hd.clm_apply hp.contDiffAt).clm_apply hp.contDiffAt).analyticAt
    have hj (j : Fin 2) : AnalyticAt ℝ (fun J => v J j) I :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).analyticAt _).comp hv
    have hk (j : Fin 2) : AnalyticAt ℝ (fun J => v J j ^ 2 / (8 * J j ^ 2)) I :=
      ((hj j).pow 2).div (analyticAt_const.mul ((h j).pow 2))
        (by change 8 * I j ^ 2 ≠ 0; have := hi j; positivity)
    unfold Q
    exact (hs.mul (he.div analyticAt_const (by norm_num))).add (((hk 0).add (hk 1)).mul hf)
  have he (b j) : AnalyticAt ℝ (fun J => entry J b j) I := hq b (hc j)
  have hx (b) : AnalyticAt ℝ (fun J => cross J b) I :=
    ((hq b ((hc 0).add (hc 1))).sub (he b 0)).sub (he b 1)
  fin_cases i <;> simp [tilt] <;> fun_prop

theorem near (hp : 0 < I 0) (hg : 4 * I 0 < I 1) :
    ∀ᶠ J in 𝓝 I, ∀ z,
      iteratedDeriv 2 (Ray.coeff J (rotated J z)) 0 / 2 = inclination (tilt J) z := by
  obtain ⟨l,u,r,hi,_,W,_⟩ := Generator.shrink hp hg
    (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
  have ho : IsOpen (box l u) := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  exact (ho.eventually_mem hi).mono fun _ hj => expansion W hj

def MixedLimits : Prop :=
  Tendsto (fun t => lastColumn (tilt (path t)) 0 / t^2) (𝓝[>] 0) (𝓝 3) ∧
  Tendsto (fun t => lastColumn (tilt (path t)) 1 / t^3) (𝓝[>] 0) (𝓝 (9/4))

theorem quarticStep (h : MixedLimits) : Nonempty QuarticStep := by
  have hl : Limits tilt := ⟨h.1,h.2,vertical⟩
  have ha : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, AnalyticAt ℝ (fun J => tilt J i) (path t) := by
    filter_upwards [small] with t ht
    apply analytic_tilt _ ht.2.2
    intro j; fin_cases j
    · exact ht.1
    · exact one_pos
  obtain ⟨A⟩ := hl.realization ha (small.mono fun _ ht => near ht.1 ht.2.1)
  exact A.generator.realization

theorem normalization (h : MixedLimits) : Nonempty Normalization :=
  (quarticStep h).map QuarticStep.normalization

end SpatialKAM.RPS.Projected

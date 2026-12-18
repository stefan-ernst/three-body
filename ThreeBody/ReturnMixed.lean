module

public import ThreeBody.ReturnCoframe
import Mathlib.Tactic.Linarith

/-! TB-98. A mixed difference from two applications of the segment
estimate. Only the source path needs a speed bound. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows.Mixed
open PredictionTarget Filter Topology Asymptotics Metric Set

abbrev strip := (atTop : Filter ℕ) ×ˢ 𝓟 (Icc (0:ℝ) 1)
abbrev scale (n : ℕ) := (2:ℝ)^n

theorem strict {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι} {f : E → F}
    {x : E} {D : E →L[ℝ] F} (h : HasStrictFDerivAt f D x)
    {z w : ι → E} {c : ι → ℝ} {v : E} (a : Tendsto z l (𝓝 x)) (b : Tendsto w l (𝓝 x))
    (t : Tendsto (fun i => c i • (z i - w i)) l (𝓝 v)) :
    Tendsto (fun i => c i • (f (z i) - f (w i))) l (𝓝 (D v)) := by
  have rem := calc
    (fun i => c i • (f (z i) - f (w i)) - D (c i • (z i - w i))) =o[ℝ;l]
        fun i => c i • (z i - w i) := by
      simpa [smul_sub] using! (h.isLittleOTVS.comp_tendsto (a.prodMk_nhds b)).smul_left c
    _ =O[ℝ;l] (1 : ι → ℝ) := t.isBigOTVS_one _
  rw [isLittleOTVS_one] at rem
  simpa using rem.add ((D.continuous.tendsto v).comp t)

theorem start {E : Type} [TopologicalSpace E] {z : ℕ → E} {x : E}
    (a : Tendsto z atTop (𝓝 x)) : Tendsto (fun p : ℕ × ℝ => z p.1) strip (𝓝 x) :=
  a.comp tendsto_fst

theorem finish {E : Type} [TopologicalSpace E] {z : ℕ × ℝ → E} {x : E}
    (a : Tendsto z strip (𝓝 x)) : Tendsto (fun n => z (n,1)) atTop (𝓝 x) :=
  a.comp (tendsto_id.prodMk (tendsto_principal.mpr (Eventually.of_forall fun _ => by simp)))

theorem integrate {scale : ℕ → ℝ} {c d w : ℕ → ℝ → Five} {D : ℕ → ℝ → Matrix5}
    {μ : ℕ → ℝ} {N : Matrix5} {C : ℝ} (hc : 0 < C)
    (diff : ∀ᶠ p in strip,
      HasDerivWithinAt (c p.1) (w p.1 p.2) (Icc 0 1) p.2 ∧
      HasDerivWithinAt (d p.1) (D p.1 p.2 (w p.1 p.2)) (Icc 0 1) p.2 ∧
      ‖scale p.1 • w p.1 p.2‖ ≤ C)
    (lim : Tendsto (fun p : ℕ × ℝ => μ p.1 • D p.1 p.2) strip (𝓝 N)) :
    Tendsto (fun p : ℕ × ℝ =>
      μ p.1 • (scale p.1 • (d p.1 p.2 - d p.1 0)) -
        N (scale p.1 • (c p.1 p.2 - c p.1 0))) strip (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have small := lim.eventually (ball_mem_nhds _ (div_pos (half_pos he) hc))
  apply eventually_prod_principal_iff.mpr
  filter_upwards [eventually_prod_principal_iff.mp (diff.and small)] with n hn
  intro t ht
  let f (s : ℝ) := μ n • (scale n • d n s) - N (scale n • c n s)
  let v (s : ℝ) := (μ n • D n s - N) (scale n • w n s)
  have der (s) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivWithinAt f (v s) (Icc 0 1) s := by
    obtain ⟨dc,dd,_⟩ := (hn s hs).1
    unfold v
    rw [sub_apply,smul_apply,map_smul]
    exact ((dd.const_smul (scale n)).const_smul (μ n)).sub
      (N.hasFDerivAt.comp_hasDerivWithinAt s (dc.const_smul (scale n)))
  have bd (s) (hs : s ∈ Ico (0:ℝ) 1) : ‖v s‖ ≤ ε/2 := by
    obtain ⟨⟨_,_,le⟩,lt⟩ := hn s (Ico_subset_Icc_self hs)
    exact ((μ n • D n s - N).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left le (norm_nonneg _)).trans
        ((le_div_iff₀ hc).mp (mem_ball_iff_norm.mp lt).le))
  have le := norm_image_sub_le_of_norm_deriv_le_segment' der bd t ht
  rw [sub_zero] at le
  have lt := (le.trans (mul_le_of_le_one_right (half_pos he).le ht.2)).trans_lt (half_lt_self he)
  rw [dist_zero_right]
  simpa only [f,smul_sub,map_sub,sub_sub_sub_comm] using lt

theorem difference {c z w : ℕ → ℝ → Five} {A B : Five → Matrix5} {a u v : Five}
    {C : ℝ} (hc : 0 < C) (ha : AnalyticAt ℝ A a) (hb : ContinuousAt B a)
    (src : Tendsto (fun p : ℕ × ℝ => c p.1 p.2) strip (𝓝 a))
    (dst : Tendsto (fun p : ℕ × ℝ => z p.1 p.2) strip (𝓝 a))
    (dc : Tendsto (fun n => scale n • (c n 1 - c n 0)) atTop (𝓝 u))
    (dz : Tendsto (fun n => scale n • (z n 0 - c n 0)) atTop (𝓝 v))
    (diff : ∀ᶠ p in strip,
      HasDerivWithinAt (c p.1) (w p.1 p.2) (Icc 0 1) p.2 ∧
      HasDerivWithinAt (z p.1) (B (z p.1 p.2) (A (c p.1 p.2) (w p.1 p.2))) (Icc 0 1) p.2 ∧
      (∀ b, B (z p.1 p.2) (A (z p.1 p.2) b) = b) ∧ ‖scale p.1 • w p.1 p.2‖ ≤ C) :
    Tendsto (fun n => scale n • (scale n • ((z n 1 - c n 1) - (z n 0 - c n 0))))
      atTop (𝓝 (B a (-(fderiv ℝ A a v u)))) := by
  let D (n) (s) := (B (z n s)).comp (A (c n s) - A (z n s))
  let d (n) (s) := z n s - c n s
  have der : ∀ᶠ p in strip,
      HasDerivWithinAt (c p.1) (w p.1 p.2) (Icc 0 1) p.2 ∧
      HasDerivWithinAt (d p.1) (D p.1 p.2 (w p.1 p.2)) (Icc 0 1) p.2 ∧
      ‖scale p.1 • w p.1 p.2‖ ≤ C := by
    filter_upwards [diff] with p hp
    refine ⟨hp.1,?_,hp.2.2.2⟩
    simpa only [D,d,ContinuousLinearMap.comp_apply,sub_apply,map_sub,hp.2.2.1] using!
      hp.2.1.sub hp.1
  have cp : Continuous (fun b : Matrix5 × Matrix5 => b.1.comp b.2) :=
    continuous_fst.clm_comp continuous_snd
  have first : Tendsto (fun p : ℕ × ℝ => (1:ℝ) • D p.1 p.2) strip (𝓝 0) := by
    simpa only [D,one_smul,sub_self,ContinuousLinearMap.comp_zero] using!
      (cp.tendsto _).comp ((hb.tendsto.comp dst).prodMk_nhds
        ((ha.continuousAt.tendsto.comp src).sub (ha.continuousAt.tendsto.comp dst)))
  have shift : Tendsto (fun p : ℕ × ℝ => scale p.1 • (z p.1 p.2 - c p.1 p.2)) strip (𝓝 v) := by
    have t := (integrate (μ := fun _ => 1) hc der first).add (start dz)
    simpa only [one_smul,zero_apply,sub_zero,zero_add,d,smul_sub,
      sub_add_cancel] using! t
  let N := (B a).comp (-(fderiv ℝ A a v))
  have second : Tendsto (fun p : ℕ × ℝ => scale p.1 • D p.1 p.2) strip (𝓝 N) := by
    have t := (cp.tendsto _).comp ((hb.tendsto.comp dst).prodMk_nhds
      (strict ha.hasStrictFDerivAt dst src shift).neg)
    simpa only [Function.comp_def,Pi.neg_apply,← smul_neg,neg_sub,
      ContinuousLinearMap.comp_smul,D,N] using! t
  have t := (finish (integrate hc der second)).add ((N.continuous.tendsto _).comp dc)
  simpa only [Function.comp_def,sub_add_cancel,zero_add,N,ContinuousLinearMap.comp_apply,
    neg_apply,d] using! t

end ThreeBody.ReturnRows.Mixed

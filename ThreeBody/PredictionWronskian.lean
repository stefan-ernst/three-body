module

public import ThreeBody.PredictionMixed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! TB-73. The signed step on the positive reciprocal graph preserves
the physical mass pairing. Undo the time scale only inside the cell. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc BlockLearn LaunchVariation Filter Topology Set

def omega (m : Body → ℚ) (u v : Z) :=
  pair (fun i => (m i:ℝ)) (pos u) (vel v) - pair (fun i => (m i:ℝ)) (vel u) (pos v)

variable {m : Body → ℚ} {h : ℚ} {R : ℝ} {x : Z}

theorem Room.pair (a : Room x R) (safe : Cell.Safe m h R) (hn : h ≠ 0)
    (u v : Z) :
    omega m (variation m h x u 1) (variation m h x v 1) =
      omega m (variation m h x u 0) (variation m h x v 0) := by
  let H := (h:ℝ)
  have ne : H ≠ 0 := by unfold H; exact_mod_cast hn
  let I := (fun s => s/H) ⁻¹' Ioo (0:ℝ) 1
  have ho : IsOpen I := isOpen_Ioo.preimage (continuous_id.div_const _)
  have hc : IsPreconnected I := by
    have eq : I = (fun s => s*H) '' Ioo (0:ℝ) 1 := by
      ext t
      exact ⟨fun ht => ⟨t/H,ht,div_mul_cancel₀ _ ne⟩,by
        rintro ⟨s,hs,rfl⟩
        change s*H/H ∈ Ioo (0:ℝ) 1
        rwa [mul_div_cancel_right₀ _ ne]⟩
    rw [eq]
    exact isPreconnected_Ioo.image _ (continuous_id.mul continuous_const).continuousOn
  have tangent (w : Z) : LaunchVariation.Tangent (fun i => (m i:ℝ)) I
      (fun s => pos (physicalFlow m h (s/H,x)))
      (fun s => pos (variation m h x w (s/H)))
      (fun s => vel (variation m h x w (s/H))) := by
    have rate {f : ℝ → ℝ} {b s : ℝ} (d : HasDerivAt f (H*b) (s/H)) :
        HasDerivAt (fun r => f (r/H)) b s :=
      (d.comp s ((hasDerivAt_id' s).div_const H)).congr_deriv (by field_simp)
    exact ⟨fun s hs i k => rate (a.variational safe hs w i k).1,
      fun s hs i k => rate (a.variational safe hs w i k).2⟩
  let f := fun s => omega m (variation m h x u s) (variation m h x v s)
  have same : EqOn f (fun _ => f (1/2)) (Ioo 0 1) := by
    intro s hs
    have mem (t) (ht : t ∈ Ioo (0:ℝ) 1) : t*H ∈ I := by
      change t*H/H ∈ Ioo (0:ℝ) 1
      rwa [mul_div_cancel_right₀ _ ne]
    have eq := wronskian (tangent u) (tangent v) ho hc
      (mem (1/2) (by constructor <;> norm_num)) (mem s hs)
    simpa only [f,omega,mul_div_cancel_right₀ _ ne] using eq
  have cont (w : Z) : ContinuousOn (variation m h x w) (Icc (0:ℝ) 1) := by
    intro t ht
    have d := (a.smooth safe ht).continuousAt_fderiv (by norm_num)
    exact ((d.comp (f := fun s => (s,x)) (continuousAt_id.prodMk_nhds
      continuousAt_const)).clm_apply continuousAt_const).continuousWithinAt
  have cf : ContinuousOn f (Icc 0 1) := by
    have cu := cont u
    have cv := cont v
    unfold f omega LaunchVariation.pair dot pos vel
    fun_prop
  have both : EqOn f (fun _ => f (1/2)) (Icc 0 1) :=
    same.of_subset_closure cf continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo zero_ne_one])
  exact (both (right_mem_Icc.mpr zero_le_one)).trans (both (left_mem_Icc.mpr zero_le_one)).symm

theorem Room.initial (a : Room x R) (safe : Cell.Safe m h R) (u : Z) :
    pos (variation m h x u 0) = pos u ∧ vel (variation m h x u 0) = vel u := by
  have d := a.line safe (left_mem_Icc.mpr zero_le_one) u
  simp only [physicalFlow,slice_zero] at d
  have line : HasDerivAt (fun r : ℝ => x + r • u) u 0 :=
    (launch_line u x 0).snd
  constructor <;> funext i k
  · exact (hasDerivAt_pi.mp d (.inl (.inl (i,k)))).unique
      (hasDerivAt_pi.mp line (.inl (.inl (i,k))))
  · exact (hasDerivAt_pi.mp d (.inl (.inr (i,k)))).unique
      (hasDerivAt_pi.mp line (.inl (.inr (i,k))))

theorem Room.endpoint (a : Room x R) (safe : Cell.Safe m h R) (u : Z) :
    fderiv ℝ (realStep m h ∘ liftState) x u = variation m h x u 1 := by
  have sm := a.smooth safe (right_mem_Icc.mpr zero_le_one)
  have d := (sm.differentiableAt (by norm_num)).hasFDerivAt.comp x
    (f := fun y => ((1:ℝ),y)) ((hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) x).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) x))
  have eq : physicalFlow m h ∘ (fun y => ((1:ℝ),y)) = realStep m h ∘ liftState := by
    funext y; simp [physicalFlow]
  rw [eq] at d
  exact DFunLike.congr_fun d.fderiv u

theorem step_symplectic (a : Room x R) (safe : Cell.Safe m h R) (hn : h ≠ 0) (u v : Z) :
    omega m (fderiv ℝ (realStep m h ∘ liftState) x u)
      (fderiv ℝ (realStep m h ∘ liftState) x v) = omega m u v := by
  rw [a.endpoint safe,a.endpoint safe,a.pair safe hn]
  simp only [omega,(a.initial safe u).1,(a.initial safe u).2,
    (a.initial safe v).1,(a.initial safe v).2]

end ThreeBody.PredictionTarget

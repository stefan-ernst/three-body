module

public import ThreeBody.PredictionFrames
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-73. Check the triangular derivative on a real germ. Its
identities persist on a uniform complex ball by analyticity. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open Metric Filter Topology

def layer : Sliding →L[ℂ] Frame := ContinuousLinearMap.inl ℂ _ _

@[simp] theorem layer_norm (a) : ‖layer a‖ = ‖a‖ := by
  change ‖(a,(0:Middle × Offset))‖ = _
  simp

def RealFlag (f : Frame → Frame) : Prop :=
  ∀ᶠ y : Fin 8 → ℝ in 𝓝 0, let a := layer (Chart.embed y)
    f a = a ∧ (∀ x, (fderiv ℂ f a x).2.2 = x.2.2) ∧
    ∀ x, x.2.2 = 0 → (fderiv ℂ f a x).2.1 = x.2.1

variable {f : Frame → Frame} {R M : ℝ}

theorem RealFlag.extend (g : RealFlag f) (hr : 0 < R) (hm : 1 ≤ M)
    (hol : AnalyticOnNhd ℂ f (closedBall 0 (2*R)))
    (bd : ∀ x ∈ closedBall (0:Frame) (2*R), ‖f x‖ ≤ M) : Flag f R M := by
  have maps : Set.MapsTo layer (ball 0 (2*R)) (closedBall 0 (2*R)) := by
    intro a ha
    simpa using (mem_ball_zero_iff.mp ha).le
  have room {a : Sliding} (ha : ‖a‖ ≤ R) : a ∈ ball 0 (2*R) :=
    mem_ball_zero_iff.mpr (by linarith)
  have deriv (x : Frame) : AnalyticOnNhd ℂ (fun a => fderiv ℂ f (layer a) x) (ball 0 (2*R)) :=
    fun a ha => ((ContinuousLinearMap.apply ℂ Frame x).analyticAt _).comp
      ((hol.fderiv (layer a) (maps ha)).comp (layer.analyticAt a))
  have hp : 0 < 2*R := by positivity
  refine ⟨hr,hm,hol,bd,?_,?_,?_⟩
  · intro a ha
    have h := hol.comp (fun x _ => layer.analyticAt x) maps
    exact real_slice_identity hp h (fun x _ => layer.analyticAt x)
      (g.mono fun _ hy => hy.1) (room ha)
  · intro a ha x
    have last : AnalyticOnNhd ℂ (fun b => (fderiv ℂ f (layer b) x).2.2) (ball 0 (2*R)) :=
      fun b hb => analyticAt_snd.comp (analyticAt_snd.comp (deriv x b hb))
    exact real_slice_identity hp last (fun _ _ => analyticAt_const (v := x.2.2))
      (g.mono fun _ hy => hy.2.1 x) (room ha)
  · intro a ha x hx
    have mid : AnalyticOnNhd ℂ (fun b => (fderiv ℂ f (layer b) x).2.1) (ball 0 (2*R)) :=
      fun b hb => analyticAt_fst.comp (analyticAt_snd.comp (deriv x b hb))
    exact real_slice_identity hp mid (fun _ _ => analyticAt_const (v := x.2.1))
      (g.mono fun _ hy => hy.2.2 x hx) (room ha)

def moveOrigin (f : Frame → Frame) (a : Sliding) (x : Frame) := f (layer a + x) - layer a

theorem Flag.move (s : Flag f R M) {a : Sliding} (ha : ‖a‖ ≤ R/2)
    {r L : ℝ} (hr : 0 < r) (small : r ≤ R/2) (big : M+R ≤ L) :
    Flag (moveOrigin f a) r L := by
  have hp := s.pos
  have sub {x : Frame} (hx : x ∈ closedBall 0 (2*r)) : layer a + x ∈ closedBall 0 (2*R) := by
    rw [mem_closedBall_zero_iff] at *
    exact (norm_add_le _ _).trans (by rw [layer_norm]; linarith)
  have shift {b : Sliding} (hb : ‖b‖ ≤ r) : ‖a+b‖ ≤ R :=
    (norm_add_le _ _).trans (by linarith)
  have eq (b : Sliding) : layer a + ((b,0):Frame) = layer (a+b) := (map_add layer a b).symm
  have der (b : Sliding) : fderiv ℂ (moveOrigin f a) (b,0) = fderiv ℂ f (layer (a+b)) := by
    unfold moveOrigin
    rw [fderiv_sub_const,fderiv_comp_add_left,eq]
  refine ⟨hr,by linarith [s.size],fun x hx => ?_,fun x hx => ?_,fun b hb => ?_,
    fun b hb x => ?_,fun b hb x hx => ?_⟩
  · exact ((s.hol _ (sub hx)).comp (f := fun x => layer a + x)
      (analyticAt_const.add analyticAt_id)).sub analyticAt_const
  · apply (norm_sub_le _ _).trans
    rw [layer_norm]
    linarith [s.bound _ (sub hx)]
  · have fixed : f (layer (a+b)) = layer (a+b) := s.fixed _ (shift hb)
    rw [moveOrigin,eq,fixed,map_add,add_sub_cancel_left]
    rfl
  · rw [der]
    exact s.last _ (shift hb) x
  · rw [der]
    exact s.middle _ (shift hb) x hx

end ThreeBody.PredictionTarget

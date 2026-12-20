module

public import ThreeBody.PredictionPhase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-73. Turn a local condition at complex phases into a uniform
ambient patch statement. The property may include an entire tail
of horizons; compactness is applied only after fixing that order. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open Filter Topology Metric Set
open Chart (CZ)

def ExtendsPhase (g : Five → BlockArc.Z) (θ : Five) (F : CTrack → CZ) : Prop :=
  AnalyticAt ℂ F (Chart.embed θ) ∧
  ∀ᶠ t in 𝓝 θ, F (Chart.embed t) = Chart.embed (g t)

namespace PeriodicImage
variable {g : Five → BlockArc.Z} (a : PeriodicImage g)
include a

theorem extension (θ : Five) : ∃ F, ExtendsPhase g θ F :=
  extend_real (a.analytic θ)

/-- The ambient map factors through five complex coordinates and
fixes the whole real image locally, including every period seam. -/
theorem retract {θ : Five} {F : CTrack → CZ} (hf : ExtendsPhase g θ F) :
    ∃ Q : CZ → CTrack, Q (Chart.embed (g θ)) = Chart.embed θ ∧
      AnalyticAt ℂ Q (Chart.embed (g θ)) ∧
      ∀ᶠ u in 𝓝 (Chart.embed (g θ)), u ∈ Chart.embed '' range g → F (Q u) = u := by
  obtain ⟨Q,hQ,eq⟩ := phase_readout (a.analytic θ) (a.rank θ)
  refine ⟨Q,eq.self_of_nhds,hQ,a.sheets ?_⟩
  filter_upwards [eq,hf.2] with t inv real
  exact (congrArg F inv).trans real

variable {W : ℕ → CZ → Prop}

private def Admits (U : Set CZ) (W : ℕ → CZ → Prop) (b : ℕ) (z : CZ) : Prop :=
  ∃ P : CZ → CZ, ∀ u ∈ closedBall z (4*(1/(2:ℝ)^b)),
    AnalyticAt ℂ P u ∧ (u ∈ U → P u = u) ∧ W b (P u) ∧
      (∀ x : BlockArc.Z, u = Chart.embed x → P u ∈ U)

omit a in
private theorem enlarge (mono : Monotone W) {U : Set CZ} {b c : ℕ} {z : CZ}
    (le : b ≤ c) (p : Admits U W b z) : Admits U W c z := by
  obtain ⟨P,h⟩ := p
  have small : 4*(1/(2:ℝ)^c) ≤ 4*(1/(2:ℝ)^b) :=
    mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) le)) (by norm_num)
  refine ⟨P,fun u hu => ?_⟩
  obtain ⟨hol,fix,w,real⟩ := h u (closedBall_subset_closedBall small hu)
  exact ⟨hol,fix,mono le _ w,real⟩

theorem uniformReal (mono : Monotone W)
    (good : ∀ θ F, ExtendsPhase g θ F → ∃ b, ∀ᶠ t in 𝓝 (Chart.embed θ), W b (F t)) :
    ∃ b : ℕ, ∀ z ∈ range g, ∃ P : CZ → CZ,
      ∀ u ∈ closedBall (Chart.embed z) (4*(1/(2:ℝ)^b)),
        AnalyticAt ℂ P u ∧ (u ∈ Chart.embed '' range g → P u = u) ∧ W b (P u) ∧
        (∀ x : BlockArc.Z, u = Chart.embed x → P u ∈ Chart.embed '' range g) := by
  let U := Chart.embed '' range g
  have all : ∃ b, ∀ z ∈ U, Admits U W b z := by
    apply a.compact.induction_on (p := fun S => ∃ b, ∀ z ∈ S, Admits U W b z)
    · exact ⟨0,by simp⟩
    · rintro _ _ sub ⟨b,h⟩
      exact ⟨b,fun z hz => h z (sub hz)⟩
    · rintro _ _ ⟨b,h⟩ ⟨c,k⟩
      refine ⟨max b c,fun z hz => ?_⟩
      exact hz.elim (fun m => enlarge mono (le_max_left _ _) (h z m))
        (fun m => enlarge mono (le_max_right _ _) (k z m))
    · rintro _ ⟨_,⟨θ,rfl⟩,rfl⟩
      obtain ⟨F,hf⟩ := a.extension θ
      obtain ⟨q,hq₀,left⟩ := immersion_readout (a.analytic θ) (a.rank θ)
      obtain ⟨Q,hq,agree⟩ := extend_real hq₀
      have eq := agree.self_of_nhds.trans (congrArg Chart.embed left.self_of_nhds)
      have fix : ∀ᶠ u in 𝓝 (Chart.embed (g θ)), u ∈ U → F (Q u) = u := by
        apply a.sheets
        filter_upwards [(a.analytic θ).continuousAt.eventually agree,left,hf.2] with y e h r
        rw [e,h,r]
      have near : ∀ᶠ y in 𝓝 (g θ), F (Q (Chart.embed y)) ∈ U := by
        have same := hq₀.continuousAt.eventually
          (show ∀ᶠ z in 𝓝 (q (g θ)), F (Chart.embed z) = Chart.embed (g z) by
            rw [left.self_of_nhds]; exact hf.2)
        filter_upwards [agree,same] with y e h
        rw [e,h]
        exact mem_image_of_mem _ (mem_range_self _)
      obtain ⟨δ,hδ,real⟩ := nhds_basis_closedBall.mem_iff.mp near
      obtain ⟨b,ok⟩ := good θ F hf
      let x := Chart.embed (g θ)
      have hf' : AnalyticAt ℂ F (Q x) := eq.symm ▸ hf.1
      have ok' : ∀ᶠ u in 𝓝 x, W b (F (Q u)) :=
        hq.continuousAt.eventually (eq.symm ▸ ok)
      have germ := (hf'.comp hq).eventually_analyticAt.and
        (fix.and (ok'.and (closedBall_mem_nhds x hδ)))
      obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp germ
      obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (8/r) (by norm_num : (1:ℝ) < 2)
      let c := max j b
      have size : 4*(1/(2:ℝ)^c) ≤ r/2 := by
        have e := (div_lt_iff₀ hr).mp (hj.trans_le
          (pow_le_pow_right₀ (by norm_num) (show j ≤ c from le_max_left ..)))
        field_simp
        linarith
      refine ⟨closedBall x (r/2),mem_nhdsWithin_of_mem_nhds
        (closedBall_mem_nhds _ (by positivity)),c,fun z hz => ⟨F ∘ Q,fun u hu => ?_⟩⟩
      have small : closedBall z (4*(1/(2:ℝ)^c)) ⊆ closedBall x r :=
        closedBall_subset_closedBall' (by linarith [mem_closedBall.mp hz])
      obtain ⟨hol,hfix,w,close⟩ := sub (small hu)
      refine ⟨hol,hfix,mono (le_max_right j b) _ w,?_⟩
      rintro y rfl
      apply real
      simpa only [x,mem_closedBall_iff_norm,dist_eq_norm,← Chart.embed_sub,Chart.norm_embed]
        using close
  obtain ⟨b,h⟩ := all
  exact ⟨b,fun z hz => h _ (mem_image_of_mem _ hz)⟩

theorem uniform (mono : Monotone W)
    (good : ∀ θ F, ExtendsPhase g θ F → ∃ b, ∀ᶠ t in 𝓝 (Chart.embed θ), W b (F t)) :
    ∃ b : ℕ, ∀ z ∈ range g, ∃ P : CZ → CZ,
      ∀ u ∈ closedBall (Chart.embed z) (4*(1/(2:ℝ)^b)),
        AnalyticAt ℂ P u ∧ (u ∈ Chart.embed '' range g → P u = u) ∧ W b (P u) := by
  obtain ⟨b,h⟩ := a.uniformReal mono good
  refine ⟨b,fun z hz => ?_⟩
  obtain ⟨P,p⟩ := h z hz
  exact ⟨P,fun u hu => ⟨(p u hu).1,(p u hu).2.1,(p u hu).2.2.1⟩⟩

end PeriodicImage
end ThreeBody.PredictionTarget

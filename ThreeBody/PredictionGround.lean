module

public import ThreeBody.PredictionRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-73. The physical invariant layer includes the three spatial
translations. The center velocity belongs to the shear, not the layer. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc BlockLearn Metric Filter Topology Set
open Chart (CZ)

abbrev Slide := Fin 8 → ℝ

def phasePart (u : Slide) : Five := fun j => u (j.castAdd 3)
def originPart (u : Slide) : Vec 3 := fun j => u (j.natAdd 5)

def translated (μ : ℚ) (y : Relative) (c : Vec 3) :=
  graph (fun i => absolute μ (y 0) i + c) (absolute μ (y 1))

def Ground (μ : ℚ) (K : Five → Relative) (D : Five → Frame → CZ) : Prop :=
  ∀ t, ∀ᶠ u : Slide in 𝓝 0, D t (layer (Chart.embed u)) =
    Chart.embed (translated μ (K (t+phasePart u)) (originPart u))

variable {μ h : ℚ} {K : Five → Relative} {w : Five} {J : CTrack →L[ℂ] Sliding}
    {D : Five → Frame → CZ} {P : Five → CZ → Frame} {ρ : ℝ} {k : ℕ}

private theorem shifted_gap (x y c : Vec 3) :
    separation (x+c) (y+c) = separation x y := by simp [separation]

private theorem translated_norm (μ : ℚ) (y : Relative) (c : Vec 3) :
    ‖translated μ y c‖ ≤ ‖reference μ y‖ + ‖c‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have le := norm_le_pi_norm (reference μ y) i
  rcases i with ((⟨i,j⟩|⟨i,j⟩)|e)
  · exact (norm_add_le _ _).trans (add_le_add le (norm_le_pi_norm c j))
  · exact le.trans (le_add_of_nonneg_right (norm_nonneg _))
  · simp only [translated,graph,shifted_gap]
    exact le.trans (le_add_of_nonneg_right (norm_nonneg _))

theorem translate_step (turn : Turns μ K w) (safe : Cell.Safe (masses μ) h (2^k+1))
    (bd : ∀ t, ‖reference μ (K t)‖+1 ≤ 2^k) (t) {c : Vec 3} (hc : ‖c‖ ≤ 1) :
    complexStep (masses μ) h (Chart.embed (translated μ (K t) c)) =
      Chart.embed (translated μ (K (t+(h:ℝ) • w)) c) := by
  have sol : Solves (fun j => (masses μ j:ℝ)) univ
      (fun s i => absolute μ (K (t+s • w) 0) i + c)
      (fun s => absolute μ (K (t+s • w) 1)) := by
    have q := turn t
    refine ⟨q.positive,fun s hs i j ij => ?_,fun s hs i j => ?_,fun s hs i j => ?_⟩
    · rw [shifted_gap]; exact q.apart s hs i j ij
    · exact (q.velocity s hs i j).add_const (c j)
    · simpa [accel,shifted_gap] using q.gravity s hs i j
  have cap (u) : ‖translated μ (K u) c‖ ≤ 2^k :=
    (translated_norm ..).trans ((add_le_add le_rfl hc).trans (bd u))
  have eq := sample_orbit safe sol (fun _ => cap _) 1
  simp only [Nat.cast_one,one_mul,zero_smul,add_zero] at eq
  exact (step_real _).trans (congrArg Chart.embed eq)

theorem slide_near : Tendsto (fun x : Slide => layer (Chart.embed x)) (𝓝 0) (𝓝 0) := by
  have cont : Continuous (Chart.embed : Slide → Sliding) :=
    continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  have zero : Chart.embed (0:Slide) = 0 := by funext i; simp
  simpa [zero,Function.comp_def] using (layer.continuous.comp cont).tendsto 0

theorem Atlas.fixed (a : Atlas μ K J D P ρ) (turn : Turns μ K w) (ground : Ground μ K D)
    (safe : Cell.Safe (masses μ) h (2^k+1)) (bd : ∀ t, ‖reference μ (K t)‖+1 ≤ 2^k) (t) :
    ∀ᶠ y : Slide in 𝓝 0, transition μ w D P h t (layer (Chart.embed y)) =
      layer (Chart.embed y) := by
  filter_upwards [ground t,ground (t+(h:ℝ) • w),slide_near.eventually
    (closedBall_mem_nhds _ a.pos),closedBall_mem_nhds (0:Slide) zero_lt_one] with y h₁ h₂ hy hc
  have size : ‖originPart y‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
    (norm_le_pi_norm y _).trans (mem_closedBall_zero_iff.mp hc)
  simp only [transition,Function.comp_apply,h₁,translate_step turn safe bd _ size,
    add_right_comm t (phasePart y) ((h:ℝ) • w),← h₂]
  exact a.left _ _ (mem_closedBall_zero_iff.mp hy)

/-- This row is tested only at real points of the layer and only on
the zero-offset subspace. -/
def MiddleTest (μ : ℚ) (w : Five) (D : Five → Frame → CZ) (P : Five → CZ → Frame) : Prop :=
  ∀ d₀ : ℕ, ∃ d ≥ d₀, ∀ σ : ℚ, |σ| = 1 → ∀ t,
    ∀ᶠ y : Slide in 𝓝 0, ∀ u : Frame, u.2.2 = 0 →
      (fderiv ℂ (transition μ w D P (σ/2^d) t) (layer (Chart.embed y)) u).2.1 = u.2.1

def Geometry (μ : ℚ) (K : Five → Relative) (w : Five) : Prop :=
  ∃ J D P ρ, Atlas μ K J D P ρ ∧ Ground μ K D ∧ Calibrated μ K P ∧ MiddleTest μ w D P

theorem Geometry.frames (g : Geometry μ K w) (turn : Turns μ K w)
    (image : PeriodicImage (angles μ 0 K)) : CellFrames μ K w := by
  obtain ⟨J,D,P,ρ,a,ground,cal,test⟩ := g
  intro k₀
  let k := max k₀ 2
  have hk : 2 ≤ k := le_max_right ..
  obtain ⟨L,align⟩ := a.aligned (a.onGraph turn cal) image turn k
  refine ⟨k,le_max_left ..,fun r F s d₀ => ?_⟩
  obtain ⟨j,safe⟩ := Cell.depth (masses μ)
    (show 1 ≤ (2:ℝ)^k+1 from le_add_of_nonneg_left (by positivity))
  obtain ⟨d,hd,mid⟩ := test (max j d₀)
  have ok (σ : ℚ) (unit : |σ| = 1) := safe d (by omega) σ unit.le
  refine ⟨d,by omega,a.frames turn hk s ok ?_ align⟩
  intro σ unit t
  have bd (u) : ‖reference μ (K u)‖+1 ≤ 2^k := by
    have eq := (a.center s).self_of_nhds u
    simp only [map_zero,a.origin] at eq
    have cap : ‖centerAt k F 0 u‖ ≤ 2^k * (3/4:ℝ) := s.margin u (mem_ball_self s.pos)
    rw [← eq,base,Chart.norm_embed] at cap
    linarith [pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk]
  have last := a.last turn cal (ok σ unit) (fun u => by linarith [bd u]) t
  filter_upwards [a.fixed turn ground (ok σ unit) bd t,slide_near.eventually last,
    mid σ unit t] with y fix keep shear
  exact ⟨fix,keep,shear⟩

end ThreeBody.PredictionTarget

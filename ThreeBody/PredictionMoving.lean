module

public import ThreeBody.PredictionShear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-73. Apply a one-cell triangular normal form to independent
complex perturbations of the unscaled moving reference. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc BlockLearn Filter Topology Metric
open Chart (CZ)

def centerAt (k : ℕ) (F : Five → CTrack → CZ) (v : CTrack) (t : Five) :=
  (2:ℂ)^k • F t v

def advanceBy (w : Five) (h : ℚ) (t : Five) (i : ℕ) := t + ((i:ℝ)*h) • w

@[simp] theorem advance_zero (w : Five) (h : ℚ) (t : Five) : advanceBy w h t 0 = t := by
  simp [advanceBy]

theorem advance_succ (w : Five) (h : ℚ) (t : Five) (i : ℕ) :
    advanceBy w h t (i+1) = advanceBy w h t i + (h:ℝ) • w := by
  simp [advanceBy,add_mul,add_smul,add_assoc]

/-- A local parametrization for the full state. The coordinate updates
are needed on one cell only. Neither an inverse for all points nor a
derivative estimate over more than one cell is requested. -/
structure Moving (μ : ℚ) (d : ℕ) (w : Five) (z : Five → CZ) (R M : ℝ)
    (D : Five → Frame → CZ) (U : ℚ → Five → Frame → Frame) : Prop where
  pos : 0 < R
  size : 1 ≤ M
  origin : ∀ t, D t 0 = z t
  hol : ∀ t, AnalyticOnNhd ℂ (D t) (closedBall 0 R)
  close : ∀ t x, ‖x‖ ≤ R → ‖D t x - z t‖ ≤ 1
  cover : ∀ t e, ‖e‖ ≤ R → ∃ x, D t x = z t + e ∧ ‖x‖ ≤ M*‖e‖
  flag : ∀ σ : ℚ, |σ| = 1 → ∀ t, Flag (U σ t) R M
  push : ∀ σ : ℚ, |σ| = 1 → ∀ t x, ‖x‖ ≤ R →
    let h := σ/2^d
    complexStep (masses μ) h (D t x) = D (t+(h:ℝ) • w) (U σ t x)

namespace Moving
variable {μ : ℚ} {d k : ℕ} {w : Five} {z : Five → CZ} {R M : ℝ}
    {D : Five → Frame → CZ} {U : ℚ → Five → Frame → Frame}
    {F : Five → CTrack → CZ} {v : CTrack}

theorem budget (hr : 0 < R) (hm : 1 ≤ M) (k d : ℕ) :
    ∃ b, ∀ n, 2^k * Chart.radius b d n ≤ R ∧
      M*(2^k * Chart.radius b d n) ≤ (Flag.width R M / (2:ℝ)^n)^3/2 := by
  let B := (2:ℝ)^k * ((2:ℝ)^d)^3
  have pos : 0 < B := by unfold B; positivity
  have hp := Flag.width_pos hr hm
  obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt
    (max (B/R) (2*M*B/Flag.width R M^3)) (by norm_num : (1:ℝ) < 2)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hb
  have left := (div_lt_iff₀ hr).mp h₁
  have right := (div_lt_iff₀ (pow_pos hp 3)).mp h₂
  refine ⟨b,fun n => ?_⟩
  have eq : 2^k * Chart.radius b d n = (B/2^b)/((2:ℝ)^n)^3 := by
    unfold Chart.radius Chart.horizon B
    field_simp
  rw [eq]
  refine ⟨(div_le_self (by positivity) (one_le_pow₀ (one_le_pow₀ (by norm_num)))).trans
    ((div_le_iff₀ (by positivity)).mpr (by linarith)),?_⟩
  rw [div_pow]
  field_simp
  linarith

theorem excursion (m : Moving μ d w (centerAt k F v) R M D U)
    {b : ℕ} (bd : ∀ n, 2^k * Chart.radius b d n ≤ R ∧
      M*(2^k * Chart.radius b d n) ≤ (Flag.width R M / (2:ℝ)^n)^3/2)
    (t : Five) : Excursion μ k d b w F t v := by
  intro n _ σ unit h z i hi e init eq _
  let p := advanceBy w h t
  let f := fun j => U σ (p j)
  obtain ⟨x,hx,small⟩ := m.cover t (e 0) (init.trans (bd n).1)
  let u := Nat.rec (motive := fun _ => Frame) x f
  have bound (j) (hj : j ≤ i) : ‖u j‖ ≤ R := by
    apply Flag.control (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n)) m.pos m.size
      (fun l => m.flag σ unit (p l)) _ (fun _ => rfl)
    · exact_mod_cast hj.trans hi
    · exact small.trans ((mul_le_mul_of_nonneg_left init (zero_le_one.trans m.size)).trans (bd n).2)
  have matchAt (j) (hj : j ≤ i) : D (p j) (u j) = z j + e j := by
    induction j with
    | zero =>
      change D (advanceBy w h t 0) x = centerAt k F v (advanceBy w h t 0) + e 0
      simpa using hx
    | succ j ih =>
      have before := ih (by omega)
      have enter := m.push σ unit (p j) (u j) (bound j (by omega))
      have ref := m.push σ unit (p j) 0 (by simpa using m.pos.le)
      dsimp only at enter ref
      rw [before] at enter
      rw [(m.flag σ unit _).zero,m.origin,m.origin] at ref
      have shift : p (j+1) = p j + (h:ℝ) • w := advance_succ ..
      change D (p (j+1)) (U σ (p j) (u j)) = centerAt k F v (p (j+1)) + e (j+1)
      rw [shift,← enter,← ref,eq j hj]
      exact (add_sub_cancel ..).symm
  have cap := m.close (p i) (u i) (bound i le_rfl)
  rw [matchAt i le_rfl] at cap
  change ‖z i + e i - z i‖ ≤ 1 at cap
  simpa using cap

end Moving
end ThreeBody.PredictionTarget

module

public import ThreeBody.ReturnCoordinates
public import ThreeBody.ReturnWidth
public import ThreeBody.ReturnPredict
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-98. Project onto the slide and transport all independent
perturbations. The same analytic patch works at every horizon. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open PredictionTarget ReturnCell BlockArc BlockLearn BlockCheck Metric Set
open Chart (CZ)

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {s m k : ℕ}
  {D : M → Box s m → CZ} {P : M → CZ → Box s m} {ρ R l A : ℝ}

private theorem start {x : Box s m} {b : Row s} (hl : 0 < l) (small : l ≤ 1)
    (hb : ‖b‖ ≤ R/2) (near : ‖x-slide s m b‖ ≤ l^3/2) : Fits R l (l/2) x := by
  have normal : ‖x.2‖ ≤ l^3/2 := by
    have h := (norm_snd_le _).trans near
    change ‖x.2 - 0‖ ≤ _ at h
    rwa [sub_zero] at h
  refine ⟨?_,?_,(norm_snd_le _).trans normal⟩
  · have h := norm_le_norm_sub_add x (slide s m b)
    rw [slide_norm] at h
    linarith [pow_le_of_le_one hl.le small (by decide : 3 ≠ 0)]
  · linarith [pow_le_pow_of_le_one hl.le small (by decide : 2 ≤ 3)]

namespace Coordinates
variable (a : Coordinates p h S k D P ρ)
include a

theorem transport (hk : 1 ≤ k) (room : 2*R ≤ ρ) (thin : 2*R ≤ ρ*ρ)
    (push : ∀ y : M, Rows (cell p h S D P y) R ∧ ∀ x, ‖x‖ ≤ R →
      complexStep p h (D y x) = D (S y) (cell p h S D P y x))
    (cost : R⁻¹ + 2*R⁻¹^2 ≤ A) (large : ρ⁻¹ ≤ A) (ha : 1 ≤ A)
    (hl : 0 < l) (small : l ≤ 1) (fit : l ≤ R/2) {i : ℕ} (time : i*(A*l^2) ≤ l/2)
    (y : M) {b : Row s} (hb : ‖b‖ ≤ R/2) {v : CZ}
    (init : A * ‖v - D y (slide s m b)‖ ≤ l^3/2) : ‖(complexStep p h)^[i] v‖ ≤ 2^k := by
  have hp := a.pos
  let z := D y (slide s m b)
  have size : ‖slide s m b‖ ≤ ρ := by rw [slide_norm]; linarith
  have near : ‖z - Chart.embed y.val‖ ≤ ρ/2 :=
    (a.near y size).trans ((inv_mul_le_iff₀ hp).mpr (by rw [slide_norm]; linarith))
  have close : ‖v - Chart.embed y.val‖ ≤ ρ := by
    have e : ‖v-z‖ ≤ l^3/2 := (le_mul_of_one_le_left (norm_nonneg _) ha).trans init
    linarith [norm_sub_le_norm_sub_add_norm_sub v z (Chart.embed y.val),
      pow_le_of_le_one hl.le small (by decide : 3 ≠ 0)]
  have initial : Fits R l (l/2) (P y v) := by
    apply start hl small hb
    have lip := a.lip y close (near.trans (by linarith))
    rw [show P y z = _ from a.left y _ size] at lip
    exact lip.trans ((mul_le_mul_of_nonneg_right large (norm_nonneg _)).trans init)
  let Y := fun j : ℕ => S^[j] y
  let F := fun j => cell p h S D P (Y j)
  let u := Nat.rec (motive := fun _ => Box s m) (P y v) F
  have bound (j) (hj : j ≤ i) : ‖u j‖ ≤ R := by
    have pos := zero_lt_one.trans_le ha
    exact control (u := u) (F := F) (fun _ => rfl) (fun n => (push (Y n)).1)
      hl small fit cost ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj)
        (by positivity)).trans time) initial
  have eq (j) (hj : j ≤ i) : (complexStep p h)^[j] v = D (Y j) (u j) := by
    induction j with
    | zero => exact (a.right y v close).symm
    | succ j ih =>
      rw [Function.iterate_succ_apply',ih (by omega), (push (Y j)).2 _ (bound j (by omega)),
        show Y (j+1) = S (Y j) from Function.iterate_succ_apply' S j y]
  rw [eq i le_rfl]
  have bd := a.inside (Y i)
  rw [← Chart.norm_embed] at bd
  linarith [norm_le_norm_sub_add (D (Y i) (u i)) (Chart.embed (Y i).val),
    a.small (Y i) (u i) (by linarith [bound i le_rfl]),
    pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk]

end Coordinates
end ThreeBody.ReturnRows

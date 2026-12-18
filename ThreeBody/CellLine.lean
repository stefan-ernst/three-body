module

public import ThreeBody.CellStencil
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-74. Use a smaller disk around the actual launch, so the
one-cell box is fixed independently of the coarse chart bound. -/
@[expose] public section
noncomputable section
namespace ThreeBody.BlockLearn.Cell
open BlockArc BlockCheck Chart Metric MvPolynomial

def bits (m n : ℕ) := 3*n+2*m+4

def line (box : ℕ) (x : Z) (j : Coord) (w : ℂ) : CZ :=
  embed (scaled box x) + Pi.single j (w / 2^box)

theorem line_real (box : ℕ) (x : Z) (j : Coord) (s : ℝ) :
    line box x j s = embed (scaled box (x + Pi.single j s)) := by
  funext i
  by_cases e : i = j <;> simp [line, scaled, e, add_div]

theorem line_hol (box : ℕ) (x : Z) (j : Coord) (w : ℂ) :
    AnalyticAt ℂ (line box x j) w := by
  let L := ContinuousLinearMap.single ℂ (fun _ : Coord => ℂ) j
  have h : AnalyticAt ℂ (fun t : ℂ => t / 2^box) w := by
    simp only [div_eq_mul_inv]
    exact analyticAt_id.mul analyticAt_const
  exact analyticAt_const.add ((L.analyticAt _).comp h)

variable {m d box n : ℕ} {mesh : ℕ → Z} {flow : ℕ → Z → Z}
  {r ρ R : ℝ} {G : Set Z} {φ : ℕ → CZ → CZ}

theorem line_dist {w : ℂ} (hw : ‖w‖ ≤ 4*ulp (bits m n)) (box : ℕ) (x : Z) (j : Coord) :
    ‖line box x j w - embed (scaled box x)‖ ≤ ulp (3*n+2*m+2) := by
  rw [line, add_sub_cancel_left, Pi.norm_single, norm_div, norm_pow]
  apply (div_le_self (norm_nonneg _) (one_le_pow₀ (by norm_num : 1 ≤ ‖(2:ℂ)‖))).trans
  apply hw.trans_eq
  rw [bits, ulp, ulp, show 3*n+2*m+4 = 3*n+2*m+2+2 by omega, pow_add]
  field_simp
  ring

theorem line_disk (a : Tubes m d box n r ρ mesh flow G φ)
    (hr : 0 ≤ r) (hρ : ρ ≤ clearance m d n) (hd : d ≤ m) (hn : 20*m+10 ≤ n)
    (hR : 2^box+1 ≤ R) {k : ℕ} (hk : k ≤ 2^n) (along : flow k (mesh 0) = mesh k)
    (j : Coord) (p : Polynomial21) :
    Disk (ulp (bits m n)) (mass p * R^p.totalDegree)
      (fun t => eval (flow k (mesh 0 + Pi.single j t)) p) := by
  have zero (i : ℕ) : ‖mesh i - mesh i‖ ≤ ulp ((n+1)^2) := by
    rw [sub_self, norm_zero]; exact (ulp_pos _).le
  obtain ⟨z,hz,inner⟩ := a.inner hρ hd hn le_rfl (i := 0) (by omega)
  have center := inner _ (zero 0)
  have pos := radius_pos m d n
  have half : closedBall (embed z) (radius m d n / 2) ⊆ closedBall (embed z) (radius m d n) :=
    closedBall_subset_closedBall (by linarith)
  have near (w : ℂ) (hw : ‖w‖ ≤ 4*ulp (bits m n)) :
      line box (mesh 0) j w ∈ closedBall (embed z) (radius m d n / 2) := by
    have e : ulp (3*n+2*m+2) ≤ radius m d n / 4 := by
      apply le_trans _ (div_le_div_of_nonneg_right (radius_lower m d n) (by norm_num : (0:ℝ) ≤ 4))
      rw [div_div, show (4:ℝ) = 2^2 by norm_num, ← pow_add]
      exact ulp_anti (by omega)
    rw [mem_closedBall_iff_norm]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (embed (scaled box (mesh 0))) _).trans
    exact (add_le_add ((line_dist hw _ _ _).trans e)
      (mem_closedBall_iff_norm.mp center)).trans (by linarith)
  have real (s : ℝ) (hs : |s| ≤ 4*ulp (bits m n)) :
      φ k (line box (mesh 0) j s) = embed (flow k (mesh 0 + Pi.single j s)) := by
    have mem := half (near s (by simpa using hs))
    rw [line_real] at mem ⊢
    apply a.agrees k hk z hz
    simpa only [mem_closedBall_iff_norm, ← embed_sub, norm_embed] using mem
  refine ⟨fun w => eval₂Hom Complex.ofRealHom (φ k (line box (mesh 0) j w)) p,
    fun w hw => ?_,fun w hw => ?_,fun s hs => by simp only [real s hs, poly_real]⟩
  · have hol := (a.center hr hk hz).1 _ (half (near w (by simpa using hw)))
    exact (poly_hol p _).comp (hol.comp (line_hol _ _ _ _))
  · have small : ‖w‖ ≤ 4*ulp (bits m n) := by simpa using hw
    have lip := a.complex_lip hr hk hz (near w small)
      (closedBall_subset_closedBall (by linarith : radius m d n / 4 ≤ radius m d n / 2) center)
    rw [(a.ball hρ hd hn le_rfl (i := 0) (k := k) (by omega) (zero 0)).2, along] at lip
    have move : ‖φ k (line box (mesh 0) j w) - embed (mesh k)‖ ≤ 1 := by
      apply lip.trans
      apply (mul_le_mul_of_nonneg_left (line_dist small _ _ _) (by positivity)).trans
      rw [ulp, ← div_eq_mul_one_div, div_le_one (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have bd : ‖embed (mesh k)‖ ≤ 2^box := by
      rw [norm_embed]
      exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr
        (a.box_bound hρ hd hn le_rfl hk (zero k))
    apply CellLie.eval_box_hom Complex.ofRealHom (fun b => by simp) (by linarith [norm_nonneg (embed (mesh k))])
    exact (norm_le_norm_sub_add _ (embed (mesh k))).trans
      ((add_le_add move bd).trans (by linarith))

end ThreeBody.BlockLearn.Cell

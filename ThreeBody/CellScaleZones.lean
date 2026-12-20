module
public import ThreeBody.CellScaleDisks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-153. Check the actual inflated zones and launch stencils of
R16-learn, including independent reciprocal directions. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget.CellScale
open BlockArc BlockLearn Metric Set
open Chart (CZ)

variable {μ h : ℚ} {k m n : ℕ} {z : ℕ → Z}

theorem half (m n : ℕ) : ulp (2*n+m+1) = rad m n / 2 := by
  rw [ulp,rad,pow_succ,div_div]

private theorem inner (k : ℕ) (hn : 20*m+10 ≤ n)
    {i : ℕ} {x : Z} (hx : ‖x-z i‖ ≤ ulp ((n+1)^2)) :
    inputPoint k x ∈ closedBall (inputPoint k (z i)) (rad m n / 2) := by
  rw [mem_closedBall_iff_norm,inputPoint,inputPoint,← Chart.embed_sub,Chart.norm_embed,← half]
  exact (Chart.scaled_dist ..).trans (hx.trans (ulp_anti (by nlinarith)))

theorem Tubular.solve (a : Tubular μ h k m n z) (hn : 20*m+10 ≤ n)
    (safe : Cell.Safe (masses μ) h (2^k+1)) {x : Z}
    (start : ∀ i ≤ 2^n, z i = samples (masses μ) h i x) :
    RealFlow (masses μ) h x n z (samples (masses μ) h) := by
  refine ⟨fun _ => rfl,start,?_⟩
  intro i hi y hy
  have small := inner k hn hy
  have bd (j : ℕ) (hj : j ≤ 2^n) : ‖samples (masses μ) h j y‖ ≤ 2^k := by
    have b := (a i hi j hj).2 _ (closedBall_subset_closedBall
      (by unfold rad; exact div_le_self (by positivity) (by norm_num)) small)
    rwa [longMap_real,Chart.norm_embed] at b
  simpa only [Nat.cast_pow,Nat.cast_ofNat,samples] using
    path_of_iterates (N := 2^n) (x := y) safe (fun j hj => add_le_add_left (bd j hj) _)

theorem Tubular.lip (a : Tubular μ h k m n z) (km : k ≤ m)
    {i j : ℕ} (hi : i ≤ 2^n) (hj : j ≤ 2^n) {x y : CZ}
    (hx : x ∈ closedBall (inputPoint k (z i)) (rad m n / 2))
    (hy : y ∈ closedBall (inputPoint k (z i)) (rad m n / 2)) :
    ‖longMap (masses μ) h k j x - longMap (masses μ) h k j y‖ ≤
      2^(2*n+2*m+1)*‖x-y‖ := by
  obtain ⟨hol,bd⟩ := a i hi j hj
  have pos : 0 < rad m n := by unfold rad; positivity
  have sub : closedBall (inputPoint k (z i)) (rad m n / 2) ⊆
      closedBall (inputPoint k (z i)) (rad m n) := closedBall_subset_closedBall (by linarith)
  apply (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
    (fun u hu => (hol u (sub hu)).differentiableAt) _ hy hx
  intro u hu
  have inc : closedBall u (rad m n / 2) ⊆ closedBall (inputPoint k (z i)) (rad m n) :=
    closedBall_subset_closedBall' (by linarith [mem_closedBall.mp hu])
  rw [← norm_iteratedFDeriv_one]
  apply (Chart.derivative_bound (by positivity : 0 ≤ (2:ℝ)^k)
    (by positivity : 0 < rad m n / 2) 1 (by simp) (hol.mono inc)
    (fun v hv => bd _ (inc hv))).trans
  rw [pow_one,← half,ulp,one_div,inv_inv,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

def Zones (μ h : ℚ) (k m n : ℕ) (z : ℕ → Z) : Prop :=
  ∀ u : ℕ, (n+1)^2 ≤ 2*u →
    let J := Cell.loss m n (2^k+1)
    ∀ i ≤ 2^n, ∀ j ≤ 2^n, ∀ x y, ‖x-z i‖ ≤ (J+1)*ulp (4*u) →
      ‖y-z i‖ ≤ (J+1)*ulp (4*u) →
      ‖x‖ ≤ 2^k ∧ ‖samples (masses μ) h j x - samples (masses μ) h j y‖ ≤ J*‖x-y‖

theorem Tubular.zones (a : Tubular μ h k m n z) (km : k ≤ m)
    (hn : 20*m+10 ≤ n) : Zones μ h k m n z := by
  intro u hu J i hi j hj x y hx hy
  have cap : (2:ℝ)^k+1 ≤ 2^n := by
    have big := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show k+1 ≤ n by omega)
    rw [pow_succ] at big
    linarith [one_le_pow₀ (n := k) (by norm_num : (1:ℝ) ≤ 2)]
  obtain ⟨_,price,room,_⟩ := Cell.margins hn hu (by linarith [pow_pos (by norm_num : (0:ℝ)<2) k]) cap
  have fits : (J+1)*ulp (4*u) ≤ ulp ((n+1)^2) := by
    apply (mul_le_mul_of_nonneg_right room (ulp_pos _).le).trans
    apply le_trans _ (ulp_anti hu)
    rw [ulp,ulp,show 4*u = 2*u+2*u by omega,pow_add]
    exact le_of_eq (by field_simp)
  have xm := inner k hn (hx.trans fits)
  have b := (a i hi 0 (Nat.zero_le _)).2 _ (closedBall_subset_closedBall
    (by unfold rad; exact div_le_self (by positivity) (by norm_num)) xm)
  rw [longMap_real,Chart.norm_embed] at b
  have e := a.lip km hi hj xm (inner k hn (hy.trans fits))
  rw [longMap_real,longMap_real,← Chart.embed_sub,Chart.norm_embed,inputPoint,inputPoint,
    ← Chart.embed_sub,Chart.norm_embed] at e
  exact ⟨b,e.trans (mul_le_mul ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (by omega)).trans price) (Chart.scaled_dist ..) (norm_nonneg _) (by unfold J Cell.loss; positivity))⟩

/-- The learner uses only particular Taylor polynomials. The whole
launch disk works for any polynomial label, at every mesh index. -/
theorem Tubular.stencil (a : Tubular μ h k m n z) {i j : ℕ}
    (hi : i ≤ 2^n) (hj : j ≤ 2^n) (l : Coord) (p : Polynomial21) :
    Cell.Disk (ulp (Cell.bits m n)) (Chart.mass p * ((2:ℝ)^k+1)^p.totalDegree)
      (fun t => MvPolynomial.eval (samples (masses μ) h j (z i + Pi.single l t)) p) := by
  let f := longMap (masses μ) h k j
  have near (w : ℂ) (hw : w ∈ closedBall (0:ℂ) (4*ulp (Cell.bits m n))) :
      Cell.line k (z i) l w ∈ closedBall (inputPoint k (z i)) (rad m n) :=
    mem_closedBall_iff_norm.mpr ((Cell.line_dist (mem_closedBall_zero_iff.mp hw) _ _ _).trans
      (ulp_anti (show 2*n+m ≤ 3*n+2*m+2 by omega)))
  refine ⟨fun w => MvPolynomial.eval₂Hom Complex.ofRealHom (f (Cell.line k (z i) l w)) p,
    fun w hw => ?_,fun w hw => ?_,fun s _ => ?_⟩
  · exact (Cell.poly_hol p _).comp (((a i hi j hj).1 _ (near w hw)).comp (Cell.line_hol ..))
  · exact CellLie.eval_box_hom Complex.ofRealHom (fun b => by simp)
      (show 1 ≤ (2:ℝ)^k+1 from le_add_of_nonneg_left (by positivity))
      (((a i hi j hj).2 _ (near w hw)).trans (by linarith)) p
  · simp only [Cell.line_real,f]
    rw [← inputPoint,longMap_real,Cell.poly_real]

end ThreeBody.PredictionTarget.CellScale

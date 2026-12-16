module

public import ThreeBody.CouplingSeries
public import ThreeBody.Geometry
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Complex extension of the three spatial forces near a freely dilating
configuration. All norms on arrays are maximum norms, never Hermitian
squares in the analytic continuation of the Newtonian denominator. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Spatial
open Metric Set

abbrev State := Body → Fin 3 → ℂ

structure Input where
  m : Body → ℝ
  p : Triple
  v : Triple

structure Admits (a : Input) (R : ℝ) : Prop where
  radius : 0 < R
  positive : ∀ i, 0 < a.m i
  small : ∑ i, a.m i < R^3/64
  gap : ∀ i j, i ≠ j → ∃ k, R < |a.p j k - a.p i k|
  near : ∀ i k, |a.v i k - 5*a.p i k| < R/100

def lift (p : Triple) : State := fun i k => p i k
def Input.delta (a : Input) := lift (a.v - (5:ℝ) • a.p)
def edge (p : State) (i j : Body) (k : Fin 3) := p j k - p i k
def quad (p : State) (i j : Body) := ∑ k, edge p i j k ^ 2
def root (p : State) (i j : Body) := Complex.sqrt (quad p i j)
def Input.force (a : Input) (p : State) : State := fun i k =>
  ∑ j, if i = j then 0 else a.m j * edge p i j k / root p i j ^ 3

theorem entry (x : State) (i : Body) (k : Fin 3) : ‖x i k‖ ≤ ‖x‖ :=
  (norm_le_pi_norm _ _).trans (norm_le_pi_norm x i)

variable {a : Input} {R : ℝ} {p q : State} {i j : Body}
namespace Admits
variable (h : Admits a R)
include h

theorem drift : ‖a.delta‖ ≤ R/100 := by
  have := h.radius
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
  change ‖(↑(a.v i k - 5*a.p i k):ℂ)‖ ≤ _
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact (h.near i k).le

theorem safe (hp : ‖p-lift a.p‖ ≤ R/16) (ij : i ≠ j) :
    R^2/2 ≤ (quad p i j).re ∧ ∀ k, ‖edge p i j k‖^2 ≤ 2*(quad p i j).re := by
  have hr := h.radius
  have b (k : Fin 3) : ‖edge p i j k - ↑(a.p j k - a.p i k)‖ ≤ R/8 := by
    rw [show edge p i j k - ↑(a.p j k - a.p i k) =
      (p-lift a.p) j k - (p-lift a.p) i k by simp [edge,lift]; ring]
    exact (norm_sub_le _ _).trans (by linarith [entry (p-lift a.p) j k,entry (p-lift a.p) i k])
  have im (k : Fin 3) : (edge p i j k).im^2 ≤ (R/8)^2 := by
    have t := (Complex.abs_im_le_norm _).trans (b k)
    simp only [Complex.sub_im,Complex.ofReal_im,sub_zero] at t
    simpa using pow_le_pow_left₀ (abs_nonneg _) t 2
  let S := ∑ k, ‖edge p i j k‖^2
  have one (k : Fin 3) : ‖edge p i j k‖^2 ≤ S :=
    Finset.single_le_sum (f:=fun k => ‖edge p i j k‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  obtain ⟨k,hk⟩ := h.gap i j ij
  have d := norm_sub_norm_le (↑(a.p j k - a.p i k):ℂ) (edge p i j k)
  rw [norm_sub_rev,Complex.norm_real,Real.norm_eq_abs] at d
  have lo := (pow_le_pow_left₀ (by positivity : 0 ≤ 7*R/8)
    (by linarith [b k] : 7*R/8 ≤ ‖edge p i j k‖) 2).trans (one k)
  have e : S - 6*(R/8)^2 ≤ (quad p i j).re := by
    simp only [S,quad,Fin.sum_univ_three,Complex.add_re,Complex.sq_norm,Complex.normSq_apply,
      sq (edge p i j _),Complex.mul_re]
    linarith [im 0,im 1,im 2]
  exact ⟨by nlinarith,fun l => by nlinarith [one l]⟩

private theorem size (hp : ‖p-lift a.p‖ ≤ R/16) (ij : i ≠ j) :
    R^2/2 ≤ ‖root p i j‖^2 ∧ ∀ k, ‖edge p i j k‖ ≤ 2*‖root p i j‖ := by
  have e : root p i j ^ 2 = quad p i j := by
    rw [root,Complex.sqrt,← Complex.cpow_nat_mul]; norm_num
  have d := Complex.re_le_norm (quad p i j)
  rw [← e,norm_pow,e] at d
  obtain ⟨l,u⟩ := h.safe hp ij
  exact ⟨l.trans d,fun k => le_of_sq_le_sq (by nlinarith [u k]) (by positivity)⟩

theorem bound (hp : ‖p-lift a.p‖ ≤ R/16) : ‖a.force p‖ ≤ R/16 := by
  have hr := h.radius
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
  unfold Input.force
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ j, a.m j * (4/R^2))
  · apply Finset.sum_le_sum
    intro j _
    have hm := h.positive j
    split
    · rw [norm_zero]; positivity
    · rename_i ij
      obtain ⟨l,u⟩ := h.size hp ij
      have pos : 0 < ‖root p i j‖ := by nlinarith [norm_nonneg (root p i j)]
      rw [norm_div,norm_mul,norm_pow,Complex.norm_of_nonneg hm.le,mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ hm.le
      apply (div_le_div_of_nonneg_right (u k) (by positivity)).trans
      rw [show 2*‖root p i j‖/‖root p i j‖^3 = 2/‖root p i j‖^2 by field_simp]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
  · rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right h.small.le (by positivity : 0 ≤ 4/R^2)).trans_eq
      (by field_simp; ring)

theorem diff (hp : ‖p-lift a.p‖ ≤ R/16) : DifferentiableAt ℂ a.force p := by
  refine differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun k => ?_
  unfold Input.force
  apply DifferentiableAt.fun_sum
  intro j _
  by_cases ij : i = j
  · simp [ij]
  simp only [ite_eq_right ij]
  have hr := h.radius
  have d : quad p i j ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
    (.inl (lt_of_lt_of_le (by positivity) (h.safe hp ij).1))
  have dr : DifferentiableAt ℂ (fun x => root x i j) p :=
    (Complex.differentiableAt_sqrt d).comp p (by unfold quad edge; fun_prop)
  have nz : root p i j ≠ 0 := norm_pos_iff.mp (by
    nlinarith [(h.size hp ij).1,norm_nonneg (root p i j)])
  have de : DifferentiableAt ℂ (fun x => (a.m j:ℂ) * edge x i j k) p := by
    unfold edge; fun_prop
  simp only [div_eq_mul_inv]
  exact de.fun_mul ((dr.fun_pow 3).inv (pow_ne_zero 3 nz))

theorem lip (hp : ‖p-lift a.p‖ ≤ R/80) (hq : ‖q-lift a.p‖ ≤ R/80) :
    ‖a.force p-a.force q‖ ≤ 4*‖p-q‖ := by
  have hr := h.radius
  have b {x : State} (hx : x ∈ ball q (R/32)) : ‖x-lift a.p‖ ≤ R/16 := by
    rw [mem_ball,dist_eq_norm] at hx
    linarith [norm_sub_le_norm_sub_add_norm_sub x q (lift a.p)]
  have hd : DifferentiableOn ℂ a.force (ball q (R/32)) :=
    fun _ hx => (h.diff (b hx)).differentiableWithinAt
  have hm : MapsTo a.force (ball q (R/32)) (closedBall (a.force q) (R/8)) := by
    intro x hx
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [h.bound (b hx),h.bound (p:=q) (by linarith)])
  have m : p ∈ ball q (R/32) := by
    rw [mem_ball,dist_eq_norm]
    have := norm_sub_le_norm_sub_add_norm_sub p (lift a.p) q
    rw [norm_sub_rev (lift a.p)] at this
    linarith
  simpa only [dist_eq_norm,show R/8/(R/32) = 4 by field_simp; ring] using
    Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hm m

end Admits
end ThreeBody.Spatial

module

public import SpatialKAM.ProjectedAnalytic
import Mathlib.Tactic.Ring

/-! TB-73 / TB-79. Reduce an arbitrary projection direction to the
first axis, including the zero pole. Reflection separates the two
eccentricity components in the Hessian on that axis. -/
@[expose] public noncomputable section
namespace SpatialKAM.RPS.Projected
open KAM.Planetary KAM.Kepler Filter Real Topology

def safe (I q p : Fast) := ∀ i, 0 < I i ∧ (q i ^ 2 + p i ^ 2)/2 < I i
def along (u : Node) (q p : Fast) := u.1 • q + u.2 • p
def across (u : Node) (q p : Fast) := u.1 • p - u.2 • q
def axis : Node := (1,0)

variable {I q p : Fast}

theorem nearby (hi : ∀ i, 0 < I i) (q p : Fast) :
    ∀ᶠ s : ℝ in 𝓝 0, safe I (s • q) (s • p) := by
  refine eventually_all.mpr fun i => ?_
  have h : Continuous (fun s : ℝ => ((s • q) i ^ 2 + (s • p) i ^ 2)/2) := by fun_prop
  filter_upwards [h.continuousAt.eventually (gt_mem_nhds
    (by simpa using hi i : (((0:ℝ) • q) i ^ 2 + ((0:ℝ) • p) i ^ 2) / 2 < I i))] with s hs
  exact ⟨hi i,hs⟩

private theorem block (h : safe I q p) (t : Fast) (i : Fin 2) :
    (![t i,q i],![I i,p i]) ∈ poincareDom := h i

theorem periodic (h : safe I q p) (u : Node) (k : Fin 2 → ℤ) (t : Fast) :
    kernel u (q,I,p) (t + fun i => 2*π*k i) = kernel u (q,I,p) t := by
  have e (i : Fin 2) : point (q,I,p) (t + fun j => 2*π*k j) i = point (q,I,p) t i :=
    congrArg Prod.fst (poincare_periodic (m := 1) (κ := 1) (block h t i) (k i))
  rw [kernel,e,e]; rfl

theorem reflect (h : safe I q p) : mean axis (q,I,-p) = mean axis (q,I,p) := by
  have e (t : Fast) (i : Fin 2) : point (q,I,-p) t i = sigmaRefl (point (q,I,p) (-t) i) := by
    have a := congrArg Prod.fst (poincare_reflect (m := 1) (κ := 1) (block h (-t) i))
    simpa only [point, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply, neg_neg] using a
  have eq (t) : kernel axis (q,I,-p) t = kernel axis (q,I,p) (-t) := by
    rw [kernel,e,e,kernel]
    simp [project,axis,sigmaRefl,planeLength,planeSq_fin2,sub_eq_add_neg,add_comm,
      show ∀ a b : ℝ, (-a + b)^2 = (a + -b)^2 by intros; ring]
  unfold mean SecularForm.avg
  simp_rw [eq]
  rw [cell_integral_neg (periodic h axis)]

private theorem rotate_point (h : safe I q p) (θ : ℝ) (t : Fast) (i : Fin 2) :
    point (cos θ • q + sin θ • p,I,cos θ • p - sin θ • q) t i =
      rot (-θ) (point (q,I,p) (t + fun _ => θ) i) := by
  have a := congrArg Prod.fst (poincare_rotate (m := 1) (κ := 1) (-θ)
    (block h (t + fun _ => θ) i))
  simp only [rotBlock,rot,Matrix.cons_val_zero,Matrix.cons_val_one,Pi.add_apply,cos_neg,
    sin_neg,add_neg_cancel_right,neg_mul,sub_neg_eq_add] at a
  rw [add_comm (-(sin θ * q i)),← sub_eq_add_neg] at a
  simpa only [point,rot,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,cos_neg,
    sin_neg,neg_mul,sub_neg_eq_add] using a

theorem rotate (h : safe I q p) (r θ : ℝ) :
    mean (r*cos θ,r*sin θ) (q,I,p) =
      r^2 * mean axis (cos θ • q + sin θ • p,I,cos θ • p - sin θ • q) := by
  let u := (r*cos θ,r*sin θ)
  let x := (cos θ • q + sin θ • p,I,cos θ • p - sin θ • q)
  have pr (v) : project u v = r * project axis (rot (-θ) v) := by
    simp [u,axis,project,rot]; ring
  have sub (v w) : rot (-θ) v - rot (-θ) w = rot (-θ) (v-w) := by
    ext i; fin_cases i <;> simp [rot] <;> ring
  have eq (t) : kernel u (q,I,p) (t + fun _ => θ) = r^2 * kernel axis x t := by
    unfold x
    rw [kernel,pr,pr,kernel,rotate_point h,rotate_point h,sub,planeLength_rot]
    ring
  rw [mean,mean,← SecularForm.avg_const_mul,← funext eq]
  unfold SecularForm.avg
  rw [cell_integral_add (periodic h u)]

def form (I : Fast) (u : Node) (q p : Fast) :=
  Hessian I u (q,0,p) (q,0,p)

variable (hi : ∀ i, 0 < I i) (gap : I 0^2 < I 1^2)
include hi gap

theorem form_eq (u : Node) (q p : Fast) :
    form I u q p = iteratedDeriv 2 (fun s : ℝ => mean u (s • q,I,s • p)) 0 := by
  let z : Phase 3 := (Frame.extend p u.2, Frame.extend q u.1)
  have e (v : Fast) (a : ℝ) : Frame.firstTwo (Frame.extend v a) = v := by
    funext i; fin_cases i <;> rfl
  have hd : direction z = (q,0,p) := by simp only [direction,z,e]
  have hu : Ray.pole z = u := rfl
  have a := projected_hessian hi gap z
  rw [funext (on_line I z)] at a
  simp only [hd,hu,origin,Prod.smul_mk,Prod.mk_add_mk,zero_add,smul_zero,add_zero] at a
  exact a.symm

theorem orient (u : Node) (q p : Fast) :
    form I u q p = form I axis (along u q p) (across u q p) := by
  let c : ℂ := ⟨u.1,u.2⟩
  let θ := c.arg
  let r := ‖c‖
  let a := cos θ • q + sin θ • p
  let b := cos θ • p - sin θ • q
  have hu : (r*cos θ,r*sin θ) = u := by simp [r,θ,c]
  have he : (fun s : ℝ => mean u (s • q,I,s • p)) =ᶠ[𝓝 0]
      fun s => r^2 * mean axis (s • a,I,s • b) := by
    filter_upwards [nearby hi q p] with s hs
    have e := rotate hs r θ
    rw [hu,smul_comm (cos θ) s,smul_comm (sin θ) s,smul_comm (cos θ) s,
      smul_comm (sin θ) s,← smul_add,← smul_sub] at e
    exact e
  have ea : along u q p = r • a := by
    rw [← hu]; simp only [along,a,smul_add,mul_smul]
  have eb : across u q p = r • b := by
    rw [← hu]; simp only [across,b,smul_sub,mul_smul]
  rw [form_eq hi gap, he.iteratedDeriv_eq 2,iteratedDeriv_const_mul_field,
    ← form_eq hi gap,ea,eb]
  have hs : (r • a,(0:Fast),r • b) = r • ((a,0,b) : Args) := by simp [Prod.smul_mk]
  simp only [form,hs,map_smul,smul_apply,smul_eq_mul]
  ring

theorem split (q p : Fast) :
    form I axis q p = form I axis q 0 + form I axis 0 p := by
  have he : form I axis q (-p) = form I axis q p := by
    rw [form_eq hi gap,form_eq hi gap]
    apply Filter.EventuallyEq.iteratedDeriv_eq
    filter_upwards [nearby hi q p] with s hs
    rw [smul_neg,reflect hs]
  have e : (q,(0:Fast),p) = ((q,0,0) : Args) + (0,0,p) := by simp
  have f : (q,(0:Fast),-p) = ((q,0,0) : Args) - (0,0,p) := by simp
  simp only [form,e,f,map_add,map_sub,add_apply,sub_apply] at he ⊢
  linarith

end SpatialKAM.RPS.Projected

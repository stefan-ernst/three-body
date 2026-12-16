module

public import ThreeBody.SpatialDisk
public import ThreeBody.Dynamics
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Negative energy anywhere on the real deformation excludes the
bounded holomorphic disk. We need no final-motion classification. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Spatial
open Escape.Coupling Filter Topology Set Metric

def Input.E (a : Input) := energy a.m a.p a.v

theorem Input.continuous_E (a : Input) : Continuous (fun r => (a.deform r).E) := by
  simp only [Input.E,energy,binding,dot,Input.deform]
  fun_prop

namespace Disk
variable {a : Input} {Y : ℝ → ℂ → State} {g : ℂ → State}
  {m : Body → ℝ} {x v : Path 3} {r : ℝ}

private theorem constant (h : Solves m ray x v) (t : ℝ) (ht : 0 ≤ t) :
    energy m (x t) (v t) = energy m (x 0) (v 0) := by
  rcases ht.eq_or_lt with e|e
  · rw [← e]
  obtain ⟨_,_,u⟩ := exists_hasDerivAt_eq_slope (fun s => energy m (x s) (v s))
    (fun _ => 0) e (fun _ hs => (h.energy_deriv hs.1).continuousAt.continuousWithinAt)
    (fun _ hs => h.energy_deriv hs.1.le)
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp u.symm).resolve_right (sub_ne_zero.mpr e.ne'))

private def Far (x : Path 3) (i j : Body) :=
  Tendsto (fun t => separation (x t i) (x t j)) future atTop

private theorem nonnegative (h : Solves m ray x v)
    (a : Far x 0 1) (b : Far x 0 2) (c : Far x 1 2) :
    0 ≤ energy m (x 0) (v 0) := by
  have vanish {i j : Body} (f : Far x i j) :
      Tendsto (fun t => binding m (x t) i j) future (𝓝 0) := by
    simpa [binding,Function.comp_def] using (tendsto_inv_atTop_zero.comp f).const_mul (m i * m j)
  have lim := ((vanish a).add (vanish b)).add (vanish c)
  simp only [add_zero] at lim
  have low := lim.neg
  rw [neg_zero] at low
  apply le_of_tendsto low
  filter_upwards [(eventually_ge_atTop 0).filter_mono late] with t ht
  rw [← constant h t ht,energy]
  have b : 0 ≤ ∑ i, (m i / 2) * dot (v t i) (v t i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (div_nonneg (h.positive i).le (by norm_num))
      (dot_nonneg _)
  linarith

private theorem square (p : Triple) (i j : Body) :
    quad (lift p) i j = (↑(separation (p i) (p j)):ℂ) ^ 2 := by
  rw [← realRoot,root,Complex.sqrt,← Complex.cpow_nat_mul]
  norm_num

private theorem far {Z : ℝ → State} {y : State}
    (lim : Tendsto Z future (𝓝 y))
    (eq : ∀ t ≥ 0, Z t = lift ((1+5*t)⁻¹ • x t))
    (i j : Body) (ne : quad y i j ≠ 0) :
    Tendsto (fun t => separation (x t i) (x t j)) future atTop := by
  have c : Continuous (fun p : State => Real.sqrt ‖quad p i j‖) := by
    unfold quad edge; fun_prop
  have l := c.continuousAt.tendsto.comp lim
  let d := Real.sqrt ‖quad y i j‖ / 2
  have dp : 0 < d := half_pos (Real.sqrt_pos.mpr (norm_pos_iff.mpr ne))
  have lo : ∀ᶠ t in future, d < Real.sqrt ‖quad (Z t) i j‖ :=
    l.eventually_const_lt (half_lt_self (Real.sqrt_pos.mpr (norm_pos_iff.mpr ne)))
  have u : Tendsto (fun t : ℝ => 1+5*t) future atTop :=
    (tendsto_atTop_add_const_left atTop 1
      (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<5))).mono_left late
  apply tendsto_atTop_mono' future _ (u.const_mul_atTop dp)
  filter_upwards [lo,(eventually_ge_atTop 0).filter_mono late] with t ht ht0
  have hu : 0 < 1+5*t := by positivity
  have hd : 0 ≤ separation (x t i) (x t j) := Real.sqrt_nonneg _
  rw [eq t ht0,square,scaled _ hu,norm_pow,Complex.norm_of_nonneg (by positivity),
    Real.sqrt_sq (by positivity)] at ht
  exact ((lt_div_iff₀ hu).mp ht).le

-- The short pair need not have the same label at different parameters,
-- or at different times.
def product (p : State) := quad p 0 1 * quad p 0 2 * quad p 1 2

private theorem collapse (h : Disk a Y) (hr : r ∈ Ioo (0:ℝ) 1)
    (lim : Tendsto (fun t => Y t r) future (𝓝 (g r))) (neg : (a.deform r).E < 0) :
    product (g r) = 0 := by
  obtain ⟨x,v,s,hx,hv,e⟩ := h.real r hr
  by_contra bad
  simp only [product,mul_eq_zero,not_or] at bad
  have u := nonnegative s (far lim e 0 1 bad.1.1) (far lim e 0 2 bad.1.2) (far lim e 1 2 bad.2)
  rw [hx,hv] at u
  exact neg.not_ge u

private theorem inside (hr : r ∈ Ioo (0:ℝ) 1) : (r:ℂ) ∈ unitDisk := by
  rw [unitDisk,mem_ball,dist_zero_right,Complex.norm_of_nonneg hr.1.le]; exact hr.2

theorem energy_path (h : Disk a Y) (hr : r ∈ Ioo (0:ℝ) 1) :
    0 ≤ (a.deform r).E := by
  by_contra! neg
  obtain ⟨g,d,l⟩ := h.limit
  have q (i j : Body) : DifferentiableOn ℂ (fun z => quad (g z) i j) unitDisk := by
    unfold quad edge
    apply DifferentiableOn.fun_sum
    intro k _
    exact ((differentiableOn_pi.mp (differentiableOn_pi.mp d j) k).sub
      (differentiableOn_pi.mp (differentiableOn_pi.mp d i) k)).pow 2
  have p : DifferentiableOn ℂ (fun z => product (g z)) unitDisk :=
    ((q 0 1).mul (q 0 2)).mul (q 1 2)
  have near : Tendsto Complex.ofReal (𝓝[<] r) (𝓝[≠] (r:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact fun e => (show s < r from hs).ne (Complex.ofReal_injective e)
  have zeros : ∃ᶠ z in 𝓝[≠] (r:ℂ), product (g z) = 0 := by
    apply near.frequently
    apply Eventually.frequently
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hr),
      (a.continuous_E.continuousWithinAt (s:=Iio r)).tendsto.eventually_lt_const neg] with s hs he
    exact collapse h hs (l _ (inside hs)) he
  have z : (0:ℂ) ∈ unitDisk := mem_ball_self one_pos
  have u := (p.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    (g:=fun _ => 0) analyticOnNhd_const (convex_ball _ _).isPreconnected (inside hr) zeros z
  have e : g 0 = lift a.p := tendsto_nhds_unique (l _ z)
    (tendsto_const_nhds.congr' (((eventually_ge_atTop 0).filter_mono late).mono
      fun t ht => (h.free t ht).symm))
  have nonzero (i j : Body) (ij : i ≠ j) : quad (lift a.p) i j ≠ 0 := by
    rw [square]
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (h.apart i j ij).ne')
  change product (g 0) = 0 at u
  rw [e] at u
  exact mul_ne_zero (mul_ne_zero (nonzero 0 1 (by decide)) (nonzero 0 2 (by decide)))
    (nonzero 1 2 (by decide)) u

theorem energy_target (h : Disk a Y) : 0 ≤ a.E := by
  have e := le_of_tendsto_of_tendsto (tendsto_const_nhds (x:=(0:ℝ)))
    (a.continuous_E.continuousWithinAt (x:=1) (s:=Iio 1)).tendsto
    (show ∀ᶠ r in 𝓝[<] (1:ℝ), 0 ≤ (a.deform r).E from
      (eventually_mem_set.mpr (Ioo_mem_nhdsLT one_pos)).mono fun _ hr => h.energy_path hr)
  simpa using e

end Disk
end ThreeBody.Spatial

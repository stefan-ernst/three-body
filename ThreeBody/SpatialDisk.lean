module

public import ThreeBody.SpatialReadout
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A necessary test will concern this entire class of parameter disks,
not a particular Picard ball. The normalization removes linear growth. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Spatial
open Escape.Coupling Filter Topology Set Metric

def Input.deform (a : Input) (r : ℝ) : Input :=
  ⟨fun i => r * a.m i, a.p, fun i k => 5*a.p i k + r*(a.v i k-5*a.p i k)⟩

@[simp] theorem Input.deform_one (a : Input) : a.deform 1 = a := by
  simp [deform]

def unitDisk := ball (0:ℂ) 1

/-- A single locally bounded holomorphic interpolation of the normalized spatial
positions. We require ordinary dynamics only on the *open* real segment.
Neither the endpoint nor the complex points need solve an ODE. -/
structure Disk (a : Input) (Y : ℝ → ℂ → State) : Prop where
  apart : ∀ i j, i ≠ j → 0 < separation (a.p i) (a.p j)
  free : ∀ t ≥ 0, Y t 0 = lift a.p
  holo : ∀ t ≥ 0, DifferentiableOn ℂ (Y t) unitDisk
  bound : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∃ M : ℝ, ∀ t ≥ 0, ∀ z ∈ ball (0:ℂ) ρ, ‖Y t z‖ ≤ M
  real : ∀ r ∈ Ioo (0:ℝ) 1, ∃ x v : Path 3,
    Solves (a.deform r).m ray x v ∧ x 0 = a.p ∧ v 0 = (a.deform r).v ∧
    ∀ t ≥ 0, Y t r = lift ((1+5*t)⁻¹ • x t)

variable {a : Input} {R r : ℝ}

theorem Admits.deform (h : Admits a R) (hr : r ∈ Ioo (0:ℝ) 1) :
    Admits (a.deform r) R := by
  refine ⟨h.radius,fun i => mul_pos hr.1 (h.positive i),?_,h.gap,?_⟩
  · simp only [Input.deform,← Finset.mul_sum]
    have := Finset.sum_pos (s:=Finset.univ) (fun i _ => h.positive i) Finset.univ_nonempty
    exact (mul_le_of_le_one_left this.le hr.2.le).trans_lt h.small
  · intro i k
    simp only [Input.deform,add_sub_cancel_left,abs_mul,abs_of_pos hr.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr.2.le).trans_lt (h.near i k)

private theorem deform_iter (a : Input) (r : ℝ) (n : ℕ) :
    (a.deform r).iter n 1 = a.iter n r := by
  have delta : (a.deform r).delta = (r:ℂ) • a.delta := by
    funext i k
    simp [Input.deform,Input.delta,lift]
  have gravity (p : State) : (a.deform r).force p = (r:ℂ) • a.force p := by
    funext i k
    simp only [Input.deform,Input.force,Complex.ofReal_mul,Pi.smul_apply,smul_eq_mul,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split <;> ring
  induction n with
  | zero => rfl
  | succ n ih =>
    funext t
    have pull : (a.deform r).pull 1 (a.iter n r) = a.pull r (a.iter n r) := by
      funext s
      rw [Input.pull,Input.pull,one_smul,gravity]
      rfl
    simp only [Input.iter,Input.step,one_smul,ih,delta,pull]

theorem Admits.disk (h : Admits a R) : Disk a a.Y := by
  have sub : unitDisk ⊆ D := ball_subset_ball (by norm_num)
  refine ⟨?_,fun _ ht => h.free ht,?_,?_,?_⟩
  · intro i j ij
    simpa using h.solves.apart 0 le_rfl i j ij
  · intro t ht
    exact (differentiableOn_const _).add (((h.analytic ht).mono sub).const_smul (1+5*t)⁻¹)
  · intro ρ _ hρ
    refine ⟨‖lift a.p‖+R/80,?_⟩
    intro t ht z hz
    exact (norm_le_norm_sub_add (a.Y t z) (lift a.p)).trans (by
      rw [add_comm]; exact add_le_add le_rfl ((h.valid (sub (ball_subset_ball hρ.le hz))).near a ht))
  · intro r hr
    have b := h.deform hr
    refine ⟨_,_,b.solves,Input.position_zero _,Input.velocity_zero _,fun t ht => ?_⟩
    have e : (a.deform r).correction 1 = a.correction r := by
      funext s
      simp only [Input.correction,deform_iter]
    rw [← b.physical ht,e]
    rfl

namespace Disk
variable {Y : ℝ → ℂ → State}

/-- Even an order-independent bound on the normalized coefficients
would give this disk. No convergence at the target is assumed. -/
theorem of_series (c : ℕ → ℝ → State) (M : ℝ)
    (apart : ∀ i j, i ≠ j → 0 < separation (a.p i) (a.p j))
    (seed : ∀ t ≥ 0, c 0 t = lift a.p) (b : ∀ n, ∀ t ≥ 0, ‖c n t‖ ≤ M)
    (real : ∀ r ∈ Ioo (0:ℝ) 1, ∃ x v : Path 3,
      Solves (a.deform r).m ray x v ∧ x 0 = a.p ∧ v 0 = (a.deform r).v ∧
      ∀ t ≥ 0, (∑' n, (r:ℂ)^n • c n t) = lift ((1+5*t)⁻¹ • x t)) :
    Disk a (fun t z => ∑' n, z^n • c n t) := by
  have hm := (norm_nonneg _).trans (b 0 0 le_rfl)
  have major {ρ : ℝ} (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (z : ℂ) (hz : z ∈ ball (0:ℂ) ρ) :
      ‖z^n • c n t‖ ≤ M * ρ^n := by
    rw [mem_ball,dist_zero_right] at hz
    rw [norm_smul,norm_pow,mul_comm]
    exact mul_le_mul (b n t ht) (pow_le_pow_left₀ (norm_nonneg _) hz.le n) (by positivity) hm
  refine ⟨apart,?_,?_,?_,real⟩
  · intro t ht
    rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn]),pow_zero,one_smul,seed t ht]
  · intro t ht z hz
    obtain ⟨ρ,lo,hi⟩ := exists_between (mem_ball.mp hz)
    have hρ := dist_nonneg.trans lo.le
    have u := tendstoUniformlyOn_tsum (f:=fun n (w : ℂ) => w^n • c n t)
      (s:=ball (0:ℂ) ρ) ((summable_geometric_of_lt_one hρ hi).mul_left M)
      (fun n w hw => major n ht w hw)
    have d := u.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun s => by fun_prop) isOpen_ball
    exact (d.differentiableAt (isOpen_ball.mem_nhds (mem_ball.mpr lo))).differentiableWithinAt
  · intro ρ hρ hi
    exact ⟨_,fun _ ht z hz => tsum_of_norm_bounded
      (((summable_geometric_of_lt_one hρ.le hi).mul_left M).hasSum) (fun n => major n ht z hz)⟩

-- Choose the same limiting filter for every parameter. Compactness
-- gives pointwise limits; Schwarz upgrades this to local uniformity.
abbrev future : Filter ℝ := ↑(Ultrafilter.of (atTop : Filter ℝ))

theorem late : future ≤ atTop := Ultrafilter.of_le _

theorem limit (h : Disk a Y) : ∃ g : ℂ → State, DifferentiableOn ℂ g unitDisk ∧
    ∀ z ∈ unitDisk, Tendsto (fun t => Y t z) future (𝓝 (g z)) := by
  have localBound (z : ℂ) (hz : z ∈ unitDisk) :
      ∃ d M : ℝ, 0 < d ∧ ball z d ⊆ unitDisk ∧
        ∀ t ≥ 0, ∀ w ∈ ball z d, ‖Y t w‖ ≤ M := by
    obtain ⟨ρ,lo,hi⟩ := exists_between (mem_ball.mp hz)
    obtain ⟨M,b⟩ := h.bound ρ (dist_nonneg.trans_lt lo) hi
    obtain ⟨d,hd,sub⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds (mem_ball.mpr lo))
    exact ⟨d,M,hd,sub.trans (ball_subset_ball hi.le),fun t ht w hw => b t ht w (sub hw)⟩
  have point (z : ℂ) : ∃ v : State, z ∈ unitDisk → Tendsto (fun t => Y t z) future (𝓝 v) := by
    by_cases hz : z ∈ unitDisk
    · obtain ⟨d,M,hd,_,b⟩ := localBound z hz
      have m : ∀ᶠ t in future, Y t z ∈ closedBall (0:State) M :=
        (eventually_ge_atTop 0).filter_mono late |>.mono fun t ht => by
          rw [mem_closedBall,dist_zero_right]; exact b t ht z (mem_ball_self hd)
      obtain ⟨v,_,hv⟩ := (isCompact_closedBall (0:State) M).ultrafilter_le_nhds
        ((Ultrafilter.of (atTop : Filter ℝ)).map fun t => Y t z)
        (by rw [Ultrafilter.coe_map,le_principal_iff]; exact m)
      exact ⟨v,fun _ => hv⟩
    · exact ⟨0,fun h' => (hz h').elim⟩
  choose g hg using point
  have times : ∀ᶠ t in future, 0 ≤ t := (eventually_ge_atTop 0).filter_mono late
  refine ⟨g,?_,hg⟩
  suffices TendstoLocallyUniformlyOn Y g future unitDisk from
    this.differentiableOn (times.mono h.holo) isOpen_ball
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε he z hz
  obtain ⟨d,M,hd,sub,b⟩ := localBound z hz
  have lip (w : ℂ) (hw : w ∈ ball z d) (t : ℝ) (ht : 0 ≤ t) :
      dist (Y t w) (Y t z) ≤ 2*M/d * dist w z := by
    apply Complex.dist_le_div_mul_dist_of_mapsTo_ball ((h.holo t ht).mono sub) _ hw
    intro u hu
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [b t ht u hu,b t ht z (mem_ball_self hd)])
  have c : Continuous (fun w : ℂ => 2*M/d * dist w z) := by fun_prop
  have small : ∀ᶠ w in 𝓝 z, 2*M/d * dist w z < ε/3 :=
    c.continuousAt.tendsto.eventually_lt_const (by simp; positivity)
  refine ⟨ball z d ∩ {w | 2*M/d * dist w z < ε/3},
    mem_nhdsWithin_of_mem_nhds (inter_mem (ball_mem_nhds _ hd) small),?_⟩
  filter_upwards [times,Metric.tendsto_nhds.mp (hg z hz) (ε/3) (by positivity)] with t ht htz
  rintro w ⟨hw,hs⟩
  have u := le_of_tendsto ((hg w (sub hw)).dist (hg z hz))
    (times.mono (lip w hw))
  change 2*M/d * dist w z < ε/3 at hs
  have v := dist_triangle (g w) (g z) (Y t w)
  have l := dist_triangle (Y t w) (Y t z) (g z)
  rw [dist_comm (g z) (Y t w)] at v
  linarith [lip w hw t ht]

end Disk
end ThreeBody.Spatial

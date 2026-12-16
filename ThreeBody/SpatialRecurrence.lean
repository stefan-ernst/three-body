module

public import ThreeBody.SpatialPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Generation from the launch alone. Integrals appear in the proof of
correctness, but not in `Input.table` or any of its dependencies. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Spatial
open Escape.Coupling Escape.Coupling.Deform Filter Topology Set

def axis (i : Body) (k : Fin 3) : State →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin 3 => ℂ) k).comp
    (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Body => Fin 3 → ℂ) i)

namespace Input
variable (a : Input)

def update (n : ℕ) (x : Table3) : Frame := fun i k =>
  let v := Poly.C (if n = 0 then a.delta i k else 0)
  (v.add (((a.forces x n i k) n).kick.scale (n+1:ℂ))).drift

def table : ℕ → Table3 := fill (fun i k => Poly.C (a.p i k)) a.update

def vjet (i : Body) (k : Fin 3) (n : ℕ) (t : ℝ) :=
  axis i k (iteratedDeriv n (fun z => a.correction z t) 0)

theorem coord_eq (i : Body) (k : Fin 3) (t : ℝ) :
    a.coord i k t = fun z => ↑(a.p i k) + axis i k (a.displacement t z) / U t := by
  funext z
  change _ + (1+5*t)⁻¹ • a.displacement t z i k = _
  rw [Complex.real_smul,Complex.ofReal_inv,div_eq_inv_mul]
  rfl

end Input

variable {a : Input} {R t : ℝ} {n : ℕ} {x : Table3}
namespace Admits
variable (h : Admits a R)
include h

theorem coordinate (i : Body) (k : Fin 3) (ht : 0 ≤ t) :
    AnalyticAt ℂ (a.coord i k t) 0 := by
  rw [Input.coord_eq]
  have d := (axis i k).differentiable.comp_differentiableOn (h.analytic ht)
  exact analyticAt_const.add ((d.div_const _).analyticAt zero_mem)

theorem coord_jet (i : Body) (k : Fin 3) (ht : 0 ≤ t) (l : ℕ) :
    jet (a.coord i k) l t = (if l = 0 then ↑(a.p i k) else 0) +
      axis i k (iteratedDeriv l (a.displacement t) 0) / U t := by
  have d : DifferentiableOn ℂ (fun z => axis i k (a.displacement t z)) D :=
    (axis i k).differentiable.comp_differentiableOn (h.analytic ht)
  rw [jet,Input.coord_eq,iteratedDeriv_fun_add analyticAt_const.contDiffAt
    ((d.div_const (U t)).analyticAt zero_mem).contDiffAt,iteratedDeriv_const,
    iteratedDeriv_div_const,project _ (h.analytic ht)]

theorem position_step (i : Body) (k : Fin 3) (ht : 0 ≤ t) :
    jet (a.coord i k) (n+1) t = prim (a.vjet i k (n+1)) t / U t := by
  have r := prim_jet (fun _ hz => (h.valid hz).cont) h.correction_holo
    (fun _ hz => (h.valid hz).bound) ht (n+1) (mem_of_mem_nhds zero_mem)
  rw [h.coord_jet i k ht,ite_eq_right (by omega),zero_add]
  unfold Input.displacement
  rw [r.2]
  exact congrArg (· / U t) ((axis i k).intervalIntegral_comp_comm r.1).symm

private theorem pull_holo (s : ℝ) (hs : 0 ≤ s) :
    DifferentiableOn ℂ (fun z => a.pull z (a.correction z) s) D := by
  have hr := h.radius
  have p : DifferentiableOn ℂ (a.Y s) D :=
    (differentiableOn_const _).add ((h.analytic hs).const_smul (1+5*s)⁻¹)
  have f : DifferentiableOn ℂ (fun z => a.force (a.Y s z)) D := fun z hz =>
    DifferentiableAt.comp_differentiableWithinAt (g:=a.force) z
      (h.diff (((h.valid hz).near a hs).trans (by linarith))) (p z hz)
  exact (differentiableOn_id.smul f).const_smul ((1+5*s)^2)⁻¹

theorem velocity_step (b : a.Represents n x) (i : Body) (k : Fin 3) (ht : 0 ≤ t) :
    a.vjet i k (n+1) t = (if n = 0 then a.delta i k else 0) +
      (n+1:ℂ) * prim (fun s => jet (a.forceCoord i k) n s / U s^2) t := by
  let f := fun z => a.pull z (a.correction z)
  have hc : ∀ z ∈ D, ContinuousOn (f z) ray := fun z hz => h.continuous (h.valid hz) z
  have hb : ∀ z ∈ D, ∀ s ≥ 0, ‖f z s‖ ≤ 5*(R/40) := by
    have hr := h.radius
    exact fun _ hz _ hs => (h.size_pull (h.valid hz) hz hs).trans
      (div_le_self (by positivity) (one_le_pow₀ (by linarith)))
  have e : (fun z => a.correction z t) =ᶠ[𝓝 (0:ℂ)]
      (fun z => id z • a.delta + prim (f z) t) :=
    (eventually_mem_set.mpr zero_mem).mono fun _ hz => h.fixed hz ht
  have d := prim_holo hc h.pull_holo hb ht
  have r := prim_jet hc h.pull_holo hb ht (n+1) (mem_of_mem_nhds zero_mem)
  have dl : DifferentiableOn ℂ (fun z => id z • a.delta) D := by fun_prop
  rw [Input.vjet,e.iteratedDeriv_eq,iteratedDeriv_fun_add (dl.analyticAt zero_mem).contDiffAt
    (d.analyticAt zero_mem).contDiffAt,iteratedDeriv_smul_const analyticAt_id.contDiffAt,
    iteratedDeriv_id,r.2,map_add]
  congr 1
  · by_cases hn : n = 0 <;> simp [hn]
    rfl
  unfold prim
  rw [← (axis i k).intervalIntegral_comp_comm r.1,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht] at hs
  dsimp only
  rw [← project (axis i k) (h.pull_holo s hs.1)]
  have eq : (fun z => axis i k (f z s)) =
      fun z => z * a.forceCoord i k s z / U s ^ 2 := by
    funext z
    change ((1+5*s)^2)⁻¹ • (z * a.forceCoord i k s z) = _
    rw [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow,div_eq_inv_mul]; rfl
  rw [eq,iteratedDeriv_div_const,Known.shift_of_analytic
    ((h.force_model b i k).analytic s hs.1),mul_div_assoc]

private theorem next (b : a.Represents n x) (i : Body) (k : Fin 3) :
    Poly.Rep a.field 0 (n+1) (a.update n x i k) (jet (a.coord i k) (n+1)) := by
  have m : (if n = 0 then a.delta i k else 0) ∈ a.field := by
    split
    · exact a.delta_mem i k
    · exact a.field.zero_mem
  have v : Poly.Rep a.field 1 (n+1) _ (a.vjet i k (n+1)) :=
    ((Poly.Rep.const _ m).add (((h.force_model b i k).rep n le_rfl).kick.scale
      (n+1:ℂ) (a.field.add_mem (natCast_mem _ _) a.field.one_mem))).congr
      fun _ ht => (h.velocity_step b i k ht).symm
  exact v.drift.congr fun _ ht => (h.position_step i k ht).symm

theorem generated (n : ℕ) : a.Represents n (a.table n) := by
  let P := fun l (u : Frame) => ∀ i k, Poly.Rep a.field 0 l (u i k) (jet (a.coord i k) l)
  have base : P 0 (fun i k => Poly.C (a.p i k)) := fun i k =>
    (Poly.Rep.const _ (a.position_mem i k)).congr fun t ht => by
      simp [jet,Input.coord,h.free ht,lift]
  have step (l : ℕ) (_ : l < n) (u : Table3) (prev : ∀ m ≤ l, P m (u m)) :
      P (l+1) (a.update l u) := by
    have b : a.Represents l u := fun i k =>
      ⟨fun _ ht => h.coordinate i k ht,fun m hm => prev m hm i k⟩
    exact h.next b
  exact fun i k => ⟨fun _ ht => h.coordinate i k ht,fun l hl =>
    fill_spec P base n step l hl i k⟩

theorem length_rows (n : ℕ) {i j : Body} (ij : i ≠ j) :
    Models a.field n (a.lengths (a.table n) n i j) (fun t z => root (a.Y t z) i j) :=
  h.pair (h.generated n) ij

end Admits
end ThreeBody.Spatial

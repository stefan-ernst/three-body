module

public import ThreeBody.SpatialRows
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Taylor arithmetic in the deformation parameter. The table entries
are derivatives (no factorial division until the final readout). -/
@[expose] public section
noncomputable section
namespace ThreeBody.Spatial
open Escape.Coupling.Deform Poly Finset Filter Topology

-- At stage n only entries 0,…,n are specified. The same iteration
-- builds powers of pair squares and the nine position components.
def fill {α : Type} (seed : α) (step : ℕ → (ℕ → α) → α) : ℕ → ℕ → α
  | 0 => fun _ => seed
  | n+1 => let old := fill seed step n
           fun i => if i = n+1 then step n old else old i

theorem fill_spec {α : Type} {seed : α} {step : ℕ → (ℕ → α) → α}
    (P : ℕ → α → Prop) (base : P 0 seed)
    (n : ℕ) (advance : ∀ l < n, ∀ u, (∀ i ≤ l, P i (u i)) → P (l+1) (step l u))
    (i : ℕ) (hi : i ≤ n) : P i (fill seed step n i) := by
  induction n generalizing i with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hi; exact base
  | succ n ih =>
    have prev := ih (fun l hl => advance l (by omega))
    rw [fill]
    dsimp only
    split
    · subst i; exact advance n (by omega) _ prev
    · exact prev _ (by omega)

abbrev Jets := ℕ → Poly

namespace Jets
def const (c : ℂ) : Jets := fun i => C (if i = 0 then c else 0)
def add (x y : Jets) : Jets := fun i => (x i).add (y i)
def sub (x y : Jets) : Jets := fun i => (x i).sub (y i)
def mul (x y : Jets) : Jets := fun n =>
  total (fun j => ((x j).scale (n.choose j)).mul (y (n-j))) (n+1)

-- q w' = c q' w. The missing j=0 term on the left is q₀ wₙ₊₁.
def powerStep (q : Jets) (q₀ c : ℂ) (n : ℕ) (w : Jets) :=
  let rhs := total (fun j => ((q (j+1)).scale (n.choose j)).mul (w (n-j))) (n+1)
  let lhs := total (fun j => ((q (j+1)).scale (n.choose (j+1))).mul (w (n-j))) n
  ((rhs.scale c).sub lhs).scale q₀⁻¹

def power (q : Jets) (q₀ c w₀ : ℂ) (n : ℕ) : Jets :=
  fill (C w₀) (powerStep q q₀ c) n
end Jets

structure Models (F : Subfield ℂ) (n : ℕ) (x : Jets) (f : Scalar) : Prop where
  analytic : ∀ t ≥ 0, AnalyticAt ℂ (f t) 0
  rep : ∀ i ≤ n, Rep F 0 i (x i) (jet f i)

namespace Models
variable {F : Subfield ℂ} {n : ℕ} {x y : Jets} {f g : Scalar}

theorem const (c : ℂ) (hc : c ∈ F) : Models F n (Jets.const c) (fun _ _ => c) := by
  refine ⟨fun _ _ => analyticAt_const,fun i _ => ?_⟩
  exact (Rep.const (if i = 0 then c else 0) (by split <;> simp [hc])).congr
    fun _ _ => by simp [jet,iteratedDeriv_const]

theorem add (a : Models F n x f) (b : Models F n y g) :
    Models F n (x.add y) (fun t z => f t z + g t z) :=
  ⟨fun t ht => (a.analytic t ht).add (b.analytic t ht),fun i hi =>
    ((a.rep i hi).add (b.rep i hi)).congr fun t ht =>
      (iteratedDeriv_fun_add (a.analytic t ht).contDiffAt (b.analytic t ht).contDiffAt).symm⟩

theorem sub (a : Models F n x f) (b : Models F n y g) :
    Models F n (x.sub y) (fun t z => f t z - g t z) :=
  ⟨fun t ht => (a.analytic t ht).sub (b.analytic t ht),fun i hi =>
    ((a.rep i hi).sub (b.rep i hi)).congr fun t ht =>
      (iteratedDeriv_fun_sub (a.analytic t ht).contDiffAt (b.analytic t ht).contDiffAt).symm⟩

theorem mul (a : Models F n x f) (b : Models F n y g) :
    Models F n (x.mul y) (fun t z => f t z * g t z) := by
  refine ⟨fun t ht => (a.analytic t ht).mul (b.analytic t ht),fun i hi => ?_⟩
  apply (Rep.total (u:=fun j t => (i.choose j:ℂ)*jet f j t*jet g (i-j) t) (i+1)
    (p:=fun j => ((x j).scale (i.choose j)).mul (y (i-j))) (fun j hj =>
      ((a.rep j (by omega)).scale _ (natCast_mem _ _)).mul (b.rep _ (by omega)) (by omega))).congr
  intro t ht
  exact (iteratedDeriv_fun_mul (a.analytic t ht).contDiffAt (b.analytic t ht).contDiffAt).symm

private theorem advance {q₀ c : ℂ} (a : Models F n x f) (hq : q₀ ∈ F) (hc : c ∈ F)
    (e : ∀ t ≥ 0, f t 0 = q₀) (hn : q₀ ≠ 0) (d : ∀ t ≥ 0, AnalyticAt ℂ (g t) 0)
    (ode : ∀ t ≥ 0, ∀ᶠ z in 𝓝 (0:ℂ), f t z * deriv (g t) z = c * (deriv (f t) z * g t z))
    (l : ℕ) (hl : l+1 ≤ n) (w : Jets) (hw : ∀ i ≤ l, Rep F 0 i (w i) (jet g i)) :
    Rep F 0 (l+1) (Jets.powerStep x q₀ c l w) (jet g (l+1)) := by
  have terms (r : ℕ → ℕ) (m : ℕ) (hm : m ≤ l+1) := Rep.total
    (u:=fun j t => (r j:ℂ)*jet f (j+1) t*jet g (l-j) t)
    (p:=fun j => ((x (j+1)).scale (r j)).mul (w (l-j))) m
    (fun j hj => ((a.rep _ (by omega)).scale _ (natCast_mem _ _)).mul
      (hw _ (by omega)) (show j+1+(l-j) = l+1 by omega))
  apply ((((terms l.choose (l+1) le_rfl).scale c hc).sub
    (terms (fun j => l.choose (j+1)) l (by omega))).scale _ (F.inv_mem hq)).congr
  intro t ht
  have df := a.analytic t ht
  have dg := d t ht
  have b : (fun z => f t z * deriv (g t) z) =ᶠ[𝓝 (0:ℂ)]
      fun z => c * (deriv (f t) z * g t z) := ode t ht
  have u := b.iteratedDeriv_eq (n:=l)
  rw [iteratedDeriv_fun_mul df.contDiffAt dg.deriv.contDiffAt,
    iteratedDeriv_const_mul _ (df.deriv.fun_mul dg).contDiffAt,
    iteratedDeriv_fun_mul df.deriv.contDiffAt dg.contDiffAt,sum_range_succ'] at u
  simp only [← iteratedDeriv_succ',Nat.choose_zero_right,Nat.cast_one,one_mul,
    iteratedDeriv_zero,Nat.sub_zero,e t ht] at u
  have r : (∑ j ∈ range l, (l.choose (j+1):ℂ) * jet f (j+1) t *
      iteratedDeriv (l-(j+1)+1) (g t) 0) =
      ∑ j ∈ range l, (l.choose (j+1):ℂ) * jet f (j+1) t * jet g (l-j) t := by
    apply sum_congr rfl
    intro j hj
    rw [show l-(j+1)+1 = l-j by have := mem_range.mp hj; omega]
    rfl
  unfold jet at *
  rw [r] at u
  rw [← u,add_sub_cancel_left,inv_mul_cancel_left₀ hn]

theorem power {q₀ c w₀ : ℂ} (a : Models F n x f) (hq : q₀ ∈ F) (hc : c ∈ F)
    (hw : w₀ ∈ F) (e : ∀ t ≥ 0, f t 0 = q₀) (hs : q₀ ∈ Complex.slitPlane)
    (start : q₀ ^ c = w₀) :
    Models F n (x.power q₀ c w₀ n) (fun t z => f t z ^ c) := by
  let g := fun t z => f t z ^ c
  have d (t : ℝ) (ht : 0 ≤ t) : AnalyticAt ℂ (g t) 0 := by
    have p : DifferentiableOn ℂ (fun z : ℂ => z ^ c) Complex.slitPlane :=
      fun z hz => ((hasDerivAt_id' z).cpow_const hz).differentiableAt.differentiableWithinAt
    exact (p.analyticAt (Complex.isOpen_slitPlane.mem_nhds (by rw [e t ht]; exact hs))).comp
      (a.analytic t ht)
  have ode (t : ℝ) (ht : 0 ≤ t) : ∀ᶠ z in 𝓝 (0:ℂ),
      f t z * deriv (g t) z = c * (deriv (f t) z * g t z) := by
    have df := a.analytic t ht
    filter_upwards [df.eventually_analyticAt,df.continuousAt.preimage_mem_nhds
      (Complex.isOpen_slitPlane.mem_nhds (by rw [e t ht]; exact hs))] with z dz hz
    change f t z ∈ Complex.slitPlane at hz
    have nz := Complex.slitPlane_ne_zero hz
    unfold g
    rw [(dz.differentiableAt.hasDerivAt.cpow_const hz).deriv,Complex.cpow_sub _ _ nz,
      Complex.cpow_one]
    field_simp
  refine ⟨d,fill_spec (fun i p => Rep F 0 i p (jet g i)) ?_ n ?_⟩
  · exact (Rep.const w₀ hw).congr fun t ht => by simp [jet,g,e t ht,start]
  · exact fun l hl => advance a hq hc e (Complex.slitPlane_ne_zero hs) d ode l hl

end Models
end ThreeBody.Spatial

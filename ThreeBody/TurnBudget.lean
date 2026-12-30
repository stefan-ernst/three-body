module

public import ThreeBody.Dynamics
public import ThreeBody.EndpointGuard
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-240, TB-245. Pair variables for a regular clock, and a logarithmic
bound on clock time from two different interior rate estimates. -/
@[expose] public noncomputable section
namespace ThreeBody.TurnBudget
open Set

def energy (μ r : ℝ) (v : V3) := dot v v / 2 - μ/r

def eccentric (μ r : ℝ) (x v : V3) (k : Fin 3) :=
  (dot v v - μ/r) * x k - dot x v * v k

variable {x v : ℝ → V3} {r : ℝ → ℝ} {a F : V3} {μ t : ℝ}

private theorem force (y : V3)
    (ha : ∀ k, a k = F k - μ * x t k / r t ^ 3) :
    dot y a = dot y F - μ * dot y (x t) / r t ^ 3 := by
  unfold dot
  rw [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ha k]
  ring

/-- In pair time `dt/ds = r`, neither derivative divides by the gap
once `r v` and `x · v` are retained. `F` is the difference of external pulls. -/
theorem pair (hr : 0 < r t) (sq : dot (x t) (x t) = r t ^ 2)
    (dx : ∀ k, HasDerivAt (fun s => x s k) (v t k) t)
    (dv : ∀ k, HasDerivAt (fun s => v s k) (a k) t)
    (dr : HasDerivAt r (dot (x t) (v t) / r t) t)
    (ha : ∀ k, a k = F k - μ * x t k / r t ^ 3) :
    HasDerivAt (fun s => energy μ (r s) (v s)) (dot (v t) F) t ∧
    ∀ k,
      HasDerivAt (fun s => r s * v s k)
        ((2 * energy μ (r t) (v t) * x t k - eccentric μ (r t) (x t) (v t) k +
          r t ^ 2 * F k) / r t) t ∧
      HasDerivAt (fun s => eccentric μ (r s) (x s) (v s) k)
        (2 * dot (v t) F * x t k - dot (x t) F * v t k - dot (x t) (v t) * F k) t := by
  have swap (p q : V3) : dot p q = dot q p :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have vv := dot_deriv (p := v) (q := v) dv dv
  rw [swap a, force (v t) ha, swap (v t) (x t)] at vv
  have xv := dot_deriv (p := x) (q := v) dx dv
  rw [force (x t) ha, sq] at xv
  have pot := (hasDerivAt_const t μ).fun_div dr hr.ne'
  constructor
  · apply ((vv.div_const 2).fun_sub pot).congr_deriv
    field_simp
    ring
  intro k
  constructor
  · apply (dr.fun_mul (dv k)).congr_deriv
    rw [ha k]
    unfold energy eccentric
    field_simp
    ring
  · apply (((vv.fun_sub pot).fun_mul (dx k)).fun_sub (xv.fun_mul (dv k))).congr_deriv
    rw [ha k]
    field_simp
    ring

variable {S f : ℝ → ℝ} {B C h : ℝ}

/-- A cubic substitution removes the integrable singularity. Combining
both bounds *before* integrating costs only the log of the second cap. -/
theorem half (hh : 0 ≤ h) (hb : 0 < B)
    (ds : ∀ s ∈ Icc 0 (h^3), HasDerivAt S (f s) s)
    (pole : ∀ u ∈ Ioc 0 h, u^3 * f (u^3) ≤ C)
    (cap : ∀ u ∈ Ioc 0 h, u^2 * f (u^3) ≤ B) :
    S (h^3) - S 0 ≤ 3 * (1+C) * Real.log (1+B*h) := by
  let G := fun u : ℝ => 3 * (1+C) * Real.log (1+B*u) - S (u^3)
  let g := fun u : ℝ => 3 * (1+C) * (B/(1+B*u)) - f (u^3) * (3*u^2)
  have der (u : ℝ) (hu : u ∈ Icc 0 h) : HasDerivAt G (g u) u := by
    have up := hu.1
    have pos : 0 < 1+B*u := by positivity
    have pow : u^3 ∈ Icc 0 (h^3) :=
      ⟨by positivity, pow_le_pow_left₀ up hu.2 _⟩
    have d := (((hasDerivAt_id' u).const_mul B).const_add 1).log pos.ne'
    have e := (ds _ pow).comp (h := fun s : ℝ => s^3) u ((hasDerivAt_id' u).fun_pow 3)
    apply ((d.const_mul (3*(1+C))).sub e).congr_deriv
    simp [g]
  have pos (u : ℝ) (hu : u ∈ interior (Icc 0 h)) : 0 ≤ g u := by
    rw [interior_Icc] at hu
    have up := hu.1
    have hu' : u ∈ Ioc 0 h := ⟨up,hu.2.le⟩
    unfold g
    rw [sub_nonneg, ← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 1+B*u)]
    linarith only [cap u hu', mul_le_mul_of_nonneg_left (pole u hu') hb.le]
  have mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 h)
    (fun u hu => (der u hu).continuousAt.continuousWithinAt)
    (fun u hu => (der u (interior_subset hu)).hasDerivWithinAt) pos
  have e := mono (left_mem_Icc.mpr hh) (right_mem_Icc.mpr hh) hh
  simp [G] at e
  linarith

/-- A scalar price with no dependence on the origin of a link other
than subtracting a potential cannot separate two antipodal responses
on a recurrent set if all allowed links decrease that potential. -/
theorem stationary {X : Type*} {step : X → X} {P : X → ℝ}
    (decrease : ∀ x, P (step x) ≤ P x) (s z : X)
    (back : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, P s ≤ P (step^[n] z) + ε)
    {y w ans tol : ℝ} (one : |y-ans| ≤ tol + (P (step s) - P s))
    (two : |w-ans| ≤ tol + (P z - P s))
    (forward : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, P z ≤ P (step^[n] s) + ε) :
    |y-w| ≤ 2*tol ∧ P z = P s := by
  have dec (x : X) (n : ℕ) : P (step^[n] x) ≤ P x := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (decrease _).trans ih
  have ord (x v : X) (h : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, P v ≤ P (step^[n] x) + ε) :
      P v ≤ P x := by
    by_contra! lt
    obtain ⟨n,hn⟩ := h ((P v-P x)/2) (by linarith)
    linarith [dec x n]
  have eq := le_antisymm (ord s z forward) (ord z s back)
  refine ⟨?_,eq⟩
  rw [abs_le] at one two ⊢
  constructor <;> linarith [decrease s]

/-- At alternating dates the same state belongs to the pinned path
and to a competing path with a separated final observation. Only the
dependence of the price on the time label at that one state is charged. -/
theorem labelled {X : Type*} {n : ℕ} (a b : Fin n → ℝ)
    (order : ∀ i, a i < b i) (sep : ∀ i j, i < j → b i ≤ a j)
    (T : ℝ) (dates : ∀ i, 0 ≤ a i ∧ b i ≤ T)
    (V : ℝ → X → ℝ) (x z : ℝ → X) (s : X)
    (visits : ∀ i, x (a i) = s ∧ z (b i) = s)
    (dx : AntitoneOn (fun u => V u (x u)) (Icc 0 T))
    (dz : AntitoneOn (fun u => V u (z u)) (Icc 0 T))
    (p : Polynomial ℝ) (trace : ∀ u, p.eval u = V u s)
    {y w ans tol : ℝ} (start : V 0 (x 0) ≤ tol/4)
    (one : |y-ans| ≤ tol/2 + V T (x T)) (two : |w-ans| ≤ tol/2 + V T (z T))
    (apart : 2*tol < |y-w|) (positive : 0 < tol) : n ≤ p.natDegree := by
  let q := p - Polynomial.C (tol/2)
  have deg : q.natDegree ≤ p.natDegree :=
    (Polynomial.natDegree_sub_le ..).trans (by simp)
  apply le_trans (EndpointGuard.oscillations q a b order sep _) deg
  intro i
  obtain ⟨ha,hb⟩ := dates i
  have h := order i
  have ht : 0 ≤ T := by linarith
  have ha' : a i ∈ Icc 0 T := ⟨ha,by linarith⟩
  have hb' : b i ∈ Icc 0 T := ⟨by linarith,hb⟩
  have low : V (a i) (x (a i)) ≤ V 0 (x 0) := dx (left_mem_Icc.mpr ht) ha' ha
  have high : V T (z T) ≤ V (b i) (z (b i)) := dz hb' (right_mem_Icc.mpr ht) hb
  have pinned : V T (x T) ≤ V 0 (x 0) := dx (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  rw [(visits i).1] at low
  rw [(visits i).2] at high
  simp only [q,Polynomial.eval_sub,Polynomial.eval_C,trace]
  apply mul_neg_of_neg_of_pos (by linarith)
  rw [abs_le] at one two
  rcases lt_abs.mp apart with h'|h' <;> linarith

end ThreeBody.TurnBudget

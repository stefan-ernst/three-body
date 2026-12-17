module
public import ThreeBody.FlybyError
public import ThreeBody.FlybyRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! No integrals, time samples or limiting data in `predict`. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Spatial.Flyby
open Escape Escape.Coupling Set

def freeRow (a : Input) (i k : Body) :=
  (Poly.C (a.p i k)).add (Poly.C (a.delta i k)).drift

def table (a : Input) (B : ℝ) (m : ℕ) : ℕ → Frame
  | 0 => freeRow a
  | n+1 => fun i k =>
    (freeRow a i k).add (forceRow a B m (table a B m n) i k).kick.drift

def degree (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => forceDegree (degree m n) m + 1

def sample (a : Input) (B : ℝ) (m n : ℕ) (t : ℝ) : Triple := fun i k =>
  (Deform.U t * (table a B m n i k).read (degree m n) (Deform.U t) (Deform.S t)).re

def predict (a : Input) (B : ℝ) (m n : ℕ) (t : ℝ) (i j : Body) :=
  separation (sample a B m n t i) (sample a B m n t j)

variable {F : Subfield ℂ} {a : Input} {R B t : ℝ} {m n : ℕ}

namespace Contains
variable (c : Contains F a B)
include c

theorem free (d : ℕ) (i k : Body) :
    Poly.Rep F 0 (d+1) (freeRow a i k) (fun t => ↑(line a t i k)) := by
  have b : a.delta i k ∈ F := by
    simp only [Input.delta,lift,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_sub,
      Complex.ofReal_mul,Complex.ofReal_ofNat]
    exact F.sub_mem (c.vel i k) (F.mul_mem (by simp) (c.pos i k))
  apply ((Poly.Rep.const _ (c.pos i k)).add (Poly.Rep.const _ b).drift).congr
  intro s hs
  simp only [prim,intervalIntegral.integral_const,sub_zero,Complex.real_smul,line,
    Input.delta,lift,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_div]
  change _ + _ / Deform.U s = _ / Deform.U s
  have := Deform.nz hs
  field_simp
  unfold Deform.U
  push_cast
  ring

theorem generated (m n : ℕ) : ModelsFrame F (degree m n) (table a B m n)
    (point a (rounds a B m n)) := by
  induction n with
  | zero =>
    intro i k
    exact (c.free 0 i k).congr fun _ _ => by simp [point,rounds,part,prim]
  | succ n ih =>
    intro i k
    have f := ih.forces c m i k
    have v : Poly.Rep F 1 (forceDegree (degree m n) m+1)
        (forceRow a B m (table a B m n) i k).kick
        (fun t => axis i k (rounds a B m (n+1) t)) := by
      apply f.kick.congr
      intro s hs
      rw [rounds,prim,prim,← (axis i k).intervalIntegral_comp_comm
        (onArc (approx_cont a B m (rounds_cont a B m n)) le_rfl hs)]
      apply intervalIntegral.integral_congr
      intro r _
      change ↑(trial a B m (rounds a B m n) r i k) / Deform.U r^2 =
        (Power.U r^2)⁻¹ • (trial a B m (rounds a B m n) r i k:ℂ)
      rw [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow,div_eq_inv_mul]
      rfl
    apply ((c.free _ i k).add v.drift).congr
    intro s hs
    have real := lift_prim (rounds_cont a B m (n+1)) (fun _ hr => rounds_real a B m (n+1) hr) hs
    rw [point,Complex.ofReal_add,Complex.ofReal_div]
    congr 1
    rw [prim, (axis i k).intervalIntegral_comp_comm (onArc (rounds_cont a B m (n+1)) le_rfl hs)]
    exact congrArg (fun x => axis i k x / Deform.U s) real.symm

theorem coefficients (m n : ℕ) (i k : Body) (j l : ℕ) :
    (table a B m n i k).slot j l ∈ F :=
  (c.generated m n i k).good.slot_mem j l

end Contains

theorem sample_eq (a : Input) (B : ℝ) (m n : ℕ) (ht : 0 ≤ t) :
    sample a B m n t = track a (rounds a B m n) t := by
  have c : Contains ⊤ a B := ⟨by simp,by simp,by simp,by simp⟩
  funext i k
  have b := c.generated m n i k
  rw [sample,b.good.collect t,b.eq t ht,← scale a _ ht]
  change ((Power.U t:ℂ) * ↑((Power.U t)⁻¹ * track a (rounds a B m n) t i k)).re = _
  rw [← Complex.ofReal_mul,mul_inv_cancel_left₀ (Power.up ht).ne',Complex.ofReal_re]

namespace Corridor
variable {x v : Path 3} (h : Corridor a R B)
include h

theorem truncation (e : Enough R B m n) (ht : 0 ≤ t) (s : Solves a.m (Icc 0 t) x v)
    (hx : x 0 = a.p) (hv : v 0 = a.v) (i j : Body) :
    |separation (x t i) (x t j)-predict a B m n t i j| ≤ R*t/2/2^n := by
  have := h.radius
  rw [predict,sample_eq a B m n ht]
  exact (h.distance ht s hx hv i j (rounds_cont a B m n) (by positivity)
    (fun _ hs => h.error e hs)).trans_eq (by ring)

theorem finite_query (ht : 0 ≤ t) (s : Solves a.m (Icc 0 t) x v)
    (hx : x 0 = a.p) (hv : v 0 = a.v) (p k : ℕ) (budget : R*t ≤ 2^k)
    (e : Enough R B m (p+k)) (i j : Body) :
    2*|separation (x t i) (x t j)-predict a B m (p+k) t i j| ≤ 1/2^p := by
  apply le_trans (mul_le_mul_of_nonneg_left (h.truncation e ht s hx hv i j) (by norm_num))
  rw [pow_add]
  field_simp
  linarith

end Corridor
end ThreeBody.Spatial.Flyby

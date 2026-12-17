module
public import ThreeBody.ClippedRows
public import ThreeBody.ClippedError
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace ThreeBody.Spatial.Clip
open Escape Escape.Power Escape.Coupling Set

structure Plan where
  H : ℝ
  N : ℕ
  d : ℕ
  n : ℕ

namespace Plan
variable (c : Plan)

def w := weights c.H (width c.H c.N) c.d
def rate := 4*(c.H^3*2^c.N/2^c.n)

def formula (a : Input) (t : ℝ) : Triple := fun i k =>
  (Deform.U t * (table a c.w c.d c.n i k).read (degree c.d c.n) (Deform.U t) (Deform.S t)).re

def predict (a : Input) (t : ℝ) (i j : Body) :=
  separation (c.formula a t i) (c.formula a t j)

theorem exact (a : Input) {t : ℝ} (ht : 0 ≤ t) :
    c.formula a t = Flyby.track a (loop a c.w c.n) t := by
  funext i k
  have b := generated a (degree_weights c.H (width c.H c.N) c.d) c.n i k
  rw [formula,w,b.good.collect t,b.eq t ht,← Flyby.scale a _ ht]
  change ((U t:ℂ) * ↑((U t)⁻¹ * Flyby.track a (loop a c.w c.n) t i k)).re = _
  rw [← Complex.ofReal_mul,mul_inv_cancel_left₀ (Power.up ht).ne',Complex.ofReal_re]
  rfl

structure Valid : Prop where
  large : 1 ≤ c.H
  big : 2*(K c.H+1) ≤ (c.N:ℝ)
  fine : Fine c.H (width c.H c.N) c.d c.n

theorem refine_order {H ε : ℝ} (h : 1 ≤ H) (e : 0 < ε) :
    ∃ c : Plan, c.H = H ∧ c.Valid ∧ c.rate ≤ ε := by
  have hp : 0 < H := by linarith
  obtain ⟨N,big⟩ := exists_nat_gt (2*(K H+1))
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (4*(H^3*2^N)/ε) (by norm_num : (1:ℝ) < 2)
  obtain ⟨d,hd⟩ := exists_nat_gt ((3*H^5*width H N^2*2^n)^2)
  have dp : 0 < (d:ℝ) := lt_of_le_of_lt (sq_nonneg _) hd
  refine ⟨⟨H,N,d,n⟩,rfl,⟨h,big.le,(by exact_mod_cast dp.ne'),hd.le⟩,?_⟩
  change 4*(H^3*2^N/2^n) ≤ ε
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ e] at hn
  linarith

end Plan

def normed (x : Path 3) (t : ℝ) := (U t)⁻¹ • x t
def gap (x : Path 3) (t : ℝ) (i j : Body) :=
  separation (normed x t i) (normed x t j)

def Inside (a : Input) (x : Path 3) (T H : ℝ) :=
  ∀ t ∈ Icc 0 T, Band a H (normed x t)

variable {a : Input} {x v : Path 3} {T t : ℝ} {c : Plan}

theorem Flight.truncation (s : Flight a x v T) (ok : c.Valid) (b : Inside a x T c.H)
    (ht : t ∈ Icc 0 T) (i j : Body) :
    |separation (x t i) (x t j)-c.predict a t i j| ≤ t*c.rate := by
  have := ok.large
  have hp : 0 < c.H := by linarith
  rw [Plan.predict,c.exact a ht.1]
  exact (change_bound _ _ i j (by have := ht.1; positivity)
    (s.position_error b ok.big ok.fine ht)).trans_eq (by unfold Plan.rate; ring)

theorem Flight.normal_error (s : Flight a x v T) (ok : c.Valid) (b : Inside a x T c.H)
    (ht : t ∈ Icc 0 T) (i j : Body) :
    |gap x t i j-c.predict a t i j/U t| ≤ c.rate := by
  have u := Power.up ht.1
  rw [gap,normed,scaled _ u,← sub_div,abs_div,abs_of_pos u,div_le_iff₀ u]
  have hp : 0 < c.H := by linarith [ok.large]
  apply (s.truncation ok b ht i j).trans
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by unfold U; linarith [ht.1]) (by unfold Plan.rate; positivity)

theorem Flight.restrict (s : Flight a x v T) (ht : t ≤ T) : Flight a x v t :=
  ⟨⟨s.sol.positive,fun u hu => s.sol.apart u (Icc_subset_Icc_right ht hu),
    fun u hu => s.sol.velocity u (Icc_subset_Icc_right ht hu),
    fun u hu => s.sol.gravity u (Icc_subset_Icc_right ht hu)⟩,s.pos,s.speed⟩

end ThreeBody.Spatial.Clip

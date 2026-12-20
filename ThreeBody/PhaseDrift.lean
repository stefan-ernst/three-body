module

public import ThreeBody.ClippedForce
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Sensitivity in the similarity direction. At every date a body is
isolated on one Cartesian axis. The force on it has a persistent sign
for a uniform short interval, giving a lower as well as an upper bound
on the velocity change. No assumption on recurrence or orbital phase. -/
@[expose] public section
noncomputable section
namespace ThreeBody.PhaseDrift
open Set Spatial

def pos (x : Path 3) (a t : ℝ) : Triple := (a^2)⁻¹ • x (a^3*t)
def vel (v : Path 3) (a t : ℝ) : Triple := a • v (a^3*t)

variable {m : Body → ℝ} {x v : Path 3} {H a b t : ℝ}

theorem similarity_on {I : Set ℝ} (sol : Solves m I x v) (ha : 0 < a)
    (ht : ∀ u ∈ I, a^3*u ∈ I) :
    Solves m I (pos x a) (vel v a) := by
  refine ⟨sol.positive,?_,?_,?_⟩
  · intro u hu i j ij
    rw [pos,scaled _ (by positivity : 0 < a^2)]
    exact div_pos (sol.apart _ (ht u hu) i j ij) (by positivity)
  · intro u hu i k
    have e := (hasDerivAt_id' u).const_mul (a^3)
    convert! ((sol.velocity _ (ht u hu) i k).comp u e).const_mul (a^2)⁻¹ using 1
    simp only [vel,Pi.smul_apply,smul_eq_mul]
    field_simp
  · intro u hu i k
    have e := (hasDerivAt_id' u).const_mul (a^3)
    convert! ((sol.gravity _ (ht u hu) i k).comp u e).const_mul a using 1
    simp only [pos,accel,scaled _ (by positivity : 0 < a^2),Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    split
    · ring
    · simp only [Pi.smul_apply,smul_eq_mul]
      field_simp

theorem similarity (sol : Solves m (Ici 0) x v) (ha : 0 < a) :
    Solves m (Ici 0) (pos x a) (vel v a) :=
  similarity_on sol ha fun _ hu => mul_nonneg (by positivity) hu

/-- Bounds on the reference orbit. Distances, not the position of the
center of mass, are bounded. `H` can be enlarged to an integer. -/
structure Safe (m : Body → ℝ) (x v : Path 3) (H : ℝ) : Prop where
  sol : Solves m (Ici 0) x v
  large : 1 ≤ H
  light : ∀ i, 1/H ≤ m i
  total : ∑ i, m i ≤ H
  edges : ∀ t ≥ 0, ∀ i j, i ≠ j →
    1/H ≤ separation (x t i) (x t j) ∧ separation (x t i) (x t j) ≤ H
  speed : ∀ t ≥ 0, ∀ i k, |v t i k| ≤ H

def width (H : ℝ) := 1/H/4
def lag (H : ℝ) := width H/4/H
def rate (H : ℝ) := (1/H)*(width H/2)/H^3

private theorem isolated (p : Triple) (hp : 0 < H)
    (sep : 1/H ≤ separation (p 0) (p 1)) :
    ∃ i k : Body, ∃ r : ℝ, |r| = 1 ∧
      ∀ j, i ≠ j → width H ≤ r*(p j k-p i k) := by
  have wide : ∃ k, 2*width H ≤ |p 1 k-p 0 k| := by
    by_contra! small
    have sq (k : Body) : (p 1 k-p 0 k)^2 < (2*width H)^2 := by
      rw [← sq_abs]
      exact pow_lt_pow_left₀ (small k) (abs_nonneg _) (by decide)
    have e := pow_le_pow_left₀ (by positivity) sep 2
    rw [separation,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_three] at e
    unfold width at sq
    nlinarith [sq 0,sq 1,sq 2]
  obtain ⟨k,hk⟩ := wide
  have hw : 0 < width H := by unfold width; positivity
  rcases le_abs.mp hk with h|h
  · by_cases h2 : width H ≤ p 2 k-p 0 k
    · refine ⟨0,k,1,abs_one,?_⟩
      intro j hj
      fin_cases j <;> norm_num at hj <;> norm_num <;> linarith
    · refine ⟨1,k,-1,by norm_num,?_⟩
      intro j hj
      fin_cases j <;> norm_num at hj <;> norm_num <;> linarith
  · by_cases h2 : width H ≤ p 2 k-p 1 k
    · refine ⟨1,k,1,abs_one,?_⟩
      intro j hj
      fin_cases j <;> norm_num at hj <;> norm_num <;> linarith
    · refine ⟨0,k,-1,by norm_num,?_⟩
      intro j hj
      fin_cases j <;> norm_num at hj <;> norm_num <;> linarith

private theorem slope {f g : ℝ → ℝ} (der : ∀ u ≥ 0, HasDerivAt f (g u) u)
    (ha : 0 ≤ a) (hab : a < b) :
    ∃ u ∈ Ioo a b, f b-f a = g u*(b-a) := by
  obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope f g hab
    (fun u hu => (der u (ha.trans hu.1)).continuousAt.continuousWithinAt)
    (fun u hu => der u (ha.trans hu.1.le))
  exact ⟨u,hu,((eq_div_iff (sub_pos.mpr hab).ne').mp e).symm⟩

namespace Safe
variable (s : Safe m x v H)
include s

theorem hpos : 0 < H := zero_lt_one.trans_le s.large

theorem move (ha : 0 ≤ a) (hab : a < b) (i k : Body) :
    |x b i k-x a i k| ≤ H*(b-a) := by
  obtain ⟨u,hu,e⟩ := slope (f:=fun t => x t i k) (g:=fun t => v t i k)
    (fun _ ht => s.sol.velocity _ ht i k) ha hab
  rw [e,abs_mul,abs_of_pos (sub_pos.mpr hab)]
  exact mul_le_mul_of_nonneg_right (s.speed _ (ha.trans hu.1.le) i k) (sub_nonneg.mpr hab.le)

private theorem pull (ht : 0 ≤ t) (i k : Body) {r : ℝ}
    (side : ∀ j, i ≠ j → width H/2 ≤ r*(x t j k-x t i k)) :
    rate H ≤ r*accel m (x t) i k := by
  have hp := s.hpos
  have rp : 0 < rate H := by unfold rate width; positivity
  let term := fun j => r*(if i = j then 0 else
    m j * (x t j k-x t i k) / separation (x t i) (x t j)^3)
  have h (j : Body) (ij : i ≠ j) : rate H ≤ term j := by
    have e := s.edges _ ht i j ij
    have pos := s.sol.apart _ ht i j ij
    unfold term
    rw [ite_eq_right ij,mul_div_assoc',mul_left_comm]
    have num := mul_le_mul (s.light j) (side j ij) (by unfold width; positivity)
      (s.sol.positive j).le
    exact div_le_div₀ ((by unfold width; positivity : 0 ≤ 1/H*(width H/2)).trans num)
      num (by positivity) (pow_le_pow_left₀ pos.le e.2 3)
  rw [accel,Finset.mul_sum]
  let j : Body := if i = 0 then 1 else 0
  refine (h j (by fin_cases i <;> decide)).trans
    (Finset.single_le_sum (f:=term) ?_ (Finset.mem_univ j))
  intro l _
  by_cases il : i = l
  · simp [term,il]
  exact rp.le.trans (h l il)

theorem drift (ha : 0 ≤ a) (hab : a < b) (short : b-a ≤ lag H) :
    ∃ i k, rate H*(b-a) ≤ |v b i k-v a i k| := by
  have hp := s.hpos
  obtain ⟨i,k,r,hr,hi⟩ := isolated (x a) hp (s.edges a ha 0 1 (by decide)).1
  obtain ⟨u,hu,e⟩ := slope (f:=fun t => v t i k) (g:=fun t => accel m (x t) i k)
    (fun _ ht => s.sol.gravity _ ht i k) ha hab
  have near (j : Body) : |r*(x u j k-x a j k)| ≤ width H/4 := by
    rw [abs_mul,hr,one_mul]
    apply (s.move ha hu.1 j k).trans
    rw [mul_comm,← le_div_iff₀ hp]
    exact (sub_le_sub_right hu.2.le a).trans short
  have h := s.pull (ha.trans hu.1.le) i k (r:=r) (by
    intro j ij
    linarith [hi j ij,abs_le.mp (near i),abs_le.mp (near j)])
  refine ⟨i,k,?_⟩
  rw [e,abs_mul,abs_of_pos (sub_pos.mpr hab)]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hab.le)
  simpa only [abs_mul,hr,one_mul] using h.trans (le_abs_self _)

theorem upper (ha : 0 ≤ a) (hab : a < b) (i k : Body) :
    |v b i k-v a i k| ≤ H^3*(b-a) := by
  obtain ⟨u,hu,e⟩ := slope (f:=fun t => v t i k) (g:=fun t => accel m (x t) i k)
    (fun _ ht => s.sol.gravity _ ht i k) ha hab
  have band : Clip.Band ⟨m,x 0,v 0⟩ H (x u) :=
    ⟨s.large,s.sol.positive,s.total,s.edges u (ha.trans hu.1.le)⟩
  rw [e,abs_mul,abs_of_pos (sub_pos.mpr hab)]
  exact mul_le_mul_of_nonneg_right (band.size i k) (sub_nonneg.mpr hab.le)

end Safe
end ThreeBody.PhaseDrift

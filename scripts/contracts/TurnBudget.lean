import Newton
import ThreeBody.TurnBudget
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Review.TurnBudget
open Set

abbrev Vec := Fin 3 → ℝ
def inner (x y : Vec) := ∑ k, x k * y k

def pull (m : Fin 3 → ℝ) (x : State) (i k : Fin 3) :=
  ∑ j ∈ Finset.univ.erase i, m j * (x j k - x i k) / distance (x i) (x j)^3

def lrl (μ r : ℝ) (d u : Vec) (k : Fin 3) :=
  (inner u u - μ/r)*d k - inner d u*u k

theorem binary {m : Fin 3 → ℝ} {I : Set ℝ} {q v : History} {t : ℝ}
    (h : newton m I q v) (ht : t ∈ I) {i j : Fin 3} (ij : i ≠ j) :
    let r := fun s => distance (q s i) (q s j)
    let d := fun s => q s j - q s i
    let u := fun s => v s j - v s i
    let μ := m i + m j
    let F := fun k => pull m (q t) j k - pull m (q t) i k + μ*d t k / r t^3
    HasDerivAt (fun s => inner (u s) (u s)/2 - μ/r s) (inner (u t) F) t ∧
    ∀ k, HasDerivAt (fun s => r s * u s k)
      ((2*(inner (u t) (u t)/2 - μ/r t)*d t k - lrl μ (r t) (d t) (u t) k +
        r t^2*F k)/r t) t ∧
      HasDerivAt (fun s => lrl μ (r s) (d s) (u s) k)
        (2*inner (u t) F*d t k - inner (d t) F*u t k - inner (d t) (u t)*F k) t := by
  intro r d u μ F
  have sol := (equations ..).mpr h
  apply ThreeBody.TurnBudget.pair (x := d) (v := u) (r := r) (F := F)
    (a := fun k => pull m (q t) j k - pull m (q t) i k) (μ := μ)
    (h.2.1 t ht i j ij) _ (sol.edge_velocity ht i j) _ (sol.distance_deriv ht ij)
  · intro k
    exact (add_sub_cancel_right _ _).symm
  · exact (ThreeBody.length_sq (d t)).symm.trans
      (congrArg (· ^ 2) (ThreeBody.edge_length (q t i) (q t j)))
  · exact fun k => (h.2.2.2 t ht j k).fun_sub (h.2.2.2 t ht i k)

/-- Both ends of a direction piece, with the comparison rates explicit. -/
theorem piece (S f : ℝ → ℝ) (a h B C : ℝ)
    (hh : 0 ≤ h) (hb : 0 < B)
    (ds : ∀ s ∈ Icc a (a+2*h^3), HasDerivAt S (f s) s)
    (rates : ∀ u ∈ Ioc 0 h, ∀ s ∈ ({a+u^3, a+2*h^3-u^3} : Set ℝ),
      u^3*f s ≤ C ∧ u^2*f s ≤ B) :
    S (a+2*h^3) - S a ≤ 6*(1+C)*Real.log (1+B*h) := by
  have hp : 0 ≤ h^3 := pow_nonneg hh _
  have l := ThreeBody.TurnBudget.half (S := fun s => S (a+s)) (f := fun s => f (a+s))
    (C := C) hh hb (fun s hs => by
      have d := ds (a+s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      simpa [Function.comp_def] using d.comp (h := fun u => a+u) s ((hasDerivAt_id' s).const_add a))
    (fun u hu => (rates u hu _ (Or.inl rfl)).1) (fun u hu => (rates u hu _ (Or.inl rfl)).2)
  have r := ThreeBody.TurnBudget.half (S := fun s => -S (a+2*h^3-s))
    (f := fun s => f (a+2*h^3-s)) (C := C) hh hb (fun s hs => by
      have d := ds (a+2*h^3-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      simpa [Function.comp_def] using
        (d.comp (h := fun u => a+2*h^3-u) s ((hasDerivAt_id' s).const_sub (a+2*h^3))).fun_neg)
    (fun u hu => (rates u hu _ (Or.inr rfl)).1) (fun u hu => (rates u hu _ (Or.inr rfl)).2)
  rw [show a+2*h^3-h^3 = a+h^3 by ring, sub_zero] at r
  rw [add_zero] at l
  linarith

open Real

/-- Restrict a time-labelled certificate to the two opposite unit
rotations. No restriction on the state dependence of the certificate. -/
theorem rotation {n : ℕ} {T ε : ℝ} (long : n * (2*π) ≤ T)
    (small : 0 < ε ∧ ε < 1/2)
    (V : ℝ → ℝ × ℝ → ℝ) (p : Polynomial ℝ) (trace : ∀ u, p.eval u = V u (1,0))
    (pos : AntitoneOn (fun u => V u (cos u, sin u)) (Icc 0 T))
    (neg : AntitoneOn (fun u => V u (-cos u, -sin u)) (Icc 0 T))
    (start : V 0 (1,0) ≤ ε/4)
    (x y : ℝ) (read : ∀ a b : ℝ, a^2+b^2 = 1 →
      |a-x| ≤ ε/2 + V T (a,b) ∧ |b-y| ≤ ε/2 + V T (a,b)) :
    n ≤ p.natDegree := by
  let a := fun i : Fin n => (i.val : ℝ)*(2*π)
  let b := fun i : Fin n => a i + π
  have gap (i : Fin n) (j : ℕ) (lt : i.val < j) : b i ≤ j * (2*π) := by
    have step : (i.val : ℝ)+1 ≤ j := by exact_mod_cast lt
    unfold b a
    linarith [mul_le_mul_of_nonneg_right step pi_pos.le, pi_pos]
  have dates (i : Fin n) : 0 ≤ a i ∧ b i ≤ T :=
    ⟨by unfold a; positivity, (gap i n i.isLt).trans long⟩
  have visit (i : Fin n) : (cos (a i),sin (a i)) = (1,0) ∧
      (-cos (b i),-sin (b i)) = (1,0) := by
    have sy : sin (a i) = 0 := by simpa [a] using sin_add_nat_mul_two_pi 0 i.val
    have cx : cos (a i) = 1 := cos_nat_mul_two_pi _
    simp [b,cos_add_pi,sin_add_pi,sy,cx]
  have root : V 0 (cos 0,sin 0) ≤ ε/4 := by simpa using start
  have claim (d c : ℝ) := ThreeBody.TurnBudget.labelled (ans := c) (y := d) (w := -d)
    a b (fun i => lt_add_of_pos_right _ pi_pos)
    (fun i j ij => gap i j.val ij) T dates V (fun t => (cos t,sin t))
    (fun t => (-cos t,-sin t)) (1,0) visit pos neg p trace root
  have circ := cos_sq_add_sin_sq T
  have h := read _ _ circ
  have z := read (-cos T) (-sin T) (by simp)
  by_cases big : 2*ε < |cos T - -cos T|
  · exact claim _ _ h.1 z.1 big small.1
  apply claim _ _ h.2 z.2 _ small.1
  by_contra! bad
  rw [not_lt, abs_le] at big
  rw [abs_le] at bad
  nlinarith [mul_self_lt_mul_self small.1.le small.2,
    mul_nonneg (sub_nonneg.mpr big.1) (sub_nonneg.mpr big.2),
    mul_nonneg (sub_nonneg.mpr bad.1) (sub_nonneg.mpr bad.2)]

end Review.TurnBudget

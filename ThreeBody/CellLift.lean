module

public import ThreeBody.CellBound
public import ThreeBody.BlockState
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-74. Specialization to the actual undamped, step-scaled field.
The step may have either sign. No reciprocal-graph constraint is imposed
on the start: the learner also evaluates perturbed states. -/
@[expose] public section
noncomputable section
namespace ThreeBody.BlockLearn.Cell
open BlockArc MvPolynomial Chart CellLie Set

def raw (m : Body → ℚ) : Coord → Polynomial21 :=
  field (fun i => C (m i : ℝ)) X

def vector (m : Body → ℚ) (h : ℚ) (i : Coord) : Polynomial21 :=
  C (h:ℝ) * raw m i

def scale (m : Body → ℚ) := ∑ i, mass (raw m i)

def poly (m : Body → ℚ) (h : ℚ) (j : ℕ) (i : Coord) :=
  term (vector m h) j (X i)

def formal (m : Body → ℚ) (h : ℚ) (x : Z) : Field :=
  fun i => series (vector m h) x (X i)

def Safe (m : Body → ℚ) (h : ℚ) (R : ℝ) :=
  1 ≤ R ∧ 5*(|(h:ℝ)| * scale m)*R^5 ≤ 1/4

def Arc (m : Body → ℚ) (h : ℚ) (R : ℝ) (x y : Z) :=
  ∃ z : ℝ → Z, z 0 = x ∧ z 1 = y ∧ ∀ t ∈ Icc (0:ℝ) 1,
    ‖z t‖ ≤ R ∧ HasDerivAt z ((h:ℝ) • field (fun i => (m i:ℝ)) (z t)) t

variable {m : Body → ℚ} {h : ℚ} {R : ℝ} {x y : Z}

theorem map_raw {A : Type} [CommRing A] (f : Polynomial21 →+* A) (m : Body → ℚ)
    (i : Coord) : f (raw m i) = field (fun j => f (C (m j : ℝ))) (fun j => f (X j)) i := by
  rcases i with (⟨i,k⟩|⟨i,k⟩)|e <;> simp [raw,field,pos,vel,apply_ite f]

private theorem deg_neg (p : Polynomial21) : (-p).totalDegree ≤ p.totalDegree := by
  simp

private theorem deg_gap (i j : Coord) : ((X i - X j : Polynomial21)).totalDegree ≤ 1 := by
  rw [sub_eq_add_neg]
  apply (totalDegree_add _ _).trans
  exact max_le (totalDegree_X _).le ((deg_neg _).trans (totalDegree_X _).le)

theorem raw_degree (m : Body → ℚ) (i : Coord) : (raw m i).totalDegree ≤ 5 := by
  rcases i with (⟨i,k⟩|⟨i,k⟩)|e
  · simp [raw,field,vel]
  · rw [raw,field]
    refine totalDegree_finsetSum_le fun j _ => ?_
    split
    · simp
    apply (totalDegree_mul _ _).trans
    apply le_trans (Nat.add_le_add ((totalDegree_mul _ _).trans
      (Nat.add_le_add (totalDegree_C _).le (deg_gap _ _))) (totalDegree_pow _ _))
    simp
  · rw [raw,field]
    apply (totalDegree_mul _ _).trans
    refine Nat.add_le_add (b := 3) (d := 2) ?_ ?_
    · exact (deg_neg _).trans ((totalDegree_pow _ _).trans (by simp))
    · exact totalDegree_finsetSum_le fun _ _ =>
        (totalDegree_mul _ _).trans (Nat.add_le_add (deg_gap _ _) (deg_gap _ _))

theorem Safe.small (a : Safe m h R) :
    Small (vector m h) (|(h:ℝ)| * scale m) R := by
  have nn : 0 ≤ scale m := Finset.sum_nonneg fun _ _ => mass_nonneg _
  refine ⟨a.1,by positivity,fun i => ?_,fun i => ?_,a.2⟩
  · unfold vector
    rw [C_mul']
    exact (totalDegree_smul_le _ _).trans (raw_degree _ _)
  · apply (mass_mul _ _).trans
    rw [mass_C]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun j => mass (raw m j)) (fun _ _ => mass_nonneg _) (Finset.mem_univ i))
        (abs_nonneg _)

/-- The depth is chosen before the sign, the start and the order. -/
theorem depth (m : Body → ℚ) (hr : 1 ≤ R) :
    ∃ d : ℕ, ∀ e ≥ d, ∀ σ : ℚ, |σ| ≤ 1 → Safe m (σ / 2^e) R := by
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (20*scale m*R^5) (by norm_num : (1:ℝ) < 2)
  refine ⟨d,fun e he σ hs => ⟨hr,?_⟩⟩
  have hσ : |(σ:ℝ)| ≤ 1 := by exact_mod_cast hs
  have nn : 0 ≤ scale m := Finset.sum_nonneg fun _ _ => mass_nonneg _
  have nr := zero_le_one.trans hr
  have hn := hd.le.trans (pow_le_pow_right₀ (by norm_num) he)
  push_cast
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^e)]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hσ (by positivity : 0 ≤ scale m * R^5)]

theorem formal_ode (m : Body → ℚ) (h : ℚ) (x : Z) (i : Coord) :
    PowerSeries.derivative (formal m h x i) =
      PowerSeries.C (h:ℝ) * field (fun j => PowerSeries.C (m j:ℝ)) (formal m h x) i := by
  let f := transform (vector m h) x
  have fc (r : ℝ) : f (C r) = PowerSeries.C r := series_C _ _ _
  rw [formal, diff, mkDerivation_X]
  change f (C (h:ℝ) * raw m i) = _
  rw [map_mul, fc, map_raw]
  simp only [fc]
  rfl

theorem Safe.budget (a : Safe m h R) {j D l B : ℕ} (hj : j ≤ D)
    (hl : 5*D+1 ≤ l) (i : Coord) : Budget l B (poly m h j i) :=
  ⟨(a.small.deg i j).trans (by omega),fun e => (coeff_le_mass _ e).trans
    ((a.small.unit_mass i j).trans (one_le_pow₀ (by norm_num)))⟩

theorem Safe.quarter (a : Safe m h R) (arc : Arc m h R x y) (i : Coord) (D : ℕ) :
    |(∑ k ∈ Finset.range (D+1), eval x (poly m h k i)) - y i| ≤ R * ulp D / 4 := by
  obtain ⟨z,rfl,rfl,hz⟩ := arc
  have dz (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt z (fun j => eval (z t) (vector m h j)) t := by
    apply (hz t ht).2.congr_deriv
    funext j
    simp [vector,map_raw]
  exact a.small.quarter dz (fun t ht => (hz t ht).1) i D

theorem Safe.expansion (a : Safe m h R) (arc : Arc m h R x y) :
    Expansion m h x y R (formal m h x) := by
  refine ⟨fun i => ?_,fun i n => ?_,fun i D => ?_⟩
  · simp [formal]
  · rw [eq_div_iff (by positivity), ← PowerSeries.coeff_derivative, formal_ode,
      PowerSeries.coeff_C_mul]
  · have hr := zero_le_one.trans a.1
    simp only [formal, CellLie.coeff]
    exact (a.quarter arc i D).trans (div_le_self (mul_nonneg hr (ulp_pos _).le) (by norm_num))

theorem coeff_poly (m : Body → ℚ) (h : ℚ) (x : Z) (j : ℕ) (i : Coord) :
    PowerSeries.coeff j (formal m h x i) = eval x (poly m h j i) :=
  CellLie.coeff _ _ _ _

end ThreeBody.BlockLearn.Cell

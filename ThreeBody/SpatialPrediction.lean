module

public import ThreeBody.SpatialNewton
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A launch-only order bound on an open set of spatial data. The Taylor
polynomial here is mathematical; this is not a rounded evaluator. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Spatial
open Escape.Coupling Set Filter Topology

def Input.approx (a : Input) (t : ℝ) (n : ℕ) : Triple :=
  (1+5*t) • a.p + part (trunc (a.displacement t) 1 n)

def Input.read (a : Input) (t : ℝ) (n : ℕ) (i j : Body) :=
  separation (a.approx t n i) (a.approx t n j)

private def euclid (x : V3) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 x

private theorem len (x y : V3) : separation x y = ‖euclid (y-x)‖ := by
  simp [separation,EuclideanSpace.norm_eq,euclid,Real.norm_eq_abs]

private theorem change_bound (p q : Triple) (i j : Body) {b : ℝ} (hb : 0 ≤ b)
    (d : ∀ l k, |p l k-q l k| ≤ b) :
    |separation (p i) (p j)-separation (q i) (q j)| ≤ 4*b := by
  rw [len,len]
  apply (abs_norm_sub_norm_le _ _).trans
  rw [EuclideanSpace.norm_eq,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  have h (k : Fin 3) : ‖(euclid (p j-p i)-euclid (q j-q i)).ofLp k‖^2 ≤ (2*b)^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    simp only [Real.norm_eq_abs,euclid,PiLp.sub_apply,Pi.sub_apply]
    obtain ⟨_,_⟩ := abs_le.mp (d i k)
    obtain ⟨_,_⟩ := abs_le.mp (d j k)
    apply abs_le.mpr; constructor <;> linarith
  rw [Fin.sum_univ_three]
  nlinarith [h 0,h 1,h 2]

variable {a : Input} {R t : ℝ} {x v : Path 3}

/-- Every ordinary solution of the same physical launch obeys this bound.
The global solution constructed in `Admits.solves` makes it nonvacuous. -/
theorem Admits.distance (h : Admits a R) (ht : 0 ≤ t)
    (s : Solves a.m (Icc 0 t) x v) (hx : x 0 = a.p) (hv : v 0 = a.v)
    (n : ℕ) (i j : Body) :
    |separation (x t i) (x t j)-a.read t n i j| ≤ R*t/2/2^n := by
  have hr := h.radius
  rw [Escape.pair_unique s h.solves ht (by simpa) (by simpa) i j,Input.read]
  apply le_trans (change_bound _ _ i j (b:=R*t/8/2^n) (by positivity) _)
  · exact le_of_eq (by ring)
  intro l k
  rw [a.position_eq ht,Input.approx,Pi.add_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply,
    add_sub_add_left_eq_sub]
  exact (Complex.abs_re_le_norm ((a.displacement t 1-trunc (a.displacement t) 1 n) l k)).trans
    ((entry _ l k).trans (h.tail ht n))

/-- If `R*t ≤ 2^k`, `p+k` terms suffice for full width `2⁻ᵖ`. -/
theorem Admits.query (h : Admits a R) (ht : 0 ≤ t)
    (s : Solves a.m (Icc 0 t) x v) (hx : x 0 = a.p) (hv : v 0 = a.v)
    (p k : ℕ) (budget : R*t ≤ 2^k) (i j : Body) :
    2*|separation (x t i) (x t j)-a.read t (p+k) i j| ≤ 1/2^p := by
  apply le_trans (mul_le_mul_of_nonneg_left (h.distance ht s hx hv (p+k) i j) (by norm_num))
  rw [pow_add]
  field_simp
  linarith

/-- Openness in all 21 Cartesian input scalars, for a fixed witness R. -/
theorem isOpen_admits (R : ℝ) :
    IsOpen {x : (Body → ℝ) × Triple × Triple | Admits ⟨x.1,x.2.1,x.2.2⟩ R} := by
  rw [isOpen_iff_mem_nhds]
  rintro x (h : Admits ⟨x.1,x.2.1,x.2.2⟩ R)
  have pos : ∀ᶠ y in 𝓝 x, ∀ i, 0 < y.1 i := by
    apply eventually_all.mpr
    intro i
    exact (show Continuous (fun y : (Body → ℝ) × Triple × Triple => y.1 i) by
      fun_prop).continuousAt.tendsto.eventually_const_lt (h.positive i)
  have mass : ∀ᶠ y in 𝓝 x, ∑ i, y.1 i < R^3/64 :=
    (show Continuous (fun y : (Body → ℝ) × Triple × Triple => ∑ i, y.1 i) by
      fun_prop).continuousAt.tendsto.eventually_lt_const h.small
  have gap : ∀ᶠ y in 𝓝 x, ∀ i j, i ≠ j → ∃ k, R < |y.2.1 j k-y.2.1 i k| := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases ij : i = j
    · simp [ij]
    obtain ⟨k,hk⟩ := h.gap i j ij
    have c : Continuous (fun y : (Body → ℝ) × Triple × Triple => |y.2.1 j k-y.2.1 i k|) := by
      fun_prop
    exact (c.continuousAt.tendsto.eventually_const_lt hk).mono fun _ hy _ => ⟨k,hy⟩
  have vel : ∀ᶠ y in 𝓝 x, ∀ i k, |y.2.2 i k-5*y.2.1 i k| < R/100 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
    exact (show Continuous (fun y : (Body → ℝ) × Triple × Triple =>
      |y.2.2 i k-5*y.2.1 i k|) by fun_prop).continuousAt.tendsto.eventually_lt_const (h.near i k)
  exact (pos.and (mass.and (gap.and vel))).mono fun _ hy =>
    ⟨h.radius,hy.1,hy.2.1,hy.2.2.1,hy.2.2.2⟩

/-- The third relative velocity has a component normal to the initial
triangle. This works for every mass triple, with a suitable length scale. -/
theorem spatial_witness (m : Body → ℝ) (hm : ∀ i, 0 < m i) :
    ∃ (R : ℝ) (p v : Triple), Admits ⟨m,p,v⟩ R ∧
      0 < dot (cross (p 1-p 0) (p 2-p 0)) (v 2-v 0) := by
  let M := ∑ i, m i
  have hm0 : 0 < M := Finset.sum_pos (fun i _ => hm i) Finset.univ_nonempty
  let r := 64*M+1
  have hr : 0 < r := by unfold r; positivity
  let p : Triple := ![0, ![2*r,0,0], ![0,3*r,0]]
  let v : Triple := ![0, ![10*r,0,0], ![0,15*r+r/200,r/200]]
  refine ⟨r,p,v,⟨hr,hm,?_,?_,?_⟩,?_⟩
  · change M < r^3/64
    have : 1 ≤ r := by unfold r; linarith
    have e : 64*M < r := by unfold r; linarith
    nlinarith [pow_le_pow_right₀ this (by decide : 1 ≤ 3)]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals first
      | (use 0; simp [p,abs_of_pos hr]; linarith)
      | (use 1; simp [p,abs_of_pos hr]; linarith)
  · intro i k
    fin_cases i <;> fin_cases k <;> simp [v,p,abs_lt,hr] <;> constructor <;> linarith
  · simp [dot,cross,p,v,Fin.sum_univ_three]
    positivity

end ThreeBody.Spatial

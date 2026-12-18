module
public import ThreeBody.BlockSchedule
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! TB-70. Uniformity of the scalar losses. A fixed expression in
quantities of size `2^(O(t))` fits `2^(t²)` above a single threshold,
independent of the launch, date, flow, and approximants. -/
@[expose] public section
noncomputable section
namespace ThreeBody.BlockLearn.Uniform
open BlockArc Form Form.Near

/-- Numerical assumptions on the mathematical data, prior to choosing
the checker tolerance. `r` is fixed over the family of launches. -/
structure Range (r t : ℕ) (c : Setup) (F : c.Data) (H : ℝ) : Prop where
  large : 4 ≤ t
  cells : c.n ≤ t
  depth : c.depth ≤ t
  precision : c.u = t^4
  reserve : F.g = t^2
  box : c.box ≤ t^r
  degree : c.d ≤ t^r
  height : c.A ≤ t^r
  localDegree : c.l ≤ t^r
  localHeight : c.B ≤ t^r
  lipschitz : 0 ≤ F.J ∧ F.J ≤ 2^t
  compact : 0 ≤ F.M ∧ F.M ≤ 2^t
  tail : F.H ≤ 2^t
  jets : 0 ≤ H ∧ H ≤ 2^t

structure Window (r : ℕ) where
  t : ℕ
  c : Setup
  F : c.Data
  H : ℝ
  range : Range r t c F H
  E : ℝ
  unit : 0 ≤ E ∧ E ≤ 1

variable {r : ℕ}
def Modest (f : Window r → ℝ) :=
  ∃ C : ℕ, ∀ x, 0 ≤ f x ∧ f x ≤ 2^(C*x.t)

namespace Modest
variable {f g : Window r → ℝ}
theorem fit (a : Modest f) : ∃ T : ℕ, ∀ x, T ≤ x.t → 0 ≤ f x ∧ f x ≤ 2^(x.t^2) := by
  obtain ⟨C,e⟩ := a
  exact ⟨C,fun x hx => ⟨(e x).1,(e x).2.trans (pow_le_pow_right₀ (by norm_num)
    (by rw [sq]; exact Nat.mul_le_mul_right _ hx))⟩⟩

theorem simple (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 2^x.t) : Modest f :=
  ⟨1,by simpa using hf⟩
theorem const {a : ℝ} (ha : 0 ≤ a) : Modest (r := r) (fun _ => a) := by
  obtain ⟨C,h⟩ := exists_nat_gt a
  refine ⟨C,fun x => ⟨ha,h.le.trans ?_⟩⟩
  have ht := x.range.large
  exact (show (C:ℝ) ≤ 2^C by exact_mod_cast Nat.lt_two_pow_self.le).trans
    (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right _ (by omega)))

theorem add (a : Modest f) (b : Modest g) : Modest (fun x => f x+g x) := by
  obtain ⟨A,e⟩ := a
  obtain ⟨B,d⟩ := b
  refine ⟨A+B+1,fun x => ⟨add_nonneg (e x).1 (d x).1,?_⟩⟩
  have ht := x.range.large
  rw [Nat.add_mul,one_mul,pow_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ 2^x.t by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ x.t by omega))
    (by positivity))
  rw [mul_two,Nat.add_mul]
  exact add_le_add ((e x).2.trans (pow_le_pow_right₀ (by norm_num) (by omega)))
    ((d x).2.trans (pow_le_pow_right₀ (by norm_num) (by omega)))

theorem supremum (a : Modest f) (b : Modest g) : Modest (fun x => max (f x) (g x)) := by
  obtain ⟨A,e⟩ := a
  obtain ⟨B,d⟩ := b
  refine ⟨A+B,fun x => ⟨le_max_of_le_left (e x).1,?_⟩⟩
  rw [Nat.add_mul]
  exact max_le ((e x).2.trans (pow_le_pow_right₀ (by norm_num) (by omega)))
    ((d x).2.trans (pow_le_pow_right₀ (by norm_num) (by omega)))

theorem mul (a : Modest f) (b : Modest g) : Modest (fun x => f x*g x) := by
  obtain ⟨A,e⟩ := a
  obtain ⟨B,d⟩ := b
  refine ⟨A+B,fun x => ⟨mul_nonneg (e x).1 (d x).1,?_⟩⟩
  rw [Nat.add_mul,pow_add]
  exact mul_le_mul (e x).2 (d x).2 (d x).1 (by positivity)

theorem pow (a : Modest f) (n : ℕ) : Modest (fun x => f x^n) := by
  obtain ⟨A,e⟩ := a
  refine ⟨A*n,fun x => ⟨pow_nonneg (e x).1 _,?_⟩⟩
  rw [mul_right_comm,pow_mul]
  exact pow_le_pow_left₀ (e x).1 (e x).2 _

theorem scale : Modest (r := r) (fun x => (x.t:ℝ)) :=
  simple fun x => ⟨by positivity,by exact_mod_cast Nat.lt_two_pow_self.le⟩

theorem poly {u : Window r → ℕ} (e : ∀ x, u x ≤ x.t^r) : Modest (fun x => (u x:ℝ)) := by
  obtain ⟨A,d⟩ := (scale (r := r)).pow r
  refine ⟨A,fun x => ⟨by positivity,le_trans ?_ (d x).2⟩⟩
  change (u x:ℝ) ≤ (x.t:ℝ)^r
  exact_mod_cast e x

theorem J : Modest (r := r) (fun x => x.F.J) := simple fun x => x.range.lipschitz
theorem M : Modest (r := r) (fun x => x.F.M) := simple fun x => x.range.compact
theorem H : Modest (r := r) (fun x => x.H) := simple fun x => x.range.jets
theorem E : Modest (r := r) (fun x => x.E) :=
  simple fun x => ⟨x.unit.1,x.unit.2.trans (one_le_pow₀ (by norm_num))⟩
theorem D : Modest (r := r) (fun x => (x.c.D:ℝ)) := by
  simp only [Setup.D,fun x : Window r => x.range.precision,Nat.cast_mul,Nat.cast_pow]
  exact (const (by positivity)).mul (scale.pow 4)
theorem b : Modest (r := r) (fun x => (x.c.b:ℝ)) := by
  simp only [Setup.b,width,Setup.deg,degree,Nat.cast_pow,Nat.cast_add,Nat.cast_mul]
  have d := poly (r := r) (u := fun x => x.c.d) fun x => x.range.degree
  have l := poly (r := r) (u := fun x => x.c.l) fun x => x.range.localDegree
  exact ((d.add (l.mul d)).add (const (by positivity))).pow _
theorem a : Modest (r := r) (fun x => (x.c.a:ℝ)) := by
  have d := poly (r := r) (u := fun x => x.c.d) fun x => x.range.degree
  have l := poly (r := r) (u := fun x => x.c.l) fun x => x.range.localDegree
  have A := poly (r := r) (u := fun x => x.c.A) fun x => x.range.height
  have B := poly (r := r) (u := fun x => x.c.B) fun x => x.range.localHeight
  simp only [Setup.a,Setup.logHeight,height,overhead,Nat.cast_add,Nat.cast_mul,
    fun x : Window r => x.range.precision,Nat.cast_pow]
  repeat' first | assumption | apply add | exact scale.pow 4 | apply mul | exact const (by positivity)

theorem base : Modest (r := r) (fun x => (Size.base x.c:ℝ)) := by
  have cap := ((b (r := r)).mul b).add (a.mul b)
  have c (i : ℕ) : Modest (r := r) (fun _ => (i:ℝ)) := const (by positivity)
  simpa only [Size.base,Setup.cap,Nat.cast_add,Nat.cast_mul] using
    ((c 9).mul ((D.add (c 1)).mul (((c 2).mul (cap.add (c 1))).add (c 1)))).add (c 10)
theorem rate : Modest (r := r) (fun x => |(Form.rate x.c:ℝ)|) := by
  simp only [Form.rate,Rat.cast_pow,Rat.cast_ofNat,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact simple fun x => ⟨by positivity,pow_le_pow_right₀ (by norm_num) x.range.depth⟩

theorem price {u : Window r → ℕ} (d : Modest (fun x => (u x:ℝ))) :
    Modest (fun x => Form.price x.c.n (u x)) := by
  have e : Modest (fun x : Window r => (4:ℝ)^x.c.n) := by
    refine ⟨2,fun x => ⟨by positivity,?_⟩⟩
    rw [pow_mul,show (2:ℝ)^2 = 4 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) x.range.cells
  exact e.mul d
end Modest
end ThreeBody.BlockLearn.Uniform

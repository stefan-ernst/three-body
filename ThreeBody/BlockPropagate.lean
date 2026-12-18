module
public import ThreeBody.BlockNear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-70. From coefficient perturbations of the one-address factors
to perturbations of the four formal tests. No inversion of the
approximate tangent is used, even on the diagonal. -/
@[expose] public section
noncomputable section
namespace ThreeBody.BlockLearn.Form
open BlockArc BlockCheck Chart MvPolynomial

namespace Near
variable {E B : ℝ} {x y : P}

theorem neg (h : Near E B x y) (hE : 0 ≤ E) : Near E B (-x) (-y) := by
  simpa using (same (B := 0) hE jet_zero.le).sub h

def delta (B : ℝ) := B+B
def cube (B : ℝ) := (2*B)^3
def dcube (B : ℝ) := cross B (cross (cross B B) B)
def pair (B : ℝ) := cross (delta B) (delta B)
def force (B : ℝ) := max B (max
  (many Body (cross (cross B (delta B)) (cube B)))
  (cross (cube B) (many Body (pair B))))
def slope (B : ℝ) := max B (max
  (many Body (cross B (cross (delta B) (cube B) + cross (delta B) (dcube B))))
  (cross (dcube B) (many Body (pair B)) + cross (cube B) (many Body (pair B + pair B))))

theorem zero (hE : 0 ≤ E) (h : 0 ≤ B) : Near E B 0 0 := same hE (jet_zero.le.trans h)

theorem field_bound {m : Body → P} {z w : Coord → P} (hE : 0 ≤ E)
    (hB : 0 ≤ B) (hm : ∀ i, jet (m i) ≤ B)
    (hz : ∀ i, Near E B (z i) (w i)) (l : Coord) :
    Near E (force B) (field m z l) (field m w l) := by
  rcases l with (⟨i,k⟩|⟨i,k⟩)|e
  · exact (hz _).weaken hE (le_max_left _ _)
  · refine weaken ?_ hE ((le_max_left _ _).trans (le_max_right _ _))
    rw [field,field]
    refine sum fun j => ?_
    split
    · apply zero hE
      unfold cross delta cube
      positivity
    exact ((same hE (hm j)).mul ((hz _).sub (hz _))).mul ((hz _).pow hE 3)
  · refine weaken ?_ hE ((le_max_right _ _).trans (le_max_right _ _))
    rw [field,field]
    exact (((hz _).pow hE 3).neg hE).mul (sum fun _ =>
      ((hz _).sub (hz _)).mul ((hz _).sub (hz _)))

theorem derivative_bound {m : Body → P} {z w : Coord → P} (hE : 0 ≤ E)
    (hB : 3 ≤ B) (hm : ∀ i, jet (m i) ≤ B)
    (hz : ∀ i, Near E B (z i) (w i)) (l b : Coord) :
    Near E (slope B) (Flat.directional m z (Pi.single b 1) l)
      (Flat.directional m w (Pi.single b 1) l) := by
  have h0 : 0 ≤ B := by linarith
  have d := basis hE (show 1 ≤ B by linarith) b
  have c : Near E B 3 3 := by
    apply same hE
    have e : (C (3:ℝ) : P) = 3 := map_ofNat _ _
    rw [← e,jet_C,abs_of_pos (by norm_num)]
    exact hB
  rcases l with (⟨i,k⟩|⟨i,k⟩)|e
  · exact (d _).weaken hE (le_max_left _ _)
  · refine weaken ?_ hE ((le_max_left _ _).trans (le_max_right _ _))
    rw [Flat.directional,Flat.directional]
    refine sum fun j => ?_
    split
    · apply zero hE
      unfold dcube cross delta cube
      positivity
    exact (same hE (hm j)).mul ((((d _).sub (d _)).mul ((hz _).pow hE 3)).add
      (((hz _).sub (hz _)).mul (c.mul (((hz _).mul (hz _)).mul (d _)))))
  · refine weaken ?_ hE ((le_max_right _ _).trans (le_max_right _ _))
    rw [Flat.directional,Flat.directional]
    refine neg (add (mul (c.mul (((hz _).mul (hz _)).mul (d _))) ?_)
      (mul ((hz _).pow hE 3) ?_)) hE
    · exact sum fun _ => ((hz _).sub (hz _)).mul ((hz _).sub (hz _))
    · exact sum fun _ => (((d _).sub (d _)).mul ((hz _).sub (hz _))).add
        (((hz _).sub (hz _)).mul ((d _).sub (d _)))

end Near

open Near
variable {E B : ℝ} {f g : Jets} {q : Query} {n : ℕ}

structure Close (n : ℕ) (q : Query) (E B : ℝ) (f g : Jets) : Prop where
  nn : 0 ≤ E
  size : 3 ≤ B
  masses : ∀ i, jet (rat (q.m i)) ≤ B
  launch : ∀ i, Near E B (f.a i) (g.a i)
  states : ∀ j < 2^n, ∀ l, Near E B (f.z j l) (g.z j l)
  tangents : ∀ t, ∀ i < 2^n, ∀ l b, Near E B (f.U t i l b) (g.U t i l b)

def jacSize (B : ℝ) := cross 1 (slope B)
def stateSize (B : ℝ) := cross 1 (force (B+1)) + many Coord (cross (jacSize B) 1)
def backSize (B : ℝ) := many Coord (cross (kernelSize B) (jacSize B))

namespace Close
variable (h : Close n q E B f g)
include h

theorem sign : Near E 1 (rat q.σ) (rat q.σ) := by
  apply same h.nn
  rw [jet_rat]
  unfold Query.σ
  split <;> simp

theorem kernel {i j : ℕ} (hi : i < 2^n) (hj : j < 2^n) (t : Axis) (l b : Coord) :
    Near E (kernelSize B) (f.K t i j l b) (g.K t i j l b) :=
  Near.kernel h.nn (by linarith [h.size]) h.launch (h.states j hj)
    (h.tangents t i hi) (h.tangents src j hj) l b

theorem jac {j : ℕ} (hj : j < 2^n) (l b : Coord) :
    Near E (jacSize B) (f.A q j l b) (g.A q j l b) :=
  h.sign.mul (derivative_bound (m := rat ∘ q.m) h.nn h.size h.masses (h.states j hj) l b)

theorem error {r : ℚ} (hr : |(r:ℝ)| ≤ 1) (b : Coord) :
    Near E 1 (rat r * X (err b)) (rat r * X (err b)) := by
  apply same h.nn
  refine (jet_mul _ _).trans ?_
  have e : jet (X (err b)) = 1 := by
    simp [jet,pderiv_X_of_ne (show err b ≠ src by simp [err,src])]
  rw [e,mul_one,jet_rat]; exact hr

theorem state {r : ℚ} (hr : |(r:ℝ)| ≤ 1) {j : ℕ} (hj : j < 2^n) (l : Coord) :
    Near E (stateSize B)
      (rat q.σ * field (rat ∘ q.m) (fun b => f.z j b + rat r * X (err b)) l -
        ∑ b, f.A q j l b * (rat r * X (err b)))
      (rat q.σ * field (rat ∘ q.m) (fun b => g.z j b + rat r * X (err b)) l -
        ∑ b, g.A q j l b * (rat r * X (err b))) := by
  refine Near.sub (h.sign.mul (field_bound h.nn (by linarith [h.size])
    (fun i => (h.masses i).trans (by linarith)) (fun b =>
      (h.states j hj b).add (h.error hr b)) l)) ?_
  exact Near.sum fun b => (h.jac hj _ _).mul (h.error hr b)

omit h in
theorem perturb {x y u v z w : P} {D : ℝ} (a : ℚ) (s : Near E D (x-u) (y-v))
    (dz : Near E B z w) :
    mass (x-rat a * pderiv src z-u - (y-rat a * pderiv src w-v)) ≤ (D + |(a:ℝ)| * B)*E := by
  have d := (slope_le _).trans dz.close
  rw [map_sub] at d
  rw [sub_right_comm x,sub_right_comm y,
    sub_sub_sub_comm,← mul_sub,add_mul,mul_assoc]
  refine (mass_sub _ _).trans (add_le_add ((value_le _).trans s.close)
    ((mass_mul _ _).trans ?_))
  exact mul_le_mul ((value_le _).trans (jet_rat a).le) d (mass_nonneg _) (abs_nonneg _)

theorem defect {r : ℚ} (hr : |(r:ℝ)| ≤ 1) {j : ℕ} (hj : j < 2^n) (a : ℚ) (l : Coord) :
    mass (f.defect q a r j l - g.defect q a r j l) ≤ (stateSize B + |(a:ℝ)| * B)*E :=
  perturb a (h.state hr hj l) (h.states j hj l)

theorem backward {i j : ℕ} (hi : i < 2^n) (hj : j < 2^n) (a : ℚ) (l b : Coord) :
    mass (f.backward q a i j l b - g.backward q a i j l b) ≤
      (|(a:ℝ)| * kernelSize B + backSize B)*E := by
  have d := (slope_le _).trans (h.kernel hi hj dst l b).close
  rw [map_sub] at d
  have s := Near.sum fun c => (h.kernel hi hj dst l c).mul (h.jac hj c b)
  rw [Jets.backward,Jets.backward,add_sub_add_comm,← mul_sub,add_mul,mul_assoc]
  refine (mass_add _ _).trans (add_le_add ((mass_mul _ _).trans ?_) ((value_le _).trans s.close))
  exact mul_le_mul ((value_le _).trans (jet_rat a).le) d (mass_nonneg _) (abs_nonneg _)

theorem diagonal {j : ℕ} (hj : j < 2^n) (l b : Coord) :
    mass (g.diagonal j l b - f.diagonal j l b) ≤ kernelSize B*E := by
  rw [Jets.diagonal,Jets.diagonal,sub_sub_sub_cancel_left]
  exact (value_le _).trans (h.kernel hj hj src l b).close

end Close
end ThreeBody.BlockLearn.Form

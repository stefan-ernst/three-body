module

public import ThreeBody.JetLinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-75. A uniform coefficient-norm remainder for the signed field.
The linear term uses the actual columns of `Form.Jets.A`. -/
noncomputable section
namespace ThreeBody.BlockLearn.JetQuadratic
open BlockArc BlockCheck Chart Form MvPolynomial

/- `d` includes the radius. Keeping the entire increment as well as its
remainder makes the product rule independent of the degree of the state. -/
private structure Bound (r : ℚ) (B : ℝ) (x y d : P) : Prop where
  base : mass x ≤ B
  change : mass (y-x) ≤ B * |(r:ℝ)|
  rem : mass (y-x-d) ≤ B * (r:ℝ)^2

private def times (A B : ℝ) := 3*A*B
private def cube (B : ℝ) := times (times B B) B

namespace Bound
variable {r : ℚ} {A B : ℝ} {x y d u v e : P}

private theorem nonneg (h : Bound r B x y d) : 0 ≤ B := (mass_nonneg _).trans h.base

private theorem weaken (h : Bound r A x y d) (ab : A ≤ B) : Bound r B x y d :=
  ⟨h.base.trans ab, h.change.trans (mul_le_mul_of_nonneg_right ab (abs_nonneg _)),
    h.rem.trans (mul_le_mul_of_nonneg_right ab (sq_nonneg _))⟩

private theorem fixed (h : mass x ≤ B) : Bound r B x x 0 := by
  have hb := (mass_nonneg _).trans h
  refine ⟨h,?_,?_⟩ <;> simp only [sub_self,mass_zero] <;> positivity

private theorem input (hB : 1 ≤ B) (h : mass x ≤ B) (b : Coord) :
    Bound r B x (x + rat r * X (err b)) (rat r * X (err b)) := by
  refine ⟨h,?_,?_⟩
  · rw [add_sub_cancel_left]
    refine (mass_mul _ _).trans ?_
    rw [mass_X,mul_one]
    exact (mass_C (ι := Axis) (r:ℝ)).le.trans (le_mul_of_one_le_left (abs_nonneg _) hB)
  · rw [add_sub_cancel_left,sub_self,mass_zero]
    exact mul_nonneg (zero_le_one.trans hB) (sq_nonneg _)

private theorem sub (h : Bound r A x y d) (g : Bound r B u v e) :
    Bound r (A+B) (x-u) (y-v) (d-e) := by
  refine ⟨(mass_sub _ _).trans (add_le_add h.base g.base),?_,?_⟩
  · rw [sub_sub_sub_comm,add_mul]
    exact (mass_sub _ _).trans (add_le_add h.change g.change)
  · rw [sub_sub_sub_comm y v,sub_sub_sub_comm,add_mul]
    exact (mass_sub _ _).trans (add_le_add h.rem g.rem)

private theorem neg (h : Bound r A x y d) : Bound r A (-x) (-y) (-d) := by
  simpa using (fixed (r := r) (mass_zero (ι := Axis)).le).sub h

private theorem sum {ι : Type} [Fintype ι] {x y d : ι → P}
    (h : ∀ i, Bound r B (x i) (y i) (d i)) :
    Bound r (many ι B) (∑ i, x i) (∑ i, y i) (∑ i, d i) := by
  have le {f : ι → P} {C : ℝ} (hf : ∀ i, mass (f i) ≤ C) : mass (∑ i, f i) ≤ many ι C :=
    (mass_sum _ _).trans ((Finset.sum_le_card_nsmul _ _ C (fun i _ => hf i)).trans
      (by simp [many]))
  refine ⟨le fun i => (h i).base,?_,?_⟩
  · rw [← Finset.sum_sub_distrib,many,mul_assoc]
    exact le fun i => (h i).change
  · rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,many,mul_assoc]
    exact le fun i => (h i).rem

private theorem mul (h : Bound r A x y d) (g : Bound r B u v e) (hr : |(r:ℝ)| ≤ 1) :
    Bound r (times A B) (x*u) (y*v) (d*u+x*e) := by
  have ha := h.nonneg
  have hb := g.nonneg
  have product {p q : P} {a b : ℝ} (hp : mass p ≤ a) (hq : mass q ≤ b) :
      mass (p*q) ≤ a*b :=
    (mass_mul _ _).trans (mul_le_mul hp hq (mass_nonneg _) ((mass_nonneg _).trans hp))
  have bound {p q : P} {t : ℝ} (hp : mass p ≤ A*t) (hq : mass q ≤ B*t)
      (ht : (r:ℝ)^2 ≤ t) : mass (p*u+x*q+(y-x)*(v-u)) ≤ times A B*t := by
    refine (mass_add _ _).trans ((add_le_add ((mass_add _ _).trans
      (add_le_add (product hp g.base) (product h.base hq))) (product h.change g.change)).trans ?_)
    calc
      _ = (A*t*B+A*(B*t)) + A*B*(r:ℝ)^2 := by rw [← sq_abs (r:ℝ)]; ring
      _ ≤ (A*t*B+A*(B*t)) + A*B*t := by gcongr
      _ = times A B*t := by unfold times; ring
  refine ⟨(product h.base g.base).trans ?_,?_,?_⟩
  · unfold times
    nlinarith [mul_nonneg ha hb]
  · rw [show y*v-x*u = (y-x)*u+x*(v-u)+(y-x)*(v-u) by ring]
    apply bound h.change g.change
    rw [← sq_abs, sq]
    exact mul_le_of_le_one_right (abs_nonneg _) hr
  · rw [show y*v-x*u-(d*u+x*e) = (y-x-d)*u+x*(v-u-e)+(y-x)*(v-u) by ring]
    exact bound h.rem g.rem le_rfl

private theorem scale (h : Bound r B u v e) (hx : mass x ≤ A) (hr : |(r:ℝ)| ≤ 1) :
    Bound r (times A B) (x*u) (x*v) (x*e) := by
  simpa only [zero_mul,zero_add] using (fixed hx).mul h hr

private theorem cubed (h : Bound r B x y d) (hr : |(r:ℝ)| ≤ 1) :
    Bound r (cube B) (x^3) (y^3) (3 * (x*x*d)) := by
  rw [show x^3 = x*x*x by ring, show y^3 = y*y*y by ring,
    show 3 * (x*x*d) = (d*x+x*d)*x+x*x*d by ring]
  exact (h.mul h hr).mul h hr

end Bound

private def size (R : ℝ) :=
  max R (max (many Body (times R (times (R+R) (cube R))))
    (times (cube R) (many Body (times (R+R) (R+R)))))

private theorem field_bound {r : ℚ} {R : ℝ} {m : Body → P} {z w d : Coord → P}
    (hr : |(r:ℝ)| ≤ 1) (hm : ∀ i, mass (m i) ≤ R)
    (h : ∀ i, Bound r R (z i) (w i) (d i)) (l : Coord) :
    Bound r (size R) (field m z l) (field m w l) (Flat.directional m z d l) := by
  rcases l with (⟨i,k⟩|⟨i,k⟩)|e
  · exact (h _).weaken (le_max_left _ _)
  · refine Bound.weaken ?_ ((le_max_left _ _).trans (le_max_right _ _))
    rw [field,field,Flat.directional]
    refine Bound.sum fun j => ?_
    split
    · have hR := (mass_nonneg _).trans (hm j)
      apply Bound.fixed
      rw [mass_zero]
      unfold cube times
      positivity
    rw [mul_assoc,mul_assoc (m j)]
    exact ((((h _).sub (h _)).mul ((h _).cubed hr) hr).scale (hm j) hr)
  · refine Bound.weaken ?_ ((le_max_right _ _).trans (le_max_right _ _))
    rw [field,field,Flat.directional,neg_mul,neg_mul]
    exact (((h _).cubed hr).mul (Bound.sum fun _ =>
      ((h _).sub (h _)).mul ((h _).sub (h _)) hr) hr).neg

@[expose] public def Law (R K : ℝ) :=
    ∀ (q : Query) (f : Jets) (j : ℕ),
      (∀ i, mass (f.z j i) ≤ R) → (∀ i, |(q.m i:ℝ)| ≤ R) →
      ∀ (l : Coord) (r : ℚ), |(r:ℝ)| ≤ 1 →
      mass (rat q.σ * field (rat ∘ q.m) (fun b => f.z j b + rat r * X (err b)) l -
        rat q.σ * field (rat ∘ q.m) (f.z j) l - ∑ b, f.A q j l b * (rat r * X (err b))) ≤
          K * (r:ℝ)^2

/-- One constant for all states, queries, cell indices and signed perturbations
in the indicated coefficient ball, as required by `Form.Local.quadratic`. -/
public theorem quadratic {R : ℝ} (hR : 3 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ Law R K := by
  have hs : 0 ≤ size R := le_trans (by linarith : 0 ≤ R) (le_max_left _ _)
  refine ⟨times 1 (size R),by unfold times; positivity,?_⟩
  intro q f j hz hm l r hr
  have sign : mass (rat q.σ) ≤ 1 := by
    rw [show mass (rat q.σ) = |(q.σ:ℝ)| from mass_C _]
    unfold Query.σ
    split <;> simp
  have masses (i) : mass ((rat ∘ q.m) i) ≤ R :=
    (mass_C (ι := Axis) (q.m i:ℝ)).le.trans (hm i)
  have h := field_bound hr masses (fun i => Bound.input (r := r) (by linarith) (hz i) i) l
  simp only [Jets.A,Matrix.of_apply,mul_assoc,← Finset.mul_sum,← JetLinear.directional_basis]
  exact (h.scale sign hr).rem

end ThreeBody.BlockLearn.JetQuadratic

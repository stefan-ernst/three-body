module
public import ThreeBody.BlockAccuracy
public import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! R16 (P) at one horizon and one precision. The row evaluation is
executable and has no polynomial argument. The approximating polynomial
is used only to prove that a common linear functional fits these rows. -/
@[expose] public section
namespace ThreeBody.BlockLearn
open BlockArc MvPolynomial

abbrev Polynomial21 := MvPolynomial Coord ℝ
abbrev width (d : ℕ) := (d+1)^21

def number : Coord ≃ Fin 21 :=
  ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv
    |>.sumCongr (Equiv.refl Body)).trans finSumFinEquiv

def index (d : ℕ) : (Coord → Fin (d+1)) ≃ Fin (width d) :=
  (number.arrowCongr (Equiv.refl _)).trans finFunctionFinEquiv

def features (box d : ℕ) (x : Start) : Row (width d) :=
  fun j => ∏ i, (x i / 2^box)^((index d).symm j i).val

noncomputable section
def lift (x : Start) : Z := fun i => x i
def scaled (box : ℕ) (y : Z) : Z := fun i => y i / 2^box

def Budget (d A : ℕ) (P : Polynomial21) : Prop :=
  P.totalDegree ≤ d ∧ ∀ e, |P.coeff e| ≤ 2^A

/-- `mesh i = z(ih)` and `flow k y = φ(kh,y)` on the relevant tubes.
The existential is outside both the mesh and the ball quantifier.
For the uniform version take `d = A = q(n+s)` for a single polynomial
bound at all large n, all s ≥ (n+1)², and all launches. -/
def Promise (mesh : ℕ → Z) (flow : ℕ → Z → Z) (n s box d A : ℕ) : Prop :=
  ∀ k ≤ 2^n, ∃ P : Coord → Polynomial21, (∀ u, Budget d A (P u)) ∧
    ∀ i, i+k ≤ 2^n → ∀ y, ‖y - mesh i‖ ≤ ulp s →
      ‖(fun u => eval (scaled box y) (P u)) - flow k y‖ ≤ ulp (4*s)

variable {d A : ℕ}
def powers (j : Fin (width d)) : Coord →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun u => ((index d).symm j u).val)

theorem powers_injective : Function.Injective (powers (d := d)) := by
  intro i j h
  apply (index d).symm.injective
  funext u
  exact Fin.ext (congrArg (fun e : Coord →₀ ℕ => e u) h)

def functional (d : ℕ) (P : Polynomial21) : (Fin (width d) → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ j, P.coeff (powers j) * v j
  map_add' := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' := by simp [Finset.mul_sum,mul_left_comm]

theorem dummy_bound {P : Polynomial21} (h : Budget d A P) (j : Fin (width d)) :
    |functional d P (Pi.single j 1)| ≤ 2^A := by
  simpa [functional,Pi.single_apply] using h.2 (powers j)

theorem cover {P : Polynomial21} (h : P.totalDegree ≤ d) :
    P.support ⊆ Finset.univ.image (powers (d := d)) := by
    intro e he
    let v : Coord → Fin (d+1) := fun i => ⟨e i,
      Nat.lt_succ_of_le ((le_degreeOf_of_mem_support i he).trans
        ((degreeOf_le_totalDegree _ _).trans h))⟩
    refine Finset.mem_image.mpr ⟨index d v,Finset.mem_univ _,?_⟩
    apply Finsupp.ext
    intro i
    simp [powers,v]

theorem feature_eq (box : ℕ) (x : Start) (j : Fin (width d)) :
    realRow (features box d x) j =
    ∏ i ∈ (powers j).support, scaled box (lift x) i ^ powers j i := by
  rw [Finset.prod_subset (Finset.subset_univ _) (by
    intro i _ hi
    rw [Finsupp.notMem_support_iff.mp hi,pow_zero])]
  simp [realRow,features,scaled,lift,powers]

theorem eval_features {P : Polynomial21} (h : P.totalDegree ≤ d) (box : ℕ) (x : Start) :
    functional d P (realRow (features box d x)) = eval (scaled box (lift x)) P := by
  let F := fun e : Coord →₀ ℕ =>
    P.coeff e * ∏ i ∈ e.support, scaled box (lift x) i ^ e i
  rw [eval_eq]
  change _ = ∑ e ∈ P.support, F e
  rw [Finset.sum_subset (cover h) (by
    intro e _ he
    have eq : P.coeff e = 0 := not_not.mp (mt mem_support_iff.mpr he)
    simp [F,eq]),Finset.sum_image powers_injective.injOn]
  simp only [functional,LinearMap.coe_mk,AddHom.coe_mk,feature_eq,F]

theorem inside {box : ℕ} {x : Start} (h : ∀ j, |lift x j| ≤ 2^box) :
    unitRow (features box d x) = features box d x := by
  apply unitRow_eq
  intro i
  rw [features,Finset.abs_prod]
  apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
  intro j _
  rw [abs_pow]
  apply pow_le_one₀ (abs_nonneg _)
  rw [abs_div,abs_of_pos (by positivity : (0:ℚ) < 2^box),div_le_one (by positivity)]
  have := h j
  unfold lift at this
  exact_mod_cast this

theorem Promise.fit {mesh : ℕ → Z} {flow : ℕ → Z → Z} {n s box : ℕ}
    (h : Promise mesh flow n s box d A) {k : ℕ} (hk : k ≤ 2^n) (u : Coord) :
    ∃ f : (Fin (width d) → ℝ) →ₗ[ℝ] ℝ,
    (∀ j, |f (Pi.single j 1)| ≤ 2^A) ∧
    ∀ i, i+k ≤ 2^n → ∀ x, ‖lift x - mesh i‖ ≤ ulp s → (∀ j, |lift x j| ≤ 2^box) →
    |f (realRow (unitRow (features box d x))) - flow k (lift x) u| ≤ ulp (4*s) := by
  obtain ⟨P,bd,fit⟩ := h k hk
  refine ⟨functional d (P u),dummy_bound (bd u),fun i hi x hx hbox => ?_⟩
  rw [inside hbox,eval_features (bd u).1,← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ u).trans (fit i hi _ hx)

end
end ThreeBody.BlockLearn

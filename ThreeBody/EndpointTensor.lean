module

public import ThreeBody.EndpointSearch
public import ThreeBody.BlockWire
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Positivity

/-! TB-117. Exact evaluation form on a tensor of negative integers.
Every node is off the physical reciprocal graph. No launch argument
is needed to construct or double a table. -/
@[expose] public section
namespace ThreeBody.EndpointTensor
open BlockArc BlockLearn BlockLearn.Binary Finset
variable {D : ℕ}

abbrev Node (D : ℕ) := Coord → Fin (D+1)
abbrev Pair := Start × Start
abbrev Table (D : ℕ) := Node D → Pair

def wire (D : ℕ) : Wire (Table D) :=
  let row := Wire.rat.indexed number
  (row.pair row).indexed (index D)

def node (i : Fin (D+1)) : ℚ := -((i.val:ℚ)+1)
def site (j : Node D) : Start := fun i => node (j i)
def basis (i : Fin (D+1)) (x : ℚ) :=
  ∏ j ∈ univ.erase i, (node i - node j)⁻¹ * (x - node j)
def weight (j : Node D) (x : Start) := ∏ i, basis (j i) (x i)

def sample (D : ℕ) (f : Start → Pair) : Table D :=
  let t := fun j : Node D => f (site j)
  ((wire D).get ((wire D).put t)).1

@[simp] theorem sample_eq (f : Start → Pair) (j : Node D) :
    sample D f j = f (site j) := by
  simp [sample,show ∀ t, (wire D).get ((wire D).put t) = (t,[]) from
    fun t => by simpa using (wire D).parse t []]

def read (t : Table D) (x : Start) : Pair :=
  let w := BlockTrain.Net.tabulate fun j : Node D => weight j x
  (BlockTrain.Net.tabulate fun i => ∑ j, (t j).1 i * w j,
   BlockTrain.Net.tabulate fun i => ∑ j, (t j).2 i * w j)

def twice (f : Start → Pair) (x : Start) : Pair :=
  let y := f x
  let z := f y.1
  (z.1,y.2 + z.2)

private theorem axis (x : ℚ) (k : ℕ) (hk : k ≤ D) :
    ∑ i : Fin (D+1), (node i : ℝ)^k * (basis i x : ℝ) = (x:ℝ)^k := by
  let v : Fin (D+1) → ℝ := fun i => node i
  have inj : Set.InjOn v (univ : Finset (Fin (D+1))) := by
    intro i _ j _ h
    apply Fin.ext
    simpa [v,node] using h
  have deg : (Polynomial.X^k : Polynomial ℝ).degree < (univ : Finset (Fin (D+1))).card := by
    rw [Polynomial.degree_X_pow,card_univ,Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le hk
  have h := congrArg (Polynomial.eval (x:ℝ)) (Lagrange.eq_interpolate inj deg)
  simpa [Lagrange.interpolate_apply,Lagrange.basis,Lagrange.basisDivisor,
    Polynomial.eval_finsetSum,Polynomial.eval_prod,basis,v] using h.symm

open MvPolynomial

private theorem tensor (p : Polynomial21) (hp : p.totalDegree ≤ D) (x : Start) :
    ∑ j : Node D, eval (lift (site j)) p * (weight j x : ℝ) = eval (lift x) p := by
  have exp (y : Start) : eval (lift y) p =
      ∑ e ∈ p.support, p.coeff e * ∏ i, (y i : ℝ)^e i := by
    rw [eval_eq]
    refine sum_congr rfl fun e _ => congrArg (p.coeff e * ·) ?_
    exact prod_subset (subset_univ _) fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi,pow_zero]
  simp_rw [exp,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  simp only [weight,Rat.cast_prod,mul_assoc,← prod_mul_distrib,← mul_sum,site]
  have h (i) := (le_degreeOf_of_mem_support i he).trans
    ((degreeOf_le_totalDegree _ _).trans hp)
  rw [← Fintype.prod_sum (fun i (j : Fin (D+1)) => (node j : ℝ)^e i * (basis j (x i) : ℝ))]
  simp_rw [fun i => axis (x i) _ (h i)]

def Fits (D : ℕ) (f : Start → Start) : Prop :=
  ∃ p : Coord → Polynomial21, (∀ i, (p i).totalDegree ≤ D) ∧
    ∀ x i, (f x i:ℝ) = eval (lift x) (p i)

def Exact (D : ℕ) (f : Start → Pair) :=
  Fits D (fun x => (f x).1) ∧ Fits D (fun x => (f x).2)

theorem recover {f : Start → Pair} (h : Exact D f) : read (sample D f) = f := by
  have aux {g : Start → Start} (hg : Fits D g) (x : Start) (i : Coord) :
      ∑ j : Node D, g (site j) i * weight j x = g x i := by
    obtain ⟨p,d,e⟩ := hg
    apply Rat.cast_injective (α := ℝ)
    simp only [Rat.cast_sum,Rat.cast_mul,e]
    exact tensor _ (d i) _
  funext x
  simp only [read,BlockTrain.Net.tabulate_eq,sample_eq]
  exact Prod.ext (funext (aux h.1 x)) (funext (aux h.2 x))

theorem Fits.comp {f g : Start → Start} (a : Fits D f) (b : Fits D g) :
    Fits (D*D) (fun x => f (g x)) := by
  obtain ⟨p,hp,ep⟩ := a
  obtain ⟨q,hq,eq⟩ := b
  refine ⟨fun i => bind₁ q (p i),fun i => ?_,fun x i => ?_⟩
  · dsimp only
    rw [(p i).as_sum,map_sum]
    refine totalDegree_finsetSum_le fun e he => ?_
    rw [bind₁_monomial]
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    apply (totalDegree_finsetProd _ _).trans
    have h : ∑ i ∈ e.support, e i ≤ D := (le_totalDegree he).trans (hp i)
    apply le_trans _ (Nat.mul_le_mul_right D h)
    rw [sum_mul]
    exact sum_le_sum fun j _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hq j))
  · dsimp only
    rw [ep,← aeval_eq_eval,← aeval_eq_eval,aeval_bind₁]
    simp only [aeval_eq_eval]
    exact congrArg (fun y => eval y (p i)) (funext (eq x))

theorem Exact.twice {f : Start → Pair} (h : Exact D f) (one : 1 ≤ D) :
    Exact (D*D) (twice f) := by
  refine ⟨h.1.comp h.1,?_⟩
  obtain ⟨p,hp,ep⟩ := h.2
  obtain ⟨q,hq,eq⟩ := h.2.comp h.1
  refine ⟨fun i => p i + q i,fun i => (totalDegree_add _ _).trans
    (max_le ((hp i).trans (Nat.le_mul_of_pos_right _ one)) (hq i)),fun x i => ?_⟩
  simp only [EndpointTensor.twice,Pi.add_apply,Rat.cast_add,map_add,ep]
  rw [← eq]
  simp only [ep]

end ThreeBody.EndpointTensor

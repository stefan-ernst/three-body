module

public import ThreeBody.EndpointTensor
import Mathlib.Tactic.Positivity

/-! TB-117. The leaf uses formal Taylor arithmetic even at nonphysical
nodes. Expanded words occur solely in the equivalence proof. -/
@[expose] public section
namespace ThreeBody.EndpointTensor
open BlockArc BlockLearn EndpointPolynomial EndpointSquare MvPolynomial

variable (m : Body → ℚ) (h : ℚ) (d e : ℕ)

def leaf (x : Start) : Pair :=
  let t := Cell.table m h x d
  (BlockTrain.Net.tabulate fun i => ∑ k ∈ Finset.range (d+1), t k i,
    BlockTrain.Net.tabulate fun i => x i ^ e)

def order : ℕ → ℕ
  | 0 => 5*d+1+e
  | n+1 => order n * order n

def compile : (n : ℕ) → Table (order d e n)
  | 0 => sample _ (leaf m h d e)
  | n+1 => sample _ (twice (read (compile n)))

private theorem coeffs (x : Start) (n : ℕ) :
    ∀ i, Cell.Agrees n (fun k => Cell.table m h x n k i) (Cell.formal m h (lift x) i) := by
  induction n with
  | zero =>
    intro i j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    simp [Cell.table,Cell.formal,lift]
  | succ n ih =>
    intro i j hj
    rw [Cell.table,BlockTrain.Net.tabulate_eq]
    dsimp only
    by_cases eq : j = n+1
    · subst j
      rw [Function.update_self]
      push_cast
      rw [Cell.rhs_eq m _ _ ih]
      symm
      rw [eq_div_iff (by positivity),← PowerSeries.coeff_derivative,
        Cell.formal_ode,PowerSeries.coeff_C_mul]
    · rw [Function.update_of_ne eq]
      exact ih i j (by omega)

theorem leaf_eq (x : Start) (i : Coord) :
    ((leaf m h d e x).1 i:ℝ) =
      eval (lift x) (∑ j ∈ Finset.range (d+1), Cell.poly m h j i) := by
  simp only [leaf,BlockTrain.Net.tabulate_eq,Rat.cast_sum,map_sum]
  exact Finset.sum_congr rfl fun j hj =>
    (coeffs m h x d i j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).trans (Cell.coeff_poly ..)

private theorem leaf_exact : Exact (order d e 0) (leaf m h d e) := by
  refine ⟨⟨_,?_,leaf_eq m h d e⟩,⟨fun i => X i ^ e,?_,?_⟩⟩
  · intro i
    apply totalDegree_finsetSum_le
    intro j hj
    have deg (l : ℕ) : (Cell.poly m h l i).totalDegree ≤ 5*l+1 := by
      unfold Cell.poly
      induction l with
      | zero => simp
      | succ n ih =>
        rw [CellLie.term_succ]
        apply (totalDegree_smul_le _ _).trans
        have field (k : Coord) : (Cell.vector m h k).totalDegree ≤ 5 := by
          rw [Cell.vector,C_mul']
          exact (totalDegree_smul_le _ _).trans (Cell.raw_degree ..)
        exact (CellLie.lie_degree field _).trans (by omega)
    have := Finset.mem_range.mp hj
    exact (deg j).trans (by rw [order]; omega)
  · intro i
    exact (totalDegree_pow _ _).trans (by simp [order])
  · intro x i
    simp [leaf,BlockTrain.Net.tabulate_eq,lift]

def meaning (p : Packet) (x : Start) : Pair := (applyMap p.out x,applyMap p.cost x)

private theorem base : leaf m h d e = meaning (build (jet m h d) e 0) := by
  funext x
  apply Prod.ext
  · funext i
    apply Rat.cast_injective (α := ℝ)
    rw [leaf_eq]
    simp only [meaning,build,applyMap,atQ_real,denote_jet]
  · funext i
    simp [leaf,BlockTrain.Net.tabulate_eq,meaning,build,applyMap,atQ]

private theorem square_eq (p : Packet) : twice (meaning p) = meaning (square p) := by
  funext x
  apply Prod.ext <;> funext i <;> simp [twice,meaning,square,applyMap,atQ] <;> rfl

theorem order_pos (n : ℕ) : 1 ≤ order d e n := by
  induction n with
  | zero => rw [order]; omega
  | succ n ih => rw [order]; exact Nat.mul_pos ih ih

theorem compiled (n : ℕ) :
    read (compile m h d e n) = meaning (build (jet m h d) e n) ∧
    Exact (order d e n) (meaning (build (jet m h d) e n)) := by
  induction n with
  | zero =>
    rw [compile,← base]
    exact ⟨recover (leaf_exact ..),leaf_exact ..⟩
  | succ n ih =>
    rw [compile,ih.1,build,← square_eq]
    have ok := ih.2.twice (order_pos ..)
    exact ⟨recover ok,ok⟩

end ThreeBody.EndpointTensor

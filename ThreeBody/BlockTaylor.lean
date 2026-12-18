module
public import ThreeBody.BlockEnvelope
public import ThreeBody.BlockLaunch
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-70. One-cell state labels. Compute rational coefficients in
increasing order, with no Taylor oracle in the executable path. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Cell
open BlockArc PowerSeries
abbrev Seq := ℕ → ℚ
abbrev Series := PowerSeries ℝ
abbrev Field := Coord → Series

def conv (a b : Seq) : Seq := fun k => ∑ j ∈ Finset.antidiagonal k, a j.1 * b j.2
def cube (a : Seq) := conv (conv a a) a

def rhs (m : Body → ℚ) (z : Coord → Seq) : Coord → Seq
  | .inl (.inl (i,k)) => vel z i k
  | .inl (.inr (i,k)) => fun n => ∑ j, if i = j then 0 else
      m j * conv (pos z j k - pos z i k) (cube (z (.inr (edgeId i j)))) n
  | .inr e => fun n => -∑ k, conv (cube (z (.inr e)))
      (conv (pos z (right e) k - pos z (left e) k)
        (vel z (right e) k - vel z (left e) k)) n

def table (m : Body → ℚ) (h : ℚ) (x : Start) : ℕ → ℕ → Start
  | 0 => fun _ => x
  | n+1 =>
    let t := table m h x n
    let v := BlockTrain.Net.tabulate fun i =>
      h * rhs m (fun j k => t k j) i n / (n+1)
    Function.update t (n+1) v

def endpoint (m : Body → ℚ) (h : ℚ) (x : Start) (D bits : ℕ) : Start :=
  let t := table m h x D
  BlockTrain.Net.tabulate fun i => chop bits (∑ k ∈ Finset.range (D+1), t k i)

def Agrees (n : ℕ) (a : Seq) (A : Series) := ∀ j ≤ n, (a j:ℝ) = coeff j A

variable {n : ℕ} {a b : Seq} {A B : Series}

theorem Agrees.sub (ha : Agrees n a A) (hb : Agrees n b B) : Agrees n (a-b) (A-B) := by
  intro j hj
  simp [ha j hj,hb j hj]

theorem Agrees.mul (ha : Agrees n a A) (hb : Agrees n b B) : Agrees n (conv a b) (A*B) := by
  intro j hj
  rw [conv,coeff_mul,Rat.cast_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have e := Finset.mem_antidiagonal.mp hk
  rw [Rat.cast_mul,ha _ (by omega),hb _ (by omega)]

theorem Agrees.cubed (ha : Agrees n a A) : Agrees n (cube a) (A^3) := by
  rw [pow_succ,sq]
  exact (ha.mul ha).mul ha

theorem rhs_eq (m : Body → ℚ) (z : Coord → Seq) (Z : Field)
    (agree : ∀ i, Agrees n (z i) (Z i)) (i : Coord) :
    (rhs m z i n : ℝ) = coeff n (field (fun j => C (m j:ℝ)) Z i) := by
  rcases i with (⟨i,k⟩|⟨i,k⟩)|e
  · exact agree _ n le_rfl
  · rw [rhs,field,Rat.cast_sum,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split
    · simp
    rw [mul_assoc,coeff_C_mul,Rat.cast_mul]
    exact congrArg ((m j:ℝ) * ·) (((agree _).sub (agree _)).mul (agree _).cubed n le_rfl)
  · rw [rhs,field,neg_mul,Finset.mul_sum,map_neg,map_sum,Rat.cast_neg,Rat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (agree _).cubed.mul (((agree _).sub (agree _)).mul ((agree _).sub (agree _))) n le_rfl

/-- The scaled signed ODE as a formal series, with a local analytic
tail estimate. Only real mathematical data occur here. -/
structure Expansion (m : Body → ℚ) (h : ℚ) (x y : Z) (H : ℝ) (z : Field) : Prop where
  start : ∀ i, coeff 0 (z i) = x i
  ode : ∀ i n, coeff (n+1) (z i) =
    h * coeff n (field (fun j => C (m j:ℝ)) z i) / (n+1)
  tail : ∀ i D, |(∑ k ∈ Finset.range (D+1), coeff k (z i)) - y i| ≤ H * ulp D

variable {m : Body → ℚ} {h : ℚ} {x : Start} {y : Z} {H : ℝ} {z : Field}

theorem coefficients (e : Expansion m h (lift x) y H z) (D : ℕ) :
    ∀ i, Agrees D (fun k => table m h x D k i) (z i) := by
  induction D with
  | zero =>
    intro i j hj
    obtain rfl : j = 0 := by omega
    exact (e.start i).symm
  | succ n ih =>
    intro i j hj
    rw [table,BlockTrain.Net.tabulate_eq]
    dsimp only
    by_cases eq : j = n+1
    · subst j
      rw [Function.update_self,e.ode]
      push_cast
      rw [rhs_eq m _ z ih]
    · rw [Function.update_of_ne eq]
      exact ih i j (by omega)

theorem endpoint_error (e : Expansion m h (lift x) y H z) (D bits : ℕ) (i : Coord) :
    |(endpoint m h x D bits i:ℝ) - y i| ≤ ulp bits + H * ulp D := by
  rw [endpoint,BlockTrain.Net.tabulate_eq]
  refine (abs_sub_le _ _ _).trans (add_le_add (chop_error _ _) ?_)
  rw [Rat.cast_sum,Finset.sum_congr rfl (show ∀ k ∈ Finset.range (D+1),
    (table m h x D k i : ℝ) = coeff k (z i) from
      fun k hk => coefficients e D i k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))]
  exact e.tail i D

end ThreeBody.BlockLearn.Cell

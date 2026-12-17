module
public import ThreeBody.BlockMesh
public import ThreeBody.BlockPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-69. Finite columns, local residual arithmetic and the exact
lower-triangle and predecessor tests. -/
@[expose] public section
namespace ThreeBody.BlockColumns
open BlockArc BlockTrain BlockMesh Set
open BlockTrain.Poly
variable {n : ℕ}

/-- One padded scalar column, with a finite row and column even at depth zero.
`step 0` consumes the most significant digit. Dyadics embed exactly. -/
structure Column (n : ℕ) where
  width : ℕ
  row : Fin width → ℚ
  step : Fin n → Bit → Bit → Fin width → Fin width → ℚ
  col : Fin width → ℚ

def Column.net (c : Column n) : Net n :=
  ⟨Fin c.width,c.col,fun l d i j => c.step l.rev d.1 d.2.1 j i,c.row⟩

abbrev Line (n : ℕ) := List (ℕ × Column n)
abbrev Pair (n : ℕ) := List (ℕ × ℕ × Column n)

def line (l : Line n) : Poly n :=
  l.map fun t => ((0,t.1,0), t.2.net.map fun d => (0,d.2.1,0))
def pair (l : Pair n) : Poly n :=
  l.map fun t => ((t.1,t.2.1,0), t.2.2.net.map fun d => (d.1,d.2.1,0))

noncomputable def one (p : Poly n) (j : ℕ) (v : ℝ) :=
  val p (word n 0 j 0) 0 v 0
noncomputable def two (p : Poly n) (i j : ℕ) (u v : ℝ) :=
  val p (word n i j 0) u v 0

variable (i j k : ℕ) (u v : ℝ) (x : Z)

theorem line_val (l : Line n) :
    val (line l) (word n i j k) u v x = one (line l) j v := by
  unfold one
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [line,List.map_cons,val,Net.read_map,mon,pow_zero,one_mul,Pi.zero_apply,
      Finset.prod_const_one,mul_one] at *
    rw [ih]; rfl

theorem line_deriv (l : Line n) :
    val (derivV (line l)) (word n i j k) u v x = one (derivV (line l)) j v := by
  unfold one
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a.1 = 0
    · simpa [derivV,line,h] using ih
    simp only [derivV,line,List.map_cons,List.filter_cons,bne_iff_ne,h,ne_eq,not_false_eq_true,
      ite_true,val,Net.read_times,Net.read_single,Net.read_map,mon,pow_zero,
      one_mul,Pi.zero_apply,Finset.prod_const_one,mul_one] at *
    rw [ih]; rfl

theorem pair_val (l : Pair n) :
    val (pair l) (word n i j k) u v x = two (pair l) i j u v := by
  unfold two
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [pair,List.map_cons,val,Net.read_map,mon,pow_zero,Pi.zero_apply,
      Finset.prod_const_one,mul_one] at *
    rw [ih]; rfl

def order : Net n := machine leStep 0
def neighbor : Net n := order.times (machine nextStep 1)
def joins (p : Poly n) := test neighbor (sub (boundary p true) (boundary p false)) 0

theorem ordered (hi : i < 2^n) (hj : j ≤ i) :
    order.read (word n i j k) = 1 := by
  rw [order,read_le _ _ _ hi (hj.trans_lt hi)]
  simp [hj]

theorem joined_values (p : Poly n) (ok : joins p = true)
    (hi : i < 2^n) (hj : j < i) (hu : u ∈ Icc 0 1) :
    val p (word n i j j) u 1 0 = val p (word n i (j+1) j) u 0 0 := by
  have active : neighbor.read (word n i (j+1) j) = 1 := by
    rw [neighbor,Net.read_times,ordered i _ _ hi hj,read_next _ _ _
      (lt_of_le_of_lt hj hi) (hj.trans hi)]
    simp
  have h := certified _ _ u 0 (0:Z) ok active hu ⟨le_rfl,zero_le_one⟩ (by simp)
  simpa [val_boundary,sub_eq_zero] using h

theorem line_join (l : Line n) (ok : joins (line l) = true)
    (hi : i < 2^n) (hj : j < i) : one (line l) j 1 = one (line l) (j+1) 0 := by
  simpa only [line_val] using joined_values i j 0 _ ok hi hj ⟨le_rfl,zero_le_one⟩

theorem pair_join (l : Pair n) (ok : joins (pair l) = true)
    (hi : i < 2^n) (hj : j < i) (hu : u ∈ Icc 0 1) :
    two (pair l) i j u 1 = two (pair l) i (j+1) u 0 := by
  simpa only [pair_val] using joined_values i j u _ ok hi hj hu

def sum3 (f : Body → Poly n) := f 0 ++ f 1 ++ f 2
def sumZ (f : Coord → Poly n) :=
  sum3 (fun i => sum3 fun k => f (.inl (.inl (i,k)))) ++
  sum3 (fun i => sum3 fun k => f (.inl (.inr (i,k)))) ++
  sum3 (fun e => f (.inr e))

@[simp] theorem val_sum3 (f : Body → Poly n) (w : Word n) :
    val (sum3 f) w u v x = ∑ i, val (f i) w u v x := by
  simp [sum3,Fin.sum_univ_three,add_assoc]

@[simp] theorem val_sumZ (f : Coord → Poly n) (w : Word n) :
    val (sumZ f) w u v x = ∑ i, val (f i) w u v x := by
  simp only [sumZ,val_add,val_sum3,Fintype.sum_sum_type,Fintype.sum_prod_type]

def cube (p : Poly n) := mul (mul p p) p
def rhs (m : Body → ℚ) (z : Coord → Poly n) : Coord → Poly n
  | .inl (.inl (i,k)) => vel z i k
  | .inl (.inr (i,k)) => sum3 fun j => if i = j then const 0 else
      mul (scale (m j) (sub (pos z j k) (pos z i k))) (cube (z (.inr (edgeId i j))))
  | .inr e => mul (scale (-1) (cube (z (.inr e)))) (sum3 fun k =>
      mul (sub (pos z (right e) k) (pos z (left e) k))
        (sub (vel z (right e) k) (vel z (left e) k)))

theorem val_rhs (m : Body → ℚ) (z : Coord → Poly n) (w : Word n) (c : Coord) :
    val (rhs m z c) w u v x = field (fun i => (m i:ℝ)) (fun i => val (z i) w u v x) c := by
  rcases c with ((⟨i,k⟩ | ⟨i,k⟩) | e)
  · rfl
  · rw [rhs,field,val_sum3]
    refine Finset.sum_congr rfl fun j _ => ?_
    split <;> simp [cube,pos,pow_succ]
  · simp [rhs,field,cube,pos,vel,pow_succ]

structure Arrays (n : ℕ) where
  Y : Coord → Line n
  A : Coord → Coord → Line n
  K : Coord → Coord → Pair n

namespace Arrays
variable (c : Arrays n)

def trial (r : ℚ) (l : Coord) := line (c.Y l) ++ scale r (varX l)
def defect (m : Body → ℚ) (σ a r : ℚ) (l : Coord) :=
  sub (sub (scale σ (rhs m (c.trial r) l)) (scale a (derivV (line (c.Y l)))))
    (sumZ fun b => mul (line (c.A l b)) (scale r (varX b)))
def backward (a : ℚ) (l b : Coord) :=
  scale a (derivV (pair (c.K l b))) ++
    sumZ (fun q => mul (pair (c.K l q)) (line (c.A q b)))
def diagonal (l b : Coord) :=
  sub (const (if l = b then 1 else 0)) (diag (pair (c.K l b)))

def passes (m : Body → ℚ) (σ a r M ε B : ℚ) : Prop :=
  (∀ l, joins (line (c.Y l)) = true) ∧
  (∀ l b, joins (pair (c.K l b)) = true) ∧
  (∀ l, test order (c.defect m σ a r l) B = true) ∧
  (∀ l b, test order (pair (c.K l b)) (M/21) = true) ∧
  (∀ l b, test order (c.backward a l b) (ε/21) = true) ∧
  (∀ l b, test order (c.diagonal l b) (1/2/21) = true)

instance (m : Body → ℚ) (σ a r M ε B : ℚ) : Decidable (c.passes m σ a r M ε B) := by
  unfold passes
  infer_instance

end Arrays
end ThreeBody.BlockColumns

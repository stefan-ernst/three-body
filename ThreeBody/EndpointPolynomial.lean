module

public import ThreeBody.EndpointDomain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-114. Expanded rational polynomials. A term is a coefficient
and a flat word of variable indices. Substitution acts on words;
it has no argument for the launch, an evaluator or a midpoint. -/
@[expose] public section
namespace ThreeBody.EndpointPolynomial
open BlockArc BlockLearn MvPolynomial

abbrev Poly := List (ℚ × List Coord)
abbrev Map := Coord → Poly

def num (a : ℚ) : Poly := [(a,[])]
def var (i : Coord) : Poly := [(1,[i])]
def mul (p q : Poly) : Poly :=
  p.flatMap fun t => q.map fun u => (t.1*u.1,t.2 ++ u.2)
def sub (p q : Poly) := p ++ mul (num (-1)) q
def power (p : Poly) : ℕ → Poly
  | 0 => num 1
  | n+1 => mul (power p n) p
def sum3 (p : Body → Poly) := p 0 ++ p 1 ++ p 2

def product (f : Map) : List Coord → Poly
  | [] => num 1
  | i::l => mul (f i) (product f l)

def replace (f : Map) : Poly → Poly
  | [] => []
  | (a,l)::p => mul (num a) (product f l) ++ replace f p

def diffWord (v : Map) : List Coord → Poly
  | [] => []
  | i::l => mul (v i) [(1,l)] ++ mul (var i) (diffWord v l)

def diff (v : Map) : Poly → Poly
  | [] => []
  | (a,l)::p => mul (num a) (diffWord v l) ++ diff v p

def raw (m : Body → ℚ) : Map
  | .inl (.inl (i,k)) => vel var i k
  | .inl (.inr (i,k)) => sum3 fun j => if i = j then [] else
      mul (mul (num (m j)) (sub (pos var j k) (pos var i k)))
        (power (var (.inr (edgeId i j))) 3)
  | .inr e => mul (mul (num (-1)) (power (var (.inr e)) 3)) (sum3 fun k =>
      mul (sub (pos var (right e) k) (pos var (left e) k))
        (sub (vel var (right e) k) (vel var (left e) k)))

def weight : Poly → ℚ
  | [] => 0
  | (a,_)::p => |a| + weight p

def size (m : Body → ℚ) := ∑ i, weight (raw m i)

def term (v : Map) (i : Coord) : ℕ → Poly
  | 0 => var i
  | n+1 => mul (num ((n+1:ℚ)⁻¹)) (diff v (term v i n))

def series (v : Map) (i : Coord) : ℕ → Poly
  | 0 => var i
  | n+1 => series v i n ++ term v i (n+1)

def jet (m : Body → ℚ) (h : ℚ) (d : ℕ) : Map :=
  fun i => series (fun j => mul (num h) (raw m j)) i d

def value {A : Type} [CommRing A] (c : ℚ →+* A) (x : Coord → A) : Poly → A
  | [] => 0
  | (a,l)::p => c a * (l.map x).prod + value c x p

section
variable {A : Type} [CommRing A] (c : ℚ →+* A) (x : Coord → A)

@[simp] theorem value_num (a : ℚ) : value c x (num a) = c a := by simp [value,num]
@[simp] theorem value_var (i : Coord) : value c x (var i) = x i := by simp [value,var]
@[simp] theorem value_add (p q : Poly) :
    value c x (p ++ q) = value c x p + value c x q := by
  induction p with
  | nil => simp [value]
  | cons t p ih => simp [value,ih,add_assoc]

@[simp] theorem value_mul (p q : Poly) :
    value c x (mul p q) = value c x p * value c x q := by
  induction p with
  | nil => simp [mul,value]
  | cons t p ih =>
    rw [mul,List.flatMap_cons,value_add,← mul,ih,value,add_mul]
    congr 1
    clear ih
    induction q with
    | nil => simp [value]
    | cons u q ih =>
      rw [List.map_cons,value,ih,value,mul_add]
      simp only [map_mul,List.map_append,List.prod_append]
      ring

@[simp] theorem value_sub (p q : Poly) :
    value c x (sub p q) = value c x p - value c x q := by simp [sub,sub_eq_add_neg]
@[simp] theorem value_power (p : Poly) (n : ℕ) :
    value c x (power p n) = value c x p ^ n := by
  induction n <;> simp_all [power,pow_succ]

@[simp] theorem value_product (f : Map) (l : List Coord) :
    value c x (product f l) = (l.map (fun i => value c x (f i))).prod := by
  induction l <;> simp_all [product]

@[simp] theorem value_replace (f : Map) (p : Poly) :
    value c x (replace f p) = value c (fun i => value c x (f i)) p := by
  induction p <;> simp_all [replace,value]

@[simp] theorem value_sum3 (p : Body → Poly) :
    value c x (sum3 p) = ∑ i, value c x (p i) := by simp [sum3,Fin.sum_univ_three,add_assoc]

end

def atQ (x : Start) (p : Poly) := value (RingHom.id ℚ) x p
noncomputable def denote (p : Poly) : MvPolynomial Coord ℝ :=
  value (C.comp (algebraMap ℚ ℝ)) X p

theorem atQ_real (x : Start) (p : Poly) :
    (atQ x p : ℝ) = eval (lift x) (denote p) := by
  have word (l : List Coord) :
      ((l.map x).prod : ℝ) = eval (lift x) (l.map (X (R := ℝ))).prod := by
    induction l <;> simp_all [lift]
  unfold atQ denote
  induction p <;> simp_all [value]

theorem denote_raw (m : Body → ℚ) (i : Coord) : denote (raw m i) = Cell.raw m i := by
  rcases i with (⟨i,k⟩|⟨i,k⟩)|e <;>
    simp [denote,raw,Cell.raw,field,pos,vel,apply_ite (value _ _),value]

theorem mass_le (p : Poly) : Chart.mass (denote p) ≤ (weight p : ℝ) := by
  have word (l : List Coord) : Chart.mass (l.map (X (R := ℝ))).prod ≤ 1 := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons,List.prod_cons]
      exact (Chart.mass_mul _ _).trans (by simpa using ih)
  unfold denote
  induction p with
  | nil => simp [value,weight]
  | cons t p ih =>
    rw [value,weight,Rat.cast_add,Rat.cast_abs]
    apply (Chart.mass_add _ _).trans
    refine add_le_add ((Chart.mass_mul _ _).trans ?_) ih
    simp only [RingHom.comp_apply,Chart.mass_C]
    exact mul_le_of_le_one_right (abs_nonneg _) (word _)

theorem scale_le (m : Body → ℚ) : Cell.scale m ≤ (size m : ℝ) := by
  rw [Cell.scale,size,Rat.cast_sum]
  exact Finset.sum_le_sum fun i _ => by rw [← denote_raw]; exact mass_le _

theorem denote_diff (v : Map) (p : Poly) :
    denote (diff v p) = mkDerivation ℝ (fun i => denote (v i)) (denote p) := by
  let D := mkDerivation ℝ (fun i => denote (v i))
  have word (l : List Coord) : denote (diffWord v l) = D (l.map X).prod := by
    induction l with
    | nil => simp [diffWord,denote,value]
    | cons i l ih =>
      rw [diffWord,List.map_cons,List.prod_cons,Derivation.leibniz,← ih]
      simp [denote,value,D,smul_eq_mul,add_comm,mul_comm]
  induction p with
  | nil => simp [diff,denote,value]
  | cons t p ih =>
    unfold denote at *
    rw [diff,value_add,value_mul,value_num,word,ih,value]
    simp [D,Derivation.leibniz,smul_eq_mul,denote]

theorem denote_term (v : Map) (i : Coord) (n : ℕ) :
    denote (term v i n) = CellLie.term (fun j => denote (v j)) n (X i) := by
  induction n with
  | zero => simp [term,denote]
  | succ n ih =>
    rw [term,CellLie.term_succ,← ih,← C_mul']
    have eq := denote_diff v (term v i n)
    simp only [denote,value_mul,value_num,RingHom.comp_apply] at *
    rw [eq]
    simp

theorem denote_jet (m : Body → ℚ) (h : ℚ) (d : ℕ) (i : Coord) :
    denote (jet m h d i) = ∑ j ∈ Finset.range (d+1), Cell.poly m h j i := by
  let v := fun j => mul (num h) (raw m j)
  have eq : (fun j => denote (v j)) = Cell.vector m h := by
    funext j
    rw [Cell.vector,← denote_raw]
    simp [v,denote]
  induction d with
  | zero => simp [jet,series,denote,Cell.poly]
  | succ d ih =>
    change denote (series v i (d+1)) = _
    rw [series,Finset.sum_range_succ]
    have add (p q : Poly) : denote (p ++ q) = denote p + denote q := value_add ..
    rw [add,denote_term,eq]
    exact congrArg (· + Cell.poly m h (d+1) i) ih

end ThreeBody.EndpointPolynomial

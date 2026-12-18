module
public import ThreeBody.BlockFlat
import Mathlib.Tactic.Ring

/-! TB-70. Exact linear join correction. Prove coefficient-level
agreement in the format consumed by the finite verifier. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Flat
open BlockTrain BlockColumns
variable {n : ℕ}

def eval (j : ℕ) (v : ℚ) : Line n → ℚ
  | [] => 0
  | a::l => val a.2 0 j * v^a.1 + eval j v l

def collect (v : ℚ) : Line n → Column n
  | [] => const 0
  | a::l => add (scale (v^a.1) a.2) (collect v l)

def correction (l : Line n) :=
  add (previous (collect 1 l)) (scale (-1) (mul (previous (const 1)) (collect 0 l)))

def repair (l : Line n) : Line n :=
  let d := correction l
  (0,d) :: (1,scale (-1) d) :: l

def Joined (l : Line n) := ∀ j, j+1 < 2^n → eval j 1 l = eval (j+1) 0 l

theorem collect_eq (l : Line n) (j : ℕ) (v : ℚ) :
    val (collect v l) 0 j = eval j v l := by
  induction l with
  | nil => simp [collect,eval]
  | cons a l ih => simp [collect,eval,ih,mul_comm]

theorem repair_eq (l : Line n) (j : ℕ) (hj : j < 2^n) (v : ℚ) :
    eval j v (repair l) = eval j v l +
      (1-v) * (if j = 0 then 0 else eval (j-1) 1 l - eval j 0 l) := by
  simp only [repair,eval,correction,val_scale,val_add,val_mul,previous_eq _ _ _ hj,
    collect_eq,val_const,pow_zero,pow_one]
  split <;> ring

theorem joined (l : Line n) : Joined (repair l) := by
  intro j hj
  rw [repair_eq _ _ (by omega),repair_eq _ _ hj]
  simp

theorem initial (l : Line n) : eval 0 0 (repair l) = eval 0 0 l := by
  rw [repair_eq _ _ (by positivity)]
  simp

def fixed (x : ℚ) : Line n := [(0,const x)]
def times (p q : Line n) : Line n :=
  p.flatMap fun a => q.map fun b => (a.1+b.1,mul a.2 b.2)
def factor (x : ℚ) (p : Line n) := times (fixed x) p
def minus (p q : Line n) := p ++ factor (-1) q

@[simp] theorem eval_fixed (j : ℕ) (v x : ℚ) : eval j v (fixed (n := n) x) = x := by
  simp [eval,fixed]
@[simp] theorem eval_append (j : ℕ) (v : ℚ) (p q : Line n) :
    eval j v (p ++ q) = eval j v p + eval j v q := by
  induction p <;> simp_all [eval,add_assoc]
@[simp] theorem eval_times (j : ℕ) (v : ℚ) (p q : Line n) :
    eval j v (times p q) = eval j v p * eval j v q := by
  induction p with
  | nil => simp [times,eval]
  | cons a p ih =>
    rw [times,List.flatMap_cons,eval_append,← times,ih,eval,add_mul]
    congr 1
    clear ih
    induction q with
    | nil => simp [eval]
    | cons b q ih =>
      rw [List.map_cons,eval,ih,eval,val_mul,pow_add]
      ring
@[simp] theorem eval_factor (j : ℕ) (v x : ℚ) (p : Line n) :
    eval j v (factor x p) = x * eval j v p := by simp [factor]
@[simp] theorem eval_minus (j : ℕ) (v : ℚ) (p q : Line n) :
    eval j v (minus p q) = eval j v p - eval j v q := by simp [minus,sub_eq_add_neg]

def outer (p q : Line n) : Pair n :=
  p.flatMap fun a => q.map fun b => (a.1,b.1,mul (target a.2) (source b.2))

def coeffAt (e : Power) (w : Word n) (p : Poly n) := (Poly.coeff e p).read w

theorem cons (e : Power) (w : Word n) (p : Poly n) (d : Power) (a : Net n) :
    coeffAt e w ((d,a)::p) = (if e = d then a.read w else 0) + coeffAt e w p := by
  by_cases h : e = d <;> simp [coeffAt,Poly.coeff,h]

theorem append (e : Power) (w : Word n) (p q : Poly n) :
    coeffAt e w (p ++ q) = coeffAt e w p + coeffAt e w q := by
  induction p with
  | nil => simp [coeffAt,Poly.coeff]
  | cons a p ih => rw [List.cons_append,cons,ih,cons,add_assoc]

theorem scaled (e : Power) (w : Word n) (p : Poly n) (a : ℚ) :
    coeffAt e w (Poly.scale a p) = a * coeffAt e w p := by
  induction p with
  | nil => simp [Poly.scale,Poly.mul,Poly.const,coeffAt,Poly.coeff]
  | cons b p ih =>
    simp only [Poly.scale,Poly.mul,Poly.const,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.map_cons,zero_add] at *
    rw [cons,ih,cons,Net.read_times,Net.read_single,mul_add]
    split <;> simp

theorem subtract (e : Power) (w : Word n) (p q : Poly n) :
    coeffAt e w (Poly.sub p q) = coeffAt e w p - coeffAt e w q := by
  rw [Poly.sub,append,scaled,neg_one_mul,sub_eq_add_neg]

def Seam (p : Poly n) :=
  ∀ i < 2^n, ∀ j < i, ∀ e, coeffAt e (word n i (j+1) j) (Poly.boundary p true) =
    coeffAt e (word n i (j+1) j) (Poly.boundary p false)

theorem Seam.matching {p : Poly n} (h : Seam p) : BlockCheck.Match p := by
  intro i hi j hj e _
  change coeffAt _ _ _ = _
  rw [subtract,h i hi j hj,sub_self]

theorem boundary_line (l : Line n) (i j : ℕ) (e : Power) (old : Bool) :
    coeffAt e (word n i (j+1) j) (Poly.boundary (line l) old) =
    if e = (0,0,0) then eval (if old then j else j+1) (if old then 1 else 0) l else 0 := by
  induction l with
  | nil => simp [coeffAt,Poly.coeff,line,Poly.boundary,eval]
  | cons a l ih =>
    rw [line,List.map_cons,← line,Poly.boundary,List.map_cons,← Poly.boundary,
      cons,ih,Net.read_times,Net.read_single,Net.read_map,Net.read_map,eval]
    have eq : (fun d : Digit => (0,d.2.1,0)) ∘
        ((fun d : Digit => (d.1,if old then d.2.2 else d.2.1,d.2.2)) ∘ word n i (j+1) j) =
        word n 0 (if old then j else j+1) 0 := by
      funext k; cases old <;> simp [word,zero_bit]
    rw [eq]
    split <;> simp [val,mul_comm]

theorem line_match {p : Line n} (h : Joined p) : BlockCheck.Match (line p) := by
  apply Seam.matching
  intro i hi j hj e
  rw [boundary_line,boundary_line]
  simp [h j (by omega)]

theorem outer_entry (a : ℕ × Column n) (l : Line n) (i j : ℕ) (e : Power) (old : Bool) :
    coeffAt e (word n i (j+1) j) (Poly.boundary (pair
      (l.map fun b => (a.1,b.1,mul (target a.2) (source b.2)))) old) =
    if e = (a.1,0,0) then val a.2 0 i * eval (if old then j else j+1)
      (if old then 1 else 0) l else 0 := by
  induction l with
  | nil => simp [coeffAt,Poly.coeff,pair,Poly.boundary,eval]
  | cons b l ih =>
    rw [List.map_cons,pair,List.map_cons,← pair,Poly.boundary,List.map_cons,← Poly.boundary,
      cons,ih,Net.read_times,Net.read_single,Net.read_map,Net.read_map,eval]
    have eq : (fun d : Digit => (d.1,d.2.1,0)) ∘
        ((fun d : Digit => (d.1,if old then d.2.2 else d.2.1,d.2.2)) ∘ word n i (j+1) j) =
        word n i (if old then j else j+1) 0 := by
      funext k; cases old <;> simp [word,zero_bit]
    rw [eq,← val,val_mul,val_source,val_target]
    split <;> ring

theorem seam_append {p q : Pair n} (a : Seam (pair p)) (b : Seam (pair q)) :
    Seam (pair (p ++ q)) := by
  intro i hi j hj e
  simp only [pair,Poly.boundary,List.map_append,append]
  exact congrArg₂ (· + ·) (a i hi j hj e) (b i hi j hj e)

theorem seam_nil : Seam (pair ([] : Pair n)) := by intro _ _ _ _ _; rfl

theorem seam_outer (p : Line n) {q : Line n} (h : Joined q) : Seam (pair (outer p q)) := by
  induction p with
  | nil => exact seam_nil
  | cons a p ih =>
    rw [outer,List.flatMap_cons]
    refine seam_append ?_ ih
    intro i hi j hj e
    rw [outer_entry,outer_entry]
    simp [h j (by omega)]

end ThreeBody.BlockLearn.Flat

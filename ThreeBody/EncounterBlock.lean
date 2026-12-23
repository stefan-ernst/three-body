module

public import ThreeBody.EncounterSignal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! TB-216. Two copies of the same program on one word, an area test
for interior answers and a single cut for an addressed computation. -/
@[expose] public noncomputable section
namespace ThreeBody.EncounterBlock
open EncounterWord

private theorem semantic (σ : Env) (φ : Formula) :
    value (compile σ φ) = EncounterWord.code (truth σ φ) := by
  simpa only [expanded,Bool.false_eq_true,↓reduceIte] using correct σ φ

def lower (k : ℕ) : Mat := ⟨1,0,-(k:ℚ)/6,1⟩

private theorem add (j k : ℕ) : mul (lower j) (lower k) = lower (j+k) := by
  simp [mul,lower]
  ring

-- First chronological Y of the inverted conjunction in the disjunction.
private def early (x : Expr) :=
  let l := Expr.bit true
  let a := Expr.seq (.inv l) (.seq (.inv (copies x 8)) (.seq (copies l 3) (copies x 3)))
  Expr.seq (copies l 2) (.seq (copies l 2) (.inv a))

theorem pair (σ : Env) (f φ : Formula) (hf : truth σ f = false) :
    let w := bits (compile σ (.or f φ)) false
    let y := bits (compile σ φ) false
    ∀ k ∈ ({0,2} : Finset ℕ), ∃ p s, w = p ++ y ++ s ∧ run p = lower k := by
  dsimp only
  intro k hk
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl | rfl
  · refine ⟨bits (conj (compile σ f) (compile σ φ)) true, bits (compile σ f) false,
      by simp only [compile,disj,bits,Bool.not_false,List.append_assoc], ?_⟩
    have h := semantic σ (.and f φ)
    simp only [compile,truth,hf,Bool.false_and] at h
    rw [expanded,h]
    decide +kernel
  · refine ⟨bits (early (compile σ f)) false, ?_⟩
    have e : run (bits (early (compile σ f)) false) = lower 2 := by
      rw [expanded]
      simp only [early,value,copies,semantic,hf]
      decide +kernel
    simp only [e,and_true]
    simp only [compile,disj,conj,early,bits,copies,Bool.not_false,
      Bool.not_true,List.append_assoc]
    exact ⟨_,rfl⟩

-- The two columns have run through the same arbitrary determinant-one prefix.
theorem area {t a b c d : ℝ} (ht : 1 < t) (unit : a*d-b*c = 1) :
    1/3 ≤ |(b-t*a)*((1+t/3)*d-t*c) - ((1+t/3)*b-t*a)*(d-t*c)| := by
  rw [show (b-t*a)*((1+t/3)*d-t*c) - ((1+t/3)*b-t*a)*(d-t*c) =
      -(t^2/3)*(a*d-b*c) by ring, unit,mul_one,abs_neg]
  exact le_trans (by nlinarith : (1:ℝ)/3 ≤ t^2/3) (le_abs_self _)

-- Two y rows bracketing a lower shear; the intermediate upper
-- shears can have arbitrary common strength. Differences are scaled
-- and orientation corrected. No bound on individual entries.
theorem visible (v : Bool) (x y u w h l : ℝ)
    (span : 1/3 ≤ |x*w-u*y|) (turn : 1/2 ≤ |l|)
    (z : Fin 4 → ℝ)
    (err : ∀ i, |z i - (if v then ![y,w,y-l*(x+h*y),w-l*(u+h*w)] i else 0)| ≤ 1/16) :
    (∃ i, 1/8 < |z i|) ↔ v = true := by
  cases v
  · simp only [Bool.false_eq_true,↓reduceIte,sub_zero] at err
    exact ⟨fun ⟨i,hi⟩ => by linarith [err i],by simp⟩
  · refine ⟨fun _ => rfl,fun _ => ?_⟩
    by_contra! small
    have cap (i : Fin 4) :
        |![y,w,y-l*(x+h*y),w-l*(u+h*w)] i| ≤ 1/4 := by
      obtain ⟨a,b⟩ := abs_le.mp (small i)
      obtain ⟨c,d⟩ := abs_le.mp (err i)
      simp only [↓reduceIte] at c d
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have prod (i j : Fin 4) := mul_le_mul (cap i) (cap j) (abs_nonneg _) (by norm_num)
    have m := prod 0 3
    have n := prod 1 2
    change |y| * |w-l*(u+h*w)| ≤ _ at m
    change |w| * |y-l*(x+h*y)| ≤ _ at n
    rw [← abs_mul] at m n
    have big := mul_le_mul turn span (by norm_num) (abs_nonneg _)
    rw [← abs_mul,show l*(x*w-u*y) = y*(w-l*(u+h*w))-w*(y-l*(x+h*y)) by ring] at big
    linarith [abs_sub (y*(w-l*(u+h*w))) (w*(y-l*(x+h*y)))]

-- Choose positive copies in a conjunction. For the right child
-- we can stop before knowing either child's truth.
private def first := bits (copies (.bit true) 2) false

private def second (y : Expr) :=
  let l := Expr.bit true
  let b := Expr.seq (.inv (copies l 2)) (.seq (.inv (copies y 3)) (.seq (copies l 6) y))
  bits (.seq l (.seq (copies l 4) (.inv b))) false

private theorem right (x y : Expr) :
    (∃ s, bits (conj x y) false = first ++ bits y false ++ s) ∧ run first = lower 2 := by
  constructor
  · simp only [first,conj,bits,copies,Bool.not_false,Bool.not_true,List.append_assoc]
    exact ⟨_,rfl⟩
  · unfold first
    rw [expanded]
    decide +kernel

private theorem left (σ : Env) (x : Expr) (y : Formula) (hy : truth σ y = false) :
    (∃ s, bits (conj x (compile σ y)) false =
      second (compile σ y) ++ bits x false ++ s) ∧ run (second (compile σ y)) = lower 1 := by
  constructor
  · simp only [second,conj,bits,copies,Bool.not_false,Bool.not_true,List.append_assoc]
    exact ⟨_,rfl⟩
  · unfold second
    rw [expanded]
    simp only [value,copies,semantic,hy]
    decide +kernel

def program (φ : Formula) : List (ℕ × Bool) → Formula
  | [] => .and (.lit false) φ
  | (i,_) :: a => .all i (program φ a)

def assign (σ : Env) : List (ℕ × Bool) → Env
  | [] => σ
  | (i,b) :: a => assign (Function.update σ i b) a

def depth : List (ℕ × Bool) → ℕ
  | [] => 2
  | (_,b) :: a => depth a + if b then 2 else 1

private theorem masked (σ : Env) (φ : Formula) (a : List (ℕ × Bool)) :
    truth σ (program φ a) = false := by
  induction a generalizing σ with
  | nil => rfl
  | cons z a ih => simp [program,truth,ih]

-- TB-237. Outer right then inner left, or outer left then inner right:
-- the two disjoint positive copies receive exactly the same column.
theorem balanced (σ : Env) (i : ℕ) (x y : Formula) (a : List (ℕ × Bool)) :
    let X := program x a
    let Y := program y a
    let W := bits (compile σ (.and (.all i X) (.all i Y))) false
    let E := bits (compile (Function.update σ i false) Y) false
    let H := bits (compile (Function.update σ i true) X) false
    ∃ p q s, W = p ++ E ++ q ++ H ++ s ∧
      run p = lower 3 ∧ run (p ++ E ++ q) = lower 3 := by
  intro X Y W E H
  let A := compile σ (.all i X)
  let B := compile σ (.all i Y)
  obtain ⟨⟨s,hs⟩,hb⟩ := left σ A (.all i Y) (masked σ y ((i,false)::a))
  obtain ⟨⟨t,ht⟩,hf⟩ := right (compile (Function.update σ i false) X)
    (compile (Function.update σ i true) X)
  obtain ⟨⟨u,hu⟩,hy⟩ := left (Function.update σ i true)
    (compile (Function.update σ i false) Y) Y (masked _ _ _)
  have split (z : Expr) : ∃ r, second z = first ++ bits z false ++ r := by
    simp only [second,first,bits,copies,Bool.not_false,Bool.not_true,List.append_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨r,hr⟩ := split B
  change bits B false = _ ++ E ++ u at hu
  change bits A false = first ++ H ++ t at ht
  change W = second B ++ bits A false ++ s at hs
  rw [hu] at hr
  let p := first ++ second (compile (Function.update σ i true) Y)
  have pre : p ++ E ++ (u ++ r ++ first) = second B ++ first := by
    simp only [p,hr,List.append_assoc]
  refine ⟨p,u ++ r ++ first,t ++ s,?_,?_,?_⟩
  · rw [pre,hs,ht]
    simp only [List.append_assoc]
  · unfold p
    rw [concat,hy,hf,add]
  · rw [pre,concat,hf,hb,add]

theorem address (σ : Env) (φ : Formula) (a : List (ℕ × Bool)) :
    ∃ p s, bits (compile σ (program φ a)) false =
      p ++ bits (compile (assign σ a) φ) false ++ s ∧ run p = lower (depth a) := by
  induction a generalizing σ with
  | nil =>
    obtain ⟨⟨s,eq⟩,val⟩ := right (literal false) (compile σ φ)
    exact ⟨first,s,eq,val⟩
  | cons z a ih =>
    obtain ⟨i,b⟩ := z
    obtain ⟨p,s,eq,val⟩ := ih (Function.update σ i b)
    let x := compile (Function.update σ i false) (program φ a)
    let y := compile (Function.update σ i true) (program φ a)
    have pick : ∃ q t, bits (conj x y) false =
        q ++ bits (compile (Function.update σ i b) (program φ a)) false ++ t ∧
        run q = lower (if b then 2 else 1) := by
      cases b
      · obtain ⟨⟨t,e⟩,h⟩ := left (Function.update σ i true) x (program φ a) (masked _ _ _)
        exact ⟨_,t,e,h⟩
      · obtain ⟨⟨t,e⟩,h⟩ := right x y
        exact ⟨_,t,e,h⟩
    obtain ⟨q,t,e,h⟩ := pick
    refine ⟨q ++ p,s ++ t,?_,?_⟩
    · change bits (conj x y) false = _
      simp only [e,eq,assign,List.append_assoc]
    · rw [concat,val,h,add,depth]

theorem cut (σ : Env) (φ : Formula) (a : List (ℕ × Bool)) :
    ∃ p s, bits (compile σ (program φ a)) false = p ++ s ∧
      run p = mul (EncounterWord.code (truth (assign σ a) φ)) (lower (depth a)) := by
  obtain ⟨p,s,eq,val⟩ := address σ φ a
  exact ⟨_,s,eq,by rw [concat,correct,val]⟩

def contrast (t : ℝ) (m : Mat) : ℝ :=
  (m.b-t*m.a) - (m.d-t*m.c)

-- Remove the known false baseline from a scaled outgoing observation.
theorem decode {t z : ℝ} (ht : 1 < t) (k : ℕ) (v : Bool)
    (err : |z - contrast t (mul (EncounterWord.code v) (lower k))| ≤ 1/32) :
    (1/12 < z - contrast t (lower k) ↔ v = true) := by
  have delta : contrast t (mul (EncounterWord.code v) (lower k)) - contrast t (lower k) =
      if v then (1+t*k/6)/6 else 0 := by
    cases v <;> simp [contrast,lower,EncounterWord.code,mul,one,gen]
    ring
  obtain ⟨a,b⟩ := abs_le.mp err
  cases v <;> simp only [Bool.false_eq_true,↓reduceIte,iff_false,iff_true] at delta ⊢
  · linarith
  · linarith [mul_nonneg (show 0 ≤ t by linarith) (Nat.cast_nonneg (α := ℝ) k)]

-- Closure of the successful assignments survives both branch operations.
-- A quantified variable is represented by the last argument of R.
def closed {ι α : Type} (op : (ι → Bool) → Bool) (R : (α → Bool) → Prop) :=
  ∀ x : ι → α → Bool, (∀ i, R (x i)) → R (fun a => op (fun i => x i a))

theorem eliminate {ι α : Type} (op : (ι → Bool) → Bool)
    (idem : ∀ b, op (fun _ => b) = b) (R : (α → Bool) → Bool → Prop)
    (step : ∀ (x : ι → α → Bool) (y : ι → Bool), (∀ i, R (x i) (y i)) →
      R (fun a => op (fun i => x i a)) (op y)) :
    closed op (fun x => ∃ b, R x b) ∧ closed op (fun x => ∀ b, R x b) := by
  constructor
  · intro x hx
    choose y hy using hx
    exact ⟨_,step x y hy⟩
  · intro x hx b
    simpa only [idem] using step x (fun _ => b) (fun i => hx i b)

end ThreeBody.EncounterBlock

module

public import ThreeBody.EncounterSignal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! TB-200. Transient gain at a regular bit boundary. Words below
specify the cut; the polynomial index calculation is on paper. -/
@[expose] public noncomputable section
namespace ThreeBody.EncounterPrefix
open EncounterWord

def nest (z : Formula) : ℕ → Formula
  | 0 => z
  | k+1 => .and (.lit true) (nest z k)

-- In C(X,Y), the written suffix after the final Y of B(Y).
-- Its bits run first, before that positive occurrence of Y.
def lead (x y : Expr) : Expr :=
  let l := Expr.bit true
  let a := Expr.seq (.inv l) (.seq (.inv (copies x 8)) (.seq (copies l 3) (copies x 3)))
  let b := Expr.seq (.inv (copies l 2)) (.seq (.inv (copies y 3)) (.seq (copies l 6) y))
  Expr.seq (.inv (copies l 2)) (.seq (.inv a) (.seq (copies l 4) (.inv b)))

def entry (b : Bool) : Mat :=
  if b then ⟨2/3,1/2,4/9,11/6⟩ else ⟨1,0,2/3,1⟩

private theorem split (x y : Expr) :
    ∃ tail, bits (conj x y) false = bits (lead x y) false ++ bits y false ++ tail := by
  simp only [conj,lead,bits,List.append_assoc]
  exact ⟨_,rfl⟩

private theorem semantic (σ : Env) (x : Formula) :
    value (compile σ x) = EncounterWord.code (truth σ x) := by
  simpa only [expanded,Bool.false_eq_true,↓reduceIte] using correct σ x

set_option maxHeartbeats 600000 in
private theorem step (σ : Env) (x y : Formula) (hy : truth σ y = false) :
    run (bits (lead (compile σ x) (compile σ y)) false) = entry (truth σ x) := by
  rw [expanded]
  simp only [Bool.false_eq_true,↓reduceIte,lead,value,copies,semantic,hy]
  cases truth σ x <;> decide +kernel

theorem zero (σ : Env) (z : Formula) (hz : truth σ z = false) (k : ℕ) :
    truth σ (nest z k) = false := by
  induction k with
  | zero => exact hz
  | succ k ih => simp [nest,truth,ih]

def descent (σ : Env) (z : Formula) : ℕ → List Bool
  | 0 => []
  | k+1 => bits (lead (.bit false) (compile σ (nest z k))) false ++ descent σ z k

def growth (v : Bool) : ℕ → Mat
  | 0 => entry v
  | k+1 => mul (entry true) (growth v k)

private theorem assoc (u v w : Mat) : mul (mul u v) w = mul u (mul v w) := by
  simp only [mul,Mat.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring⟩

private theorem descend (σ : Env) (z : Formula) (hz : truth σ z = false) (k : ℕ) :
    (∃ tail, bits (compile σ (nest z k)) false =
      descent σ z k ++ bits (compile σ z) false ++ tail) ∧
    ∀ v, mul (run (descent σ z k)) (entry v) = growth v k := by
  induction k with
  | zero =>
    refine ⟨⟨[],by simp [nest,descent]⟩,fun v => ?_⟩
    simp [descent,run,mul,one,growth]
  | succ k ih =>
    obtain ⟨t,eq⟩ := split (.bit false) (compile σ (nest z k))
    obtain ⟨s,inside⟩ := ih.1
    refine ⟨⟨s ++ t,?_⟩,fun v => ?_⟩
    · change bits (conj (.bit false) (compile σ (nest z k))) false = _
      rw [eq,inside]
      simp only [descent,List.append_assoc]
    · have h := step σ (.lit true) (nest z k) (zero σ z hz k)
      change run (bits (lead (.bit false) _) false) = entry true at h
      rw [descent,concat,h,ih.2]
      -- The same entry occurs at every level.
      have shift (m : ℕ) : mul (growth true m) (entry v) = growth v (m+1) := by
        induction m with
        | zero => rfl
        | succ m hm => rw [growth,assoc,hm]; rfl
      exact shift k

def cut (σ : Env) (f x z : Formula) (k : ℕ) :=
  bits (.inv (conj (compile σ f) (compile σ (.and x (nest z k))))) false ++
    bits (lead (compile σ x) (compile σ (nest z k))) false ++ descent σ z k

theorem inside (σ : Env) (f x z : Formula) (k : ℕ)
    (hf : truth σ f = false) (hz : truth σ z = false) :
    let φ := Formula.or f (.and x (nest z k))
    (∃ tail, bits (compile σ φ) false =
      cut σ f x z k ++ bits (compile σ z) false ++ tail) ∧
    run (cut σ f x z k) = growth (truth σ x) k ∧
    run (bits (compile σ φ) false) = one := by
  have reset := semantic σ (.and f (.and x (nest z k)))
  simp only [compile,truth,hf,Bool.false_and] at reset
  obtain ⟨t,eq⟩ := split (compile σ x) (compile σ (nest z k))
  obtain ⟨⟨s,inside⟩,product⟩ := descend σ z hz k
  refine ⟨⟨s ++ t ++ bits (compile σ f) false,?_⟩,?_,?_⟩
  · simp only [compile,disj,bits,cut,eq,inside,List.append_assoc]
  · have start : run (bits (.inv (conj (compile σ f)
        (compile σ (.and x (nest z k))))) false) = one := by
      simp only [expanded,Bool.false_eq_true,↓reduceIte,value,compile]
      rw [reset]
      decide
    rw [cut,concat,concat,start,step σ x _ (zero σ z hz k)]
    simpa [mul,one] using product (truth σ x)
  · rw [correct]
    simp [truth,hf,zero σ z hz,EncounterWord.code]

def axes (t : ℝ) (m : Mat) : ℝ × ℝ :=
  (m.b-t*m.a,m.d-t*m.c)

-- Exact left eigencoordinates, including the decaying one.
theorem modes (t : ℝ) (v : Bool) (k : ℕ) :
    let r := axes t (growth v k)
    let q := axes t (entry v)
    r.1+3*r.2 = 2^k*(q.1+3*q.2) ∧
    8*r.1-3*r.2 = (1/2)^k*(8*q.1-3*q.2) := by
  induction k with
  | zero => simp [growth]
  | succ k ih =>
    dsimp only [axes] at ih ⊢
    rw [growth]
    simp only [mul,entry,↓reduceIte,pow_succ] at *
    push_cast
    constructor <;> linarith [ih.1,ih.2]

-- 27 times the difference in shear-basis coordinates. The two
-- coefficients have opposite signs in the growing mode.
theorem contrast (t : ℝ) (v : Bool) (k : ℕ) :
    let r := axes t (growth v k)
    27*(r.1-r.2) = 2^k*(if v then 10*(t-3) else 15*(t-1)) -
      (1/2)^k*(if v then 16*t+6 else 24*t+12) := by
  obtain ⟨a,b⟩ := modes t v k
  cases v <;> simp only [entry,Bool.false_eq_true,↓reduceIte,axes] at a b ⊢ <;>
    push_cast at a b <;> linarith

-- A translation changes neither coordinate difference. Each of the
-- two alternating reciprocal updates adds its signed reciprocal.
theorem telescope (c u : ℕ → ℝ) (d : ℝ) (n : ℕ)
    (step : ∀ j < n, |c (j+1)-c j-1/u j| ≤ d) :
    |c n-c 0-∑ j ∈ Finset.range n, 1/u j| ≤ n*d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ]
    obtain ⟨l,r⟩ := abs_le.mp (ih (fun j h => step j (Nat.lt_succ_of_lt h)))
    obtain ⟨a,b⟩ := abs_le.mp (step n (Nat.lt_succ_self n))
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem offset {t : ℝ} (low : 1 < t) (high : t < 11/10) :
    0 ≤ 9*(t-1)/(t+3) ∧ 9*(t-1)/(t+3) ≤ 1/4 := by
  have pos : 0 < t+3 := by linarith
  rw [le_div_iff₀ pos,div_le_iff₀ pos]
  constructor <;> linarith

-- In fine units the common offset is between zero and 1/4.
theorem decideBits (v : Bool) {e B D s : ℝ} (he : 0 < e)
    (shift : 0 ≤ s ∧ s ≤ 1/4)
    (model : |D-B-(s-(if v then 3 else 0))*e| ≤ e/16) :
    |B-3/2*e-D| ≤ 2*e ∧
    ∀ z : ℝ, |z-D| ≤ e → (z < B-3/2*e ↔ v = true) := by
  have lo := mul_nonneg shift.1 he.le
  have hi := mul_le_mul_of_nonneg_right shift.2 he.le
  cases v <;> simp only [Bool.false_eq_true,↓reduceIte] at model ⊢
  · obtain ⟨l,h⟩ := abs_le.mp model
    refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,fun z hz => ?_⟩
    exact ⟨fun _ => by linarith [(abs_le.mp hz).1],False.elim⟩
  · obtain ⟨l,h⟩ := abs_le.mp model
    refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,fun z hz => ?_⟩
    exact ⟨fun _ => trivial,fun _ => by linarith [(abs_le.mp hz).2]⟩

end ThreeBody.EncounterPrefix

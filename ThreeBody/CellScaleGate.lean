module
public import ThreeBody.CellScaleBox
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-156. A finite first-passing scan. The analytic input bounds
coefficients *after* collecting equal keys in each residual. -/
@[expose] public section
namespace ThreeBody.BoxCheck.Build
open BlockArc BlockLearn BlockTrain BlockColumns PredictionTarget

def scanAt (q : BoxCheck.Cell) (H : ℚ) : ℕ → ℕ → Option Certificate
  | 0,_ => none
  | fuel+1,i =>
    let c := trial q i
    if checkAt q c H then some c else scanAt q H fuel (i+1)

def construct (q : BoxCheck.Cell) (b : ℕ) := scanAt q (window b q.B) (limit q) 0

variable {q : BoxCheck.Cell} {H : ℚ} {b j n : ℕ}

theorem first (pass : checkAt q (trial q j) H = true)
    (fuel i : ℕ) (lo : i ≤ j) (hi : j < i+fuel) :
    ∃ r ≤ j, scanAt q H fuel i = some (trial q r) ∧
      (∀ u, i ≤ u → u < r → checkAt q (trial q u) H = false) ∧
      checkAt q (trial q r) H = true := by
  induction fuel generalizing i with
  | zero => omega
  | succ fuel ih =>
    rw [scanAt]
    cases h : checkAt q (trial q i) H with
    | true => exact ⟨i,lo,by simp,fun u hu lt => by omega,h⟩
    | false =>
      have lt : i < j := lt_of_le_of_ne lo (by rintro rfl; simp [pass] at h)
      obtain ⟨r,hr,out,fail,ok⟩ := ih (i+1) lt (by omega)
      refine ⟨r,hr,by simpa [h] using out,?_,ok⟩
      intro u hu before
      rcases hu.eq_or_lt with rfl|less
      · exact h
      · exact fail u less before

/-- A common envelope for the key/energy loss and for a coefficient
after cancellation. `e` is 8 for the quadratic defect, 0 for the
kernel and 40 for the backward and diagonal errors. -/
def Collected (f : Family n) (C R : ℝ) (e : ℕ) :=
  ∀ k ∈ keys f, let P := collect k f
    Real.sqrt (8^n) * (Poly.keys P).card * (keys f).card ≤ C ∧
    ∀ i < 2^n, ∀ j ≤ i, ∀ l < 2^n, ∀ a ∈ Poly.keys P,
      |coef a (word n i j l) P| ≤ C / R^e

theorem Collected.test {f : Family n} {C R : ℝ} {e : ℕ} {u : ℚ}
    (h : Collected f C R e) (pos : 0 ≤ C) (big : 1 ≤ R) (fit : C*C ≤ R/42)
    (hu : 0 ≤ u) (le : R/42/R^e ≤ (u:ℝ)) : bounded f u = true := by
  refine paid_bound hu fun k hk => ?_
  obtain ⟨size,bd⟩ := h k hk
  intro i hi j hj l hl a ha
  have nonempty : 0 < ((keys f).card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨k,hk⟩
  have hr : 0 < R := by linarith
  rw [le_div_iff₀ nonempty,mul_right_comm]
  apply (mul_le_mul size (bd i hi j hj l hl a ha) (abs_nonneg _) pos).trans
  rw [← mul_div_assoc]
  exact (div_le_div_of_nonneg_right fit (by positivity)).trans le

def Estimates (q : BoxCheck.Cell) (j : ℕ) :=
  let c := trial q j
  let R := (2:ℝ)^order q
  (∀ i l, i ≠ l → c.floor^2 ≤ lower (gap (n := c.n) q i l)) ∧
  (∀ rev, start q c rev) ∧
  ∃ C : ℝ, 0 ≤ C ∧ C*C ≤ R/42 ∧ ∀ rev,
    let f := c.data rev
    (∀ l, Collected (f.defect (masses q.μ) (direction rev) (2^c.d) c.r l) C R 8) ∧
    (∀ l u, Collected (pairs (f.K l u)) C R 0) ∧
    (∀ l u, Collected (f.backward (2^c.d) l u) C R 40) ∧
    (∀ l u, Collected (f.identityError l u) C R 40)

/-- Paper boundary. The onset precedes the precision and all cells.
The trial is specified by its training data, not by passing a test. -/
def Transfer : Prop :=
  ∀ μ : ℚ, 0 < μ → ∀ b : ℕ, ∀ᶠ B : ℕ in Filter.atTop, ∀ y p j,
    Common ⟨μ,y,B,p⟩ b j → Estimates ⟨μ,y,B,p⟩ j

private theorem gates {c : Setup} {C : ℝ} {R : ℚ} (pos : 0 ≤ C) (big : 1 ≤ R)
    (twice : (2:ℝ) ≤ R) (fit : C*C ≤ (R:ℝ)/42) (rev : Bool)
    (data : Key → BlockCheck.Query) (L : ℕ)
    (h : let f := combine L (fun i => c.arrays (data i))
         (∀ l, Collected (f.defect (masses q.μ) (direction rev) (2^c.depth) (1/R^4) l) C R 8) ∧
         (∀ l u, Collected (pairs (f.K l u)) C R 0) ∧
         (∀ l u, Collected (f.backward (2^c.depth) l u) C R 40) ∧
         (∀ l u, Collected (f.identityError l u) C R 40)) :
    (combine L (fun i => c.arrays (data i))).passes (masses q.μ) (direction rev)
      (2^c.depth) (1/R^4) R (1/(16*R)) (1/(16*R^6)) := by
  obtain ⟨y,k⟩ := joined_combine c data L
  have r : (1:ℝ) ≤ R := by exact_mod_cast big
  have rp : 0 < R := zero_lt_one.trans_le big
  have hr : (0:ℝ) < R := zero_lt_one.trans_le r
  refine ⟨y,k,fun l => (h.1 l).test pos r fit (by positivity) ?_,
    fun l u => (h.2.1 l u).test pos r fit (by positivity) ?_,
    fun l u => (h.2.2.1 l u).test pos r fit (by positivity) ?_,
    fun l u => (h.2.2.2 l u).test pos r fit (by positivity) ?_⟩
  · push_cast
    field_simp
    linarith
  · push_cast
    rw [pow_zero,div_one]
    linarith
  · push_cast
    have slack : (8:ℝ) ≤ (R:ℝ)^38 :=
      (by norm_num : (8:ℝ) ≤ 2^38).trans (pow_le_pow_left₀ (by norm_num) twice _)
    field_simp
    linarith
  · push_cast
    field_simp
    linarith [one_le_pow₀ r (n := 39)]

theorem accepted (mass : 0 < q.μ) (common : Common q b j) (est : Estimates q j) :
    checkAt q (trial q j) (window b q.B) = true := by
  apply decide_eq_true
  unfold Common at common
  unfold Estimates at est
  unfold trial at est ⊢
  cases eq : Search.decode j with
  | mk c s =>
    rw [eq] at common est
    obtain ⟨_,n,_,_,_,_⟩ := common
    obtain ⟨gap,init,C,pos,fit,test⟩ := est
    let R := (2:ℚ)^order q
    have large : q.B+q.p+16 ≤ order q := Nat.le_pow (by decide)
    have big : 1 ≤ R := one_le_pow₀ (by norm_num)
    have length : window b q.B * 2^c.depth ≤ (2:ℚ)^c.n := by
      rw [n,pow_add,window,mul_comm]
    have price : 1/R^4 ≤ 1/(10*2^q.p) := by
      apply one_div_le_one_div_of_le (by positivity)
      calc
        _ ≤ (2:ℚ)^(q.p+4) := by rw [pow_add,mul_comm 10]; gcongr; norm_num
        _ ≤ R := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ _ := le_self_pow₀ big (by decide)
    have hr : 0 < R := zero_lt_one.trans_le big
    refine ⟨mass,by change 0 < 1/(2:ℚ)^s; positivity,gap,length,
      show 0 < 1/R^4 by positivity,price,show 0 ≤ 1/(16*R^6) by positivity,hr.le,
      show 0 ≤ 1/(16*R) by positivity,show 0 ≤ 1/(16*R^6) by positivity,
      strict big (pow_le_pow_right₀ (by norm_num) (by omega)),fun rev => ⟨init rev,?_⟩⟩
    have twice : (2:ℝ) ≤ R := by
      simp only [R,Rat.cast_pow,Rat.cast_ofNat]
      exact le_self_pow₀ (by norm_num) (by omega)
    exact gates (q := q) (c := c) pos big twice (by simpa only [R,Rat.cast_pow,Rat.cast_ofNat]
      using fit) rev (nodeQuery q rev (order q)) (order q)
        (by simpa only [R,Rat.cast_pow,Rat.cast_ofNat] using test rev)

end ThreeBody.BoxCheck.Build

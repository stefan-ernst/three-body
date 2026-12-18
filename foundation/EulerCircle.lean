module

public import EulerSwitch
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-122. R20 in the exact unit-circle coordinate of the clockwise
Euler launch. The certificate contains only pairs of rationals. -/
@[expose] public section
namespace ThreeBody.Foundation.EulerCircle
open Local Local.BlockArc Local.BlockCheck Local.BlockLearn Local.BlockLearn.Binary

def blocks (n p : ℕ) := 2*n.size + p + 6
def depth (n p : ℕ) := 4*blocks n p
def digits (n p : ℕ) := 7*blocks n p + p + 6
def angle (n p : ℕ) : ℚ := -(n:ℚ) / 2^depth n p

abbrev Row := ℚ × ℚ
abbrev Table (n p : ℕ) := Fin (depth n p + 1) → Row
def wire (n p : ℕ) : Wire (Table n p) := (Wire.rat.pair Wire.rat).table _

def square (d : ℕ) (a : Row) : Row :=
  (chop d (a.1^2-a.2^2), chop d (2*a.1*a.2))

def row (n p : ℕ) : ℕ → Row
  | 0 => (1, angle n p)
  | j+1 => square (digits n p) (row n p j)

def build (n p : ℕ) : Table n p := fun j => row n p j

def check (n p : ℕ) (c : Table n p) : Bool :=
  decide (c 0 = (1, angle n p) ∧
    ∀ j : Fin (depth n p), c j.succ = square (digits n p) (c j.castSucc))

def decode (a : Row) : Answer :=
  physical ![![-a.1,-a.2,0],![0,0,0],![a.1,a.2,0]]
    ![![-a.2,a.1,0],![0,0,0],![a.2,-a.1,0]]

def answer {n p : ℕ} (c : Table n p) := decode (c (Fin.last _))

theorem accepted (n p : ℕ) : check n p (build n p) = true :=
  decide_eq_true ⟨rfl,fun _ => rfl⟩

variable {n p : ℕ} {c : Table n p}

theorem checked (a : check n p c = true) : c = build n p := by
  obtain ⟨base,step⟩ := of_decide_eq_true a
  funext j
  induction j using Fin.induction with
  | zero => exact base
  | succ j ih => rw [step,ih]; rfl

noncomputable section
open Complex

def value (a : Row) : ℂ := ⟨a.1,a.2⟩
def phase (t : ℝ) := exp (t * I)
def radius (n p j : ℕ) := 4 * 3^j * ulp (digits n p)

theorem small_angle (n p : ℕ) :
    |(angle n p : ℝ)| ≤ 1 ∧ (angle n p : ℝ)^2 ≤ ulp (digits n p) := by
  have sz : (n:ℝ) ≤ 2^n.size := by exact_mod_cast (Nat.lt_size_self n).le
  have bd : (n:ℝ)^2 * 2^digits n p ≤ (2^depth n p : ℝ)^2 := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) sz 2)
      (by positivity : (0:ℝ) ≤ 2^digits n p)).trans_eq ?_
    rw [← pow_mul,← pow_mul,← pow_add]
    congr 1
    unfold digits depth blocks
    omega
  simp only [angle,Rat.cast_div,Rat.cast_neg,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat,
    abs_div,abs_neg,Nat.abs_cast,abs_of_pos (by positivity : (0:ℝ) < 2^depth n p),
    div_pow,neg_sq,ulp]
  constructor
  · exact (div_le_one (by positivity)).mpr (sz.trans (pow_le_pow_right₀ (by norm_num)
      (by unfold depth blocks; omega)))
  · rwa [div_le_div_iff₀ (by positivity) (by positivity),one_mul]

theorem budget (h : j ≤ depth n p) : radius n p j ≤ 1/(10*2^p) := by
  have le : (3:ℝ)^j ≤ 2^(7*blocks n p) := by
    refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) h).trans ?_
    rw [depth,pow_mul,pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [radius,ulp,digits,pow_add,pow_add]
  field_simp
  linarith [show (0:ℝ) < 2^(7*blocks n p) by positivity]

theorem defect (a : Row) (d : ℕ) : ‖value a ^ 2 - value (square d a)‖ ≤ 2 * ulp d := by
  apply (norm_le_abs_re_add_abs_im _).trans
  rw [two_mul]
  apply add_le_add
  · have e := chop_error d (a.1^2-a.2^2)
    rw [abs_sub_comm] at e
    simpa [value,square,pow_two] using e
  · have e := chop_error d (2*a.1*a.2)
    rw [abs_sub_comm] at e
    simpa [value,square,pow_two,two_mul,add_mul,mul_comm] using e

/-- The state variable is exactly a unit phase, not an arbitrary
nearby physical state. The multiplier is allowed to be off the circle. -/
def link (n p j : ℕ) (x y : ℂ) :=
  ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖y - value (row n p j)*x‖ ≤ radius n p j

theorem linear_error (n p : ℕ) (x : ℂ) (hx : ‖x‖ = 1) :
    ‖phase (angle n p)*x - value (row n p 0)*x‖ ≤ ulp (digits n p) := by
  rw [← sub_mul,norm_mul,hx,mul_one]
  let t : ℝ := angle n p
  have eq : value (row n p 0) = 1 + (t:ℂ)*I := by
    apply Complex.ext <;> simp [value,row,t]
  have ht : ‖(t:ℂ)*I‖ = |t| := by simp
  rw [eq,phase,← sub_sub]
  have b := norm_exp_sub_one_sub_id_le (ht.le.trans (small_angle n p).1)
  rw [ht,sq_abs] at b
  exact b.trans (small_angle n p).2

/-- Spare room for a short-step enclosure, with the exact equations
imposed on both ends. No corresponding off-leaf ball is required. -/
theorem first {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (near : ‖y - phase (angle n p)*x‖ ≤ 3*ulp (digits n p)) :
    link n p 0 x y := by
  refine ⟨hx,hy,?_⟩
  apply (EndpointRelation.join (F := id) (P := fun w => phase (angle n p)*w)
    (Q := fun w => value (row n p 0)*w) (w := y) (y := x) (x := x)
    near (linear_error n p x hx)).trans_eq
  rw [radius,pow_zero]
  ring

theorem double {x y z : ℂ} (a : link n p j x y) (b : link n p j y z)
    (bound : ‖value (row n p j)‖ ≤ 3/2) : link n p (j+1) x z := by
  let u := value (row n p j)
  let v := value (row n p (j+1))
  let r := radius n p j
  have fit : ‖u*y - v*x‖ ≤ 2*r := by
    rw [show u*y-v*x = u*(y-u*x)+(u^2-v)*x by ring]
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_mul,a.1,mul_one]
    have e : ‖u^2-v‖ ≤ 2*ulp (digits n p) := defect _ _
    have t : 4*ulp (digits n p) ≤ r := by
      unfold r radius
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num)
        (one_le_pow₀ (by norm_num))) (ulp_pos _).le
    have h : ‖u‖ * ‖y-u*x‖ ≤ 3/2*r :=
      mul_le_mul bound a.2.2 (norm_nonneg _) (by norm_num)
    linarith
  refine ⟨a.1,b.2.1,?_⟩
  apply (EndpointRelation.join (F := id) (P := fun w => u*w) (Q := fun w => v*w)
    (w := z) (y := y) (x := x) b.2.2 fit).trans_eq
  unfold r radius
  rw [pow_succ]
  ring

def shift (n p j : ℕ) := phase (2^j * (angle n p : ℝ))

theorem unit_shift (n p j : ℕ) : ‖shift n p j‖ = 1 := norm_exp_ofReal_mul_I _

theorem gain (h : j ≤ depth n p) (hit : link n p j 1 (shift n p j * 1)) :
    ‖value (row n p j)‖ ≤ 3/2 := by
  have err := hit.2.2.trans (budget h)
  rw [mul_one,mul_one,norm_sub_rev] at err
  have le : 1/(10*2^p : ℝ) ≤ 1/2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := p)]
  exact (norm_le_norm_sub_add _ (shift n p j)).trans (by linarith [unit_shift n p j])

/-- The same row works at every point of the exact leaf. Neither the
phase of an intermediate point nor a multiplier bound is supplied. -/
theorem covers (h : j ≤ depth n p) (x : ℂ) (hx : ‖x‖ = 1) :
    link n p j x (shift n p j * x) := by
  induction j generalizing x with
  | zero =>
    simp only [shift,pow_zero,one_mul]
    exact first hx (by rw [norm_mul,hx,phase,norm_exp_ofReal_mul_I,one_mul])
      (by rw [sub_self,norm_zero]; exact mul_nonneg (by norm_num) (ulp_pos _).le)
  | succ j ih =>
    have prev := ih (Nat.le_of_succ_le h)
    have a := prev x hx
    have b := prev _ a.2.1
    have eq : shift n p (j+1) = shift n p j * shift n p j := by
      unfold shift phase
      rw [← exp_add,pow_succ]
      push_cast
      ring_nf
    rw [eq,mul_assoc]
    exact double a b (gain (Nat.le_of_succ_le h) (prev 1 norm_one))

theorem closes (h : j < depth n p) {x y z : ℂ} (a : link n p j x y) (b : link n p j y z) :
    link n p (j+1) x z :=
  double a b (gain h.le (covers h.le 1 norm_one))

theorem endpoint (a : check n p c = true) :
    ‖phase (-(n:ℝ)) - value (c (Fin.last _))‖ ≤ 1/(10*2^p) := by
  rw [checked a]
  have e := (covers (le_refl (depth n p)) 1 norm_one).2.2.trans (budget le_rfl)
  rw [mul_one,mul_one,shift,angle] at e
  push_cast at e
  rwa [mul_div_cancel₀ _ (by positivity)] at e

theorem heights (i : Fin (depth n p + 1)) :
    Bits (1+digits n p) (build n p i).1 ∧ Bits (1+digits n p) (build n p i).2 := by
  have le := Nat.le_of_lt_succ i.isLt
  have bound := gain le (covers le 1 norm_one)
  obtain ⟨j,hj⟩ := i
  cases j with
  | zero =>
    have nb : Bits n.size (n:ℚ) := Bits.nat (Nat.lt_size_self n).le
    exact ⟨Bits.one _,(nb.neg.div (Bits.two (depth n p))).mono (by
      unfold depth digits blocks; omega)⟩
  | succ j =>
    let u := row n p (j+1)
    have mag : ‖value u‖ ≤ 3/2 := bound
    have small {x : ℚ} (hx : |(x:ℝ)| ≤ ‖value u‖) (d : x.den ∣ 2^digits n p) :
        Bits (1+digits n p) x := by
      apply Grid.bits (d := 2^digits n p) _ (by positivity) le_rfl
      refine ⟨d,?_⟩
      apply (Rat.cast_le (K := ℝ)).mp
      push_cast
      linarith
    exact ⟨small (abs_re_le_norm (value u)) (Grid.chop_den ..),
      small (abs_im_le_norm (value u)) (Grid.chop_den ..)⟩

theorem length_bound (n p : ℕ) :
    (wire n p).len (build n p) ≤ (depth n p + 1) * (2*(4*(1+digits n p)+7)) := by
  apply Wire.tab_bound
  intro i
  rw [Wire.pair_len,two_mul]
  exact Nat.add_le_add (Wire.rat_bound (heights i).1) (Wire.rat_bound (heights i).2)

open EulerTail EulerTail.Precision Space.Newton Space.Tidal.Scattering

theorem coordinates (t : ℝ) (a : Row) (i : Physical) :
    |physical (unpack (orbit t)) (unpack (Precision.spin t)) i - (decode a i : ℝ)| ≤
      ‖phase (-t) - value a‖ := by
  have x := abs_re_le_norm (phase (-t) - value a)
  have y := abs_im_le_norm (phase (-t) - value a)
  simp only [sub_re,sub_im,value,phase,exp_ofReal_mul_I_re,exp_ofReal_mul_I_im] at x y ⊢
  rcases i with (⟨i,k⟩|⟨i,k⟩) <;> fin_cases i <;> fin_cases k <;>
    simp [decode,physical,unpack,orbit,Precision.spin,base,EulerTail.line,e,f,turn,side,A,B,
      neg_add_eq_sub,abs_sub_comm] <;>
    first | simpa [abs_sub_comm] using x | simpa [abs_sub_comm,add_comm] using y

/-- No orbit or leaf hypothesis. The same fixed input as in
`required_order`, with arbitrary requested precision. -/
theorem sound (a : check n p c = true) :
    Correct (circle n).input n p (fun i => (answer c i : ℝ)) := by
  obtain ⟨arc,uniq,_⟩ := direct n
  refine ⟨_,_,arc,fun y w h t ht => uniq y w h t (by
    rwa [Set.uIcc_of_le (Nat.cast_nonneg _)] at ht),?_⟩
  apply BlockArc.readout (y := graph (unpack (orbit n)) (unpack (Precision.spin n)))
    (r := 1/(10*2^p)) (by rw [sub_self,norm_zero]; positivity) le_rfl
  exact fun i => (coordinates n _ i).trans (endpoint a)

end
end ThreeBody.Foundation.EulerCircle

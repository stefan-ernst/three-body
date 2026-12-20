module

public import ThreeBody.ImplicitGate
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-155. The radial section for a pair of equal outer masses.
`l` denotes squared frequency, `h` the vertical metric factor.
Use only finite-order nonresonance, not irrationality. -/
@[expose] public noncomputable section
namespace ThreeBody.PlanetaryReturn
open Filter Topology

section Algebra
variable {K : Type*} [Field K]

def vertical (l h : K) := 9*(h*(4*l-1) + l*(8*l-3))
def cross (l : K) := 3*(7*l-1)/(2*(4*l-1))
def square (l h : K) := vertical l h / (16*l*(4*l-1))

/-- Numerators of the generators, with denominators `6d` and `64ld`
where `d = 4l-1`. The mass parameters are constant for both brackets. -/
def cubic (l x p z w : K) :=
  (4*l-1)*(6*x^2*p+4*p^3) + 9*l*(2*l-1)*p*z^2 + 18*l*(x*z*w+p*w^2)

def quartic (l h x p z w : K) :=
  24*l*(4*l-1)*(x*p^3-x^3*p) +
  (24*h*l*(4*l-1)+72*l^2*(2*l-1)-l*vertical l h)*z^3*w +
  vertical l h*z*w^3 +
  8*l*((6*l-21*l^2)*x*p*z^2+15*l*x*p*w^2-3*x^2*z*w+(6*l-3)*p^2*z*w)

private theorem numeral (D : Derivation ℤ K K) (n : ℕ) [n.AtLeastTwo] :
    D (no_index (OfNat.ofNat n)) = 0 := D.map_natCast n

variable [CharZero K]

theorem third (D : Derivation ℤ K K) (l x p z w : K)
    (d : 4*l-1 ≠ 0) (dl : D l = 0)
    (dx : D x = p) (dp : D p = -x) (dz : D z = w) (dw : D w = -l*z) :
    D (cubic l x p z w) / (6*(4*l-1)) = -x^3 - 3*l*x*z^2/2 := by
  simp only [cubic,map_add,map_sub,Derivation.leibniz,Derivation.leibniz_pow,
    numeral,Derivation.map_one_eq_zero,smul_eq_mul,nsmul_eq_mul,dl,dx,dp,dz,dw]
  field_simp
  ring

theorem fourth (D B : Derivation ℤ K K) (l h x p z w : K)
    (pos : l ≠ 0) (d : 4*l-1 ≠ 0) (dl : D l = 0) (dh : D h = 0) (bl : B l = 0)
    (dx : D x = p) (dp : D p = -x) (dz : D z = w) (dw : D w = -l*z)
    (bx : B x = 0) (bp : B p = -3*x^2-3*l*z^2/2) (bz : B z = 0) (bw : B w = -3*l*x*z) :
    3*x^4/2 + 3*l*x^2*z^2 - 3*l*h*z^4/8 +
      B (cubic l x p z w)/(12*(4*l-1)) - D (quartic l h x p z w)/(64*l*(4*l-1)) =
      (let X := (x^2+p^2)/2; let Y := (l*z^2+w^2)/2;
       -(3*X^2/2 + cross l*X*Y + square l h*Y^2)) := by
  simp only [cubic,quartic,cross,square,vertical,map_add,map_sub,Derivation.leibniz,
    Derivation.leibniz_pow,numeral,Derivation.map_one_eq_zero,smul_eq_mul,nsmul_eq_mul,
    dl,dh,bl,dx,dp,dz,dw,bx,bp,bz,bw,mul_zero,zero_add,add_zero,sub_zero]
  have d' : l*4-1 ≠ 0 := by rwa [mul_comm]
  field_simp
  ring

end Algebra

def freqSq (μ : ℝ) := (4+8*μ)/(4+μ)
def slope (μ : ℝ) := 2*cross (freqSq μ) - 2*square (freqSq μ) (1+2*μ) - 3

theorem interval {μ : ℝ} (hm : 0 < μ) (small : μ < 1/3) :
    1 < freqSq μ ∧ freqSq μ < (5/4)^2 := by
  unfold freqSq
  rw [lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> linarith

theorem twist {μ : ℝ} (hm : 0 < μ) :
    slope μ = -(279*μ*(4+μ))/(32*(12+31*μ)) ∧ slope μ < 0 := by
  suffices h : slope μ = -(279*μ*(4+μ))/(32*(12+31*μ)) from
    ⟨h,by rw [h,neg_div]; exact neg_neg_of_pos (by positivity)⟩
  have d : 4*freqSq μ-1 = (12+31*μ)/(4+μ) := by
    unfold freqSq
    field_simp
    ring
  unfold slope cross square vertical
  rw [d]
  unfold freqSq
  field_simp
  ring

theorem reference : freqSq 10 = 6 ∧ slope 10 = -1395/368 := by
  norm_num [freqSq,(twist (by norm_num : (0:ℝ) < 10)).1]

/-- In the two regular Frobenius solutions as basis the opposite
residues and opposite Wronskian signs give the same off-diagonal.
Here `W ≥ 2a` and the two infinitesimal shears are analytic inputs. -/
theorem shears {μ e a W : ℝ} (hm : 0 < μ) (he : 0 < e) (lt : e < 1)
    (ha : 0 < a) (hw : 2*a ≤ W)
    (S : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ))
    (bracket : ∀ X ∈ S, ∀ Y ∈ S, X * Y - Y * X ∈ S) :
    let c := -2 * (Real.pi:ℂ) * Complex.I * ↑((freqSq μ-1)/Real.sqrt (1-e^2)) * W
    c ≠ 0 ∧ (!![0,c;0,0] ∈ S → !![0,0;c,0] ∈ S → ∀ x y z : ℂ, !![x,y;z,-x] ∈ S) := by
  intro c
  have gap : 1 < freqSq μ := (lt_div_iff₀ (by positivity : 0 < 4+μ)).mpr (by linarith)
  have res : 0 < (freqSq μ-1)/Real.sqrt (1-e^2) :=
    div_pos (by linarith) (Real.sqrt_pos.mpr (by nlinarith))
  have nz : c ≠ 0 := by
    have : 0 < W := by linarith
    unfold c
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr res.ne')) (Complex.ofReal_ne_zero.mpr this.ne')
  refine ⟨nz,fun up down => ?_⟩
  have u : !![(0:ℂ),1;0,0] ∈ S := by simpa [nz] using S.smul_mem c⁻¹ up
  have v : !![(0:ℂ),0;1,0] ∈ S := by simpa [nz] using S.smul_mem c⁻¹ down
  exact ImplicitGate.loops S bracket 1 1 isUnit_one (by simp)
    (fun x => ⟨x,0,by simp⟩) u v

/-- At zero energy the implicit radial action has derivative `-ω` in
the vertical action. Check the derivative of the actual angle ratio. -/
theorem radial (a b ω : ℝ) (X : ℝ → ℝ) (zero : X 0 = 0) (dx : HasDerivAt X (-ω) 0) :
    HasDerivAt (fun i => 2*Real.pi*ω*((1-a*X i-2*b*(ω*i))/(1-3*X i-a*(ω*i))))
      (2*Real.pi*ω^2*(2*a-2*b-3)) 0 := by
  have id := (hasDerivAt_id' (0:ℝ)).const_mul ω
  have part (u v : ℝ) := ((hasDerivAt_const (0:ℝ) (1:ℝ)).fun_sub (dx.const_mul u)).fun_sub
    (id.const_mul v)
  have h := ((part a (2*b)).fun_div (part 3 a) (by simp [zero])).const_mul (2*Real.pi*ω)
  convert h using 1
  simp only [zero]
  ring

def multiplier (μ : ℝ) :=
  Complex.exp ((Real.sqrt (freqSq μ) : ℂ) * (2 * Real.pi * Complex.I))

theorem orders {μ : ℝ} (hm : 0 < μ) (small : μ < 1/3) (k : ℕ) (hk : k ∈ Finset.Icc 1 4) :
    multiplier μ ^ k ≠ 1 := by
  obtain ⟨lo,hi⟩ := interval hm small
  have w0 := Real.sqrt_nonneg (freqSq μ)
  have sq := Real.sq_sqrt (show 0 ≤ freqSq μ by linarith)
  have w1 : 1 < Real.sqrt (freqSq μ) := by nlinarith
  have w2 : Real.sqrt (freqSq μ) < 5/4 := by nlinarith
  obtain ⟨kl,ku⟩ := Finset.mem_Icc.mp hk
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have ku' : (k:ℝ) ≤ 4 := by exact_mod_cast ku
  unfold multiplier
  rw [← Complex.exp_nat_mul,← mul_assoc,ne_eq,Complex.exp_eq_one_iff]
  rintro ⟨n,eq⟩
  have ne : (2:ℂ)*Real.pi*Complex.I ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have eq' : (k:ℝ)*Real.sqrt (freqSq μ) = n := by
    exact_mod_cast mul_right_cancel₀ ne eq
  have left : (k:ℤ) < n := by exact_mod_cast (show (k:ℝ) < n by nlinarith)
  have right : n < (k:ℤ)+1 := by exact_mod_cast (show (n:ℝ) < k+1 by nlinarith)
  omega

/-- The analytic inputs are limits in the scaled vertical eigenbasis.
Any odd cubic change adds the displayed homological multiplier, zero
for the reciprocal pair. -/
theorem survives {μ : ℝ} (hm : 0 < μ) (small : μ < 1/3)
    {ρ c : ℝ → ℂ} (linear : Tendsto ρ (𝓝[>] 0) (𝓝 (multiplier μ)))
    (cubicLimit : Tendsto (fun ε => c ε / (ε:ℂ)) (𝓝[>] (0:ℝ))
      (𝓝 (Complex.I * multiplier μ * ↑(2*Real.pi*freqSq μ*slope μ)))) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), (∀ k ∈ Finset.Icc (1:ℕ) 4, ρ ε ^ k ≠ 1) ∧
      ∀ u : ℂ, c ε + (ρ ε ^ 2 * (ρ ε)⁻¹ - ρ ε)*u ≠ 0 := by
  have m : multiplier μ ≠ 0 := Complex.exp_ne_zero _
  have l : 0 < freqSq μ := lt_trans zero_lt_one (interval hm small).1
  have nz := mul_ne_zero (mul_ne_zero Complex.I_ne_zero m)
    (Complex.ofReal_ne_zero.mpr (mul_ne_zero (by positivity : 2*Real.pi*freqSq μ ≠ 0)
      (twist hm).2.ne))
  refine Filter.Eventually.and (Finset.eventually_all _ |>.mpr fun k hk =>
    (linear.pow k).eventually_ne (orders hm small k hk)) ?_
  filter_upwards [linear.eventually_ne m,cubicLimit.eventually_ne nz] with ε ne hc
  intro u
  rw [sq,mul_assoc,mul_inv_cancel₀ ne,mul_one,sub_self,zero_mul,add_zero]
  exact fun eq => hc (by simp [eq])

end ThreeBody.PlanetaryReturn

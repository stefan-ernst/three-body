module

public import ThreeBody.HistoryPhase
public import ThreeBody.KickNormal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! TB-233 and TB-232: signed times of upward crossings, and a
three-cycle obstruction to sharing a clock. -/
@[expose] public noncomputable section
namespace ThreeBody.KickReturn
open Filter Topology Set

private def scaled (t : ℤ → ℝ) (i : ℤ) (n : ℕ) := t (2^n*i) / 2^n

private theorem step (t : ℤ → ℝ) (C : ℝ) (zero : t 0 = 0)
    (bound : ∀ i k : ℤ, |t (i+k)+t (i-k)-2*t i| ≤ C) (i : ℤ) (n : ℕ) :
    dist (scaled t i n) (scaled t i (n+1)) ≤ C/2/2^n := by
  have h := bound (2^n*i) (2^n*i)
  rw [sub_self,zero,add_zero,show 2^n*i+2^n*i = (2:ℤ)^(n+1)*i by rw [pow_succ]; ring] at h
  rw [dist_comm, Real.dist_eq, scaled, scaled, pow_succ (2:ℝ),
    show t (2^(n+1)*i) / (2^n*2) - t (2^n*i) / 2^n =
      (t (2^(n+1)*i)-2*t (2^n*i))/2/2^n by field_simp,
    abs_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^n), abs_of_pos (by norm_num : (0:ℝ)<2)]
  gcongr

/-- A single slope, chosen before both the sign and magnitude of the index.
No boundedness, recurrence or monotonicity of the increments is needed. -/
theorem slope (t : ℤ → ℝ) (C : ℝ) (zero : t 0 = 0)
    (bound : ∀ i k : ℤ, |t (i+k)+t (i-k)-2*t i| ≤ C) :
    ∃ r : ℝ, ∀ i : ℤ, |t i-i*r| ≤ C := by
  choose g hg using fun i => cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric_two (step t C zero bound i))
  have jensen (i k : ℤ) : g (i+k)+g (i-k)-2*g i = 0 := by
    have l := (((hg (i+k)).add (hg (i-k))).sub ((hg i).const_mul 2)).abs
    have r : Tendsto (fun n : ℕ => C / (2:ℝ)^n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    apply abs_nonpos_iff.mp
    apply le_of_tendsto_of_tendsto' l r
    intro n
    simp only [scaled,mul_add,mul_sub,← mul_div_assoc,← add_div,← sub_div,abs_div,
      abs_of_pos (by positivity : (0:ℝ) < 2^n)]
    exact div_le_div_of_nonneg_right (bound _ _) (by positivity)
  have gz : g 0 = 0 := tendsto_nhds_unique (hg 0) (by
    unfold scaled
    simp [zero])
  have twice (i : ℤ) : g (i+i) = 2*g i := by
    simpa [gz,sub_eq_zero] using jensen i i
  have add (i j : ℤ) : g (i+j) = g i + g j := by
    have h := jensen (i+j) (i-j)
    rw [show i+j+(i-j) = i+i by omega, show i+j-(i-j) = j+j by omega, twice, twice] at h
    linarith
  let G : ℤ →+ ℝ := ⟨⟨g,gz⟩,add⟩
  refine ⟨G 1, fun i => ?_⟩
  have e : (i:ℝ)*G 1 = g i := by
    change (i:ℝ)*G 1 = G i
    simpa only [zsmul_eq_mul, Int.cast_id, mul_one] using (map_zsmul G i (1:ℤ)).symm
  rw [e]
  simpa [Real.dist_eq,scaled] using
    dist_le_of_le_geometric_two_of_tendsto₀ (step t C zero bound i) (hg i)

theorem discrepancy (t : ℤ → ℝ) (r C : ℝ) (clock : ∀ i : ℤ, |t i-i*r| ≤ C)
    (i k : ℤ) : |t (i+k)+t (i-k)-2*t i| ≤ 4*C := by
  obtain ⟨a,b⟩ := abs_le.mp (clock (i+k))
  obtain ⟨c,d⟩ := abs_le.mp (clock (i-k))
  obtain ⟨e,f⟩ := abs_le.mp (clock i)
  push_cast at a b c d
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Two successive projections of a rotating mode cannot both be small. -/
theorem projections (a b c s : ℝ) (unit : c^2+s^2 = 1) :
    s^2*(a^2+b^2) ≤ 2*(b^2+(c*b-s*a)^2) := by
  have e : 2*(b^2+(c*b-s*a)^2) - s^2*(a^2+b^2) =
      (c*b-s*a+c*b)^2 + s^2*b^2 - (c^2+s^2-1)*(2*b^2) := by ring
  rw [← sub_nonneg, e, unit, sub_self, zero_mul, sub_zero]
  positivity

/-- Leading correction on the physical, rather than normal, section. -/
theorem crossing (a b v : ℝ) : Kick.Z a b 0 v = -(36/23)*b*v := by
  unfold Kick.Z
  ring

/-- Two successive differences of the second component after rotations
are the leading terms of the two physical return durations. -/
theorem delays (a b c s : ℝ) (unit : c^2+s^2 = 1) :
    let a' := c*a+s*b
    let b' := c*b-s*a
    let b'' := c*b'-s*a'
    b''-2*b'+b = 2*(c-1)*b' ∧
    (-s)*(c^2-s^2-c) - (c-1)*(s-2*c*s) = 2*s*(1-c) := by
  dsimp
  constructor
  · linarith only [congrArg (fun x => b*x) unit]
  · linarith only [congrArg (fun x => s*x) unit]

/-- Change of independent variable to the argument of w + i z. -/
theorem vertical (z w D : ℝ) (pos : 0 < w^2+6*z^2*D^3) :
    let speed := (w^2+z^2)/(w^2+6*z^2*D^3)
    w*(speed*w)-z*(speed*(-6*z*D^3)) = w^2+z^2 := by
  dsimp
  calc
    _ = (w^2+z^2)/(w^2+6*z^2*D^3) * (w^2+6*z^2*D^3) := by ring
    _ = _ := div_mul_cancel₀ _ pos.ne'

/-- Reciprocal variation offsets: the exponent is the power of the
reciprocal in the graph constraint, not the power in its rate. -/
theorem graph (R D J L r z N B : ℝ)
    (hR : R*r = 1) (hD : D^2*(r^2+z^2) = 1) (hJ : J*N = 1) (hL : L*B = 1) :
    (B*J*R^2*D^3*J^2*L^2) *
    (L*N*r^2*((r^2+z^2)*D)^3*N^2*B^2) = 1 := by
  calc
    _ = (R*r)^2 * (D^2*(r^2+z^2))^3 * (J*N)^3 * (L*B)^3 := by ring
    _ = 1 := by simp [hR,hD,hJ,hL]

/-- Coefficients of the fixed-energy curve (X/Y, 1/Y), with X=Kx,
Y=Ky. Inputs are the cubic action terms of the paper calculation. -/
theorem bend :
    let L : ℝ := 3/2 - 123/46 + 2259/736
    let B : ℝ := 59577/12167
    let C : ℝ := 3699459/389344
    let D : ℝ := 110357281/12459008
    let u : ℝ := -3 + 123/46
    let v : ℝ := -123/46 + 2*(2259/736)
    let U := -(123/46)*L + 6 - 2*B + C
    let V := -2*(2259/736)*L + B - 2*C + 3*D
    u-v = -1395/368 ∧
    (u-v)*(v^2-V) + v*(U-V-v*(u-v)) = 62046675/24918016 := by
  norm_num

/-- Sum the proposed law with no regularity assumption on the transfer. -/
theorem cycle (τ w F : ℕ → ℝ) (a b : ℝ) (m : ℕ)
    (law : ∀ i < m, τ i = a + b*w i + F (i+1) - F i) (close : F m = F 0) :
    ∑ i ∈ Finset.range m, τ i = m*a + b*∑ i ∈ Finset.range m, w i := by
  have h : ∑ i ∈ Finset.range m, τ i =
      ∑ i ∈ Finset.range m, (a + b*w i + (F (i+1)-F i)) := by
    exact Finset.sum_congr rfl fun i hi => by rw [law i (Finset.mem_range.mp hi)]; ring
  rw [h,Finset.sum_add_distrib, Finset.sum_range_sub,close,sub_self,add_zero,
    Finset.sum_add_distrib,← Finset.mul_sum]
  simp

/-- Uniform concavity defeats every affine fit, even with errors on
the three measured mean durations. -/
theorem no_line (f g : ℝ → ℝ) (x h σ e : ℝ) (hh : 0 ≤ h)
    (first : ∀ y ∈ Icc (x-h) (x+h), HasDerivAt f (g y) y)
    (second : ∀ y ∈ Icc (x-h) (x+h), ∃ d, HasDerivAt g d y ∧ d ≤ -σ)
    (margin : 4*e < σ*h^2) (a b : ℝ)
    (left : |f (x-h)-(a+b*(x-h))| ≤ e) (mid : |f x-(a+b*x)| ≤ e)
    (right : |f (x+h)-(a+b*(x+h))| ≤ e) : False := by
  have s := HistoryPhase.reflected (fun y => -f y) (fun y => -g y) x h σ hh
    (fun y hy => (first y hy).neg) (fun y hy => by
      obtain ⟨d,hd,ds⟩ := second y hy
      exact ⟨-d,hd.neg,by linarith⟩)
  linarith only [s,margin,(abs_le.mp left).1,(abs_le.mp right).1,(abs_le.mp mid).2]

end ThreeBody.KickReturn

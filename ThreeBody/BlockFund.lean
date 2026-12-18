module
public import ThreeBody.BlockThreshold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-70. Discharge all numerical hypotheses in the acceptance
theorem at `u=t⁴`, `g=t²`, `k=4g`. -/
@[expose] public section
noncomputable section
namespace ThreeBody.BlockLearn.Uniform
open BlockArc BlockCheck Form
variable {r t : ℕ} {c : Setup} {F : c.Data} {H : ℝ} {q : Query}

theorem space (ht : 4 ≤ t) : 16*t^2 ≤ t^4 := by
  rw [show t^4 = t^2*t^2 by ring]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht 2)

theorem big (ht : 4 ≤ t) : 32 ≤ S t := by
  have h : 5 ≤ t^2 := le_trans (by decide : 5 ≤ 4^2) (Nat.pow_le_pow_left ht 2)
  exact le_trans (by norm_num : (32:ℝ) ≤ 2^5) (pow_le_pow_right₀ (by norm_num) h)

theorem majorant (a : Range r t c F H) : Limited t H :=
  ⟨a.jets.1,a.jets.2.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_pow (by decide)))⟩

theorem scale (a : Range r t c F H) (prec : q.p+4 ≤ t)
    (date : |q.T| ≤ (2:ℚ)^c.n / 2^c.depth) : c.Scale q (4*t^2) := by
  have hn := a.cells
  have ht : t ≤ t^2 := Nat.le_pow (by decide)
  have := space a.large
  exact ⟨date,by omega,by omega,by rw [a.precision]; have := a.large; omega⟩

theorem bounds (a : Range r t c F H) (h : F.Analytic q)
    (ready : Ready (⟨t,c,F,H,a,0,le_rfl,zero_le_one⟩ : Window r)) : F.Bounds q := by
  have ht := a.large
  have ht2 : t ≤ t^2 := Nat.le_pow (by decide)
  have spare := space ht
  refine ⟨h,⟨?_,a.lipschitz.1,ready.joins.1,a.compact.1,?_,?_,?_⟩,?_,?_⟩
  · rw [a.reserve,a.precision]
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a.cells)).trans ?_
    rw [show t^4 = t*t*t^2 by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  · rw [a.reserve]; exact ready.starts.2
  · rw [a.reserve]; exact ready.joins.2
  · rw [a.reserve]; exact ready.hits.2
  · rw [a.reserve,a.precision]; omega
  · have le : 1+F.H ≤ (2:ℝ)^(t+1) := by
      rw [pow_succ,mul_two]
      exact add_le_add (one_le_pow₀ (by norm_num)) a.tail
    rw [← one_add_mul]
    apply (mul_le_mul_of_nonneg_right le (ulp_pos _).le).trans
    rw [ulp,ulp,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),← pow_add,one_mul]
    exact pow_le_pow_right₀ (by norm_num) (by unfold Setup.D; rw [a.precision]; omega)

theorem loss_bound {a b x y d : ℝ} {n : ℕ}
    (hx : x ≤ a*d) (hy : y ≤ b*d) (h : Limited t (loss n a b)) (hd : 0 ≤ d) :
    loss n x y ≤ S t*d := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h.2 hd)
  rw [show loss n a b*d = loss n (a*d) (b*d) by unfold loss; ring]
  unfold loss
  gcongr

theorem small_error (a : Range r t c F H)
    (ready : Ready (⟨t,c,F,H,a,0,le_rfl,zero_le_one⟩ : Window r)) :
    0 ≤ error F H ∧ error F H ≤ 1/(S t)^32 := by
  have h₀ : 0 ≤ error F H := (ulp_pos _).le.trans (le_max_left _ _)
  have sm : ulp c.D ≤ ulp (4*c.u) := ulp_anti (by unfold Setup.D; omega)
  have d := (ulp_pos (4*c.u)).le
  refine ⟨h₀,le_trans (b := S t*ulp (4*c.u)) ?_ ?_⟩
  · refine max_le (sm.trans (le_mul_of_one_le_left d (by linarith [big a.large])))
      (max_le (loss_bound ?_ ?_ ready.path d) (loss_bound ?_ ?_ ready.variation d))
    · exact mul_le_mul_of_nonneg_left (ulp_anti (by omega)) (by norm_num)
    · simpa using (ulp_anti (by omega : 4*c.u ≤ 12*c.u))
    · rw [add_mul]
      have eq : 4*ulp (10*c.u)/c.stepSize = 8*ulp (4*c.u) := by
        rw [Setup.stepSize,ulp,ulp,ulp,pow_succ,show 10*c.u = 4*c.u+6*c.u by omega,pow_add]
        field_simp
        ring
      exact add_le_add eq.le (mul_le_mul_of_nonneg_left
        (ulp_anti (by omega : 4*c.u ≤ 6*c.u+1)) a.lipschitz.1)
    · exact mul_le_mul_of_nonneg_left sm a.jets.1
  · rw [S,ulp,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),
      ← pow_mul,← pow_add,one_mul]
    exact pow_le_pow_right₀ (by norm_num) (by rw [a.precision]; have := space a.large; omega)

theorem pay {x y : ℝ} (ht : 4 ≤ t) (a : Limited t x)
    (b : y ≤ 3*(S t*(1/S t^32))) : x*y ≤ 1/(16*(S t)^24) := by
  have hs := big ht
  have hp : 0 < S t := by linarith
  refine (mul_le_mul_of_nonneg_left b a.1).trans
    ((mul_le_mul_of_nonneg_right a.2 (by positivity)).trans ?_)
  have d : (48:ℝ) ≤ S t^6 := le_trans (by norm_num : (48:ℝ) ≤ 32^6)
    (pow_le_pow_left₀ (by norm_num) hs _)
  field_simp
  nlinarith

theorem funds (a : Range r t c F H) {E : ℝ} (he : 0 ≤ E ∧ E ≤ 1)
    (e : E ≤ 1/(S t)^32)
    (ready : Ready (⟨t,c,F,H,a,E,he⟩ : Window r)) :
    Funding c (4*t^2) E H := by
  have hs := big a.large
  have hp : 0 < S t := by linarith
  have hc := majorant a
  have tail : ulp c.D ≤ 1/(S t)^32 := by
    rw [S,← pow_mul]
    exact ulp_anti (by unfold Setup.D; rw [a.precision]; have := space a.large; omega)
  have mul {v w : ℝ} (hv : Limited t v) (hw : w ≤ 1/(S t)^32) :
      v*w ≤ S t*(1/S t^32) :=
    (mul_le_mul_of_nonneg_left hw hv.1).trans (mul_le_mul_of_nonneg_right hv.2 (by positivity))
  have p : (2:ℝ)^(4*t^2) = S t^4 := by rw [S,← pow_mul,mul_comm 4]
  have rad : (radius (4*t^2):ℝ)^2 = 1/(S t)^32 := by
    simp only [radius,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat,p]
    rw [div_pow,one_pow,← pow_mul,← pow_mul]
  have extra : 1/(16*(S t)^24) ≤ 1/(16*(S t)^4)/21 := by
    field_simp
    nlinarith [show (21:ℝ) ≤ S t^20 from
      le_trans (by norm_num : (21:ℝ) ≤ 32^20) (pow_le_pow_left₀ (by norm_num) hs _)]
  have nn : 0 ≤ S t*(1/S t^32) := by positivity
  constructor
  · have cost := ready.stateCost
    simp only [Form.allowance,Rat.cast_div,Rat.cast_mul,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat,p]
    rw [← pow_mul]
    apply pay a.large cost
    rw [defectBound,rad]
    refine (add_le_add (mul ready.state e) (add_le_add (mul hc le_rfl) (mul hc tail))).trans ?_
    linarith
  · simp only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,p]
    refine (mul_le_mul ready.kernelCost.2 ready.kernel.2 ready.kernel.1 hp.le).trans ?_
    rw [← sq]
    field_simp
    nlinarith
  · simp only [Rat.cast_div,Rat.cast_mul,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat,p]
    apply le_trans _ extra
    apply pay a.large ready.backCost
    rw [backwardBound,show many Coord (H*(H*ulp c.D)) = many Coord (H*H)*ulp c.D by
      unfold many; ring]
    exact (add_le_add (mul ready.back e) (mul ready.tail tail)).trans (by linarith)
  · simp only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    refine le_trans (pay a.large ready.diagCost ?_) (extra.trans ?_)
    · exact (add_le_add (mul hc tail) (mul ready.kernel e)).trans (by linarith)
    · gcongr
      nlinarith [one_le_pow₀ (by linarith : 1 ≤ S t) (n := 4)]

end ThreeBody.BlockLearn.Uniform

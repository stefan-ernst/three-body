module

public import ThreeBody.EndpointPhaseHull
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-125. A clock on the whole constrained set suffices for every
enlarged join. No monotone anomaly chart or unwrapped angle is needed. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Phase
open BlockArc BlockCheck EndpointDomain Hull Restricted Complex
open BlockLearn (ulp ulp_pos)
open EndpointRelation (start)

def mean (e : ℝ) (z : ℂ) := z * exp (I * ((-e*z.im : ℝ) : ℂ))

theorem chord {x y : ℂ} (hy : ‖y‖ = 1) (e : ℝ) :
    (1-|e|)*‖x-y‖ ≤ ‖mean e x - mean e y‖ ∧
      ‖mean e x - mean e y‖ ≤ (1+|e|)*‖x-y‖ := by
  let rot (s : ℝ) := exp (I * (s:ℂ))
  have unit (s) : ‖rot s‖ = 1 := by unfold rot; rw [mul_comm,norm_exp_ofReal_mul_I]
  have lip (s t) : ‖rot s - rot t‖ ≤ |s-t| := by
    rw [show rot s - rot t = (rot (s-t) - 1)*rot t by
      unfold rot
      rw [sub_mul,one_mul,← exp_add,← mul_add,← ofReal_add,sub_add_cancel],
      norm_mul,unit,mul_one]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  let a := rot (-e*x.im)
  let b := rot (-e*y.im)
  have small : ‖y*(a-b)‖ ≤ |e| * ‖x-y‖ := by
    rw [norm_mul,hy,one_mul]
    apply (lip ..).trans
    rw [← mul_sub,abs_mul,abs_neg,← sub_im]
    exact mul_le_mul_of_nonneg_left (abs_im_le_norm _) (abs_nonneg _)
  change _ ≤ ‖x*a-y*b‖ ∧ ‖x*a-y*b‖ ≤ _
  rw [show x*a-y*b = (x-y)*a + y*(a-b) by ring]
  have eq : ‖(x-y)*a‖ = ‖x-y‖ := by rw [norm_mul,show ‖a‖ = 1 from unit _,mul_one]
  constructor
  · have h := norm_le_norm_sub_add ((x-y)*a) (-(y*(a-b)))
    rw [sub_neg_eq_add,norm_neg,eq] at h
    linarith
  · linarith [norm_add_le ((x-y)*a) (y*(a-b))]

def widthAt (t j : ℕ) := 64 * ulp t * 256^j

def sets (K : Z → Prop) (F : Z → ℂ) (U : ℕ → ℂ) (t : ℕ) (a : ℝ) : Targets :=
  fun k => if k.2 then tube K F (U k.1) (a * widthAt t k.1)
    else fun x y => onSet K x ∧ x = y

def job (m t : ℕ) (f : Family 4) : Job 4 := ⟨m,4,t,t,f⟩

variable {K : Z → Prop} {F : Z → ℂ} {U : ℕ → ℂ} {t m : ℕ} {f : Family 4}
  {q : Query} {z : Answer}

theorem bounds (g : Model K F (ulp t) f)
    (mass : ∀ i, 0 < q.m i) (apart : ∀ i j, i ≠ j → 0 < q.square i j)
    (safe : BlockLearn.Cell.Safe q.m (q.T/2^m) 4)
    (init : onSet K (start q)) (room : ∀ x, onSet K x → ‖x‖+1 ≤ 4)
    (unit : ∀ j, ‖U j‖ = 1) (sq : ∀ j < m, U (j+1) = U j ^ 2)
    (cell : ∀ x, onSet K x → ∃ y, onSet K y ∧ F y = U 0 * F x ∧
      BlockLearn.Cell.Arc q.m (q.T/2^m) 4 x y)
    (lip : ∀ x y, onSet K x → onSet K y → ‖F x - F y‖ ≤ 8*dist x y)
    (inv : ∀ x y, onSet K x → onSet K y → ∀ i : Physical,
      |x (.inl i) - y (.inl i)| ≤ 32*‖F x - F y‖)
    (endpt : ∃ y, onSet K y ∧ F y = U m * F (start q) ∧
      ∀ i, |y (.inl i) - (z i:ℝ)| ≤ ulp (q.p+6))
    (bits : q.p+8*m+32 ≤ t) :
    Bounds K (job m t f) q (sets K F U t 1) (sets K F U t 128) z := by
  have pay (j) : 4 * ulp t ≤ widthAt t j := by
    have up := le_mul_of_one_le_right (show 0 ≤ 64*ulp t by linarith [g.pos])
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 256) (n := j))
    unfold widthAt
    linarith [g.pos]
  have ht (j) : 4 ≤ (2:ℝ)^t * widthAt t j := by
    have eq : (2:ℝ)^t * (4*ulp t) = 4 := by unfold ulp; field_simp
    exact eq.ge.trans (mul_le_mul_of_nonneg_left (pay j) (by positivity))
  refine ⟨⟨mass,apart,?_,⟨init,rfl⟩,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · simpa [job] using safe
  · intro x hx _
    simpa [job] using room x hx
  · exact fun _ _ _ hx _ => ⟨hx,rfl⟩
  · exact fun _ _ _ _ _ hy _ _ => ⟨hy,rfl⟩
  · intro j hj x y w hx _ hw _ a b
    refine ⟨hx,hw,?_⟩
    rw [one_mul,sq j hj,show F w - U j ^ 2 * F x =
      (F w - U j * F y) + U j * (F y - U j * F x) by ring]
    apply (norm_add_le ..).trans
    rw [norm_mul,unit,one_mul]
    exact (add_le_add b.2.2 a.2.2).trans_eq (by unfold widthAt; ring)
  · intro x y hx _ hy near
    obtain ⟨w,hw,eq,arc⟩ := cell x hx
    have d : dist y w ≤ 8*ulp t := by
      apply (dist_pi_le_iff (by linarith [g.pos] : 0 ≤ 8*ulp t)).mpr
      intro i
      have a := near i
      simp only [job,Rat.cast_ofNat] at a
      have b := safe.quarter arc i t
      rw [Real.dist_eq]
      unfold ulp at *
      exact abs_le.mpr (by constructor <;> linarith [abs_le.mp a,abs_le.mp b,g.pos])
    refine ⟨hx,hy,?_⟩
    rw [← eq,one_mul,widthAt,pow_zero]
    linarith [lip y w hy hw]
  · intro y hy a i
    obtain ⟨w,hw,eq,err⟩ := endpt
    have e := inv y w hy hw i
    rw [eq] at e
    have b : 128 * widthAt t m ≤ ulp (q.p+19) := by
      unfold widthAt
      apply le_trans _ (BlockLearn.ulp_anti (show q.p+19 ≤ t-8*m-13 by omega))
      unfold ulp
      rw [show (256:ℝ) = 2^8 by norm_num,← pow_mul]
      field_simp
      rw [mul_assoc,← pow_add,show 8*m + (t-8*m-13) = t-13 by omega]
      conv_rhs => rw [← Nat.sub_add_cancel (by omega : 13 ≤ t),pow_add]
      linarith
    apply (abs_sub_le _ (w (.inl i)) _).trans
    have h : ‖F y - U m * F (start q)‖ ≤ ulp (q.p+19) := a.2.2.trans b
    have small := err i
    unfold ulp at h small
    rw [pow_add,← div_div] at h small
    rw [mul_comm,← div_div]
    linarith [show (0:ℝ) < 1/2^q.p by positivity]
  · rintro ⟨j,_|_⟩ x y h
    · exact g.box h.1 (h.2 ▸ h.1)
    · exact g.box h.1 h.2.1
  · rintro ⟨j,_|_⟩ x y hx hy diag h
    · exact ⟨hx,diag rfl⟩
    · refine ⟨hx,hy,g.inside (unit j) (pay j) (ht j) hx hy ?_⟩
      simpa only [sets,job,↓reduceIte,one_mul] using h

end ThreeBody.EndpointDiscovery.Phase

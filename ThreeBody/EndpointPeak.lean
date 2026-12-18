module

public import ThreeBody.EndpointDomain
public import ThreeBody.ChartMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-101. Polynomial tests of departure from a graph. The peak is
proof data: one violated observable at one date suffices, regardless
of the length of the itinerary. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointPeak

section Local
open MvPolynomial Chart
variable {ι : Type} [Fintype ι] (v : ι → ℝ)

def factor (i : ι) : MvPolynomial ι ℝ :=
  1 - C (1/4 : ℝ) * (X i - C (v i))^2

def bump (m : ℕ) : MvPolynomial ι ℝ := (∏ i, factor v i)^m

theorem bump_center (m : ℕ) : eval v (bump v m) = 1 := by
  simp [bump,factor]

theorem bump_cost (hv : ‖v‖ ≤ 1) (m : ℕ) :
    (bump v m).totalDegree ≤ m * (Fintype.card ι * 2) ∧
    mass (bump v m) ≤ 2^(Fintype.card ι * m) := by
  have deg (i : ι) : (factor v i).totalDegree ≤ 2 := by
    have d : (X i - C (v i) : MvPolynomial ι ℝ).totalDegree ≤ 1 :=
      (totalDegree_sub_C_le _ _).trans_eq (totalDegree_X _)
    unfold factor
    refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
    refine (totalDegree_mul _ _).trans ?_
    simpa using (totalDegree_pow (X i - C (v i) : MvPolynomial ι ℝ) 2).trans
      (Nat.mul_le_mul_left 2 d)
  have size (i : ι) : mass (factor v i) ≤ 2 := by
    have h : |v i| ≤ 1 := (norm_le_pi_norm v i).trans hv
    have b : mass (X i - C (v i) : MvPolynomial ι ℝ) ≤ 2 := by
      apply (mass_sub ..).trans
      rw [mass_X,mass_C]
      linarith
    unfold factor
    apply (mass_sub ..).trans
    apply (add_le_add le_rfl (mass_mul ..)).trans
    rw [mass_one,mass_C]
    have d := (mass_pow _ 2).trans (pow_le_pow_left₀ (mass_nonneg _) b 2)
    norm_num
    linarith
  unfold bump
  constructor
  · refine (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ ?_)
    exact (totalDegree_finsetProd ..).trans ((Finset.sum_le_sum fun i _ =>
      deg i).trans_eq (by simp))
  · rw [pow_mul]
    refine (mass_pow ..).trans (pow_le_pow_left₀ (mass_nonneg _) ?_ m)
    exact (mass_prod ..).trans ((Finset.prod_le_prod₀ (fun i _ => mass_nonneg _)
      (fun i _ => size i)).trans_eq (by simp))

theorem bump_value (hv : ‖v‖ ≤ 1) {x : ι → ℝ} (hx : ‖x‖ ≤ 1) (m : ℕ) :
    |eval x (bump v m)| ≤ (1 - ‖x-v‖^2/4)^m := by
  classical
  have bd (i : ι) : |x i - v i| ≤ 2 := by
    have h : |x i| ≤ 1 := (norm_le_pi_norm x i).trans hx
    have g : |v i| ≤ 1 := (norm_le_pi_norm v i).trans hv
    linarith [abs_sub (x i) (v i)]
  have val (i : ι) : eval x (factor v i) = 1 - (x i-v i)^2/4 := by
    simp [factor]; ring
  have nn (i : ι) : 0 ≤ eval x (factor v i) := by
    rw [val]
    nlinarith [(abs_le.mp (bd i)).1,(abs_le.mp (bd i)).2]
  have one (i : ι) : eval x (factor v i) ≤ 1 := by rw [val]; nlinarith [sq_nonneg (x i-v i)]
  rw [bump,map_pow,map_prod,abs_pow,abs_of_nonneg (Finset.prod_nonneg fun i _ => nn i)]
  apply pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => nn i)
  let p := ∏ i, eval x (factor v i)
  have le : p ≤ 1 := Finset.prod_le_one₀ (fun i _ => nn i) (fun i _ => one i)
  have d : ‖x-v‖ ≤ Real.sqrt (4*(1-p)) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    have h : p ≤ eval x (factor v i) := by
      unfold p
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      exact mul_le_of_le_one_right (nn _) (Finset.prod_le_one₀ (fun j _ => nn j) (fun j _ => one j))
    rw [val] at h
    rw [Pi.sub_apply,Real.norm_eq_abs,Real.le_sqrt (abs_nonneg _) (by linarith),sq_abs]
    linarith
  have h := (Real.le_sqrt (norm_nonneg _) (by linarith : 0 ≤ 4*(1-p))).mp d
  change p ≤ _
  linarith

/-- Extend a locally accurate test to the entire launch tube without
an approximation of distance on the whole box. -/
theorem localize (hv : ‖v‖ ≤ 1) (m : ℕ) (f : MvPolynomial ι ℝ)
    {T : Set (ι → ℝ)} {r ε : ℝ} (hr : 0 ≤ r)
    (localFit : ∀ x ∈ T, ‖x-v‖ ≤ r → |eval x f| ≤ ε)
    (tail : (1-r^2/4)^m * mass f ≤ ε) :
    let g := bump v m * f
    eval v g = eval v f ∧
    g.totalDegree ≤ m * (Fintype.card ι * 2) + f.totalDegree ∧
    mass g ≤ 2^(Fintype.card ι * m) * mass f ∧
    ∀ x ∈ T, ‖x‖ ≤ 1 → |eval x g| ≤ ε := by
  obtain ⟨deg,bd⟩ := bump_cost v hv m
  refine ⟨by simp [bump_center],(totalDegree_mul ..).trans (Nat.add_le_add_right deg _),
    (mass_mul ..).trans (mul_le_mul_of_nonneg_right bd (mass_nonneg _)),?_⟩
  intro x hx box
  rw [map_mul,abs_mul]
  have d : ‖x-v‖ ≤ 2 := (norm_sub_le ..).trans (by linarith)
  have nn : 0 ≤ 1 - ‖x-v‖^2/4 := by nlinarith [norm_nonneg (x-v)]
  apply (mul_le_mul_of_nonneg_right (bump_value v hv box m) (abs_nonneg _)).trans
  by_cases close : ‖x-v‖ ≤ r
  · exact (mul_le_of_le_one_left (abs_nonneg _)
      (pow_le_one₀ nn (by nlinarith [sq_nonneg ‖x-v‖]))).trans (localFit x hx close)
  · have h := pow_le_pow_left₀ hr (le_of_not_ge close) 2
    exact (mul_le_mul (pow_le_pow_left₀ nn (by linarith : 1-‖x-v‖^2/4 ≤ 1-r^2/4) m)
      (eval_le_mass f box) (abs_nonneg _) (pow_nonneg (by linarith) _)).trans tail

end Local

variable {X I : Type*} {F : ℕ → X → X} {g : I → X → ℝ}
  {N : ℕ} {a r s : ℝ} {x y : X}

/-- An intersection, not a representation stored by the learner. -/
def Peak (F : ℕ → X → X) (g : I → X → ℝ) (N : ℕ) (a : ℝ) (x : X) :=
  ∀ t ≤ N, ∀ i, |g i (F t x)| ≤ a

theorem Peak.shift (p : Peak F g (N+N) a x)
    (compose : ∀ t ≤ N, F t (F N x) = F (N+t) x) :
    Peak F g N a x ∧ Peak F g N a (F N x) := by
  refine ⟨fun t h => p t (by omega), ?_⟩
  intro t h i
  rw [compose t h]
  exact p _ (by omega) i

theorem Peak.perturb (p : Peak F g N a x)
    (gain : ∀ t ≤ N, ∀ i, |g i (F t y) - g i (F t x)| ≤ r) :
    Peak F g N (a+r) y := by
  intro t ht i
  have h := abs_sub_le (g i (F t y)) (g i (F t x)) 0
  rw [sub_zero,sub_zero] at h
  linarith [gain t ht i,p t ht i]

/-- The entire set to enclose has small future tests. Only the
perturbation of the middle costs slack, not the size of a product of
gains along the preceding block. -/
theorem half [PseudoMetricSpace X] {δ : ℝ}
    (p : Peak F g (N+N) a x) (ha : 0 ≤ a)
    (compose : ∀ t ≤ N, F t (F N x) = F (N+t) x)
    (gain : ∀ z, dist z (F N x) ≤ δ →
      ∀ t ≤ N, ∀ i, |g i (F t z) - g i (F t (F N x))| ≤ a/20)
    (member : y = x ∨ dist y (F N x) ≤ δ) :
    Peak F g N (21/20*a) y := by
  obtain ⟨left,right⟩ := p.shift compose
  rcases member with e | h
  · subst y
    exact fun t ht i => (left t ht i).trans (by linarith)
  · rw [show 21/20*a = a+a/20 by ring]
    exact right.perturb (gain y h)

/-- No long-map estimate may be applied at an arbitrary excluded
point. If the date-zero tests fail, separate with date zero itself. -/
theorem witness (bad : ¬Peak F g N s x) (zero : ∀ u, F 0 u = u) :
    ∃ t ≤ N, ∃ i, s < |g i (F t x)| ∧ (t = 0 ∨ ∀ j, |g j x| ≤ s) := by
  by_cases h : ∀ j, |g j x| ≤ s
  · unfold Peak at bad
    push Not at bad
    obtain ⟨t,ht,i,hi⟩ := bad
    exact ⟨t,ht,i,hi,Or.inr h⟩
  · push Not at h
    obtain ⟨i,hi⟩ := h
    exact ⟨0,Nat.zero_le _,i,by rwa [zero],Or.inl rfl⟩

/-- R20a's exact separator threshold. Only one pullback approximation
is used in the proof, chosen after the point outside the domain. -/
theorem separate {b k : ℕ} (φ : X → Fin b → ℝ) {B U : Set X}
    (zero : ∀ u, F 0 u = u) (hr : 0 < r) (le : r ≤ s)
    (margin : 2*(6*b+1 : ℝ)+1/4 < (s/r)^k)
    (inside : ∀ u ∈ U, Peak F g N r u)
    (fit : ∀ t ≤ N, ∀ i, ∃ P : (Fin b → ℝ) →ₗ[ℝ] ℝ,
      ∀ u ∈ B, (t = 0 ∨ ∀ j, |g j u| ≤ s) →
      |P (φ u) - (g i (F t u)/r)^k| ≤ 1/4)
    (hx : x ∈ B) (bad : ¬Peak F g N s x) :
    ∃ Q : (Fin b → ℝ) →ₗ[ℝ] ℝ, (∀ u ∈ U ∩ B, |Q (φ u)| ≤ 1) ∧
      6*b+1 < |Q (φ x)| := by
  obtain ⟨t,ht,i,large,allowed⟩ := witness bad zero
  obtain ⟨P,hP⟩ := fit t ht i
  refine ⟨(1/2 : ℝ) • P, ?_, ?_⟩
  · intro u hu
    have p := inside u hu.1
    have d := hP u hu.2 (Or.inr fun j => by
      simpa only [zero] using (p 0 (Nat.zero_le _) j).trans le)
    have bound : |(g i (F t u)/r)^k| ≤ 1 := by
      rw [abs_pow,abs_div,abs_of_pos hr]
      exact pow_le_one₀ (by positivity) ((div_le_one hr).mpr (p t ht i))
    have h := abs_sub_le (P (φ u)) ((g i (F t u)/r)^k) 0
    rw [sub_zero,sub_zero] at h
    rw [LinearMap.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith
  · have bound : 2*(6*b+1 : ℝ)+1/4 < |(g i (F t x)/r)^k| := by
      rw [abs_pow,abs_div,abs_of_pos hr]
      exact margin.trans_le (pow_le_pow_left₀ (div_nonneg (hr.le.trans le) hr.le)
        (div_le_div_of_nonneg_right large.le hr.le) _)
    have h := abs_sub_le ((g i (F t x)/r)^k) (P (φ x)) 0
    rw [sub_zero,sub_zero,abs_sub_comm ((g i (F t x)/r)^k)] at h
    rw [LinearMap.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith [hP x hx allowed]

end ThreeBody.EndpointPeak

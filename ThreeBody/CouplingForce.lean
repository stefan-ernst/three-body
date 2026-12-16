module

public import ThreeBody.Escape
public import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A complex neighborhood of the free launch, uniform in physical time. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Escape.Coupling
open Set

abbrev V := ℂ × ℂ
def start : V := (1,1)
def free : V := (3,7)
def Tube (v : V) : Prop := ‖v.1-3‖ ≤ 1 ∧ ‖v.2-7‖ ≤ 2
def legSq (p : V) := p.1^2+p.2^2
def L (p : V) := Complex.sqrt (legSq p)
def F (p : V) : V :=
  (-1/(4*p.1^2)-p.1/L p^3, -3*p.2/L p^3)

structure Safe (p : V) : Prop where
  x : 1 ≤ ‖p.1‖
  r : 1 ≤ (legSq p).re
  size : ‖p‖ ≤ 10

theorem sqL (p : V) : L p ^ 2 = legSq p := by
  rw [L, Complex.sqrt, ← Complex.cpow_nat_mul]
  norm_num

theorem Safe.root {p : V} (hp : Safe p) : 1 ≤ (L p).re := by
  have aux := hp.r.trans (Complex.re_le_norm _)
  have a : (L p).re = √((‖legSq p‖ + (legSq p).re)/2) := by
    rw [L, Complex.sqrt, Complex.cpow_inv_two_re]
  rw [a]
  exact Real.le_sqrt_of_sq_le (by linarith [hp.r])

theorem Safe.diff {p : V} (hp : Safe p) : DifferentiableAt ℂ F p := by
  have h : legSq p ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (.inl (by linarith [hp.r]))
  have dl : DifferentiableAt ℂ L p :=
    (Complex.differentiableAt_sqrt h).comp p (by unfold legSq; fun_prop)
  have nx : p.1 ≠ 0 := norm_pos_iff.mp (by linarith [hp.x])
  have nr : L p ≠ 0 := norm_pos_iff.mp (by linarith [hp.root, Complex.re_le_norm (L p)])
  unfold F
  fun_prop (disch := simp [nx,nr])

private theorem axis {a b : ℝ} {x : ℂ} (ha : b ≤ a) (hb : 0 ≤ b) (h : ‖x-a‖ ≤ b) :
    a-b ≤ ‖x‖ ∧ ‖x‖ ≤ a+b ∧ (a-b)^2-b^2 ≤ (x^2).re := by
  have l := (Complex.re_le_norm ((a:ℂ)-x)).trans (by rw [norm_sub_rev])
  have im := (Complex.abs_im_le_norm (x-a)).trans h
  simp at l im
  have u := norm_add_le (x-a) (a:ℂ)
  rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb.trans ha)] at u
  refine ⟨by linarith [Complex.re_le_norm x], by linarith, ?_⟩
  rw [sq x, Complex.mul_re]
  nlinarith [sq_le_sq.mpr (im.trans (le_abs_self _)),
    pow_le_pow_left₀ (sub_nonneg.mpr ha) (by linarith : a-b ≤ x.re) 2]

def Near (p : V) (r : ℝ) : Prop :=
  ‖p.1-↑(1+2*r:ℝ)‖ ≤ r ∧ ‖p.2-↑(1+6*r:ℝ)‖ ≤ 2*r

theorem near_bounds {p : V} {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (h : Near p r) :
    Safe p ∧ ‖(F p).1‖ ≤ 2/(1+3*r)^2 ∧ ‖(F p).2‖ ≤ 4/(1+3*r)^2 := by
  have h0 := hr.1
  have h1 := hr.2
  obtain ⟨xl,xu,xs⟩ := axis (by linarith) h0 h.1
  obtain ⟨_,yu,ys⟩ := axis (by linarith) (by positivity) h.2
  let a := 1+3*r
  have pa : 0 < a := by unfold a; positivity
  have re : (6/5*a)^2 ≤ (legSq p).re := by
    rw [legSq, Complex.add_re]
    unfold a
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  have safe : Safe p := by
    refine ⟨by linarith, by unfold a at re; nlinarith, ?_⟩
    rw [Prod.norm_def]
    exact max_le (by linarith) (by linarith)
  have low : 6/5*a ≤ ‖L p‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← norm_pow, sqL]
    exact re.trans (Complex.re_le_norm _)
  have px : 0 < ‖p.1‖ := by linarith [safe.x]
  have pl : 0 < ‖L p‖ := by linarith
  have x : a/2 ≤ ‖p.1‖ := by unfold a; linarith
  have x' : ‖p.1‖ ≤ a := by unfold a; linarith
  have y' : ‖p.2‖ ≤ 9/4*a := by unfold a; linarith
  refine ⟨safe, (norm_sub_le _ _).trans ?_, ?_⟩
  · simp only [norm_div, norm_neg, norm_one, norm_mul, norm_pow, Complex.norm_ofNat]
    apply le_trans (b := 1/(4*(a/2)^2)+a/(6/5*a)^3)
    · gcongr
    change _ ≤ 2/a^2
    field_simp
    linarith
  · simp only [F, norm_div, norm_neg, norm_mul, norm_pow, Complex.norm_ofNat]
    apply le_trans (b := 3*(9/4*a)/(6/5*a)^3)
    · gcongr
    change _ ≤ 4/a^2
    field_simp
    linarith

theorem Tube.safe {p : V} (h : Tube p) : Safe p :=
  (near_bounds (r := 1) ⟨zero_le_one,le_rfl⟩ (by norm_num [Near]; exact h)).1

private theorem square {a b : ℂ} {m : ℝ} (ha : ‖a‖ ≤ m) (hb : ‖b‖ ≤ m) :
    ‖a^2-b^2‖ ≤ (m+m)*‖a-b‖ := by
  rw [sq_sub_sq, norm_mul]
  exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add ha hb)) (norm_nonneg _)

private theorem invBounds {a b : ℂ} (ha : 1 ≤ ‖a‖) (hb : 1 ≤ ‖b‖) :
    ‖a⁻¹‖ ≤ 1 ∧ ‖a⁻¹-b⁻¹‖ ≤ ‖a-b‖ := by
  constructor
  · rw [norm_inv]; exact inv_le_one_of_one_le₀ ha
  rw [inv_sub_inv (norm_pos_iff.mp (by linarith : 0 < ‖a‖))
    (norm_pos_iff.mp (by linarith : 0 < ‖b‖)), norm_div, norm_mul, norm_sub_rev b a]
  exact div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le ha hb)

theorem forceLip {p q : V} (hp : Safe p) (hq : Safe q) :
    ‖F p-F q‖ ≤ 2000*‖p-q‖ := by
  have coord (u : V) : ‖u.1‖ ≤ ‖u‖ ∧ ‖u.2‖ ≤ ‖u‖ :=
    ⟨norm_fst_le u, norm_snd_le u⟩
  have x := square ((coord p).1.trans hp.size) ((coord q).1.trans hq.size)
  have y := square ((coord p).2.trans hp.size) ((coord q).2.trans hq.size)
  have dx : ‖p.1-q.1‖ ≤ ‖p-q‖ := (coord (p-q)).1
  have dy : ‖p.2-q.2‖ ≤ ‖p-q‖ := (coord (p-q)).2
  have l : ‖L p-L q‖ ≤ 20*‖p-q‖ := by
    have t := Complex.re_le_norm (L p+L q)
    rw [Complex.add_re] at t
    have t' := mul_le_mul_of_nonneg_right (by linarith [hp.root,hq.root] : 2 ≤ ‖L p+L q‖)
      (norm_nonneg (L p-L q))
    rw [← norm_mul, ← sq_sub_sq, sqL, sqL, legSq, legSq, add_sub_add_comm] at t'
    linarith [t'.trans (norm_add_le _ _)]
  have pl := hp.root.trans (Complex.re_le_norm _)
  have ql := hq.root.trans (Complex.re_le_norm _)
  obtain ⟨a,b⟩ := invBounds pl ql
  have c := (invBounds ql pl).1
  have cube : ‖(L p)⁻¹^3-(L q)⁻¹^3‖ ≤ 60*‖p-q‖ := by
    rw [show (L p)⁻¹^3-(L q)⁻¹^3 = ((L p)⁻¹^2-(L q)⁻¹^2)*(L p)⁻¹ +
      (L q)⁻¹^2*((L p)⁻¹-(L q)⁻¹) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, norm_pow (L q)⁻¹]
    linarith [mul_le_of_le_one_right (norm_nonneg ((L p)⁻¹^2-(L q)⁻¹^2)) a,
      mul_le_of_le_one_left (norm_nonneg ((L p)⁻¹-(L q)⁻¹)) (pow_le_one₀ (norm_nonneg _) c (n:=2)),
      square a c]
  have part (u v : ℂ) (hu : ‖u‖ ≤ 10) (hd : ‖u-v‖ ≤ ‖p-q‖) :
      ‖u*(L p)⁻¹^3-v*(L q)⁻¹^3‖ ≤ 601*‖p-q‖ := by
    rw [show u*(L p)⁻¹^3-v*(L q)⁻¹^3 = u*((L p)⁻¹^3-(L q)⁻¹^3)+(u-v)*(L q)⁻¹^3 by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, norm_pow (L q)⁻¹]
    linarith [mul_le_mul_of_nonneg_right hu (norm_nonneg ((L p)⁻¹^3-(L q)⁻¹^3)),
      mul_le_of_le_one_right (norm_nonneg (u-v)) (pow_le_one₀ (norm_nonneg _) c (n:=3))]
  have aux := square (invBounds hp.x hq.x).1 (invBounds hq.x hp.x).1
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
  simp only [F, div_eq_mul_inv, mul_inv, ← inv_pow]
  apply max_le
  · rw [sub_sub_sub_comm, ← mul_sub, ← mul_sub]
    apply (norm_sub_le _ _).trans
    rw [norm_mul, norm_neg, norm_one, one_mul, norm_mul, norm_inv, Complex.norm_ofNat]
    linarith [(invBounds hp.x hq.x).2,part _ _ ((coord p).1.trans hp.size) dx, norm_nonneg (p-q)]
  · rw [mul_assoc, mul_assoc, ← mul_sub, norm_mul, norm_neg, Complex.norm_ofNat]
    linarith [part _ _ ((coord p).2.trans hp.size) dy, norm_nonneg (p-q)]

end ThreeBody.Escape.Coupling

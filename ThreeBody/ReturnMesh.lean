module

public import ThreeBody.ReturnCertificate
public import ThreeBody.BlockArc
public import ThreeBody.ReturnSampling
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! TB-58. A finite norming set for the double-tower test. Only
one step is extended to the complex strip. The real word maximum is
unknown and will be absorbed by `ReturnTower.level`. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnMesh
open BlockArc ReturnTower Set

abbrev E := Coord → ℂ
abbrev Mat := E →L[ℂ] E
def lift (v : Z) : E := fun i => v i

theorem lift_norm (v : Z) : ‖lift v‖ = ‖v‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      by simpa [lift] using norm_le_pi_norm v i
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      by simpa [lift] using norm_le_pi_norm (lift v) i

structure Extension (A : ℝ → Op) (L : ℝ) where
  f : ℂ → Mat
  hol : Differentiable ℂ f
  bound : ∀ z, |z.im| ≤ 1 → ‖f z‖ ≤ Real.exp L
  real : ∀ t : ℝ, ∀ v, f t (lift v) = lift (A t v)

variable {A : ℝ → Op} {L : ℝ} (a : Extension A L) (β : ℝ)

def chain : ℕ → ℂ → Mat
  | 0 => fun _ => 1
  | n+1 => fun z => a.f (z + ↑((n:ℝ)*β)) * chain n z

theorem analytic (n : ℕ) : Differentiable ℂ (chain a β n) := by
  induction n with
  | zero => exact differentiable_const _
  | succ n ih =>
    have h : Differentiable ℂ (fun z : ℂ => a.f (z + ↑((n:ℝ)*β))) :=
      a.hol.comp (differentiable_id.add_const _)
    exact h.mul ih

theorem height (n : ℕ) (z : ℂ) (hz : |z.im| ≤ 1) :
    ‖chain a β n z‖ ≤ Real.exp (n*L) := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    rw [chain,Nat.cast_succ,add_mul,one_mul,add_comm,Real.exp_add]
    exact (norm_mul_le ..).trans (mul_le_mul (a.bound _ (by simpa using hz)) ih
      (norm_nonneg _) (Real.exp_pos _).le)

theorem real_word (n : ℕ) (x : ℝ) (v : Z) :
    chain a β n x (lift v) = lift ((word A β x n).prod v) := by
  induction n with
  | zero => simp [chain,word]
  | succ n ih =>
    rw [chain,mul_apply_eq_comp,ih,← Complex.ofReal_add,a.real,word_add A β x n 1,
      List.prod_append,mul_apply_eq_comp]
    simp [word]

private theorem cos_bound (z : ℂ) (hz : |z.im| ≤ 1) : ‖Complex.cos z‖ ≤ 3 := by
  rw [Complex.cos,norm_div,Complex.norm_two,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply (norm_add_le ..).trans
  rw [Complex.norm_exp,Complex.norm_exp,Complex.mul_I_re,Complex.mul_I_re,Complex.neg_im,neg_neg]
  have h := abs_le.mp hz
  linarith [Real.exp_le_exp.mpr (show -z.im ≤ 1 by linarith),
    Real.exp_le_exp.mpr h.2,Real.exp_one_lt_d9]

private theorem pure (z : ℂ) (hz : z.re = 0) : z = ↑z.im * Complex.I := by
  simpa [hz] using z.re_add_im.symm

private theorem patch {g : ℂ → E} (hg : Differentiable ℂ g)
    {K W h S k : ℝ} (hw : 1 ≤ W) (hk : 1 ≤ k) (hs : 0 ≤ S) (hK : 0 ≤ K)
    (hh : 0 < h) (thin : 3*h ≤ 1) (scale : K*(3*h) ≤ 1)
    (real : ∀ x : ℝ, ‖g x‖ ≤ W)
    (outer : ∀ z : ℂ, |z.im| ≤ 1 → ‖g z‖ ≤ Real.exp K)
    (center : ℝ) (samples : ∀ θ ∈ Icc (0:ℝ) Real.pi, ∃ φ : ℝ,
      |θ-φ| ≤ (1/k)/8 ∧ ‖g ↑(center+h*Real.cos φ)‖ ≤ S)
    (x : ℝ) (hx : |x-center| ≤ h) :
    ‖g x‖ ≤ 2*S + (2*Real.exp (1-k))*W := by
  let f := fun θ : ℝ => g ↑(center+h*Real.cos θ)
  have cont : Continuous f := hg.continuous.comp (by fun_prop : Continuous
    (fun θ : ℝ => (↑(center+h*Real.cos θ) : ℂ)))
  obtain ⟨θ,hθ,best⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr Real.pi_pos.le) cont.norm.continuousOn
  have peak (u : ℝ) : ‖f u‖ ≤ ‖f θ‖ := by
    have hu := abs_le.mp (Real.abs_cos_le_one u)
    have h : ‖f (Real.arccos (Real.cos u))‖ ≤ ‖f θ‖ :=
      best (show Real.arccos (Real.cos u) ∈ Icc (0:ℝ) Real.pi from
      ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩)
    simpa only [f,Real.cos_arccos hu.1 hu.2] using h
  have arg : |(x-center)/h| ≤ 1 := by
    rwa [abs_div,abs_of_pos hh,div_le_iff₀ hh,one_mul]
  have start : ‖g x‖ ≤ ‖f θ‖ := by
    have le := abs_le.mp arg
    have h := peak (Real.arccos ((x-center)/h))
    simpa only [f,Real.cos_arccos le.1 le.2,mul_div_cancel₀ _ hh.ne',add_sub_cancel] using h
  let F := fun z : ℂ => g (↑center + ↑h * Complex.cos (↑θ + z * Complex.I))
  have atReal (u : ℝ) : F (↑u * Complex.I) = f (θ-u) := by
    simp [F,f,mul_assoc,sub_eq_add_neg]
  have zero : F 0 = f θ := by simpa using atReal 0
  have inner (z : ℂ) (hz : z.re = 0) : ‖F z‖ ≤ ‖F 0‖ := by
    rw [zero,pure z hz,atReal]
    exact peak _
  have edge (z : ℂ) (hz : |z.re| ≤ 1) :
      ‖F z‖ ≤ (S+Real.exp (1-k)*W) * Real.exp k := by
    let u := ↑h * Complex.cos (↑θ + z * Complex.I)
    have small : ‖u‖ ≤ 3*h := by
      rw [show u = _ from rfl, norm_mul,Complex.norm_of_nonneg hh.le,mul_comm]
      exact mul_le_mul_of_nonneg_right (cos_bound _ (by simpa using hz)) hh.le
    let G := fun w : ℂ => g (↑center + w * Complex.I)
    have dg : Differentiable ℂ G := hg.comp (by fun_prop : Differentiable ℂ
      (fun w : ℂ => ↑center + w * Complex.I))
    have left (w : ℂ) (zw : w.re = 0) : ‖G w‖ ≤ W := by
      rw [pure w zw]
      simpa [G,mul_assoc,sub_eq_add_neg] using real (center-w.im)
    have right (w : ℂ) (zw : |w.re| ≤ 1) : ‖G w‖ ≤ W * Real.exp K :=
      (outer _ (by simpa using zw)).trans (le_mul_of_one_le_left (Real.exp_pos _).le hw)
    have d := ReturnSampling.disk (zero_lt_one.trans_le hw) hK thin scale
      (fun w _ => dg w) left right (z := -(u * Complex.I)) (by simpa using small)
    have eq : G (-(u * Complex.I)) = F z := by simp [G,F,u,mul_assoc]
    rw [eq] at d
    refine d.trans ?_
    rw [add_mul,show Real.exp (1-k)*W*Real.exp k = W*Real.exp 1 by
      rw [mul_comm _ W,mul_assoc,← Real.exp_add,sub_add_cancel]]
    exact le_add_of_nonneg_left (by positivity)
  obtain ⟨φ,near,hφ⟩ := samples θ hθ
  have wp := zero_lt_one.trans_le hw
  have kp := zero_lt_one.trans_le hk
  have dF : Differentiable ℂ F := hg.comp (by fun_prop : Differentiable ℂ
    (fun z : ℂ => ↑center + ↑h * Complex.cos (↑θ + z * Complex.I)))
  have sample : ‖F (↑(θ-φ) * Complex.I)‖ ≤ S+Real.exp (1-k)*W := by
    rw [atReal,sub_sub_cancel]
    exact hφ.trans (le_add_of_nonneg_right (by positivity))
  have hpeak := ReturnSampling.norming (by positivity : 0 < S+Real.exp (1-k)*W) kp.le
    (by positivity : 0 < 1/k) ((div_le_iff₀ kp).mpr (by simpa using hk))
    (by rw [mul_one_div,div_self kp.ne']) (fun w _ => dF w) inner edge
    (by rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]; exact near) sample
  rw [zero] at hpeak
  linarith

private theorem angle {x y : ℝ} (hx : x ∈ Icc (0:ℝ) Real.pi)
    (hy : y ∈ Icc (0:ℝ) Real.pi) (order : x ≤ y) :
    (y-x)^2 ≤ 8*(Real.cos x - Real.cos y) := by
  have pi := Real.pi_pos
  obtain ⟨x0,xp⟩ := hx
  obtain ⟨y0,yp⟩ := hy
  have d : (y-x)/4 ≤ Real.sin ((y-x)/2) := by
    apply le_trans _ (Real.mul_le_sin (by linarith) (by linarith))
    field_simp
    nlinarith [Real.pi_le_four]
  have a : Real.sin ((y-x)/2) ≤ Real.sin ((y+x)/2) := by
    by_cases h : (y+x)/2 ≤ Real.pi/2
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h (by linarith)
    rw [← Real.sin_pi_sub ((y+x)/2)]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  rw [← neg_sub (Real.cos y),Real.cos_sub_cos]
  nlinarith [mul_le_mul (d.trans a) d (by linarith : 0 ≤ (y-x)/4)
    (by linarith : 0 ≤ Real.sin ((y+x)/2))]

/-- Rational grid in the original coordinate, not in the auxiliary angle.
The square in k pays for the ends of a cosine chart. -/
def divisions (k : ℕ) := 512*k^2

def nodes (r h : ℝ) (k : ℕ) : Finset ℝ :=
  ((Finset.range (⌈2*r/h⌉₊+1)) ×ˢ (Finset.range (2*divisions k+1))).image
    fun p => -r + p.1*h + h*((p.2:ℝ)/divisions k - 1)

theorem node_count (r h : ℝ) (k : ℕ) :
    (nodes r h k).card ≤ (⌈2*r/h⌉₊+1)*(2*divisions k+1) := by
  unfold nodes
  exact Finset.card_image_le.trans (by simp)

/-- A single integer denominator suffices for all starts. The
numerator bound charges the radius encoding and both grid indices.
No transcendental evaluation is needed to write these points. -/
theorem rational_nodes (u : ℤ) {v q L k : ℕ}
    (hv : 0 < v) (hq : 0 < q) (hl : 0 < L) (hk : 0 < k)
    (width : ((u:ℝ)/v)*q ≤ 16) :
    ∀ x ∈ nodes (u/v) (3*(q:ℝ)*L)⁻¹ k,
      ∃ z : ℤ, z.natAbs ≤ u.natAbs*(3*q*L)*divisions k + v*((96*L+1)*divisions k) ∧
        x = (z:ℝ) / ((v*(3*q*L)*divisions k : ℕ) : ℝ) := by
  intro x hx
  obtain ⟨⟨i,j⟩,mem,rfl⟩ := Finset.mem_image.mp hx
  simp only [Finset.mem_product,Finset.mem_range,Nat.lt_succ_iff] at mem
  have hi : i ≤ 96*L := by
    refine mem.1.trans (Nat.ceil_le.mpr ?_)
    rw [div_inv_eq_mul]
    push_cast
    linarith [mul_le_mul_of_nonneg_right width (Nat.cast_nonneg L : (0:ℝ) ≤ L)]
  have hj : j ≤ 2*divisions k := mem.2
  have dp : 0 < divisions k := by unfold divisions; positivity
  let b := (i:ℤ)*divisions k + j - divisions k
  have small : b.natAbs ≤ (96*L+1)*divisions k := by
    have t : (i:ℤ)*divisions k ≤ 96*L*(divisions k:ℤ) := by
      exact_mod_cast Nat.mul_le_mul_right (divisions k) hi
    have nn : 0 ≤ (i:ℤ)*divisions k := by positivity
    rw [Nat.add_mul,Nat.one_mul]
    unfold b
    rw [← Int.ofNat_le,Int.natCast_natAbs,abs_le]
    push_cast
    constructor <;> linarith [show (j:ℤ) ≤ 2*divisions k by exact_mod_cast hj,
      (Int.natCast_nonneg j : (0:ℤ) ≤ j)]
  refine ⟨-u*(3*q*L)*divisions k + v*b,?_,?_⟩
  · apply (Int.natAbs_add_le ..).trans
    simp only [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast]
    simpa using Nat.add_le_add_left (Nat.mul_le_mul_left v small)
      (u.natAbs*(3*q*L)*divisions k)
  · unfold b
    push_cast
    field_simp
    ring

private theorem mesh {r h x : ℝ} {k : ℕ} (hh : 0 < h) (hk : 1 ≤ k) (hx : |x| ≤ r) :
    ∃ c : ℝ, |x-c| ≤ h ∧ ∀ θ ∈ Icc (0:ℝ) Real.pi, ∃ φ : ℝ,
      |θ-φ| ≤ (1/k)/8 ∧ c+h*Real.cos φ ∈ nodes r h k := by
  let i := ⌊(x+r)/h⌋₊
  have edge := abs_le.mp hx
  have lo : i*h ≤ x+r := (le_div_iff₀ hh).mp
    (Nat.floor_le (div_nonneg (by linarith) hh.le))
  have hi : x+r < ((i:ℝ)+1)*h := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)
  have index : i ≤ ⌈2*r/h⌉₊ := Nat.floor_le_of_le
    ((div_le_div_of_nonneg_right (by linarith : x+r ≤ 2*r) hh.le).trans (Nat.le_ceil _))
  refine ⟨-r+i*h,abs_le.mpr ⟨by linarith,by linarith⟩,fun θ hθ => ?_⟩
  have pos : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  let D : ℝ := divisions k
  have dp : 0 < D := by unfold D divisions; positivity
  let j := ⌊(Real.cos θ+1)*D⌋₊
  have co := abs_le.mp (Real.abs_cos_le_one θ)
  have a : (j:ℝ)/D ≤ Real.cos θ+1 := (div_le_iff₀ dp).mpr
    (Nat.floor_le (mul_nonneg (by linarith) dp.le))
  have b : Real.cos θ+1 < ((j:ℝ)+1)/D :=
    (lt_div_iff₀ dp).mpr (Nat.lt_floor_add_one _)
  have le : j ≤ 2*divisions k := by
    apply Nat.floor_le_of_le
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) dp.le
  let φ := Real.arccos ((j:ℝ)/D-1)
  have φc : Real.cos φ = (j:ℝ)/D-1 :=
    Real.cos_arccos (by linarith [div_nonneg (Nat.cast_nonneg j) dp.le]) (by linarith)
  have φi : φ ∈ Icc (0:ℝ) Real.pi := ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩
  refine ⟨φ,?_,?_⟩
  · apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    have diff : (θ-φ)^2 ≤ 8*(1/D) := by
      rw [add_div] at b
      rcases le_total θ φ with lt | lt
      · nlinarith [angle hθ φi lt]
      · linarith [angle φi hθ lt,one_div_pos.mpr dp]
    refine diff.trans_eq ?_
    unfold D divisions
    push_cast
    field_simp
    ring
  · rw [φc]
    exact Finset.mem_image.mpr ⟨(i,j),by simp only [Finset.mem_product,Finset.mem_range]; omega,rfl⟩

include a in
/-- All lengths through q and every real shift use exactly the same
nodes. The small coefficient of the unknown real maximum depends
on the angular sampling rate, not the number of repeated factors. -/
theorem sampling {q k : ℕ} {h r S : ℝ} (hl : 0 ≤ L) (hh : 0 < h)
    (thin : 3*h ≤ 1) (scale : q*L*(3*h) ≤ 1) (hk : 1 ≤ k) (hs : 0 ≤ S) :
    Sampling A β q (nodes r h k) r S (2*S) (2*Real.exp (1-k)) := by
  intro n hn y W hw global sampled x hx
  obtain ⟨center,hx',grid⟩ := mesh hh hk hx
  have wp := zero_lt_one.trans_le hw
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_
  intro v hv
  let g : ℂ → E := fun z => chain a β n (z+y) (lift v)
  have hg : Differentiable ℂ g :=
    fun z => ((analytic a β n).comp (differentiable_id.add_const (y:ℂ)) z).clm_apply
      (differentiableAt_const _)
  have eval (t : ℝ) : ‖g t‖ = ‖(word A β (t+y) n).prod v‖ := by
    unfold g
    rw [← Complex.ofReal_add,real_word,lift_norm]
  have b (t : ℝ) : ‖g t‖ ≤ ‖(word A β (t+y) n).prod‖ := by
    rw [eval]
    simpa only [hv,mul_one] using ((word A β (t+y) n).prod.le_opNorm v)
  have edge (z : ℂ) (hz : |z.im| ≤ 1) : ‖g z‖ ≤ Real.exp (q*L) := by
    have e := (chain a β n (z+y)).le_of_opNorm_le
      (height a β n _ (by simpa using hz)) (lift v)
    rw [lift_norm,hv,mul_one] at e
    exact e.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hl))
  rw [← eval]
  refine patch hg hw (by exact_mod_cast hk : (1:ℝ) ≤ k) hs (by positivity) hh thin
    scale (fun t => (b t).trans (global t)) edge center ?_ x hx'
  intro θ ht
  obtain ⟨φ,near,mem⟩ := grid θ ht
  exact ⟨φ,near,(b _).trans (sampled _ mem)⟩

/-- Sampling a level costs a number of starts polynomial in the
one-step log bound and the bit budget for the previous edge bound.
There is no factor of q or of the current digit in this count. -/
theorem finite_mesh {q bits L : ℕ} (ext : Extension A L) {r B S : ℝ}
    (hq : 0 < q) (hl : 1 ≤ L) (width : r*q ≤ 16) (hs : 1 ≤ S)
    (hb : 1 ≤ B) (charge : B ≤ 2^bits) :
    ∃ (grid : Finset ℝ) (ε : ℝ), grid.card ≤ (96*L+1)*(2*divisions (2*bits+4)+1) ∧
      0 ≤ ε ∧ 2*B^2*ε ≤ 1 ∧ Sampling A β q grid r S (2*S) ε := by
  let h := (3*(q:ℝ)*L)⁻¹
  let k := 2*bits+4
  have qp : (1:ℝ) ≤ q := by exact_mod_cast hq
  have lp : (1:ℝ) ≤ L := by exact_mod_cast hl
  have pos : 0 < h := by unfold h; positivity
  have thin : 3*h ≤ 1 := by
    unfold h
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    nlinarith [one_le_mul_of_one_le_of_one_le qp lp]
  have sc : (q:ℝ)*L*(3*h) ≤ 1 := by
    unfold h
    field_simp
    exact le_rfl
  refine ⟨nodes r h k,2*Real.exp (1-k),?_,by positivity,?_,
    sampling ext β (by positivity) pos thin sc (by unfold k; omega) (by linarith)⟩
  · refine (node_count ..).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right ?_ 1))
    rw [Nat.ceil_le]
    unfold h
    rw [div_inv_eq_mul]
    push_cast
    linarith [mul_le_mul_of_nonneg_right width (Nat.cast_nonneg L : (0:ℝ) ≤ L)]
  · have growth : B ≤ Real.exp bits := by
      refine charge.trans ?_
      simpa using (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le bits).trans_eq
        (Real.exp_nat_mul 1 bits).symm
    calc
      _ ≤ 2*(Real.exp bits)^2*(2*Real.exp (1-k)) := by gcongr
      _ = 4*Real.exp (-3) := by
        rw [sq,show 2*(Real.exp bits*Real.exp bits)*(2*Real.exp (1-k)) =
            4*(Real.exp bits*Real.exp bits*Real.exp (1-k)) by ring,
          ← Real.exp_add,← Real.exp_add]
        congr 2
        unfold k
        push_cast
        ring
      _ ≤ 1 := by
        rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
        have b := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 3
        rw [← Real.exp_nat_mul] at b
        norm_num at b
        linarith

/-- One entire nontrivial level with finite string checks. No
sampling inequality or uniform long-product bound is an input. -/
theorem digit_box {q b c d bits L : ℕ} (ext : Extension A L)
    {r t B S : ℝ} (p u v z : ℤ)
    (len : d*b+c = q) (pos : 0 < q) (bez : p*u - q*v = 1)
    (drift : |(q:ℝ)*β-p| ≤ 1/q) (radius : 2/(q:ℝ) ≤ r)
    (room : r + |(q:ℝ)*β-p| + d*|(b:ℝ)*β-z| ≤ t)
    (major : Box A β b t B) (minor : Box A β c t B)
    (hl : 1 ≤ L) (width : r*q ≤ 16) (hs : 1 ≤ S)
    (hb : 1 ≤ B) (charge : B ≤ 2^bits) :
    ∃ grid : Finset ℝ, grid.card ≤ (96*L+1)*(2*divisions (2*bits+4)+1) ∧
      ((∀ x ∈ grid, Check S ((tiles A β x (digit b c d ++ digit b c d)).map List.prod)) →
        Box A β q r (2*(2*S)*B)) := by
  obtain ⟨grid,ε,card,he,small,sample⟩ :=
    finite_mesh β ext pos hl width hs hb charge
  exact ⟨grid,card,fun checks => Box.step len pos bez drift radius room major minor
    (by linarith) he small sample checks⟩

end ThreeBody.ReturnMesh

module

public import ThreeBody.EndpointArea
public import ThreeBody.PredictionDrift
public import ThreeBody.EndpointLeaf
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-113. A complex radius for the actual iterate from real chord
tests. Bound displacement, not absolute size, before the next square. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDisk
open BlockArc BlockLearn PredictionTarget Metric Set
open Chart (CZ embed)

structure Disk (f : CZ → CZ) (x : CZ) (r B : ℝ) : Prop where
  hol : AnalyticOnNhd ℂ f (closedBall x r)
  size : ∀ y ∈ closedBall x r, ‖f y - f x‖ ≤ B

structure Fits (r B a : ℝ) : Prop where
  pos : 0 < a
  half : 2*a ≤ r
  tail : 2*B*(a/r)^2 ≤ a

variable {r B a L h : ℝ} {f : CZ → CZ} {x : CZ}

theorem Fits.radius (s : Fits r B a) : 0 < r := by linarith [s.pos,s.half]

theorem Disk.error (d : Disk f x r B) (s : Fits r B a)
    {v : CZ} (hv : ‖v‖ ≤ a) :
    ‖f (x+v) - f x - fderiv ℂ f x v‖ ≤ a := by
  have hr := s.radius
  have hx := mem_closedBall_self (x := x) hr.le
  have hb := (norm_nonneg _).trans (d.size x hx)
  have hol : AnalyticOnNhd ℂ (fun y => f y - f x) (closedBall x r) :=
    fun y hy => (d.hol y hy).sub analyticAt_const
  have t := quadratic_tail hr hb hol d.size (div_pos s.pos hr)
    (by rw [div_le_iff₀ hr]; linarith [s.half])
    (v := v) (by rwa [div_mul_cancel₀ _ hr.ne'])
  have eq := ((d.hol x hx).differentiableAt.hasFDerivAt.sub_const (f x)).fderiv
  simpa only [eq,sub_self,sub_zero] using t.trans s.tail

def gain (L : ℝ) := 2*(L+1)+1

/-- The test is on real displacements only. Its scale can be much
smaller than the complex reserve. -/
theorem Disk.reset (d : Disk f x r B) (s : Fits r B h) (hl : 0 ≤ L)
    (chord : ∀ v : Z, ‖v‖ ≤ 1 → ‖f (x + (h:ℂ) • embed v) - f x‖ ≤ L*h) :
    ‖fderiv ℂ f x‖ ≤ 2*(L+1) := by
  have real (v : Z) (hv : ‖v‖ ≤ 1) : ‖fderiv ℂ f x (embed v)‖ ≤ L+1 := by
    have hh := s.pos
    have e := d.error s (v := (h:ℂ) • embed v) (by
      rw [norm_smul,Chart.norm_embed,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
      exact mul_le_of_le_one_right hh.le hv)
    rw [map_smul,norm_sub_rev] at e
    have t := (norm_le_norm_sub_add _ _).trans (add_le_add e (chord v hv))
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh] at t
    exact le_of_mul_le_mul_left (by linarith) hh
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun w hw => ?_
  let u : Z := fun i => (w i).re
  let v : Z := fun i => (w i).im
  have split : w = embed u + Complex.I • embed v := by
    funext i; simp [u,v,smul_eq_mul,mul_comm Complex.I]
  have bound (i) := (norm_le_pi_norm w i).trans_eq hw
  have hu : ‖u‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
    (Complex.abs_re_le_norm _).trans (bound i)
  have hv : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
    (Complex.abs_im_le_norm _).trans (bound i)
  rw [split,map_add,map_smul]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,Complex.norm_I,one_mul]
  linarith [real u hu,real v hv]

theorem Disk.move (d : Disk f x r B) (s : Fits r B a) (hl : 0 ≤ L)
    (lin : ‖fderiv ℂ f x‖ ≤ 2*(L+1)) {y : CZ} (hy : y ∈ closedBall x a) :
    AnalyticAt ℂ f y ∧ ‖f y - f x‖ ≤ gain L * a := by
  have hv := mem_closedBall_iff_norm.mp hy
  have e := d.error s hv
  rw [add_sub_cancel] at e
  refine ⟨d.hol y (closedBall_subset_closedBall (by linarith [s.pos,s.half]) hy),?_⟩
  have t := ((fderiv ℂ f x).le_opNorm _).trans
    (mul_le_mul lin hv (norm_nonneg _) (by positivity))
  unfold gain
  exact (norm_le_norm_sub_add _ _).trans (by linarith)

structure Scales (n : ℕ) where
  L : ℝ
  h : ℝ
  r : ℕ → ℝ
  B : ℕ → ℝ
  pos : 0 ≤ L
  probe : ∀ j ≤ n, Fits (r j) (B j) h
  left : ∀ j < n, Fits (r j) (B j) (r (j+1))
  right : ∀ j < n, Fits (r j) (B j) (gain L * r (j+1))
  next : ∀ j < n, gain L * (gain L * r (j+1)) ≤ B (j+1)

/- Outer and inner predicates can be supplied directly by the real
tables. Only the base correction is evaluated at complex arguments. -/
structure Gates (n : ℕ) (s : Scales n) (E I : ℕ → Set Z)
    (S : ℕ → Z → Z → Prop) : Prop where
  inside : ∀ j ≤ n, I j ⊆ E j
  nest : ∀ j < n, E (j+1) ⊆ I j
  mid : ∀ j < n, ∀ x ∈ E (j+1), ∀ y, S j x y → y ∈ I j
  join : ∀ j < n, ∀ x ∈ E (j+1), ∀ y z, S j x y → S j y z → S (j+1) x z
  room : ∀ j ≤ n, ∀ x ∈ I j, ∀ v : Z, ‖v‖ ≤ 1 → x + s.h • v ∈ E j
  pairs : ∀ j ≤ n, ∀ x ∈ I j, ∀ v : Z, ‖v‖ ≤ 1 →
    ∀ y z, S j (x+s.h • v) y → S j x z → ‖y-z‖ ≤ s.L*s.h

variable {n : ℕ} {s : Scales n} {E I : ℕ → Set Z} {S : ℕ → Z → Z → Prop}

def block {X : Type} (a : X → X) (j : ℕ) := a^[2^j]

theorem square {X : Type} (a : X → X) (j : ℕ) :
    block a (j+1) = block a j ∘ block a j := by
  rw [block,pow_succ,mul_two,Function.iterate_add]; rfl

@[simp] theorem base {X : Type} (a : X → X) : block a 0 = a := by simp [block]

theorem Gates.prove (g : Gates n s E I S) (A : Z → Z) (F : CZ → CZ)
    (start : ∀ x ∈ E 0, S 0 x (A x) ∧ F (embed x) = embed (A x) ∧
      Disk F (embed x) (s.r 0) (s.B 0)) :
    ∀ j ≤ n, ∀ x ∈ E j, S j x (block A j x) ∧
      block F j (embed x) = embed (block A j x) ∧
      Disk (block F j) (embed x) (s.r j) (s.B j) := by
  intro j hj
  induction j with
  | zero => simpa only [base] using start
  | succ j ih =>
    have lt : j < n := hj
    have prev := ih lt.le
    have atInner (z : Z) (hz : z ∈ I j) := prev z (g.inside j lt.le hz)
    have lin (z : Z) (hz : z ∈ I j) :
        ‖fderiv ℂ (block F j) (embed z)‖ ≤ 2*(s.L+1) := by
      have p := atInner z hz
      apply p.2.2.reset (s.probe j lt.le) s.pos
      intro v hv
      have q := prev _ (g.room j lt.le z hz v hv)
      have eq : embed z + (s.h:ℂ) • embed v = embed (z+s.h • v) := by
        funext i; simp
      rw [eq,q.2.1,p.2.1,← Chart.embed_sub,Chart.norm_embed]
      exact g.pairs j lt.le z hz v hv _ _ q.1 p.1
    intro z hz
    have h₁ := g.nest j lt hz
    have p := atInner z h₁
    have h₂ := g.mid j lt z hz _ p.1
    have q := atInner _ h₂
    rw [square,square,Function.comp_apply,Function.comp_apply,p.2.1]
    refine ⟨g.join j lt z hz _ _ p.1 q.1,q.2.1,?_⟩
    have left {y} := p.2.2.move (s.left j lt) s.pos (lin z h₁) (y := y)
    have right {y} := q.2.2.move (s.right j lt) s.pos (lin _ h₂) (y := y)
    have step (y) (hy : y ∈ closedBall (embed z) (s.r (j+1))) :=
      right (y := block F j y) (mem_closedBall_iff_norm.mpr (by
        rw [← p.2.1]; exact (left hy).2))
    refine ⟨fun y hy => (step y hy).1.comp (left hy).1,fun y hy => ?_⟩
    rw [Function.comp_apply,Function.comp_apply,p.2.1]
    exact (step y hy).2.trans (s.next j lt)

end ThreeBody.EndpointDisk

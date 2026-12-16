module

public import ThreeBody.CouplingIntegral
public import ThreeBody.CouplingForce
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Iterate whole velocity functions, starting from free motion. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Escape.Coupling
open Set Filter Topology Metric MeasureTheory

def pos (u : ℝ → V) (t : ℝ) := (1+t)⁻¹ • (start + prim u t)
def acc (z : ℂ) (u : ℝ → V) (t : ℝ) := ((1+t)^2)⁻¹ • z • F (pos u t)
def step (z : ℂ) (u : ℝ → V) (t : ℝ) := free + prim (acc z u) t
def iterate : ℕ → ℂ → ℝ → V
  | 0, _ => fun _ => free
  | n+1, z => step z (iterate n z)

def velocity (z : ℂ) (t : ℝ) := limUnder atTop fun n => iterate n z t

structure Good (u : ℝ → V) : Prop where
  cont : ContinuousOn u ray
  tube : ∀ t ≥ 0, Tube (u t)

structure Regular (u : ℝ → V) : Prop where
  cont : ContinuousOn u ray
  safe : ∀ t ≥ 0, Safe (pos u t)
  bound : ∀ t ≥ 0, ‖u t‖ ≤ 10

variable {u v : ℝ → V} {z : ℂ} {t : ℝ}

theorem normD (hz : z ∈ D) : ‖z‖ ≤ 2 := by simpa [D, mem_ball] using (mem_ball.mp hz).le

theorem pos_cont (h : ContinuousOn u ray) : ContinuousOn (pos u) ray := by
  have hc := prim_cont h
  unfold pos
  fun_prop (disch := intro t ht; have : 0 ≤ t := ht; positivity)

private theorem axis_near {w : ℝ → ℂ} {a b : ℝ} (hw : ContinuousOn w ray)
    (hb : ∀ s ≥ 0, ‖w s-a‖ ≤ b) (ht : 0 ≤ t) :
    ‖(1+t)⁻¹ • ((1:ℂ)+prim w t)-↑(1+(a-1)*(t/(1+t)):ℝ)‖ ≤ b*(t/(1+t)) := by
  have aux : ‖prim w t-t • (a:ℂ)‖ ≤ b*t := by
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := t) (f := fun s => w s-(a:ℂ)) (C := b)
      (fun s hs => hb s (by rw [uIoc_of_le ht] at hs; exact hs.1.le))
    rw [intervalIntegral.integral_sub (onArc hw le_rfl ht) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, abs_of_nonneg ht] at hi
    exact hi
  have eq : (1+t)⁻¹ • ((1:ℂ)+prim w t)-↑(1+(a-1)*(t/(1+t)):ℝ) =
      (1+t)⁻¹ • (prim w t-t • (a:ℂ)) := by
    have nz : (1:ℂ)+t ≠ 0 := by exact_mod_cast (show (1:ℝ)+t ≠ 0 by positivity)
    simp only [Complex.real_smul]
    push_cast
    field_simp
    ring
  rw [eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left aux (by positivity : 0 ≤ (1+t)⁻¹)).trans_eq (by ring)

theorem Good.near (h : Good u) (ht : 0 ≤ t) : Near (pos u t) (t/(1+t)) := by
  have a := axis_near (a:=3) (b:=1) h.cont.fst (fun s hs => by
    simpa using (h.tube s hs).1) ht
  have b := axis_near (a:=7) (b:=2) h.cont.snd (fun s hs => by
    simpa using (h.tube s hs).2) ht
  have i := onArc h.cont le_rfl ht
  have x : prim (fun s => (u s).1) t = (prim u t).1 :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).intervalIntegral_comp_comm i
  have y : prim (fun s => (u s).2) t = (prim u t).2 :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).intervalIntegral_comp_comm i
  rw [x] at a
  rw [y] at b
  norm_num at a b
  exact ⟨by simpa [pos,start] using a, by simpa [pos,start] using b⟩

theorem frac (ht : 0 ≤ t) : t/(1+t) ∈ Icc (0:ℝ) 1 :=
  ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

theorem Good.safe (h : Good u) (ht : 0 ≤ t) : Safe (pos u t) :=
  (near_bounds (frac ht) (h.near ht)).1

theorem Good.reg (h : Good u) : Regular u :=
  ⟨h.cont, fun _ ht => h.safe ht, fun _ ht => (h.tube _ ht).safe.size⟩

theorem Regular.cont_acc (h : Regular u) (z : ℂ) : ContinuousOn (acc z u) ray := by
  have hc : ContinuousOn (fun t => F (pos u t)) ray :=
    fun t ht => (h.safe t ht).diff.continuousAt.comp_continuousWithinAt (pos_cont h.cont t ht)
  unfold acc
  fun_prop (disch := intro t ht; have : 0 ≤ t := ht; positivity)

theorem Good.bounds (h : Good u) (hz : z ∈ D) (ht : 0 ≤ t) :
    ‖(acc z u t).1‖ ≤ 4/(1+4*t)^2 ∧ ‖(acc z u t).2‖ ≤ 8/(1+4*t)^2 := by
  obtain ⟨_,x,y⟩ := near_bounds (frac ht) (h.near ht)
  have b (w : ℂ) (k : ℝ) (hw : ‖w‖ ≤ k/(1+3*(t/(1+t)))^2) :
      ‖((1+t)^2)⁻¹ • z • w‖ ≤ 2*k/(1+4*t)^2 := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (normD hz) hw (norm_nonneg _) (by norm_num))
      (by positivity : 0 ≤ ((1+t)^2)⁻¹)).trans_eq ?_
    field_simp
    ring
  constructor
  · exact (b _ _ x).trans_eq (by norm_num)
  · exact (b _ _ y).trans_eq (by norm_num)

theorem Good.bound (h : Good u) (hz : z ∈ D) (ht : 0 ≤ t) :
    ‖acc z u t‖ ≤ 8/(1+t)^2 := by
  have a := h.bounds hz ht
  rw [Prod.norm_def]
  exact max_le (a.1.trans (by gcongr <;> linarith)) (a.2.trans (by gcongr; linarith))

theorem impulse_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {w : ℝ → E} {b k : ℝ} (hk : 0 < k) (hb : 0 ≤ b)
    (h : ∀ s ≥ 0, ‖w s‖ ≤ k*b/(1+k*s)^2) (ht : 0 ≤ t) : ‖prim w t‖ ≤ b := by
  have hi : IntervalIntegrable (fun s => k*b/(1+k*s)^2) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    fun_prop (disch := intro s hs; have := hs.1; positivity)
  apply (intervalIntegral.norm_integral_le_of_norm_le ht
    (Eventually.of_forall fun s hs => h s hs.1.le) hi).trans
  have d (s : ℝ) (hs : s ∈ uIcc 0 t) :
      HasDerivAt (fun r => 0 - (-k*b)*r/(1+k*r)) (k*b/(1+k*s)^2) s := by
    rw [uIcc_of_le ht] at hs
    simpa only [neg_mul, neg_neg] using impulse_deriv 0 (-k*b) k hk.le hs.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d hi]
  field_simp
  linarith

theorem Good.next (h : Good u) (hz : z ∈ D) : Good (step z u) := by
  refine ⟨continuousOn_const.add (prim_cont (h.reg.cont_acc z)), fun t ht => ?_⟩
  have i := onArc (h.reg.cont_acc z) le_rfl ht
  have a : prim (fun s => (acc z u s).1) t = (prim (acc z u) t).1 :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).intervalIntegral_comp_comm i
  have b : prim (fun s => (acc z u s).2) t = (prim (acc z u) t).2 :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).intervalIntegral_comp_comm i
  simp only [Tube, step, free, Prod.fst_add, Prod.snd_add, add_sub_cancel_left, ← a, ← b]
  exact ⟨impulse_le (k:=4) (by norm_num) zero_le_one (fun s hs => by simpa using (h.bounds hz hs).1) ht,
    impulse_le (k:=4) (by norm_num) (by norm_num) (fun s hs => by norm_num; exact (h.bounds hz hs).2) ht⟩

theorem good (n : ℕ) (hz : z ∈ D) : Good (iterate n z) := by
  induction n with
  | zero => exact ⟨continuousOn_const,fun _ _ => by norm_num [iterate,free,Tube]⟩
  | succ n ih => exact ih.next hz

theorem pos_holo {w : ℂ → ℝ → V} (h : ∀ z ∈ D, Good (w z))
    (d : ∀ t ≥ 0, DifferentiableOn ℂ (fun z => w z t) D) (ht : 0 ≤ t) :
    DifferentiableOn ℂ (fun z => pos (w z) t) D := by
  have a := prim_holo (fun z hz => (h z hz).cont) d
    (fun z hz s hs => ((h z hz).tube s hs).safe.size) ht
  exact ((differentiableOn_const start).add a).const_smul (1+t)⁻¹

theorem holo (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    DifferentiableOn ℂ (fun z => iterate n z t) D := by
  induction n generalizing t with
  | zero => exact differentiableOn_const _
  | succ n ih =>
    have d (s : ℝ) (hs : 0 ≤ s) :
        DifferentiableOn ℂ (fun z => acc z (iterate n z) s) D := by
      have p := pos_holo (fun _ hz => good n hz) ih hs
      have f : DifferentiableOn ℂ (fun z => F (pos (iterate n z) s)) D :=
        fun z hz => DifferentiableAt.comp_differentiableWithinAt (g := F) z
          ((good n hz).safe hs).diff (p z hz)
      exact (differentiableOn_id.smul f).const_smul ((1+s)^2)⁻¹
    exact (differentiableOn_const free).add (prim_holo
      (fun z hz => (good n hz).reg.cont_acc z) d (fun z hz s hs =>
        ((good n hz).bound hz hs).trans (div_le_self (by norm_num)
          (one_le_pow₀ (by linarith)))) ht)

end ThreeBody.Escape.Coupling

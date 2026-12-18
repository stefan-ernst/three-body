module
public import ThreeBody.BlockPropagate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-70. The reference is made only of exact single-cell Taylor
coefficients and their exact launch derivatives. The tail assumptions
below quantify over one cell, never a pair of dates or any learner. -/
@[expose] public section
noncomputable section
namespace ThreeBody.BlockLearn.Form
open BlockArc BlockCheck Chart MvPolynomial

variable {c : Setup}
abbrev Variation (c : Setup) := c.Key → Coord → ℝ → ℝ
def path (F : c.Data) (i : ℕ) (l : Coord) (d : Fin (c.D+1)) :=
  MvPolynomial.eval (F.mesh i) (F.localPoly d l)
def tangent (V : Variation c) (i : ℕ) (l b : Coord) (d : Fin (c.D+1)) :=
  V (Setup.address c.n i,some d,l) b 0

def reference (F : c.Data) (V : Variation c) : Jets where
  a l := C (F.mesh 0 l)
  z j l := series src (path F j l)
  U t i := Matrix.of fun l b => series t (tangent V i l b)

def Jets.inverse (g : Jets) (j : ℕ) : Mat :=
  BlockVolume.multiplier g.a (g.z j) • (g.U src j).adjugate

def Jets.transportError (g : Jets) (q : Query) (a : ℚ) (j : ℕ) (l b : Coord) :=
  rat a * pderiv src (g.inverse j l b) + ∑ k, g.inverse j l k * g.A q j k b

def rate (c : Setup) : ℚ := 2^c.depth

/-- Single-cell analytic majorants. `H` includes conversion from
local coordinates to physical time. The nonlinear remainder is
required for all small radii, independently of the certificate. -/
structure Local (F : c.Data) (V : Variation c) (q : Query) (H : ℝ) : Prop where
  size : 3 ≤ H
  masses : ∀ i, |(q.m i:ℝ)| ≤ H
  start : ∀ i, |F.mesh 0 i| ≤ H
  state : ∀ j < 2^c.n, ∀ l, jet ((reference F V).z j l) ≤ H
  fundamental : ∀ t, ∀ i < 2^c.n, ∀ l b, jet ((reference F V).U t i l b) ≤ H
  join : ∀ j, j+1 < 2^c.n → ∀ l b,
    |ends (tangent V j l b) 1 - ends (tangent V (j+1) l b) 0| ≤ H * ulp c.D
  ode : ∀ j < 2^c.n, ∀ l, let g := reference F V
    mass (rat q.σ * field (rat ∘ q.m) (g.z j) l - rat (rate c) * pderiv src (g.z j l)) ≤
      H * ulp c.D
  quadratic : ∀ j < 2^c.n, ∀ l, ∀ r : ℚ, |(r:ℝ)| ≤ 1 → let g := reference F V
    mass (rat q.σ * field (rat ∘ q.m) (fun b => g.z j b + rat r * X (err b)) l -
      rat q.σ * field (rat ∘ q.m) (g.z j) l - ∑ b, g.A q j l b * (rat r * X (err b))) ≤ H * (r:ℝ)^2
  transport : ∀ j < 2^c.n, ∀ l b,
    mass ((reference F V).transportError q (rate c) j l b) ≤ H * ulp c.D
  inverse : ∀ j < 2^c.n, ∀ l b,
    mass ((reference F V).diagonal j l b) ≤ H * ulp c.D

variable {F : c.Data} {V : Variation c} {q : Query} {H : ℝ}

theorem state_join (h : F.Bounds q) (j : ℕ) (hj : j+1 < 2^c.n) (l : Coord) :
    |ends (path F j l) 1 - ends (path F (j+1) l) 0| ≤ ulp (12*c.u) := by
  have ht (i) : F.tube i (F.mesh i) := by
    rw [Setup.Data.tube,sub_self,norm_zero]; exact (ulp_pos _).le
  obtain ⟨z,e,eq⟩ := h.cell j (by omega) _ (ht j)
  obtain ⟨w,f,ew⟩ := h.cell (j+1) hj _ (ht _)
  have start : ends (path F (j+1) l) 0 = F.mesh (j+1) l := by
    rw [ends,Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,zero_pow (Nat.succ_ne_zero _),
      mul_zero,Finset.sum_const_zero,add_zero]
    exact (ew 0 l).symm.trans (f.start l)
  have tail := e.tail l c.D
  rw [h.along j 1 hj.le,← Fin.sum_univ_eq_sum_range] at tail
  rw [start,ends]
  simp only [one_pow,mul_one,path,← eq]
  refine tail.trans ?_
  rw [show 12*c.u = 6*(2*c.u) by omega]
  exact (le_add_of_nonneg_left (ulp_pos c.D).le).trans h.tail

def error (F : c.Data) (H : ℝ) :=
  max (ulp c.D) (max (loss c.D (2*ulp (10*c.u)) (ulp (12*c.u)))
    (loss c.D (4*ulp (10*c.u)/c.stepSize + F.J*c.stepSize) (H*ulp c.D)))

theorem close (h : F.Bounds q) (hv : F.Variation V) (loc : Local F V q H)
    (hu : 0 < c.u) (apart : ∀ i j, i ≠ j → 0 < q.square i j) :
    Close c.n q (error F H) (H+error F H) (learned c q) (reference F V) := by
  have hE : 0 ≤ error F H := (ulp_pos _).le.trans (le_max_left _ _)
  have hB : 1 ≤ H+error F H := by linarith [loc.size]
  refine ⟨hE,by linarith [loc.size],fun i => ?_,fun i => ?_,fun j hj l => ?_,
    fun t i hi l b => ?_⟩
  · rw [jet_rat]; exact (loc.masses i).trans (le_add_of_nonneg_right hE)
  · refine Near.input hE hB (add_le_add_left (by exact (jet_C _).le.trans (loc.start i)) _) ?_
    change jet (C (launch q c.D i:ℝ) - C (F.mesh 0 i)) ≤ _
    rw [← map_sub,jet_C,h.initial]
    exact (launch_error q c.D apart i).trans (le_max_left _ _)
  · refine Near.input hE hB (add_le_add_left (loc.state j hj l) _) ?_
    exact (repaired (s := fun d => Setup.column (d,l) (c.batch q).center)
      (v := fun j => path F j l) (mul_nonneg (by norm_num) (ulp_pos _).le) (ulp_pos _).le
      (fun j hj d => Setup.state_column h hu apart (d,l) j hj)
      (fun j hj => state_join h j hj l) src j hj).trans
        ((le_max_left _ _).trans (le_max_right _ _))
  · refine Near.input hE hB (add_le_add_left (loc.fundamental t i hi l b) _) ?_
    have p := ulp_pos (10*c.u)
    have ps : 0 < c.stepSize := ulp_pos _
    have hJ := h.slack.growth
    have hH : 0 ≤ H := by linarith [loc.size]
    exact (repaired (s := fun d => (c.batch q).slopeColumn (d,l) b)
      (v := fun j => tangent V j l b)
      (E := 4*ulp (10*c.u)/c.stepSize + F.J*c.stepSize) (by positivity)
      (mul_nonneg hH (ulp_pos _).le) (fun j _ d => Setup.tangent_column h hu apart hv (d,l) b j)
      (fun j hj => loc.join j hj l b) t i hi).trans
        ((le_max_right _ _).trans (le_max_right _ _))

theorem target_const (i : ℕ) (l b : Coord) :
    pderiv src ((reference F V).U dst i l b) = 0 := by
  simp [reference,series,map_sum,pderiv_X_of_ne (show dst ≠ src by decide)]

theorem factor_backward (g : Jets) (q : Query) (a : ℚ) (i j : ℕ) (l b : Coord)
    (h : ∀ k, pderiv src (g.U dst i l k) = 0) :
    g.backward q a i j l b = ∑ k, g.U dst i l k * g.transportError q a j k b := by
  have eq (b) : g.K dst i j l b = ∑ k, g.U dst i l k * g.inverse j k b :=
    Matrix.mul_apply ..
  simp only [Jets.backward,eq,map_sum,pderiv_mul,h,zero_mul,zero_add,Jets.transportError,
    mul_add,Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_mul]
  apply congrArg₂ (· + ·)
  · exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_assoc ..

theorem Local.backward (loc : Local F V q H) {i j : ℕ} (hi : i < 2^c.n) (hj : j < 2^c.n)
    (l b : Coord) : mass ((reference F V).backward q (rate c) i j l b) ≤
      many Coord (H * (H * ulp c.D)) := by
  rw [factor_backward _ _ _ _ _ _ _ (target_const _ _)]
  refine (mass_sum _ _).trans ((Finset.sum_le_card_nsmul _ _ (H*(H*ulp c.D)) ?_).trans
    (by simp [many]))
  intro k _
  exact (mass_mul _ _).trans (mul_le_mul ((value_le _).trans (loc.fundamental _ _ hi _ _))
    (loc.transport _ hj _ _) (mass_nonneg _) (by linarith [loc.size]))

theorem Local.defect (loc : Local F V q H) {j : ℕ} (hj : j < 2^c.n) (l : Coord)
    {r : ℚ} (hr : |(r:ℝ)| ≤ 1) :
    mass ((reference F V).defect q (rate c) r j l) ≤ H*(r:ℝ)^2 + H*ulp c.D := by
  have e (x y z w : P) : x-z-w = x-y-w+(y-z) := by ring
  unfold Jets.defect
  rw [e _ (rat q.σ * field (rat ∘ q.m) ((reference F V).z j) l)]
  exact (mass_add _ _).trans (add_le_add (loc.quadratic j hj l r hr) (loc.ode j hj l))

end ThreeBody.BlockLearn.Form

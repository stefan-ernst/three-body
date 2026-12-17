module

public import EulerTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Finite recovery of the selected real branch from its elementary
late-time enclosure. Explicit Euler with negative time steps. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Foundation.EulerTail.Back
open Space (Triple3)
open Space.Newton Real Set

variable {t h r : ℝ} {P Q : Triple3}

theorem floor_of_near (ht : 0 ≤ t) (near : ‖P-X t‖ ≤ 1/1000) :
    Apart P (99/100) := by
  have b : ‖P-base t‖ ≤ 1/500 := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (X t) _).trans
    linarith [(approach ht).1,amp_le ht]
  exact ((clear t).weaken (by norm_num : (99:ℝ)/100+2*(1/500) ≤ 1)).move b

theorem floor_exact (ht : 0 ≤ t) : Apart (X t) (99/100) :=
  floor_of_near ht (by norm_num)

theorem lip (hp : Apart P (99/100)) (hq : Apart Q (99/100)) :
    ‖M.accel P-M.accel Q‖ ≤ 25*‖P-Q‖ :=
  (accel_lip M (by norm_num) hp hq le_rfl).trans
    (mul_le_mul_of_nonneg_right (by norm_num [rate,M,Masses.total]) (norm_nonneg _))

theorem acc (ht : 0 ≤ t) : ‖M.accel (X t)‖ ≤ 2 := by
  have b := lip (floor_exact ht) ((clear t).weaken (by norm_num))
  have a := norm_le_norm_sub_add (M.accel (X t)) (M.accel (base t))
  rw [circular] at a b
  rw [show ‖line (-e t)‖ = 1 by simp [line,Prod.norm_def,(axes t).1]] at a
  linarith [(approach ht).1,amp_le ht]

theorem deriv (ht : 0 ≤ t) :
    HasDerivAt X (V t) t ∧ HasDerivAt V (M.accel (X t)) t :=
  ((solves_iff M _ _ _).mp solves t ht).2

private theorem chord {x v : ℝ → Triple3} (d : ∀ u ≥ 0, HasDerivAt x (v u) u)
    (b : ∀ u ≥ 0, ‖v u‖ ≤ 2) {s : ℝ} (hs : 0 ≤ s) (st : s ≤ t) :
    ‖x s-x t‖ ≤ 2*(t-s) := by
  rw [norm_sub_rev]
  exact norm_image_sub_le_of_norm_deriv_le_segment'
    (fun u hu => (d u (hs.trans hu.1)).hasDerivWithinAt)
    (fun u hu => b u (hs.trans hu.1)) t ⟨st,le_rfl⟩

private theorem localError {x v : ℝ → Triple3} (d : ∀ u ≥ 0, HasDerivAt x (v u) u)
    (hh : 0 ≤ h) (ht : 0 ≤ t-h) (b : ∀ u ∈ Icc (t-h) t, ‖v u-v t‖ ≤ r*h) :
    ‖(x t-h • v t)-x (t-h)‖ ≤ r*h^2 := by
  let f := fun u => x u-u • v t
  have df : ∀ u ∈ Icc (t-h) t, HasDerivWithinAt f (v u-v t) (Icc (t-h) t) u := by
    intro u hu
    have a := (d u (ht.trans hu.1)).sub ((hasDerivAt_id' u).smul_const (v t))
    rw [one_smul] at a
    exact a.hasDerivWithinAt
  have a := norm_image_sub_le_of_norm_deriv_le_segment' df
    (fun u hu => b u ⟨hu.1,hu.2.le⟩) t ⟨by linarith,le_rfl⟩
  rw [show x t-h • v t-x (t-h) = f t-f (t-h) by unfold f; module]
  exact a.trans_eq (by ring)

abbrev State := Triple3 × Triple3
def step (h : ℝ) (z : State) : State :=
  (z.1-h • z.2, z.2-h • M.accel z.1)

def Near (z : State) (t r : ℝ) : Prop :=
  ‖z.1-X t‖ ≤ r ∧ ‖z.2-V t‖ ≤ 5*r

/-- An admissible numerical step includes force and arithmetic errors. -/
def Follows (h : ℝ) (z w : State) : Prop := ‖w-step h z‖ ≤ h^2

theorem advance {z w : State} (hh : 0 ≤ h) (ht : 0 ≤ t-h) (small : r ≤ 1/1000)
    (a : Near z t r) (b : Follows h z w) :
    Near w (t-h) ((1+5*h)*r+12*h^2) := by
  have tp : 0 ≤ t := by linarith
  have x := localError (x:=X) (v:=V) (r:=2) (fun _ hu => (deriv hu).1) hh ht (by
    intro u hu
    apply (chord (x:=V) (v:=fun s => M.accel (X s)) (fun _ hs => (deriv hs).2)
      (fun _ hs => acc hs) (ht.trans hu.1) hu.2).trans
    linarith [hu.1])
  have v := localError (x:=V) (v:=fun s => M.accel (X s)) (r:=50)
    (fun _ hu => (deriv hu).2) hh ht (by
      intro u hu
      have hu0 := ht.trans hu.1
      apply (lip (floor_exact hu0) (floor_exact tp)).trans
      linarith [chord (x:=X) (v:=V) (fun _ hs => (deriv hs).1)
        (fun _ hs => (bounded hs).2) hu0 hu.2,hu.1])
  have g := lip (floor_of_near tp (a.1.trans small)) (floor_exact tp)
  have round : ‖w.1-(step h z).1‖ ≤ h^2 ∧ ‖w.2-(step h z).2‖ ≤ h^2 := by
    rwa [Follows,Prod.norm_def,max_le_iff] at b
  have diff (A B C D : Triple3) :
      ‖(A-h • B)-(C-h • D)‖ ≤ ‖A-C‖+h*‖B-D‖ := by
    rw [sub_sub_sub_comm,← smul_sub]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_smul,Real.norm_of_nonneg hh])
  constructor
  · apply (norm_sub_le_norm_sub_add_norm_sub _ (step h z).1 _).trans
    apply (add_le_add round.1 (norm_sub_le_norm_sub_add_norm_sub _ (X t-h • V t) _)).trans
    simp only [step]
    linarith [diff z.1 z.2 (X t) (V t),a.1,mul_le_mul_of_nonneg_left a.2 hh,sq_nonneg h]
  · apply (norm_sub_le_norm_sub_add_norm_sub _ (step h z).2 _).trans
    apply (add_le_add round.2
      (norm_sub_le_norm_sub_add_norm_sub _ (V t-h • M.accel (X t)) _)).trans
    simp only [step]
    linarith [diff z.2 (M.accel z.1) (V t) (M.accel (X t)),a.2,
      mul_le_mul_of_nonneg_left (g.trans (mul_le_mul_of_nonneg_left a.1 (by norm_num))) hh,
      sq_nonneg h]

def seed (s : ℝ) : State := (trial s,speed s)
def state (s : ℝ) : State := (X s,V s)

theorem Near.weaken {z : State} {s : ℝ} (a : Near z t r) (le : r ≤ s) :
    Near z t s :=
  ⟨a.1.trans le,a.2.trans (mul_le_mul_of_nonneg_left le (by norm_num))⟩

def Safe (z : State) : Prop := ‖z‖ ≤ 3 ∧ Apart z.1 (99/100)

theorem Near.safe {z : State} (a : Near z t r) (ht : 0 ≤ t) (small : r ≤ 1/1000) :
    Safe z := by
  refine ⟨?_,floor_of_near ht (a.1.trans small)⟩
  rw [Prod.norm_def,max_le_iff]
  exact ⟨(norm_le_norm_sub_add _ (X t)).trans (by linarith [a.1,(bounded ht).1]),
    (norm_le_norm_sub_add _ (V t)).trans (by linarith [a.2,(bounded ht).2])⟩

variable {p D N : ℕ}

/-- `D` is the extra future interval. The same proof allows any mesh
with the stated step bound, including an inexact terminal readout. -/
structure Mesh (p D N : ℕ) (h : ℝ) : Prop where
  pos : 0 < h
  span : N*h = (D:ℝ)
  fine : h ≤ exp (-(p:ℝ)-5*D)/1000000

def radius (p D : ℕ) (s h : ℝ) := exp (-(p:ℝ)-5*D+5*s)/1000 - 3*h

theorem start {z : State} (m : Mesh p D N h) (lateEnough : (p:ℝ) ≤ 6*t+D)
    (init : ‖z-seed (t+D)‖ ≤ h) : Near z (t+D) (radius p D 0 h) := by
  have e : Future.W (t+D) ≤ exp (-(p:ℝ)-5*D) := exp_le_exp.mpr (by linarith)
  have x : ‖z.1-trial (t+D)‖ ≤ h := (norm_fst_le _).trans init
  have v : ‖z.2-speed (t+D)‖ ≤ h := (norm_snd_le _).trans init
  obtain ⟨a,b⟩ := forecast (t+D)
  rw [norm_sub_rev] at a b
  unfold R at a b
  simp only [radius,mul_zero,add_zero]
  constructor
  · apply (norm_sub_le_norm_sub_add_norm_sub _ (trial (t+D)) _).trans
    linarith [m.fine,m.pos]
  · apply (norm_sub_le_norm_sub_add_norm_sub _ (speed (t+D)) _).trans
    linarith [m.fine,m.pos]

theorem grow (s : ℝ) :
    (1+5*h)*radius p D s h + 12*h^2 ≤ radius p D (s+h) h := by
  unfold radius
  rw [mul_add 5 s,← add_assoc,exp_add _ (5*h)]
  linarith [mul_le_mul_of_nonneg_left (add_one_le_exp (5*h))
    (exp_pos (-(p:ℝ)-5*D+5*s)).le,sq_nonneg h]

theorem track (m : Mesh p D N h) (ht : 0 ≤ t) (lateEnough : (p:ℝ) ≤ 6*t+D)
    (z : ℕ → State) (init : ‖z 0-seed (t+D)‖ ≤ h)
    (next : ∀ k < N, Safe (z k) → Follows h (z k) (z (k+1))) (k : ℕ) (hk : k ≤ N) :
    Near (z k) (t+D-k*h) (radius p D (k*h) h) := by
  induction k with
  | zero => simpa using start m lateEnough init
  | succ k ih =>
    have span : ((k:ℝ)+1)*h ≤ D := by
      rw [← m.span]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) m.pos.le
    have bound : radius p D (k*h) h ≤ 1/1000 := by
      have b : exp (-(p:ℝ)-5*D+5*(k*h)) ≤ 1 :=
        exp_le_one_iff.mpr (by linarith [m.pos,Nat.cast_nonneg (α:=ℝ) p])
      unfold radius
      linarith [m.pos]
    have prev := ih (by omega)
    have a := advance m.pos.le (show 0 ≤ t+D-k*h-h by linarith) bound
      prev (next k hk (prev.safe (by linarith [m.pos]) bound))
    rw [Nat.cast_succ,add_mul,one_mul,← sub_sub]
    exact a.weaken (grow _)

theorem certify (m : Mesh p D N h) (ht : 0 ≤ t) (lateEnough : (p:ℝ) ≤ 6*t+D)
    (z : ℕ → State) (init : ‖z 0-seed (t+D)‖ ≤ h)
    (next : ∀ k < N, Safe (z k) → Follows h (z k) (z (k+1))) :
    ‖z N-state t‖ ≤ 1/2^p := by
  have a := track m ht lateEnough z init next N le_rfl
  rw [m.span,add_sub_cancel_right] at a
  have b : exp (-(p:ℝ)) ≤ 1/2^p := by
    rw [exp_neg,one_div]
    apply inv_anti₀ (by positivity)
    apply (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ exp 1 by linarith [add_one_le_exp 1]) p).trans
    rw [← exp_nat_mul,mul_one]
  obtain ⟨x,v⟩ := a
  unfold radius at x v
  rw [sub_add_cancel] at x v
  rw [Prod.norm_def,max_le_iff]
  change ‖(z N).1-X t‖ ≤ _ ∧ ‖(z N).2-V t‖ ≤ _
  constructor <;> linarith [m.pos,exp_pos (-(p:ℝ))]

/-- The numerical state can have any representation. The local
implementation need only be accurate on a fixed nonsingular domain. -/
theorem rounded {α : Type*} (m : Mesh p D N h) (ht : 0 ≤ t)
    (lateEnough : (p:ℝ) ≤ 6*t+D) (decode : α → State) (initial : α) (update : α → α)
    (init : ‖decode initial-seed (t+D)‖ ≤ h)
    (next : ∀ u, Safe (decode u) → Follows h (decode u) (decode (update u))) :
    ‖decode (update^[N] initial)-state t‖ ≤ 1/2^p := by
  apply certify m ht lateEnough (fun k => decode (update^[k] initial)) init
  intro k _
  rw [Function.iterate_succ_apply']
  exact next _

/-- A deliberately conservative explicit count. -/
def density (p D : ℕ) := 1000000 * 4^(p+5*D)
def count (p D : ℕ) := D * density p D
def stride (p D : ℕ) := (density p D : ℝ)⁻¹

theorem mesh (p D : ℕ) : Mesh p D (count p D) (stride p D) := by
  have pos : (0:ℝ) < density p D := by unfold density; positivity
  refine ⟨inv_pos.mpr pos,?_,?_⟩
  · rw [count,Nat.cast_mul,stride,mul_assoc,mul_inv_cancel₀ pos.ne',mul_one]
  · have e : exp 1 ≤ 4 := by
      have a := exp_bound_div_one_sub_of_interval (x:=1/2) (by norm_num) (by norm_num)
      rw [show (1:ℝ) = 1/2+1/2 by norm_num,exp_add]
      nlinarith [exp_pos (1/2)]
    have b := pow_le_pow_left₀ (exp_pos 1).le e (p+5*D)
    rw [← exp_nat_mul,mul_one,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at b
    rw [stride,density,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat,
      show -(p:ℝ)-5*D = -(p+5*(D:ℝ)) by ring,exp_neg,div_eq_mul_inv,← mul_inv_rev]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left b (by norm_num))

/-- Uses only the elementary seed and finitely many Newtonian force calls. -/
def read (p D : ℕ) (t : ℝ) : State :=
  (step (stride p D))^[count p D] (seed (t+D))

theorem read_error (ht : 0 ≤ t) (lateEnough : (p:ℝ) ≤ 6*t+D) :
    ‖read p D t-state t‖ ≤ 1/2^p := by
  apply rounded (mesh p D) ht lateEnough id (seed (t+D)) (step (stride p D))
  · simpa using (mesh p D).pos.le
  · intro u _
    rw [Follows,id_eq,id_eq,sub_self,norm_zero]
    exact sq_nonneg _

theorem launch_error (p : ℕ) : ‖read p p 0-state 0‖ ≤ 1/2^p :=
  read_error le_rfl (by simp)

end ThreeBody.Foundation.EulerTail.Back

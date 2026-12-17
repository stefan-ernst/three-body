module

public import EulerClock
public import KeplerTower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A fixed rational Newtonian launch whose squared distance has no
Liouvillian germ, even locally. The phase is recovered without taking
a square root or inverting a trigonometric function. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Foundation.EulerClock.Inverse
open Space.Tidal.Scattering KeplerForms Filter Topology
open scoped Differential

def angle := first.orbit.solve
def square (t : ℝ) : ℂ := (first.radius t : ℂ)^2
def slope (t : ℝ) : ℂ := 6/5 * Real.sin (angle t)
def phase (t : ℝ) := Complex.exp (angle t * Complex.I)
def speed (t : ℝ) := phase t * ((first.radius t : ℂ)⁻¹ * Complex.I)

theorem radius (t : ℝ) : first.radius t = 1 - Real.cos (angle t)*(3/5) := by
  rw [first.formula]
  norm_num [angle,first,Scale.ecc]

theorem positive (t : ℝ) : 0 < first.radius t :=
  lt_of_lt_of_le (by rw [radii.1]; norm_num) (first.bounds t).1

theorem angle_rate (t : ℝ) : HasDerivAt angle (first.radius t)⁻¹ t := by
  have h : first.orbit.factor (angle t) = first.radius t := by
    rw [radius]
    norm_num [Ellipse.factor,Ellipse.fall,side,Scale.orbit,first,Scale.ecc]
  rw [← h]
  exact first.orbit.solve_rate t

theorem square_rate (t : ℝ) : HasDerivAt square (slope t) t := by
  have h := (((angle_rate t).cos.mul_const (3/5)).const_sub 1)
  rw [← funext radius] at h
  have d := h.ofReal_comp.pow 2
  have e : (↑2:ℂ) * (first.radius t : ℂ) ^ (2-1:ℕ) *
      ↑(-(-Real.sin (angle t) * (first.radius t)⁻¹ * (3/5))) = slope t := by
    have := Complex.ofReal_ne_zero.mpr (positive t).ne'
    norm_num [slope]
    field_simp
    ring
  rw [← e]
  exact d

theorem phase_rate (t : ℝ) : HasDerivAt phase (speed t) t := by
  simpa only [speed,phase,Complex.ofReal_inv] using!
    ((angle_rate t).ofReal_comp.mul_const Complex.I).cexp

def A : ℂ := 3/10 * Complex.I
def B : ℂ := -Complex.I

theorem recover (t : ℝ) :
    5/6 * ((34/25:ℂ) - square t - 1/4 * slope t^2 + Complex.I * slope t) = phase t := by
  rw [phase,Complex.exp_mul_I,square,slope,radius]
  push_cast
  linear_combination -(3/10:ℂ) * Complex.sin_sq_add_cos_sq (angle t)

theorem law (t : ℝ) :
    (A * phase t^2 + B * phase t + A) * speed t = phase t^2 := by
  have trig : phase t^2 + 1 = 2 * Complex.cos (angle t) * phase t := by
    rw [phase,Complex.exp_mul_I]
    linear_combination Complex.sin (angle t)^2 * Complex.I_sq -
      Complex.sin_sq_add_cos_sq (angle t)
  have k : A * phase t^2 + B * phase t + A = -Complex.I * (first.radius t : ℂ) * phase t := by
    rw [A,B,radius]
    push_cast
    linear_combination (3/10:ℂ)*Complex.I*trig
  rw [k,speed]
  have := Complex.ofReal_ne_zero.mpr (positive t).ne'
  field_simp
  linear_combination -phase t^2 * Complex.I_sq

/-- A differential field represented by complex function germs on a
right neighborhood of the date. Poles at the date itself are allowed. -/
structure Model (E : Type*) [Field E] [Differential E] [Algebra ℂ E] (t : ℝ) where
  eval : E →+* Germ (𝓝[>] t) ℂ
  scalar : ∀ c, eval (algebraMap ℂ E c) = Germ.ofFun (fun _ => c)
  rep : ∀ x, ∃ f g : ℝ → ℂ, eval x = Germ.ofFun f ∧ eval x′ = Germ.ofFun g ∧
    ∀ᶠ u in 𝓝[>] t, HasDerivAt f (g u) u

namespace Model
variable {E : Type*} [Field E] [Differential E] [Algebra ℂ E] {t : ℝ}
    (M : Model E t)

local notation "C" => algebraMap ℂ E

theorem diff {x : E} {f g : ℝ → ℂ} (eq : M.eval x = Germ.ofFun f)
    (d : ∀ u, HasDerivAt f (g u) u) : M.eval x′ = Germ.ofFun g := by
  obtain ⟨p,q,h,k,r⟩ := M.rep x
  rw [k,Germ.coe_eq]
  have e := eventually_eventually_nhdsWithin.mpr (Germ.coe_eq.mp (h.symm.trans eq))
  filter_upwards [e,r,eventually_mem_nhdsWithin] with u eu du hu
  rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioi.mem_nhds hu)] at eu
  exact du.unique ((d u).congr_of_eventuallyEq eu)

include M in
theorem constant (c : ℂ) : (C c)′ = 0 := by
  apply M.eval.injective
  rw [map_zero]
  exact M.diff (g:=fun _ => 0) (M.scalar c) (fun u => hasDerivAt_const u c)

theorem mixed {z : E} (hz : M.eval z = Germ.ofFun phase) :
    Rate z (C A) (C B) (C A) := by
  refine ⟨M.constant _,M.constant _,M.constant _,?_,?_,?_,?_⟩
  · exact (map_ne_zero_iff _ (algebraMap ℂ E).injective).mpr
      (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  · exact (map_ne_zero_iff _ (algebraMap ℂ E).injective).mpr (neg_ne_zero.mpr Complex.I_ne_zero)
  · intro h
    rw [h,map_zero] at hz
    obtain ⟨u,hu⟩ := (Germ.coe_eq.mp (show Germ.ofFun phase =
      Germ.ofFun (l:=𝓝[>] t) (fun _ => (0:ℂ)) from hz.symm)).exists
    exact Complex.exp_ne_zero _ hu
  · apply M.eval.injective
    simp only [map_mul,map_add,map_pow,M.diff hz phase_rate,hz,M.scalar]
    exact Germ.coe_eq.mpr (Eventually.of_forall law)

def readPhase (s : E) :=
  C (5/6) * (C (34/25) - s - C (1/4)*s′^2 + C Complex.I * s′)

theorem read {s : E} (hs : M.eval s = Germ.ofFun square) :
    M.eval (readPhase s) = Germ.ofFun phase := by
  simp only [readPhase,map_mul,map_add,map_sub,map_pow,M.diff hs square_rate,hs,M.scalar]
  exact Germ.coe_eq.mpr (Eventually.of_forall recover)

variable [CharZero E] {F : Subfield E}

theorem no_square (tower : Tower F) {s : E} (hs : s ∈ F) :
    M.eval s ≠ Germ.ofFun square := by
  intro eq
  apply (M.mixed (M.read eq)).excluded tower
  have k (c : ℂ) := tower.full _ (M.constant c)
  have d := tower.closed _ hs
  exact F.mul_mem (k _) (F.add_mem (F.sub_mem (F.sub_mem (k _) hs)
    (F.mul_mem (k _) (F.pow_mem d _))) (F.mul_mem (k _) d))

theorem no_distance (tower : Tower F) {r : E} (hr : r ∈ F) :
    M.eval r ≠ Germ.ofFun (fun u => (first.radius u : ℂ)) := by
  intro eq
  apply M.no_square tower (F.pow_mem hr 2)
  rw [map_pow,eq]
  rfl

/-- Even the positions of just bodies 1 and 2 cannot be read out
together in the tower. -/
theorem no_positions (tower : Tower F) (p q : Fin 3 → E)
    (hp : ∀ i, p i ∈ F) (hq : ∀ i, q i ∈ F)
    (ep : ∀ i, M.eval (p i) = Germ.ofFun (fun u => (first.x u 1 i : ℂ)))
    (eq : ∀ i, M.eval (q i) = Germ.ofFun (fun u => (first.x u 2 i : ℂ))) : False := by
  apply M.no_square tower (s:=∑ i, (q i-p i)^2)
    (F.sum_mem (fun i _ => F.pow_mem (F.sub_mem (hq i) (hp i)) _))
  simp only [map_add,map_pow,map_sub,eq,ep,Fin.sum_univ_three,
    ← Germ.coe_sub,← Germ.coe_pow,← Germ.coe_add]
  apply Germ.coe_eq.mpr
  apply Eventually.of_forall
  intro u
  unfold square Scale.radius separation
  rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Fin.sum_univ_three]
  push_cast
  rfl

end Model

/-- The field and the entire expression may depend on the launch and
the chosen date. Equality means equality on some open right interval. -/
def LiouvillianAt (t : ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : CharZero E) (_ : Differential E) (_ : Algebra ℂ E)
    (M : Model E t) (F : Subfield E), Tower F ∧ ∃ x ∈ F, M.eval x = Germ.ofFun f

theorem constants (t : ℝ) (c : ℂ) : LiouvillianAt t (fun _ => c) := by
  let _ : Differential ℂ := ⟨0⟩
  let M : Model ℂ t := {
    eval := (Germ.coeRingHom _).comp (Pi.constRingHom ℝ ℂ)
    scalar := fun _ => rfl
    rep := fun x => ⟨fun _ => x,fun _ => 0,rfl,rfl,
      Eventually.of_forall (fun u => hasDerivAt_const u x)⟩ }
  exact ⟨ℂ, inferInstance, inferInstance, inferInstance, inferInstance,M,⊤,
    Tower.base _ (fun _ => iff_of_true (Subfield.mem_top _) rfl),c,Subfield.mem_top _,rfl⟩

theorem impossible (t : ℝ) :
    ¬ LiouvillianAt t (fun u => (first.radius u : ℂ)) := by
  rintro ⟨E,_,_,_,_,M,F,tower,r,hr,eq⟩
  exact M.no_distance tower hr eq

/-- A single globally ordinary spatial solution defeats every such
formula, at every date, despite entirely rational launch data. -/
theorem obstruction : ∃ x v : Path 3,
    Solves ![4/5,4/5,4/5] Set.univ x v ∧
    x 0 = ![![-(2/5),0,0],![0,0,0],![2/5,0,0]] ∧
    v 0 = ![![0,-2,0],![0,0,0],![0,2,0]] ∧
    ∀ t, ¬ LiouvillianAt t (fun u => (separation (x u 1) (x u 2) : ℂ)) := by
  obtain ⟨m,p,q⟩ := first.launch
  rw [radii.1] at p
  exact ⟨first.x,first.v,m ▸ first.solves,p,q,impossible⟩

end ThreeBody.Foundation.EulerClock.Inverse

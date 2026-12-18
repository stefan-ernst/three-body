module

public import ThreeBody.ReturnPrimitive
import Mathlib.Tactic.Positivity

/-! TB-98. A single cell transports five rows along carrier paths.
No smooth structure on the carrier is used. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open BlockArc PredictionTarget ReturnGroup ReturnCell Filter Topology Metric Set

abbrev Rows5 := Z →L[ℝ] Five

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {x : M} {k : ℕ}
  {A : Z → Rows5} {L : ℝ}

/-- Only velocities of curves in the actual carrier, including
one-sided endpoint velocities. -/
def Velocity (y : M) (v : Z) : Prop :=
  ∃ (γ : ℝ → M) (t : ℝ), t ∈ Icc (0:ℝ) 1 ∧ γ t = y ∧
    HasDerivWithinAt (fun s => (γ s).val) v (Icc 0 1) t

theorem Velocity.kernel {y : M} {v : Z} (a : Velocity y v) {m : ℕ} {g : Z → Fin m → ℝ}
    (zero : ∀ z : M, g z = 0) (dg : DifferentiableAt ℝ g y.val) :
    fderiv ℝ g y.val v = 0 := by
  obtain ⟨γ,t,ht,rfl,d⟩ := a
  have der := dg.hasFDerivAt.comp_hasDerivWithinAt t d
  have same : g ∘ (fun s => (γ s).val) = fun _ => 0 := funext fun _ => zero _
  rw [same] at der
  have uniq := uniqueDiffOn_Icc zero_lt_one t ht
  exact (der.derivWithin uniq).symm.trans ((hasDerivWithinAt_const t (Icc 0 1)
    (0 : Fin m → ℝ)).derivWithin uniq)

def Carries (p : Body → ℚ) (h : ℚ) (S : M → M) (A : Z → Rows5) : Prop :=
  ∀ (y : M) v, Velocity y v →
    A (S y) (fderiv ℝ (realStep p h) y.val v) = A y v

def ComparableRows (M : Set Z) (A : Z → Rows5) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : M) v, Velocity y v → ‖v‖ ≤ C * ‖A y v‖ ∧ ‖A y v‖ ≤ C * ‖v‖

namespace Carries
variable (a : Carries p h S A) (m : Mesh p h S k)
include a m

theorem along {γ : ℝ → M} {t : ℝ} {v : Z} (ht : t ∈ Icc (0:ℝ) 1)
    (d : HasDerivWithinAt (fun s => (γ s).val) v (Icc 0 1) t) (i : ℕ) :
    ∃ w, HasDerivWithinAt (fun s => (S^[i] (γ s)).val) w (Icc 0 1) t ∧
      A (S^[i] (γ t)) w = A (γ t) v := by
  induction i with
  | zero => exact ⟨v,d,rfl⟩
  | succ i ih =>
    obtain ⟨w,dw,eq⟩ := ih
    have path : Velocity (S^[i] (γ t)) w := ⟨S^[i] ∘ γ,t,ht,rfl,dw⟩
    have next := (analyticStep m.safe (m.small (S^[i] (γ t))).le).differentiableAt.hasFDerivAt
    refine ⟨_,?_,by rw [Function.iterate_succ_apply']; exact (a _ w path).trans eq⟩
    simpa only [Function.comp_def,m.step,Function.iterate_succ_apply'] using!
      next.comp_hasDerivWithinAt t dw

theorem action [CompactSpace M] (paths : Paths M L)
    (dense : DenseRange (fun i : ℕ => S^[i] x)) (bound : ComparableRows M A) :
    Nonempty (Rotation S x) := by
  obtain ⟨C,hc,bd⟩ := bound
  apply of_modulus (ReturnCell.onto paths m.cont dense) m.cont dense 0 (fun _ => C*(C*L))
  intro n _ i y z
  obtain ⟨γ,u,left,right,path⟩ := paths y z
  choose! w dw eq using fun t (ht : t ∈ Icc (0:ℝ) 1) =>
    a.along m (γ := γ) ht (path t ht).1 i
  have lip : ‖(S^[i] (γ 1)).val - (S^[i] (γ 0)).val‖ ≤ C*(C*L)*dist y z := by
    refine norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun t => (S^[i] (γ t)).val) dw ?_
    intro t ht
    have h' := Ico_subset_Icc_self ht
    have low := (bd _ _ ⟨S^[i] ∘ γ,t,h',rfl,dw t h'⟩).1
    have high := (bd _ _ ⟨γ,t,h',rfl,(path t h').1⟩).2
    rw [mul_assoc,mul_assoc]
    apply low.trans
    change C * ‖A (S^[i] (γ t)) (w t)‖ ≤ _
    rw [eq t h']
    exact mul_le_mul_of_nonneg_left (high.trans
      (mul_le_mul_of_nonneg_left (path t h').2 hc)) hc
  rw [left,right,← dist_eq_norm] at lip
  exact lip.trans (le_add_of_nonneg_right (by positivity))

end Carries

def ApproachControl (p : Body → ℚ) (h : ℚ) (S : M → M) (x : M) (A : Z → Rows5) : Prop :=
  (Constrained p h S x ∨ BoundedKernel p h S x) ∨
  (DenseRange (fun i : ℕ => S^[i] x) ∧ (∃ L : ℝ, 1 ≤ L ∧ Paths M L) ∧ ComparableRows M A)

theorem ApproachControl.action [CompactSpace M] (t : ApproachControl p h S x A)
    (m : Mesh p h S k) (a : Carries p h S A) :
    Nonempty (Rotation S x) ∧ ∃ L : ℝ, 1 ≤ L ∧ Paths M L := by
  rcases t with t|⟨dense,⟨L,hl,paths⟩,bd⟩
  · refine ⟨m.rotation t,?_⟩
    rcases t with c|⟨_,_,_,_,L,_,paths,hl,_⟩
    · obtain ⟨_,_,_,L,_,_,paths,hl,_⟩ := c.estimates
      exact ⟨L,hl,paths⟩
    exact ⟨L,hl,paths⟩
  exact ⟨a.action m paths dense bd,L,hl,paths⟩

end ThreeBody.ReturnRows

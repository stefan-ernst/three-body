module

public import ThreeBody.EndpointDomain
import Mathlib.Analysis.ODE.Gronwall

/-! TB-101. Damping may help learn endpoints off the launch leaf.
The verifier uses only the physical lift, including at the small step. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointLeaf
open BlockArc BlockCheck BlockLearn EndpointDomain MvPolynomial Set

structure Law where
  g : MvPolynomial Coord ℚ
  bound : ℚ

def value (l : Law) (x : Z) := eval x (l.g.map (algebraMap ℚ ℝ))

structure Pass (q : Query) (c : Data) (l : Law) : Prop extends Tests q c where
  pin : ∀ x, domain c 0 x → value l x = 0
  preserve : ∀ x : Z, ‖x‖ ≤ (c.R:ℝ) →
    |eval x (mkDerivation ℝ (Cell.vector q.m (step q c)) (l.g.map (algebraMap ℚ ℝ)))| ≤
      (l.bound:ℝ) * |value l x|
  base : ∀ x y, domain c 0 x → valid y → value l y = 0 →
    (∀ i, |jet q c x i - y i| ≤ (c.R:ℝ) * (1/2^c.order)) → link c 0 x y

variable {q : Query} {c : Data} {l : Law}

theorem Pass.on_leaf (a : Pass q c l) {x y : Z} (hx : domain c 0 x)
    (arc : Cell.Arc q.m (step q c) c.R x y) : value l y = 0 := by
  obtain ⟨w,init,finish,dw⟩ := arc
  have d (t) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt w (fun i => eval (w t) (Cell.vector q.m (step q c) i)) t := by
    apply (dw t ht).2.congr_deriv
    funext i
    simp [Cell.vector,Cell.map_raw]
  have de (t) (ht : t ∈ Icc (0:ℝ) 1) := CellLie.chain (v := Cell.vector q.m (step q c))
    (d t ht) (l.g.map (algebraMap ℚ ℝ))
  rw [← finish]
  exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (fun t ht => (de t ht).continuousAt.continuousWithinAt)
    (fun t ht => (de t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (show value l (w 0) = 0 by rw [init,a.pin x hx]) (K := (l.bound:ℝ))
    (fun t ht => a.preserve _ (dw t (Ico_subset_Icc_self ht)).1) 1
    (right_mem_Icc.mpr zero_le_one)

theorem Pass.certified (a : Pass q c l) : Certified q c :=
  ⟨a.toTests,fun x y hx hy arc => a.base x y hx hy (a.on_leaf hx arc)⟩

theorem sound (a : Pass q c l) :
    Correct q.input q.T q.p (fun i => (c.answer i : ℝ)) :=
  a.certified.sound

end ThreeBody.EndpointLeaf

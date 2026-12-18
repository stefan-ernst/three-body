module

public import ThreeBody.EndpointSigns
public import ThreeBody.EndpointRationalJet
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! TB-108. Eliminate the square roots without adding real variables.
The physical start pins a unique graph point exactly when apart. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Signs
open BlockArc BlockCheck PredictionTarget EndpointDomain MvPolynomial

theorem graph_iff (x : Z) : valid x ↔
    ∀ e : Body, 0 < x (.inr e) ∧ x (.inr e)^2 * squareGap x e = 1 := by
  constructor
  · rintro ⟨reg,fixed⟩ e
    have pos : 0 < x (.inr e) := by
      rw [← fixed]
      exact inv_pos.mpr (reg _ _ (by fin_cases e <;> decide : left e ≠ right e))
    have gap : bias (liftState x) e = 0 := graph_bias ..
    rw [fixed,bias,sub_eq_zero] at gap
    exact ⟨pos,by rw [← gap,mul_inv_cancel₀ (by positivity)]⟩
  · intro h
    have fixed : liftState x = x := by
      funext i
      rcases i with ((⟨i,k⟩|⟨i,k⟩)|e)
      · rfl
      · rfl
      · change (Real.sqrt (squareGap x e))⁻¹ = x (.inr e)
        rw [← inv_eq_of_mul_eq_one_right (h e).2,← inv_pow,
          Real.sqrt_sq (inv_pos.mpr (h e).1).le,inv_inv]
    refine ⟨fun i j ne => ?_,fixed⟩
    have p := (h (edgeId i j)).1
    rw [← fixed,liftState,reciprocal _ _ _ _ ne] at p
    exact inv_pos.mp p

def coord (a : Slot) (i : Coord) : Poly := X (a,i)
def graphTest (a : Slot) := each fun e : Body =>
  (positive (coord a (.inr e))).both
    (equal (coord a (.inr e)^2 * squareGap (coord a) e) 1)

def pin (q : Query) := (graphTest 0).both
  (table 0 0 (EndpointForms.maskForm (EndpointForms.seed (EndpointForms.launch q))))

def dom (d : Data) (j : ℕ) (a : Slot) := (graphTest a).both
  (table a a (d.stages[j]?.getD ([],[])).1)
def rel (d : Data) (j : ℕ) (a b : Slot) := (graphTest b).both
  (table a b (d.stages[j]?.getD ([],[])).2)

variable (v : Point)
@[simp] theorem graphTest_iff (a) : meaning v (graphTest a) ↔ valid (v a) := by
  simp [graphTest,graph_iff,val,coord,squareGap,pos,Function.uncurry]

@[simp] theorem dom_iff (d j a) : meaning v (dom d j a) ↔ domain d j (v a) := by
  simp [dom,domain]
@[simp] theorem rel_iff (d j a b) : meaning v (rel d j a b) ↔ link d j (v a) (v b) := by
  simp [rel,link]

theorem pin_iff {q : Query} (apart : ∀ i j, i ≠ j → 0 < q.square i j) :
    meaning v (pin q) ↔ v 0 = EndpointRelation.start q := by
  simp only [pin,both_iff,graphTest_iff,table_iff,EndpointForms.mask_iff,
    EndpointForms.seed_iff,EndpointForms.launch_eq]
  constructor
  · rintro ⟨⟨_,fix⟩,eq⟩
    have px : pos (v 0) = q.input.p :=
      funext fun i => funext fun k => congrFun eq (.inl (i,k))
    have vx : vel (v 0) = q.input.v :=
      funext fun i => funext fun k => congrFun eq (.inr (i,k))
    rw [← fix,liftState,px,vx]; rfl
  · intro eq
    rw [eq]
    refine ⟨⟨?_,rfl⟩,rfl⟩
    intro i j ne
    change 0 < separation (q.input.p i) (q.input.p j)
    rw [square_eq]
    exact Real.sqrt_pos.mpr (by exact_mod_cast apart i j ne)

end ThreeBody.EndpointDiscovery.Signs

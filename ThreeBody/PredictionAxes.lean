module

public import ThreeBody.PredictionKernel
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.FinCases

/-! TB-73. Analytic normal rows: the eight sliding pairings and
the first two angular momentum components. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc Filter Topology

def axesRead : Reader := fun p =>
  Fin.append (fun i => p.1 (Pi.single i 1)) ![p.2 0,p.2 1]

def rotateL (e : V3) : Z →L[ℝ] Z :=
  LinearMap.toContinuousLinearMap {
    toFun := rotation e
    map_add' := by
      intro x y
      funext i
      rcases i with ((⟨i,k⟩|⟨i,k⟩)|j)
      · fin_cases k <;> simp [rotation,physical,cross,pos] <;> ring
      · fin_cases k <;> simp [rotation,physical,cross,vel] <;> ring
      · simp [rotation]
    map_smul' := by
      intro c x
      funext i
      rcases i with ((⟨i,k⟩|⟨i,k⟩)|j)
      · fin_cases k <;> simp [rotation,physical,cross,pos] <;> ring
      · fin_cases k <;> simp [rotation,physical,cross,vel] <;> ring
      · simp [rotation] }

abbrev InputRows := (Slide →L[ℝ] Z) × Z

def columns : Fin 10 → InputRows →L[ℝ] Z :=
  Fin.append (fun i : Fin 8 => (ContinuousLinearMap.apply ℝ Z (Pi.single i 1 : Slide)).comp
    (ContinuousLinearMap.fst ℝ _ Z))
    ![(rotateL axis₁).comp (ContinuousLinearMap.snd ℝ _ _),
      (rotateL axis₂).comp (ContinuousLinearMap.snd ℝ _ _)]

def stack : (Fin 10 → Z →L[ℝ] ℝ) →L[ℝ] Z →L[ℝ] Ten :=
  LinearMap.toContinuousLinearMap {
    toFun := ContinuousLinearMap.pi
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

def axes (m : Body → ℚ) (G : Slide → Z) : RowField :=
  fun y => stack fun i => massForm m (columns i (fderiv ℝ G y,G y))

variable {m : Body → ℚ} {G : Slide → Z} {y : Slide}

theorem axes_analytic (m : Body → ℚ) (hg : AnalyticAt ℝ G y) :
    AnalyticAt ℝ (axes m G) y :=
  (stack.analyticAt _).comp (f := fun z i => massForm m (columns i (fderiv ℝ G z,G z)))
    (analyticAt_pi_iff.mpr fun i => ((massForm m).analyticAt _).comp
      (f := columns i ∘ (fun z => (fderiv ℝ G z,G z))) ((columns i).analyticAt _ |>.comp
        (hg.fderiv.prod hg)))

theorem axes_left (m : Body → ℚ) (G : Slide → Z) (y : Slide) (u : Z) (i : Fin 8) :
    axes m G y u (i.castAdd 2) = massForm m (fderiv ℝ G y (Pi.single i 1)) u := by
  change massForm m (columns (i.castAdd 2) (fderiv ℝ G y,G y)) u = _
  rw [columns,Fin.append_left]
  rfl

theorem axes_right (m : Body → ℚ) (G : Slide → Z) (y : Slide) (u : Z) (i : Fin 2) :
    axes m G y u (i.natAdd 8) = massForm m (rotation (![axis₁,axis₂] i) (G y)) u := by
  change massForm m (columns (i.natAdd 8) (fderiv ℝ G y,G y)) u = _
  rw [columns,Fin.append_right]
  fin_cases i <;> rfl

theorem axes_zero (m : Body → ℚ) (G : Slide → Z) (y : Slide) (u : Z) :
    axes m G y u = 0 ↔
    (∀ b, massForm m (fderiv ℝ G y b) u = 0) ∧
      massForm m (rotation axis₁ (G y)) u = 0 ∧ massForm m (rotation axis₂ (G y)) u = 0 := by
  constructor
  · intro h
    have r (i : Fin 2) := (axes_right m G y u i).symm.trans (congrFun h _)
    refine ⟨fun b => ?_,r 0,r 1⟩
    have eq : b = ∑ i, b i • (Pi.single i 1 : Slide) := by
      funext j; simp [Finset.sum_apply,Pi.single_apply]
    have coord (i : Fin 8) : massForm m (fderiv ℝ G y (Pi.single i 1)) u = 0 :=
      (axes_left m G y u i).symm.trans (congrFun h _)
    rw [eq,map_sum,map_sum]
    simp [coord]
  · rintro ⟨t,a,b⟩
    funext i
    refine Fin.addCases (m := 8) (n := 2) (fun j => ?_) (fun j => ?_) i
    · rw [axes_left]; exact t _
    · rw [axes_right]
      fin_cases j
      · exact a
      · exact b

theorem axes_read_germ (m : Body → ℚ) (G : Slide → Z) (reg : ∀ᶠ y in 𝓝 0, Regular (G y)) :
    Readable m G axesRead (axes m G) := by
  filter_upwards [reg] with y hy
  intro u
  have vert : Vertical (fderiv ℝ liftState (G y) u - u) := by
    intro i
    exact sub_eq_zero.mpr (Complex.ofReal_injective (launchD_coord hy u i))
  have eq (a : Z) : massForm m a (fderiv ℝ liftState (G y) u) = massForm m a u :=
    sub_eq_zero.mp (by rw [← map_sub]; exact mass_vertical m vert a)
  funext i
  refine Fin.addCases (m := 8) (n := 2) (fun j => ?_) (fun j => ?_) i
  · rw [axes_left,eq,axesRead,Fin.append_left]; rfl
  · rw [axes_right,eq,axesRead,Fin.append_right]
    fin_cases j
    · exact (transverse m (G y) u).1
    · exact (transverse m (G y) u).2

theorem axes_read (m : Body → ℚ) (G : Slide → Z) (reg : ∀ y, Regular (G y)) :
    Readable m G axesRead (axes m G) :=
  axes_read_germ m G (Eventually.of_forall reg)

end ThreeBody.PredictionTarget

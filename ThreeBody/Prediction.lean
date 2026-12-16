module

public import ThreeBody.Reduced
import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.FinCases

/-! Uniqueness of the distance history. This does not require a choice of orientation,
or even a nonzero triangle area, at any point in the interval. -/
public section
noncomputable section
namespace ThreeBody
open Filter Topology

variable {m : Body → ℝ} {T : Set ℝ} {x w y u : Path 3} {t : ℝ}

-- The only singularities of this vector field on physical states are collisions.
theorem tableRate_smooth (m : Body → ℝ) (g : Table)
    (ha : 0 < (distances g).r01) (hb : 0 < (distances g).r02)
    (hc : 0 < (distances g).r12) : ContDiffAt ℝ 1 (tableRate m) g := by
  have entry (i j : Four) : ContDiffAt ℝ 1 (fun z : Table => z i j) g :=
    (contDiffAt_apply ℝ (fun _ : Four => ℝ) j (g i)).comp g
      (contDiffAt_apply ℝ (fun _ : Four => Four → ℝ) i g)
  have weight (f : Table → ℝ) (hf : ContDiffAt ℝ 1 f g) (hp : 0 < Real.sqrt (f g)) :
      ContDiffAt ℝ 1 (fun z => (Real.sqrt (f z) ^ 3)⁻¹) g :=
    ((hf.sqrt (Real.sqrt_pos.mp hp).ne').pow 3).inv (pow_ne_zero _ hp.ne')
  have a := weight _ (entry 0 0) ha
  have b := weight _ (entry 1 1) hb
  have c := weight (fun z => z 0 0 + z 1 1 - 2*z 0 1)
    (((entry 0 0).add (entry 1 1)).sub (contDiffAt_const.mul (entry 0 1))) hc
  have coeffSmooth (i j : Four) : ContDiffAt ℝ 1 (fun z => coeff m z i j) g := by
    fin_cases i <;> fin_cases j <;> simp [coeff, distances, -neg_add_rev] <;> try exact contDiffAt_const
    · exact ((contDiffAt_const.mul a).add (contDiffAt_const.mul c)).neg
    · exact contDiffAt_const.mul (c.sub b)
    · exact contDiffAt_const.mul (c.sub a)
    · exact ((contDiffAt_const.mul b).add (contDiffAt_const.mul c)).neg
  refine contDiffAt_pi' fun i => contDiffAt_pi' fun j => ?_
  exact ContDiffAt.sum (s := Finset.univ)
    (f := fun k z => coeff m z i k * z k j + coeff m z j k * z i k) fun k _ =>
      ((coeffSmooth i k).mul (entry k j)).add ((coeffSmooth j k).mul (entry i k))

@[expose] def history (x w : Path 3) (s : ℝ) := table (x s) (w s)

theorem Solves.history_deriv (h : Solves m T x w) (ht : t ∈ T) :
    HasDerivAt (history x w) (tableRate m (history x w t)) t :=
  hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => h.table_deriv ht i j

-- Use local ODE uniqueness at times of agreement. At other times continuity
-- keeps the histories distinct in a neighborhood. Connectedness joins the patches.
theorem history_unique (h : Solves m T x w) (h' : Solves m T y u)
    (ho : IsOpen T) (hc : IsPreconnected T) (ht : t ∈ T)
    (heq : history x w t = history y u t) : Set.EqOn (history x w) (history y u) T := by
  let f := history x w
  let g := history y u
  have localEq (s : ℝ) (hs : s ∈ T) (e : f s = g s) : f =ᶠ[𝓝 s] g := by
    have smooth : ContDiffAt ℝ 1 (tableRate m) (f s) := by
      apply tableRate_smooth
      all_goals simp only [f, history, read_distances]
      · exact h.apart s hs 0 1 (by decide)
      · exact h.apart s hs 0 2 (by decide)
      · exact h.apart s hs 1 2 (by decide)
    obtain ⟨K, U, hU, lip⟩ := smooth.exists_lipschitzOnWith
    have hV : U ∈ 𝓝 (g s) := e ▸ hU
    exact ODE_solution_unique_of_eventually (v := fun _ => tableRate m) (s := fun _ => U)
      (Eventually.of_forall fun _ => lip)
      (((ho.eventually_mem hs).mono fun _ hr => h.history_deriv hr).and
        ((h.history_deriv hs).continuousAt.eventually hU))
      (((ho.eventually_mem hs).mono fun _ hr => h'.history_deriv hr).and
        ((h'.history_deriv hs).continuousAt.eventually hV)) e
  have stable (s : ℝ) (hs : s ∈ T) : ∀ᶠ r in 𝓝[T] s, f s = g s ↔ f r = g r := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    by_cases e : f s = g s
    · exact (localEq s hs e).mono fun _ er => iff_of_true e er
    · have hd : ContinuousAt (f - g) s :=
        (h.history_deriv hs).continuousAt.sub (h'.history_deriv hs).continuousAt
      exact (hd.eventually_ne (y := 0) (sub_ne_zero.mpr e)).mono fun _ er =>
        iff_of_false e (sub_ne_zero.mp er)
  intro r hr
  exact (hc.induction₂ (fun a b => f a = g a ↔ f b = g b) stable
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) ht hr).mp heq

theorem distances_unique (h : Solves m T x w) (h' : Solves m T y u)
    (ho : IsOpen T) (hc : IsPreconnected T) (ht : t ∈ T)
    (initial : scalars (x t) (w t) = scalars (y t) (u t)) (r : ℝ) (hr : r ∈ T) :
    separation (x r 0) (x r 1) = separation (y r 0) (y r 1) ∧
    separation (x r 0) (x r 2) = separation (y r 0) (y r 2) ∧
    separation (x r 1) (x r 2) = separation (y r 1) (y r 2) := by
  have eq := congrArg Scalars.toTable initial
  rw [scalars_toTable, scalars_toTable] at eq
  have result := congrArg distances (history_unique h h' ho hc ht eq hr)
  simpa [history, read_distances] using result

end ThreeBody

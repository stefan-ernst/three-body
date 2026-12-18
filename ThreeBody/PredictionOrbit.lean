module

public import ThreeBody.PredictionStable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! TB-73. Identify the series samples on a real invariant set with
the physical motion. No discrete invariance is required as input. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc BlockLearn Spatial Spatial.Clip Set Filter

private theorem lifted {m : Body → ℝ} {x v : Path 3} (s : Solves m univ x v)
    (t : ℝ) : HasDerivAt (fun u => graph (x u) (v u)) (field m (graph (x t) (v t))) t := by
  let a : Input := ⟨m,x t,v t⟩
  have f : Flight (BlockArc.launch a false) (fun u => x (t+u)) (fun u => v (t+u)) 0 := by
    refine ⟨⟨s.positive,fun u _ => s.apart _ trivial,?_,?_⟩,by simp [a,BlockArc.launch],
      by simp [a,BlockArc.launch]⟩
    · intro u _ i j
      simpa using! (s.velocity (t+u) trivial i j).comp u ((hasDerivAt_id' u).const_add t)
    · intro u _ i j
      simpa [a,BlockArc.launch] using! (s.gravity (t+u) trivial i j).comp u
        ((hasDerivAt_id' u).const_add t)
  have der := trace_deriv f (left_mem_Icc.mpr le_rfl)
  have du : HasDerivAt (fun u => u-t) 1 t := (hasDerivAt_id' t).sub_const t
  simpa [trace,sign,a,Function.comp_def] using! der.scomp_of_eq t du (by simp)

theorem sample_orbit {p : Body → ℚ} {h : ℚ} {k : ℕ} {x v : Path 3}
    (safe : Cell.Safe p h (2^k+1))
    (sol : Solves (fun j => (p j:ℝ)) univ x v)
    (bd : ∀ t, ‖graph (x t) (v t)‖ ≤ 2^k) (i : ℕ) :
    samples p h i (graph (x 0) (v 0)) = graph (x (i*h)) (v (i*h)) := by
  induction i with
  | zero => simp [samples]
  | succ i ih =>
    rw [samples,Function.iterate_succ_apply',← samples,ih]
    let w := fun u : ℝ => graph (x (i*h+u*h)) (v (i*h+u*h))
    have arc : Cell.Arc p h (2^k+1) (graph (x (i*h)) (v (i*h))) (w 1) := by
      refine ⟨w,by simp [w],rfl,fun u _ => ⟨(bd _).trans (le_add_of_nonneg_right zero_le_one),?_⟩⟩
      have du := ((hasDerivAt_id' u).mul_const (h:ℝ)).const_add ((i:ℝ)*h)
      simpa [w,Function.comp_def] using! (lifted sol _).scomp u du
    rw [step_eq safe ((bd _).trans (le_add_of_nonneg_right zero_le_one)) arc]
    simp [w,add_mul]

def phaseSet (μ : ℚ) (k : ℕ) (S : Set Relative) : Set Z :=
  (fun x => scaled k (reference μ x)) '' S

/-- Value bounds on complex starts around an invariant set and
physical first variation at one point of the set. -/
def PhaseBounds (μ : ℚ) (S : Set Relative) (x : Relative) : Prop :=
  ∃ k : ℕ, ∀ d₀ : ℕ, ∃ d ≥ d₀, ∃ a : ℕ, ∃ C ≥ (0:ℝ),
    ∀ᶠ n : ℕ in atTop, ∀ σ : ℚ, |σ| = 1 →
      let h := σ / 2^d
      Patches (masses μ) h k d n a (phaseSet μ k S) ∧
      ∀ i ≤ 2^n, Tangent k (reference μ x) (longMap (masses μ) h k i) C (Chart.horizon d n)

theorem PhaseBounds.stable {μ : ℚ} {S : Set Relative} {x : Relative}
    (b : PhaseBounds μ S x) {u : ℝ → Relative} (init : u 0 = x)
    (inside : ∀ t, u t ∈ S)
    (sol : Solves (fun j => (masses μ j:ℝ)) univ
      (fun t => absolute μ (u t 0)) (fun t => absolute μ (u t 1))) : Stable μ x := by
  obtain ⟨k,data⟩ := b
  obtain ⟨e,depth⟩ := Cell.depth (masses μ)
    (show 1 ≤ (2:ℝ)^k+1 from le_add_of_nonneg_left (by positivity))
  refine ⟨k,fun d₀ => ?_⟩
  obtain ⟨d,hd,a,C,hC,late⟩ := data (max d₀ e)
  refine ⟨d,(le_max_left _ _).trans hd,a,C,hC,?_⟩
  filter_upwards [late] with n hn
  intro σ unit
  obtain ⟨patch,tan⟩ := hn σ unit
  have safe := depth d ((le_max_right _ _).trans hd) σ unit.le
  have mem (t) : scaled k (reference μ (u t)) ∈ phaseSet μ k S := ⟨_,inside t,rfl⟩
  have cap (t) : ‖reference μ (u t)‖ ≤ 2^k := by
    have eq := patch.center (mem t) (Nat.zero_le _) (inputPoint k (reference μ (u t)))
      (Metric.mem_closedBall_self (Chart.radius_pos _ _ _).le)
    rwa [longMap_real,Chart.norm_embed,samples,Function.iterate_zero_apply] at eq
  refine ⟨_,patch,?_,tan⟩
  intro i _
  rw [← init,reference,sample_orbit safe sol cap]
  exact mem _

end ThreeBody.PredictionTarget

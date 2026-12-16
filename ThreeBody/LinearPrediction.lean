module

public import ThreeBody.Generators
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A growth obstruction for a *single* output sequence. On the part of a
finite shift-invariant space that tends to zero, forward difference is
injective and hence surjective. Thus a signal whose increments vanish must
itself converge. No diagonalizability or invertibility assumption is needed. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Prediction
open Filter Topology

abbrev Signal := ℕ → ℝ

def diff : Signal →ₗ[ℝ] Signal where
  toFun f k := f (k+1) - f k
  map_add' f g := by ext k; simp; ring
  map_smul' c f := by ext k; simp [mul_sub]

def FiniteShifts (f : Signal) : Prop :=
  ∃ V : Submodule ℝ Signal, FiniteDimensional ℝ V ∧ f ∈ V ∧ ∀ g ∈ V, diff g ∈ V

theorem FiniteShifts.difference {f : Signal} (h : FiniteShifts f) : FiniteShifts (diff f) := by
  obtain ⟨V, hf, hv, hd⟩ := h
  exact ⟨V, hf, hd _ hv, hd⟩

private def decays : Submodule ℝ Signal where
  carrier := {f | Tendsto f atTop (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' := by
    intro f g (hf : Tendsto f atTop (𝓝 0)) (hg : Tendsto g atTop (𝓝 0))
    change Tendsto (fun k => f k + g k) atTop (𝓝 0)
    simpa using hf.add hg
  smul_mem' := by
    intro c f (hf : Tendsto f atTop (𝓝 0))
    change Tendsto (fun k => c * f k) atTop (𝓝 0)
    simpa using hf.const_mul c

theorem constant_of_diff_zero {g : Signal} (h : diff g = 0) (k : ℕ) : g k = g 0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact (sub_eq_zero.mp (show g (k+1) - g k = 0 from congrFun h k)).trans ih

/-- In any invariant subspace containing no nonzero constant, differences
can be inverted on the finite-dimensional part, up to a constant. -/
theorem FiniteShifts.antidifference {f : Signal} (h : FiniteShifts f)
    (U : Submodule ℝ Signal) (closed : ∀ g ∈ U, diff g ∈ U)
    (trivial_ker : ∀ g ∈ U, diff g = 0 → g = 0) (hd : diff f ∈ U) :
    ∃ c : ℝ, (fun k => f k - c) ∈ U := by
  obtain ⟨V, hfin, hv, stable⟩ := h
  let W := V ⊓ U
  have : FiniteDimensional ℝ W := Submodule.finiteDimensional_of_le (show W ≤ V from inf_le_left)
  let D : W →ₗ[ℝ] W := diff.restrict fun g hg => ⟨stable g hg.1, closed g hg.2⟩
  have inj : Function.Injective D := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    exact Subtype.ext (trivial_ker _ g.property.2 (congrArg Subtype.val hg))
  obtain ⟨g, hg⟩ := (LinearMap.injective_iff_surjective.mp inj) ⟨diff f, stable f hv, hd⟩
  have eq : diff (f - g.val) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact (congrArg Subtype.val hg).symm
  refine ⟨(f - g.val) 0, ?_⟩
  have e : (fun k => f k - (f - g.val) 0) = g.val := by
    funext k
    rw [← constant_of_diff_zero eq k, Pi.sub_apply, sub_sub_cancel]
  rw [e]
  exact g.property.2

theorem FiniteShifts.converges {f : Signal} (h : FiniteShifts f)
    (hd : Tendsto (diff f) atTop (𝓝 0)) : ∃ c, Tendsto f atTop (𝓝 c) := by
  have closed (g : Signal) (hg : Tendsto g atTop (𝓝 0)) : diff g ∈ decays := by
    have lim := (hg.comp (tendsto_add_atTop_nat 1)).sub hg
    rw [sub_zero] at lim
    exact lim
  have ker (g : Signal) (hg : Tendsto g atTop (𝓝 0)) (eq : diff g = 0) : g = 0 := by
    have c : Tendsto g atTop (𝓝 (g 0)) :=
      tendsto_const_nhds.congr (fun k => (constant_of_diff_zero eq k).symm)
    exact funext fun k => (constant_of_diff_zero eq k).trans (tendsto_nhds_unique c hg)
  obtain ⟨c, hc⟩ := h.antidifference decays closed ker hd
  exact ⟨c, tendsto_sub_nhds_zero_iff.mp hc⟩

theorem no_finite_shifts {f : Signal} (hu : Tendsto f atTop atTop)
    (hd : Tendsto (diff f) atTop (𝓝 0)) : ¬ FiniteShifts f := by
  intro h
  obtain ⟨c, hc⟩ := h.converges hd
  exact not_tendsto_nhds_of_tendsto_atTop hu c hc

variable {n : ℕ}
abbrev Features (n : ℕ) := Fin n → ℝ

/-- Any single launch may have its own dimension, linear rule, initial vector
and readout. Only forward samples are required. -/
def StepModel (f : Signal) : Prop :=
  ∃ (n : ℕ) (A : Square n) (v : Features n) (z : ℕ → Features n),
    (∀ k, z (k+1) = A.mulVec (z k)) ∧ (∀ k, dotProduct v (z k) = f k)

def FlowModel (f : ℝ → ℝ) : Prop :=
  ∃ (n : ℕ) (A : Square n) (v : Features n) (z : ℝ → Features n),
    (∀ t ≥ 0, HasDerivAt z (A.mulVec (z t)) t) ∧ (∀ t ≥ 0, dotProduct v (z t) = f t)

def sample (δ : ℝ) (f : ℝ → ℝ) : Signal := fun k => f (k * δ)

-- In either model the space of possible vector sequences is determined by
-- evaluation at zero. Projecting to a scalar cannot increase its dimension.
private theorem finite_outputs (W : Submodule ℝ (ℕ → Features n))
    (unique : ∀ x ∈ W, ∀ y ∈ W, x 0 = y 0 → x = y)
    (shift : ∀ x ∈ W, (fun k => x (k+1)) ∈ W)
    (v : Features n) (z : ℕ → Features n) (hz : z ∈ W) {f : Signal}
    (read : ∀ k, dotProduct v (z k) = f k) : FiniteShifts f := by
  let ev : W →ₗ[ℝ] Features n := {
    toFun := fun x => x.val 0
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have : FiniteDimensional ℝ W := FiniteDimensional.of_injective ev fun x y e =>
    Subtype.ext (unique _ x.property _ y.property e)
  let out : W →ₗ[ℝ] Signal := {
    toFun := fun x k => dotProduct v (x.val k)
    map_add' := fun x y => funext fun k => dotProduct_add v (x.val k) (y.val k)
    map_smul' := fun c x => funext fun k => dotProduct_smul c v (x.val k) }
  refine ⟨out.range, out.finiteDimensional_range, ⟨⟨z, hz⟩, funext read⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  let y : W := ⟨_, shift _ x.property⟩
  exact ⟨y - x, by rw [map_sub]; rfl⟩

theorem StepModel.finite {f : Signal} (h : StepModel f) : FiniteShifts f := by
  obtain ⟨n, A, v, z, step, read⟩ := h
  let W : Submodule ℝ (ℕ → Features n) := {
    carrier := {x | ∀ k, x (k+1) = A.mulVecLin (x k)}
    zero_mem' := fun _ => (map_zero A.mulVecLin).symm
    add_mem' := fun hx hy k => (congrArg₂ (· + ·) (hx k) (hy k)).trans (map_add _ _ _).symm
    smul_mem' := fun c _ hx k => (congrArg (c • ·) (hx k)).trans (map_smul _ _ _).symm }
  refine finite_outputs W ?_ (fun _ hx k => hx (k+1)) v z step read
  intro x hx y hy eq
  funext k
  induction k with
  | zero => exact eq
  | succ k ih => exact (hx k).trans ((congrArg A.mulVecLin ih).trans (hy k).symm)

-- Sample a linear ODE using uniqueness, without constructing its exponential.
private def samples (A : Square n) (δ : ℝ) : Submodule ℝ (ℕ → Features n) where
  carrier := {x | ∃ z : ℝ → Features n, (∀ t ≥ 0, HasDerivAt z (A.mulVecLin (z t)) t) ∧
    ∀ k : ℕ, x k = z (k * δ)}
  zero_mem' := by
    refine ⟨0, fun t _ => ?_, fun _ => rfl⟩
    simp
  add_mem' := by
    rintro x y ⟨z, hz, ex⟩ ⟨w, hw, ey⟩
    refine ⟨z+w, fun t ht => ?_, fun k => congrArg₂ (· + ·) (ex k) (ey k)⟩
    rw [Pi.add_apply, map_add]
    exact (hz t ht).add (hw t ht)
  smul_mem' := by
    rintro c x ⟨z, hz, ex⟩
    refine ⟨c • z, fun t ht => ?_, fun k => congrArg (c • ·) (ex k)⟩
    rw [Pi.smul_apply, map_smul]
    exact (hz t ht).const_smul c

theorem FlowModel.finite {f : ℝ → ℝ} (h : FlowModel f) {δ : ℝ} (hδ : 0 < δ) :
    FiniteShifts (sample δ f) := by
  obtain ⟨n, A, v, z, law, read⟩ := h
  refine finite_outputs (samples A δ) ?_ ?_ v (fun k => z (k * δ))
    ⟨z, law, fun _ => rfl⟩ (fun k => read _ (by positivity))
  · rintro x ⟨p, hp, ex⟩ y ⟨q, hq, ey⟩ e
    rw [ex, ey, Nat.cast_zero, zero_mul] at e
    funext k
    rw [ex, ey]
    have hu := ODE_solution_unique (v := fun _ => A.mulVecLin) (a := 0) (b := k * δ)
      (fun _ => A.mulVecLin.toContinuousLinearMap.lipschitzWith)
      (fun t ht => (hp t ht.1).continuousAt.continuousWithinAt)
      (fun t ht => (hp t ht.1).hasDerivWithinAt)
      (fun t ht => (hq t ht.1).continuousAt.continuousWithinAt)
      (fun t ht => (hq t ht.1).hasDerivWithinAt) e
    exact hu ⟨by positivity, le_rfl⟩
  · rintro x ⟨p, hp, ex⟩
    refine ⟨fun t => p (t+δ), fun t ht => ?_, fun k => ?_⟩
    · exact (hp (t+δ) (add_nonneg ht hδ.le)).comp_add_const t δ
    · simp [ex, add_mul]

end ThreeBody.Prediction

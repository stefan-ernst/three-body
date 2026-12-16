module

public import ThreeBody.Circular
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! No finite-dimensional linear observable space containing a position coordinate.

Only global collision-free solutions are used as tests. The observable functions
can have arbitrary values off those trajectories. Neither closure assumption
requires smoothness of the observables as functions on the whole phase space.

On N circular orbits, a second derivative or a two-step shift filter can remove
any one of N distinct frequencies. Isolating each frequency forces dimension ≥ N.
-/
@[expose] public section
noncomputable section
namespace ThreeBody.Koopman
open Circular

abbrev State := Triple × Triple
abbrev Observable := State → ℝ
abbrev Space := Submodule ℝ Observable

def x₀ : Observable := fun z => z.1 0 0
def edgeX : Observable := fun z => z.1 1 0 - z.1 0 0

-- The same g must work on every orbit. It may depend on f, not on the initial state.
def GeneratorClosed (m : Body → ℝ) (V : Space) : Prop :=
  ∀ f ∈ V, ∃ g ∈ V, ∀ x w, Solves m Set.univ x w → ∀ t,
    HasDerivAt (fun s => f (x s, w s)) (g (x t, w t)) t

def ShiftClosed (m : Body → ℝ) (V : Space) (δ : ℝ) : Prop :=
  ∀ f ∈ V, ∃ g ∈ V, ∀ x w, Solves m Set.univ x w → ∀ t,
    g (x t, w t) = f (x (t+δ), w (t+δ))

-- Requiring agreement only along actual trajectories avoids any assumptions
-- about what a readout does at collisions or other states outside the test set.
def ReadsPosition (m : Body → ℝ) (V : Space) : Prop :=
  ∃ f ∈ V, ∃ q : Observable, (q = x₀ ∨ q = edgeX) ∧
    ∀ x w, Solves m Set.univ x w → ∀ t, f (x t, w t) = q (x t, w t)

def orbit (m : Body → ℝ) (R t : ℝ) : State := (position m R t, velocity m R t)

-- The coefficients c,d permit a fixed phase offset. We use c ≠ 0 at readout.
def wave (c d θ : ℝ) := c * Real.cos θ + d * Real.sin θ

variable {m : Body → ℝ} {V : Space} {n : ℕ} {R : Fin n → ℝ} {c d : ℝ}

-- One observable has the prescribed amplitude on every test orbit. The common
-- time offset lets the discrete proof use only forward steps.
def Represents (m : Body → ℝ) (V : Space) (R : Fin n → ℝ) (c d : ℝ)
    (A : Fin n → ℝ) : Prop :=
  ∃ (f : V) (s : ℝ), ∀ i t, f.val (orbit m (R i) t) =
    A i * wave c d (freq m (R i) * (t+s))

def CanFilter (m : Body → ℝ) (V : Space) (R : Fin n → ℝ) (c d : ℝ)
    (μ : Fin n → ℝ) : Prop :=
  ∀ A, Represents m V R c d A → ∀ value : ℝ,
    Represents m V R c d (fun i => (μ i - value) * A i)

-- An explicit dimension bound: annihilate every orbit except the selected one.
theorem mode_bound [FiniteDimensional ℝ V] (hc : c ≠ 0) (hR : ∀ i, 0 < R i)
    (base : Represents m V R c d R) {μ : Fin n → ℝ}
    (hμ : Function.Injective μ) (hf : CanFilter m V R c d μ) :
    n ≤ Module.finrank ℝ V := by
  have remove (s : Finset (Fin n)) :
      Represents m V R c d (fun i => (∏ j ∈ s, (μ i - μ j)) * R i) := by
    induction s using Finset.induction_on with
    | empty => simpa using base
    | @insert j s hj ih =>
      simpa only [Finset.prod_insert hj, mul_assoc] using hf _ ih (μ j)
  choose f shift hf' using fun i => remove (Finset.univ.erase i)
  have independent : LinearIndependent ℝ f := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    -- Evaluate the putative linear relation on orbit i, at a peak of its cosine term.
    have e := congrArg (fun v : V => v.val (orbit m (R i) (-shift i))) hg
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, hf'] at e
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at e
    · have nz : ∏ j ∈ Finset.univ.erase i, (μ i - μ j) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j hj =>
          sub_ne_zero.mpr (hμ.ne (Finset.mem_erase.mp hj).1.symm)
      simpa [wave, nz, hc, (hR i).ne'] using e
    · intro j _ hji
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩)
          (sub_self (μ i))]
      simp
  simpa using independent.fintype_card_le_finrank

theorem generator_filter (hm : ∀ i, 0 < m i) (hR : ∀ i, 0 < R i)
    (hV : GeneratorClosed m V) : CanFilter m V R c d (fun i => -(freq m (R i))^2) := by
  rintro A ⟨f, s, hf⟩ value
  obtain ⟨g, hg, dg⟩ := hV f.val f.property
  obtain ⟨k, hk, dk⟩ := hV g hg
  refine ⟨⟨k - value • f.val, V.sub_mem hk (V.smul_mem _ f.property)⟩, s, ?_⟩
  intro i t
  have sol := solves hm (hR i)
  let ω := freq m (R i)
  have angle (u : ℝ) : HasDerivAt (fun r => ω * (r+s)) ω u := by
    simpa using (((hasDerivAt_id' u).add_const s).const_mul ω)
  have first (u : ℝ) : g (orbit m (R i) u) =
      A i * ω * (d * Real.cos (ω * (u+s)) - c * Real.sin (ω * (u+s))) := by
    have h : HasDerivAt (fun r => f.val (orbit m (R i) r)) (g (orbit m (R i) u)) u :=
      dg _ _ sol u
    simp_rw [hf i] at h
    apply h.unique
    apply ((((angle u).cos.const_mul c).fun_add ((angle u).sin.const_mul d)).const_mul
      (A i)).congr_deriv
    ring
  have second : k (orbit m (R i) t) = -ω^2 * f.val (orbit m (R i) t) := by
    have h : HasDerivAt (fun r => g (orbit m (R i) r)) (k (orbit m (R i) t)) t :=
      dk _ _ sol t
    simp_rw [first] at h
    apply h.unique
    apply ((((angle t).cos.const_mul d).fun_sub ((angle t).sin.const_mul c)).const_mul
      (A i * ω)).congr_deriv
    rw [hf]
    unfold wave ω
    ring
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, second, hf, ω]
  ring

-- f(t+2δ) + f(t) − λ f(t+δ) multiplies the amplitude by 2 cos(ωδ) − λ.
theorem shift_filter {δ : ℝ} (hm : ∀ i, 0 < m i) (hR : ∀ i, 0 < R i)
    (hV : ShiftClosed m V δ) :
    CanFilter m V R c d (fun i => 2 * Real.cos (freq m (R i) * δ)) := by
  rintro A ⟨f, s, hf⟩ value
  obtain ⟨g, hg, sg⟩ := hV f.val f.property
  obtain ⟨k, hk, sk⟩ := hV g hg
  refine ⟨⟨k + f.val - value • g, V.sub_mem (V.add_mem hk f.property) (V.smul_mem _ hg)⟩,
    s + δ, ?_⟩
  intro i t
  have sol := solves hm (hR i)
  have first (u : ℝ) : g (orbit m (R i) u) = f.val (orbit m (R i) (u+δ)) := sg _ _ sol u
  have second : k (orbit m (R i) t) = g (orbit m (R i) (t+δ)) := sk _ _ sol t
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, second, first, hf]
  let θ := freq m (R i) * (t + (s + δ))
  let α := freq m (R i) * δ
  rw [show freq m (R i) * (t + δ + δ + s) = θ + α by unfold θ α; ring,
      show freq m (R i) * (t + s) = θ - α by unfold θ α; ring,
      show freq m (R i) * (t + δ + s) = θ by unfold θ; ring]
  simp only [wave, Real.cos_add θ α, Real.sin_add θ α, Real.sin_sub θ α, Real.cos_sub θ α]
  unfold θ α
  ring

-- The relative edge and the absolute x coordinate of body 0 both work.
-- In the latter case the x offset from the mass center is strictly negative.
theorem position_signal (hm : ∀ i, 0 < m i) (hV : ReadsPosition m V)
    (hR : ∀ i, 0 < R i) : ∃ c d, c ≠ 0 ∧ Represents m V R c d R := by
  obtain ⟨f, hf, q, hq, eq⟩ := hV
  have read (i : Fin n) (t : ℝ) : f (orbit m (R i) t) = q (orbit m (R i) t) :=
    eq _ _ (solves hm (hR i)) t
  rcases hq with rfl | rfl
  · refine ⟨a m 0 0, b m 0 0, ?_, ⟨f, hf⟩, 0, ?_⟩
    · have h : 0 < (m 1 + m 2 * (1/2)) / totalMass m :=
        div_pos (add_pos (hm 1) (mul_pos (hm 2) (by norm_num))) (mass_pos hm)
      apply ne_of_lt
      simpa [a, center, X, Fin.sum_univ_three] using neg_neg_of_pos h
    · intro i t
      rw [add_zero]
      exact read i t
  · refine ⟨1, 0, one_ne_zero, ⟨f, hf⟩, 0, ?_⟩
    intro i t
    apply (read i t).trans
    simpa [edgeX, orbit, wave] using edge_x m (R i) t

-- Sample slowly rotating triangles: 0 < ωδ ≤ 1 prevents aliasing of the cosines.
-- There are arbitrarily many, even with the same masses and a prescribed step δ.
theorem test_radii (hm : ∀ i, 0 < m i) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ∃ R : Fin n → ℝ, (∀ i, 0 < R i) ∧
      Function.Injective (fun i => -(freq m (R i))^2) ∧
      Function.Injective (fun i => 2 * Real.cos (freq m (R i) * δ)) := by
  have hM := mass_pos hm
  let R := fun i : Fin n => totalMass m * δ^2 + 1 + (i.val : ℝ)
  have rmin (i : Fin n) : 1 ≤ R i := by
    unfold R
    linarith [mul_pos hM (sq_pos_of_pos hδ), Nat.cast_nonneg (α := ℝ) i.val]
  have hr (i : Fin n) : 0 < R i := zero_lt_one.trans_le (rmin i)
  have inj : Function.Injective (fun i => -(freq m (R i))^2) := by
    intro i j e
    have eq := neg_inj.mp e
    rw [freq_sq hm (hr i), freq_sq hm (hr j),
      div_eq_div_iff (pow_pos (hr i) 3).ne' (pow_pos (hr j) 3).ne'] at eq
    have eR := (pow_left_inj₀ (hr i).le (hr j).le (by decide : 3 ≠ 0)).mp
      (mul_left_cancel₀ hM.ne' eq.symm)
    exact Fin.val_injective (Nat.cast_injective (add_left_cancel eR))
  refine ⟨R, hr, inj, ?_⟩
  have arc (i : Fin n) : freq m (R i) * δ ∈ Set.Icc 0 Real.pi := by
    have h0 : 0 ≤ freq m (R i) * δ := mul_nonneg (Real.sqrt_nonneg _) hδ.le
    refine ⟨h0, le_trans ?_ (le_trans (by norm_num : (1:ℝ) ≤ 2) Real.two_le_pi)⟩
    rw [← sq_le_one_iff₀ h0, mul_pow, freq_sq hm (hr i), div_mul_eq_mul_div,
      div_le_one (pow_pos (hr i) 3)]
    apply le_trans _ (le_self_pow₀ (rmin i) (by decide : 3 ≠ 0))
    unfold R
    linarith [Nat.cast_nonneg (α := ℝ) i.val]
  intro i j e
  have eq := Real.injOn_cos (arc i) (arc j) (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) e)
  exact inj (congrArg (fun ω : ℝ => -ω^2) (mul_right_cancel₀ hδ.ne' eq))

-- Quantitative version: for every N, the hypotheses force at least N dimensions.
theorem position_dimension_bound [FiniteDimensional ℝ V] (hm : ∀ i, 0 < m i)
    (hx : ReadsPosition m V)
    (closed : GeneratorClosed m V ∨ ∃ δ > 0, ShiftClosed m V δ)
    (n : ℕ) : n ≤ Module.finrank ℝ V := by
  obtain ⟨δ, hδ, h⟩ : ∃ δ > 0, GeneratorClosed m V ∨ ShiftClosed m V δ := by
    rcases closed with gen | ⟨δ, hδ, shift⟩
    · exact ⟨1, one_pos, Or.inl gen⟩
    · exact ⟨δ, hδ, Or.inr shift⟩
  obtain ⟨R, hr, hgen, hshift⟩ := test_radii hm hδ n
  obtain ⟨c, d, hc, base⟩ := position_signal hm hx hr
  rcases h with gen | shift
  · exact mode_bound hc hr base hgen (generator_filter hm hr gen)
  · exact mode_bound hc hr base hshift (shift_filter hm hr shift)

/-- No single finite-dimensional real observable space with linear position readout
can be closed under physical-time differentiation or even one fixed positive shift. -/
theorem no_finite_readout (hm : ∀ i, 0 < m i) (hx : ReadsPosition m V)
    (closed : GeneratorClosed m V ∨ ∃ δ > 0, ShiftClosed m V δ) :
    ¬ FiniteDimensional ℝ V := by
  intro finite
  exact Nat.not_succ_le_self _ (position_dimension_bound hm hx closed (Module.finrank ℝ V + 1))

theorem no_finite_position (hm : ∀ i, 0 < m i) (hx : x₀ ∈ V ∨ edgeX ∈ V)
    (closed : GeneratorClosed m V ∨ ∃ δ > 0, ShiftClosed m V δ) :
    ¬ FiniteDimensional ℝ V := by
  apply no_finite_readout hm _ closed
  rcases hx with h | h
  · exact ⟨x₀, h, x₀, Or.inl rfl, fun _ _ _ _ => rfl⟩
  · exact ⟨edgeX, h, edgeX, Or.inr rfl, fun _ _ _ _ => rfl⟩

-- A dictionary of n arbitrary (possibly nonlinear) features. Its linear readouts
-- form a finite-dimensional space, whether or not the features are independent.
def readouts (Φ : State → Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] Observable where
  toFun v z := dotProduct v (Φ z)
  map_add' v w := funext fun z => add_dotProduct v w (Φ z)
  map_smul' a v := funext fun z => smul_dotProduct a v (Φ z)

/-- Direct matrix version. One fixed generator or one fixed step matrix cannot
advance all these features while a fixed linear readout returns position. -/
theorem no_fixed_matrix (hm : ∀ i, 0 < m i) (Φ : State → Fin n → ℝ)
    (A : Square n) (v : Fin n → ℝ) {q : Observable} (hq : q = x₀ ∨ q = edgeX)
    (read : ∀ x w, Solves m Set.univ x w → ∀ t, dotProduct v (Φ (x t, w t)) = q (x t, w t)) :
    ¬ ((∀ x w, Solves m Set.univ x w → ∀ t i,
          HasDerivAt (fun s => Φ (x s, w s) i) (A.mulVec (Φ (x t, w t)) i) t) ∨
       (∃ δ > 0, ∀ x w, Solves m Set.univ x w → ∀ t,
          Φ (x (t+δ), w (t+δ)) = A.mulVec (Φ (x t, w t)))) := by
  have hx : ReadsPosition m (readouts Φ).range := ⟨readouts Φ v, ⟨v, rfl⟩, q, hq, read⟩
  intro model
  refine no_finite_readout hm hx ?_ (readouts Φ).finiteDimensional_range
  rcases model with gen | ⟨δ, hδ, step⟩
  · left
    rintro _ ⟨u, rfl⟩
    refine ⟨_, ⟨Matrix.vecMul u A, rfl⟩, ?_⟩
    intro x w sol t
    change HasDerivAt (fun s => dotProduct u (Φ (x s, w s)))
      (dotProduct (Matrix.vecMul u A) (Φ (x t, w t))) t
    rw [← Matrix.dotProduct_mulVec]
    exact HasDerivAt.fun_sum (u := Finset.univ) (A := fun i s => u i * Φ (x s, w s) i)
      (A' := fun i => u i * A.mulVec (Φ (x t, w t)) i)
      (fun i _ => (gen x w sol t i).const_mul (u i))
  · refine Or.inr ⟨δ, hδ, ?_⟩
    rintro _ ⟨u, rfl⟩
    refine ⟨_, ⟨Matrix.vecMul u A, rfl⟩, ?_⟩
    intro x w sol t
    change dotProduct (Matrix.vecMul u A) (Φ (x t, w t)) =
      dotProduct u (Φ (x (t+δ), w (t+δ)))
    rw [step x w sol t, Matrix.dotProduct_mulVec]

end ThreeBody.Koopman

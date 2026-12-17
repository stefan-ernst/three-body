module

public import ThreeBody.BitBlocks
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-65 / R16c. From an outer-positive class of witnesses to mesh
launches, a restartable normal tube and variable-order approximation.
No measurable choice of torus parameters is required. -/
@[expose] public section
noncomputable section
namespace ThreeBody.PlanetaryBlocks
open Set MeasureTheory Filter

section Grid

/-- Uniform budgets can be extracted even for existential projections
whose measurability has not been established. -/
theorem budget {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : Set X} (pos : 0 < μ S) (classes : ℕ → Set X)
    (cover : S ⊆ ⋃ j, classes j) : ∃ j, 0 < μ (S ∩ classes j) := by
  by_contra! h
  have sub : S ⊆ ⋃ j, S ∩ classes j := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (cover hx)
    exact mem_iUnion.mpr ⟨j,hx,hj⟩
  exact pos.ne' (measure_mono_null sub (measure_iUnion_null fun i => nonpos_iff_eq_zero.mp (h i)))

variable {d N : ℕ}

def cube (a : Fin d → ℝ) (h : ℝ) : Set (Fin d → ℝ) :=
  Set.pi univ fun j => Ico (a j) (a j + h)

def corner (a : Fin d → ℝ) (h : ℝ) (i : Fin d → Fin N) : Fin d → ℝ :=
  fun j => a j + (i j).val * h

theorem distinct (a : Fin d → ℝ) {h : ℝ} (hh : 0 < h) :
    Function.Injective (corner (N := N) a h) := by
  intro i k e
  funext j
  apply Fin.ext
  have eq := congrFun e j
  unfold corner at eq
  exact_mod_cast mul_right_cancel₀ hh.ne' (add_left_cancel eq)

theorem locate {a x : Fin d → ℝ} {h : ℝ} (hh : 0 < h)
    (hx : x ∈ cube a (N*h)) :
    ∃ i : Fin d → Fin N, x ∈ cube (corner a h i) h := by
  let u := fun j => (x j - a j) / h
  have hu (j) : 0 ≤ u j := div_nonneg (sub_nonneg.mpr (hx j trivial).1) hh.le
  have hi (j) : ⌊u j⌋₊ < N := by
    rw [Nat.floor_lt (hu j)]
    exact (div_lt_iff₀ hh).mpr (by linarith [(hx j trivial).2])
  refine ⟨fun j => ⟨_,hi j⟩, ?_⟩
  intro j _
  have lo := (le_div_iff₀ hh).mp (Nat.floor_le (hu j))
  have up := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (u j))
  change a j + (⌊u j⌋₊ : ℝ) * h ≤ x j ∧ x j < a j + (⌊u j⌋₊ : ℝ) * h + h
  constructor <;> linarith

/-- `Good` may quantify over all dates, signs and precisions at once.
The input set can be null on the grid itself. -/
theorem fraction (N : ℕ) {a : Fin d → ℝ} {h : ℝ} (hh : 0 < h)
    {S : Set (Fin d → ℝ)} (box : S ⊆ cube a (N*h))
    (Good : (Fin d → ℝ) → Prop)
    (transfer : ∀ x ∈ S, ∀ y, ‖x-y‖ ≤ h → Good y) :
    ∃ G : Finset (Fin d → Fin N),
      (∀ i ∈ G, Good (corner a h i)) ∧
      volume.real S * (N : ℝ)^d ≤ G.card * ((N : ℝ)*h)^d := by
  classical
  let G := Finset.univ.filter (fun i : Fin d → Fin N => Good (corner a h i))
  let cell := fun i : Fin d → Fin N => cube (corner a h i) h
  have cover : S ⊆ ⋃ i ∈ G, cell i := by
    intro x hx
    obtain ⟨i,hi⟩ := locate hh (box hx)
    refine mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hi⟩
    apply transfer x hx
    apply (pi_norm_le_iff_of_nonneg hh.le).mpr
    intro j
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hi j trivial).1)]
    linarith [(hi j trivial).2]
  have finite (i) : volume (cell i) ≠ ⊤ := by
    simp [cell, cube, Real.volume_pi_Ico]
  have size (i) : volume.real (cell i) = h^d := by
    have le : corner a h i ≤ fun j => corner a h i j + h := fun _ => le_add_of_nonneg_right hh.le
    unfold Measure.real cell cube
    rw [Real.volume_pi_Ico_toReal le]
    simp
  have hvol : volume.real S ≤ (G.card : ℝ) * h^d := by
    apply (measureReal_mono cover (measure_biUnion_ne_top G.finite_toSet (fun i _ => finite i))).trans
    simpa [size] using (measureReal_biUnion_finset_le (μ := volume) G cell)
  refine ⟨G,fun _ hi => (Finset.mem_filter.mp hi).2,?_⟩
  exact (mul_le_mul_of_nonneg_right hvol (by positivity : 0 ≤ (N : ℝ)^d)).trans_eq
    (by rw [mul_pow]; ring)

end Grid

/-- `b` is the base of exponential time, e.g. `2^(1/5)`. The fourth
power pays for one drift factor and the inverse cubic restart radius.
The same threshold controls every smaller query horizon. -/
theorem horizons {b C ε : ℝ} (slow : b^4 < 2)
    (hc : 0 ≤ C) (he : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∀ H : ℝ, 0 ≤ H → H ≤ 2*b^B → C*H^4 / 2^B < ε := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ b^4/2) (by linarith)).const_mul (C*16)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds he)] with B hB
  intro H hH h
  calc
    _ ≤ C*(2*b^B)^4 / 2^B := by gcongr
    _ = C*16*(b^4/2)^B := by rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm B]; ring
    _ < ε := hB

/-- After a fixed affine normalization of the box, any uniform
`H⁻⁴` transfer theorem gives a *single* positive fraction at every
large grid depth. Each selected corner works for all smaller times.
`Good` can include the universal quantifier over precision. -/
theorem grid_theorem {d : ℕ} {a : Fin d → ℝ} {S : Set (Fin d → ℝ)}
    (box : S ⊆ cube a 1) (pos : 0 < volume S)
    {b ε : ℝ} (slow : b^4 < 2) (he : 0 < ε)
    (Good : (Fin d → ℝ) → ℝ → Prop)
    (transfer : ∀ x ∈ S, ∀ y H, 1 ≤ H → H^4 * ‖x-y‖ < ε → Good y H) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ B : ℕ in atTop,
      ∃ G : Finset (Fin d → Fin (2^B)),
        η * ((2:ℝ)^B)^d ≤ G.card ∧
        ∀ i ∈ G, ∀ H : ℝ, 1 ≤ H → H ≤ 2*b^B →
          Good (corner a (1/2^B) i) H := by
  have finite : volume (cube a 1) ≠ ⊤ := by simp [cube, Real.volume_pi_Ico]
  refine ⟨volume.real S, ENNReal.toReal_pos pos.ne' (measure_ne_top_of_subset box finite), ?_⟩
  filter_upwards [horizons slow zero_le_one he] with B small
  have side : ((2^B : ℕ) : ℝ) * (1/2^B) = 1 := by push_cast; field_simp
  have cover : S ⊆ cube a (((2^B : ℕ) : ℝ) * (1/2^B)) := by rwa [side]
  obtain ⟨G,good,count⟩ := fraction (2^B) (by positivity) cover
    (fun y => ∀ H : ℝ, 1 ≤ H → H ≤ 2*b^B → Good y H) (by
      intro x hx y near H lo hi
      apply transfer x hx y H lo
      have t := small H (by linarith) hi
      exact (mul_le_mul_of_nonneg_left near (by positivity : 0 ≤ H^4)).trans_lt
        (by simpa [div_eq_mul_inv] using t))
  rw [side,one_pow,mul_one] at count
  exact ⟨G,by simpa using count,good⟩

section Tube
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Use the exact reference transport as the Green kernel. Complex
perturbations are vectors over `ℝ` for the time derivative. The
quadratic estimate is only needed before first exit. -/
theorem tube {e b : ℝ → E} {A : ℝ → E →L[ℝ] E}
    {K : ℝ → ℝ → E →L[ℝ] E} {T J L ρ : ℝ}
    (hj : 0 < J) (hl : 0 ≤ L) (hp : 0 < ρ)
    (ce : ContinuousOn e (Icc 0 T))
    (de : ∀ s ∈ Ico 0 T, HasDerivWithinAt e (A s (e s) + b s) (Ici s) s)
    (init : ‖e 0‖ ≤ ρ)
    (quad : ∀ s ∈ Ico 0 T, ‖e s‖ < 4*J*ρ → ‖b s‖ ≤ L*‖e s‖^2)
    (ck : ∀ t ∈ Icc 0 T, ContinuousOn (K t) (Icc 0 t))
    (dk : ∀ t ∈ Icc 0 T, ∀ s ∈ Ico 0 t,
      HasDerivWithinAt (K t) (-(K t s * A s)) (Ici s) s)
    (diag : ∀ t ∈ Icc 0 T, K t t = 1)
    (size : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 t, ‖K t s‖ ≤ J)
    (small : 16*T*J^2*L*ρ < 1) :
    ∀ t ∈ Icc 0 T, ‖e t‖ < 4*J*ρ := by
  apply BitBlocks.verify (R := fun _ _ => 0) (ε := 0) (B := L*(4*J*ρ)^2)
    (by positivity) hj.le le_rfl (by positivity) ce de init _ ck _ _ size
  · simp
  · simp only [zero_mul, zero_add]
    linarith [mul_lt_mul_of_pos_left small (mul_pos hj hp)]
  · intro s hs h
    exact (quad s hs h).trans (by gcongr)
  · simpa using dk
  · intro t ht
    simp [diag t ht]

omit [NormedSpace ℝ E] in
/-- A chart must fix the nearby reference point, not the rounded
state. A Lipschitz bound on that chart transfers both displacements. -/
theorem retract {P : E → E} {y x z : E} {L δ ρ : ℝ}
    (hl : 0 ≤ L) (fix : P z = z) (lip : ‖P y - P z‖ ≤ L * ‖y-z‖)
    (ball : ‖y-x‖ ≤ δ) (drift : ‖x-z‖ ≤ ρ) :
    ‖y-P y‖ ≤ (1+L)*(δ+ρ) := by
  have h := (norm_sub_le_norm_sub_add_norm_sub y x z).trans (add_le_add ball drift)
  rw [fix] at lip
  apply (norm_sub_le_norm_sub_add_norm_sub y z (P y)).trans
  rw [norm_sub_rev z, add_mul, one_mul]
  exact add_le_add h (lip.trans (mul_le_mul_of_nonneg_left h hl))

end Tube

section Taylor
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def coeff (f : ℂ → E) (n : ℕ) : E := (n.factorial : ℂ)⁻¹ • iteratedDeriv n f 0

/-- Apply to the scalar line in the displacement direction. -/
theorem coefficient {f : ℂ → E} {R M : ℝ} (hr : 0 < R)
    (hf : DiffContOnCl ℂ f (ball 0 R)) (bound : ∀ z ∈ sphere 0 R, ‖f z‖ ≤ M) (n : ℕ) :
    ‖coeff f n‖ ≤ M / R^n := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf bound
  rw [coeff, norm_smul, norm_inv, Complex.norm_natCast]
  have hn : 0 < (n.factorial : ℝ) := by positivity
  rw [inv_mul_le_iff₀ hn, ← mul_div_assoc]
  exact h

/-- The radius can be tiny on the large chart. Only the finite
polynomial is evaluated there, with logarithmic cost in `1/R`. -/
theorem chart_bound {f : ℂ → E} {R M : ℝ} (hr : 0 < R) (hr' : R ≤ 1) (hm : 0 ≤ M)
    (hf : DiffContOnCl ℂ f (ball 0 R)) (bound : ∀ z ∈ sphere 0 R, ‖f z‖ ≤ M) (q : ℕ) :
    ‖∑ n ∈ Finset.range q, coeff f n‖ ≤ q * (M / R^q) := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _n ∈ Finset.range q, M / R^q := by
      refine Finset.sum_le_sum fun n h => (coefficient hr hf bound n).trans ?_
      exact div_le_div_of_nonneg_left hm (by positivity)
        (pow_le_pow_of_le_one hr.le hr' (Finset.mem_range.mp h).le)
    _ = _ := by simp

/-- On each required start ball the *same* expansion is valid on
the larger scalar disk. This error decreases with requested order. -/
theorem normal_tail {f : ℂ → E} {M : ℝ}
    (hf : DiffContOnCl ℂ f (ball 0 2)) (bound : ∀ z ∈ sphere 0 2, ‖f z‖ ≤ M) (q : ℕ) :
    ‖(∑ n ∈ Finset.range q, coeff f n) - f 1‖ ≤ 2*M / 2^q := by
  have hsum : HasSum (coeff f) (f 1) := by
    simpa [coeff] using! Complex.hasSum_taylorSeries_on_ball hf.differentiableOn
      (show (1 : ℂ) ∈ ball 0 2 by simp [mem_ball])
  have h (n : ℕ) : ‖coeff f n‖ ≤ M * (1/2)^n := by
    simpa [div_pow, div_eq_mul_inv] using coefficient (by norm_num) hf bound n
  apply (norm_sub_le_of_geometric_bound_of_hasSum (by norm_num) h hsum q).trans_eq
  rw [div_pow, one_pow]
  ring

end Taylor
end ThreeBody.PlanetaryBlocks

module

public import ThreeBody.PlanetaryBlocks
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! TB-150. Simultaneous straightening of physical time and rotation,
and the passage from positive section slices to a single launch budget.
The analytic cohomology solutions, flow box and local cost estimate
are paper inputs. -/
@[expose] public section
noncomputable section
namespace ThreeBody.EightSuspension
open Set MeasureTheory Filter PlanetaryBlocks

abbrev Phase := Fin 2 → ℝ
abbrev SectionPoint := Fin 4 → ℝ
abbrev Launch := Fin 8 → ℝ

section Suspension
variable {d : ℕ} {X : Type*} (state : (Fin d → ℝ) → ℝ → ℝ → X)
  (ω : Fin d → ℝ) (τ β : ℝ) (u v : (Fin d → ℝ) → ℝ)

/-- `state θ s a` means elapsed physical time `s` from the section,
rotated by `a` turns. `y` below is a *uniform* phase, not `s / roof θ`. -/
def lift (x : Fin d → ℝ) (y z : ℝ) : X :=
  let θ := x - y • ω
  state θ (τ*y - u θ) (z - β*y + v θ)

theorem seam (roof turn : (Fin d → ℝ) → ℝ)
    (ret : ∀ θ s a, state θ (s + roof θ) a = state (θ + ω) s (a + turn θ))
    (clock : ∀ θ, roof θ = τ + u (θ + ω) - u θ)
    (angle : ∀ θ, turn θ = β + v (θ + ω) - v θ)
    (x : Fin d → ℝ) (y z : ℝ) :
    lift state ω τ β u v x (y+1) z = lift state ω τ β u v x y z := by
  let θ := x - (y+1) • ω
  have step : θ + ω = x - y • ω := by
    simp [θ, add_smul, ← sub_sub]
  have t : τ*(y+1) - u θ = τ*y - u (x - y • ω) + roof θ := by
    rw [clock, step]; ring
  have a : z - β*(y+1) + v θ + turn θ = z - β*y + v (x - y • ω) := by
    rw [angle, step]; ring
  unfold lift
  dsimp only
  rw [t, ret, a, step]

/-- The same chart covers every section launch, including all rotations
and time translates, and intertwines the two commuting actions. -/
theorem straighten (flow : ℝ → X → X) (rot : ℝ → X → X)
    (ht : 0 < τ)
    (time : ∀ θ s a t, flow t (state θ s a) = state θ (s+t) a)
    (spin : ∀ θ s a b, rot b (state θ s a) = state θ s (a+b))
    (period : ∀ θ s a, state θ s (a+1) = state θ s a)
    (base : ∀ θ s a (m : Fin d → ℤ), state (θ + fun i => (m i : ℝ)) s a = state θ s a)
    (roof turn : (Fin d → ℝ) → ℝ)
    (ret : ∀ θ s a, state θ (s + roof θ) a = state (θ + ω) s (a + turn θ))
    (clock : ∀ θ, roof θ = τ + u (θ + ω) - u θ)
    (angle : ∀ θ, turn θ = β + v (θ + ω) - v θ)
    (pu : ∀ θ (m : Fin d → ℤ), u (θ + fun i => (m i : ℝ)) = u θ)
    (pv : ∀ θ (m : Fin d → ℤ), v (θ + fun i => (m i : ℝ)) = v θ) :
    let K := lift state ω τ β u v
    (∀ x y z (m : Fin d → ℤ), K (x + fun i => (m i : ℝ)) y z = K x y z) ∧
    (∀ x y z, K x (y+1) z = K x y z) ∧
    (∀ x y z, K x y (z+1) = K x y z) ∧
    (∀ x y z t b, rot b (flow t (K x y z)) =
      K (x + (t/τ) • ω) (y + t/τ) (z + β*(t/τ) + b)) ∧
    (∀ θ s a, ∃ x y z, K x y z = state θ s a) := by
  refine ⟨?_, seam state ω τ β u v roof turn ret clock angle, ?_, ?_, ?_⟩
  · intro x y z m
    simp only [lift, add_sub_right_comm x _ (y • ω), pu, pv, base]
  · intro x y z
    simp only [lift]
    rw [show z + 1 - β*y + v (x - y • ω) = z - β*y + v (x - y • ω) + 1 by ring, period]
  · intro x y z t b
    simp only [lift, time, spin, add_smul, add_sub_add_right_eq_sub]
    congr 1
    · field_simp; ring
    · ring
  · intro θ s a
    let y := (s + u θ) / τ
    refine ⟨θ + y • ω, y, a + β*y - v θ, ?_⟩
    simp only [lift, add_sub_cancel_right]
    rw [show τ*y - u θ = s by unfold y; field_simp; ring,
      show a + β*y - v θ - β*y + v θ = a by ring]

end Suspension

/-- Linear oracle precision is enough even when the internal Taylor
precision is cubic. Pay launch uncertainty in the same initial defect
as the rounded lift. `E` bounds horizon, kernel and quadratic remainder. -/
theorem margin {E H M L δ η ε r : ℝ} (big : 1 ≤ E)
    (hh : 0 ≤ H) (hH : H ≤ E) (hm : 0 ≤ M) (hM : M ≤ E) (hL : L ≤ E)
    (hr : 0 < r) (small : 16 * E^4 * r ≤ 1)
    (init : δ ≤ r^2) (res : η ≤ r^2) (kernel : ε ≤ r^2) :
    2 * (M*δ + H*(ε*r + M*(η + L*r^2))) < r := by
  have hE : 0 < E := zero_lt_one.trans_le big
  have h1 : r ≤ 1 := le_trans (le_mul_of_one_le_left hr.le
    (show 1 ≤ 16 * E^4 by nlinarith [one_le_pow₀ big (n := 4)])) small
  calc
    _ ≤ 2 * (M*r^2 + H*(r^2*r + M*(r^2 + E*r^2))) := by gcongr
    _ ≤ 2 * (E*r^2 + E*(r^2*1 + E*(r^2 + E*r^2))) := by gcongr
    _ = 2 * (E + E + E^2 + E^3) * r^2 := by ring
    _ ≤ 2 * (E^4 + E^4 + E^4 + E^4) * r^2 := by
      have h := pow_le_pow_right₀ big (show 1 ≤ 4 by decide)
      rw [pow_one] at h
      gcongr <;> norm_num
    _ = 16 * E^4 * r * r / 2 := by ring
    _ < r := by linarith [mul_le_mul_of_nonneg_right small hr.le]

/-- Even if the suspension covers its image several times, a period
would repeat two of the phase pairs above the launch. No condition on
the reconstructed rotation number is required. -/
theorem no_period {X : Type*} (path : ℝ → X) {τ w : ℝ} (ht : 0 < τ)
    (irr : ∀ k m : ℤ, k ≠ 0 → w * k ≠ m)
    (fibre : {p : ℝ × ℝ | ∃ t, path t = path 0 ∧
      p = (Int.fract (t/τ), Int.fract (w*(t/τ)))}.Finite)
    {T : ℝ} (hT : T ≠ 0) : ¬ Function.Periodic path T := by
  intro per
  let _ := fibre.fintype
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ =>
    (⟨_, n*T, per.nat_mul_eq n, rfl⟩ : ↥{p : ℝ × ℝ | ∃ t, path t = path 0 ∧
      p = (Int.fract (t/τ), Int.fract (w*(t/τ)))}))
  let a := i*T/τ
  let b := j*T/τ
  have e : (Int.fract a, Int.fract (w*a)) = (Int.fract b, Int.fract (w*b)) :=
    congrArg Subtype.val eq
  obtain ⟨h,h'⟩ := Prod.mk.inj e
  have diff (x y : ℝ) (f : Int.fract x = Int.fract y) :
      ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) = x - y := by
    rw [Int.cast_sub]
    unfold Int.fract at f
    linarith
  apply irr (⌊a⌋ - ⌊b⌋) (⌊w*a⌋ - ⌊w*b⌋)
  · intro h0
    have d := diff a b h
    rw [h0, Int.cast_zero] at d
    have same := mul_right_cancel₀ hT ((div_left_inj₀ ht.ne').mp (sub_eq_zero.mp d.symm :
      (i:ℝ)*T/τ = j*T/τ))
    exact ne (by exact_mod_cast same)
  · rw [diff a b h, diff _ _ h', mul_sub]

/-- No measurable selection of tori or of a budget on the levels is
needed. Even a null *outer* measure would force almost all slices null. -/
theorem slices {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [SFinite ν] {D : Set A} {S : Set (A × B)}
    (pos : 0 < μ D) (fibres : ∀ x ∈ D, 0 < ν (Prod.mk x ⁻¹' S)) :
    0 < μ.prod ν S := by
  by_contra! h
  have ae := Measure.measure_ae_null_of_prod_null (nonpos_iff_eq_zero.mp h)
  obtain ⟨x,hx,hzero⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae pos.ne'
    (ae_restrict_of_ae ae)
  exact (fibres x hx).ne' hzero

/-- Levels, reduced section and patch have dimensions (2,4,2) in
the plane and (2,6,4) in space, including two spin directions.
`null` is the nonsingular flow-box change of variables, and `classes`
are compact launch sets with a common analytic budget per index. -/
theorem uniform {r s d : ℕ} (levels : Set Phase) (patch : Set (Fin r → ℝ))
    (island : Phase → Set (Fin s → ℝ))
    (launch : Phase × (Fin s → ℝ) × (Fin r → ℝ) → (Fin d → ℝ))
    (classes : ℕ → Set (Fin d → ℝ))
    (hl : 0 < volume levels) (hp : 0 < volume patch)
    (hi : ∀ l ∈ levels, 0 < volume (island l))
    (null : ∀ S : Set (Fin d → ℝ), volume S = 0 → volume (launch ⁻¹' S) = 0)
    (cover : ∀ l ∈ levels, ∀ q ∈ island l, ∀ a ∈ patch, ∃ j, launch (l,q,a) ∈ classes j) :
    ∃ j, 0 < volume (classes j) := by
  by_contra! h
  have hz := null (⋃ j, classes j) (measure_iUnion_null fun j => nonpos_iff_eq_zero.mp (h j))
  apply ne_of_gt _ hz
  apply slices hl
  intro l hl'
  apply slices (hi l hl')
  intro q hq
  exact hp.trans_le (measure_mono fun a ha => mem_iUnion.mpr (cover l hl' q hq a ha))

/-- The fourth-power restart condition holds for the exact integer
horizon of R16c. Use the full launch dimension in the denominator. -/
theorem grid {d : ℕ} {a : Fin d → ℝ} {S : Set (Fin d → ℝ)} {ε : ℝ}
    (box : S ⊆ cube a 1) (pos : 0 < volume S) (he : 0 < ε)
    (Good : ℕ → (Fin d → ℝ) → Prop)
    (transfer : ∀ x ∈ S, ∀ B : ℕ, ∀ y, ((2:ℝ)^(B/5))^4 * ‖x-y‖ < ε → Good B y) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ B : ℕ in atTop,
      ∃ G : Finset (Fin d → Fin (2^B)), η * ((2:ℝ)^B)^d ≤ G.card ∧
        ∀ i ∈ G, Good B (corner a (1/2^B) i) := by
  have finite : volume (cube a 1) ≠ ⊤ := by simp [cube, Real.volume_pi_Ico]
  refine ⟨volume.real S, ENNReal.toReal_pos pos.ne' (measure_ne_top_of_subset box finite), ?_⟩
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/ε) (by norm_num : (1:ℝ) < 2)
  filter_upwards [eventually_ge_atTop (5*k)] with B hB
  have side : ((2^B : ℕ) : ℝ) * (1/2^B) = 1 := by push_cast; field_simp
  obtain ⟨G,hG,count⟩ := fraction (2^B) (h := 1/2^B) (by positivity)
    (S := S) (a := a) (by rwa [side]) (Good B) (by
      intro x hx y near
      apply transfer x hx
      calc
        _ ≤ ((2:ℝ)^(B/5))^4 * (1/2^B) := by gcongr
        _ ≤ 1/2^k := by
          rw [← pow_mul, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity),
            ← pow_add, one_mul]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        _ < ε := by rwa [div_lt_iff₀ (by positivity), mul_comm, ← div_lt_iff₀ he])
  rw [side, one_pow, mul_one] at count
  exact ⟨G, by simpa using count, hG⟩

end ThreeBody.EightSuspension

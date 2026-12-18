module

public import ThreeBody.PlanetaryBlocks
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-78 / R18. Two ingredients for long flights: a Taylor bound on a
whole block of variable-period turns, and a grid count from a patch
covered by a section map. Neither assumes a distribution of phases. -/
@[expose] public section
noncomputable section
namespace ThreeBody.ReturnStrip
open PlanetaryBlocks Set Metric MeasureTheory

section Turns
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Multiply the *displacement*, not the duration, by `z`. -/
def block (D : E → E) (x : E) (n : ℕ) (z : ℂ) : E :=
  (fun y => y + z • D y)^[n] x

theorem block_add (D : E → E) (x : E) (m n : ℕ) (z : ℂ) :
    block D x (m+n) z = block D (block D x n z) m z :=
  Function.iterate_add_apply _ _ _ _

theorem turn_disk {D : E → E} {x : E} {r δ : ℝ} (hd : 0 ≤ δ)
    (hol : DifferentiableOn ℂ D (ball x r))
    (small : ∀ y ∈ ball x r, ‖D y‖ ≤ δ)
    (n : ℕ) (room : n * (2*δ) < r) :
    DifferentiableOn ℂ (block D x n) (closedBall 0 2) ∧
    ∀ z ∈ closedBall (0 : ℂ) 2, dist (block D x n z) x ≤ n * (2*δ) := by
  induction n with
  | zero =>
    simp only [block, Function.iterate_zero, id_eq, dist_self, Nat.cast_zero, zero_mul]
    exact ⟨differentiableOn_const _, fun _ _ => le_rfl⟩
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at room ⊢
    obtain ⟨diff, bound⟩ := ih (by linarith)
    have inside : MapsTo (block D x n) (closedBall 0 2) (ball x r) :=
      fun z hz => mem_ball.mpr ((bound z hz).trans_lt (by linarith))
    have step : block D x (n+1) =
        fun z => block D x n z + z • D (block D x n z) := by
      funext z
      exact Function.iterate_succ_apply' _ _ _
    rw [step]
    refine ⟨diff.add (differentiableOn_id.smul (hol.comp diff inside)), ?_⟩
    intro z hz
    have h : ‖z‖ ≤ 2 := by simpa using mem_closedBall.mp hz
    refine (dist_triangle _ (block D x n z) _).trans ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, add_comm]
    exact add_le_add (bound z hz) (mul_le_mul h (small _ (inside hz)) (norm_nonneg _) (by norm_num))

/-- A bound independent of the number of turns at a fixed displacement budget. -/
theorem power_tail [CompleteSpace E] {D : E → E} {x : E} {r δ : ℝ} (hd : 0 ≤ δ)
    (hol : DifferentiableOn ℂ D (ball x r))
    (small : ∀ y ∈ ball x r, ‖D y‖ ≤ δ)
    (n : ℕ) (room : n * (2*δ) < r) (q : ℕ) :
    ‖(∑ i ∈ Finset.range q, coeff (fun z => block D x n z - x) i) -
      ((fun y => y + D y)^[n] x - x)‖ ≤ 2*r / 2^q := by
  obtain ⟨diff, bound⟩ := turn_disk hd hol small n room
  have h : DiffContOnCl ℂ (fun z => block D x n z - x) (ball 0 2) :=
    ((diff.sub (differentiableOn_const x)).mono closure_ball_subset_closedBall).diffContOnCl
  have b : ∀ z ∈ sphere (0 : ℂ) 2, ‖block D x n z - x‖ ≤ r :=
    fun z hz => by
      rw [← dist_eq_norm]
      exact (bound z (sphere_subset_closedBall hz)).trans room.le
  have e : block D x n 1 = (fun y => y + D y)^[n] x := by simp [block]
  simpa only [e] using normal_tail h b q
end Turns

/-- The map is from normalized launch parameters to return coordinates.
It need not be injective. `transfer` includes all rational rounding. -/
theorem patch_grid {d N : ℕ} (hN : 0 < N)
    {a : Fin d → ℝ} {S P : Set (Fin d → ℝ)}
    (box : S ⊆ cube a 1) (hs : MeasurableSet S)
    {f : (Fin d → ℝ) → Fin d → ℝ}
    {A : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    (diff : ∀ x ∈ S, HasFDerivWithinAt f (A x) S x)
    {K : ℝ} (hk : 0 < K) (jac : ∀ x ∈ S, |(A x).det| ≤ K)
    (cover : P ⊆ f '' S)
    (Good : (Fin d → ℝ) → Prop)
    (transfer : ∀ x ∈ S, ∀ y, ‖x-y‖ ≤ 1/N → Good y) :
    ∃ G : Finset (Fin d → Fin N),
      volume.real P / K * (N : ℝ)^d ≤ G.card ∧
      ∀ i ∈ G, Good (corner a (1/N) i) := by
  have fin : volume S ≠ ⊤ := measure_ne_top_of_subset box (by
    simp [cube, Real.volume_pi_Ico])
  have vol : volume P ≤ ENNReal.ofReal K * volume S := by
    refine (measure_mono cover).trans
      ((addHaar_image_le_lintegral_abs_det_fderiv volume hs diff).trans ?_)
    calc
      _ ≤ ∫⁻ _ in S, ENNReal.ofReal K ∂volume :=
        setLIntegral_mono' hs (fun x hx => ENNReal.ofReal_le_ofReal (jac x hx))
      _ = _ := by simp
  have lower : volume.real P / K ≤ volume.real S := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin) vol
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hk.le, mul_comm] at h
    exact (div_le_iff₀ hk).mpr h
  have side : (N : ℝ) * (1/N) = 1 := by field_simp
  have sub : S ⊆ cube a (N * (1/N)) := by rwa [side]
  obtain ⟨G,good,count⟩ := fraction N (by positivity) sub Good transfer
  rw [side, one_pow, mul_one] at count
  exact ⟨G, (mul_le_mul_of_nonneg_right lower (by positivity)).trans count, good⟩

abbrev SectionPoint := Fin 11 → ℝ

/-- Order: mean anomaly, scaled energy deficit, nine other coordinates. -/
def width (i : Fin 11) : ℝ :=
  if i.val = 0 then 1/4 else if i.val = 1 then 2/3 else 4/5

def patch (b : SectionPoint) : Set SectionPoint :=
  Set.pi univ fun i => Ico (b i) (b i + width i)

theorem one_percent {N : ℕ} (hN : 0 < N)
    {S : Set SectionPoint} (box : S ⊆ cube 0 1) (hs : MeasurableSet S)
    {f : SectionPoint → SectionPoint}
    {A : SectionPoint → SectionPoint →L[ℝ] SectionPoint}
    (diff : ∀ x ∈ S, HasFDerivWithinAt f (A x) S x)
    (jac : ∀ x ∈ S, |(A x).det| ≤ 2)
    {b : SectionPoint} (cover : patch b ⊆ f '' S)
    (Good : SectionPoint → Prop)
    (transfer : ∀ x ∈ S, ∀ y, ‖x-y‖ ≤ 1/N → Good y) :
    ∃ G : Finset (Fin 11 → Fin N),
      (N : ℝ)^11 / 100 ≤ G.card ∧ ∀ i ∈ G, Good (corner 0 (1/N) i) := by
  obtain ⟨G, bound, good⟩ := patch_grid hN box hs diff (by norm_num) jac cover Good transfer
  have le : b ≤ fun i => b i + width i := by
    intro i
    apply le_add_of_nonneg_right
    unfold width
    split_ifs <;> norm_num
  have vol : 1/100 ≤ volume.real (patch b) / 2 := by
    unfold Measure.real patch
    rw [Real.volume_pi_Ico_toReal le]
    simp only [add_sub_cancel_left]
    norm_num [Fin.prod_univ_succ, width]
  refine ⟨G, ?_, good⟩
  rw [div_eq_inv_mul]
  exact (mul_le_mul_of_nonneg_right (by simpa using vol) (by positivity)).trans bound

end ThreeBody.ReturnStrip

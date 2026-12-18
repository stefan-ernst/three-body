module

public import ThreeBody.EndpointDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-100. From two-real-state tests at the dyadic dates to a
uniform secant bound, then a variational estimate. The checker does
not receive the prefixes used in the proof. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointProbe
open Set BlockArc BlockCheck BlockLearn EndpointDomain PredictionTarget

/-- The start sets need no lower bound on interior radius. Only
compare pairs of links whose starts are close enough. -/
structure Pairs (c : Data) (gap : Z → Z → ℝ) (r : ℕ → ℝ) : Prop where
  nest : ∀ j < top c, r (j+1) ≤ r j
  half : ∀ j < top c, ∀ x y u v, domain c (j+1) x → domain c (j+1) u →
    link c j x y → link c j u v → gap x u ≤ r (j+1) → gap y v ≤ r j

/-- Descend to the single short cell containing an arbitrary time.
At most one pair of complete halves is used per level. The last
fraction can equal one, including at the final endpoint. -/
theorem Pairs.locate {q : Query} {c : Data} {gap : Z → Z → ℝ} {r : ℕ → ℝ}
    (p : Pairs c gap r) (a : Pass q c) {x y : ℝ → Z} {H : ℝ}
    (dx : ∀ t ∈ Icc 0 H, HasDerivAt x (vector q.m (step q c) (x t)) t)
    (dy : ∀ t ∈ Icc 0 H, HasDerivAt y (vector q.m (step q c) (y t)) t)
    (j : ℕ) (hj : j ≤ top c) (s t : ℝ) (hs : 0 ≤ s)
    (ht : t ∈ Icc (0:ℝ) (2^j)) (fin : s+t ≤ H)
    (hx : domain c j (x s)) (hy : domain c j (y s)) (near : gap (x s) (y s) ≤ r j) :
    ∃ u, 0 ≤ u ∧ s+t-u ∈ Icc (0:ℝ) 1 ∧
      domain c 0 (x u) ∧ domain c 0 (y u) ∧ gap (x u) (y u) ≤ r 0 := by
  induction j generalizing s t with
  | zero => exact ⟨s,hs,by simpa using ht,hx,hy,near⟩
  | succ j ih =>
    have lt : j < top c := hj
    have left := a.nest j lt _ hx
    have other := a.nest j lt _ hy
    by_cases early : t ≤ 2^j
    · exact ih lt.le s t hs ⟨ht.1,early⟩ fin left other (near.trans (p.nest j lt))
    have pos : (0:ℝ) ≤ 2^j := by positivity
    have first := (a.prefix dx j lt.le s (2^j) hs ⟨pos,le_rfl⟩ (by linarith) left).2 rfl
    have second := (a.prefix dy j lt.le s (2^j) hs ⟨pos,le_rfl⟩ (by linarith) other).2 rfl
    have split : (2:ℝ)^(j+1) = 2^j + 2^j := by ring
    have right := ih lt.le (s+2^j) (t-2^j) (by linarith)
      ⟨by linarith,by linarith [ht.2]⟩ (by linarith)
      (a.middle j lt _ _ hx first) (a.middle j lt _ _ hy second)
      (p.half j lt _ _ _ _ hx hy first second near)
    rwa [show s+2^j+(t-2^j) = s+t by ring] at right

/-- A noisy pair inequality supplies each step of the ladder. -/
theorem descend {L δ d e r : ℝ} (hl : 1 ≤ L) (hr : 0 ≤ r) (hd : d ≤ r) (noise : δ ≤ r)
    (pair : e ≤ L*d + δ) : e ≤ (2*L)*r := by
  nlinarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ L by linarith)]

theorem field_gain {q : Query} {c : Data} (a : Pass q c) {x y : Z}
    (hx : ‖x‖ ≤ (c.R:ℝ)) (hy : ‖y‖ ≤ (c.R:ℝ)) :
    ‖vector q.m (step q c) x - vector q.m (step q c) y‖ ≤ 1/4 * ‖x-y‖ := by
  have h := a.small.small
  have hr := zero_le_one.trans h.box
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have eq (z : Z) : vector q.m (step q c) z i =
      MvPolynomial.eval z (Cell.vector q.m (step q c) i) := by
    simp [vector,Cell.vector,Cell.map_raw]
  rw [Pi.sub_apply, Real.norm_eq_abs, eq, eq]
  apply (CellLie.eval_lip h.box hx hy _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have deg : ((Cell.vector q.m (step q c) i).totalDegree:ℝ) ≤ 5 := by
    exact_mod_cast h.degree i
  have b := mul_le_mul (h.size i) (pow_le_pow_right₀ h.box (h.degree i))
    (by positivity) h.nonneg
  apply (mul_le_mul b deg (by positivity) (mul_nonneg h.nonneg (by positivity))).trans
  linarith [h.step]

/-- Bridge the last partial cell in the lifted space. The maximum
is taken only on this interval, without a mesh-length loss. -/
theorem partial_gain {q : Query} {c : Data} (a : Pass q c) {x y : ℝ → Z} {u t : ℝ}
    (hu : u ≤ t) (len : t-u ≤ 1)
    (dx : ∀ s ∈ Icc u t, ‖x s‖ ≤ (c.R:ℝ) ∧ HasDerivAt x (vector q.m (step q c) (x s)) s)
    (dy : ∀ s ∈ Icc u t, ‖y s‖ ≤ (c.R:ℝ) ∧ HasDerivAt y (vector q.m (step q c) (y s)) s) :
    ‖x t-y t‖ ≤ 2*‖x u-y u‖ := by
  let z := fun s => x s - y s
  have dz (s) (hs : s ∈ Icc u t) := (dx s hs).2.fun_sub (dy s hs).2
  have cz : ContinuousOn z (Icc u t) := fun s hs => (dz s hs).continuousAt.continuousWithinAt
  obtain ⟨v,hv,peak⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hu) cz.norm
  have bd (s) (hs : s ∈ Icc u t) :=
    (field_gain a (dx s hs).1 (dy s hs).1).trans
      (mul_le_mul_of_nonneg_left (peak hs) (by norm_num))
  have diff := (convex_Icc u t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (dz s hs).hasDerivWithinAt) bd (left_mem_Icc.mpr hu) hv
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hv.1)] at diff
  refine (peak (right_mem_Icc.mpr hu)).trans ?_
  change ‖z v‖ ≤ 2*‖z u‖
  have b := diff.trans (mul_le_of_le_one_right (by positivity) (by linarith [hv.2]))
  change ‖z v - z u‖ ≤ 1/4 * ‖z v‖ at b
  linarith [norm_le_norm_sub_add (z v) (z u), norm_nonneg (z u)]

/-- The two-copy tests, plus a graph comparison at level zero,
control the lifted displacement at *every* time in a real flight. -/
theorem Pairs.throughout {q : Query} {c : Data} {gap : Z → Z → ℝ} {r : ℕ → ℝ}
    (p : Pairs c gap r) (a : Pass q c) {x y : ℝ → Z}
    (dx : ∀ t ∈ Icc 0 ((2:ℝ)^(top c)), HasDerivAt x (vector q.m (step q c) (x t)) t)
    (dy : ∀ t ∈ Icc 0 ((2:ℝ)^(top c)), HasDerivAt y (vector q.m (step q c) (y t)) t)
    (hx : domain c (top c) (x 0)) (hy : domain c (top c) (y 0))
    (near : gap (x 0) (y 0) ≤ r (top c))
    (lift : ∀ v w, domain c 0 v → domain c 0 w → gap v w ≤ r 0 →
      ‖v-w‖ ≤ 4*(c.R:ℝ)^2*r 0)
    {t : ℝ} (ht : t ∈ Icc 0 ((2:ℝ)^(top c))) :
    ‖x t-y t‖ ≤ 8*(c.R:ℝ)^2*r 0 := by
  obtain ⟨u,hu,len,bx,by',dist⟩ := p.locate a dx dy _ le_rfl 0 t le_rfl ht
    (by simpa using ht.2) hx hy near
  rw [zero_add] at len
  have sub : Icc u t ⊆ Icc 0 ((2:ℝ)^(top c)) := Icc_subset_Icc hu ht.2
  have bound := partial_gain (x := x) (y := y) a (sub_nonneg.mp len.1) len.2
    (fun s hs => ⟨by simpa using (a.prefix dx _ le_rfl 0 s le_rfl (sub hs)
      (by simpa using (sub hs).2) hx).1,dx s (sub hs)⟩)
    (fun s hs => ⟨by simpa using (a.prefix dy _ le_rfl 0 s le_rfl (sub hs)
      (by simpa using (sub hs).2) hy).1,dy s (sub hs)⟩)
  exact bound.trans ((mul_le_mul_of_nonneg_left (lift _ _ bx by' dist)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

/-- `V` is the true fundamental matrix, `E` the secant frame and
`F = V⁻¹ E - I`. The norm inequalities also work in any chosen
coordinates. No bound on `V` appears in the inputs. -/
theorem bootstrap {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {V E F F' : ℝ → A} {H M k : ℝ}
    (hm : 0 ≤ M) (hk : 0 ≤ k) (small : k * (2*M) * H < 1/2)
    (init : F 0 = 0)
    (rate : ∀ s ∈ Icc 0 H, HasDerivAt F (F' s) s ∧ ‖F' s‖ ≤ k * ‖V s‖)
    (size : ∀ s ∈ Icc 0 H, ‖E s‖ ≤ M)
    (factor : ∀ s ∈ Icc 0 H, ‖V s - E s‖ ≤ ‖V s‖ * ‖F s‖)
    (t : ℝ) (ht : t ∈ Icc 0 H) :
    ‖V t‖ ≤ 2*M ∧ ‖V t - E t‖ ≤ 2*M * (k * (2*M) * H) := by
  have cont : ContinuousOn F (Icc 0 H) :=
    fun s hs => (rate s hs).1.continuousAt.continuousWithinAt
  have gain (s) (hs : s ∈ Icc 0 H) (low : ‖F s‖ < 1/2) : ‖V s‖ ≤ 2*M := by
    have bd := (factor s hs).trans (mul_le_mul_of_nonneg_left low.le (norm_nonneg _))
    linarith [size s hs,norm_le_norm_sub_add (V s) (E s)]
  have drift (u) (hu : u ∈ Icc 0 H) (low : ∀ s ∈ Ico 0 u, ‖F s‖ < 1/2) :
      ‖F u‖ ≤ k * (2*M) * H := by
    have sub : Ico 0 u ⊆ Icc 0 H := Ico_subset_Icc_self.trans (Icc_subset_Icc_right hu.2)
    have b := norm_image_sub_le_of_norm_deriv_right_le_segment
      (cont.mono (Icc_subset_Icc_right hu.2))
      (fun s hs => (rate s (sub hs)).1.hasDerivWithinAt)
      (fun s hs => (rate s (sub hs)).2.trans
        (mul_le_mul_of_nonneg_left (gain s (sub hs) (low s hs)) hk))
      u (right_mem_Icc.mpr hu.1)
    rw [init,sub_zero,sub_zero] at b
    exact b.trans (mul_le_mul_of_nonneg_left hu.2 (by positivity))
  have safe (u) (hu : u ∈ Icc 0 H) : ‖F u‖ < 1/2 := by
    by_contra! bad
    let S := {s ∈ Icc 0 H | 1/2 ≤ ‖F s‖}
    have closed : IsClosed S := isClosed_Icc.isClosed_le continuousOn_const cont.norm
    have compact : IsCompact S := isCompact_Icc.of_isClosed_subset closed (fun _ h => h.1)
    obtain ⟨v,hv,first⟩ := compact.exists_isLeast ⟨u,hu,bad⟩
    apply small.not_ge
    refine hv.2.trans (drift v hv.1 ?_)
    exact fun s hs => lt_of_not_ge fun h =>
      hs.2.not_ge (first ⟨⟨hs.1,hs.2.le.trans hv.1.2⟩,h⟩)
  have bound := gain t ht (safe t ht)
  have endpt := drift t ht (fun s hs => safe s ⟨hs.1,hs.2.le.trans ht.2⟩)
  exact ⟨bound,(factor t ht).trans (mul_le_mul bound endpt (norm_nonneg _) (by positivity))⟩

/-- Apply the estimate directly to a secant evolution `E' = A E + R`.
`W` is the inverse variation, with the relative bound furnished by
the constant symplectic form. Multiplication order is significant. -/
theorem frame {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    {V W E A R : ℝ → B} {H M C b : ℝ}
    (hm : 0 ≤ M) (hc : 0 ≤ C) (hb : 0 ≤ b)
    (small : C*b * (2*M) * H < 1/2)
    (init : W 0 * E 0 = 1)
    (inv : ∀ s ∈ Icc 0 H, V s * W s = 1)
    (dual : ∀ s ∈ Icc 0 H, ‖W s‖ ≤ C * ‖V s‖)
    (dw : ∀ s ∈ Icc 0 H, HasDerivAt W (-(W s * A s)) s)
    (de : ∀ s ∈ Icc 0 H, HasDerivAt E (A s * E s + R s) s)
    (size : ∀ s ∈ Icc 0 H, ‖E s‖ ≤ M)
    (rem : ∀ s ∈ Icc 0 H, ‖R s‖ ≤ b)
    (t : ℝ) (ht : t ∈ Icc 0 H) :
    ‖V t‖ ≤ 2*M ∧ ‖V t - E t‖ ≤ 2*M * (C*b * (2*M) * H) := by
  refine bootstrap (F := fun s => W s * E s - 1) (F' := fun s => W s * R s)
    hm (mul_nonneg hc hb) small (sub_eq_zero.mpr init) ?_ size ?_ t ht
  · intro s hs
    constructor
    · apply (((dw s hs).mul (de s hs)).sub_const 1).congr_deriv
      rw [neg_mul, mul_assoc, mul_add, neg_add_cancel_left]
    · exact (norm_mul_le ..).trans ((mul_le_mul (dual s hs) (rem s hs)
        (norm_nonneg _) (by positivity)).trans_eq (by ring))
  · intro s hs
    have eq : V s * (W s * E s - 1) = E s - V s := by
      rw [mul_sub, ← mul_assoc, inv s hs, one_mul, mul_one]
    rw [norm_sub_rev, ← eq]
    exact norm_mul_le ..

end ThreeBody.EndpointProbe

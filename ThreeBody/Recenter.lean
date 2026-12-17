module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import ThreeBody.PlanetaryBlocks
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-66 / R16d. Estimates after selecting the new action. The analytic
normal form is an external theorem. Time is real, even for complex data. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Recenter
open Set Metric

section Spin
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  (ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (u v : E)

/-- Remove the two transverse rotations, retaining the axial rotation.
The denominator is the signed component of spin along the chosen ray. -/
def project (x : E) : E :=
  x + (ω v x / ω u v) • u - (ω u x / ω u v) • v

theorem project_pairings (skew : ∀ x y, ω x y = -ω y x) (spin : ω u v ≠ 0)
    (x : E) :
    ω u (project ω u v x) = 0 ∧ ω v (project ω u v x) = 0 ∧
    ∀ l, ω l u = 0 → ω l v = 0 → ω l (project ω u v x) = ω l x := by
  have uu : ω u u = 0 := by linarith [skew u u]
  have vv : ω v v = 0 := by linarith [skew v v]
  refine ⟨?_, ?_, fun l hu hv => ?_⟩
  · simp [project, uu, div_mul_cancel₀ _ spin]
  · simp [project, vv, skew v u, div_mul_cancel₀ _ spin]
  · simp [project, hu, hv]

/-- The restriction to the common kernel of the two momentum rows is
nondegenerate, without requiring regularity of the third row. -/
theorem ray_nondegenerate (skew : ∀ x y, ω x y = -ω y x) (spin : ω u v ≠ 0)
    (nd : ∀ x, (∀ y, ω x y = 0) → x = 0) {l : E}
    (hu : ω u l = 0) (hv : ω v l = 0)
    (rad : ∀ y, ω u y = 0 → ω v y = 0 → ω l y = 0) : l = 0 := by
  apply nd
  intro y
  obtain ⟨a,b,h⟩ := project_pairings ω u v skew spin y
  rw [← h l (by rw [skew, hu, neg_zero]) (by rw [skew, hv, neg_zero])]
  exact rad _ a b

/-- Projecting dual columns preserves duality but can destroy isotropy.
Correct by half the skew pairing in tangent directions. Any row `a`
annihilating both families (in particular either spin row) is preserved. -/
theorem canonical_duals {n : ℕ} (L W : Fin n → E)
    (skew : ∀ x y, ω x y = -ω y x) (iso : ∀ i j, ω (L i) (L j) = 0)
    (dual : ∀ i j, ω (L i) (W j) = if i = j then 1 else 0) :
    let N := fun j => W j + ∑ k, (ω (W k) (W j) / 2) • L k
    (∀ i j, ω (L i) (N j) = if i = j then 1 else 0) ∧
    (∀ i j, ω (N i) (N j) = 0) ∧
    ∀ a, (∀ j, ω a (L j) = 0) → (∀ j, ω a (W j) = 0) → ∀ j, ω a (N j) = 0 := by
  intro N
  have h (i j) : ω (L i) (N j) = if i = j then 1 else 0 := by
    simp [N, map_sum, dual, iso]
  refine ⟨h, ?_, fun a ha hw j => by simp [N, map_sum, ha, hw]⟩
  intro i j
  have eval (a : E) (k : Fin n) (d : ∀ t, ω (L t) a = if t = k then 1 else 0) (s) :
      ω a (N s) = ω a (W s) - ω (W k) (W s) / 2 := by
    have e (t) : ω a (L t) = -(if t = k then 1 else 0) := (skew _ _).trans (congrArg Neg.neg (d t))
    simp [N, map_sum, e, sub_eq_add_neg]
  rw [eval _ i (fun t => h t i) j, skew (N i) (W j), eval _ j (fun t => dual t j) i,
    skew (W j) (W i)]
  ring

end Spin

/-- `q` is the bilinear squared distance, not the squared Hermitian norm.
The polynomial lift has constant offsets even away from its physical graph. -/
theorem offset_rate {q w : ℝ → ℂ} {t : ℝ} {b : ℂ}
    (dq : HasDerivAt q (2*b) t) (dw : HasDerivAt w (-(w t)^3*b) t)
    (hw : w t ≠ 0) :
    HasDerivAt (fun s => (w s ^ 2)⁻¹ - q s) 0 t := by
  convert (((dw.pow 2).inv (pow_ne_zero 2 hw)).sub dq) using 1
  simp only [Pi.pow_apply]
  push_cast
  field_simp
  ring

section Drift
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The same estimate applies to the passive coordinates and constant
offsets. It only requires a bound up to the putative exit. -/
theorem displacement {x v : ℝ → E} {T d b : ℝ}
    (dx : ∀ t ∈ Icc 0 T, HasDerivAt x (v t) t)
    (init : ‖x 0‖ ≤ d) (rate : ∀ t ∈ Ico 0 T, ‖v t‖ ≤ b)
    (t : ℝ) (ht : t ∈ Icc 0 T) : ‖x t‖ ≤ d + t*b := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s hs => (dx s hs).hasDerivWithinAt) rate t ht
  linarith [norm_le_norm_sub_add (x t) (x 0)]

theorem offset_constant {q w : ℝ → ℂ} {b : ℝ → ℂ} {T : ℝ}
    (ht : 0 ≤ T) (dq : ∀ t ∈ Icc 0 T, HasDerivAt q (2*b t) t)
    (dw : ∀ t ∈ Icc 0 T, HasDerivAt w (-(w t)^3*b t) t)
    (hw : ∀ t ∈ Icc 0 T, w t ≠ 0) :
    (w T ^ 2)⁻¹ - q T = (w 0 ^ 2)⁻¹ - q 0 := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s hs => (offset_rate (dq s hs) (dw s hs) (hw s hs)).hasDerivWithinAt)
    (C := 0) (by simp) T (right_mem_Icc.mpr ht)
  simpa [sub_eq_zero] using h

/-- `x` is action minus the selected action, `y` is lifted phase
minus the translation at its selected frequency. -/
theorem drift {x u : ℝ → E} {y v : ℝ → F} {T d b L : ℝ}
    (hb : 0 ≤ b) (hl : 0 ≤ L)
    (dx : ∀ t ∈ Icc 0 T, HasDerivAt x (u t) t)
    (dy : ∀ t ∈ Icc 0 T, HasDerivAt y (v t) t)
    (ix : ‖x 0‖ ≤ d) (iy : ‖y 0‖ ≤ d)
    (hx : ∀ t ∈ Ico 0 T, ‖u t‖ ≤ b)
    (hy : ∀ t ∈ Ico 0 T, ‖v t‖ ≤ L*‖x t‖ + b)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖x t‖ ≤ d + T*b ∧ ‖y t‖ ≤ d + T*(L*(d+T*b)+b) := by
  have h (s : ℝ) (hs : s ∈ Icc 0 T) : ‖x s‖ ≤ d + T*b :=
    (displacement dx ix hx s hs).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hs.2 hb))
  have rate (s : ℝ) (hs : s ∈ Ico 0 T) : ‖v s‖ ≤ L*(d+T*b)+b :=
    (hy s hs).trans (add_le_add
      (mul_le_mul_of_nonneg_left (h s (Ico_subset_Icc_self hs)) hl) le_rfl)
  have nn : 0 ≤ d + T*b := (norm_nonneg _).trans (h t ht)
  exact ⟨h t ht, (displacement dy iy rate t ht).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht.2 (by positivity)))⟩

/-- At a first contact with either boundary the drift bounds contradict
the two strict margins. No arithmetical assumption on the new frequency. -/
theorem no_contact {x u : ℝ → E} {y v : ℝ → F} {T d b L r σ : ℝ}
    (hb : 0 ≤ b) (hl : 0 ≤ L)
    (dx : ∀ t ∈ Icc 0 T, HasDerivAt x (u t) t)
    (dy : ∀ t ∈ Icc 0 T, HasDerivAt y (v t) t)
    (ix : ‖x 0‖ ≤ d) (iy : ‖y 0‖ ≤ d)
    (rates : ∀ t ∈ Ico 0 T, ‖x t‖ < r → ‖y t‖ < σ →
      ‖u t‖ ≤ b ∧ ‖v t‖ ≤ L*‖x t‖ + b)
    (ar : d + T*b < r) (pr : d + T*(L*(d+T*b)+b) < σ) :
    ∀ t ∈ Icc 0 T, ‖x t‖ < r ∧ ‖y t‖ < σ := by
  intro t ht
  let S := {s ∈ Icc 0 T | r ≤ ‖x s‖ ∨ σ ≤ ‖y s‖}
  have closed : IsClosed S := by
    have cx : ContinuousOn x (Icc 0 T) :=
      fun s hs => (dx s hs).continuousAt.continuousWithinAt
    have cy : ContinuousOn y (Icc 0 T) :=
      fun s hs => (dy s hs).continuousAt.continuousWithinAt
    rw [show S = {s ∈ Icc 0 T | r ≤ ‖x s‖} ∪ {s ∈ Icc 0 T | σ ≤ ‖y s‖}
      by ext; simp [S]]
    exact (isClosed_Icc.isClosed_le continuousOn_const cx.norm).union
      (isClosed_Icc.isClosed_le continuousOn_const cy.norm)
  by_contra bad
  have hit : t ∈ S := ⟨ht, by simpa only [not_and_or, not_lt] using bad⟩
  obtain ⟨s,hs,first⟩ := (isCompact_Icc.of_isClosed_subset closed
    (fun _ h => h.1)).exists_isLeast ⟨t,hit⟩
  have sub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hs.1.2
  have step (z : ℝ) (hz : z ∈ Ico 0 s) : ‖u z‖ ≤ b ∧ ‖v z‖ ≤ L*‖x z‖ + b := by
    have h : z ∈ Icc 0 T := sub (Ico_subset_Icc_self hz)
    exact rates z ⟨hz.1,hz.2.trans_le hs.1.2⟩
      (lt_of_not_ge fun a => hz.2.not_ge (first ⟨h, Or.inl a⟩))
      (lt_of_not_ge fun a => hz.2.not_ge (first ⟨h, Or.inr a⟩))
  obtain ⟨ax,ay⟩ := drift hb hl (fun z hz => dx z (sub hz)) (fun z hz => dy z (sub hz))
    ix iy (fun z hz => (step z hz).1) (fun z hz => (step z hz).2) s (right_mem_Icc.mpr hs.1.1)
  have hd := (norm_nonneg _).trans ix
  have st := hs.1.2
  have sp := hs.1.1
  have tp := sp.trans st
  rcases hs.2 with h | h
  · exact ar.not_ge ((h.trans ax).trans (by gcongr))
  · exact pr.not_ge ((h.trans ay).trans (by gcongr))

end Drift

/-- With `m=τ+1`, a mesh perturbation `D/2^B` fits inside one
quarter of the normal form radius `κ/L^m` for `L=1+log H`. -/
theorem mesh {D κ L c : ℝ} {m B : ℕ} (hd : 0 ≤ D) (hl : 0 < L)
    (slack : 4*D*c ≤ κ) (date : L^m ≤ c * 2^B) :
    D / 2^B ≤ (κ / L^m) / 4 := by
  have h := mul_le_mul_of_nonneg_left date (show 0 ≤ 4*D by positivity)
  have h' := mul_le_mul_of_nonneg_right slack (show (0 : ℝ) ≤ 2^B by positivity)
  field_simp
  linarith

/-- Keep the new action in the smaller tube when the near-identity transformation
has action correction `C r²`, and keep the new action in the interior. -/
theorem action_margin {E : Type*} [NormedAddCommGroup E] {x y : E} {C r : ℝ}
    (hr : 0 ≤ r) (small : C*r ≤ 1/4)
    (old : ‖x‖ ≤ r/4) (correction : ‖y-x‖ ≤ C*r^2) : ‖y‖ ≤ r/2 := by
  linarith [norm_le_norm_sub_add y x, mul_le_mul_of_nonneg_right small hr]

section Tube
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A bounded holomorphic tube controls the full variation, including
off-graph directions. Restrict to one complex line per unit vector. -/
theorem transport {f : E → F} {x : E} {A : E →L[ℂ] F} {R M : ℝ}
    (hr : 0 < R) (hm : 0 ≤ M) (df : HasFDerivAt f A x)
    (hol : ∀ v : E, ‖v‖ = 1 →
      DiffContOnCl ℂ (fun z : ℂ => f (x + z • v)) (ball 0 R))
    (bounded : ∀ y ∈ sphere x R, ‖f y‖ ≤ M) : ‖A‖ ≤ M/R := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  have d : HasDerivAt (fun z : ℂ => x + z • v) v 0 := by
    simpa using (((hasDerivAt_id' (0 : ℂ)).smul_const v).const_add x)
  have der : HasDerivAt (fun z : ℂ => f (x + z • v)) (A v) 0 :=
    HasFDerivAt.comp_hasDerivAt _ (by simpa using df) d
  rw [← der.deriv]
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr (hol v hv)
  intro z hz
  apply bounded
  simpa [mem_sphere_iff_norm, norm_smul, hv] using hz

open PlanetaryBlocks in
/-- The retraction fixes the translated graph point `z`, not the true
mesh start `x`. Pay for this mismatch before invoking the R16c tail. -/
theorem normal_tail [CompleteSpace F] {φ : E → F} {P : E → E} {x y z : E}
    {M R L δ ρ : ℝ} (hl : 0 ≤ L) (fix : P z = z)
    (lip : ‖P y - P z‖ ≤ L * ‖y-z‖) (near : ‖y-x‖ ≤ δ) (track : ‖x-z‖ ≤ ρ)
    (room : 2*((1+L)*(δ+ρ)) ≤ R)
    (hol : ∀ v : E, 2*‖v‖ ≤ R →
      DiffContOnCl ℂ (fun t : ℂ => φ (P y + t • v)) (ball 0 2))
    (bd : ∀ u ∈ closedBall (P y) R, ‖φ u‖ ≤ M) (k : ℕ) :
    ‖(∑ j ∈ Finset.range k, coeff (fun t : ℂ => φ (P y + t • (y-P y))) j) - φ y‖ ≤
      2*M / 2^k := by
  have h : 2*‖y-P y‖ ≤ R :=
    (mul_le_mul_of_nonneg_left (retract hl fix lip near track) (by norm_num)).trans room
  have bound (t : ℂ) (ht : t ∈ sphere (0 : ℂ) 2) : ‖φ (P y + t • (y-P y))‖ ≤ M := by
    apply bd
    have nt : ‖t‖ = 2 := by simpa [mem_sphere_iff_norm] using ht
    simpa [mem_closedBall_iff_norm, norm_smul, nt] using h
  simpa using PlanetaryBlocks.normal_tail (hol _ h) bound k

end Tube

open MeasureTheory PlanetaryBlocks in
/-- A single subset of the grid works for *every* date in the logarithmic
budget. The high-volume set may be the closure of the witness set.
`Good` can include both signs and every output precision. -/
theorem grid {d B m N : ℕ} {a : Fin d → ℝ} {S : Set (Fin d → ℝ)}
    {D c κ : ℝ} (hd : 0 ≤ D) (slack : 4*D*c ≤ κ)
    (box : S ⊆ cube a (N*(1/2^B)))
    (Good : (Fin d → ℝ) → ℝ → Prop)
    (transfer : ∀ x ∈ S, ∀ y H, 1 ≤ H →
      D*‖x-y‖ ≤ (κ/(1+Real.log H)^m)/4 → Good y H) :
    ∃ G : Finset (Fin d → Fin N),
      (∀ i ∈ G, ∀ H : ℝ, 1 ≤ H → (1+Real.log H)^m ≤ c*2^B →
        Good (corner a (1/2^B) i) H) ∧
      volume.real S * (N : ℝ)^d ≤ G.card * ((N : ℝ)*(1/2^B))^d := by
  apply fraction N (by positivity) box (fun y =>
    ∀ H : ℝ, 1 ≤ H → (1+Real.log H)^m ≤ c*2^B → Good y H)
  intro x hx y near H lo hi
  apply transfer x hx y H lo
  have h := mesh hd (show 0 < 1+Real.log H by linarith [Real.log_nonneg lo]) slack hi
  exact (mul_le_mul_of_nonneg_left near hd).trans (by simpa [div_eq_mul_inv] using h)

open Filter in
/-- `b = 2^δ`, `δ m < 1`. A fixed multiplier `A` allows the dyadic
horizon ceiling and the minimum horizon for the normal form. -/
theorem horizons {m : ℕ} {A b c : ℝ} (ha : 1 ≤ A) (hb : 1 ≤ b)
    (slow : b^m < 2) (hc : 0 < c) :
    ∀ᶠ B : ℕ in atTop, ∀ H : ℝ, 1 ≤ H → H ≤ A * Real.exp (b^B) →
      (1 + Real.log H)^m ≤ c * 2^B := by
  have bp := zero_lt_one.trans_le hb
  have ap := zero_lt_one.trans_le ha
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ b^m / 2) (by linarith)).const_mul ((2 + Real.log A)^m)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hc)] with B small
  intro H lo hi
  have t := Real.log_le_log (zero_lt_one.trans_le lo) hi
  rw [Real.log_mul ap.ne' (Real.exp_pos _).ne', Real.log_exp] at t
  have h : 1 + Real.log H ≤ (2 + Real.log A)*b^B := by
    nlinarith [one_le_pow₀ hb (n := B), Real.log_nonneg ha]
  refine (pow_le_pow_left₀ (by linarith [Real.log_nonneg lo]) h m).trans ?_
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity)] at small
  rw [mul_pow, ← pow_mul, Nat.mul_comm B, pow_mul]
  exact small.le

open Filter MeasureTheory PlanetaryBlocks in
/-- The transfer hypothesis is only needed on the witnesses `W`. A
high-density subset of their closure suffices for the count, even if
none of the witnesses themselves are rational. -/
theorem closure_grid {d m : ℕ} {S W : Set (Fin d → ℝ)}
    (sub : S ⊆ closure W) {A b D κ : ℝ} (ha : 1 ≤ A) (hb : 1 ≤ b)
    (slow : b^m < 2) (hd : 0 < D) (hk : 0 < κ)
    (Good : (Fin d → ℝ) → ℝ → Prop)
    (transfer : ∀ x ∈ W, ∀ y H, 1 ≤ H →
      D*‖x-y‖ ≤ (κ/(1+Real.log H)^m)/4 → Good y H) :
    ∀ᶠ B : ℕ in atTop, ∀ (a : Fin d → ℝ) (N : ℕ), S ⊆ cube a (N*(1/2^B)) →
      ∃ G : Finset (Fin d → Fin N),
        (∀ i ∈ G, ∀ H : ℝ, 1 ≤ H → H ≤ A * Real.exp (b^B) →
          Good (corner a (1/2^B) i) H) ∧
        volume.real S * (N : ℝ)^d ≤ G.card * ((N : ℝ)*(1/2^B))^d := by
  filter_upwards [horizons ha hb slow (by positivity : 0 < κ / (8*D))] with B budget
  intro a N box
  apply fraction N (by positivity) box (fun y =>
    ∀ H : ℝ, 1 ≤ H → H ≤ A * Real.exp (b^B) → Good y H)
  intro x hx y near H lo hi
  obtain ⟨w,hw,e⟩ := Metric.mem_closure_iff.mp (sub hx) (1/2^B) (by positivity)
  rw [dist_comm, dist_eq_norm] at e
  apply transfer w hw y H lo
  have margin := mesh (D := 2*D) (κ := κ) (by positivity)
    (by linarith [Real.log_nonneg lo]) (by field_simp; linarith) (budget H lo hi)
  apply le_trans _ margin
  have bound : ‖w-y‖ ≤ 2 * (1/2^B) := by
    have tri := dist_triangle w x y
    simp only [dist_eq_norm] at tri
    linarith
  exact (mul_le_mul_of_nonneg_left bound hd.le).trans_eq (by ring)

end ThreeBody.Recenter

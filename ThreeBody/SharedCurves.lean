module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-72 / R17. A finite obstruction to a shared linear time dictionary.
The test direction can change with both the launch witness and the scale.
Only the proposed time subspace must be shared. -/
@[expose] public section
noncomputable section
namespace ThreeBody.SharedCurves
open Finset Module Submodule
open scoped ComplexInnerProductSpace

section Library
variable {E X J G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype X] [Fintype J] [Fintype G]
  (W : Submodule ℂ E) [FiniteDimensional ℂ W]

/-- Each orthonormal test family spends at most the dimension of the
library, regardless of the condition number of the proposed columns. -/
theorem budget {v : J → E} (hv : Orthonormal ℂ v) :
    ∑ j, ‖W.orthogonalProjectionOnto (v j)‖^2 ≤ (finrank ℂ W : ℝ) := by
  let b := stdOrthonormalBasis ℂ W
  simp_rw [← b.sum_sq_norm_inner_left, inner_orthogonalProjectionOnto_eq_of_mem_right]
  rw [sum_comm]
  calc
    _ ≤ ∑ i, ‖(b i : E)‖^2 := sum_le_sum fun i _ => hv.sum_inner_products_le _
    _ = _ := by simp [Submodule.norm_coe, b.orthonormal.norm_eq_one]

/-- The signal's visible coordinate must come from the error or
the projection of its test direction onto the time library. -/
theorem visible {x y v : E} {M a : ℝ} (hy : y ∈ W) (hv : ‖v‖ = 1)
    (hx : ‖x‖ ≤ M) (ha : 0 ≤ a) (signal : a ≤ ‖⟪v,x⟫‖) :
    a^2 ≤ 2*‖x-y‖^2 + 2*M^2*‖W.orthogonalProjectionOnto v‖^2 := by
  have id : ⟪v,x⟫ = ⟪v-W.starProjection v,x-y⟫ + ⟪W.starProjection v,x⟫ := by
    rw [inner_sub_right, starProjection_inner_eq_zero _ _ hy,
      sub_zero, inner_sub_left, sub_add_cancel]
  have small : ‖v-W.starProjection v‖ ≤ 1 := by
    rw [← starProjection_orthogonal_val]
    exact (Wᗮ.norm_starProjection_apply_le v).trans_eq hv
  have h : a ≤ ‖x-y‖ + ‖W.orthogonalProjectionOnto v‖*M := by
    rw [id] at signal
    refine signal.trans ((norm_add_le _ _).trans (add_le_add ?_ ?_))
    · exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) small)
    · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  have sq := pow_le_pow_left₀ ha h 2
  linarith [sq_nonneg (‖x-y‖ - ‖W.orthogonalProjectionOnto v‖*M)]

/-- Sum over the incidence array. A launch may occur at many scales,
but within a scale it is charged at most once. -/
theorem incidence (row : X → J → G) (inj : ∀ j, Function.Injective fun x => row x j)
    (loss : G → ℝ) (nn : ∀ g, 0 ≤ loss g) :
    ∑ x, ∑ j, loss (row x j) ≤ (Fintype.card J : ℝ) * ∑ g, loss g := by
  classical
  rw [sum_comm]
  calc
    _ ≤ ∑ _j : J, ∑ g, loss g := by
      apply sum_le_sum
      intro j _
      rw [← sum_image (inj j).injOn]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun g _ _ => nn g)
    _ = _ := by simp

/-- Finite mean-square error inequality. No continuity, independence
or computability is required of the fitted rows `y`. -/
theorem table (row : X → J → G) (inj : ∀ j, Function.Injective fun x => row x j)
    (v : X → J → E) (orth : ∀ x, Orthonormal ℂ (v x))
    (z y : G → E) (fit : ∀ g, y g ∈ W) {a M : ℝ} (ha : 0 ≤ a)
    (size : ∀ g, ‖z g‖ ≤ M)
    (hit : ∀ x j, a ≤ ‖⟪v x j, z (row x j)⟫‖) :
    (Fintype.card X : ℝ) * Fintype.card J * a^2 ≤
      2 * Fintype.card J * (∑ g, ‖z g-y g‖^2) +
      2 * Fintype.card X * M^2 * finrank ℂ W := by
  have each (x : X) : (Fintype.card J : ℝ) * a^2 ≤
      2 * (∑ j, ‖z (row x j) - y (row x j)‖^2) + 2*M^2 * finrank ℂ W := by
    have h := sum_le_sum (s := univ) (fun j _ =>
      visible W (fit (row x j)) ((orth x).norm_eq_one j) (size _) ha (hit x j))
    rw [sum_const, card_univ, nsmul_eq_mul, sum_add_distrib, ← mul_sum, ← mul_sum] at h
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (budget W (orth x))
      (by positivity)))
  have h := sum_le_sum (s := univ) (fun x _ => each x)
  rw [sum_const, card_univ, nsmul_eq_mul, sum_add_distrib, ← mul_sum, sum_const,
    card_univ, nsmul_eq_mul] at h
  linarith [incidence row inj (fun g => ‖z g-y g‖^2) (fun _ => sq_nonneg _)]

/-- A fixed RMS tolerance suffices when the base witness count is
at least a fixed fraction `β` of the total launch count. -/
theorem rank {x j g r a M β loss : ℝ} (hx : 0 < x) (hj : 0 ≤ j)
    (many : β*g ≤ x) (err : 4*loss ≤ β*g*a^2)
    (bound : x*j*a^2 ≤ 2*j*loss + 2*x*M^2*r) :
    j*a^2 ≤ 4*M^2*r := by
  apply le_of_mul_le_mul_left _ hx
  linarith [mul_le_mul_of_nonneg_left
    (err.trans (mul_le_mul_of_nonneg_right many (sq_nonneg a))) hj]

end Library

section Fourier
open ZMod AddChar
variable {N : ℕ} [NeZero N]

def tone (k : ZMod N) : EuclideanSpace ℂ (ZMod N) :=
  WithLp.toLp 2 fun t => stdAddChar (k*t)

theorem tone_inner (k l : ZMod N) :
    ⟪tone k, tone l⟫ = if k=l then (N : ℂ) else 0 := by
  have conj (z : ZMod N) : (starRingEnd ℂ) (stdAddChar z) = stdAddChar (-z) := by
    rw [map_neg_eq_inv, Complex.inv_eq_conj (by simp [stdAddChar_apply])]
  rw [PiLp.inner_apply]
  change (∑ t : ZMod N, inner ℂ (stdAddChar (k*t)) (stdAddChar (l*t))) = _
  simp only [RCLike.inner_apply, conj, ← map_add_eq_mul, ← sub_eq_add_neg, ← sub_mul]
  split_ifs with h
  · simp [h, map_zero_eq_one, ZMod.card]
  · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar N (sub_ne_zero.mpr (Ne.symm h)))

def bin (k : ZMod N) := ((Real.sqrt N : ℂ)⁻¹) • tone k

theorem bins (N : ℕ) [NeZero N] : Orthonormal ℂ (bin (N := N)) := by
  rw [orthonormal_iff_ite]
  intro k l
  rw [bin, bin, inner_smul_left, inner_smul_right, tone_inner, map_inv₀,
    Complex.conj_ofReal]
  split_ifs
  · have e : (Real.sqrt N : ℂ)^2 = N := by
      exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg N)
    have h : (Real.sqrt N : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))).ne'
    field_simp
    exact e.symm
  · simp

/-- Zero padding allows a frequency mismatch giving at most half a
radian of phase error throughout the true samples. -/
theorem detune {n : ℕ} (θ : ℕ → ℝ) (small : ∀ t < n, |θ t| ≤ 1/2) :
    (n : ℝ)/2 ≤ ‖∑ t ∈ range n, Complex.exp (Complex.I * θ t)‖ := by
  have h := norm_sum_le_of_le (range n) (f := fun t =>
    1 - Complex.exp (Complex.I * θ t)) (n := fun _ => (1/2 : ℝ)) (by
      intro t ht
      rw [norm_sub_rev]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans
        (by simpa using small t (mem_range.mp ht)))
  rw [sum_sub_distrib, sum_const, sum_const, card_range, nsmul_eq_mul,
    nsmul_eq_mul, mul_one] at h
  have b := (norm_sub_norm_le _ _).trans h
  rw [Complex.norm_natCast] at b
  linarith

/-- An off-target sampled frequency separated from an alias contributes
a bounded *sum*, hence a vanishing mean. -/
theorem leakage {z : ℂ} {d : ℝ} (hz : ‖z‖ = 1) (hd : 0 < d)
    (away : d ≤ ‖z-1‖) (n : ℕ) : ‖∑ t ∈ range n, z^t‖ ≤ 2/d := by
  apply (le_div_iff₀ hd).mpr
  refine (mul_le_mul_of_nonneg_left away (norm_nonneg _)).trans ?_
  rw [← norm_mul, geom_sum_mul]
  exact (norm_sub_le _ _).trans (by simp [norm_pow, hz]; norm_num)

/-- The demodulated sum for one row consists of a selected tone, a
finite set of other tones and a tail. Only the finite set needs gaps. -/
theorem peak {ι : Type*} [Fintype ι] {n : ℕ} {A d : ℝ}
    {s c u : ℂ} {b z : ι → ℂ} {θ : ℕ → ℝ}
    (decomp : s = c * (∑ t ∈ range n, Complex.exp (Complex.I * θ t)) +
      (∑ i, b i * ∑ t ∈ range n, z i ^ t) + u)
    (line : A ≤ ‖c‖) (small : ∀ t < n, |θ t| ≤ 1/2)
    (hd : 0 < d) (unit : ∀ i, ‖z i‖ = 1) (away : ∀ i, d ≤ ‖z i-1‖)
    (rest : (∑ i, ‖b i‖ * (2/d)) + ‖u‖ ≤ A*n/4) : A*n/4 ≤ ‖s‖ := by
  have main := mul_le_mul_of_nonneg_right line (show 0 ≤ (n : ℝ)/2 by positivity)
  have lower := main.trans (mul_le_mul_of_nonneg_left (detune θ small) (norm_nonneg _))
  rw [← norm_mul] at lower
  have other : ‖∑ i, b i * ∑ t ∈ range n, z i ^ t‖ ≤ ∑ i, ‖b i‖ * (2/d) := by
    apply norm_sum_le_of_le
    intro i _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (leakage (unit i) hd (away i) n) (norm_nonneg _)
  have step (x y w : ℂ) : ‖x‖ ≤ ‖x+y+w‖ + ‖y‖ + ‖w‖ := by
    linarith [norm_sub_le (x+y) y, norm_sub_le (x+y+w) w,
      show ‖x+y-y‖ = ‖x‖ by rw [add_sub_cancel_right],
      show ‖x+y+w-w‖ = ‖x+y‖ by rw [add_sub_cancel_right]]
  rw [decomp]
  linarith [step (c * (∑ t ∈ range n, Complex.exp (Complex.I * θ t)))
    (∑ i, b i * ∑ t ∈ range n, z i ^ t) u]

/-- For each scale, the distinct base points must still give distinct
grid rows. For each base point, the distinct scales must still give
distinct Fourier bins. Both follow from the same margin test. -/
theorem separated {ι κ D : Type*} [PseudoMetricSpace D]
    (f : ι → κ) (p : ι → D) (q : κ → D) {δ : ℝ}
    (sep : ∀ i j, i ≠ j → 2*δ < dist (p i) (p j))
    (near : ∀ i, dist (p i) (q (f i)) ≤ δ) : Function.Injective f := by
  intro i j h
  by_contra ne
  have last := near i
  rw [h] at last
  linarith [sep i j ne, near j, dist_triangle_right (p i) (p j) (q (f j))]

/-- Finite dictionary theorem. Rows use Euclidean normalization, so
zero padding after dividing samples by the square root of their
original count preserves the RMS error. -/
theorem dictionary {X J G : Type*} [Fintype X] [Fintype J] [Fintype G]
    [Nonempty X] {r : ℕ} {M a β : ℝ}
    (row : X → J → G) (inj : ∀ j, Function.Injective fun x => row x j)
    (k : X → J → ZMod N) (distinct : ∀ x, Function.Injective (k x))
    (z y : G → EuclideanSpace ℂ (ZMod N))
    (curves : Fin r → EuclideanSpace ℂ (ZMod N)) (weights : G → Fin r → ℂ)
    (fit : ∀ g, y g = ∑ i, weights g i • curves i)
    (ha : 0 ≤ a) (size : ∀ g, ‖z g‖ ≤ M)
    (hit : ∀ x j, a ≤ ‖⟪bin (k x j), z (row x j)⟫‖)
    (many : β * Fintype.card G ≤ Fintype.card X)
    (err : 4 * (∑ g, ‖z g-y g‖^2) ≤ β * Fintype.card G * a^2) :
    (Fintype.card J : ℝ)*a^2 ≤ 4*M^2*r := by
  classical
  let W := Submodule.span ℂ (Set.range curves)
  have dim : finrank ℂ W ≤ r := by
    refine (finrank_span_le_card (Set.range curves)).trans ?_
    rw [Set.toFinset_card]
    simpa using Fintype.card_range_le curves
  have mem (g : G) : y g ∈ W := by
    rw [fit]
    exact W.sum_mem fun i _ => W.smul_mem _ (subset_span (Set.mem_range_self i))
  have h := table W row inj (fun x => bin ∘ k x)
    (fun x => (bins N).comp _ (distinct x)) z y mem ha size hit
  refine rank (by positivity) (by positivity) many err (h.trans ?_)
  gcongr

end Fourier

section Samples
open ZMod
variable {n N : ℕ} [NeZero N]

/-- Embed the sample vector into a possibly longer Fourier window.
The map is linear so any dictionary is carried over with the same weights. -/
def pad (n N : ℕ) [NeZero N] : (Fin n → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (ZMod N) where
  toFun f := ((Real.sqrt n : ℂ)⁻¹) • ∑ t : Fin n,
    f t • EuclideanSpace.single (t.val : ZMod N) (1 : ℂ)
  map_add' f g := by simp [add_smul, sum_add_distrib, smul_add]
  map_smul' c f := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_assoc]
    rw [smul_comm c]
    simp only [smul_sum]

theorem pad_norm (h : n ≤ N) (f : Fin n → ℂ) :
    ‖pad n N f‖^2 = (∑ t, ‖f t‖^2) / n := by
  have inj : Function.Injective (fun t : Fin n => (t.val : ZMod N)) := by
    intro i j he
    have e := congrArg ZMod.val he
    exact Fin.ext (by simpa only [ZMod.val_natCast_of_lt (i.isLt.trans_le h),
      ZMod.val_natCast_of_lt (j.isLt.trans_le h)] using e)
  have orth := (EuclideanSpace.orthonormal_single (𝕜 := ℂ)).comp _ inj
  have eq := orth.inner_sum f f univ
  rw [inner_self_eq_norm_sq_to_K] at eq
  simp only [Function.comp_apply, Complex.conj_mul', ← Complex.ofReal_pow,
    ← Complex.ofReal_sum] at eq
  simp only [pad, LinearMap.coe_mk, AddHom.coe_mk, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [div_eq_inv_mul]
  refine congrArg _ (Complex.ofReal_injective ?_)
  rw [Complex.ofReal_pow]
  exact eq

/-- The scalar demodulated sum before either normalization. -/
def raw (f : Fin n → ℂ) (k : ZMod N) : ℂ :=
  ∑ t : Fin n, f t * (starRingEnd ℂ) (stdAddChar (k * (t.val : ZMod N)))

theorem pad_bin (f : Fin n → ℂ) (k : ZMod N) :
    ‖⟪bin k, pad n N f⟫‖ = ‖raw f k‖ / (Real.sqrt N * Real.sqrt n) := by
  unfold bin pad
  rw [inner_smul_left, map_inv₀, Complex.conj_ofReal]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, inner_smul_right, inner_sum,
    EuclideanSpace.inner_single_right, one_mul,
    norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  change (Real.sqrt N)⁻¹ * ((Real.sqrt n)⁻¹ * ‖raw f k‖) = _
  rw [div_eq_inv_mul, mul_inv, mul_assoc]

/-- Resolve one demodulated line from finite data. `rem` includes the
unresolved Fourier tail as well as any tracking error. -/
theorem raw_peak {ι : Type*} [Fintype ι] {A d : ℝ} {f : Fin n → ℂ} {k : ZMod N}
    {c : ℂ} {b z : ι → ℂ} {θ : ℕ → ℝ} {rem : Fin n → ℂ}
    (decomp : ∀ t : Fin n, f t * (starRingEnd ℂ) (stdAddChar (k * (t.val : ZMod N))) =
      c * Complex.exp (Complex.I * θ t) + (∑ i, b i * z i ^ (t : ℕ)) + rem t)
    (line : A ≤ ‖c‖) (small : ∀ t < n, |θ t| ≤ 1/2)
    (hd : 0 < d) (unit : ∀ i, ‖z i‖ = 1) (away : ∀ i, d ≤ ‖z i-1‖)
    (rest : (∑ i, ‖b i‖ * (2/d)) + (∑ t, ‖rem t‖) ≤ A*n/4) :
    A*n/4 ≤ ‖raw f k‖ := by
  refine peak (u := ∑ t, rem t) ?_ line small hd unit away
    ((add_le_add le_rfl (norm_sum_le _ _)).trans rest)
  simp only [raw, decomp, sum_add_distrib, ← mul_sum]
  rw [sum_comm (f := fun t : Fin n => fun i => b i * z i ^ (t : ℕ))]
  simp_rw [← mul_sum, Fin.sum_univ_eq_sum_range]
  rw [Fin.sum_univ_eq_sum_range (fun t => Complex.exp (Complex.I * θ t)) n]

/-- Finite separation for the original unpadded scalar table. There
are no hypotheses on values between the sampled dates. -/
theorem samples {X J G : Type*} [Fintype X] [Fintype J] [Fintype G]
    [Nonempty X] [NeZero n] (h : n ≤ N) {r : ℕ} {M a β : ℝ}
    (row : X → J → G) (inj : ∀ j, Function.Injective fun x => row x j)
    (k : X → J → ZMod N) (distinct : ∀ x, Function.Injective (k x))
    (z y : G → Fin n → ℂ) (curves : Fin r → Fin n → ℂ) (weights : G → Fin r → ℂ)
    (fit : ∀ g t, y g t = ∑ i, weights g i * curves i t)
    (ha : 0 ≤ a) (hm : 0 ≤ M) (size : ∀ g t, ‖z g t‖ ≤ M)
    (hit : ∀ x j, a * (Real.sqrt N * Real.sqrt n) ≤ ‖raw (z (row x j)) (k x j)‖)
    (many : β * Fintype.card G ≤ Fintype.card X)
    (err : 4 * (∑ g, (∑ t, ‖z g t-y g t‖^2) / n) ≤ β * Fintype.card G * a^2) :
    (Fintype.card J : ℝ)*a^2 ≤ 4*M^2*r := by
  apply dictionary row inj k distinct (fun g => pad n N (z g)) (fun g => pad n N (y g))
    (fun i => pad n N (curves i)) weights _ ha _ _ many
  · simpa only [← map_sub, pad_norm h, Pi.sub_apply] using err
  · intro g
    have e : y g = ∑ i, weights g i • curves i := by
      ext t
      simp [fit]
    rw [e, map_sum]
    simp only [_root_.map_smul]
  · intro g
    have s : ‖pad n N (z g)‖^2 ≤ M^2 := by
      rw [pad_norm h, div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos n))]
      calc
        _ ≤ ∑ _ : Fin n, M^2 := sum_le_sum fun i _ =>
          pow_le_pow_left₀ (norm_nonneg _) (size g i) _
        _ = _ := by simp [mul_comm]
    nlinarith
  · intro x j
    rw [pad_bin, le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N)))
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))))]
    exact hit x j

end Samples

section Spectrum
open ZMod
variable {n : ℕ} [NeZero n]

/-- Frequencies in this section count cycles in the padded window,
so a physical frequency `ν` at spacing `1/L` has label `8*n*ν/L`. -/
def phase (n : ℕ) (u : ℝ) (t : ℕ) := 2 * Real.pi * u * t / (8*n)

def wave (n : ℕ) (u : ℝ) (t : ℕ) := Complex.exp (Complex.I * phase n u t)

theorem rounded_phase (u : ℝ) {t : ℕ} (ht : t < n) :
    |phase n (u - round u) t| ≤ 1/2 := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  unfold phase
  rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi),
    abs_of_nonneg (by positivity : 0 ≤ (t : ℝ)), abs_of_nonneg (by positivity : 0 ≤ 8*(n : ℝ))]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ 2 * 4 * (1/2) * (n : ℝ) := by
      gcongr
      · exact Real.pi_le_four
      · exact abs_sub_round _
    _ = _ := by ring

theorem demodulate (u : ℝ) (k : ℤ) (t : ℕ) :
    wave n u t * (starRingEnd ℂ) (stdAddChar ((k : ZMod (8*n)) * (t : ZMod (8*n)))) =
      wave n (u-k) t := by
  have e : (k : ZMod (8*n)) * (t : ZMod (8*n)) = ((k * (t : ℤ) : ℤ) : ZMod (8*n)) := by
    push_cast
    rfl
  rw [e, stdAddChar_coe, ← Complex.exp_conj]
  unfold wave phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast,
    map_natCast, map_ofNat]
  ring

/-- Separation is required of actual frequencies, before any rounding. -/
theorem distinct_bins {J : Type*} (u : J → ℝ)
    (inside : ∀ j, 1 ≤ u j ∧ u j ≤ (8*n : ℕ) - (1 : ℝ))
    (gap : ∀ i j, i ≠ j → 1 < |u i - u j|) :
    Function.Injective fun j => (round (u j) : ZMod (8*n)) := by
  have val (j : J) : (((round (u j) : ZMod (8*n)).val : ℤ)) = round (u j) := by
    have e := abs_le.mp (abs_sub_round (u j))
    have lo : (0 : ℝ) ≤ round (u j) := by linarith [(inside j).1]
    have hi : (round (u j) : ℝ) < (8*n : ℕ) := by linarith [(inside j).2]
    rw [ZMod.val_intCast, Int.emod_eq_of_lt (by exact_mod_cast lo) (by exact_mod_cast hi)]
  intro i j eq
  by_contra ne
  dsimp only at eq
  have same := val i
  rw [eq, val j] at same
  have e := abs_sub_round (u i)
  rw [← same] at e
  linarith [abs_sub_le (u i) (round (u j) : ℝ) (u j), gap i j ne,
    show |(round (u j) : ℝ) - u j| ≤ 1/2 by rw [abs_sub_comm]; exact abs_sub_round _]

/-- A finite trigonometric model of a row with an arbitrary remainder.
Only retained frequencies need to stay away from aliases of the selected bin. -/
structure Line (ι : Type*) [Fintype ι] (f : Fin n → ℂ) (u A : ℝ) where
  main : ℂ
  coeff : ι → ℂ
  freq : ι → ℝ
  tail : Fin n → ℂ
  d : ℝ
  model : ∀ t : Fin n, f t = main * wave n u t +
    (∑ i, coeff i * wave n (freq i) t) + tail t
  large : A ≤ ‖main‖
  pos : 0 < d
  away : ∀ i, d ≤ ‖wave n (freq i - round u) 1 - 1‖
  rest : (∑ i, ‖coeff i‖ * (2/d)) + (∑ t, ‖tail t‖) ≤ A*n/4

theorem Line.hit {ι : Type*} [Fintype ι] {f : Fin n → ℂ} {u A : ℝ}
    (w : Line ι f u A) :
    A/(4*Real.sqrt 8) * (Real.sqrt (8*n : ℕ) * Real.sqrt n) ≤
      ‖raw f (round u : ZMod (8*n))‖ := by
  have eq : A/(4*Real.sqrt 8) * (Real.sqrt (8*n : ℕ) * Real.sqrt n) = A*n/4 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num), mul_assoc (Real.sqrt 8),
      Real.mul_self_sqrt (Nat.cast_nonneg n)]
    have h : Real.sqrt 8 ≠ 0 := by positivity
    field_simp
  rw [eq]
  let q (t : Fin n) := (starRingEnd ℂ)
    (stdAddChar ((round u : ZMod (8*n)) * (t.val : ZMod (8*n))))
  have pow (v : ℝ) (t : ℕ) : wave n v 1 ^ t = wave n v t := by
    unfold wave phase
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  refine raw_peak (b := w.coeff) (z := fun i => wave n (w.freq i - round u) 1)
    (rem := fun t => w.tail t * q t) ?_ w.large
    (fun _ ht => rounded_phase u ht) w.pos (fun _ => Complex.norm_exp_I_mul_ofReal _)
    w.away ?_
  · intro t
    rw [w.model, add_mul, add_mul, sum_mul]
    simp only [mul_assoc, demodulate, pow]
    rfl
  · simpa [q, norm_mul, stdAddChar_apply] using w.rest

/-- End-to-end discrete bound from separated spectral models of the
original samples. Neither the dictionary nor its error needs a model. -/
theorem spectral {X J G ι : Type*} [Fintype X] [Fintype J] [Fintype G] [Fintype ι]
    [Nonempty X] {r : ℕ} {M A β : ℝ}
    (row : X → J → G) (inj : ∀ j, Function.Injective fun x => row x j)
    (u : X → J → ℝ) (inside : ∀ x j, 1 ≤ u x j ∧ u x j ≤ (8*n : ℕ) - (1 : ℝ))
    (gap : ∀ x i j, i ≠ j → 1 < |u x i - u x j|)
    (z y : G → Fin n → ℂ) (curves : Fin r → Fin n → ℂ) (weights : G → Fin r → ℂ)
    (fit : ∀ g t, y g t = ∑ i, weights g i * curves i t)
    (ha : 0 ≤ A) (hm : 0 ≤ M) (size : ∀ g t, ‖z g t‖ ≤ M)
    (model : ∀ x j, Line ι (z (row x j)) (u x j) A)
    (many : β * Fintype.card G ≤ Fintype.card X)
    (err : 4 * (∑ g, (∑ t, ‖z g t-y g t‖^2) / n) ≤
      β * Fintype.card G * (A/(4*Real.sqrt 8))^2) :
    (Fintype.card J : ℝ) * (A/(4*Real.sqrt 8))^2 ≤ 4*M^2*r :=
  samples (N := 8*n) (by omega) row inj (fun x j => round (u x j))
    (fun x => distinct_bins _ (inside x) (gap x)) z y curves weights fit
    (by positivity) hm size (fun x j => (model x j).hit) many err

end Spectrum

section Transfer

/-- A separate floor in each Jacobi coordinate returns its own cell
label even when the table does not occupy a full product of cells. -/
theorem label {ι : Type*} {h : ℝ} (hh : 0 < h) (k : ι → ℤ)
    (x : ι → ℝ) (cell : ∀ i, x i ∈ Set.Ico (k i * h) (k i * h + h)) :
    (fun i => ⌊x i / h⌋) = k := by
  funext i
  apply Int.floor_eq_iff.mpr
  exact ⟨(le_div_iff₀ hh).mpr (cell i).1,
    (div_lt_iff₀ hh).mpr (by simpa [add_mul] using (cell i).2)⟩

/-- If the lifted predictor is exact at the label up to `e`, add
the spatial and temporal motion only on the true signal. -/
theorem slab {f g h y e space time : ℝ}
    (near : |f-g| ≤ space) (later : |g-h| ≤ time) (fit : |h-y| ≤ e) :
    (f-y)^2 ≤ 2*e^2 + 2*(space+time)^2 := by
  have a : |f-y| ≤ space + time + e := (abs_sub_le f h y).trans
    (add_le_add ((abs_sub_le f g h).trans (add_le_add near later)) fit)
  have b := pow_le_pow_left₀ (abs_nonneg _) a 2
  rw [sq_abs] at b
  linarith [sq_nonneg (e-(space+time))]

/-- Transfer a continuous mean-square lower bound to a discrete one.
`slack` includes the time mesh, launch perturbation, and finite-window term. -/
theorem transfer {H a b c r loss discrete slack : ℝ} (hh : 0 < H)
    (lower : a - (b*r+c)/H ≤ loss)
    (lift : loss ≤ 2*discrete + 2*slack^2)
    (small : 2*discrete + 2*slack^2 ≤ a/2)
    (long : 4*c ≤ a*H) : a*H ≤ 4*b*r := by
  have h : a/2 ≤ (b*r+c)/H := by linarith
  linarith [(le_div_iff₀ hh).mp h]

end Transfer
end ThreeBody.SharedCurves

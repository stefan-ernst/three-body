import ThreeBody.SharedCurves
import ThreeBody.FrequencyPairs
import ThreeBody.PairedCurves
import ThreeBody.MatchedRates
import ThreeBody.RateRefinement
import ThreeBody.CellSpectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- Exhibit data for the finite spectral lemma with nonzero amplitude,
   arbitrarily many distinct labels, and a realizable dictionary.
   No Newtonian source for these test signals is asserted. -/
noncomputable section
namespace Review
open ThreeBody.SharedCurves

def sample {n : ℕ} (i t : Fin n) := wave n (2*i.val+1) t

theorem dictionary_exists (n : ℕ) :
    ∃ (c : Fin n → Fin n → ℂ) (w : Fin n → Fin n → ℂ),
      ∀ i t, sample i t = ∑ j, w i j * c j t := by
  refine ⟨sample,fun i j => if i = j then 1 else 0,fun i t => ?_⟩
  simp

theorem many_bins {n r : ℕ} [NeZero n]
    (c : Fin r → Fin n → ℂ) (w : Fin n → Fin r → ℂ)
    (fit : ∀ i t, sample i t = ∑ j, w i j * c j t) :
    (n:ℝ) * (1/(4*Real.sqrt 8))^2 ≤ 4*r := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h := spectral (ι := Empty) (M := 1) (A := 1) (β := 1/n)
    (fun (_ : Unit) (j : Fin n) => j) (fun _ _ _ _ => Subsingleton.elim ..)
    (fun _ j => 2*j.val+1) ?_ ?_ sample sample c w fit zero_le_one zero_le_one
    (fun _ _ => (Complex.norm_exp_I_mul_ofReal _).le) ?_ ?_ ?_
  · simpa using h
  · intro _ j
    have hj : (j.val:ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    push_cast
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j.val]
  · intro _ i j ne
    rcases lt_or_gt_of_ne (mt Fin.ext ne) with lt|lt
    · have : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast lt
      exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
    · have : (j.val:ℝ) + 1 ≤ i.val := by exact_mod_cast lt
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  · intro _ j
    refine ⟨1,0,0,0,1,?_,by simp,one_pos,(fun i => nomatch i),?_⟩
    · intro t; simp [sample]
    · simp; positivity
  · simp [hn.ne']
  · simp

/-- A shared fit with repeated frequencies. Multiplicities are measured
after rounding and taking residues, including all alias collisions. -/
theorem repeated_bins {G ι : Type} [Fintype G] [Fintype ι] {n r : ℕ} [NeZero n]
    (z y : G → Fin n → ℂ) (c : Fin r → Fin n → ℂ) (w : G → Fin r → ℂ)
    (fit : ∀ g t, y g t = ∑ i, w g i * c i t)
    (u : G → ℝ) {A M : ℝ} (ha : 0 ≤ A) (hm : 0 ≤ M)
    (size : ∀ g t, ‖z g t‖ ≤ M)
    (model : ∀ g, Line ι (z g) (u g) A)
    (err : 4 * (∑ g, (∑ t, ‖z g t-y g t‖^2) / n) ≤
      Fintype.card G * (A/(4*Real.sqrt 8))^2) :
    ((Fintype.card G : ℝ) * (A/(4*Real.sqrt 8))^2)^2 ≤
      (4*M^2)^2 * ((∑ j : ZMod (8*n),
        ((Finset.univ.filter fun g => (round (u g) : ZMod (8*n)) = j).card : ℝ)^2) * r) :=
  ThreeBody.FrequencyPairs.samples (N := 8*n) (by omega) (fun g => round (u g))
    z y c w fit (by positivity) hm size (fun g => (model g).hit) err

open scoped ComplexInnerProductSpace

private def lg (d : ℕ) := Real.log d / Real.log 2

/-- R17a after restricting the low launch digit and averaging the
offset. The rectangle comparison for these two pairings is external,
as are the spectral model, its normalization and the row selection. -/
theorem competing {d R S : ℕ} [NeZero d] [NeZero R] [NeZero S]
    (v f y : EuclideanSpace ℂ (Fin d × Fin (d/32) × Fin d × Fin d))
    (p : Fin R → Fin d → Fin (d/32) → ℂ) (q : Fin R → Fin d → Fin d → ℂ)
    (u : Fin S → Fin d → Fin d → ℂ) (w : Fin S → Fin (d/32) → Fin d → ℂ)
    (banks : ∀ a b k l, y (a,b,k,l) =
      (∑ j, p j a b * q j k l) + ∑ j, u j a l * w j b k)
    (amp : Fin d × Fin (d/32) × Fin d × Fin d → ℝ)
    {A M : ℝ} (ha : 0 < A) (unit : ‖v‖ = 1)
    (large : ∀ i, A ≤ amp i)
    (line : ∀ i, ‖f i - amp i • v i‖ ≤ amp i / 2 * ‖v i‖)
    (size : ‖f‖ ≤ M) (fit : ‖f-y‖ ≤ A/4)
    {n c t x C : ℝ} (radix : n = lg d) (circle : c^2+t^2 = 1)
    (hx : 0 ≤ x) (first : lg R ≤ (2*c-2*x)*n)
    (second : lg S ≤ (2*t-2*x)*n)
    (price : ∀ z : EuclideanSpace ℂ (Fin d × Fin (d/32) × Fin d × Fin d),
      ∀ (p : Fin R → Fin d → Fin (d/32) → ℂ) (q : Fin R → Fin d → Fin d → ℂ)
        (u : Fin S → Fin d → Fin d → ℂ) (w : Fin S → Fin (d/32) → Fin d → ℂ),
      (∀ a b k l, z (a,b,k,l) = (∑ j, p j a b * q j k l) + ∑ j, u j a l * w j b k) →
      0 < ‖z‖ → A * ‖z‖ ≤ (4*M+A) * ‖⟪v,z⟫‖ →
      4*n ≤ C + max (4*n*Real.sqrt (1-2*c*x+x^2) + 2*x*lg R)
                     (4*n*Real.sqrt (1-2*t*x+x^2) + 2*x*lg S)) :
    2*n*x^2 ≤ C := by
  have hn : 0 ≤ n := by
    rw [radix, lg]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (NeZero.one_le : 1 ≤ d)))
      (Real.log_nonneg (by norm_num))
  exact ThreeBody.PairedCurves.obstruction v f y amp ha unit large line size fit hn
    circle hx first second (price y p q u w banks)

/- R17b. Raw moments, the fitted test and the signed split are specified
independently of the choices of names in the implementation. -/
theorem local_rate (w u v : ℂ) {x ε M L : ℝ} (hx : |x| ≤ 4)
    (hu : ‖u-w‖ ≤ ε) (hv : ‖v-w*(1-Complex.I*x)⁻¹‖ ≤ ε)
    (F : ℝ → ℂ) (size : ∀ y : ℝ, ‖F y‖ ≤ M) (hl : 0 ≤ L)
    (lip : ∀ y : ℝ, ‖F y - F x‖ ≤ L * |x-y|) :
    ‖u*F (max (-4) (min 4 (-(u/v).im))) - w*F x‖ ≤ (M+70*L)*ε :=
  ThreeBody.MatchedRates.readout w u v hx hu hv F (size _) hl (lip _)

private def turn (x : ℝ) := Complex.exp (↑(2*Real.pi*x) * Complex.I)

theorem separated_rate (a l : ℤ) {d b k : ℝ} (hd : 0 < d)
    (hb : b ∈ Set.Icc 0 d) (hk : k ∈ Set.Icc 0 d) {n : ℕ} (hn : 16 ≤ n) :
    ‖turn ((d*a+b)*(k+d*l)/d^2) -
      ∑ j ∈ Finset.range n, (turn (a*k/d) * ((2*Real.pi*(k/d) : ℝ) * Complex.I)^j) *
        (turn (b*l/d) * (↑(b/d) : ℂ)^j / j.factorial)‖ ≤
      (8:ℝ)^n / n.factorial * 2 :=
  ThreeBody.MatchedRates.matched a l hd hb hk hn

private def energyTest {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (H B : ℝ) :=
  ∃ (v : ℝ → E) (g : ℝ → ℝ) (a : ℝ), Continuous v ∧ Continuous g ∧
    (∀ t, HasDerivAt f (v t) t) ∧ (∀ t, ‖v t‖^2 ≤ g t) ∧ 0 < a ∧
    (∫ t in (0:ℝ)..H, g t) ≤ H*a^2 ∧ ‖f 0‖ + H*a ≤ B

open Set in
theorem energy_frame {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Q P A : ℝ → E →L[ℝ] E} {e d : ℝ → E}
    {H M r δ ε η C : ℝ} (ht : 0 ≤ H) (hr : 0 < r) (hm : 0 ≤ M)
    (he : 0 ≤ ε) (hd : 0 ≤ η) (hc : 0 ≤ C)
    (ce : ContinuousOn e (Icc 0 H)) (dq : Differentiable ℝ Q)
    (de : ∀ t ∈ Ico 0 H, HasDerivAt e (deriv e t) t)
    (init : ‖e 0‖ ≤ δ)
    (ep : energyTest P H M) (eq : energyTest Q H M)
    (inv : energyTest (fun t => 1 - P t * Q t) H (1/2))
    (adj : energyTest (fun t => deriv Q t + Q t * A t) H ε) (defect : energyTest d H η)
    (rem : ∀ t ∈ Ico 0 H, ‖e t‖ < r → ‖deriv e t - A t (e t) - d t‖ ≤ C*r^2)
    (test : 2*M*(M*δ + H*(ε*r + M*(η+C*r^2))) < r) :
    ∀ t ∈ Icc 0 H, ‖e t‖ < r :=
  ThreeBody.MatchedRates.verify ht hr hm he hd hc ce dq de init ep eq inv adj defect rem test

/- R17c. The primitive J and multiplication operators act on one complex
path space. The contract asks for the integral equation itself and for
the actual Taylor polynomial of each finite iterate. -/
private def pass {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P Q J A : E →L[ℂ] E) (b : E) (N : ℂ × E → E) : ℕ → ℂ → E
  | 0, _ => 0
  | n+1, z =>
    let v := pass P Q J A b N n z
    z • ((1-P*Q) v + P (b + J (A v + Q (N (z,v)))))

theorem refine_spectrum {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {P Q J A : E →L[ℂ] E} {b : E} {N : ℂ × E → E}
    {R d M H ε δ B : ℝ} (hr : 0 < R) (inj : Function.Injective P)
    (hd : ‖1-P*Q‖ ≤ d) (hp : ‖P‖ ≤ M) (hq : ‖Q‖ ≤ M)
    (hj : ‖J‖ ≤ H) (ha : ‖A‖ ≤ ε) (hb : ‖b‖ ≤ M*δ)
    (hn : ∀ u : ℂ × E, ‖u.1‖ ≤ 2 → ‖u.2‖ ≤ 4*R →
      DifferentiableAt ℂ N u ∧ ‖N u‖ ≤ B)
    (test : 2*(d*(4*R) + M*(M*δ + H*(ε*(4*R)+M*B))) ≤ R/4) :
    ∃ e : E, ‖e‖ ≤ R ∧ Q e = b + J (A e + Q (N (1,e))) ∧
      ∀ n : ℕ, ‖(∑ j ∈ Finset.range n,
        (j.factorial : ℂ)⁻¹ • iteratedDeriv j (pass P Q J A b N n) 0) - e‖ ≤ 3*R/2^n := by
  obtain ⟨e,he,eq,acc⟩ :=
    ThreeBody.RateRefinement.refine_frame hr inj hd hp hq hj ha hb hn test
  refine ⟨e,he,eq,fun n => ?_⟩
  have same : pass P Q J A b N n = ThreeBody.RateRefinement.stage
      (ThreeBody.RateRefinement.update (1-P*Q) P Q J A b N) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      funext z
      rw [pass, ThreeBody.RateRefinement.stage, ih]
      rfl
  rw [same]
  exact acc n

theorem cubic_error {v u : ℂ} {a : ℝ} (hv : ‖v‖ ≤ a) (hu : ‖u‖ ≤ a) (ha : a ≤ 1)
    {j : ℕ} (hj : j ≤ 2) :
    ‖v^j * (Complex.exp u - ∑ k ∈ Finset.range (4-j), u^k / k.factorial)‖ ≤ 2*a^4 :=
  ThreeBody.RateRefinement.snap hv hu ha hj

theorem rate_count {r m L : ℕ} (g : Fin r → ℚ) (s : Finset ℚ)
    (rep : ∀ x ∈ s, ∃ k : Fin m → Fin r → ℤ,
      (∀ i j, |k i j| ≤ L) ∧ x = ∑ i, ∑ j, (k i j : ℚ)*g j) :
    s.card ≤ (2*m*L+1)^r :=
  ThreeBody.RateRefinement.sums g s rep

/- TB-173. The frequency functions are chosen before the address.
Neither rational independence nor an inverse estimate along the
interval is assumed. Time reversal is incorporated in A. -/
theorem cell_amplitude {u c : ℂ} {x ε : ℝ} (q : ℕ)
    (hu : ‖u - c * ((1 - Complex.I * x)⁻¹ : ℂ) ^ q‖ ≤ ε) :
    ‖u - c‖ ≤ ε + ‖c‖ * (q * |x|) :=
  ThreeBody.CellSpectrum.weak q hu

theorem cell_defect {m : ℕ} (c : Fin m → ℂ) (a : Fin m → Fin 12 → ℕ)
    (j : Fin m → ℕ) (k : Fin m → Fin 5 → ℤ) (Ω : (Fin 12 → ℝ) → Fin 5 → ℝ)
    {H L : ℝ} (budget : ∑ i, ‖c i‖ * H ^ j i ≤ L) :
    ∀ u : Fin 12 → ℝ, (∀ b, |u b| ≤ 1) → ∀ t : ℝ, |t| ≤ H →
      ‖∑ i, c i * t ^ j i * (∏ b, (u b : ℂ) ^ a i b) *
        Complex.exp (Complex.I * ((t * ∑ b, (k i b : ℝ) * Ω u b : ℝ) : ℂ))‖ ≤ L :=
  ThreeBody.CellSpectrum.gate Finset.univ c a j k Ω budget

open Set in
theorem cell_inverse {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (A P Q : ℝ → E →L[ℂ] E) {H M ε δ : ℝ}
    (hm : 0 ≤ M) (he : 0 ≤ ε) (init : ‖1 - Q 0 * P 0‖ ≤ δ)
    (rows : ∀ t ∈ Icc 0 H, DifferentiableAt ℝ P t ∧ DifferentiableAt ℝ Q t ∧
      ‖P t‖ ≤ M ∧ ‖Q t‖ ≤ M ∧ ‖deriv P t - A t * P t‖ ≤ ε ∧
      ‖deriv Q t + Q t * A t‖ ≤ ε)
    (margin : δ + 2*M*ε*H ≤ 1/2) :
    ∀ t ∈ Icc 0 H, Function.Injective (P t) ∧
      ‖1 - P t * Q t‖ ≤ 2*M^2*(δ + 2*M*ε*H) := by
  intro t ht
  obtain ⟨_,_,hp,hq,_⟩ := rows t ht
  exact ThreeBody.CellSpectrum.reverse hp hq
    (ThreeBody.CellSpectrum.pairing hm he init rows t ht) margin

/- Specify the recurrence independently, testing zero once before
the recursive divisions. The reference integral is signed. -/
section
open Complex

private def divided (v t : ℂ) : ℕ → ℂ
  | 0 => (exp (v*t) - 1) / v
  | j+1 => (t^(j+1) * exp (v*t) - (j+1) * divided v t j) / v

theorem cell_primitive (w t : ℝ) (j : ℕ) :
    let value := if w = 0 then (t:ℂ)^(j+1) / (j+1) else divided (I*w) t j
    value = (∫ x in (0:ℝ)..t, (x:ℂ)^j * exp (I * w * x)) ∧
      ‖value - (t:ℂ)^(j+1) / (j+1)‖ ≤ |w| * |t|^(j+2) := by
  have zero (n : ℕ) : ThreeBody.CellSpectrum.primitive 0 n t = (t:ℂ)^(n+1) / (n+1) := by
    cases n with
    | zero => simp [ThreeBody.CellSpectrum.primitive]
    | succ n => simp [ThreeBody.CellSpectrum.primitive, add_assoc, one_add_one_eq_two]
  have eq : ThreeBody.CellSpectrum.primitive w j t =
      if w = 0 then (t:ℂ)^(j+1) / (j+1) else divided (I*w) t j := by
    split
    · subst w; exact zero j
    · next hw =>
        induction j with
        | zero => simp [ThreeBody.CellSpectrum.primitive, divided, hw]
        | succ j ih => simp [ThreeBody.CellSpectrum.primitive, divided, hw, ih]
  dsimp only
  rw [← eq]
  exact ⟨ThreeBody.CellSpectrum.primitive_eq w j t,
    by rw [← zero]; exact ThreeBody.CellSpectrum.crossing w j t⟩

end
end Review

import ThreeBody.SharedCurves
import ThreeBody.FrequencyPairs
import ThreeBody.PairedCurves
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

end Review

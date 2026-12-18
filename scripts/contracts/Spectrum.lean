import ThreeBody.SharedCurves
import ThreeBody.FrequencyPairs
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

end Review

module

public import SpatialKAM.Generator
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Balanced real quartic modes. There are three horizontal and four
mixed harmonics. In particular the last one uses ω₀+ω₁−2ω₂, not a
divisor of a two-pair problem. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS.Modes
open KAM.Planetary Midpoint Set
open scoped Topology

structure Mode where
  i : Fin 3
  j : Fin 3
  k : Fin 3
  l : Fin 3

def modes : Fin 7 → Mode :=
  ![⟨0,1,0,0⟩, ⟨0,1,1,1⟩, ⟨0,1,0,1⟩, ⟨0,1,2,2⟩, ⟨0,2,0,2⟩, ⟨1,2,1,2⟩, ⟨0,2,1,2⟩]

def dot (z : Phase 3) (i j : Fin 3) := z.1 i * z.1 j + z.2 i * z.2 j
def skew (z : Phase 3) (i j : Fin 3) := z.2 i * z.1 j - z.1 i * z.2 j

def re (b : Mode) (z : Phase 3) :=
  dot z b.i b.j * dot z b.k b.l - skew z b.i b.j * skew z b.k b.l

def im (b : Mode) (z : Phase 3) :=
  skew z b.i b.j * dot z b.k b.l + dot z b.i b.j * skew z b.k b.l

def divisor (b : Mode) (w : Slow) := (w b.i - w b.j) + (w b.k - w b.l)

private def indices : Fin 7 → Fin 3 → ℤ :=
  ![![1,-1,0], ![1,-1,0], ![2,-2,0], ![1,-1,0], ![2,0,-2], ![0,2,-2], ![1,1,-2]]

theorem safe {l u I : Fast} {R : ℝ} (W : Window l u R) (hI : I ∈ Icc l u) (j : Fin 7) :
    divisor (modes j) (frequencies I) ≠ 0 := by
  obtain ⟨δ,hδ,hd⟩ := W.divisors
  have hi : ∀ a, indices a ≠ 0 ∧ ∑ i, indices a i = 0 ∧ ∑ i, |indices a i| ≤ 4 := by
    intro a
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases a <;> decide
  have he : divisor (modes j) (frequencies I) = ∑ i, (indices j i : ℝ) * frequencies I i := by
    rw [Fin.sum_univ_three]
    fin_cases j <;> norm_num [divisor, modes, indices] <;> ring
  rw [he]
  exact abs_pos.mp (hδ.trans_le (hd I hI _ (hi j).1 (hi j).2.1 (hi j).2.2))

private theorem im_scale (b : Mode) (z : Phase 3) (s : ℝ) :
    im b (s • z) = s^4 * im b z := by
  simp only [im, dot, skew, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  ring

private theorem im_analytic (b : Mode) (z : Phase 3) : AnalyticAt ℝ (im b) z := by
  have hp (i : Fin 3) : AnalyticAt ℝ (fun y : Phase 3 => y.1 i) z :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).analyticAt _).comp
      analyticAt_fst
  have hq (i : Fin 3) : AnalyticAt ℝ (fun y : Phase 3 => y.2 i) z :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).analyticAt _).comp
      analyticAt_snd
  unfold im dot skew
  fun_prop

private theorem im_deriv (b : Mode) (z : Phase 3) (w : Slow) :
    HasDerivAt (fun t : ℝ => im b (z + t • (spinField w z).2))
      (divisor b w * re b z) 0 := by
  let x := fun t : ℝ => z + t • (spinField w z).2
  have hp (i : Fin 3) : HasDerivAt (fun t => (x t).1 i) (-(w i * z.2 i)) 0 := by
    simpa only [one_mul] using! ((hasDerivAt_id' (0 : ℝ)).mul_const (-(w i * z.2 i))).const_add (z.1 i)
  have hq (i : Fin 3) : HasDerivAt (fun t => (x t).2 i) (w i * z.1 i) 0 := by
    simpa only [one_mul] using! ((hasDerivAt_id' (0 : ℝ)).mul_const (w i * z.1 i)).const_add (z.2 i)
  have hx : x 0 = z := by simp [x]
  have hd (i j : Fin 3) : HasDerivAt (fun t => dot (x t) i j)
      (-(w i - w j) * skew z i j) 0 := by
    refine (((hp i).mul (hp j)).add ((hq i).mul (hq j))).congr_deriv ?_
    simp only [hx, skew]; ring
  have hs (i j : Fin 3) : HasDerivAt (fun t => skew (x t) i j)
      ((w i - w j) * dot z i j) 0 := by
    refine (((hq i).mul (hp j)).sub ((hp i).mul (hq j))).congr_deriv ?_
    simp only [hx, dot]; ring
  refine (((hs b.i b.j).mul (hd b.k b.l)).add
    ((hd b.i b.j).mul (hs b.k b.l))).congr_deriv ?_
  simp only [hx, divisor, re]; ring

abbrev Amplitude := Fin 7 → ℝ

def primitive (c : Fast → Amplitude) (x : Base) :=
  ∑ j, c x.1 j / divisor (modes j) (frequencies x.1) * im (modes j) x.2

def oscillating (c : Amplitude) (z : Phase 3) := ∑ j, c j * re (modes j) z

variable {c : Fast → Amplitude} {I l u : Fast} {R : ℝ}

theorem homogeneous (W : Window l u R) (hI : I ∈ Icc l u)
    (hc : ∀ j, AnalyticAt ℝ (fun J => c J j) I) : QuarticAt (primitive c) I where
  analytic := by
    intro z
    have hw (i : Fin 3) : AnalyticAt ℝ (fun J => frequencies J i) I := by
      fin_cases i
      · exact W.horizontal_analytic hI 0
      · exact W.horizontal_analytic hI 1
      · exact (W.horizontal_analytic hI 0).neg.sub (W.horizontal_analytic hI 1)
    refine Finset.analyticAt_fun_sum _ fun j _ => ?_
    let b := modes j
    have hd : AnalyticAt ℝ (fun J => divisor b (frequencies J)) I :=
      ((hw b.i).sub (hw b.j)).add ((hw b.k).sub (hw b.l))
    exact (((hc j).div hd (safe W hI j)).comp_of_eq (f := @Prod.fst Fast (Phase 3))
      analyticAt_fst rfl).mul ((im_analytic b z).comp_of_eq analyticAt_snd rfl)
  scale := by
    intro s z
    simp only [primitive, Finset.mul_sum, im_scale]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem derivative (h : QuarticAt (primitive c) I) (w : Slow) (z : Phase 3) :
    fderiv ℝ (primitive c) (I,z) (spinField w z) =
      ∑ j, c I j / divisor (modes j) (frequencies I) * (divisor (modes j) w * re (modes j) z) := by
  have hl : HasDerivAt (fun t : ℝ => (I,z + t • (spinField w z).2)) (spinField w z) 0 := by
    simpa using! (hasDerivAt_const (0 : ℝ) I).prodMk
      (((hasDerivAt_id' (0 : ℝ)).smul_const (spinField w z).2).const_add z)
  apply ((h.analytic z).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl
    (by simp)).unique
  exact HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (im_deriv (modes j) z w).const_mul (c I j / divisor (modes j) (frequencies I))

theorem invariant (h : QuarticAt (primitive c) I) (z : Phase 3) :
    fderiv ℝ (primitive c) (I,z) (Midpoint.turn (I,z)) = 0 := by
  have ht : Midpoint.turn (I,z) = spinField (fun _ => 1) z := by
    simp [Midpoint.turn, spinField, Pi.neg_def]
  rw [ht, derivative h]
  simp [divisor]

theorem solve (W : Window l u R) (hI : I ∈ Icc l u)
    (h : QuarticAt (primitive c) I) (z : Phase 3) :
    fderiv ℝ (primitive c) (I,z) (spinField (frequencies I) z) = oscillating (c I) z := by
  rw [derivative h, oscillating]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, div_mul_cancel₀ _ (safe W hI j)]

end SpatialKAM.RPS.Modes

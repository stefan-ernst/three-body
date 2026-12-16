module

public import ThreeBody.PowerCurve
public import ThreeBody.PowerRead
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! End-to-end theorem for the integer tables and rational interval
returned by checkPower. No hypothesis about the producer or its precision. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Escape.Power.Proposal
open Cells Set

variable (q : Proposal) {d : ℤ} {t n bits : ℕ}

theorem inspected (e : q.inspect = some d) : q.valid d := by
  unfold inspect at e
  dsimp only at e
  split at e
  · rwa [← Option.some.inj e]
  · contradiction

private theorem readout (ok : q.valid d)
    (hl : (roundDown q.Q (logPoint t n):ℝ) ∈ I)
    {p v : Path 3} (hp : Launch 1 (Icc 0 t) p v) :
    |separation (p t 0) (p t 1) - ((q.answer d t n).mid:ℝ)| ≤ ((q.answer d t n).rad:ℝ) := by
  have hq : 0 < q.Q := by
    simp only [valid,tests,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ok.1.1.1
  have pos : 0 < (q.Q:ℝ) := by exact_mod_cast hq
  have ht : (0:ℝ) ≤ t := by positivity
  have u := up ht
  let l := roundDown q.Q (logPoint t n)
  let y := (argument t:ℚ)*value (2/(argument t:ℚ)-1) l q.X.pos/q.Q
  have h : |L t - (l:ℝ)| ≤ 2/U t*((shift t+1:ℝ)/2^n) + 1/q.Q :=
    (abs_sub_le _ _ _).trans (add_le_add (log_bound t n) (rounded hq _))
  have box := Power.box ht
  have m : (0:ℝ) ≤ mass (q.X.pos.map diff) :=
    (abs_nonneg _).trans (bound _ _ _ box.1 box.2)
  have a := (vary q.X.pos box.1 box.2 hl).trans (mul_le_mul_of_nonneg_left h m)
  have e : (y:ℝ) = U t*eval q.X.pos (H t) l/q.Q := by
    unfold y
    rw [Rat.cast_div,Rat.cast_mul,eval_cast]
    simp [arg,H]
  have b : |U t*run q.X.pos t/q.Q - (y:ℝ)| ≤ U t*(mass (q.X.pos.map diff):ℝ)*
      (2/U t*((shift t+1:ℝ)/2^n)+1/q.Q)/q.Q := by
    rw [e,← sub_div,← mul_sub,abs_div,abs_mul,abs_of_pos u,abs_of_pos pos,mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left a u.le) pos.le
  have z := (abs_sub_le _ _ _).trans (add_le_add
    ((abs_sub_le _ _ _).trans (add_le_add (q.distance ok ht hp) b)) (rounded hq y))
  change |separation (p t 0) (p t 1) - (roundDown q.Q y:ℝ)| ≤ _
  apply z.trans_eq
  simp only [answer]
  push_cast
  rw [arg]

theorem verify {a : Answer} (hd : q.inspect = some d) (h : q.query d t n bits = some a) :
    (∃ p v, Launch 1 (Ici 0) p v) ∧
    (∀ p v, Launch 1 (Icc 0 t) p v →
      separation (p t 0) (p t 1) ∈ Icc (↑(a.mid-a.rad:ℚ)) (↑(a.mid+a.rad:ℚ))) ∧
    (↑(a.mid+a.rad:ℚ):ℝ) - ↑(a.mid-a.rad:ℚ) ≤ (2^bits:ℝ)⁻¹ := by
  obtain ⟨f⟩ := exists_flight one_pos le_rfl
  refine ⟨⟨f.position,f.velocity,f.solves one_pos,by simp [Flight.position,f.x0,f.y0],
    by simp [Flight.velocity,f.u0,f.v0]⟩,?_⟩
  unfold query at h
  dsimp only at h
  split at h
  · rename_i test
    obtain ⟨l,r,w⟩ := test
    have hl : (roundDown q.Q (logPoint t n):ℝ) ∈ I :=
      ⟨Rat.cast_nonneg.mpr l,by exact_mod_cast r⟩
    change some (q.answer d t n) = some a at h
    rw [← Option.some.inj h]
    constructor
    · intro p v hp
      have e := abs_le.mp (q.readout (q.inspected hd) hl hp)
      rw [Rat.cast_sub,Rat.cast_add]
      exact ⟨by linarith,by linarith⟩
    · have W := Rat.cast_le (K:=ℝ) |>.mpr w
      push_cast at W ⊢
      rw [← one_div,le_div_iff₀ (by positivity)]
      linarith
  · contradiction

end ThreeBody.Escape.Power.Proposal

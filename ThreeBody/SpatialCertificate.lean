module

public import ThreeBody.SpatialResidual
public import ThreeBody.PowerRead
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! From the executable tests to an interval for any ordinary solution
of the requested launch, including the final distance square root. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Spatial.Cert.Plan
open Escape Escape.Power Set
variable {q : Plan} {t n bits : ℕ} {i j : Body}

private theorem cast_sum (b : Ix → ℚ) : (sumRat b:ℝ) = ∑ k, (b k:ℝ) := by
  simp [sumRat,Fin.sum_univ_three]

def sample (q : Plan) (t n : ℕ) : Triple := fun i k => q.coord t n i k

theorem Valid.readout (h : q.Valid) (hl : (q.point t n:ℝ) ∈ Cells.I) (i k : Body) :
    |q.data.input.position t i k-q.sample t n i k| ≤ (q.error t n:ℝ) := by
  have hq := h.denom
  have qpos : 0 < q.Q := by exact_mod_cast hq
  have ht : (0:ℝ) ≤ t := by positivity
  have u := Power.up ht
  let c := (q.body i k).pos
  let l := q.point t n
  let y := (argument t:ℚ)*value (2/(argument t:ℚ)-1) l c/q.Q
  let J := fun i k => (mass ((q.body i k).pos.map Cells.diff):ℝ)
  have pos (i k : Body) : 0 ≤ J i k :=
    (abs_nonneg _).trans (bound _ _ _ (box ht).1 (box ht).2)
  have j : J i k ≤ ∑ i, ∑ k, J i k :=
    (Finset.single_le_sum (f:=J i) (fun l _ => pos i l) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f:=fun m => ∑ l, J m l)
        (fun m _ => Finset.sum_nonneg fun l _ => pos m l) (Finset.mem_univ i))
  let e := 2/U t*((shift t+1:ℝ)/2^n)+1/q.Q
  have b : |L t-(l:ℝ)| ≤ e :=
    (abs_sub_le _ _ _).trans (add_le_add (log_bound t n) (rounded qpos _))
  have a := (vary c (box ht).1 (box ht).2 hl).trans
    (mul_le_mul j b (abs_nonneg _) ((pos i k).trans j))
  have eq : (y:ℝ) = U t*eval c (H t) l/q.Q := by
    unfold y
    rw [Rat.cast_div,Rat.cast_mul,eval_cast]
    simp [arg,H]
  have diff : |q.x t i k-(y:ℝ)| ≤ U t*(∑ i, ∑ k, J i k)*e/q.Q := by
    change |U t*run c t/q.Q-(y:ℝ)| ≤ _
    rw [eq,← sub_div,← mul_sub,abs_div,abs_mul,abs_of_pos u,abs_of_pos hq,mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left a u.le) hq.le
  have z := (abs_sub_le _ _ _).trans (add_le_add
    ((abs_sub_le _ _ _).trans (add_le_add (h.trajectory ht i k) diff)) (rounded qpos y))
  apply z.trans_eq
  simp only [error,Rat.cast_add,Rat.cast_mul,Rat.cast_div,cast_sum,J,Data.R,e]
  push_cast
  rw [arg]

private theorem sqrt_check {y : ℚ} (hq : 0 < (q.Q:ℝ)) (hy : 0 ≤ y)
    (lo : y^2 ≤ normSq (q.coord t n) i j)
    (hi : normSq (q.coord t n) i j ≤ (y+1/q.Q)^2) :
    |separation (q.sample t n i) (q.sample t n j)-(y:ℝ)| ≤ 1/q.Q := by
  have a := Rat.cast_le (K:=ℝ) |>.mpr lo
  have b := Rat.cast_le (K:=ℝ) |>.mpr hi
  simp only [normSq,cast_sum,Rat.cast_pow,Rat.cast_sub,Rat.cast_add,Rat.cast_div,
    Rat.cast_one,Rat.cast_intCast] at a b
  have p : 0 ≤ (y:ℝ) := Rat.cast_nonneg.mpr hy
  have l := Real.le_sqrt_of_sq_le a
  have r := Real.sqrt_le_iff.mpr ⟨by positivity,b⟩
  unfold separation sample
  rw [abs_of_nonneg (sub_nonneg.mpr l)]
  linarith

/-- No accuracy, recurrence or rounding assumptions about the producer.
The two Boolean/option checks are exactly the ones run by checkSpatial. -/
theorem verify {a : Answer} (ok : q.inspect) (out : q.query t n bits i j = some a) :
    let b := q.data.input
    (∃ x v, Solves b.m (Ici 0) x v ∧ x 0 = b.p ∧ v 0 = b.v) ∧
    (∀ x v, Solves b.m (Icc 0 t) x v → x 0 = b.p → v 0 = b.v →
      separation (x t i) (x t j) ∈ Icc (↑(a.mid-a.rad:ℚ)) (↑(a.mid+a.rad:ℚ))) ∧
    (↑(a.mid+a.rad:ℚ):ℝ) - ↑(a.mid-a.rad:ℚ) ≤ (2^bits:ℝ)⁻¹ := by
  have h := q.inspected ok
  have ha := Data.admits h.admission
  refine ⟨⟨_,_,ha.solves,Input.position_zero _,Input.velocity_zero _⟩,?_⟩
  unfold query at out
  dsimp only at out
  split at out
  · rename_i test
    obtain ⟨l,r,y,lo,hi,width⟩ := test
    have hl : (q.point t n:ℝ) ∈ Cells.I := ⟨Rat.cast_nonneg.mpr l,by exact_mod_cast r⟩
    have h0 := (abs_nonneg _).trans (h.readout hl 0 0)
    have d := change_bound _ _ i j h0 (h.readout hl)
    have e := (abs_sub_le _ _ _).trans (add_le_add d (sqrt_check h.denom y lo hi))
    rw [← Option.some.inj out]
    constructor
    · intro x v s hx hv
      rw [pair_unique s ha.solves (by positivity) (by simpa) (by simpa) i j]
      simp only [mem_Icc]
      push_cast at e ⊢
      exact ⟨by linarith [abs_le.mp e],by linarith [abs_le.mp e]⟩
    · have W := Rat.cast_le (K:=ℝ) |>.mpr width
      dsimp only
      push_cast at W ⊢
      rw [← one_div,le_div_iff₀ (by positivity)]
      linarith
  · contradiction

end ThreeBody.Spatial.Cert.Plan

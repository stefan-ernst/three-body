module

public import ThreeBody.CellCheck
public import ThreeBody.EscapeLog
public import ThreeBody.EscapeCertificate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One checked trajectory prefix, cut at three observation times. With
stride zero the first observation is the answer and no jump is used. -/
@[expose] public section
namespace ThreeBody.Escape.Cells
open Set

theorem walk_sound {Q : ℤ} {n m : Node} {f : Flight 1} (cs : List Cell)
    (hq : 0 < Q) (hn : n.Covers Q f) (h : walk Q n cs = some m) : m.Covers Q f := by
  induction cs generalizing n with
  | nil => simp [walk_nil] at h; exact h ▸ hn
  | cons c cs ih =>
    rw [walk_cons] at h
    split at h
    · exact ih (c.sound _ hq hn ‹_›) h
    · contradiction

namespace Request
variable (q : Request)

noncomputable section
def time (i : ℕ) : ℝ := 2^i-1

theorem future (i : ℕ) : 0 ≤ time i := sub_nonneg.mpr (one_le_pow₀ (by norm_num))

theorem sample {n : Node} {f : Flight 1} {i : ℕ} {e : ℤ}
    (hq : 0 < q.Q) (hn : n.Covers q.Q f) (ht : n.tick = tick i) (he : n.pos ≤ e) :
    |2*(n.x:ℝ)/q.Q - f.base (time i)| ≤ 2*(e:ℝ)/q.Q := by
  have t : (n.tick:ℝ)/16 = time i := by rw [ht, tick, time]; push_cast; ring
  have l := hn.1.trans (Int.cast_le.mpr he)
  rw [t] at l
  rw [f.base_eq (future i), show 2*(n.x:ℝ)/q.Q - 2*f.x (time i) =
    2*((n.x:ℝ)-q.Q*f.x (time i))/q.Q by field_simp, abs_div,
    abs_of_pos (by positivity : (0:ℝ) < q.Q), abs_mul, abs_sub_comm, abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left l (by norm_num)) (by positivity)

private theorem jump_bound {a b c : Node} {f : Flight 1} (hq : 0 < q.Q)
    (ha : a.Covers q.Q f) (hb : b.Covers q.Q f) (hc : c.Covers q.Q f)
    (ta : a.tick = tick q.j) (tb : b.tick = tick (q.j+q.k))
    (tc : c.tick = tick (q.j+2*q.k)) :
    let e := max a.pos (max b.pos c.pos)
    let center := (q.r+2)*(2*c.x) - (2*q.r+1)*(2*b.x) + q.r*(2*a.x)
    |(center:ℝ)/q.Q - f.base (time q.target)| ≤
      (4*(q.r:ℝ)+4)*96*(2+q.j)/2^q.j + (4*(q.r:ℝ)+3)*(2*(e:ℝ)/q.Q) := by
  let e := max a.pos (max b.pos c.pos)
  have x := q.sample hq ha ta (e := e) (le_max_left _ _)
  have y := q.sample hq hb tb (e := e) ((le_max_left _ _).trans (le_max_right _ _))
  have z := q.sample hq hc tc (e := e) ((le_max_right _ _).trans (le_max_right _ _))
  have step (i : ℕ) : stretch (q.r:ℝ) (time i) = time (i+q.k) := by
    unfold stretch r time
    push_cast
    rw [pow_add]; ring
  have hr : (1:ℝ) ≤ q.r := by unfold r; push_cast; exact one_le_pow₀ (by norm_num)
  have pred := f.jump one_pos le_rfl hr (future q.j) x (by rw [step]; exact y :
    |2*(b.x:ℝ)/q.Q - f.base (stretch (q.r:ℝ) (time q.j))| ≤ 2*(e:ℝ)/q.Q)
    (by rw [step, step, show q.j+q.k+q.k = q.j+2*q.k by omega]; exact z :
    |2*(c.x:ℝ)/q.Q - f.base (stretch (q.r:ℝ) (stretch (q.r:ℝ) (time q.j)))| ≤ 2*(e:ℝ)/q.Q)
  rw [step, step, step, show q.j+q.k+q.k+q.k = q.target by unfold target; omega,
    show 1+time q.j = 2^q.j by unfold time; ring, Real.log_pow] at pred
  have log : (q.j:ℝ)*Real.log 2 ≤ q.j := mul_le_of_le_one_right (by positivity)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  dsimp only
  push_cast
  apply le_trans _ (pred.trans _)
  · apply le_of_eq
    unfold predict
    congr 2
    ring
  · simp only [e, Int.cast_max]
    apply add_le_add_left
    rw [mul_one, ← mul_div_assoc, ← mul_div_assoc, ← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith)
      (by linarith)) (by positivity)

private theorem enclose {C E D : ℤ} {v : ℝ} (hq : 0 < q.Q)
    (hl : D ≤ (C-q.lo-E)*2^q.j) (hu : D ≤ (q.hi-C-E)*2^q.j)
    (h : |(C:ℝ)/q.Q - v| ≤ (D:ℝ)/q.Q/2^q.j + E/q.Q) :
    v ∈ Icc ((q.lo:ℝ)/q.Q) ((q.hi:ℝ)/q.Q) := by
  have H (a : ℤ) (ha : D ≤ (a-E)*2^q.j) :
      (D:ℝ)/q.Q/2^q.j + E/q.Q ≤ (a:ℝ)/q.Q := by
    have h' : (D:ℝ) ≤ ((a:ℝ)-E)*2^q.j := by exact_mod_cast ha
    field_simp
    linarith
  have l := H _ hl
  have u := H _ hu
  rw [Int.cast_sub, sub_div] at l u
  constructor <;> linarith [abs_le.mp h]

theorem verify (xs ys zs : List Cell) (h : q.check xs ys zs = true) :
    (∃ p v, Launch 1 (Ici 0) p v) ∧
    (∀ p v, Launch 1 (Icc 0 (time q.target)) p v →
      separation (p (time q.target) 0) (p (time q.target) 1) ∈
        Icc ((q.lo:ℝ)/q.Q) ((q.hi:ℝ)/q.Q)) ∧
    (q.hi:ℝ)/q.Q - q.lo/q.Q ≤ (2^q.p:ℝ)⁻¹ := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hq,h⟩ := h
  obtain ⟨f⟩ := exists_flight one_pos le_rfl
  have hf : Launch 1 (Ici 0) f.position f.velocity :=
    ⟨f.solves one_pos, by simp [Flight.position, f.x0, f.y0], by simp [Flight.velocity, f.u0, f.v0]⟩
  split at h <;> try contradiction
  rename_i a ea
  split at h <;> try contradiction
  rename_i b eb
  split at h <;> try contradiction
  rename_i c ec
  have ha := walk_sound xs hq (initial_covers q.m f) ea
  have hb := walk_sound ys hq ha eb
  have hc := walk_sound zs hq hb ec
  simp only [fits, decide_eq_true_eq] at h
  obtain ⟨ta,tb,tc,hl,hu,hw⟩ := h
  refine ⟨⟨_,_,hf⟩, fun p v hp => ?_, ?_⟩
  · rw [base_unique hp hf (future _)]
    change f.base _ ∈ _
    apply q.enclose hq hl hu
    by_cases hk : q.k = 0
    · simpa [hk, target] using q.sample hq ha ta le_rfl
    · simp only [hk, ↓reduceIte]
      have h' := q.jump_bound hq ha hb hc ta tb tc
      apply h'.trans
      push_cast
      field_simp
      exact le_rfl
  · rw [← sub_div, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast hw

/-- The analytic part of this certificate alone prevents skipping a quarter
of the doublings. This says nothing about the true error of `predict`. -/
theorem jump_limit (xs ys zs : List Cell) (hk : q.k ≠ 0) (h : q.check xs ys zs = true) :
    4*q.k + q.p + 11 ≤ q.target := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hq,h⟩ := h
  split at h <;> try contradiction
  rename_i a ea
  split at h <;> try contradiction
  rename_i b eb
  split at h <;> try contradiction
  rename_i c ec
  obtain ⟨f⟩ := exists_flight one_pos le_rfl
  have ha := walk_sound xs hq (initial_covers q.m f) ea
  have pos : 0 ≤ a.pos := by exact_mod_cast (abs_nonneg _).trans ha.1
  simp only [fits, decide_eq_true_eq, hk, ↓reduceIte] at h
  obtain ⟨_,_,_,hl,hu,hw⟩ := h
  have hr : 0 < q.r := by unfold r; positivity
  have m := pos.trans (le_max_left a.pos (max b.pos c.pos))
  have e : 0 ≤ (4*q.r+3)*(2*max a.pos (max b.pos c.pos))*2^q.j := by positivity
  have low : 1024*q.r < 2*((4*q.r+4)*96*(2+(q.j:ℤ))) := by
    nlinarith [Int.natCast_nonneg q.j, mul_nonneg hr.le (Int.natCast_nonneg q.j)]
  have bound : 1024*q.r*q.Q < (q.hi-q.lo)*2^q.j := by
    linarith only [mul_lt_mul_of_pos_right low hq, hl, hu, e]
  have lt : (2:ℤ)^(q.k+q.p+10) < 2^q.j := by
    apply lt_of_mul_lt_mul_right _ hq.le
    rw [pow_add, pow_add]
    unfold r at bound
    linarith only [mul_lt_mul_of_pos_right bound (by positivity : (0:ℤ) < 2^q.p),
      mul_le_mul_of_nonneg_right hw (by positivity : (0:ℤ) ≤ 2^q.j)]
  have := (pow_lt_pow_iff_right₀ (by decide : (1:ℤ)<2)).mp lt
  unfold target
  omega

end
end Request
end ThreeBody.Escape.Cells

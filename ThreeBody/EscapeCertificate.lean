module

public import ThreeBody.EscapeBounds
import ThreeBody.Prediction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A direct, partial distance evaluator. The analytic envelope always
encloses the base. Whether it delivers the requested precision is decidable. -/
@[expose] public section
namespace ThreeBody.Escape
open Set

def Launch (μ : ℝ) (s : Set ℝ) (p v : Path 3) : Prop :=
  Solves (fun _ => μ) s p v ∧ p 0 = triangle 1 1 ∧ v 0 = triangle 3 7

-- The launch is at the left endpoint. Use one-sided uniqueness of the
-- relative Gram system on the two compact history images.
theorem pair_unique {m : Body → ℝ} {t : ℝ} {p v q w : Path 3}
    (h : Solves m (Icc 0 t) p v) (h' : Solves m (Ici 0) q w) (ht : 0 ≤ t)
    (hp : p 0 = q 0) (hv : v 0 = w 0) (i j : Body) :
    separation (p t i) (p t j) = separation (q t i) (q t j) := by
  let F := tableRate m
  let S := history p v '' Icc 0 t ∪ history q w '' Icc 0 t
  have cp : ContinuousOn (history p v) (Icc 0 t) :=
    fun _ hs => (h.history_deriv hs).continuousAt.continuousWithinAt
  have cq : ContinuousOn (history q w) (Icc 0 t) :=
    fun _ hs => (h'.history_deriv hs.1).continuousAt.continuousWithinAt
  have smooth {s : Set ℝ} {x u : Path 3} (hx : Solves m s x u)
      {r : ℝ} (hr : r ∈ s) : ContDiffAt ℝ 1 F (history x u r) := by
    apply tableRate_smooth
    all_goals simp only [history, read_distances]
    · exact hx.apart r hr 0 1 (by decide)
    · exact hx.apart r hr 0 2 (by decide)
    · exact hx.apart r hr 1 2 (by decide)
  have lip : LocallyLipschitzOn S F := by
    intro z hz
    have dz : ContDiffAt ℝ 1 F z := by
      rcases hz with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · exact smooth h hr
      · exact smooth h' hr.1
    obtain ⟨K, U, hu, hk⟩ := dz.exists_lipschitzOnWith
    exact ⟨K, U, nhdsWithin_le_nhds hu, hk⟩
  obtain ⟨_, hk⟩ := lip.exists_lipschitzOnWith_of_compact
    ((isCompact_Icc.image_of_continuousOn cp).union (isCompact_Icc.image_of_continuousOn cq))
  have eq := ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => S)
    (fun _ _ => hk) cp (fun _ hs => (h.history_deriv (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (fun r hs => Or.inl ⟨r, Ico_subset_Icc_self hs, rfl⟩)
    cq (fun _ hs => (h'.history_deriv hs.1).hasDerivWithinAt)
    (fun r hs => Or.inr ⟨r, Ico_subset_Icc_self hs, rfl⟩)
    (by simp [history,hp,hv])
  have e := congrArg distances (eq (right_mem_Icc.mpr ht))
  simp only [history,read_distances,Sides.mk.injEq] at e
  have self (x : V3) : separation x x = 0 := by simp [separation]
  fin_cases i <;> fin_cases j <;> simp only [self] <;>
    first | exact e.1 | exact e.2.1 | exact e.2.2 |
      (rw [separation_symm, separation_symm (q t _)]
       first | exact e.1 | exact e.2.1 | exact e.2.2)

theorem base_unique {μ t : ℝ} {p v q w : Path 3}
    (h : Launch μ (Icc 0 t) p v) (h' : Launch μ (Ici 0) q w) (ht : 0 ≤ t) :
    separation (p t 0) (p t 1) = separation (q t 0) (q t 1) :=
  pair_unique h.1 h'.1 ht (h.2.1.trans h'.2.1.symm) (h.2.2.trans h'.2.2.symm) 0 1

/-- Common mass `a/d`, physical time `n/e`, requested width `2⁻ᵖ`. -/
structure Query where
  a : ℕ
  d : ℕ
  n : ℕ
  e : ℕ
  p : ℕ

namespace Query
variable (q : Query)

def valid : Bool := decide (0 < q.a ∧ q.a ≤ q.d ∧ 0 < q.e)
def scale : ℕ := 4 * 2^q.p
def den : ℕ := 36*q.d*q.e*(q.e+q.n)
def num (k : ℕ) : ℕ := 36*q.d*(2*q.e+6*q.n)*(q.e+q.n) - k*q.a*q.n^2
def lo : ℕ := q.num 144 * q.scale / q.den
def hi : ℕ := (q.num 1 * q.scale + q.den - 1) / q.den
def check (l u s : ℕ) : Bool :=
  q.valid && decide (l = q.lo ∧ u = q.hi ∧ s = q.scale ∧ u ≤ l + 4)

noncomputable section
def mass : ℝ := q.a / (q.d : ℝ)
def time : ℝ := q.n / (q.e : ℝ)

def Encloses (l u : ℝ) : Prop :=
  (∃ p v, Launch q.mass (Ici 0) p v) ∧
  ∀ p v, Launch q.mass (Icc 0 q.time) p v →
    separation (p q.time 0) (p q.time 1) ∈ Icc l u

private theorem value (ha : q.a ≤ q.d) (hd : 0 < q.d) (he : 0 < q.e)
    (k : ℕ) (hk : k ≤ 144) :
    (q.num k : ℝ) / q.den =
      2 + 6*q.time - k*q.mass*q.time^2/(36*(1+q.time)) := by
  have sub : k*q.a*q.n^2 ≤ 36*q.d*(2*q.e+6*q.n)*(q.e+q.n) := by
    calc
      _ ≤ 144*q.d*q.n^2 := by gcongr
      _ ≤ 36*q.d*(6*q.n)*q.n := by nlinarith [Nat.zero_le (q.d*q.n^2)]
      _ ≤ _ := by gcongr <;> omega
  unfold num den mass time
  rw [Nat.cast_sub sub]
  push_cast
  field_simp

theorem encloses (hv : q.valid = true) :
    q.Encloses ((q.lo : ℝ)/q.scale) ((q.hi : ℝ)/q.scale) := by
  rw [valid, decide_eq_true_eq] at hv
  obtain ⟨ha, had, he⟩ := hv
  have hd := ha.trans_le had
  have hm : 0 < q.mass := by unfold mass; positivity
  have hμ : q.mass ≤ 1 := (div_le_one (by positivity : 0 < (q.d : ℝ))).mpr (by exact_mod_cast had)
  have ht : 0 ≤ q.time := by unfold time; positivity
  obtain ⟨f⟩ := exists_flight hm hμ
  have hf : Launch q.mass (Ici 0) f.position f.velocity :=
    ⟨f.solves hm, by simp [Flight.position, f.x0, f.y0], by simp [Flight.velocity, f.u0, f.v0]⟩
  refine ⟨⟨_, _, hf⟩, fun p v h => ?_⟩
  rw [base_unique h hf ht]
  have D : 0 < q.den := by unfold den; positivity
  have S : 0 < q.scale := by unfold scale; positivity
  have lower : q.lo*q.den ≤ q.num 144*q.scale := Nat.div_mul_le_self _ _
  have upper : q.num 1*q.scale ≤ q.hi*q.den := by
    have h := Nat.lt_mul_div_succ (q.num 1*q.scale + q.den - 1) D
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm q.den] at h
    unfold hi
    omega
  obtain ⟨l, u⟩ := f.rational_bounds hm ht
  constructor
  · apply le_trans _ l
    calc
      _ ≤ (q.num 144 : ℝ)/q.den :=
        (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by exact_mod_cast lower)
      _ = _ := by rw [q.value had hd he 144 le_rfl]; push_cast; field_simp; ring
  · apply le_trans u
    calc
      _ = (q.num 1 : ℝ)/q.den := by rw [q.value had hd he 1 (by decide)]; simp
      _ ≤ _ := (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by exact_mod_cast upper)

theorem verify (l u s : ℕ) (h : q.check l u s = true) :
    q.Encloses ((l : ℝ)/s) ((u : ℝ)/s) ∧ (u : ℝ)/s - l/s ≤ (2^q.p : ℝ)⁻¹ := by
  rw [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hv, rfl, rfl, rfl, hw⟩ := h
  refine ⟨q.encloses hv, ?_⟩
  have h' : (q.hi : ℝ) ≤ q.lo + 4 := by exact_mod_cast hw
  simp only [scale, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp
  linarith

end
end Query
end ThreeBody.Escape

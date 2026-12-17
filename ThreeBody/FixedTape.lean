module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-57. Two obstructions to fixed-launch computation. The section
comparison uses only a signed itinerary, not the draft existence theorems. -/
@[expose] public section
noncomputable section
namespace ThreeBody.FixedTape
open Function Filter Topology

/-! A positive sum of two square roots cannot hide an irrational term.
Apply this to `r*x + K*y`, where `K = r+x+y`. -/

private theorem sum_irrational {x y : ℝ} {a b : ℚ}
    (hx : Irrational x) (h : 0 < x + y) (ha : x^2 = a) (hb : y^2 = b) :
    Irrational (x + y) := by
  rintro ⟨q, hq⟩
  have hn : (q : ℝ) ≠ 0 := hq.symm ▸ h.ne'
  apply hx.ne_rat ((q^2 + a - b) / (2*q))
  push_cast
  rw [eq_div_iff (by positivity), hq, ← ha, ← hb]
  ring

/-- Irrationality survives even the squaring needed to handle a change
of length units by a square root of a rational. -/
theorem kinetic_sq {r a b : ℚ} {x y : ℝ} (hr : 0 < r)
    (hx : 0 < x) (hy : 0 < y) (hi : Irrational x)
    (ha : x^2 = a) (hb : y^2 = b) :
    Irrational (((r : ℝ) + x + y)^2) := by
  let K := (r : ℝ) + x + y
  rintro ⟨q, hq⟩
  change (q : ℝ) = K^2 at hq
  have hk : 0 < K := by unfold K; positivity
  have h₁ : ((r : ℝ)*x)^2 = ↑(r^2*a) := by push_cast; rw [mul_pow, ha]
  have h₂ : (K*y)^2 = ↑(q*b) := by push_cast; rw [mul_pow, hq, hb]
  apply (sum_irrational (hi.ratCast_mul hr.ne') (by positivity) h₁ h₂).ne_rat
    ((q + b - r^2 - a) / 2)
  push_cast
  rw [hq, ← ha, ← hb]
  unfold K
  ring

/-- AW1 with the common denominator `2*10^40` and length factor
removed. `side` is the integer numerator of the squared length. -/
def side (u : ℕ) : ℕ := u^2 + (Nat.sqrt (3*10^80))^2

theorem aw_radical :
    Irrational (Real.sqrt (side (10^40 + 2*10^10))) := by
  have h : Nat.sqrt (3*10^80) = 17320508075688772935274463415058723669428 := by
    symm
    rw [Nat.eq_sqrt']
    norm_num
  unfold side
  rw [h]
  norm_num

/-- `r` is the energy plus the base-pair potential, `p,q` the
positive numerators for the other two pairs after clearing lengths. -/
theorem aw_kinetic (r p q : ℚ) (hr : 0 < r) (hp : 0 < p) (hq : 0 < q) :
    Irrational (((r : ℝ) + p / Real.sqrt (side (10^40 + 2*10^10)) +
      q / Real.sqrt (side (10^40 - 2*10^10)))^2) := by
  have pos (u : ℕ) (hu : 0 < u) : 0 < (side u : ℝ) := by
    unfold side
    positivity
  have h₁ := pos (10^40 + 2*10^10) (by norm_num)
  have h₂ := pos (10^40 - 2*10^10) (by norm_num)
  apply kinetic_sq (a := p^2 / side (10^40 + 2*10^10))
    (b := q^2 / side (10^40 - 2*10^10)) hr (by positivity) (by positivity)
    (aw_radical.ratCast_div hp.ne')
  · rw [div_pow, Real.sq_sqrt h₁.le]; push_cast; rfl
  · rw [div_pow, Real.sq_sqrt h₂.le]; push_cast; rfl

/-- If the new base length has rational square and the new kinetic
energy is rational, their product cannot be a nonzero rational
multiple of the original kinetic energy. -/
theorem no_similarity {K L : ℝ} {d k c : ℚ} (hi : Irrational (K^2))
    (hl : L^2 = d) (hc : c ≠ 0) : (k : ℝ)*L ≠ c*K := by
  intro he
  apply (hi.ratCast_mul (pow_ne_zero 2 hc)).ne_rat (k^2*d)
  push_cast
  rw [← mul_pow, ← he, mul_pow, hl]

/-! A periodic signed itinerary is specified by a sign and a finite block.
Allow a different positive number of returns at every configuration. -/

abbrev Itinerary := Bool × (ℤ → Fin 3)
private abbrev Block := Bool × (Σ n : ℕ, Fin (n+1) → Fin 3)

private def repeatBlock (b : Block) : Itinerary :=
  (b.1, fun i =>
    let p : ℤ := b.2.1.succ
    have hp : 0 < p := by unfold p; positivity
    b.2.2 ⟨(i % p).toNat, by
      have := Int.emod_lt_of_pos i hp
      have := Int.emod_nonneg i hp.ne'
      unfold p at *
      omega⟩)

private theorem hasBlock (w : Itinerary) (n : ℕ)
    (h : Periodic w.2 (n.succ : ℤ)) : ∃ b, repeatBlock b = w := by
  refine ⟨(w.1, ⟨n, fun i => w.2 i.val⟩), Prod.ext rfl ?_⟩
  funext i
  let p : ℤ := n.succ
  change w.2 ↑(i % p).toNat = w.2 i
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by unfold p; positivity))]
  have he : i % p = i - (i / p) * p := by
    rw [mul_comm, eq_sub_iff_add_eq, Int.emod_add_mul_ediv]
  rw [he]
  exact h.sub_int_mul_eq (i / p)

/-- If for each infinite input tail there are adjacent snapshots of the
same run tending to the same distinct limit, no faithful full-state
realization on the closure can advance through a signed shift. -/
theorem noShift {X : Type*} [TopologicalSpace X] [T2Space X]
    {step : X → X} (hc : Continuous step) (run : ℕ → X)
    (next : ∀ i, step (run i) = run (i+1))
    (idle : Set ℕ → X) (distinct : Injective idle)
    (limit : ∀ s, ∃ j : ℕ → ℕ,
      Tendsto (fun n => run (j n)) atTop (𝓝 (idle s)) ∧
      Tendsto (fun n => run (j n + 1)) atTop (𝓝 (idle s)))
    (code : X → Itinerary)
    (advance : ∀ x, ∃ n : ℕ, ∀ i : ℤ,
      (code (step x)).2 i = (code x).2 (i + n.succ)) :
    ¬ Injective code := by
  intro inj
  have blocks (s : Set ℕ) : ∃ b, repeatBlock b = code (idle s) := by
    obtain ⟨j, hj, hk⟩ := limit s
    have fixed : step (idle s) = idle s := by
      apply tendsto_nhds_unique _ hk
      simpa only [Function.comp_def, next] using (hc.tendsto _).comp hj
    obtain ⟨n, hn⟩ := advance (idle s)
    rw [fixed] at hn
    exact hasBlock _ n fun i => (hn i).symm
  choose b hb using blocks
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat Block
  apply cantor_injective (f ∘ b)
  intro s t h
  exact distinct (inj ((hb s).symm.trans ((congrArg repeatBlock (hf h)).trans (hb t))))

/-! Two independent ways to protect a sample from clock drift. -/

/-- For a bit held throughout a sweep, endpoint errors smaller than
half the sweep suffice. No correctness of intervening event indices. -/
theorem sweep {start width a b : ℝ} (wa : |a - start| < width/2)
    (wb : |b - (start + width)| < width/2) :
    a < start + width/2 ∧ start + width/2 < b := by
  constructor
  · linarith [(abs_lt.mp wa).2]
  · linarith [(abs_lt.mp wb).1]

/-- AX clock correction, using the interval endpoints of the two
possible changes in phase and an imperfect sign test. -/
theorem correct {e estimate d : ℝ} (he : |e| ≤ 0.005)
    (herr : |estimate - e| ≤ 0.00001)
    (short : 0 ≤ estimate → -0.00481 ≤ d ∧ d ≤ -0.00194)
    (long : estimate < 0 → 0.00087 ≤ d ∧ d ≤ 0.00374) :
    |e + d| ≤ 0.005 := by
  rw [abs_le] at *
  rcases le_or_gt 0 estimate with h | h
  · constructor <;> linarith [short h]
  · constructor <;> linarith [long h]

/-- At an AX lineup, a short leg `x` and the long leg `x+y`
are separated even allowing `0.024` distance error at sampling. -/
theorem pair_gap {x y d : ℝ} (hx : 0.69 < x) (hy : 0.69 < y)
    (hi : 0.31 * (x^2 + y^2 + (x+y)^2) ≤ 1.14) :
    (|d - x| ≤ 0.024 → d < 1.19 - 0.15) ∧
    (|d - (x+y)| ≤ 0.024 → 1.19 + 0.15 < d) := by
  have small : x < 1 := by
    by_contra! h
    nlinarith [sq_nonneg (x-1), sq_nonneg (y-0.69), sq_nonneg (x+y-1.69)]
  constructor <;> intro h <;> linarith [abs_le.mp h]

end ThreeBody.FixedTape

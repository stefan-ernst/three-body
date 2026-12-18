module

public import ThreeBody.EndpointSignCheck

/-! TB-108. The collected divided Lie powers share the factorial
grid from R20 §1. The grid does not need the small-step test; that
test bounds the absolute values separately. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Signs
open BlockArc BlockCheck BlockLearn EndpointDomain MvPolynomial

def On (b : ℕ) (p : LocalPoly) := ∀ e, (p.coeff e).den ∣ b

namespace On
variable {a b : ℕ} {p q : LocalPoly}

theorem mono (hp : On a p) (h : a ∣ b) : On b p := fun e => (hp e).trans h
theorem zero : On b 0 := by intro e; simp
theorem var (i : Coord) : On b (X i) := by
  intro e; rw [coeff_X]; split <;> simp
theorem const {x : ℚ} (h : x.den ∣ b) : On b (C x) := by
  intro e; rw [coeff_C]; split <;> simp [h]
theorem sub (hp : On b p) (hq : On b q) : On b (p-q) := by
  intro e
  rw [coeff_sub]
  exact (Rat.sub_den_dvd_lcm ..).trans (Nat.lcm_dvd (hp e) (hq e))
theorem neg (hp : On b p) : On b (-p) := by
  simpa using (zero (b := b)).sub hp

private theorem sum_den {ι : Type} {s : Finset ι} {f : ι → ℚ}
    (h : ∀ i ∈ s, (f i).den ∣ b) : (∑ i ∈ s, f i).den ∣ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (Rat.add_den_dvd_lcm ..).trans (Nat.lcm_dvd (h i (by simp))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem sum {ι : Type} {s : Finset ι} {f : ι → LocalPoly}
    (h : ∀ i ∈ s, On b (f i)) : On b (∑ i ∈ s, f i) := by
  intro e
  rw [coeff_sum]
  exact sum_den fun i hi => h i hi e

theorem mul (hp : On a p) (hq : On b q) : On (a*b) (p*q) := by
  intro e
  rw [coeff_mul]
  exact sum_den fun t _ => (Rat.mul_den_dvd ..).trans (Nat.mul_dvd_mul (hp t.1) (hq t.2))

theorem times (hp : On b p) (hq : On 1 q) : On b (p*q) := by
  simpa using hp.mul hq

theorem lie {v : Coord → LocalPoly} (hp : On a p) (hv : ∀ i, On b (v i)) :
    On (a*b) (mkDerivation ℚ v p) := by
  conv_rhs => rw [p.as_sum,map_sum]
  refine sum fun e _ => ?_
  rw [mkDerivation_monomial,smul_eq_C_mul]
  apply (const (hp e)).mul
  unfold Finsupp.sum
  refine sum fun i _ => ?_
  dsimp only
  rw [smul_eq_mul,mul_comm]
  apply (hv i).times
  intro k
  rw [coeff_monomial]
  split <;> simp

end On

def base (m : Body → ℚ) (h : ℚ) := h.den * ∏ i, (m i).den

theorem field_grid (m : Body → ℚ) (h : ℚ) (i : Coord) : On (base m h) (vector m h i) := by
  apply (On.const (dvd_refl h.den)).mul
  have gap (j k : Coord) : On 1 (X j - X k) := (On.var j).sub (On.var k)
  have cube (e : Body) : On 1 (X (.inr e)^3) := by
    rw [pow_succ,pow_two]
    exact ((On.var _).times (On.var _)).times (On.var _)
  rcases i with (⟨i,k⟩|⟨i,k⟩)|e
  · exact On.var _
  · rw [raw,field]
    refine On.sum fun j hj => ?_
    split
    · exact On.zero
    exact ((On.const (Finset.dvd_prod_of_mem (fun l => (m l).den) hj)).times (gap _ _)).times (cube _)
  · rw [raw,field]
    apply ((cube e).neg.mono (one_dvd _)).times
    exact On.sum fun _ _ => (gap _ _).times (gap _ _)

theorem term_grid (m : Body → ℚ) (h : ℚ) (i : Coord) (j : ℕ) :
    On (j.factorial * base m h ^ j) (term m h i j) := by
  induction j with
  | zero => exact On.var _
  | succ j ih =>
    have inv : ((j+1:ℚ)⁻¹).den ∣ j+1 := by
      rw [← Nat.cast_succ,Rat.den_inv,Rat.num_natCast]
      split
      · exact one_dvd _
      · rw [Int.natAbs_natCast]
    rw [term,Nat.factorial_succ,pow_succ,show
      (j+1)*j.factorial*(base m h ^ j * base m h) =
        (j+1)*(j.factorial*base m h ^ j * base m h) by simp only [mul_assoc]]
    exact (On.const inv).mul (ih.lie (field_grid m h))

def denominator (q : Query) (d : Data) := d.order.factorial * base q.m (step q d) ^ d.order

theorem series_grid (q : Query) (d : Data) (i : Coord) : On (denominator q d) (series q d i) := by
  refine On.sum fun j hj => ?_
  have le := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  exact (term_grid q.m (step q d) i j).mono
    (Nat.mul_dvd_mul (Nat.factorial_dvd_factorial le) (pow_dvd_pow _ le))

theorem denominator_pos (q : Query) (d : Data) : 0 < denominator q d :=
  Nat.mul_pos (Nat.factorial_pos _) (pow_pos (Nat.mul_pos (Rat.den_pos _)
    (Finset.prod_pos fun _ _ => Rat.den_pos _)) _)

theorem denominator_le {q : Query} {d : Data} {k : ℕ}
    (input : InputBits q k) (depth : top d ≤ k) (order : d.order ≤ k) :
    denominator q d ≤ 2^(k*k+5*k*k) := by
  have masses : (∏ i, (q.m i).den) ≤ 2^(k*3) := by
    simpa [Body,pow_mul] using Finset.prod_le_prod (s := Finset.univ) fun i _ => (input.mass i).den
  have date : (step q d).den ≤ 2^(k+k) :=
    (input.date.div ((Bits.two _).mono depth)).den
  have field : base q.m (step q d) ≤ 2^(5*k) := by
    rw [show 5*k = k+k+k*3 by omega,pow_add]
    exact Nat.mul_le_mul date masses
  rw [denominator,pow_add,pow_mul,pow_mul]
  exact Nat.mul_le_mul ((Nat.factorial_le_pow _).trans
    ((Nat.pow_le_pow_left (order.trans Nat.lt_two_pow_self.le) _).trans
      (Nat.pow_le_pow_right (by positivity) order)))
    ((Nat.pow_le_pow_left field _).trans (Nat.pow_le_pow_right (by positivity) order))

def jetHeight (k : ℕ) := k+1+(k*k+5*k*k)

theorem series_short {q : Query} {d : Data} {k : ℕ}
    (input : InputBits q k) (depth : top d ≤ k) (order : d.order ≤ k)
    (safe : Cell.Safe q.m (step q d) d.R) (i : Coord) :
    Storage.Short (5*k+1) (jetHeight k) (series q d i) := by
  have bound (j) (hj : j ∈ Finset.range (d.order+1)) :
      Budget (5*k+1) 0 ((term q.m (step q d) i j).map (algebraMap ℚ ℝ)) := by
    rw [term_eq]
    exact safe.budget ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans order) le_rfl i
  constructor
  · apply totalDegree_finsetSum_le
    intro j hj
    have deg := (bound j hj).1
    have inj : Function.Injective (algebraMap ℚ ℝ) := Rat.cast_injective
    rwa [totalDegree,support_map_of_injective _ inj] at deg
  · intro e
    have mag : |(series q d i).coeff e| ≤ 2^(k+1) := by
      rw [series,coeff_sum]
      refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ 1 ?_).trans ?_)
      · intro j hj
        have le := (bound j hj).2 e
        rw [coeff_map,pow_zero] at le
        change |((term q.m (step q d) i j).coeff e : ℝ)| ≤ 1 at le
        exact_mod_cast le
      · rw [Finset.card_range,nsmul_eq_mul,mul_one]
        exact_mod_cast (Nat.succ_le_succ order).trans (Nat.lt_two_pow_self (n := k+1)).le
    exact BlockLearn.Grid.bits ⟨series_grid q d i e,mag⟩ (denominator_pos q d)
      (denominator_le input depth order)

end ThreeBody.EndpointDiscovery.Signs

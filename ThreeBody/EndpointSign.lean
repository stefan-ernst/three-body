module

public import ThreeBody.GramNormal
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-242. Endpoint size and the signed unit-time comparison.
No lower gap bound on the intervening orbit. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointSign
open LaunchVariation VirialClock Set

variable {m : Body → ℝ} {x v : Path 3} {T S : ℝ}

private theorem along (T : ℝ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    T*s ∈ uIcc 0 T := by
  rcases le_total 0 T with h|h
  · rw [uIcc_of_le h]
    exact ⟨mul_nonneg h hs.1,mul_le_of_le_one_right h hs.2⟩
  · rw [uIcc_of_ge h]
    exact ⟨by nlinarith [hs.2],mul_nonpos_of_nonpos_of_nonneg h hs.1⟩

private def balance (m : Body → ℝ) (x v : Path 3) (t : ℝ) :=
  pair m (x t) (x t) - t * (2 * pair m (x t) (v t)) + 2*t^2 * energy m (x t) (v t)

/-- The virial cancellation uses the binding at the requested date,
even if it was much larger somewhere between launch and that date. -/
theorem endpoint (h : Solves m (uIcc 0 T) x v) :
    (∑ i, m i * ∑ k, (x T i k - T*v T i k)^2) ≤
      pair m (x 0) (x 0) + 2*T^2 * potential m (x T) := by
  let f := fun s => balance m x v (T*s)
  let g := fun s => -2 * (T*s) * potential m (x (T*s)) * T
  have der (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivAt f (g s) s := by
    have ht := along T hs
    obtain ⟨hi,hj⟩ := GramNormal.moment h ht
    have dt := hasDerivAt_id' (T*s)
    have e := (hi.fun_sub (dt.fun_mul hj)).fun_add
      (((dt.pow 2).const_mul 2).fun_mul (h.energy_deriv ht))
    exact (e.comp s ((hasDerivAt_id' s).const_mul T)).congr_deriv (by unfold g; ring)
  obtain ⟨s,hs,eq⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one
    (fun t ht => (der t ht).continuousAt.continuousWithinAt)
    (fun t ht => der t (Ioo_subset_Icc_self ht))
  have pos (i j : Body) (ne : i ≠ j) : 0 < binding m (x (T*s)) i j :=
    mul_pos (mul_pos (h.positive _) (h.positive _))
      (inv_pos.mpr (h.apart _ (along T (Ioo_subset_Icc_self hs)) _ _ ne))
  have hu : 0 < potential m (x (T*s)) :=
    add_pos (add_pos (pos 0 1 (by decide)) (pos 0 2 (by decide))) (pos 1 2 (by decide))
  have nonpos : g s ≤ 0 := by
    rw [show g s = -(2*T^2*s*potential m (x (T*s))) by unfold g; ring]
    exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (by positivity) hs.1.le) hu.le)
  have le : balance m x v T ≤ pair m (x 0) (x 0) := by
    rw [eq] at nonpos
    simpa [f,balance,sub_nonpos] using nonpos
  suffices (∑ i, m i * ∑ k, (x T i k - T*v T i k)^2) =
      balance m x v T + 2*T^2 * potential m (x T) by
    rw [this]; exact add_le_add_left le _
  simp only [balance,pair,dot,energy,potential,Fin.sum_univ_three]
  ring

/-- Change units, labels and axes with a common translation and boost.
`T` can be negative. -/
theorem transform (h : Solves m (uIcc 0 T) x v) (ht : T ≠ 0) (hs : 0 < S)
    (π σ : Equiv.Perm Body) (a b : Vec 3) :
    Solves (fun i => S^3*T^2*m (π i)) (Icc 0 1)
      (fun s i k => S*x (T*s) (π i) (σ k) + a k + s*b k)
      (fun s i k => S*T*v (T*s) (π i) (σ k) + b k) := by
  let y := fun (s : ℝ) (i k : Body) => S*x (T*s) (π i) (σ k) + a k + s*b k
  have dist (s : ℝ) (i j : Body) :
      separation (y s i) (y s j) = S * separation (x (T*s) (π i)) (x (T*s) (π j)) := by
    have e (k) : y s j k - y s i k =
        S * (x (T*s) (π j) (σ k) - x (T*s) (π i) (σ k)) := by unfold y; ring
    simp only [separation,e,mul_pow,← Finset.mul_sum]
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs.le,
      Equiv.sum_comp σ (fun k => (x (T*s) (π j) k - x (T*s) (π i) k)^2)]
  refine ⟨fun i => mul_pos (mul_pos (by positivity) (sq_pos_of_ne_zero ht))
    (h.positive _),?_,?_,?_⟩
  · intro s h₁ i j ne
    rw [dist]
    exact mul_pos hs (h.apart _ (along T h₁) _ _ (π.injective.ne ne))
  · intro s h₁ i k
    have u := (h.velocity _ (along T h₁) (π i) (σ k)).comp s ((hasDerivAt_id' s).const_mul T)
    exact (((u.const_mul S).add_const (a k)).fun_add
      ((hasDerivAt_id' s).mul_const (b k))).congr_deriv (by ring)
  · intro s h₁ i k
    have u := (h.gravity _ (along T h₁) (π i) (σ k)).comp s ((hasDerivAt_id' s).const_mul T)
    apply ((u.const_mul (S*T)).add_const (b k)).congr_deriv
    rw [mul_one]
    change S*T*(accel m (x (T*s)) (π i) (σ k) * T) =
      accel _ (y s) i k
    unfold accel
    rw [← Equiv.sum_comp π,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Equiv.apply_eq_iff_eq,dist]
    split
    · ring
    · unfold y
      field_simp
      ring

/-- A time-limited gap solver may give *either* bit in the strip.
Outside it the returned half interval is forced. -/
theorem compare {x c δ : ℝ} (hs : 0 < S) (hd : 1 ≤ S*δ) (bit : Bool)
    (low : S*(x-c) ≤ -1 → bit = false) (high : 1 ≤ S*(x-c) → bit = true) :
    if bit then c-δ ≤ x else x ≤ c+δ := by
  split
  · rename_i hb
    by_contra! bad
    have := low (by nlinarith)
    simp_all
  · rename_i hb
    by_contra! bad
    exact hb (high (by nlinarith))

/-- Off-promise replies are arbitrary. Two shifted tests also allow
one of the calls to run forever. -/
theorem race {z : ℝ} :
    (1 ≤ |z-1| ∨ 1 ≤ |z+1|) ∧
    ∀ r : ℝ, |r| ≤ 1 → (z ≤ -2 → z+r ≤ -1) ∧ (2 ≤ z → 1 ≤ z+r) := by
  constructor
  · rcases le_total z 0 with h|h
    · left; linarith [neg_le_abs (z-1)]
    · right; linarith [le_abs_self (z+1)]
  · intro r hr
    constructor <;> intro h <;> linarith [abs_le.mp hr]

/-- Choose a separating axis and its orientation for each pair
at the endpoint. It suffices to bound their relative rates while
these same three projections still separate the bodies. -/
theorem terminal {g d : Fin 3 → ℝ → ℝ} {b M : ℝ} (hb : 0 < b) (hm : M < b/2)
    (start : ∀ i, b ≤ g i 0)
    (der : ∀ i s, s ∈ Icc (0:ℝ) 1 → HasDerivAt (g i) (d i s) s)
    (rate : ∀ s ∈ Icc (0:ℝ) 1, (∀ j, b/2 < g j s) → ∀ i, -M ≤ d i s) :
    ∀ s ∈ Icc (0:ℝ) 1, ∀ i, b/2 < g i s := by
  let bad := fun i => {s ∈ Icc (0:ℝ) 1 | g i s ≤ b/2}
  have compact : IsCompact (⋃ i, bad i) := by
    apply isCompact_iUnion
    intro i
    have cont : ContinuousOn (g i) (Icc (0:ℝ) 1) :=
      fun t ht => (der i t ht).continuousAt.continuousWithinAt
    exact isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_le cont continuousOn_const) fun _ h => h.1
  intro s hs i
  by_contra! h
  obtain ⟨t,ht,first⟩ := compact.exists_isLeast ⟨s,mem_iUnion.mpr ⟨i,hs,h⟩⟩
  obtain ⟨j,hj,hit⟩ := mem_iUnion.mp ht
  have pos : 0 < t := lt_of_le_of_ne hj.1 (by
    intro eq; rw [← eq] at hit; linarith [start j])
  obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope (g j) (d j) pos
    (fun r hr => (der j r ⟨hr.1,hr.2.trans hj.2⟩).continuousAt.continuousWithinAt)
    (fun r hr => der j r ⟨hr.1.le,hr.2.le.trans hj.2⟩)
  have sub : u ∈ Icc (0:ℝ) 1 := ⟨hu.1.le,hu.2.le.trans hj.2⟩
  have lo := rate u sub (fun k => lt_of_not_ge fun hk =>
    hu.2.not_ge (first (mem_iUnion.mpr ⟨k,sub,hk⟩))) j
  rw [sub_zero] at e
  have bound := (le_div_iff₀ pos).mp (lo.trans_eq e)
  nlinarith [start j,hj.2]

/-- A probe directed inward from either signed endpoint. Bound the
velocity change only on the final short segment. -/
theorem secant {f v a : ℝ → ℝ} {u w h A ε : ℝ} (hh : h ≠ 0)
    (d : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt f (h*v s) s)
    (dv : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt v (h*a s) s)
    (ha : ∀ s ∈ Icc (0:ℝ) 1, |a s| ≤ A)
    (hu : |u-f 0| ≤ ε) (hw : |w-f 1| ≤ ε) :
    |(w-u)/h-v 0| ≤ 2*ε/|h| + |h| * A := by
  obtain ⟨s,hs,e⟩ := exists_hasDerivAt_eq_slope f (fun t => h*v t) zero_lt_one
    (fun t ht => (d t ht).continuousAt.continuousWithinAt)
    (fun t ht => d t (Ioo_subset_Icc_self ht))
  obtain ⟨t,ht,r⟩ := exists_hasDerivAt_eq_slope v (fun t => h*a t) hs.1
    (fun t ht => (dv t ⟨ht.1,ht.2.trans hs.2.le⟩).continuousAt.continuousWithinAt)
    (fun t ht => dv t ⟨ht.1.le,(ht.2.trans hs.2).le⟩)
  simp only [sub_zero,div_one] at e r
  have eq : (w-u)/h-v 0 = ((w-f 1)-(u-f 0))/h + h*a t*s := by
    rw [(eq_div_iff hs.1.ne').mp r]
    field_simp
    linarith
  rw [eq]
  apply (abs_add_le ..).trans
  apply add_le_add
  · rw [abs_div,two_mul]
    exact div_le_div_of_nonneg_right ((abs_sub ..).trans (add_le_add hw hu)) (abs_nonneg _)
  · rw [abs_mul,abs_mul,abs_of_pos hs.1]
    exact (mul_le_of_le_one_right (by positivity) hs.2.le).trans
      (mul_le_mul_of_nonneg_left (ha t ⟨ht.1.le,(ht.2.trans hs.2).le⟩) (abs_nonneg _))

end ThreeBody.EndpointSign

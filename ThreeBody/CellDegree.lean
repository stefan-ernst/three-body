module
public import ThreeBody.EndpointGuard
public import ThreeBody.PredictionLaunch
public import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-159. A signed time sweep inside a single similarity segment.
The polynomial and all its coefficients can depend on the date. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget.CellDegree
open Set Polynomial

def weight (i : Fin 12) : ℕ := if (index.symm i).1.1 = 0 then 3 else 0
def scale (x : Space) (s : ℝ) : Space := fun i => x i * s ^ weight i / s

/-- Subtract the middle level after multiplying it by the position scale.
Every term then has a nonnegative exponent after clearing just `s^d`. -/
theorem restrict (P : MvPolynomial (Fin 12) ℝ) (x : Space) (m : ℝ) :
    ∃ p : ℝ[X], p.natDegree ≤ 3*P.totalDegree+2 ∧
      ∀ s : ℝ, 0 < s → p.eval s =
        s^P.totalDegree * (MvPolynomial.eval (scale x s) P - m*s^2) := by
  let d := P.totalDegree
  let size := fun (e : Fin 12 →₀ ℕ) => ∑ i ∈ e.support, e i
  let w := fun (e : Fin 12 →₀ ℕ) => ∑ i ∈ e.support, weight i * e i
  let term := fun e => C (P.coeff e * ∏ i ∈ e.support, x i ^ e i) * X^(d-size e+w e)
  have le (e) (he : e ∈ P.support) : size e ≤ d := MvPolynomial.le_totalDegree he
  refine ⟨(∑ e ∈ P.support, term e) - C m * X^(d+2),
    natDegree_sub_le .. |>.trans (max_le ?_ ?_),?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro e he
    have bound : w e ≤ 3 * size e := by
      unfold w size
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (by unfold weight; split <;> decide)
    refine (natDegree_C_mul_le ..).trans ?_
    rw [natDegree_X_pow]
    change d-size e+w e ≤ 3*d+2
    have := le e he
    omega
  · refine (natDegree_C_mul_le ..).trans ?_
    rw [natDegree_X_pow]
    unfold d
    omega
  intro s hs
  rw [eval_sub,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,pow_add,mul_sub,
    MvPolynomial.eval_eq,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro e he
    simp only [term,eval_mul,eval_C,eval_pow,eval_X,scale,div_pow,mul_pow,← pow_mul,
      Finset.prod_div_distrib,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
    change _ * s^(d-size e+w e) = s^d * (_ * (_ * s^(w e) / s^(size e)))
    have cancel : s^(d-size e) = s^d / s^(size e) := by
      rw [eq_div_iff (by positivity),← pow_add,Nat.sub_add_cancel (le e he)]
    rw [pow_add,cancel]
    ring
  · unfold d
    ring

def Visits (f : ℝ → ℝ) (m ε L : ℝ) :=
  ∀ t : ℝ, (∃ u, |u-t| ≤ L ∧ f u < m-ε) ∧ (∃ v, |v-t| ≤ L ∧ m+ε < f v)

private theorem count {p : ℝ[X]} {a W L : ℝ} (hL : 0 < L)
    (g : ℝ → ℝ) (mono : MonotoneOn g (Icc 1 a))
    (hit : ∀ t, L ≤ t → t+L ≤ W →
      (∃ s ∈ Icc 1 a, |g s-t| ≤ L ∧ p.eval s < 0) ∧
      (∃ s ∈ Icc 1 a, |g s-t| ≤ L ∧ 0 < p.eval s)) :
    W ≤ 4*L*(p.natDegree+1) := by
  by_contra! large
  let n := p.natDegree+1
  let t := fun i : Fin n => (4*(i.val:ℝ)+2)*L
  have both (i : Fin n) := hit (t i) (by unfold t; nlinarith [Nat.cast_nonneg (α := ℝ) i.val])
    (by
      have b : (i.val:ℝ) ≤ p.natDegree := by
        exact_mod_cast (show i.val ≤ p.natDegree from Nat.le_of_lt_succ i.isLt)
      unfold t
      nlinarith)
  have pair (i : Fin n) : ∃ u v, u ∈ Icc 1 a ∧ v ∈ Icc 1 a ∧ u < v ∧
      |g u-t i| ≤ L ∧ |g v-t i| ≤ L ∧ p.eval u * p.eval v < 0 := by
    obtain ⟨⟨u,hu,bu,neg⟩,⟨v,hv,bv,pos⟩⟩ := both i
    rcases lt_trichotomy u v with h|rfl|h
    · exact ⟨u,v,hu,hv,h,bu,bv,mul_neg_of_neg_of_pos neg pos⟩
    · exact False.elim (lt_asymm neg pos)
    · exact ⟨v,u,hv,hu,h,bv,bu,mul_neg_of_pos_of_neg pos neg⟩
  choose u v hu hv uv bu bv sign using pair
  have sep (i j : Fin n) (ij : i < j) : v i ≤ u j := by
    by_contra! bad
    have b : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from ij)
    have lo := (abs_le.mp (bu j)).1
    have hi := (abs_le.mp (bv i)).2
    unfold t at lo hi
    nlinarith [mono (hu j) (hv i) bad.le]
  exact Nat.not_succ_le_self _ (EndpointGuard.oscillations p u v uv sep sign)

theorem degree {f : ℝ → ℝ} {m ε L r : ℝ} (hits : Visits f m ε L)
    (hL : 0 < L) (hr : 0 < r) (small : r ≤ 1) (x : Space) (T : ℝ)
    (P : MvPolynomial (Fin 12) ℝ)
    (fit : ∀ s ∈ Icc 1 (1+r), |MvPolynomial.eval (scale x s) P - s^2*f (T/s^3)| ≤ ε) :
    |T| * r ≤ 32*L*(3*P.totalDegree+3) := by
  obtain ⟨p,hp,eq⟩ := restrict P x m
  let g := fun s : ℝ => |T| - |T|/s^3
  have mono : MonotoneOn g (Icc 1 (1+r)) := by
    intro s hs u _ le
    have pos := zero_lt_one.trans_le hs.1
    exact sub_le_sub_left (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (pow_le_pow_left₀ pos.le le 3)) _
  have range : Icc 0 (g (1+r)) ⊆ g '' Icc 1 (1+r) := by
    have c : ContinuousOn g (Icc 1 (1+r)) :=
      continuousOn_const.sub (continuousOn_const.div (continuousOn_id.pow 3)
        fun s hs => pow_ne_zero _ (zero_lt_one.trans_le hs.1).ne')
    simpa [g] using intermediate_value_Icc (by linarith : (1:ℝ) ≤ 1+r) c
  have bound : g (1+r) ≤ 4*L*(p.natDegree+1) := by
    apply count hL g mono
    intro t ht endt
    let b := if 0 ≤ T then T-t else T+t
    have pull (u : ℝ) (hu : |u-b| ≤ L) :
        ∃ s ∈ Icc 1 (1+r), |g s-t| ≤ L ∧ T/s^3 = u := by
      let w := if 0 ≤ T then T-u else u-T
      have near : |w-t| ≤ L := by
        unfold w
        unfold b at hu
        split_ifs at * <;> rw [abs_le] at hu ⊢ <;> constructor <;> linarith
      obtain ⟨s,hs,e⟩ := range (show w ∈ Icc 0 (g (1+r)) from
        ⟨by linarith [(abs_le.mp near).1],by linarith [(abs_le.mp near).2]⟩)
      refine ⟨s,hs,by rwa [e],?_⟩
      unfold g w at e
      split at e
      · rw [abs_of_nonneg (by assumption)] at e
        linarith
      · rw [abs_of_neg (by linarith : T < 0),neg_div] at e
        linarith
    obtain ⟨⟨u,hu,low⟩,⟨v,hv,high⟩⟩ := hits b
    constructor
    · obtain ⟨s,hs,a,e⟩ := pull u hu
      have pos := zero_lt_one.trans_le hs.1
      have h := (abs_le.mp (fit s hs)).2
      rw [e] at h
      refine ⟨s,hs,a,?_⟩
      rw [eq s pos]
      apply mul_neg_of_pos_of_neg (by positivity)
      nlinarith [one_le_pow₀ hs.1 (n := 2),mul_le_mul_of_nonneg_right
        (one_le_pow₀ hs.1 (n := 2)) ((abs_nonneg _).trans (fit s hs)),
        mul_lt_mul_of_pos_left low (sq_pos_of_pos pos)]
    · obtain ⟨s,hs,a,e⟩ := pull v hv
      have pos := zero_lt_one.trans_le hs.1
      have h := (abs_le.mp (fit s hs)).1
      rw [e] at h
      refine ⟨s,hs,a,?_⟩
      rw [eq s pos]
      apply mul_pos (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ hs.1 (n := 2))
        ((abs_nonneg _).trans (fit s hs)),mul_lt_mul_of_pos_left high (sq_pos_of_pos pos)]
  have sweep : |T| * r ≤ 8*g (1+r) := by
    have a : (1+r)^3 ≤ (2:ℝ)^3 := pow_le_pow_left₀ (by positivity) (by linarith) _
    have b : 1+r ≤ (1+r)^3 := by nlinarith [sq_nonneg r, pow_pos hr 3]
    have e : g (1+r)*(1+r)^3 = |T| *((1+r)^3-1) := by
      unfold g
      field_simp
    have nonneg : 0 ≤ g (1+r) := by
      simpa [g] using mono (show (1:ℝ) ∈ Icc 1 (1+r) from ⟨le_rfl,by linarith⟩)
        (right_mem_Icc.mpr (by linarith)) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left a nonneg,mul_le_mul_of_nonneg_left b (abs_nonneg T)]
  have d : (p.natDegree:ℝ) ≤ 3*P.totalDegree+2 := by exact_mod_cast hp
  nlinarith

end ThreeBody.PredictionTarget.CellDegree

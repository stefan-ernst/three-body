module

public import ThreeBody.Dynamics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-244. Fixed coordinate orders force a short interval.
The same inequalities cover one isolated edge and the full box. -/
@[expose] public noncomputable section
namespace ThreeBody.OrderExchange
open Set

variable {m : Body → ℝ} {p : Triple} {i j k : Body} {u S : ℝ}

private theorem component (p : Triple) (i j k : Body) :
    |p j k-p i k| ≤ separation (p i) (p j) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact Finset.single_le_sum (f := fun l => (p j l-p i l)^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ k)

/-- The opposite end supplies an inward term. A body pulling outward
must be far; the allowance is charged even for zero terms. -/
private theorem inward (hu : 0 < u) (hs : 0 < S) (mass : ∀ w, u ≤ m w)
    (apart : ∀ w, i ≠ w → 0 < separation (p i) (p w))
    (ij : i ≠ j) (near : separation (p i) (p j) ≤ S)
    (c : ℝ) (hc : |c| = 1) (ord : 0 ≤ c*(p j k-p i k))
    (far : ∀ w, c*(p w k-p i k) < 0 →
      18*m w*S^2 ≤ u*separation (p i) (p w)^2) :
    u*(c*(p j k-p i k))/S^3 - u/(6*S^2) ≤ c*accel m p i k := by
  let a := u*(c*(p j k-p i k))/S^3
  let b := u/(18*S^2)
  have hb : 0 ≤ b := by unfold b; positivity
  unfold accel
  rw [Finset.mul_sum]
  calc
    _ = ∑ w : Body, ((if w = j then a else 0) - b) := by
      rw [Finset.sum_sub_distrib,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ j)]
      simp only [Fin.sum_univ_three,a,b]
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro w _
      by_cases eq : i = w
      · subst w
        simp [ij,hb]
      rw [ite_eq_right eq,← mul_div_assoc,show c*(m w*(p w k-p i k)) =
        m w*(c*(p w k-p i k)) by ring]
      have hp := apart w eq
      have mw := hu.trans_le (mass w)
      split
      · rename_i e
        subst w
        apply (sub_le_self a hb).trans
        exact (div_le_div_of_nonneg_left (mul_nonneg hu.le ord)
          (pow_pos hp 3) (pow_le_pow_left₀ hp.le near 3)).trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mass _) ord) (by positivity))
      · rcases le_or_gt 0 (c*(p w k-p i k)) with h|h
        · exact (sub_nonpos.mpr hb).trans (div_nonneg (mul_nonneg mw.le h) (by positivity))
        have low : -separation (p i) (p w) ≤ c*(p w k-p i k) :=
          (abs_le.mp (by rw [abs_mul,hc,one_mul]; exact component p i w k :
            |c*(p w k-p i k)| ≤ separation (p i) (p w))).1
        have cost : m w / separation (p i) (p w)^2 ≤ b := by
          unfold b
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith only [far w h]
        calc
          _ ≤ -(m w / separation (p i) (p w)^2) := by linarith
          _ = m w * (-separation (p i) (p w)) / separation (p i) (p w)^3 := by field_simp
          _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left low mw.le)
            (by positivity)

def span (lo hi : Body → Body) (p : Triple) := ∑ k, (p (hi k) k - p (lo k) k)

def Ordered (m : Body → ℝ) (u : ℝ) (lo hi : Body → Body) (p : Triple) : Prop :=
  ∀ k, let i := lo k; let j := hi k; let F := span lo hi p
       i ≠ j ∧ p i k ≤ p j k ∧ separation (p i) (p j) ≤ F ∧
       (∀ w, p w k < p i k → 18*m w*F^2 ≤ u*separation (p i) (p w)^2) ∧
       (∀ w, p j k < p w k → 18*m w*F^2 ≤ u*separation (p j) (p w)^2)

variable {lo hi : Body → Body}

theorem pull (hu : 0 < u) (mass : ∀ w, u ≤ m w)
    (apart : ∀ i j, i ≠ j → 0 < separation (p i) (p j))
    (ord : Ordered m u lo hi p) :
    span lo hi (accel m p) ≤ -(u/(span lo hi p)^2) := by
  let F := span lo hi p
  have hf : 0 < F := (apart _ _ (ord 0).1).trans_le (ord 0).2.2.1
  calc
    _ ≤ ∑ k, (u/(3*F^2) - 2*u*(p (hi k) k - p (lo k) k)/F^3) := by
      apply Finset.sum_le_sum
      intro k _
      obtain ⟨ne,le,near,l,r⟩ := ord k
      have left := inward (k := k) hu hf mass (apart _) ne near 1 (by norm_num)
        (by linarith) (fun w h => l w (by linarith))
      have right := inward (k := k) hu hf mass (apart _) ne.symm
        (by rw [separation_symm]; exact near) (-1) (by norm_num)
        (by linarith) (fun w h => r w (by linarith))
      rw [one_mul,one_mul] at left
      rw [neg_one_mul,neg_sub,neg_one_mul] at right
      rw [show u/(3*F^2) = 2*(u/(6*F^2)) by ring,
        show 2*u*(p (hi k) k - p (lo k) k)/F^3 =
          2*(u*(p (hi k) k - p (lo k) k)/F^3) by ring]
      linarith only [left,right]
    _ = u/F^2 - 2*u*span lo hi p/F^3 := by
      simp only [span,Fin.sum_univ_three]
      ring
    _ = _ := by
      change u/F^2 - 2*u*F/F^3 = -(u/F^2)
      field_simp
      ring

private theorem decreasing {f g : ℝ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (df : ∀ s ∈ Icc 0 d, HasDerivAt f (g s) s)
    (hg : ∀ s ∈ Ioo 0 d, g s ≤ 0) : f d ≤ f 0 := by
  rcases hd.eq_or_lt with h|h
  · rw [h]
  obtain ⟨s,hs,e⟩ := exists_hasDerivAt_eq_slope f g h
    (fun t ht => (df t ht).continuousAt.continuousWithinAt)
    (fun t ht => df t (Ioo_subset_Icc_self ht))
  rw [sub_zero] at e
  exact sub_nonpos.mp (((eq_div_iff h.ne').mp e).symm.trans_le
    (mul_nonpos_of_nonpos_of_nonneg (hg s hs) h.le))

/-- On a prefix where the span is below twice its initial cap, its
second derivative is at most `-K`. This suffices to keep the cap
and limits the duration of a fixed order. -/
theorem duration {f v a : ℝ → ℝ} {A K d : ℝ} (hd : 0 ≤ d) (hk : 0 < K)
    (pos : ∀ s ∈ Icc 0 d, 0 < f s) (start : f 0 ≤ A) (slope : v 0 ≤ 0)
    (df : ∀ s ∈ Icc 0 d, HasDerivAt f (v s) s)
    (dv : ∀ s ∈ Icc 0 d, HasDerivAt v (a s) s)
    (bound : ∀ s ∈ Icc 0 d, f s ≤ 2*A → a s ≤ -K) :
    (∀ s ∈ Icc 0 d, f s ≤ A) ∧ K*d^2 < 2*A := by
  have hp := pos 0 ⟨le_rfl,hd⟩
  have fall (t) (ht : t ∈ Icc 0 d) (cap : ∀ s ∈ Ioo 0 t, f s ≤ 2*A) :
      f t + K*t^2/2 ≤ A := by
    have sub : Icc 0 t ⊆ Icc 0 d := Icc_subset_Icc le_rfl ht.2
    have vel (s) (hs : s ∈ Ioo 0 t) : v s + K*s ≤ 0 := by
      have vs : Icc 0 s ⊆ Icc 0 d := Icc_subset_Icc le_rfl (hs.2.le.trans ht.2)
      have e := decreasing (f := fun r => v r + K*r) (g := fun r => a r + K) hs.1.le
        (fun r hr => ((dv r (vs hr)).fun_add ((hasDerivAt_id' r).const_mul K)).congr_deriv
          (by ring)) (fun r hr => by
            have h : r ∈ Ioo 0 t := ⟨hr.1,hr.2.trans hs.2⟩
            linarith [bound r (vs (Ioo_subset_Icc_self hr)) (cap r h)])
      linarith
    have e := decreasing (f := fun s => f s + K*s^2/2) ht.1
      (fun s hs => ((df s (sub hs)).fun_add ((((hasDerivAt_id' s).pow 2).const_mul K).div_const
        2)).congr_deriv (by ring)) vel
    linarith
  have cap : ∀ s ∈ Icc 0 d, f s ≤ 2*A := by
    by_contra! bad
    obtain ⟨s,hs,up⟩ := bad
    have cont : ContinuousOn f (Icc 0 d) :=
      fun r hr => (df r hr).continuousAt.continuousWithinAt
    have compact : IsCompact {r ∈ Icc 0 d | 2*A ≤ f r} :=
      isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le continuousOn_const cont)
        fun _ h => h.1
    obtain ⟨t,⟨ht,high⟩,least⟩ := compact.exists_isLeast ⟨s,hs,up.le⟩
    have e := fall t ht (fun r hr => le_of_not_ge fun h =>
      hr.2.not_ge (least ⟨⟨hr.1.le,hr.2.le.trans ht.2⟩,h⟩))
    linarith [mul_nonneg hk.le (sq_nonneg t)]
  have all (t) (ht : t ∈ Icc 0 d) := fall t ht (fun r hr =>
    cap r ⟨hr.1.le,hr.2.le.trans ht.2⟩)
  exact ⟨fun s hs => by linarith [all s hs,mul_nonneg hk.le (sq_nonneg s)],
    by linarith [all d ⟨hd,le_rfl⟩,pos d ⟨hd,le_rfl⟩]⟩

theorem window {x v : Path 3} {d A : ℝ} (h : Solves m (Icc 0 d) x v)
    (hd : 0 ≤ d) (hu : 0 < u) (mass : ∀ w, u ≤ m w)
    (start : span lo hi (x 0) ≤ A) (slope : span lo hi (v 0) ≤ 0)
    (pos : ∀ s ∈ Icc 0 d, 0 < span lo hi (x s))
    (orders : ∀ s ∈ Icc 0 d, span lo hi (x s) ≤ 2*A → Ordered m u lo hi (x s)) :
    (∀ s ∈ Icc 0 d, span lo hi (x s) ≤ A) ∧ u*d^2 < 8*A^3 := by
  have ha := (pos 0 ⟨le_rfl,hd⟩).trans_le start
  have h₁ (s) (hs : s ∈ Icc 0 d) :
      HasDerivAt (fun t => span lo hi (x t)) (span lo hi (v s)) s :=
    HasDerivAt.fun_sum (A := fun k t => x t (hi k) k - x t (lo k) k)
      fun k _ => (h.velocity s hs (hi k) k).fun_sub (h.velocity s hs (lo k) k)
  have h₂ (s) (hs : s ∈ Icc 0 d) :
      HasDerivAt (fun t => span lo hi (v t)) (span lo hi (accel m (x s))) s :=
    HasDerivAt.fun_sum (A := fun k t => v t (hi k) k - v t (lo k) k)
      fun k _ => (h.gravity s hs (hi k) k).fun_sub (h.gravity s hs (lo k) k)
  have e := duration (K := u/(2*A)^2) hd (by positivity) pos start slope h₁ h₂
    (fun s hs le => (pull hu mass (h.apart s hs) (orders s hs le)).trans
      (neg_le_neg (div_le_div_of_nonneg_left hu.le (pow_pos (pos s hs) 2)
        (pow_le_pow_left₀ (pos s hs).le le _))))
  refine ⟨e.1,?_⟩
  have last := e.2
  rw [div_mul_eq_mul_div] at last
  linarith only [(div_lt_iff₀ (by positivity : 0 < (2*A)^2)).mp last]

/-- Each axis uses two extreme labels of the same group. They can
coincide in value but their labels are distinct. The distance test
is vacuous when the group is all three bodies. -/
theorem ranked {x v : Path 3} {d A : ℝ} (h : Solves m (Icc 0 d) x v)
    (hd : 0 ≤ d) (hu : 0 < u) (mass : ∀ w, u ≤ m w)
    (start : span lo hi (x 0) ≤ A) (slope : span lo hi (v 0) ≤ 0)
    (ne : ∀ k, lo k ≠ hi k)
    (box : ∀ s ∈ Icc 0 d, ∀ k l,
      |x s (hi k) l - x s (lo k) l| ≤ x s (hi l) l - x s (lo l) l)
    (far : ∀ s ∈ Icc 0 d, ∀ k w,
      (x s w k < x s (lo k) k → 72*m w*A^2 ≤ u*separation (x s (lo k)) (x s w)^2) ∧
      (x s (hi k) k < x s w k → 72*m w*A^2 ≤ u*separation (x s (hi k)) (x s w)^2)) :
    (∀ s ∈ Icc 0 d, span lo hi (x s) ≤ A) ∧ u*d^2 < 8*A^3 := by
  have near (s) (hs : s ∈ Icc 0 d) (k) :
      separation (x s (lo k)) (x s (hi k)) ≤ span lo hi (x s) := by
    let z := fun l => x s (hi k) l - x s (lo k) l
    calc
      _ ≤ ∑ l, |z l| := by
        apply (Real.sqrt_le_iff).mpr
        refine ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _,?_⟩
        change ∑ l, z l ^ 2 ≤ (∑ l, |z l|)^2
        rw [sq (∑ l, |z l|),Finset.sum_mul]
        apply Finset.sum_le_sum
        intro l hl
        rw [← sq_abs,sq]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
          (f := fun i => |z i|) (fun _ _ => abs_nonneg _) hl) (abs_nonneg _)
      _ ≤ _ := Finset.sum_le_sum fun l _ => box s hs k l
  have pos (s) (hs : s ∈ Icc 0 d) :=
    (h.apart s hs _ _ (ne 0)).trans_le (near s hs 0)
  apply window h hd hu mass start slope pos
  intro s hs cap k
  have sq := pow_le_pow_left₀ (pos s hs).le cap 2
  have cost (w) : 18*m w*span lo hi (x s)^2 ≤ 72*m w*A^2 := by
    linarith only [mul_le_mul_of_nonneg_left sq (h.positive w).le]
  exact ⟨ne k, sub_nonneg.mp ((abs_nonneg _).trans (box s hs k k)), near s hs k,
    fun w hw => (cost w).trans ((far s hs k w).1 hw),
    fun w hw => (cost w).trans ((far s hs k w).2 hw)⟩

end ThreeBody.OrderExchange

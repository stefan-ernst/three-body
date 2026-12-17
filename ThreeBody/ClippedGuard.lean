module
public import ThreeBody.ClippedClock
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A launch-only test. The same finite expression is evaluated at
independent, prescribed arguments; no state is passed between checks. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Spatial.Clip
open Escape.Power Set Filter Topology

structure Guard (a : Input) (c : Plan) (M : ℕ) (T : ℝ) : Prop where
  valid : c.Valid
  mass : ∑ i, a.m i ≤ c.H
  launch : LaunchBound a c.H
  start : ∀ i j, i ≠ j → 1/c.H < separation (a.p i) (a.p j) ∧ separation (a.p i) (a.p j) < c.H
  fine : c.rate ≤ 1/c.H
  mesh : 4*c.H^4 ≤ (M:ℝ)
  check : ∀ u < M, node M u ≤ T → ∀ i j, i ≠ j →
    let z := c.predict a (node M u) i j / U (node M u)
    3/c.H < z ∧ z+2/c.H < c.H

variable {a : Input} {c : Plan} {x v : Path 3} {T t H : ℝ} {M : ℕ}

theorem continuous_gap (q : ContinuousAt x t) (ht : 0 ≤ t) (i j : Body) :
    ContinuousAt (fun u => gap x u i j) t := by
  have u : ContinuousAt U t := du.continuousAt
  have p : ContinuousAt (normed x) t := (u.inv₀ (Escape.Power.up ht).ne').smul q
  have coord (l k : Body) := continuousAt_pi.mp (continuousAt_pi.mp p l) k
  exact (tendsto_finsetSum Finset.univ fun k _ =>
    ((coord j k).tendsto.sub (coord i k).tendsto).pow 2).sqrt

theorem Flight.continuous (s : Flight a x v T) (ht : t ∈ Icc 0 T) (i j : Body) :
    ContinuousAt (fun u => gap x u i j) t :=
  continuous_gap (continuousAt_pi.mpr fun m =>
    continuousAt_pi.mpr fun k => (s.sol.velocity t ht m k).continuousAt) ht.1 i j

namespace Guard

/-- Cost of these sufficient inequalities, not a lower bound on the
degree of a simplified expression or on prediction by other means. -/
theorem order_floor (g : Guard a c M T) (ht : 0 ≤ T) {h : ℕ} (hh : c.H = h) :
    17834 ≤ c.N ∧ (2:ℝ)^107004 < c.d := by
  have hp : 0 < c.H := by linarith [g.valid.large]
  have m : 0 < M := by
    exact_mod_cast (lt_of_lt_of_le (by positivity) g.mesh : (0:ℝ) < M)
  obtain ⟨lo,hi⟩ := g.check 0 m (by simpa [node] using ht) 0 1 (by decide)
  have gap : 5/c.H < c.H := by
    rw [show (5:ℝ) = 3+2 by norm_num,add_div]
    exact (add_lt_add_left lo _).trans hi
  have three : 3 ≤ c.H := by
    have two : 2 < c.H := by nlinarith [(div_lt_iff₀ hp).mp gap]
    rw [hh] at two ⊢
    exact_mod_cast (show 3 ≤ h from (by exact_mod_cast two : 2 < h))
  have N : 17834 ≤ c.N := by
    have b : (17834:ℝ) ≤ 2*(K c.H+1) := by
      calc
        _ = 2*(K 3+1) := by norm_num [K]
        _ ≤ _ := by unfold K; gcongr
    exact_mod_cast b.trans g.valid.big
  have one := g.valid.large
  have e := le_mul_of_one_le_left (by positivity : 0 ≤ (2:ℝ)^c.N) (one_le_pow₀ one (n:=3))
  have p : (2:ℝ)^c.N < width c.H c.N := by
    unfold width
    linarith [show 0 < (2:ℝ)^c.N by positivity]
  have q : (2:ℝ)^c.N ≤ 2^c.n := by
    have z := g.fine
    unfold Plan.rate at z
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at z
    have u : 1/c.H ≤ 1 := (div_le_one hp).mpr one
    linarith [mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ (2:ℝ)^c.n),
      show 0 < (2:ℝ)^c.N by positivity]
  refine ⟨N,lt_of_lt_of_le ?_ g.valid.fine.2⟩
  calc
    (2:ℝ)^107004 ≤ 2^(c.N*3*2) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ = ((2^c.N)^2*2^c.N)^2 := by rw [pow_mul,pow_mul,pow_succ _ 2]
    _ < (3*c.H^5*width c.H c.N^2*2^c.n)^2 := by
      have b : 1 ≤ 3*c.H^5 := by linarith [one_le_pow₀ one (n:=5)]
      have z : ((2:ℝ)^c.N)^2 < 3*c.H^5*width c.H c.N^2 :=
        (pow_lt_pow_left₀ p (by positivity) (by decide : (2:ℕ) ≠ 0)).trans_le
          (le_mul_of_one_le_left (sq_nonneg _) b)
      apply pow_lt_pow_left₀ _ (by positivity) (by decide)
      exact (mul_lt_mul_of_pos_right z (by positivity : 0 < (2:ℝ)^c.N)).trans_le
        (mul_le_mul_of_nonneg_left q (by positivity))

variable (g : Guard a c M T)
include g

theorem strict (f : Flight a x v t) (ht : t ∈ Icc 0 T) (b : Inside a x t c.H)
    (i j : Body) (ij : i ≠ j) :
    1/c.H < gap x t i j ∧ gap x t i j < c.H := by
  have hp : 0 < c.H := by linarith [g.valid.large]
  have mp : 0 < (M:ℝ) := lt_of_lt_of_le (by positivity) g.mesh
  obtain ⟨u,hu,r,z⟩ := previous (by exact_mod_cast mp : 0 < M) ht.1
  have h := (clock_node hu).1
  have a := f.variation b g.launch h r ⟨ht.1,le_rfl⟩ i j
  have d : |gap x t i j-gap x (node M u) i j| ≤ 1/c.H := by
    apply a.trans
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left z
      (by positivity : 0 ≤ c.H^3)) (by norm_num : (0:ℝ) ≤ 4)).trans
    have m := g.mesh
    field_simp
    linarith
  have e := (f.normal_error g.valid b ⟨h,r⟩ i j).trans g.fine
  obtain ⟨lo,hi⟩ := g.check u hu (r.trans ht.2) i j ij
  simp only [div_eq_mul_inv] at lo hi d e ⊢
  constructor <;> linarith [abs_le.mp d,abs_le.mp e]

/-- Only prefixes known to stay in band need obey Newton's equations. -/
theorem bootstrap (mass : ∀ i, 0 < a.m i) (pos : x 0 = a.p)
    (cont : ∀ t ∈ Icc 0 T, ∀ i j, ContinuousAt (fun u => gap x u i j) t)
    (prefixes : ∀ t ∈ Icc 0 T, Inside a x t c.H → Flight a x v t) :
    Inside a x T c.H := by
  let S := {u | ∀ i j, i ≠ j → 1/c.H ≤ gap x u i j ∧ gap x u i j ≤ c.H}
  have cl : IsClosed (S ∩ Icc 0 T) := by
    unfold S
    rw [ofPred_forall,iInter_inter]
    apply isClosed_iInter
    intro i
    rw [ofPred_forall,iInter_inter]
    apply isClosed_iInter
    intro j
    by_cases ij : i = j
    · simpa [ij] using (isClosed_Icc : IsClosed (Icc (0:ℝ) T))
    have cg : ContinuousOn (fun u => gap x u i j) (Icc 0 T) :=
      fun _ hu => (cont _ hu i j).continuousWithinAt
    have lo := isClosed_Icc.isClosed_le (continuousOn_const (c:=1/c.H)) cg
    have hi := isClosed_Icc.isClosed_le cg (continuousOn_const (c:=c.H))
    convert lo.inter hi using 1
    ext t
    simp [ij,and_assoc,and_left_comm,and_comm]
  have start : 0 ∈ S := by
    intro i j ij
    obtain ⟨lo,hi⟩ := g.start i j ij
    simpa [gap,normed,U,pos] using And.intro lo.le hi.le
  have step (t : ℝ) (ht : t ∈ Ico 0 T) (past : Icc 0 t ⊆ S) : S ∈ 𝓝[>] t := by
    have b : Inside a x t c.H := fun _ hu =>
      ⟨g.valid.large,mass,g.mass,past hu⟩
    have l : t ∈ Icc 0 T := Ico_subset_Icc_self ht
    apply mem_nhdsWithin_of_mem_nhds
    change ∀ᶠ u in 𝓝 t, ∀ i j, i ≠ j → 1/c.H ≤ gap x u i j ∧ gap x u i j ≤ c.H
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases ij : i = j
    · simp [ij]
    obtain ⟨lo,hi⟩ := g.strict (prefixes t l b) l b i j ij
    have q := (cont t l i j).tendsto
    exact ((q.eventually_const_lt lo).and (q.eventually_lt_const hi)).mono
      fun _ h _ => ⟨h.1.le,h.2.le⟩
  have all := cl.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset start step
  exact fun _ hu => ⟨g.valid.large,mass,g.mass,all hu⟩

variable (s : Flight a x v T)
include s

theorem sound : Inside a x T c.H :=
  g.bootstrap s.sol.positive s.pos (fun _ ht => s.continuous ht) (fun _ ht _ => s.restrict ht.2)

theorem query {q : Plan} (ok : q.Valid) (same : q.H = c.H)
    (ht : t ∈ Icc 0 T) (p : ℕ) (budget : 2*t*q.rate ≤ 1/2^p) (i j : Body) :
    2*|separation (x t i) (x t j)-q.predict a t i j| ≤ 1/2^p := by
  have b : Inside a x T q.H := same.symm ▸ g.sound s
  rw [mul_assoc] at budget
  exact (mul_le_mul_of_nonneg_left (s.truncation ok b ht i j) (by norm_num)).trans budget

end Guard
end ThreeBody.Spatial.Clip

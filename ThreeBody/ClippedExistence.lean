module
public import ThreeBody.ClippedComplete
import ThreeBody.BoundedFlow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A globally bounded auxiliary field supplies ordinary derivatives,
including at the launch and the requested endpoint. The speed cutoff
is inactive by integration. The distance floor is inactive by the guard. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Spatial.Clip
open Escape.Power Set

namespace Auxiliary
abbrev Phase := Triple × Triple

def limit (a : Input) (H : ℝ) := ‖a.v‖ + H^3
def speed (L : ℝ) (v : Triple) : Triple :=
  fun i k => min L (max (-L) (v i k))
def radii (H t : ℝ) (p : Triple) : Triple :=
  fun i j => max (max 1 (U t) / H) (separation (p i) (p j))
def field (a : Input) (H t : ℝ) (z : Phase) : Phase :=
  (speed (limit a H) z.2, forceAt a z.1 (radii H t z.1))

variable {a : Input} {H t T : ℝ} {x v : Path 3} {c : Plan} {M : ℕ}

private theorem speed_lip (L : ℝ) : LipschitzWith 1 (speed L) := by
  have ev (i k : Body) : LipschitzWith 1 (fun v : Triple => v i k) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    simp only [NNReal.coe_one,one_mul]
    exact (dist_le_pi_dist _ _ k).trans (dist_le_pi_dist v w i)
  apply LipschitzWith.of_dist_le_mul
  intro v w
  refine (dist_pi_le_iff (by positivity)).mpr fun i =>
    (dist_pi_le_iff (by positivity)).mpr fun k => ?_
  exact (((ev i k).const_max (-L)).const_min L).dist_le_mul v w

private theorem radii_lip (h : 1 ≤ H) :
    LipschitzWith 5 (fun z : ℝ × Phase => radii H z.1 z.2.1) := by
  have hp : 0 < H := by linarith
  have clock : LipschitzWith 5 (fun z : ℝ × Phase => max 1 (U z.1)/H) := by
    have l : LipschitzWith 5 (fun z : ℝ × Phase => U z.1) := by
      apply LipschitzWith.of_dist_le_mul
      intro z w
      rw [Real.dist_eq, U, U, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
        abs_of_pos (by norm_num : (0:ℝ) < 5), ← Real.dist_eq, NNReal.coe_ofNat, Prod.dist_eq]
      gcongr
      exact le_max_left _ _
    apply LipschitzWith.of_dist_le_mul
    intro z w
    rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos hp]
    exact (div_le_self (abs_nonneg _) h).trans (by
      rw [← Real.dist_eq]; exact (l.const_max 1).dist_le_mul z w)
  have edge (i j : Body) : LipschitzWith 5
      (fun z : ℝ × Phase => separation (z.2.1 i) (z.2.1 j)) := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    rw [Real.dist_eq,NNReal.coe_ofNat]
    apply (change_bound _ _ _ _ (dist_nonneg (x:=z) (y:=w)) ?_).trans
    · linarith [dist_nonneg (x:=z) (y:=w)]
    intro l k
    rw [← Real.dist_eq,Prod.dist_eq,Prod.dist_eq]
    exact (dist_le_pi_dist _ _ k).trans ((dist_le_pi_dist _ _ l).trans
      ((le_max_left _ _).trans (le_max_right _ _)))
  apply LipschitzWith.of_dist_le_mul
  intro z w
  refine (dist_pi_le_iff (by positivity)).mpr fun i =>
    (dist_pi_le_iff (by positivity)).mpr fun j => ?_
  simpa only [max_self,radii] using (clock.max (edge i j)).dist_le_mul z w

private theorem regular (a : Input) (h : 1 ≤ H) :
    LocallyLipschitz (Function.uncurry (field a H)) := by
  have hp : 0 < H := by linarith
  let args := fun z : ℝ × Phase => (z.2.1,radii H z.1 z.2.1)
  let raw := fun z : Phase => forceAt a z.1 z.2
  have data : LocallyLipschitz args :=
    ((LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).prodMk (radii_lip h)).locallyLipschitz
  have smooth (z : ℝ × Phase) : ContDiffAt ℝ 1 raw (args z) := by
    refine contDiffAt_pi' fun i => contDiffAt_pi' fun k => ?_
    unfold raw forceAt
    apply ContDiffAt.sum
    intro j _
    by_cases ij : i = j
    · simp only [ite_eq_left ij]; exact contDiffAt_const
    simp only [ite_eq_right ij]
    have p : 0 < (args z).2 i j := lt_of_lt_of_le
      (div_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hp) (le_max_left _ _)
    apply ContDiffAt.fun_div (g:=fun w : Phase => w.2 i j ^ 3)
      _ _ (pow_ne_zero 3 p.ne') <;> fun_prop
  have force : LocallyLipschitz (raw ∘ args) := by
    intro z
    obtain ⟨K,s,hs,hk⟩ := (smooth z).exists_lipschitzOnWith
    obtain ⟨L,r,hr,hl⟩ := data z
    exact ⟨K*L,r ∩ args ⁻¹' s,Filter.inter_mem hr (data.continuous.continuousAt hs),
      hk.comp (hl.mono inter_subset_left) (fun _ u => u.2)⟩
  exact ((speed_lip (limit a H)).comp (LipschitzWith.prod_snd.comp
    LipschitzWith.prod_snd)).locallyLipschitz.prodMk force

structure Bounds (a : Input) (H : ℝ) : Prop where
  large : 1 ≤ H
  positive : ∀ i, 0 < a.m i
  mass : ∑ i, a.m i ≤ H

namespace Bounds
variable (b : Bounds a H)
include b

theorem force (t : ℝ) (p : Triple) (i k : Body) :
    |forceAt a p (radii H t p) i k| ≤ H^3 / (max 1 (U t))^2 :=
  force_size b.positive b.mass (by linarith [b.large])
    (zero_lt_one.trans_le (le_max_left _ _)) (fun _ _ _ => le_max_left _ _)
    (fun _ _ _ => le_max_right _ _) i k

private theorem bounded (t : ℝ) (z : Phase) : ‖field a H t z‖ ≤ limit a H := by
  have hp : 0 < H := by linarith [b.large]
  have L : 0 ≤ limit a H := by unfold limit; positivity
  rw [Prod.norm_def]
  apply max_le <;> refine (pi_norm_le_iff_of_nonneg L).mpr fun i =>
    (pi_norm_le_iff_of_nonneg L).mpr fun k => ?_ <;> rw [Real.norm_eq_abs]
  · exact abs_le.mpr ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩
  · exact (b.force t z.1 i k).trans ((div_le_self (by positivity)
      (one_le_pow₀ (le_max_left _ _))).trans (le_add_of_nonneg_left (norm_nonneg _)))

/-- The same auxiliary path can be used for every horizon. -/
theorem flow : ∃ x v : Path 3, x 0 = a.p ∧ v 0 = a.v ∧
    (∀ t ≥ 0, ContinuousAt x t) ∧ ∀ T, Inside a x T H → Flight a x v T := by
  have hp : 0 < H := by linarith [b.large]
  obtain ⟨z,start,dz⟩ := bounded_flow (regular a b.large)
    ⟨limit a H,by unfold limit; positivity⟩ b.bounded (a.p,a.v)
  let x := fun t => (z t).1
  let v := fun t => (z t).2
  have pos : x 0 = a.p := congrArg Prod.fst start
  have init : v 0 = a.v := congrArg Prod.snd start
  have dx (t : ℝ) : HasDerivAt x (speed (limit a H) (v t)) t :=
    (ContinuousLinearMap.fst ℝ Triple Triple).hasFDerivAt.comp_hasDerivAt t (dz t)
  have dv (t : ℝ) : HasDerivAt v (forceAt a (x t) (radii H t (x t))) t :=
    (ContinuousLinearMap.snd ℝ Triple Triple).hasFDerivAt.comp_hasDerivAt t (dz t)
  have free (t : ℝ) (ht : 0 ≤ t) : speed (limit a H) (v t) = v t := by
    funext i k
    have e := grow
      (fun s _ => (hasDerivAt_pi.mp (hasDerivAt_pi.mp (dv s) i) k).sub_const (a.v i k))
      (fun s hs => ((hasDerivAt_id' s).fun_div du (Escape.Power.up hs).ne').const_mul (H^3))
      (by simp [init]) (by simp) (by
        intro s hs
        have w := b.force s (x s) i k
        rw [max_eq_right (show 1 ≤ U s by unfold U; linarith [hs.1])] at w
        apply w.trans_eq
        unfold U; ring) ht
    have r : t/U t ≤ 1 := (div_le_one (Escape.Power.up ht)).mpr (by unfold U; linarith)
    have u : |a.v i k| ≤ ‖a.v‖ := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _)
    have m : |v t i k| ≤ limit a H := by
      unfold limit
      linarith [abs_sub_abs_le_abs_sub (v t i k) (a.v i k),
        mul_le_of_le_one_right (by positivity : 0 ≤ H^3) r]
    rw [speed,max_eq_right (abs_le.mp m).1,min_eq_right (abs_le.mp m).2]
  refine ⟨x,v,pos,init,fun t _ => (dx t).continuousAt,fun T band =>
    ⟨⟨b.positive,?_,?_,?_⟩,pos,init⟩⟩
  · intro t ht i j ij
    have p := (one_div_pos.mpr hp).trans_le ((band t ht).edges i j ij).1
    rw [normed,scaled _ (Escape.Power.up ht.1)] at p
    simpa using (lt_div_iff₀ (Escape.Power.up ht.1)).mp p
  · intro t ht i k
    have d := dx t
    rw [free t ht.1] at d
    exact hasDerivAt_pi.mp (hasDerivAt_pi.mp d i) k
  · intro t ht i k
    apply (hasDerivAt_pi.mp (hasDerivAt_pi.mp (dv t) i) k).congr_deriv
    unfold forceAt accel
    apply Finset.sum_congr rfl
    intro j _
    split
    · rfl
    rename_i ij
    have l := ((band t ht).edges i j ij).1
    rw [normed,scaled _ (Escape.Power.up ht.1),le_div_iff₀ (Escape.Power.up ht.1),
      one_div,inv_mul_eq_div] at l
    rw [radii,max_eq_right (show 1 ≤ U t by unfold U; linarith [ht.1]),max_eq_right l]

end Bounds
end Auxiliary

variable {a : Input} {c : Plan} {M : ℕ} {T : ℝ}

theorem Guard.exists_flight (g : Guard a c M T) (mass : ∀ i, 0 < a.m i) :
    ∃ x v, Flight a x v T := by
  have b : Auxiliary.Bounds a c.H := ⟨g.valid.large,mass,g.mass⟩
  obtain ⟨x,v,hx,_,cont,prefixes⟩ := b.flow
  exact ⟨x,v,prefixes T (g.bootstrap mass hx (fun t ht => continuous_gap (cont t ht.1) ht.1)
    (fun t _ => prefixes t))⟩

theorem AllGuard.exists_global (g : AllGuard a c M) (mass : ∀ i, 0 < a.m i) :
    ∃ x v, Solves a.m (Ici 0) x v ∧ x 0 = a.p ∧ v 0 = a.v ∧ Hyperbolic x := by
  have b : Auxiliary.Bounds a c.H := ⟨(g.atTime 0).valid.large,mass,(g.atTime 0).mass⟩
  obtain ⟨x,v,hx,hv,cont,prefixes⟩ := b.flow
  have f (t : ℝ) := prefixes t ((g.atTime t).bootstrap mass hx
    (fun s hs => continuous_gap (cont s hs.1) hs.1) (fun s _ => prefixes s))
  have s : Solves a.m (Ici 0) x v :=
    ⟨mass,fun t ht => (f t).sol.apart t ⟨ht,le_rfl⟩,
      fun t ht => (f t).sol.velocity t ⟨ht,le_rfl⟩,fun t ht => (f t).sol.gravity t ⟨ht,le_rfl⟩⟩
  exact ⟨x,v,s,hx,hv,g.hyperbolic s hx hv⟩

variable {x v y u : Path 3} {t : ℝ}

/-- An arbitrary precision refinement of a guard controls both halves
of the state, with a common budget. -/
theorem Guard.phase_bound (g : Guard a c M T) (f : Flight a x v T)
    {q : Plan} (ok : q.Valid) (same : q.H = c.H) (ht : t ∈ Icc 0 T) (i k : Body) :
    2*|x t i k-q.formula a t i k| ≤ (T+1)*q.rate ∧
    2*|v t i k-vel a q.w q.n t i k| ≤ (T+1)*q.rate := by
  have b : Inside a x T q.H := same.symm ▸ g.sound f
  have hp : 0 < q.H := by linarith [ok.large]
  have z : 0 ≤ q.H^3*2^q.N/2^q.n := by positivity
  rw [q.exact a ht.1, Plan.rate]
  have r := f.position_error b ok.big ok.fine ht i k
  have s := (f.velocity_error b ok.big ok.fine q.n le_rfl ht i k).trans
    (mul_le_mul_of_nonneg_left (weight q.N ht.1).2 (by positivity))
  rw [div_mul_eq_mul_div] at s
  unfold Plan.w
  constructor <;> linarith [mul_le_mul_of_nonneg_right ht.2 z,mul_nonneg ht.1 z]

/-- Uniqueness includes velocity and orientation, not only distances. -/
theorem Flight.unique (f : Flight a x v T) (s : Flight a y u T) (ht : t ∈ Icc 0 T) :
    x t = y t ∧ v t = u t := by
  have h := ht.1.trans ht.2
  obtain ⟨_,c,M,_,_,g,_⟩ := f.complete h 0
  have close (i k : Body) (ε : ℝ) (he : 0 < ε) :
      |x t i k-y t i k| ≤ ε ∧ |v t i k-u t i k| ≤ ε := by
    obtain ⟨q,same,ok,r⟩ := Plan.refine_order g.valid.large
      (by positivity : 0 < ε/(T+1))
    rw [le_div_iff₀ (by positivity), mul_comm] at r
    obtain ⟨xf,vf⟩ := g.phase_bound f ok same ht i k
    obtain ⟨ys,us⟩ := g.phase_bound s ok same ht i k
    rw [abs_sub_comm] at ys us
    constructor
    · linarith [abs_sub_le (x t i k) (q.formula a t i k) (y t i k)]
    · linarith [abs_sub_le (v t i k) (vel a q.w q.n t i k) (u t i k)]
  constructor <;> funext i k <;> apply eq_of_abs_sub_le_all
  · exact fun ε he => (close i k ε he).1
  · exact fun ε he => (close i k ε he).2

theorem ordinary_iff (mass : ∀ i, 0 < a.m i) (ht : 0 ≤ T) (p : ℕ) :
    (∃ x v, Flight a x v T) ↔
    ∃ (h : ℕ) (c : Plan) (M : ℕ), c.H = h ∧ Ready a c.H ∧ Guard a c M T ∧
      2*T*c.rate ≤ 1/2^p := by
  constructor
  · rintro ⟨_,_,f⟩
    exact f.complete ht p
  · rintro ⟨_,_,_,_,_,g,_⟩
    exact g.exists_flight mass

theorem escape_iff (mass : ∀ i, 0 < a.m i) :
    (∃ x v, Solves a.m (Ici 0) x v ∧ x 0 = a.p ∧ v 0 = a.v ∧ Hyperbolic x) ↔
    ∃ (h : ℕ) (c : Plan) (M : ℕ), c.H = h ∧ Ready a c.H ∧ AllGuard a c M := by
  constructor
  · rintro ⟨_,_,s,hx,hv,hyp⟩
    exact hyp.complete s hx hv
  · rintro ⟨_,_,_,_,_,g⟩
    exact g.exists_global mass

end ThreeBody.Spatial.Clip

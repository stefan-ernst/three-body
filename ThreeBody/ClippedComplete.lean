module
public import ThreeBody.ClippedGuard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Completeness of the finite tests under an ordinary-solution promise.
On a compact collision-free arc some integer scale always works.
For complete hyperbolic escape one finite guard works for every horizon. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Spatial.Clip
open Escape.Power Escape.Coupling Set Filter Topology

variable {a : Input} {x v : Path 3} {T t H : ℝ} {c : Plan} {M : ℕ}

def Room (H y : ℝ) := 5/H ≤ y ∧ y+4/H ≤ H

private theorem space {l u : ℝ} (p : 0 < l) :
    ∀ᶠ h : ℕ in atTop, ∀ y ∈ Icc l u, Room h y := by
  have top : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [((tendsto_const_nhds (x:=(5:ℝ))).div_atTop top).eventually_lt_const p,
    ((tendsto_const_nhds (x:=(4:ℝ))).div_atTop top).eventually_lt_const zero_lt_one,
    top.eventually_ge_atTop (u+1)] with h a b c
  intro y hy
  exact ⟨a.le.trans hy.1,by linarith [hy.2]⟩

def Ready (a : Input) (H : ℝ) :=
  1 ≤ H ∧ (∑ i, a.m i) < H ∧ ∀ i k, |a.v i k-5*a.p i k| < H

theorem ready (a : Input) : ∀ᶠ h : ℕ in atTop, Ready a h := by
  have top : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact (top.eventually_ge_atTop 1).and ((top.eventually_gt_atTop _).and
    (eventually_all.mpr fun _ => eventually_all.mpr fun _ => top.eventually_gt_atTop _))

theorem Flight.room (s : Flight a x v T) (ht : 0 ≤ T) :
    ∀ᶠ h : ℕ in atTop, ∀ i j, i ≠ j → ∀ t ∈ Icc 0 T, Room h (gap x t i j) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases ij : i = j
  · simp [ij]
  have g : ContinuousOn (fun t => gap x t i j) (Icc 0 T) :=
    fun _ hu => (s.continuous hu i j).continuousWithinAt
  obtain ⟨l,hl,minimal⟩ := isCompact_Icc.exists_isMinOn ⟨0,le_rfl,ht⟩ g
  obtain ⟨u,_,maximal⟩ := isCompact_Icc.exists_isMaxOn ⟨0,le_rfl,ht⟩ g
  have p : 0 < gap x l i j := by
    rw [gap,normed,scaled _ (Escape.Power.up hl.1)]
    exact div_pos (s.sol.apart l hl i j ij) (Escape.Power.up hl.1)
  exact (space (u:=gap x u i j) p).mono fun _ r _ _ hs => r _ ⟨minimal hs,maximal hs⟩

theorem Flight.accept (s : Flight a x v T) (ht : 0 ≤ T)
    (r : Ready a c.H) (ok : c.Valid) (fine : c.rate ≤ 1/c.H) (mesh : 4*c.H^4 ≤ (M:ℝ))
    (room : ∀ i j, i ≠ j → ∀ t ∈ Icc 0 T, Room c.H (gap x t i j)) : Guard a c M T := by
  have hp : 0 < c.H := by linarith [r.1]
  have p := one_div_pos.mpr hp
  have bounds (u : ℝ) (hu : u ∈ Icc 0 T) (i j : Body) (ij : i ≠ j) :
      1/c.H < gap x u i j ∧ gap x u i j < c.H := by
    obtain ⟨lo,hi⟩ := room i j ij u hu
    simp only [div_eq_mul_inv] at lo hi p ⊢
    constructor <;> linarith
  have b : Inside a x T c.H := by
    intro u hu
    refine ⟨r.1,s.sol.positive,r.2.1.le,fun i j ij => ?_⟩
    obtain ⟨lo,hi⟩ := bounds u hu i j ij
    exact ⟨lo.le,hi.le⟩
  refine ⟨ok,r.2.1.le,fun i k => (r.2.2 i k).le,?_,fine,mesh,?_⟩
  · intro i j ij
    simpa [gap,normed,U,s.pos] using bounds 0 ⟨le_rfl,ht⟩ i j ij
  intro u hu h i j ij
  have m : node M u ∈ Icc 0 T := ⟨(clock_node hu).1,h⟩
  have e := abs_le.mp ((s.normal_error ok b m i j).trans fine)
  obtain ⟨lo,hi⟩ := room i j ij _ m
  simp only [div_eq_mul_inv] at lo hi p e ⊢
  constructor <;> linarith

/-- The unknown orbit is used to prove termination, not to define any
predicate in the search. The output plan itself meets the query budget. -/
theorem Flight.complete_state (s : Flight a x v T) (ht : 0 ≤ T) (p : ℕ) :
    ∃ (h : ℕ) (c : Plan) (M : ℕ), c.H = h ∧ Ready a c.H ∧ Guard a c M T ∧
      (2*T+1)*c.rate ≤ 1/2^p := by
  obtain ⟨h,r,b⟩ := ((ready a).and (s.room ht)).exists
  have hp : 0 < (h:ℝ) := by linarith [r.1]
  obtain ⟨c,hc,ok,e⟩ := Plan.refine_order r.1
    (by positivity : 0 < min (1/(h:ℝ)) ((1/2^p)/(2*T+1)))
  obtain ⟨f,z⟩ := le_min_iff.mp e
  obtain ⟨M,m⟩ := exists_nat_gt (4*c.H^4)
  refine ⟨h,c,M,hc,hc.symm ▸ r,s.accept ht (hc.symm ▸ r) ok (by rwa [hc]) m.le (hc.symm ▸ b),?_⟩
  rwa [le_div_iff₀ (by positivity),mul_comm] at z

theorem Flight.complete (s : Flight a x v T) (ht : 0 ≤ T) (p : ℕ) :
    ∃ (h : ℕ) (c : Plan) (M : ℕ), c.H = h ∧ Ready a c.H ∧ Guard a c M T ∧
      2*T*c.rate ≤ 1/2^p := by
  obtain ⟨h,c,M,hc,r,g,z⟩ := s.complete_state ht p
  refine ⟨h,c,M,hc,r,g,?_⟩
  have cp : 0 ≤ c.rate := by unfold Plan.rate; rw [hc]; positivity
  linarith

def Hyperbolic (x : Path 3) :=
  ∀ i j, i ≠ j → ∃ l : ℝ, 0 < l ∧
    Tendsto (fun t => separation (x t i) (x t j)/t) atTop (𝓝 l)

theorem Hyperbolic.tail (hyp : Hyperbolic x) :
    ∃ T ≥ (0:ℝ), ∀ᶠ h : ℕ in atTop, ∀ i j, i ≠ j → ∀ t ≥ T, Room h (gap x t i j) := by
  have one (i j : Body) : ∀ᶠ T : ℝ in atTop, ∀ᶠ h : ℕ in atTop,
      i ≠ j → ∀ t ≥ T, Room h (gap x t i j) := by
    by_cases ij : i = j
    · simp [ij]
    obtain ⟨l,p,d⟩ := hyp i j ij
    have z : Tendsto (fun t => gap x t i j) atTop (𝓝 (l/5)) := by
      have u : Tendsto (fun t : ℝ => 1/t+5) atTop (𝓝 5) := by
        simpa using ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop tendsto_id).add_const 5
      apply (d.div u (by norm_num)).congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      rw [gap,normed,scaled _ (Escape.Power.up ht.le)]
      change (_/t)/(1/t+5) = _
      unfold U
      field_simp
    obtain ⟨T,b⟩ := eventually_atTop.mp
      ((z.eventually_const_lt (by linarith : l/10 < l/5)).and
        (z.eventually_lt_const (by linarith : l/5 < l)))
    exact (eventually_ge_atTop T).mono fun _ ht =>
      (space (u:=l) (by positivity : 0 < l/10)).mono fun _ r _ _ hu =>
        r _ ⟨(b _ (ht.trans hu)).1.le,(b _ (ht.trans hu)).2.le⟩
  obtain ⟨T,ht,b⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (eventually_all.mpr fun i => eventually_all.mpr fun j => one i j)).exists
  exact ⟨T,ht,eventually_all.mpr fun i => eventually_all.mpr fun j => b i j⟩

/-- A finite launch test covering arbitrarily long transients. -/
def AllGuard (a : Input) (c : Plan) (M : ℕ) :=
  Guard a c M (∑ u ∈ Finset.range M, node M u)

theorem AllGuard.atTime (g : AllGuard a c M) (T : ℝ) : Guard a c M T := by
  unfold AllGuard at g
  refine ⟨g.valid,g.mass,g.launch,g.start,g.fine,g.mesh,fun u hu _ => g.check u hu ?_⟩
  exact Finset.single_le_sum (f:=node M) (fun i hi => (clock_node (Finset.mem_range.mp hi)).1)
    (Finset.mem_range.mpr hu)

theorem arc (s : Solves a.m ray x v) (hx : x 0 = a.p) (hv : v 0 = a.v) (T : ℝ) :
    Flight a x v T :=
  ⟨⟨s.positive,fun u hu => s.apart u hu.1,fun u hu => s.velocity u hu.1,
    fun u hu => s.gravity u hu.1⟩,hx,hv⟩

theorem Hyperbolic.complete (hyp : Hyperbolic x) (s : Solves a.m ray x v)
    (hx : x 0 = a.p) (hv : v 0 = a.v) :
    ∃ (h : ℕ) (c : Plan) (M : ℕ), c.H = h ∧ Ready a c.H ∧ AllGuard a c M := by
  have f := arc s hx hv
  obtain ⟨T,ht,tail⟩ := hyp.tail
  obtain ⟨h,r,b,z⟩ := ((ready a).and (((f T).room ht).and tail)).exists
  have hp : 0 < (h:ℝ) := by linarith [r.1]
  obtain ⟨c,hc,ok,e⟩ := Plan.refine_order r.1 (one_div_pos.mpr hp)
  obtain ⟨M,m⟩ := exists_nat_gt (4*c.H^4)
  refine ⟨h,c,M,hc,hc.symm ▸ r,(f _).accept ?_ (hc.symm ▸ r) ok (by rwa [hc]) m.le ?_⟩
  · exact Finset.sum_nonneg fun i hi => (clock_node (Finset.mem_range.mp hi)).1
  intro i j ij t hu
  rw [hc]
  rcases le_total t T with l|l
  · exact b i j ij t ⟨hu.1,l⟩
  · exact z i j ij t l

theorem AllGuard.hyperbolic (g : AllGuard a c M) (s : Solves a.m ray x v)
    (hx : x 0 = a.p) (hv : v 0 = a.v) : Hyperbolic x := by
  intro i j ij
  have hp : 0 < c.H := by linarith [(g.atTime 0).valid.large]
  have f := arc s hx hv
  have b (t : ℝ) := (g.atTime t).sound (f t)
  have top : Tendsto U atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [eventually_ge_atTop a,eventually_ge_atTop (0:ℝ)] with u hu hz
    unfold U; linarith
  have vanish : Tendsto (fun t => 4*(c.H^3*(Real.sqrt (U t))⁻¹)) atTop (𝓝 0) := by
    simpa using (((Real.tendsto_sqrt_atTop.comp top).inv_tendsto_atTop).const_mul
      (c.H^3)).const_mul 4
  have seq : CauchySeq (fun t => gap x t i j) := by
    rw [Metric.cauchySeq_iff']
    intro ε he
    obtain ⟨r,hr,z⟩ := ((eventually_ge_atTop (0:ℝ)).and
      (vanish.eventually_lt_const he)).exists
    refine ⟨r,fun t h => ?_⟩
    rw [Real.dist_eq]
    apply ((f t).variation (b t) (g.atTime t).launch hr h ⟨hr.trans h,le_rfl⟩ i j).trans_lt
    apply lt_of_le_of_lt _ z
    have u := Escape.Power.up (hr.trans h)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold clock
    linarith [show 0 ≤ (Real.sqrt (U t))⁻¹ by positivity]
  obtain ⟨l,lim⟩ := cauchySeq_tendsto_of_complete seq
  have floor : 1/c.H ≤ l := ge_of_tendsto lim
    ((eventually_ge_atTop (0:ℝ)).mono fun t ht => ((b t t ⟨ht,le_rfl⟩).edges i j ij).1)
  have lp := (one_div_pos.mpr hp).trans_le floor
  have u : Tendsto (fun t : ℝ => 1/t+5) atTop (𝓝 5) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop tendsto_id).add_const 5
  refine ⟨l*5,by positivity,(lim.mul u).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [gap,normed,scaled _ (Escape.Power.up ht.le)]
  unfold U
  field_simp

/-- Relative to global ordinary motion, one finite test characterizes
strictly positive limiting pair speeds. No limit is an input. -/
theorem hyperbolic_iff (s : Solves a.m ray x v) (hx : x 0 = a.p) (hv : v 0 = a.v) :
    Hyperbolic x ↔ ∃ (h : ℕ) (c : Plan) (M : ℕ), c.H = h ∧ Ready a c.H ∧ AllGuard a c M := by
  refine ⟨fun hyp => hyp.complete s hx hv,?_⟩
  rintro ⟨_,_,_,_,_,g⟩
  exact g.hyperbolic s hx hv

theorem AllGuard.forecast (g : AllGuard a c M) (p k : ℕ) :
    ∃ q : Plan, q.H = c.H ∧ q.Valid ∧ 2*2^k*q.rate ≤ 1/2^p ∧
      ∀ (x v : Path 3) (t : ℝ), 0 ≤ t → t ≤ 2^k → Flight a x v t →
        ∀ i j, 2*|separation (x t i) (x t j)-q.predict a t i j| ≤ 1/2^p := by
  obtain ⟨q,hq,ok,e⟩ := Plan.refine_order (g.atTime 0).valid.large
    (by positivity : 0 < (1/2^p)/(2*2^k:ℝ))
  rw [le_div_iff₀ (by positivity),mul_comm] at e
  refine ⟨q,hq,ok,e,fun x v t ht bound f => (g.atTime t).query f ok hq ⟨ht,le_rfl⟩ p ?_⟩
  have hp : 0 < q.H := by linarith [ok.large]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound (by norm_num))
    (by unfold Plan.rate; positivity)).trans e

end ThreeBody.Spatial.Clip

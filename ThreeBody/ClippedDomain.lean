module
public import ThreeBody.ClippedState
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-! The maximal ordinary interval. A test only inspects finitely many
nodes, so its separation guarantee extends a little past its horizon.
Agreement on overlaps then glues the certified arcs, including at zero. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Spatial.Clip
open Set Filter Topology

variable {a : Input} {T t : ℝ} {x v : Path 3}

def domain (a : Input) := {t : ℝ | ∃ x v, Arc a x v t}

theorem mem_domain (mass : ∀ i, 0 < a.m i) (T : ℝ) (p : ℕ) :
    T ∈ domain a ↔ ∃ b : Ticket, b.Accept a T p :=
  (Ticket.accepts_iff mass T p).symm

theorem zero_mem_domain (mass : ∀ i, 0 < a.m i)
    (apart : ∀ i j, i ≠ j → 0 < separation (a.p i) (a.p j)) : 0 ∈ domain a := by
  let x : Path 3 := fun t i k => a.p i k + t * a.v i k
  let v : Path 3 := fun t i k => a.v i k + t * accel a.m a.p i k
  have hx : x 0 = a.p := by funext i k; simp [x]
  have hv : v 0 = a.v := by funext i k; simp [v]
  refine ⟨x,v,⟨mass,?_,?_,?_⟩,hx,hv⟩ <;> intro t ht <;>
    obtain rfl : t = 0 := by simpa using ht
  · rwa [hx]
  · intro i k
    rw [hv]
    simpa [x] using (((hasDerivAt_id' (0:ℝ)).mul_const (a.v i k)).const_add (a.p i k))
  · intro i k
    rw [hx]
    simpa [v] using
      (((hasDerivAt_id' (0:ℝ)).mul_const (accel a.m a.p i k)).const_add (a.v i k))

theorem prefix_mem (ht : T ∈ domain a) : uIcc 0 T ⊆ domain a := by
  obtain ⟨x,v,f⟩ := ht
  exact fun _ h => ⟨x,v,f.restrict h⟩

theorem interval (a : Input) : OrdConnected (domain a) :=
  ordConnected_of_uIcc_subset_left (x:=0) fun _ => prefix_mem

/-- Extending the guard need not preserve a tight precision budget. -/
theorem Guard.beyond {c : Plan} {M : ℕ} (g : Guard a c M T) :
    ∃ S > T, Guard a c M S := by
  have h : ∀ᶠ S in 𝓝 T, ∀ j : Fin M, node M j ≤ S → node M j ≤ T := by
    refine eventually_all.mpr fun j => ?_
    rcases le_or_gt (node M j) T with hj|hj
    · exact Eventually.of_forall fun _ _ => hj
    exact (gt_mem_nhds hj : ∀ᶠ S in 𝓝 T, S < node M j).mono fun _ hs h => (hs.not_ge h).elim
  obtain ⟨S,hs,r⟩ := h.exists_gt
  exact ⟨S,hs,g.valid,g.mass,g.launch,g.start,g.fine,g.mesh,
    fun j hj hj' => g.check j hj (r ⟨j,hj⟩ hj')⟩

private theorem extend_right (ht : t ∈ domain a) (h : 0 ≤ t) :
    ∃ r > t, r ∈ domain a := by
  obtain ⟨x,v,f⟩ := ht
  obtain ⟨_,_,_,_,_,g,_⟩ := ((arc_iff h).mp f).complete h 0
  obtain ⟨r,hr,gr⟩ := g.beyond
  obtain ⟨y,u,s⟩ := gr.exists_flight f.sol.positive
  exact ⟨r,hr,y,u,(arc_iff (h.trans hr.le)).mpr s⟩

private theorem extend_left (ht : t ∈ domain a) (h : t ≤ 0) :
    ∃ l < t, l ∈ domain a := by
  obtain ⟨x,v,f⟩ := ht
  obtain ⟨r,hr,y,u,s⟩ := extend_right (a:=flip a) ⟨_,_,f.reverse⟩ (neg_nonneg.mpr h)
  exact ⟨-r,by linarith,_,_,by simpa [flip] using s.reverse⟩

private theorem sides (ht : t ∈ domain a) :
    (∃ l < t, ∃ T ∈ domain a, Icc l t ⊆ uIcc 0 T) ∧
    (∃ r > t, ∃ T ∈ domain a, Icc t r ⊆ uIcc 0 T) := by
  constructor
  · rcases lt_or_ge 0 t with h|h
    · exact ⟨0,h,t,ht,Icc_subset_uIcc⟩
    obtain ⟨l,hl,e⟩ := extend_left ht h
    exact ⟨l,hl,l,e,fun _ hu => mem_uIcc_of_ge hu.1 (hu.2.trans h)⟩
  rcases lt_or_ge t 0 with h|h
  · exact ⟨0,h,t,ht,fun _ hu => mem_uIcc_of_ge hu.1 hu.2⟩
  obtain ⟨r,hr,e⟩ := extend_right ht h
  exact ⟨r,hr,r,e,fun _ hu => mem_uIcc_of_le (h.trans hu.1) hu.2⟩

theorem open_domain (a : Input) : IsOpen (domain a) := by
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  obtain ⟨⟨l,hl,_,el,sl⟩,⟨r,hr,_,er,sr⟩⟩ := sides ht
  have m := Icc_mem_nhds hl hr
  rw [← Icc_union_Icc_eq_Icc hl.le hr.le] at m
  exact mem_of_superset m (union_subset (sl.trans (prefix_mem el)) (sr.trans (prefix_mem er)))

private theorem glue {f : ℝ → ℝ} {d : ℝ} (ht : t ∈ domain a)
    (localD : ∀ T ∈ domain a, t ∈ uIcc 0 T → HasDerivWithinAt f d (uIcc 0 T) t) :
    HasDerivAt f d t := by
  obtain ⟨⟨l,hl,L,el,sl⟩,⟨r,hr,R,er,sr⟩⟩ := sides ht
  have dl := (localD L el (sl ⟨hl.le,le_rfl⟩)).mono sl
  have dr := (localD R er (sr ⟨le_rfl,hr.le⟩)).mono sr
  apply (dl.union dr).hasDerivAt
  rw [Icc_union_Icc_eq_Icc hl.le hr.le]
  exact Icc_mem_nhds hl hr

/-- An ordinary launch has one motion on the entire certified interval.
The choices below are only for existence; `Ticket.state` makes none. -/
theorem maximal (h : 0 ∈ domain a) :
    ∃ x v, Solves a.m (domain a) x v ∧ x 0 = a.p ∧ v 0 = a.v := by
  choose! X V s using (show ∀ t ∈ domain a, ∃ x v, Arc a x v t from fun _ ht => ht)
  let x := fun t => X t t
  let v := fun t => V t t
  have agree (T : ℝ) (e : T ∈ domain a) (t : ℝ) (ht : t ∈ uIcc 0 T) :
      x t = X T t ∧ v t = V T t :=
    (s t (prefix_mem e ht)).unique ((s T e).restrict ht) right_mem_uIcc
  refine ⟨x,v,⟨(s 0 h).sol.positive,fun t ht => (s t ht).sol.apart t right_mem_uIcc,?_,?_⟩,
    (s 0 h).pos,(s 0 h).speed⟩
  · intro t ht i k
    apply glue ht
    intro T e u
    rw [(agree T e t u).2]
    apply ((s T e).sol.velocity t u i k).hasDerivWithinAt.congr
    · intro r hr; rw [(agree T e r hr).1]
    · rw [(agree T e t u).1]
  · intro t ht i k
    apply glue ht
    intro T e u
    rw [(agree T e t u).1]
    apply ((s T e).sol.gravity t u i k).hasDerivWithinAt.congr
    · intro r hr; rw [(agree T e r hr).2]
    · rw [(agree T e t u).2]

theorem restrict_motion {D : Set ℝ} (s : Solves a.m D x v) (hx : x 0 = a.p)
    (hv : v 0 = a.v) (h : uIcc 0 T ⊆ D) : Arc a x v T :=
  ⟨⟨s.positive,fun _ ht => s.apart _ (h ht),fun _ ht => s.velocity _ (h ht),
    fun _ ht => s.gravity _ (h ht)⟩,hx,hv⟩

theorem Arc.uniform (s : Arc a x v T) (b : ℕ → Ticket)
    (ok : ∀ p, (b p).Accept a T p) :
    TendstoUniformlyOn (fun p => (b p).state a T) (fun t => (x t,v t)) atTop (uIcc 0 T) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  have z := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  refine (z.eventually (gt_mem_nhds he)).mono fun p hp t ht => ?_
  change (1/2:ℝ)^p < ε at hp
  rw [one_div,inv_pow,← one_div] at hp
  refine lt_of_le_of_lt ?_ hp
  rw [Prod.dist_eq]
  apply max_le <;> refine (dist_pi_le_iff (by positivity)).mpr fun i =>
    (dist_pi_le_iff (by positivity)).mpr fun k => ?_ <;> rw [Real.dist_eq]
  · linarith [(ok p).bound s ht i k |>.1,show (0:ℝ) ≤ 1/2^p by positivity]
  · linarith [(ok p).bound s ht i k |>.2,show (0:ℝ) ≤ 1/2^p by positivity]

/-- For every ordinary launch, the exact motion on the maximal interval
is the uniform limit on each signed arc of *any* successful refinements. -/
theorem general_prediction (mass : ∀ i, 0 < a.m i)
    (apart : ∀ i j, i ≠ j → 0 < separation (a.p i) (a.p j)) :
    IsOpen (domain a) ∧ OrdConnected (domain a) ∧ 0 ∈ domain a ∧
    ∃ x v, Solves a.m (domain a) x v ∧ x 0 = a.p ∧ v 0 = a.v ∧
      (∀ (D : Set ℝ) (y u : Path 3), OrdConnected D → 0 ∈ D → Solves a.m D y u →
        y 0 = a.p → u 0 = a.v → D ⊆ domain a ∧ EqOn x y D ∧ EqOn v u D) ∧
      (∀ T p, T ∈ domain a ↔ ∃ b : Ticket, b.Accept a T p) ∧
      ∀ T (b : ℕ → Ticket), (∀ p, (b p).Accept a T p) →
        TendstoUniformlyOn (fun p => (b p).state a T) (fun t => (x t,v t)) atTop (uIcc 0 T) := by
  have h := zero_mem_domain mass apart
  obtain ⟨x,v,s,hx,hv⟩ := maximal h
  have arc (T : ℝ) (ht : T ∈ domain a) := restrict_motion s hx hv (prefix_mem ht)
  refine ⟨open_domain a,interval a,h,x,v,s,hx,hv,?_,mem_domain mass,?_⟩
  · intro D y u conn hz sol hy hu
    have f (t : ℝ) (ht : t ∈ D) := restrict_motion sol hy hu (conn.uIcc_subset hz ht)
    have sub : D ⊆ domain a := fun t ht => ⟨y,u,f t ht⟩
    have eq (t : ℝ) (ht : t ∈ D) := (arc t (sub ht)).unique (f t ht) right_mem_uIcc
    exact ⟨sub,fun t ht => (eq t ht).1,fun t ht => (eq t ht).2⟩
  · intro T b ok
    exact (arc T ((mem_domain mass T 0).mpr ⟨_,ok 0⟩)).uniform b ok

/-- Arbitrary finite arcs suffice: neither escape nor a common scale is required. -/
theorem global_iff (mass : ∀ i, 0 < a.m i) (p : ℕ) :
    (∃ x v, Solves a.m univ x v ∧ x 0 = a.p ∧ v 0 = a.v) ↔
    ∀ n : ℕ, (∃ b : Ticket, b.Accept a n p) ∧ (∃ b : Ticket, b.Accept a (-(n:ℝ)) p) := by
  simp only [← mem_domain mass]
  constructor
  · rintro ⟨x,v,s,hx,hv⟩ n
    have all (t : ℝ) : t ∈ domain a := ⟨x,v,restrict_motion s hx hv (subset_univ _)⟩
    exact ⟨all _,all _⟩
  intro h
  have e : domain a = univ := by
    apply eq_univ_of_forall
    intro t
    obtain ⟨n,hn⟩ := exists_nat_gt |t|
    obtain ⟨l,r⟩ := abs_lt.mp hn
    exact (interval a).out (h n).2 (h n).1 ⟨l.le,r.le⟩
  simpa only [e] using maximal (a:=a) (by rw [e]; trivial)

end ThreeBody.Spatial.Clip

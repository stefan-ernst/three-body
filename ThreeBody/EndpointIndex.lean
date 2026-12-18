module

public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Stationary elimination: the inertia of the full difference Hessian controls
the index on the reference internal variables, even at a singular projection. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointIndex
open Module Filter Topology QuadraticMap

section Matching
variable {B R C L : Type*} [AddCommGroup B] [Module ℝ B] [AddCommGroup R] [Module ℝ R]
  [AddCommGroup C] [Module ℝ C] [AddCommGroup L] [Module ℝ L]

/-- Tangent parametrization of a regular phase: at fixed base and fibre
variation the stationary rows vanish and the base row equals `p` precisely
for the lifts of the graph tangents. -/
structure Lift (base cov : L →ₗ[ℝ] B) (V : Type*) [AddCommGroup V] [Module ℝ V] where
  fibre : L →ₗ[ℝ] V
  rows : (B × V) →ₗ[ℝ] (B × V)
  exact_rows : ∀ x v p, rows (x, v) = (p, 0) ↔
    ∃ l, base l = x ∧ fibre l = v ∧ cov l = p

/-- In the full Hessian of the difference, the two stationary rows vanish
separately and the base rows match. No invertibility of `base` is assumed. -/
theorem matching {base cov : L →ₗ[ℝ] B}
    (inj : Function.Injective (base.prod cov))
    (r : Lift base cov R) (c : Lift base cov C)
    (A : QuadraticForm ℝ (B × R × C))
    (rows : ∀ x u v, (x, u, v) ∈ A.radical ↔
      ∃ p, r.rows (x,u) = (p,0) ∧ c.rows (x,v) = (p,0)) :
    finrank ℝ A.radical = finrank ℝ L ∧
      Disjoint (LinearMap.ker ((LinearMap.fst ℝ B (R × C)).prod
        ((LinearMap.snd ℝ R C).comp (LinearMap.snd ℝ B (R × C))))) A.radical := by
  let f := base.prod (r.fibre.prod c.fibre)
  have lift (l : L) : c.rows (base l, c.fibre l) = (cov l, 0) :=
    (c.exact_rows ..).mpr ⟨l,rfl,rfl,rfl⟩
  have hf : Function.Injective f := by
    intro l m he
    change (base l, r.fibre l, c.fibre l) = (base m, r.fibre m, c.fibre m) at he
    simp only [Prod.mk.injEq] at he
    apply inj
    have h := lift l
    rw [he.1, he.2.2, lift] at h
    exact Prod.ext he.1 (congrArg Prod.fst h.symm)
  have eq : A.radical = LinearMap.range f := by
    ext ⟨x,u,v⟩
    rw [rows]
    constructor
    · rintro ⟨p, hr, hc⟩
      obtain ⟨l, rfl, rfl, rfl⟩ := (r.exact_rows ..).mp hr
      obtain ⟨m, h, rfl, h'⟩ := (c.exact_rows ..).mp hc
      obtain rfl := inj (show base.prod cov m = base.prod cov l from Prod.ext h h')
      exact ⟨_, rfl⟩
    · rintro ⟨l, hl⟩
      change (base l, r.fibre l, c.fibre l) = (x,u,v) at hl
      obtain ⟨rfl,rfl,rfl⟩ := by simpa using hl
      exact ⟨_, (r.exact_rows ..).mpr ⟨l,rfl,rfl,rfl⟩, lift l⟩
  rw [eq]
  refine ⟨LinearMap.finrank_range_of_inj hf, ?_⟩
  rw [Submodule.disjoint_def]
  rintro _ hk ⟨l,rfl⟩
  change (base l, c.fibre l) = (0 : B × C) at hk
  have hz := lift l
  rw [hk, map_zero] at hz
  have hl : l = 0 := by
    apply inj
    rw [map_zero]
    have hb : base l = 0 := congrArg Prod.fst hk
    have hc : cov l = 0 := congrArg Prod.fst hz.symm
    exact Prod.ext hb hc
  rw [hl,map_zero]

end Matching

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] {Q : X → QuadraticForm ℝ E}

private theorem persistent (h : Continuous fun z : X × E => Q z.1 z.2) (x : X) :
    ∀ᶠ y in 𝓝 x, sigPos (Q x) ≤ sigPos (Q y) := by
  obtain ⟨V, hv, hp⟩ := exists_finrank_eq_sigPos_and_posDef (Q x)
  have hc : Continuous fun z : X × V => Q z.1 z.2 :=
    h.comp (continuous_fst.prodMk (V.subtypeL.continuous.comp continuous_snd))
  have hu : ∀ᶠ y in 𝓝 x, ∀ v ∈ Metric.sphere (0 : V) 1, 0 < Q y v := by
    apply (isCompact_sphere (0 : V) 1).eventually_forall_of_forall_eventually
    intro v hv'
    have hn : v ≠ 0 := by
      rintro rfl
      simp at hv'
    exact hc.continuousAt.eventually (lt_mem_nhds (hp v hn))
  filter_upwards [hu] with y hy
  rw [← hv]
  apply le_sigPos_of_posDef
  intro v hv'
  have ht := hy (‖v‖⁻¹ • v) (by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv')])
  rw [Submodule.coe_smul_of_tower, QuadraticMap.map_smul, smul_eq_mul] at ht
  exact pos_of_mul_pos_right ht (mul_self_nonneg _)

/-- The kernel may move. Its dimension, not its position, has to be constant. -/
theorem constant_index [PreconnectedSpace X]
    (h : Continuous fun z : X × E => Q z.1 z.2)
    {d : ℕ} (hd : ∀ x, finrank ℝ (Q x).radical = d) (a b : X) :
    sigNeg (Q a) = sigNeg (Q b) := by
  have lc : IsLocallyConstant (fun x => sigNeg (Q x)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [persistent h x, persistent (Q := fun y => -Q y) h.neg x] with y hp hn
    rw [sigPos_neg, sigPos_neg] at hn
    have hx := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q x)
    have hy := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q y)
    rw [hd] at hx hy
    omega
  exact lc.apply_eq_of_preconnectedSpace a b

/-- Dirichlet index on a specified subspace of the comparison space. -/
def HasIndex {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : QuadraticForm ℝ V) (U : Submodule ℝ V) (i : ℕ) : Prop :=
  IsGreatest {n | ∃ W : Submodule ℝ V, W ≤ U ∧ finrank ℝ W = n ∧
    ∀ w ∈ W, w ≠ 0 → A w < 0} i

/-- Append a disjoint negative test to a maximal negative space. The ambient
space can be infinite dimensional; only the witness must be finite. -/
theorem extend {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A : QuadraticForm ℝ V} {U U' : Submodule ℝ V} {i j : ℕ}
    (hi : HasIndex A U i) (hj : HasIndex A U' j) (sub : U ≤ U')
    {v : V} (hv : v ∈ U') (neg : A v < 0)
    (add : ∀ w ∈ U, ∀ t : ℝ, A (w + t • v) = A w + t * t * A v) :
    i < j := by
  obtain ⟨W, hw, hr, hn⟩ := hi.1
  have ex : ∃ W : Submodule ℝ V, FiniteDimensional ℝ W ∧ W ≤ U ∧ finrank ℝ W = i ∧
      ∀ w ∈ W, w ≠ 0 → A w < 0 := by
    by_cases h : i = 0
    · exact ⟨⊥,inferInstance,bot_le,by simp [h],by simp⟩
    · exact ⟨W,FiniteDimensional.of_finrank_pos (by omega),hw,hr,hn⟩
  obtain ⟨D, hD, hd, rd, nd⟩ := ex
  have nv : v ∉ U := by
    intro h
    have := add v h (-1)
    simp at this
    linarith
  have hlt : D < D ⊔ Submodule.span ℝ {v} := by
    refine lt_of_le_not_ge le_sup_left fun h => nv (hd (h ?_))
    exact Submodule.mem_sup_right (Submodule.subset_span (by simp))
  rw [← rd]
  refine (Submodule.finrank_lt_finrank_of_lt hlt).trans_le
    (hj.2 ⟨_,sup_le (hd.trans sub) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)), rfl, ?_⟩)
  intro z hz nz
  obtain ⟨w,hw',u,hu,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hu
  rw [add w (hd hw')]
  by_cases h : w = 0
  · subst w
    have ht : t ≠ 0 := by rintro rfl; simp at nz
    rw [map_zero,zero_add]
    exact mul_neg_of_pos_of_neg (mul_self_pos.mpr ht) neg
  · exact add_neg_of_neg_of_nonpos (nd w hw' h)
      (mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) neg.le)

/-- The rational test grid uses `a = 2 - i/N`, `T = 32 N`. -/
theorem gap {a b N : ℝ} (ha : a ≤ 2) (hb : 1 ≤ b) (hab : b ≤ a)
    (h : 1 ≤ N * (a-b)) : 32*N/a^3 + 4 ≤ 32*N/b^3 := by
  have bp : 0 < b := by linarith
  have ap : 0 < a := by linarith
  have h₁ : a^3 * b^3 ≤ 16 * b^2 :=
    calc
      _ = (b * a^3) * b^2 := by ring
      _ ≤ (2 * 2^3) * b^2 := by gcongr; linarith
      _ = _ := by ring
  have h₂ : 2*b^2 ≤ a^2 + a*b + b^2 := by nlinarith
  have h₃ := mul_le_mul_of_nonneg_right h (show 0 ≤ a^2 + a*b + b^2 by positivity)
  field_simp
  linarith only [h₁,h₂,h₃]

/-- Intersect a maximal negative space enlarged by the radical with `U`.
This saves the entire base dimension compared with plain interlacing. -/
theorem interlace {A : QuadraticForm ℝ E} {U : Submodule ℝ E} {i : ℕ}
    (hi : HasIndex A U i) (hU : Disjoint U A.radical) :
    i ≤ sigNeg A ∧ sigNeg A + finrank ℝ A.radical + finrank ℝ U ≤ i + finrank ℝ E := by
  constructor
  · obtain ⟨W, _, rfl, hw⟩ := hi.1
    apply le_sigNeg_of_negDef
    intro w hn
    exact neg_pos.mpr (hw w w.property (by simpa using hn))
  obtain ⟨W, hw, hn⟩ := exists_finrank_eq_sigNeg_and_negDef A
  have neg (w : E) (hm : w ∈ W) (hne : w ≠ 0) : A w < 0 :=
    neg_pos.mp (hn ⟨w, hm⟩ (by simpa using hne))
  have hd : Disjoint A.radical W := by
    rw [Submodule.disjoint_def]
    intro w hr hm
    exact by_contra fun he => (neg w hm he).ne (mem_radical_iff'.mp hr).1
  have hb : finrank ℝ ((A.radical ⊔ W) ⊓ U : Submodule ℝ E) ≤ i := by
    refine hi.2 ⟨_, inf_le_right, rfl, ?_⟩
    intro v hv hv'
    obtain ⟨r, hr, w, hm, rfl⟩ := Submodule.mem_sup.mp hv.1
    rw [(mem_radical_iff'.mp hr).2]
    apply neg w hm
    rintro rfl
    exact hv' (Submodule.disjoint_def.mp hU _ hv.2 (by simpa using hr))
  have h₁ := A.radical.finrank_sup_add_finrank_inf_eq W
  rw [hd.eq_bot, finrank_bot, hw] at h₁
  have h₂ := (A.radical ⊔ W).finrank_sup_add_finrank_inf_eq U
  have h₃ := ((A.radical ⊔ W) ⊔ U).finrank_le
  omega

/-- A comparison along a path within one regular sheet. `k` includes
any partial Legendre transform variables. -/
theorem sheet [PreconnectedSpace X] (h : Continuous fun z : X × E => Q z.1 z.2)
    {d k i j : ℕ} (hd : ∀ x, finrank ℝ (Q x).radical = d)
    {U : Submodule ℝ E} (dim : finrank ℝ E = finrank ℝ U + d + k)
    {a b : X} (ha : Disjoint U (Q a).radical) (hb : Disjoint U (Q b).radical)
    (hi : HasIndex (Q a) U i) (hj : HasIndex (Q b) U j) :
    j ≤ i + k := by
  have hu := (interlace hi ha).2
  rw [hd, constant_index h hd a b] at hu
  have := (interlace hj hb).1
  omega

/-- Assign each test launch to any one sheet that covers it. The index
may skip values; no ordering of the sheets or their intersections is needed. -/
theorem atlas {S : Type*} [Fintype S] {N : ℕ} (assign : Fin N → S)
    (width : S → ℕ) (index : Fin N → ℕ) (sep : Function.Injective index)
    (cap : ∀ i j, assign i = assign j → index j ≤ index i + width (assign i)) :
    N ≤ ∑ s, (width s + 1) := by
  classical
  have eq := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
    (f := assign) (by simp)
  rw [Finset.card_univ, Fintype.card_fin] at eq
  refine eq.le.trans (Finset.sum_le_sum fun s _ => ?_)
  let F := Finset.univ.filter fun i => assign i = s
  change F.card ≤ width s + 1
  by_cases hf : F.Nonempty
  · obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image F index hf
    have hsub : F.image index ⊆ Finset.Icc (index i) (index i + width s) := by
      intro z hz
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
      have h₁ := (Finset.mem_filter.mp hi).2
      have h₂ := (Finset.mem_filter.mp hj).2
      exact Finset.mem_Icc.mpr ⟨hmin j hj, by simpa [h₁] using cap i j (h₁.trans h₂.symm)⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ sep, Nat.card_Icc] at this
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hf]

/-- Two lifts in one sheet admit a common comparison. Its dimension and
the path can depend on the pair, not just on the sheet. -/
def Comparison (i j k : ℕ) : Prop :=
  ∃ (n : ℕ) (U : Submodule ℝ (Fin n → ℝ))
    (Q : Set.Icc (0 : ℝ) 1 → QuadraticForm ℝ (Fin n → ℝ))
    (a b : Set.Icc (0 : ℝ) 1),
    Continuous (fun z : Set.Icc (0 : ℝ) 1 × (Fin n → ℝ) => Q z.1 z.2) ∧
    (∀ x, finrank ℝ (Q x).radical = 18) ∧ n = finrank ℝ U + 18 + k ∧
    Disjoint U (Q a).radical ∧ Disjoint U (Q b).radical ∧
    HasIndex (Q a) U i ∧ HasIndex (Q b) U j

def duration {N : ℕ} (i : Fin N) : ℝ :=
  32 * (N : ℝ) / (2 - (i.val : ℝ) / N)^3

/-- R19. The analytic inputs are disjoint negative tests on the normalized
arc and regular finite comparisons that realize its Dirichlet indices. -/
theorem grid {V : Type*} [AddCommGroup V] [Module ℝ V]
    {S : Type*} [Fintype S] {N : ℕ} (assign : Fin N → S) (width : S → ℕ)
    (A : QuadraticForm ℝ V) (D : Fin N → Submodule ℝ V) (index : Fin N → ℕ)
    (dirichlet : ∀ i, HasIndex A (D i) (index i))
    (tent : ∀ i j, duration i + 4 ≤ duration j → D i ≤ D j ∧
      ∃ v ∈ D j, A v < 0 ∧ ∀ w ∈ D i, ∀ t : ℝ, A (w + t • v) = A w + t*t*A v)
    (compare : ∀ i j, assign i = assign j → Comparison (index i) (index j) (width (assign i))) :
    N ≤ ∑ s, (width s + 1) := by
  apply atlas assign width index
  · suffices StrictMono index from this.injective
    intro i j hij
    have hp : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
    have hl : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
    have hj : (j.val : ℝ) < N := by exact_mod_cast j.isLt
    have ht : duration i + 4 ≤ duration j := by
      apply gap
      · exact sub_le_self _ (by positivity)
      · linarith [(div_lt_one hp).mpr hj]
      · linarith [div_le_div_of_nonneg_right (show (i.val : ℝ) ≤ j.val by linarith) hp.le]
      · field_simp
        linarith
    obtain ⟨sub, v, hv, hn, ha⟩ := tent i j ht
    exact extend (dirichlet i) (dirichlet j) sub hv hn ha
  · intro i j he
    obtain ⟨n, U, Q, a, b, hc, hd, dim, ha, hb, hi, hj⟩ := compare i j he
    exact sheet hc hd (by simpa using dim) ha hb hi hj

end ThreeBody.EndpointIndex

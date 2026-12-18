module

public import ThreeBody.EndpointDiscovery
import Mathlib.Tactic.Linarith

/-! TB-108. The two outer tables in R20a §3 use the same exchange
loop. A selector returns a rounded start or certifies the real weight
test. Only surviving rational starts require labels. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery
open BlockArc BlockCheck BlockLearn EndpointForms MvPolynomial

abbrev Samples (b : ℕ) := Table b (Option Answer)
abbrev Functional (b : ℕ) := (Fin b → ℝ) →ₗ[ℝ] ℝ

structure Patch (b : ℕ) where
  guard : EndpointForms.Row
  feature : Fin b → Poly
  a : ℕ
  select : Samples b → Option Answer

namespace Patch
variable {b : ℕ} (p : Patch b)

def row (z : Answer) : BlockLearn.Row b := fun i => eval z (p.feature i)
def φ (x : State) := fun i => value (p.feature i) x
def rows (t : Samples b) (i : Fin b) : Fin b → ℝ := fun k => t.rows i k
def weight (t : Samples b) (i : Fin b) : Poly :=
  ∑ k, p.feature k * C (t.dual k i)

theorem reconstruct {t : Samples b} (ok : t.Valid p.a) (x : State) :
    ∑ i, value (p.weight t i) x • rows t i = p.φ x := by
  have dual (k j : Fin b) : ∑ i, (t.dual k i : ℝ) * (t.rows i j : ℝ) =
      if j = k then 1 else 0 := by
    have eq := congrFun (ok.duality k) j
    rw [mix_apply,Pi.single_apply] at eq
    by_cases h : j = k <;> simp [h] at eq ⊢ <;> exact_mod_cast eq
  funext j
  have rat (a : ℚ) : algebraMap ℚ ℝ a = (a : ℝ) := rfl
  simp only [weight,value,rows,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,
    map_mul,map_C,eval_C,rat,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,dual]
  simp [φ,value]

def startTable : Samples b := Table.initial p.a none

def loop : ℕ → Samples b → Samples b
  | 0,t => t
  | n+1,t =>
    match p.select t with
    | none => t
    | some z =>
      match pick (t.solve (p.row z)) with
      | none => t
      | some i => loop n (t.replace (p.row z) i (some z))

def result := p.loop (b*b+p.a*b) p.startTable

def near (V : Set State) (ξ : ℝ) (z : Answer) :=
  applies p.guard (EndpointForms.cast z) ∧
    ∃ x ∈ V, applies p.guard x ∧ dist (EndpointForms.cast z) x ≤ ξ

def bounded (t : Samples b) (x : State) := ∀ i, |value (p.weight t i) x| ≤ 3

/-- No rational point in `V` is required. The selector can report a
different violation at every call, including on a patch boundary. -/
structure Selects (V : Set State) (ξ : ℝ) : Prop where
  done : ∀ t : Samples b, t.Valid p.a → p.select t = none →
    ∀ x ∈ V, applies p.guard x → p.bounded t x
  found : ∀ t : Samples b, t.Valid p.a → ∀ z, p.select t = some z →
    p.near V ξ z ∧ (∀ i, |p.row z i| ≤ 1) ∧ ∃ i, 2 < |t.solve (p.row z) i|

def origin (V : Set State) (ξ : ℝ) (t : Samples b) :=
  ∀ i, (t.saved i = none ∧ t.rows i = p.startTable.rows i) ∨
    ∃ z, t.saved i = some z ∧ t.rows i = p.row z ∧ p.near V ξ z

variable {p} {V : Set State} {ξ : ℝ}

theorem finish (h : p.Selects V ξ) :
    p.result.Valid p.a ∧ p.result.used ≤ b*b+p.a*b ∧ p.origin V ξ p.result ∧
    ∀ x ∈ V, applies p.guard x → p.bounded p.result x := by
  suffices go : ∀ n (t : Samples b), t.Valid p.a → p.origin V ξ t →
      b*b+p.a*b ≤ t.used+n →
      let u := p.loop n t
      u.Valid p.a ∧ u.used ≤ b*b+p.a*b ∧ p.origin V ξ u ∧
        ∀ x ∈ V, applies p.guard x → p.bounded u x from
    go _ _ (Table.start _ _) (fun _ => .inl ⟨rfl,rfl⟩) (by simp)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t ok old fuel
    cases e : p.select t with
    | none =>
      have done := h.done t ok e
      have stop : p.loop n t = t := by cases n <;> simp [loop,e]
      simp only [stop]
      exact ⟨ok,Table.limit ok,old,done⟩
    | some z =>
      obtain ⟨near,unit,i,big⟩ := h.found t ok z e
      cases pivot : pick (t.solve (p.row z)) with
      | none => exact (big.not_ge (small pivot i)).elim
      | some j =>
        have valid := Table.valid_replace _ ok unit pivot (some z)
        have limit := Table.limit valid
        have used : (t.replace (p.row z) j (some z)).used = t.used+1 := rfl
        obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
        simp only [loop,e,pivot]
        apply ih k (by omega) _ valid _ (by omega)
        intro l
        by_cases eq : l = j
        · subst l
          exact .inr ⟨z,Function.update_self ..,Matrix.updateRow_self ..,near⟩
        · simpa only [Table.replace,Function.update_of_ne eq,Matrix.updateRow_ne eq] using old l

theorem sample (z : Answer) : (fun i => (p.row z i : ℝ)) = p.φ (EndpointForms.cast z) := by
  funext i
  exact (eval₂_comp (algebraMap ℚ ℝ) z (p.feature i)).trans (eval₂_eq_eval_map ..)

def mask (p : Patch b) := p.guard ++ box 3 (p.weight p.result)

theorem mask_iff (x : State) :
    applies p.mask x ↔ applies p.guard x ∧ p.bounded p.result x := by
  simp only [mask,applies,List.forall_mem_append,value,box_iff,Rat.cast_ofNat,bounded]

def Separates (p : Patch b) (V C : Set State) (ξ : ℝ) :=
  ∀ x ∉ C, applies p.guard x → ∃ P : Functional b,
    (∀ i, |P (rows p.startTable i)| ≤ 1) ∧
    (∀ y ∈ V, applies p.guard y → |P (p.φ y)| ≤ 1) ∧
    (∀ z y, applies p.guard z → applies p.guard y → dist z y ≤ ξ →
      |P (p.φ z) - P (p.φ y)| ≤ 1) ∧ 6*b+1 < |P (p.φ x)|

theorem enclosed {C : Set State} (sel : p.Selects V ξ) (sep : p.Separates V C ξ)
    {x : State} (hx : applies p.mask x) : x ∈ C := by
  obtain ⟨guard,weights⟩ := (mask_iff x).mp hx
  obtain ⟨ok,_,source,_⟩ := finish sel
  by_contra bad
  obtain ⟨P,dummy,small,move,large⟩ := sep x bad guard
  have bound (i) : |P (rows p.result i)| ≤ 2 := by
    rcases source i with ⟨_,eq⟩ | ⟨z,_,eq,hz,y,hy,gy,d⟩
    · have e : rows p.result i = rows p.startTable i := by unfold rows; rw [eq]
      rw [e]
      linarith [dummy i]
    · have e : rows p.result i = p.φ (EndpointForms.cast z) := by
        unfold rows; rw [eq]; exact sample _
      rw [e]
      have h := abs_sub_le (P (p.φ (EndpointForms.cast z))) (P (p.φ y)) 0
      rw [sub_zero,sub_zero] at h
      linarith [small y hy gy,move _ _ hz gy d]
  have le := EndpointDomain.power_guard (k := 1) (r := 1) (u := P (p.φ x))
    (s := 6*b+1) (rows p.result) (fun i => value (p.weight p.result i) x)
    P one_ne_zero (by positivity) weights (by simpa using bound)
    (by simp [p.reconstruct ok]) (by simp)
  exact large.not_ge le

def labelAt (label : Answer → Answer) (t : Samples b) (i : Fin b) :=
  ((t.saved i).map label).getD (0 : Answer)

def piece (p : Patch b) (label : Answer → Answer) : Piece :=
  let t := p.result
  ⟨p.guard,fun k => ∑ i, p.weight t i * C (labelAt label t i k)⟩

/-- Approximation and label estimates are required at the rounded
starts themselves, even if they are not in the test set. -/
def Approx (p : Patch b) (V : Set State) (A : State → State) (ξ τ : ℝ) :=
  ∀ k, ∃ P : Functional b,
    (∀ i, |P (rows p.startTable i)| ≤ τ) ∧
    (∀ x ∈ V, applies p.guard x → |P (p.φ x) - A x k| ≤ τ) ∧
    (∀ z, p.near V ξ z → |P (p.φ (EndpointForms.cast z)) - A (EndpointForms.cast z) k| ≤ τ)

structure Width (p : Patch b) (V : Set State) (A : State → State)
    (label : Answer → Answer) (ξ E τ : ℝ) : Prop where
  error : 0 ≤ E
  labels : ∀ z, p.near V ξ z → dist (EndpointForms.cast (label z)) (A (EndpointForms.cast z)) ≤ E
  approx : p.Approx V A ξ τ

theorem accuracy {A : State → State} {label : Answer → Answer} {E τ : ℝ}
    (sel : p.Selects V ξ) (width : p.Width V A label ξ E τ)
    {x : State} (hx : x ∈ V) (gx : applies p.guard x) (k : Physical) :
    |(p.piece label).atPoint x k - A x k| ≤ b * (3 * (E+τ)) + τ := by
  obtain ⟨ok,_,source,weights⟩ := finish sel
  obtain ⟨P,dummy,exactFit,rounded⟩ := width.approx k
  let t := p.result
  let w (i) := value (p.weight t i) x
  let y (i) : ℝ := labelAt label t i k
  have stored (i) : |y i - P (rows t i)| ≤ E+τ := by
    rcases source i with ⟨none,eq⟩ | ⟨z,some,eq,hz⟩
    · have e : rows t i = rows p.startTable i := by unfold rows t; rw [eq]
      rw [e,show y i = 0 by simp [y,labelAt,t,none],zero_sub,abs_neg]
      exact (dummy i).trans (le_add_of_nonneg_left width.error)
    · have e : rows t i = p.φ (EndpointForms.cast z) := by
        unfold rows t; rw [eq]; exact sample _
      have close := (dist_le_pi_dist _ _ k).trans (width.labels z hz)
      rw [Real.dist_eq] at close
      rw [e,show y i = EndpointForms.cast (label z) k by simp [y,labelAt,t,some,EndpointForms.cast]]
      apply (abs_sub_le _ (A (EndpointForms.cast z) k) _).trans
      exact add_le_add close (by rw [abs_sub_comm]; exact rounded z hz)
  have sum : |∑ i, w i * (y i - P (rows t i))| ≤ b * (3 * (E+τ)) := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => show
        |w i * (y i - P (rows t i))| ≤ 3 * (E+τ) by
      rw [abs_mul]
      exact mul_le_mul (weights x hx gx i) (stored i) (abs_nonneg _) (by norm_num)
  have fit : |P (∑ i, w i • rows t i) - A x k| ≤ τ := by
    rw [show ∑ i, w i • rows t i = p.φ x from p.reconstruct ok x]
    exact exactFit x hx gx
  have read : (p.piece label).atPoint x k = ∑ i, w i * y i := by
    simp only [piece,Piece.atPoint,value,map_sum,map_mul,map_C,eval_C]
    rfl
  rw [read]
  simp only [mul_sub,Finset.sum_sub_distrib] at sum
  simp only [map_sum,map_smul,smul_eq_mul] at fit
  exact (abs_sub_le _ _ _).trans (add_le_add sum fit)

end Patch

/-- The lists contain the patches meeting the respective test set.
Their construction and the label procedure remain parameters. -/
structure Recipe (b c : ℕ) where
  m : ℕ
  R : ℚ
  order : ℕ
  radius : ℕ → ℚ
  maps : ℕ → Mask → List (Patch b)
  guards : ℕ → Mask → List Piece → ℚ → List (Patch c)
  label : ℕ → Answer → Answer

namespace Recipe
variable {b c : ℕ} (a : Recipe b c)

def trial : Trial where
  m := a.m
  R := a.R
  order := a.order
  radius := a.radius
  fit j D := (a.maps j D).map fun p => p.piece (a.label j)
  enclose j D ps r := (a.guards j D ps r).map Patch.mask

def cover {n : ℕ} (ps : List (Patch n)) (V : Set State) :=
  ∀ x ∈ V, ∃ p ∈ ps, applies p.guard x

def MapInputs (C : Carriers) (A : Maps) :=
  ∀ j ≤ a.m, ∀ D, (region D ⊆ C j ∨ (j < a.m ∧ region D ⊆ C (j+1))) →
    cover (a.maps j D) (region D) ∧ ∀ p ∈ a.maps j D, ∃ ξ E τ,
      p.Selects (region D) ξ ∧ p.Width (region D) (A j) (a.label j) ξ E τ ∧
      b * (3 * (E+τ)) + τ ≤ a.trial.r 0 / 8

def GuardInputs (C : Carriers) (A : Maps) :=
  ∀ j < a.m, ∀ D ps,
    let r := 2*a.radius j
    let V := temporary D ps r
    V ⊆ outer a.trial C A j →
    cover (a.guards j D ps r) V ∧ ∀ p ∈ a.guards j D ps r, ∃ ξ,
      p.Selects V ξ ∧ p.Separates V (C j) ξ

variable {a} {C : Carriers} {A : Maps}

theorem fits (pos : 0 ≤ a.trial.r 0) (h : a.MapInputs C A) : Fits a.trial C A := by
  intro j hj D hd x hx
  obtain ⟨all,each⟩ := h j hj D hd
  obtain ⟨p,hp,gx⟩ := all x hx
  refine ⟨⟨_,_,List.mem_map.mpr ⟨p,hp,rfl⟩,gx,rfl⟩,?_⟩
  rintro _ ⟨s,hs,gs,rfl⟩
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hs
  obtain ⟨_,_,_,sel,width,budget⟩ := each u hu
  apply (dist_pi_le_iff (by linarith : 0 ≤ a.trial.r 0 / 8)).mpr
  intro k
  rw [Real.dist_eq]
  exact (Patch.accuracy sel width hx gs k).trans budget

theorem encloses (h : a.GuardInputs C A) : Encloses a.trial C A := by
  intro j hj D ps sub
  obtain ⟨all,each⟩ := h j hj D ps sub
  constructor
  · intro x hx
    obtain ⟨p,hp,gx⟩ := all x hx
    obtain ⟨_,sel,_⟩ := each p hp
    exact ⟨p.mask,List.mem_map.mpr ⟨p,hp,rfl⟩,
      (Patch.mask_iff x).mpr ⟨gx,(Patch.finish sel).2.2.2 x hx gx⟩⟩
  · rintro x ⟨row,hrow,ok⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hrow
    obtain ⟨_,sel,sep⟩ := each p hp
    exact Patch.enclosed sel sep ok

theorem accepted {q : Query} {L : ℝ} {root : Mask}
    (g : Margins q a.trial C A L) (maps : a.MapInputs C A) (guards : a.GuardInputs C A)
    (seeded : region root ⊆ C a.m) (initial : view (EndpointRelation.start q) ∈ region root) :
    EndpointDomain.Pass q (a.trial.build q root) :=
  g.accept (fits g.pos maps) (encloses guards) seeded initial

end Recipe
end ThreeBody.EndpointDiscovery

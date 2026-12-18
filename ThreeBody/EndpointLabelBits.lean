module

public import ThreeBody.EndpointRecordWire
public import ThreeBody.EndpointConstruction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! R20a §§3–4. Roundoff and magnitude bounds for the labels actually
read from the final outer tables. No recursive height recurrence. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Storage
open BlockArc BlockCheck EndpointForms PredictionTarget MvPolynomial
open BlockLearn (Bits)
variable {b c n h : ℕ} {g : Grid b c n} {q : Query} {C W : Carriers} {A : Maps} {L : ℝ}

def precision (g : Grid b c n) := (g.bits+g.B+2)+(g.bits+g.B+2)+4
def labelHeight (g : Grid b c n) := g.B+1+precision g

theorem rounded (g : Grid b c n) (q : Query) (j : ℕ)
    (r : Learner.Bank b (n+1) j) (x : Answer) (i : Physical) :
    (((g.learner q).run j r x).1.1 i).den ∣ 2^precision g := by
  induction j generalizing x with
  | zero =>
    simp only [Learner.run,Grid.learner,Taylor.leaf,BlockLearn.Cell.endpoint,
      BlockTrain.Net.tabulate_eq]
    exact BlockLearn.Grid.chop_den ..
  | succ j ih =>
    obtain ⟨s,r⟩ := r
    rw [Learner.run]
    dsimp only
    split
    · exact (BlockLearn.Grid.chop_den g.bits _).trans
        (Nat.pow_dvd_pow 2 (by unfold precision; omega))
    · exact ih _ _

theorem image (pr : g.Promise q C W A L) {j : ℕ} (hj : j ≤ g.m)
    {x} (hx : x ∈ W j) (i : Physical) : |A j x i| ≤ (g.R:ℝ) := by
  induction j generalizing x with
  | zero =>
    rw [pr.cell x hx]
    obtain ⟨z,_,endpt,step⟩ := step_arc pr.small (pr.room x hx).2
    rw [← endpt]
    exact (norm_le_pi_norm (z 1) (.inl i)).trans (step 1 (Set.right_mem_Icc.mpr zero_le_one)).1
  | succ j ih =>
    rw [pr.flow j hj x hx]
    exact ih (Nat.le_of_succ_le hj) (pr.middle j hj x hx _ (by simpa using pr.pos))

theorem label (pr : g.Promise q C W A L) {j : ℕ} (hj : j ≤ g.m)
    {x : Answer} (hx : EndpointForms.cast x ∈ W j) (i : Physical) :
    Bits (labelHeight g) (((g.learner q).learn j x).1 i) := by
  obtain ⟨P,hP⟩ := pr.widths
  let y := ((g.learner q).learn j x).1
  have d : dist (EndpointForms.cast y) (A j (EndpointForms.cast x)) ≤ g.error L j :=
    (Learner.label (pr.learner_spec hP) hj x hx).1
  have le : g.r 0 ≤ g.r g.m := ((pr.margins truth).radii le_rfl).1
  have one : 1/(100*(2:ℝ)^q.p) ≤ 1 := by
    apply div_le_self (by norm_num)
    linarith [one_le_pow₀ (n := q.p) (by norm_num : (1:ℝ) ≤ 2)]
  have e := ((dist_le_pi_dist _ _ i).trans d).trans
    ((pr.bounds hj).2.2.1.trans (le.trans (pr.final.trans one)))
  rw [Real.dist_eq] at e
  have mag : |(y i:ℝ)| ≤ 2^(g.B+1) := by
    change |(y i:ℝ) - A j (EndpointForms.cast x) i| ≤ 1 at e
    have tri := abs_sub_le (y i : ℝ) (A j (EndpointForms.cast x) i) 0
    rw [sub_zero,sub_zero] at tri
    rw [pow_succ]
    linarith [image pr hj hx i,pr.size,pr.small.1]
  exact BlockLearn.Grid.bits (d := 2^precision g) (h := g.B+1)
    ⟨rounded ..,by exact_mod_cast mag⟩ (by positivity) le_rfl

theorem stored (pr : g.Promise q C W A L) {test : Test} (ok : Exact test)
    {j : ℕ} (hj : j ≤ g.m) {D} (eligible : region D ⊆ C j ∨ (j < g.m ∧ region D ⊆ C (j+1)))
    {p : Patch b} (mem : p ∈ (g.recipe test).maps j D) (i k) :
    Bits (labelHeight g) (Patch.labelAt (fun x => ((g.learner q).learn j x).1) p.result i k) := by
  obtain ⟨_,width⟩ := pr.widths
  obtain ⟨_,sel,near,_⟩ := (pr.training ok width j hj D eligible).2 p mem
  rcases (Patch.finish sel).2.2.1 i with ⟨e,_⟩ | ⟨z,e,_,nz⟩
  · rw [Patch.labelAt,e]
    exact Bits.zero _
  · rw [Patch.labelAt,e]
    exact label pr hj (near z nz) k

def weightHeight (b a s h d : ℕ) := b*(h*d+dualHeight b (rows b a s h d)+1)
def centerHeight (b a s h d l : ℕ) := b*(weightHeight b a s h d+l+1)

theorem feature {m : Monomials b} (size : Bits h m.K) (i) :
    Short m.D (h*m.D) (m.features.poly i) := by
  refine ⟨(totalDegree_monomial_le ..).trans (m.degree i),fun e => ?_⟩
  rw [Monomials.features,coeff_monomial]
  split
  · exact ((size.pow _).inv).mono (Nat.mul_le_mul_left _ (m.degree i))
  · exact Bits.zero _

theorem weight {m : Monomials b} {u : Tile} (sz : TileSize h u) (size : Bits h m.K)
    (box : ∀ x, u.contains x → ‖x‖ ≤ (m.K:ℝ)) (test : Test) (V : Source) (s a : ℕ) (i) :
    let p := m.features.patch test V u s a
    Short m.D (weightHeight b a s h m.D) (p.weight p.result i) := by
  have bound := (table sz size box test V s a (b*b+a*b)).2.2
  exact Short.sum fun k => (feature size k).scale (bound k i)

theorem center {m : Monomials b} {u : Tile} (sz : TileSize h u) (size : Bits h m.K)
    (box : ∀ x, u.contains x → ‖x‖ ≤ (m.K:ℝ)) (test : Test) (V : Source) (s a l : ℕ)
    (label : Answer → Answer) (k : Physical)
    (labels : ∀ i, Bits l (Patch.labelAt label (m.features.patch test V u s a).result i k)) :
    let p := m.features.patch test V u s a
    Short m.D (centerHeight b a s h m.D l) ((p.piece label).center k) :=
  Short.sum fun i => (weight sz size box test V s a i).scale (labels i)

end ThreeBody.EndpointDiscovery.Storage

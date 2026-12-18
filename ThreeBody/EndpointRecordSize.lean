module

public import ThreeBody.EndpointSignBits
public import ThreeBody.EndpointQueryBound
import Mathlib.Tactic.Positivity

/-! TB-108. From the geometric promise and public bit budgets to the
actual serialized record. No bounds on unknown polynomial witnesses
other than the heights in the geometric promise. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Storage
open BlockArc BlockCheck EndpointForms
open BlockLearn (Bits)

variable {b c n h : ℕ} {g : Grid b c n} {q : Query} {C W : Carriers} {A : Maps} {L : ℝ}
  {f : Monomials b} {u : Monomials c} {test : Test}

/-- Only public data. The two normalizing cubes may be different. -/
structure Layout (g : Grid b c n) (q : Query) (f : Monomials b) (u : Monomials c)
    (h : ℕ) : Prop where
  maps : g.maps = f.features
  guards : g.guards = u.features
  mapSize : Bits h f.K
  guardSize : Bits h u.K
  tiles : ∀ i, TileSize h (g.tile i)
  mapBox : ∀ i x, (g.tile i).contains x → ‖x‖ ≤ (f.K:ℝ)
  guardBox : ∀ i x, (g.tile i).contains x → ‖x‖ ≤ (u.K:ℝ)
  input : ∀ i, Bits h (launch q i)
  radius : ∀ j ≤ g.m, Bits h (g.radius j)
  size : Bits h g.R

def centersH (g : Grid b c n) (h d : ℕ) :=
  centerHeight b (g.F+g.bits) g.bits h d (labelHeight g)

def weightsH (g : Grid b c n) (h e : ℕ) :=
  weightHeight c g.H g.guardBits h e

def signH (g : Grid b c n) (h d e : ℕ) :=
  h + guardHeight h + (2+weightsH g h e+1) + (h+(0+centersH g h d+1)+1)

def degree (d e : ℕ) := d+e+1

def capacity (g : Grid b c n) (h d e : ℕ) :=
  recordCost g.m g.order ((n+1)*(n+1)) (36+c*2+36+36) (degree d e) (signH g h d e)
    (Short.evalCost 18 (degree d e) (centersH g h d) h)

def proposal (g : Grid b c n) (q : Query) (test : Test) :=
  ((g.recipe test).trained (g.learner q)).trial

private theorem active (g : Grid b c n) (test : Test) (V : Source) :
    (g.active test V).length ≤ n+1 :=
  (List.length_filter_le ..).trans_eq List.length_finRange

private theorem mask_size (sz : Layout g q f u h)
    (test : Test) (j : ℕ) (D : Mask) (ps : List Piece) (s : ℚ) :
    Many (n+1) (Line Physical (36+c*2) (degree f.D u.D) (signH g h f.D u.D))
      ((proposal g q test).enclose j D ps s) := by
  let V := Source.band D ps s
  constructor
  · simpa only [proposal,Recipe.trial,Recipe.trained,Grid.recipe,List.length_map] using
      active g test V
  · intro row mem
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    change Line _ _ _ _ (g.guards.patch test V (g.tile i) g.guardBits g.H).mask
    rw [sz.guards]
    apply append
    · exact line_mono (tile (sz.tiles i)) le_rfl (by unfold degree; omega)
        (by unfold signH; omega)
    · have three : Bits 2 3 := by simpa using (Bits.nat (h := 2) (j := 3) (by decide))
      have weights := weight (sz.tiles i) sz.guardSize (sz.guardBox i) test V g.guardBits g.H
      exact line_mono (boxed three weights) (by simp) (by unfold degree; omega)
        (by unfold signH weightsH; omega)

theorem domain_size (sz : Layout g q f u h) (test : Test) (j : ℕ) :
    Many (n+1) (Line Physical (36+c*2) (degree f.D u.D) (signH g h f.D u.D))
      ((proposal g q test).atLevel (seed (launch q)) j) := by
  unfold Trial.atLevel
  cases (proposal g q test).m - j with
  | zero =>
    have a := singleton sz.input
    exact ⟨a.1.trans (by omega),fun row hr => line_mono (a.2 row hr) (by omega)
      (by unfold degree; omega) (by unfold signH; omega)⟩
  | succ k =>
    rw [Trial.down,Trial.lower]
    exact mask_size sz test _ _ _ _

theorem fit_size (pr : g.Promise q C W A L) (sz : Layout g q f u h) (ok : Exact test)
    {j : ℕ} (hj : j ≤ g.m) {D : Mask}
    (eligible : region D ⊆ C j ∨ (j < g.m ∧ region D ⊆ C (j+1))) :
    Many (n+1) (PieceSize (degree f.D u.D) (signH g h f.D u.D) (centersH g h f.D))
      ((proposal g q test).fit j D) := by
  let V := Source.mask D
  constructor
  · simpa only [proposal,Recipe.trial,Recipe.trained,Grid.recipe,List.length_map] using
      active g test V
  · intro piece mem
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
    have labels := stored pr ok hj eligible (p := p) hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    let label := fun x => ((g.learner q).learn j x).1
    change PieceSize _ _ _ ((g.maps.patch test V (g.tile i) g.bits (g.F+g.bits)).piece label)
    change ∀ a k, Bits (labelHeight g) (Patch.labelAt label
      (g.maps.patch test V (g.tile i) g.bits (g.F+g.bits)).result a k) at labels
    rw [sz.maps] at labels ⊢
    refine ⟨line_mono (tile (sz.tiles i)) le_rfl (by unfold degree; omega)
      (by unfold signH; omega),?_⟩
    intro k
    exact (center (sz.tiles i) sz.mapSize (sz.mapBox i) test V _ _ _ label k
      (fun a => labels a k)).mono (by unfold degree; omega) le_rfl

private theorem inside {a : Recipe b c} {p : Learner b n} {D : Mask}
    (margins : Margins q (a.trained p).trial C A L)
    (maps : (a.trained p).MapInputs C A) (guards : a.GuardInputs C A)
    (sub : region D ⊆ C a.m) {j} (hj : j ≤ a.m) :
    region ((a.trained p).trial.atLevel D j) ⊆ C j :=
  margins.inside (Recipe.fits margins.pos maps)
    (Recipe.encloses (a := a.trained p) guards) sub hj

theorem eligible (pr : g.Promise q C W A L) (ok : Exact test)
    {D : Mask} (sub : region D ⊆ C g.m) {j} (hj : j ≤ g.m) :
    region ((proposal g q test).atLevel D j) ⊆ C j := by
  obtain ⟨_,width⟩ := pr.widths
  have maps := (pr.training ok width).inputs le_rfl (pr.learner_spec width)
  exact inside (pr.margins test) maps (pr.guards ok) sub hj

theorem serialized (pr : g.Promise q C W A L) (sz : Layout g q f u h) (ok : Exact test)
    (initial : view (EndpointRelation.start q) ∈ C g.m) :
    recordWire.len (g.record test q (seed (launch q))) ≤ capacity g h f.D u.D := by
  let root := seed (launch q)
  let t := proposal g q test
  have sub : region root ⊆ C g.m := by
    intro x hx
    rwa [(seed_iff _ _).mp hx,launch_eq]
  apply record_len (d := t.build q root)
    (sz.size.mono (show h ≤ signH g h f.D u.D by unfold signH; omega))
  · refine ⟨List.length_ofFn.le,?_⟩
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    have hj : i.val ≤ g.m := Nat.le_of_lt_succ i.isLt
    have dom := domain_size sz test i
    have pieces := fit_size pr sz ok hj (.inl (eligible pr ok sub hj))
    have r := relation_size dom pieces (sz.radius i hj) (by unfold degree; omega)
      (by unfold signH; omega)
    refine ⟨⟨(mask dom).1.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos n)),?_⟩,r⟩
    exact fun _ mem => line_mono ((mask dom).2 _ mem) (by omega) le_rfl le_rfl
  · exact readout_size (fit_size pr sz ok le_rfl (.inl sub)) sz.input

/-- One and the same record has the size bound, passes the independent
verifier and supplies the signed physical answer. -/
theorem certified (pr : g.Promise q C W A L) (sz : Layout g q f u h) (ok : Exact test)
    (initial : view (EndpointRelation.start q) ∈ C g.m) :
    let data := g.record test q (seed (launch q))
    recordWire.len data ≤ capacity g h f.D u.D ∧ EndpointDomain.Pass q data ∧
      Correct q.input q.T q.p (fun k => (data.answer k : ℝ)) := by
  have pass := pr.single ok initial
  exact ⟨serialized pr sz ok initial,pass,EndpointDomain.sound pass⟩

end ThreeBody.EndpointDiscovery.Storage

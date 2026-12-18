module

public import ThreeBody.EndpointRequestPanel

/-! TB-108. From bounded solver correctness to the same record as
unrestricted truth. The temporary band uses the pilot fit on the
*preceding* mask, with twice the public radius. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Request
open BlockArc BlockCheck EndpointForms Storage BlockLearn.Binary
open BlockLearn (Bits)

variable {b c n h d e cap : ℕ} {g : Grid b c n} {q : Query} {f : Monomials b}
  {u : Monomials c} {solve : Solver} {C W : Carriers} {A : Maps} {L : ℝ}

def sourceCost (g : Grid b c n) (h d e : ℕ) :=
  formCost (n+1) (36+c*2) (degree d e) (signH g h d e) +
  formCost ((n+1)*(n+1)) (36+c*2+36+36) (degree d e) (signH g h d e)

def ceiling (g : Grid b c n) (h d e : ℕ) :=
  sourceCost g h d e + panel b (g.F+g.bits) g.bits h d + panel c g.H g.guardBits h e

abbrev DomainSize (g : Grid b c n) (h d e : ℕ) :=
  Many (n+1) (Line Physical (36+c*2) (degree d e) (signH g h d e))

private theorem mask_cost {D : Mask} (dom : DomainSize g h d e D) :
    originWire.len (origin (.mask D)) ≤ sourceCost g h d e := by
  rw [originWire,Wire.pair_len]
  apply Nat.add_le_add (form_len (mask dom))
  exact form_len (f := []) ⟨Nat.zero_le _,by simp⟩

private theorem band_cost {D : Mask} {ps : List Piece} {r : ℚ}
    (dom : DomainSize g h d e D)
    (pieces : Many (n+1) (PieceSize (degree d e) (signH g h d e) (centersH g h d)) ps)
    (rad : Bits h r) :
    originWire.len (origin (.band D ps (2*r))) ≤ sourceCost g h d e := by
  rw [originWire,Wire.pair_len]
  apply Nat.add_le_add (form_len (mask dom))
  simp only [origin]
  split
  · have two : Bits 1 2 := by simpa using Bits.two 1
    exact form_len (relation_size dom pieces (two.mul rad)
      (by unfold degree; omega) (by unfold signH; omega))
  · exact form_len (f := []) ⟨Nat.zero_le _,by simp⟩

private theorem collect {α : Type} {s a : ℕ} {V : Source} (ok : Accurate solve cap)
    (room : Fits cap V b a s h f.D) (size : Bits h f.K) (v : Fin n → Tile)
    (tiles : ∀ i, TileSize h (v i)) (box : ∀ i x, (v i).contains x → ‖x‖ ≤ (f.K:ℝ))
    (emit : Fin n → Samples b → α) :
    let run := fun test : Test =>
      ((List.finRange n).filter fun i => test V none (v i)).map fun i =>
        emit i (f.features.patch test V (v i) s a).result
    run (limited cap solve) = run truth := by
  dsimp only
  have eq : (fun i => limited cap solve V none (v i)) = (fun i => truth V none (v i)) :=
    funext fun i => empty_eq (m := f) ok room (tiles i)
  rw [eq]
  exact List.map_congr_left fun i _ => congrArg (emit i)
    (result_eq ok room (tiles i) size (box i))

private theorem fit_eq (sz : Layout g q f u h) (ok : Accurate solve cap)
    (le : ceiling g h f.D u.D ≤ cap) (k : ℕ) {D : Mask} (dom : DomainSize g h f.D u.D D) :
    (proposal g q (limited cap solve)).fit k D = (proposal g q truth).fit k D := by
  let label := fun x => ((g.learner q).learn k x).1
  let emit (i) (z : Samples b) : Piece :=
    ⟨(g.tile i).guard,fun l => ∑ j, f.features.weights z j * MvPolynomial.C (Patch.labelAt label z j l)⟩
  have room : Fits cap (.mask D) b (g.F+g.bits) g.bits h f.D :=
    ((Nat.add_le_add_right (mask_cost dom) _).trans (Nat.le_add_right ..)).trans le
  have eq := collect ok room sz.mapSize g.tile sz.tiles sz.mapBox emit
  simp only [proposal,Recipe.trial,Recipe.trained,Grid.recipe,List.map_map,sz.maps,Grid.active]
  exact eq

private theorem enclose_eq (sz : Layout g q f u h) (ok : Accurate solve cap)
    (le : ceiling g h f.D u.D ≤ cap) (k : ℕ) {D : Mask} {ps : List Piece} {r : ℚ}
    (cost : originWire.len (origin (.band D ps r)) ≤ sourceCost g h f.D u.D) :
    (proposal g q (limited cap solve)).enclose k D ps r =
      (proposal g q truth).enclose k D ps r := by
  let emit (i) (z : Samples c) :=
    (g.tile i).guard ++ EndpointForms.box 3 (u.features.weights z)
  have room : Fits cap (.band D ps r) c g.H g.guardBits h u.D :=
    (Nat.add_le_add_right (cost.trans (Nat.le_add_right ..)) _).trans le
  have eq := collect ok room sz.guardSize g.tile sz.tiles sz.guardBox emit
  simp only [proposal,Recipe.trial,Recipe.trained,Grid.recipe,List.map_map,sz.guards,Grid.active]
  exact eq

private theorem level_eq (pr : g.Promise q C W A L) (sz : Layout g q f u h)
    (ok : Accurate solve cap) (le : ceiling g h f.D u.D ≤ cap)
    (sub : region (seed (launch q)) ⊆ C g.m) {j : ℕ} (hj : j ≤ g.m) :
    (proposal g q (limited cap solve)).atLevel (seed (launch q)) j =
      (proposal g q truth).atLevel (seed (launch q)) j := by
  let t := proposal g q truth
  let t' := proposal g q (limited cap solve)
  let root := seed (launch q)
  induction hj using Nat.decreasingInduction with
  | self => exact (t'.first root).trans (t.first root).symm
  | of_succ j hj ih =>
    have dom := domain_size sz truth (j+1)
    have pilot := fit_size pr sz truth_exact hj.le (.inr ⟨hj,eligible pr truth_exact sub hj⟩)
    have cost := band_cost dom pilot (sz.radius j hj.le)
    rw [t'.next root hj,t.next root hj,ih,Trial.lower,Trial.lower,fit_eq sz ok le j dom]
    exact enclose_eq sz ok le j cost

theorem same (pr : g.Promise q C W A L) (sz : Layout g q f u h)
    (ok : Accurate solve cap) (le : ceiling g h f.D u.D ≤ cap)
    (initial : view (EndpointRelation.start q) ∈ C g.m) :
    g.record (limited cap solve) q (seed (launch q)) = g.record truth q (seed (launch q)) := by
  let root := seed (launch q)
  have sub : region root ⊆ C g.m := by
    intro x hx
    rwa [(seed_iff _ _).mp hx,launch_eq]
  let t := proposal g q truth
  let t' := proposal g q (limited cap solve)
  have top : DomainSize g h f.D u.D root := (t.first root) ▸ domain_size sz truth g.m
  have stages : (fun j : Fin (g.m+1) => t'.stage j (t'.atLevel root j)) =
      (fun j : Fin (g.m+1) => t.stage j (t.atLevel root j)) := by
    funext j
    rw [level_eq pr sz ok le sub (Nat.le_of_lt_succ j.isLt),Trial.stage,Trial.stage,
      fit_eq sz ok le j (domain_size sz truth j)]
    rfl
  exact congrArg₂ (fun xs ps => EndpointDomain.Data.mk g.R g.order xs (readout ps (launch q)))
    (congrArg List.ofFn stages) (fit_eq sz ok le g.m top)

end ThreeBody.EndpointDiscovery.Request

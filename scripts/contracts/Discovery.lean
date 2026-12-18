import Endpoints
import ThreeBody.EndpointLabels
import ThreeBody.EndpointLocal
import ThreeBody.EndpointTrials
import ThreeBody.EndpointMonomials
import ThreeBody.EndpointRecordLog
import ThreeBody.EndpointRequestSearch
import ThreeBody.EndpointSignSearch
import ThreeBody.EndpointSignCost
import ThreeBody.EndpointSignParameters
import ThreeBody.EndpointMeshTime
import ThreeBody.EndpointDistanceGap
import ThreeBody.EndpointShortest
import ThreeBody.EndpointOneTime
import ThreeBody.EndpointRobustSize
import ThreeBody.EndpointBufferPeak
import ThreeBody.EndpointPatternCount
import ThreeBody.EndpointHullLocal
import ThreeBody.EndpointRelative
import ThreeBody.EndpointRestrictedScan
import ThreeBody.EndpointEllipse
import ThreeBody.BlockLaunchCost

namespace Review
open ThreeBody BlockCheck EndpointDomain EndpointDiscovery

theorem physical_features {b H : ℕ} (m : Monomials b) (u : Tile)
    (box : ∀ x, u.contains x → ‖x‖ ≤ (m.K:ℝ))
    (P : MvPolynomial BlockArc.Physical ℝ) (degree : P.totalDegree ≤ m.D)
    (size : ∀ e, |P.coeff e| ≤ 2^H) :
    m.features.RegularOn u ∧ ∃ f : Functional b, (∀ i, |f (Pi.single i 1)| ≤ 2^H) ∧
      ∀ x, f (m.features.φ x) = MvPolynomial.eval (fun i => x i / (m.K:ℝ)) P :=
  ⟨m.regular box,m.functional P,m.represent degree size⟩

-- No grid, motion witness, gain or real-test correctness hypothesis.
-- First success is a mathematical index, not a runtime guarantee.
theorem discovery_domain (q : Query) :
    (∃ x v, motion (fun i => q.m i) (fun i k => q.x i k) (fun i k => q.v i k) q.T x v) ↔
      ∃ j, (∀ i < j, ¬ Pass q (Mesh.trial truth q i)) ∧ Pass q (Mesh.trial truth q j) ∧
        predicts q (Mesh.trial truth q j).answer := by
  constructor
  · rintro ⟨x,v,h⟩
    obtain ⟨j,miss,ok,_⟩ := (Mesh.first q truth truth_exact).mp ⟨x,v,(arc ..).mpr h⟩
    exact ⟨j,miss,ok,domains _ _ ok⟩
  · rintro ⟨_,_,_,x,v,h,_⟩
    exact ⟨x,v,h⟩

-- Spell out the margin assumptions independently: adding a success,
-- selector, label or trajectory premise to Promise must break this check.
theorem from_margins {b c n : ℕ} (g : Grid b c n) (q : Query)
    (C W : ℕ → Set EndpointForms.State) (A : ℕ → EndpointForms.State → EndpointForms.State)
    (L : ℝ) (test : Test) (truthful : Exact test)
    (mass : ∀ i, 0 < q.m i)
    (apart : ∀ i j, i ≠ j → 0 < q.square i j)
    (step : BlockLearn.Cell.Safe q.m (q.T / 2^g.m) g.R)
    (size : (g.R:ℝ) ≤ 2^g.B)
    (room : ∀ x ∈ W 0, PredictionTarget.Regular (inflate x) ∧ ‖inflate x‖+1 ≤ (g.R:ℝ))
    (cell : ∀ x ∈ W 0, A 0 x =
      EndpointForms.view (PredictionTarget.realStep q.m (q.T / 2^g.m) (inflate x)))
    (flow : ∀ j < g.m, ∀ x ∈ W (j+1), A (j+1) x = A j (A j x))
    (nest : ∀ j < g.m, W (j+1) ⊆ W j)
    (collar : ∀ j ≤ g.m, ∀ x ∈ C j, ∀ y, dist y x ≤ g.r 0 → y ∈ W j)
    (middle : ∀ j < g.m, ∀ x ∈ W (j+1), ∀ y, dist y (A j x) ≤ g.r 0 → y ∈ W j)
    (one : 1 ≤ L)
    (gain : ∀ j < g.m, ∀ x ∈ W j, ∀ y ∈ W j, dist x y ≤ 4*g.r g.m →
      dist (A j x) (A j y) ≤ L * dist x y)
    (scale : ∀ j < g.m, 8*L*g.r j ≤ g.r (j+1))
    (tail : (g.R:ℝ)*(1/2^g.order) ≤ g.r 0 / 8)
    (final : g.r g.m ≤ 1/(100*2^q.p))
    (reserve : 1000*((b:ℝ)+1)*(L+1)*
      ((32*((b:ℝ)+1)*(L+1))^g.m * (1/2^g.bits)) ≤ g.r 0)
    (mapBox : ∀ i, g.maps.RegularOn (g.tile i))
    (guardBox : ∀ i, g.guards.RegularOn (g.tile i))
    (cover : ∀ j ≤ g.m, ∀ x ∈ W j, ∃ i, (g.tile i).contains x)
    (outer : ∀ j < g.m, ∀ x ∈ g.enlarged C A j, ∃ i, (g.tile i).contains x)
    (width : ∀ j ≤ g.m, ∀ i k, ∃ P : Functional b, Height P g.F ∧
      ∀ x ∈ W j, (g.tile i).contains x → |P (g.maps.φ x) - A j x k| ≤ 1/2^g.bits)
    (sep : ∀ j < g.m, ∀ i, (∃ y ∈ g.enlarged C A j, (g.tile i).contains y) →
      ∀ x ∉ C j, (g.tile i).contains x → ∃ P : Functional c, Height P g.H ∧
        (∀ y ∈ g.enlarged C A j, (g.tile i).contains y → |P (g.guards.φ y)| ≤ 1) ∧
        6*c+1 < |P (g.guards.φ x)|)
    (D : EndpointForms.Mask)
    (root : EndpointForms.region D ⊆ C g.m)
    (launch : (fun i => EndpointRelation.start q (.inl i)) ∈ EndpointForms.region D) :
    let data := g.record test q D
    data.stages.length = g.m + 1 ∧ Pass q data ∧ predicts q data.answer := by
  have h : g.Promise q C W A L := ⟨mass,apart,step,size,room,cell,flow,nest,collar,middle,
    one,gain,scale,tail,final,reserve,mapBox,guardBox,cover,outer,width,sep⟩
  have pass := h.construct truthful root launch
  exact ⟨List.length_ofFn,pass,domains _ _ pass⟩

-- One polynomial for all signed queries. Neither the derived guard precision
-- nor the feature count nor any measure of the hidden sets is an argument.
open EndpointForms Storage in
open BlockLearn (Bits) in
theorem record_size :
    ∃ P : Polynomial ℕ, ∀ (b c n h : ℕ) (g : Grid b c n) (q : Query)
      (f : Monomials b) (u : Monomials c) (C W : Carriers) (A : Maps) (L : ℝ) (test : Test),
      g.Promise q C W A L → g.maps = f.features → g.guards = u.features →
      Bits h f.K → Bits h u.K →
      (∀ i k, Bits h ((g.tile i).center k)) → (∀ i, Bits h (g.tile i).radius) →
      (∀ i x, (g.tile i).contains x → ‖x‖ ≤ (f.K:ℝ)) →
      (∀ i x, (g.tile i).contains x → ‖x‖ ≤ (u.K:ℝ)) →
      (∀ i, Bits h (launch q i)) → (∀ j ≤ g.m, Bits h (g.radius j)) →
      Bits h g.R → Exact test → view (EndpointRelation.start q) ∈ C g.m →
      let d := g.record test q (seed (launch q))
      (recordWire.put d).length ≤ P.eval (h+f.D+u.D+n+g.m+g.order+g.B+g.bits+g.F+g.H) ∧
      (∀ tail, recordWire.get (recordWire.put d ++ tail) = (d,tail)) ∧
      Pass q d ∧ predicts q d.answer := by
  obtain ⟨P,hP⟩ := Storage.polynomial
  refine ⟨P,?_⟩
  intro b c n h g q f u C W A L test pr maps guards fk uk center rad box outer input r R ok init
  have sz : Layout g q f u h := ⟨maps,guards,fk,uk,fun i => ⟨center i,rad i⟩,box,outer,input,r,R⟩
  obtain ⟨bound,parse,pass,_⟩ := hP pr sz ok init
  exact ⟨bound,parse,pass,domains _ _ pass⟩

-- All slots through the first capped hit. Retained payloads only:
-- there is no assumption that an earlier trial met the geometric promise.
open Storage in
theorem retained_bits (q : Query) (verify : Data → Bool)
    (checker : ∀ d, verify d = true ↔ Pass q d)
    (x v : History)
    (h : motion (fun i => q.m i) (fun i k => q.x i k) (fun i k => q.v i k) q.T x v) :
    ∃ i, Mesh.capped verify q i truth = none ∧
      Mesh.capped verify q (i+1) truth = some (Mesh.trial truth q i) ∧
      predicts q (Mesh.trial truth q i).answer ∧
      Questions (∑ j ∈ Finset.range (i+1), Mesh.charge j) (Mesh.history q (i+1)) ∧
      (recordWire.list.list.put (Mesh.history q (i+1) truth)).length ≤
        i+1+1 + ∑ j ∈ Finset.range (i+1), (Mesh.limit q j + 2) := by
  obtain ⟨i,miss,hit,pass,_⟩ :=
    Mesh.capped_success q truth truth_exact verify checker ⟨x,v,(arc ..).mpr h⟩
  exact ⟨i,miss,hit,domains _ _ pass,Mesh.history_queries ..,Mesh.history_bits ..⟩

namespace Requests
open Request Storage BlockLearn.Binary

-- The real decision input has a fixed arity; strict violations are
-- disjoined and the temporary middle is a union, including its source.
theorem packet_meaning (V : Source) (w : Option EndpointForms.Row) (u : Tile) :
    let r := packet V w u
    (∀ tail, Request.wire.get (Request.wire.put r ++ tail) = (r,tail)) ∧
    ((∃ x y : BlockArc.Z, (EndpointRelation.holds r.1.1 y y ∨ EndpointRelation.holds r.1.2 x y) ∧
      (∀ p ∈ r.2.1, 0 ≤ atTarget p y) ∧ ∃ p ∈ r.2.2, 3 < |atTarget p y|) ↔
      ∃ z ∈ V.wanted w, u.contains z) :=
  ⟨Request.wire.parse _,Request.compile ..⟩

-- A single polynomial before the trial data. No accuracy requirement
-- outside the request cap. Check both the oracle tree and the actual
-- list of wire messages sufficient to reproduce the result.
theorem polynomial_services (P Q : Polynomial ℕ) :
    ∃ R : Polynomial ℕ, ∀ (b c n h : ℕ) (g : Grid b c n) (q : Query)
      (f : Monomials b) (u : Monomials c) (pay audit : Tape → ℕ),
      Layout g q f u h →
      (∀ r, pay (Request.wire.put r) ≤ P.eval (Request.wire.put r).length) →
      (∀ q d, audit (checkWire.put (q,d)) ≤ Q.eval (checkWire.put (q,d)).length) →
      let cap := ceiling g h f.D u.D
      let bound := R.eval (query.len q + (h+f.D+u.D+n+g.m+g.order+g.B+g.bits+g.F+g.H))
      cap ≤ bound ∧ Paid pay bound (build g q cap) ∧
      ∀ (C W : Carriers) (A : Maps) (L : ℝ) (solve : Solver),
        g.Promise q C W A L →
        (∀ r, (Request.wire.put r).length ≤ cap → (solve (Request.wire.put r) = true ↔ Feasible r)) →
        EndpointForms.view (EndpointRelation.start q) ∈ C g.m →
        let d := build g q cap solve
        d = g.record truth q (EndpointForms.seed (EndpointForms.launch q)) ∧
        (checkWire.put (q,d)).length + 1 + audit (checkWire.put (q,d)) ≤ bound ∧
        predicts q d.answer ∧
        ∃ xs : List Packet,
          (xs.map fun r => (Request.wire.put r).length + 1 + pay (Request.wire.put r)).sum ≤ bound ∧
          ∀ other, (∀ r ∈ xs, other (Request.wire.put r) = solve (Request.wire.put r)) →
            build g q cap other = d := by
  obtain ⟨R,all⟩ := Request.uniform P Q
  refine ⟨R,?_⟩
  intro b c n h g q f u pay audit sz rate prices
  obtain ⟨cap,tree,good⟩ := all (pay := pay) (audit := audit) sz rate prices
  refine ⟨cap,tree,?_⟩
  intro C W A L solve pr ok initial
  obtain ⟨check,pass,_⟩ := good (solve := solve) pr ok initial
  exact ⟨Request.same pr sz ok le_rfl initial,check,domains _ _ pass,tree.transcript solve⟩

-- The physical conclusion on a hit needs no solver assumption.
theorem checked (q : Query) (n : ℕ) (solve check : Solver) (d : Data)
    (valid : ∀ a b, check (checkWire.put (a,b)) = true ↔ Pass a b)
    (hit : Request.scan q n solve check = some d) : predicts q d.answer := by
  have yes : Request.verify check q d = true := List.find?_some hit
  exact domains _ _ ((valid _ _).mp yes)

theorem search (q : Query) (x v : History)
    (h : motion (fun i => q.m i) (fun i k => q.x i k) (fun i k => q.v i k) q.T x v)
    (solve check : Solver) (pay audit : Tape → ℕ) (P Q : Polynomial ℕ)
    (ok : ∀ i r, (Request.wire.put r).length ≤ capAt q i →
      (solve (Request.wire.put r) = true ↔ Feasible r))
    (valid : ∀ a b, check (checkWire.put (a,b)) = true ↔ Pass a b)
    (rate : Rate pay P) (prices : CheckRate audit Q) :
    ∃ i, Request.scan q i solve check = none ∧
      Request.scan q (i+1) solve check = some (attempt q solve i) ∧
      predicts q (attempt q solve i).answer ∧
      Paid pay (∑ j ∈ Finset.range (i+1), Mesh.charge j *
        (capAt q j + 1 + P.eval (capAt q j))) (Request.log q (i+1)) ∧
      ((Request.log q (i+1) solve).flatten.map (checkFee audit q)).sum ≤
        ∑ j ∈ Finset.range (i+1), allowance Q (query.len q + Mesh.limit q j) := by
  obtain ⟨i,miss,hit,pass,_,tree,checks,_⟩ := Request.success q (solve := solve) (check := check)
    ok valid rate prices ⟨x,v,(arc ..).mpr h⟩
  exact ⟨i,miss,hit,domains _ _ pass,tree,checks⟩

theorem classical_domain (q : Query) :
    (∃ x v, motion (fun i => q.m i) (fun i k => q.x i k) (fun i k => q.v i k) q.T x v) ↔
      ∃ i, Request.scan q i classicalSolver classicalCheck = none ∧
        Request.scan q (i+1) classicalSolver classicalCheck = some (attempt q classicalSolver i) ∧
        predicts q (attempt q classicalSolver i).answer := by
  constructor
  · rintro ⟨x,v,h⟩
    obtain ⟨i,miss,hit,pass⟩ := (Request.domain_iff q).mp ⟨x,v,(arc ..).mpr h⟩
    exact ⟨i,miss,hit,domains _ _ pass⟩
  · rintro ⟨_,_,_,x,v,h,_⟩
    exact ⟨x,v,h⟩

end Requests

namespace IntegerSigns
open BlockArc BlockLearn.Binary

-- Independently interpret the only allowed predicates over three states.
-- There is no constructor for a hidden real predicate or a launch radical.
def eval (v : Fin 3 → Coord → ℝ) : Signs.Formula → Prop
  | .atom p => 0 ≤ MvPolynomial.eval (Function.uncurry v) (p.map (Int.castRingHom ℝ))
  | .both a b => eval v a ∧ eval v b
  | .neg a => ¬ eval v a

private theorem agrees (a : Signs.Formula) :
    (∃ v, eval v a) ↔ Signs.Sat a := by
  apply exists_congr
  intro v
  induction a <;> simp_all [eval,Signs.meaning]

theorem reductions (q : Query) (d : Data) (r : Request.Packet) :
    (∀ a tail, Signs.wire.get (Signs.wire.put a ++ tail) = (a,tail)) ∧
    ((∃ v, eval v (Signs.question r)) ↔ Request.Feasible r) ∧
    ((∃ v, eval v (Signs.violation q d)) ↔ ¬ Pass q d) :=
  ⟨Signs.wire.parse,(agrees _).trans (Signs.question_iff r),
    (agrees _).trans (Signs.violation_iff q d)⟩

theorem clear (p : MvPolynomial (Fin 3 × Coord) ℚ) (h D : ℕ) (deg : p.totalDegree ≤ D)
    (size : ∀ e, (p.coeff e).num.natAbs ≤ 2^h ∧ (p.coeff e).den ≤ 2^h) :
    let n := p.support.card
    (Signs.clear p).support = p.support ∧
    (∀ e, ((Signs.clear p).coeff e).natAbs ≤ 2^(h*n)) ∧
    (Signs.wire.put (.atom (Signs.clear p))).length ≤ 4+(n+1+n*(63*(D+1)+(2*(h*n)+4))) := by
  have height : ∀ e, BlockLearn.Bits h (p.coeff e) := fun e => ⟨(size e).1,(size e).2⟩
  exact ⟨Signs.support_clear p,Signs.clear_size p height,
    Signs.atom_size (p := p) ⟨deg,height⟩ le_rfl⟩

theorem single (q : Query) (oracle : Tape → Bool)
    (ok : ∀ a, oracle (Signs.wire.put a) = true ↔ ∃ v, eval v a) :
    ((∃ i d, Signs.run q i oracle = some d) ↔
      ∃ x v, motion (fun i => q.m i) (fun i k => q.x i k) (fun i k => q.v i k) q.T x v) ∧
    ∀ i d, Signs.run q i oracle = some d → predicts q d.answer := by
  have truth : Signs.Answers oracle := fun a => (ok a).trans (agrees a)
  rw [Signs.exists_iff q truth]
  refine ⟨⟨fun ⟨x,v,h⟩ => ⟨x,v,(arc ..).mp h⟩,fun ⟨x,v,h⟩ => ⟨x,v,(arc ..).mpr h⟩⟩,?_⟩
  intro i d hit
  exact Requests.checked q i (Signs.ask oracle) (Signs.check oracle) d (Signs.checker truth) hit

theorem replay (q : Query) (n : ℕ) (oracle : Tape → Bool) (pay : Tape → ℕ)
    (P Q : Polynomial ℕ)
    (disc : ∀ r, let xs := Signs.wire.put (Signs.question r)
                 xs.length + 1 + pay xs ≤ P.eval (Request.wire.put r).length)
    (check : ∀ a d, let xs := Signs.wire.put (Signs.violation a d)
                    xs.length + 1 + pay xs ≤ Q.eval (Request.checkWire.put (a,d)).length) :
    ∃ xs : List Signs.Formula,
      (xs.map fun a => (Signs.wire.put a).length + 1 + pay (Signs.wire.put a)).sum ≤
        Request.solverCost q P n + Request.checkCost q Q n ∧
      ∀ other, (∀ a ∈ xs, other (Signs.wire.put a) = oracle (Signs.wire.put a)) →
        Signs.run q n other = Signs.run q n oracle :=
  Signs.transcript q n oracle (pay := pay) ⟨disc,check⟩

-- One grid for the collected jet, with no small-step assumption.
theorem common (q : Query) (d : Data) (i : Coord) :
    let h := q.T / 2^(d.stages.length-1)
    let b := h.den * ∏ j, (q.m j).den
    ∀ e, ((Signs.series q d i).coeff e).den ∣ d.order.factorial * b^d.order :=
  Signs.series_grid q d i

-- Both expanded messages, with no promise, admission or solver hypothesis.
theorem expansion :
    ∃ S : Polynomial ℕ,
      (∀ r, (Signs.wire.put (Signs.question r)).length ≤ S.eval (Request.wire.put r).length) ∧
      ∀ q d, (Signs.wire.put (Signs.violation q d)).length ≤
        S.eval (query.put q ++ Storage.recordWire.put d).length :=
  Signs.expansion

-- Charge only the solver in terms of its own integer input. All earlier
-- attempts, both requests and replies, must fit the same two sums.
theorem priced (P : Polynomial ℕ) :
    ∃ Q : Polynomial ℕ, ∀ (pay : Tape → ℕ),
      (∀ a, pay (Signs.wire.put a) ≤ P.eval (Signs.wire.put a).length) →
      ∀ (q : Query) (n : ℕ) (oracle : Tape → Bool),
        ∃ xs : List Signs.Formula,
          (xs.map fun a => (Signs.wire.put a).length + 1 + pay (Signs.wire.put a)).sum ≤
            (∑ j ∈ Finset.range n, Mesh.charge j *
              (Request.capAt q j + 1 + Q.eval (Request.capAt q j))) +
            ∑ j ∈ Finset.range n, (query.len q + Mesh.limit q j + 1 +
              Q.eval (query.len q + Mesh.limit q j)) ∧
          ∀ other, (∀ a ∈ xs, other (Signs.wire.put a) = oracle (Signs.wire.put a)) →
            Signs.run q n other = Signs.run q n oracle := by
  obtain ⟨Q,hQ⟩ := Signs.rates P
  exact ⟨Q,fun pay rate q n oracle =>
    Signs.transcript q n oracle (hQ (pay := pay) rate)⟩

theorem promised :
    ∃ R : Polynomial ℕ, ∀ (b c n h : ℕ) (g : Grid b c n) (q : Query)
      (f : Monomials b) (u : Monomials c) (oracle : Tape → Bool),
      Storage.Layout g q f u h →
      let d := fun o => Request.build g q (Request.ceiling g h f.D u.D) (Signs.ask o)
      let bound := R.eval (query.len q + (h+f.D+u.D+n+g.m+g.order+g.B+g.bits+g.F+g.H))
      ∃ xs : List Signs.Formula,
        let bits := (xs.map fun a => (Signs.wire.put a).length + 1).sum
        bits ≤ bound ∧
        (∀ other, (∀ a ∈ xs, other (Signs.wire.put a) = oracle (Signs.wire.put a)) →
          d other = d oracle) ∧
        ∀ (C W : Carriers) (A : Maps) (L : ℝ), g.Promise q C W A L →
          (∀ a, oracle (Signs.wire.put a) = true ↔ ∃ v, eval v a) →
          EndpointForms.view (EndpointRelation.start q) ∈ C g.m →
          bits + ((Signs.wire.put (Signs.violation q (d oracle))).length + 1) ≤ bound ∧
          predicts q (d oracle).answer := by
  obtain ⟨R,hR⟩ := Signs.uniform 0
  refine ⟨R,?_⟩
  intro b c n h g q f u oracle sz
  obtain ⟨xs,le,same,good⟩ := hR (pay := fun _ => 0) sz (fun _ => Nat.zero_le _) oracle
  refine ⟨xs,le,same,?_⟩
  intro C W A L pr ok start
  obtain ⟨cost,pass,_⟩ := good pr (fun a => (ok a).trans (agrees a)) start
  exact ⟨cost,domains _ _ pass⟩

theorem elimination_input (a : Signs.Formula) :
    let k := (Signs.wire.put a).length
    (Signs.code a).length ≤ k ∧ ∀ z ∈ Signs.code a, z.2.2.support.card ≤ k ∧
      z.2.2.totalDegree ≤ 63*k ∧ ∀ e, (z.2.2.coeff e).natAbs.size ≤ k :=
  Signs.parameters a

-- Spell out the same fixed-date rescaling and require actual success,
-- rather than an implication that could hold on nonterminating inputs.
def scaled (q : Query) (n : ℕ) : Query :=
  ⟨fun i => q.m i / (2^n)^3,fun i k => q.x i k / 2^n,
    fun i k => q.v i k / 2^n,q.T,q.p⟩

theorem counterexample (q : Query) (x v : History)
    (h : motion (fun i => q.m i) (fun i k => q.x i k) (fun i k => q.v i k) q.T x v)
    (P : Polynomial ℕ) :
    ∃ oracle : Tape → Bool, (∀ a, oracle (Signs.wire.put a) = true ↔ ∃ z, eval z a) ∧
      ∀ᶠ n : ℕ in Filter.atTop, let u := scaled q n
        (query.put u).length ≤ 22*(4*((query.put q).length+n*3)+7)+(q.p+1) ∧
        (∃ i d, Signs.run u i oracle = some d) ∧
        ∀ i d, Signs.run u i oracle = some d →
          P.eval (query.put u).length < i ∧
          i ≤ (Storage.recordWire.list.list.put (Request.log u i (Signs.ask oracle))).length := by
  obtain ⟨o,ho⟩ := Signs.semantic_oracle
  refine ⟨o,fun a => (ho a).trans (agrees a).symm,?_⟩
  filter_upwards [Mesh.obstruction q ⟨x,v,(arc ..).mpr h⟩ P] with n cost
  exact ⟨Mesh.linear q n,cost o ho⟩

-- One list of possible inequalities, including arbitrary distractors.
-- Neither the DNF rows nor the answer can occur as learner inputs.
theorem dictionary (q : Query) (m : ℕ) (R : ℚ) (order : ℕ)
    (ps : List Storage.SignPoly) (b fuel : ℕ) (o : Tape → Bool)
    (ok : ∀ a, o (Signs.wire.put a) = true ↔ ∃ v, eval v a)
    (enough : 2*(m+1)*(Patterns.realized ps).card < fuel)
    (e : Data) (pass : Pass q e) (depth : e.stages.length-1 = m)
    (rad : e.R = R) (deg : e.order = order)
    (uses : ∀ t ∈ e.stages, ∀ r ∈ t.1 ++ t.2, ∀ p ∈ r, p ∈ ps)
    (small : ∀ i, (e.answer i).num.natAbs ≤ 2^b ∧ (e.answer i).den ≤ 2^b) :
    ∃ d, Patterns.solve ⟨m,R,order,ps⟩ q b fuel o = some d ∧ Pass q d ∧
      predicts q d.answer ∧ d.stages.length = m+1 ∧
      (∀ j ≤ m, ∀ x, domain d j x → domain e j x) ∧
      (∀ j ≤ m, ∀ x y, link d j x y → link e j x y) := by
  have truth : Signs.Answers o := fun a => (ok a).trans (agrees a)
  let c : Patterns.Plan := ⟨m,R,order,ps⟩
  have fit : Patterns.Fits c e := by
    refine ⟨depth,rad,deg,fun k _ r hr => ?_⟩
    unfold Patterns.field at hr
    cases eq : e.stages[k.1]? with
    | none => simp [eq] at hr
    | some t =>
      apply uses _ (List.mem_of_getElem? eq)
      simp only [eq,Option.getD_some] at hr
      split at hr
      · exact List.mem_append_right _ hr
      · exact List.mem_append_left _ hr
  obtain ⟨hit,found,least⟩ := Patterns.success (c := c) (b := b) (fuel := fuel) truth enough fit pass
    (fun i => ⟨(small i).1,(small i).2⟩)
  refine ⟨_,hit,found,domains _ _ found,?_,?_,?_⟩
  · simp [Patterns.candidate,Patterns.Plan.data,c]
  · simpa only [Patterns.candidate,Patterns.depth,c] using least.dom
  · simpa only [Patterns.candidate,Patterns.depth,c] using least.rel

theorem dictionary_price :
    ∃ W S : Polynomial ℕ, ∀ (c : Patterns.Plan) (q : Query) (b fuel : ℕ),
      let k := (query.put q).length + ((Wire.rat.put c.R).length + (c.order+1 +
        (c.m + (Storage.polyWire.list.put c.signs).length +
          ((Wire.rat.indexed Storage.physical).put 0).length + fuel))) + 18*(4*(3*b+2)+7)
      let n := fuel*(2*(c.m+1)+c.signs.length) + (18*(2*(2*(2*b+2)+2)+2*(3*b+2))+1)
      Patterns.Reads (W.eval k) n (Patterns.solve c q b fuel) ∧
      ∀ o, (query.put q).length + (Storage.recordWire.put
        (Patterns.candidate c q o b fuel)).length ≤ S.eval k := by
  refine ⟨Patterns.messages,Patterns.expanded,fun c q b fuel => ?_⟩
  obtain ⟨tree,out⟩ := Patterns.solve_cost c q b fuel
  refine ⟨tree,fun o => ?_⟩
  have h := out o
  rw [Request.checkWire,Wire.pair_len] at h
  exact h

-- No radius, depth, jet order, answer, grouping, or shortest length
-- passed to the scan. Every earlier index and size cap is included.
theorem vocabulary (q : Query) (v : ℕ → List Storage.SignPoly)
    (n : ℕ) (o : Tape → Bool) (ok : ∀ a, o (Signs.wire.put a) = true ↔ ∃ z, eval z a)
    (d : Data) (pass : Pass q d) (j : ℕ) (idx : j ≤ n)
    (uses : ∀ t ∈ d.stages, ∀ r ∈ t.1 ++ t.2, ∀ p ∈ r, p ∈ v j)
    (words : (Storage.polyWire.list.put (v j)).length ≤ n)
    (size : (Storage.recordWire.put d).length ≤ n)
    (fuel : 2*(d.stages.length-1+1)*(Patterns.realized (v j)).card < n) :
    ∃ e, Patterns.scan q v n o = some e ∧ Pass q e ∧ predicts q e.answer := by
  have truth : Signs.Answers o := fun a => (ok a).trans (agrees a)
  obtain ⟨e,hit,good,_⟩ := Patterns.recover (v := v) truth pass (j := j) uses idx words size fuel
  exact ⟨e,hit,good,domains q e good⟩

theorem vocabulary_size (q : Query) (d : Data) (ok : Pass q d) :
    let s := sInf {i | ∃ e, Pass q e ∧ (Storage.recordWire.put e).length = i}
    ∃ e ps, Pass q e ∧ (Storage.recordWire.put e).length = s ∧
      (∀ t ∈ e.stages, ∀ r ∈ t.1 ++ t.2, ∀ p ∈ r, p ∈ ps) ∧
      (Storage.polyWire.list.put ps).length ≤ s :=
  Patterns.shortest_cover ok

theorem vocabulary_price (P : Polynomial ℕ) :
    ∃ W N S : Polynomial ℕ, ∀ (q : Query) (v : ℕ → List Storage.SignPoly) (n : ℕ),
      let k := (query.put q).length+n
      Patterns.Reads (W.eval k) (N.eval k) (Patterns.scan q v n) ∧
      (∀ o d, Patterns.scan q v n o = some d → (Storage.recordWire.put d).length ≤ S.eval k) ∧
      ∀ (pay : Tape → ℕ), (∀ a, pay (Signs.wire.put a) ≤ P.eval (Signs.wire.put a).length) →
      ∀ o, ∃ xs : List Signs.Formula,
        (xs.map fun a => (Signs.wire.put a).length + 1 + pay (Signs.wire.put a)).sum ≤
          N.eval k * (W.eval k + 1 + P.eval (W.eval k)) ∧
        ∀ other, (∀ a ∈ xs, other (Signs.wire.put a) = o (Signs.wire.put a)) →
          Patterns.scan q v n other = Patterns.scan q v n o := by
  obtain ⟨W,N,S,h⟩ := Patterns.uniform
  exact ⟨W,N,S,fun q v n => ⟨(h q v n).1,(h q v n).2,
    fun pay rate o => (h q v n).1.transcript (pay := pay) (P := P) rate o⟩⟩

-- All finite families, with weak signs, including zero polynomials.
theorem weak_signs {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β]
    (p : β → MvPolynomial ι ℝ) (x : α → ι → ℝ)
    (sep : ∀ a b, (∀ j, 0 ≤ MvPolynomial.eval (x a) (p j) ↔
      0 ≤ MvPolynomial.eval (x b) (p j)) → a = b) :
    Fintype.card α ≤ (3 + 2 * ∑ j, (p j).totalDegree) ^ Fintype.card ι :=
  SignCount.weak_bound p x sep

theorem weak_wire (ps : List Storage.SignPoly) :
    (Patterns.realized ps).card ≤ (3 + 2 * (Storage.polyWire.list.put ps).length)^42 :=
  Patterns.pattern_bound ps

def height (k : ℕ) (r : ℚ) := r.num.natAbs ≤ 2^k ∧ r.den ≤ 2^k

-- No bound on the witness's row count, expanded length or number of
-- realizable patterns. The cap is not an input to the unbounded search.
theorem first_prefix :
    ∃ W N S : Polynomial ℕ, ∀ (q : Query) (v : ℕ → List Storage.SignPoly)
      (o : Tape → Bool), (∀ a, o (Signs.wire.put a) = true ↔ ∃ z, eval z a) →
      ∀ (j k : ℕ) (d : Data), Pass q d → j ≤ k → (Storage.polyWire.list.put (v j)).length ≤ k →
      (∀ t ∈ d.stages, ∀ r ∈ t.1 ++ t.2, ∀ p ∈ r, p ∈ v j) →
      d.stages.length-1 ≤ k → d.order ≤ k → height k d.R → (∀ i, height k (d.answer i)) →
      let u := (query.put q).length + k
      ∃ n ≤ k + 2*(k+1)*(3+2*k)^42 + 1, (∀ i < n, Patterns.scan q v i o = none) ∧
        Patterns.Reads (W.eval u) (N.eval u) (Patterns.scan q v n) ∧
        ∃ e, Patterns.scan q v n o = some e ∧ (Storage.recordWire.put e).length ≤ S.eval u ∧
          Pass q e ∧ predicts q e.answer := by
  obtain ⟨W,N,S,first⟩ := Patterns.first_acceptance
  refine ⟨W,N,S,?_⟩
  intro q v o ok j k d pass idx len uses dep ord rad ans u
  have truth : Signs.Answers o := fun a => (ok a).trans (agrees a)
  have cover : Patterns.CoverAt v j k d :=
    ⟨idx,len,uses,dep,ord,⟨rad.1,rad.2⟩,fun i => ⟨(ans i).1,(ans i).2⟩⟩
  obtain ⟨n,le,miss,tree,e,hit,size,good,_⟩ := first truth pass cover
  refine ⟨n,?_,miss,tree,e,hit,size,good,domains q e good⟩
  simpa only [Patterns.scanBudget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_one,Polynomial.eval_X,Polynomial.eval_ofNat] using le

theorem prefix_source (q : Query) (v : ℕ → List Storage.SignPoly) (o : Tape → Bool)
    (ok : ∀ a, o (Signs.wire.put a) = true ↔ ∃ z, eval z a) (n : ℕ) (d : Data)
    (hit : Patterns.scan q v n o = some d) :
    Pass q d ∧ ∃ j ≤ n, (Storage.polyWire.list.put (v j)).length ≤ 3*n+2 ∧
      (∀ t ∈ d.stages, ∀ r ∈ t.1 ++ t.2, ∀ p ∈ r, p ∈ v j) ∧
      d.stages.length-1 ≤ 3*n+2 ∧ d.order ≤ 3*n+2 ∧
      height (3*n+2) d.R ∧ ∀ i, height (3*n+2) (d.answer i) := by
  have truth : Signs.Answers o := fun a => (ok a).trans (agrees a)
  obtain ⟨pass,j,le,c⟩ := Patterns.cover_of_hit truth hit
  exact ⟨pass,j,le,c.size,c.uses,c.depth,c.order,⟨c.radius.num,c.radius.den⟩,
    fun i => ⟨(c.answer i).num,(c.answer i).den⟩⟩

-- No vocabulary, membership query, exact flow or separator selector.
-- Even the geometric hypotheses use only the unpowered polynomials.
noncomputable def value (r : ℕ) (x y : Z) (P : MvPolynomial (Coord ⊕ Coord) ℝ) :=
  MvPolynomial.eval (fun j => Sum.elim x y j / 2^r) P

theorem from_separators :
    ∃ W C S : Polynomial ℕ, ∀ (q : Query) (o : Tape → Bool),
      (∀ f, o (Signs.wire.put f) = true ↔ ∃ z, eval z f) →
      ∀ (m r t D H N h : ℕ) (A E : ℕ × Bool → Z → Z → Prop) (z : Answer),
      (∀ i, 0 < q.m i) → (∀ i j, i ≠ j → 0 < q.square i j) →
      BlockLearn.Cell.Safe q.m (q.T/2^m) ((2:ℝ)^r) →
      (∀ i, height h (z i)) → 0 < N →
      (∀ l x y, A l x y → ‖x‖ ≤ 2^r ∧ ‖y‖ ≤ 2^r) →
      (∀ l x y, valid y → (l.2 = false → x = y) → ¬ E l x y →
        ∃ P : MvPolynomial (Coord ⊕ Coord) ℝ, P.totalDegree ≤ D ∧
          (∑ e ∈ P.support, |P.coeff e|) ≤ 2^H ∧
          (∀ u v, A l u v → |value r u v P| ≤ 1) ∧
          1+1/(N:ℝ) < |value r x y P|) →
      A (m,false) (EndpointRelation.start q) (EndpointRelation.start q) →
      (∀ x, valid x → E (0,false) x x → ‖x‖+1 ≤ 2^r) →
      (∀ j < m, ∀ x, valid x → E (j+1,false) x x → A (j,false) x x) →
      (∀ j < m, ∀ x y, valid x → valid y → E (j+1,false) x x → E (j,true) x y →
        A (j,false) y y) →
      (∀ j < m, ∀ x y w, valid x → valid y → valid w → E (j+1,false) x x →
        E (j,true) x y → E (j,true) y w → A (j+1,true) x w) →
      (∀ x y, valid x → E (0,false) x x → valid y →
        (∀ i, |(∑ l ∈ Finset.range (t+1), MvPolynomial.eval x
          (BlockLearn.Cell.poly q.m (q.T/2^m) l i)) - y i| ≤ (2:ℝ)^r * (1/2^t)) →
        A (0,true) x y) →
      (∀ y, valid y → E (m,true) (EndpointRelation.start q) y →
        ∀ i, |y (.inl i) - (z i:ℝ)| ≤ 1/(10*2^q.p)) →
      let boost := N*(1024*(D+N+1))
      let b := m+r+t+boost*D+H*boost+h
      let u := (query.put q).length+b
      ∃ n ≤ b, (∀ i < n, Hull.scan q i o = none) ∧
        Patterns.Reads (W.eval u) (C.eval u) (Hull.scan q n) ∧
        ∃ d, Hull.scan q n o = some d ∧ (Storage.recordWire.put d).length ≤ S.eval u ∧
          Pass q d ∧ predicts q d.answer := by
  obtain ⟨W,C,S,first⟩ := Hull.first_acceptance
  refine ⟨W,C,S,?_⟩
  intro q o ok m r t D H N h A E z mass apart safe ans pos cube sep launch room nest mid join base last
  have truth : Signs.Answers o := fun a => (ok a).trans (agrees a)
  have small : ∀ i, BlockLearn.Bits h (z i) := fun i => ⟨(ans i).1,(ans i).2⟩
  have witness := Hull.witness (D₀ := D) (H := H) (E := E) mass apart safe small pos cube
    sep launch room nest mid join base last
  obtain ⟨n,le,miss,tree,d,hit,len,pass,_⟩ := first truth witness
  exact ⟨n,le,miss,tree,d,hit,len,pass,domains _ _ pass⟩

-- The same radius is spent independently at every premise. In
-- particular the two link centers can disagree at the midpoint.
theorem joint_buffer {q : Query} {d : Data} (ok : Pass q d) :
    let L := (query.put q).length +
      sInf {k | ∃ c, Pass q c ∧ (Storage.recordWire.put c).length = k}
    ∃ m ≤ L+15, ∃ r ≤ L+2, ∃ t ≤ 32769*L+262146, ∃ z : Answer,
      (∀ i, height L (z i)) ∧
      ∃ A E : ℕ × Bool → Z → Z → Prop,
      BlockLearn.Cell.Safe q.m (q.T/2^m) ((2:ℝ)^r) ∧
      (∀ l x y, A l x y → ‖x‖ ≤ 2^r ∧ ‖y‖ ≤ 2^r) ∧
      (∀ l x y u v, A l u v → dist x u ≤ 1/2^(t+m+2) → dist y v ≤ 1/2^(t+m+2) → E l x y) ∧
      (∀ l x y, valid y → (l.2 = false → x = y) → ¬ E l x y →
        ∃ P : MvPolynomial (Coord ⊕ Coord) ℝ, P.totalDegree ≤ 2 ∧
          (∑ e ∈ P.support, |P.coeff e|) ≤ 4 ∧
          (∀ u v, A l u v → |value r u v P| ≤ 1) ∧
          1+1/(2:ℝ)^(2*(t+m+2+r)+10) < |value r x y P|) ∧
      A (m,false) (EndpointRelation.start q) (EndpointRelation.start q) ∧
      (∀ x, valid x → E (0,false) x x → ‖x‖+1 ≤ 2^r) ∧
      (∀ j < m, ∀ x, valid x → E (j+1,false) x x → A (j,false) x x) ∧
      (∀ j < m, ∀ x y, valid x → valid y → E (j+1,false) x x → E (j,true) x y →
        A (j,false) y y) ∧
      (∀ j < m, ∀ x y w, valid x → valid y → valid w → E (j+1,false) x x →
        E (j,true) x y → E (j,true) y w → A (j+1,true) x w) ∧
      (∀ x y, valid x → E (0,false) x x → valid y →
        (∀ i, |(∑ l ∈ Finset.range (t+1), MvPolynomial.eval x
          (BlockLearn.Cell.poly q.m (q.T/2^m) l i)) - y i| ≤ (2:ℝ)^r * (1/2^t)) →
        A (0,true) x y) ∧
      (∀ y, valid y → E (m,true) (EndpointRelation.start q) y →
        ∀ i, |y (.inl i) - (z i:ℝ)| ≤ 1/(10*2^q.p)) := by
  obtain ⟨m,hm,r,hr,t,ht,z,bits,A,B,a⟩ := Buffer.shortest_joint ok
  let U := Buffer.targets A B
  let V := Buffer.allowed A B (BlockLearn.ulp (t+m+2))
  have box : ∀ l x y, U l x y → ‖x‖ ≤ 2^r ∧ ‖y‖ ≤ 2^r := by
    rintro ⟨j,_|_⟩ x y
    · rintro ⟨hx,rfl⟩
      exact ⟨a.boxD j x hx,a.boxD j x hx⟩
    · exact a.boxS j x y
  have extend : ∀ l x y u v, U l u v → dist x u ≤ BlockLearn.ulp (t+m+2) →
      dist y v ≤ BlockLearn.ulp (t+m+2) → V l x y := by
    rintro ⟨j,_|_⟩ x y u v huv dx dy
    · exact ⟨u,huv.1,dx⟩
    · exact ⟨u,v,huv,dx,dy⟩
  refine ⟨m,hm,r,hr,t,ht,z,fun i => ⟨(bits i).num,(bits i).den⟩,U,V,a.safe,box,extend,?_,
    ⟨a.launch,rfl⟩,a.room,fun j hj x vx hx => ⟨a.nest j hj x vx hx,rfl⟩,
    fun j hj x y vx vy hx hy => ⟨a.middle j hj x y vx vy hx hy,rfl⟩,a.join,a.base,a.last⟩
  intro l x y vy diag miss
  obtain ⟨P,deg,cost,bound,gap⟩ := Buffer.separate box extend l x y vy diag miss
  refine ⟨P,deg,cost.trans (by norm_num),bound,?_⟩
  unfold Buffer.inverseGap at gap
  push_cast at gap
  exact gap

theorem buffer_scan :
    ∃ W C S : Polynomial ℕ, ∀ (q : Query) (o : Tape → Bool),
      (∀ f, o (Signs.wire.put f) = true ↔ ∃ z, eval z f) →
      (∃ d, Pass q d) →
      let L := (query.put q).length +
        sInf {k | ∃ c, Pass q c ∧ (Storage.recordWire.put c).length = k}
      ∃ m ≤ L+15, ∃ r ≤ L+2, ∃ t ≤ 32769*L+262146,
        let N := 2^(2*(t+m+2+r)+10)
        let k := N*(1024*(2+N+1))
        let b := m+r+t+k*2+2*k+L
        let u := (query.put q).length+b
        ∃ n ≤ b, (∀ i < n, Hull.scan q i o = none) ∧
          Patterns.Reads (W.eval u) (C.eval u) (Hull.scan q n) ∧
          ∃ d, Hull.scan q n o = some d ∧ (Storage.recordWire.put d).length ≤ S.eval u ∧
            Pass q d ∧ predicts q d.answer := by
  obtain ⟨W,C,S,first⟩ := Hull.first_acceptance
  refine ⟨W,C,S,?_⟩
  rintro q o ok ⟨d,pass⟩
  obtain ⟨m,hm,r,hr,t,ht,w⟩ := Buffer.shortest_witness pass
  have truth : Signs.Answers o := fun a => (ok a).trans (agrees a)
  obtain ⟨n,le,miss,tree,e,hit,len,good,_⟩ := first truth w
  exact ⟨m,hm,r,hr,t,ht,n,le,miss,tree,e,hit,len,good,domains _ _ good⟩

theorem hull_local (q : Query) (mass : ∀ i, 0 < q.m i)
    (apart : ∀ i j, i ≠ j → 0 < q.square i j) (m : ℕ) :
    ∃ (r a : ℕ) (δ : ℝ), 0 < δ ∧ ∀ T : ℚ, |(T:ℝ)| < δ →
      ∀ o : Tape → Bool, (∀ f, o (Signs.wire.put f) = true ↔ ∃ z, eval z f) →
      let input := {q with T := T}
      (∃ d, Hull.run (Hull.grid m r a 0 a) input o a = some d ∧
        d.stages.length = m+1 ∧ Pass input d ∧ predicts input d.answer) ∧
      ∃ e, Hull.scan input a o = some e ∧ Pass input e ∧ predicts input e.answer := by
  obtain ⟨B,δ,hδ,locality⟩ := Hull.Affine.local_margin q mass apart m
  refine ⟨Hull.Affine.radius B m,Hull.Affine.order B m q.p,δ,hδ,?_⟩
  intro T ht o ok input
  have truth : Signs.Answers o := fun a => (ok a).trans (agrees a)
  obtain ⟨margin,small,witness⟩ := locality T ht
  obtain ⟨hit,pass,_⟩ := Hull.success truth margin small
  obtain ⟨e,win⟩ := Hull.recover truth witness
  have good := (Hull.accepted truth win).1
  exact ⟨⟨_,hit,by simp only [Hull.proposal,Hull.Job.data,Hull.grid,List.length_ofFn],
    pass,domains _ _ pass⟩,e,win,good,domains _ _ good⟩

-- One generator family before choosing any tables. The comparison
-- family can have any number of generators and a nonconstant matrix.
theorem relative (q : Query) (h : ℚ) (d b : ℕ) :
    Equations.rounds d ≤ (d+1)^21 ∧
    ∃ n ≤ (d+1)^21, ∃ g : Fin n → MvPolynomial Coord ℚ,
      (∀ i, (g i).totalDegree ≤ d) ∧
      (∀ x, Equations.zeroSet (Equations.learn q h d b) x ↔
        ∀ i, MvPolynomial.aeval x (g i) = 0) ∧
      ∀ c : Data, step q c = h →
        ((¬ ∃ v, eval v (Equations.check q c g)) ↔
          ∃ k, ∃ (f : Fin k → MvPolynomial Coord ℚ) (U : Fin k → Fin k → MvPolynomial Coord ℚ),
            (∀ i, (f i).totalDegree ≤ d) ∧ (∀ i j, (U i j).totalDegree ≤ b) ∧
            (∀ i, MvPolynomial.mkDerivation ℚ (Signs.vector q.m h) (f i) =
              ∑ j, U i j * f j) ∧
            Equations.Relative q c (fun x => ∀ i, MvPolynomial.aeval x (f i) = 0)) ∧
        ((¬ ∃ v, eval v (Equations.check q c g)) → predicts q c.answer) := by
  obtain ⟨n,small,g,deg,eq,works⟩ := Equations.uniform q h d b
  refine ⟨Equations.round_bound d,n,small,g,deg,eq,fun c e => ?_⟩
  subst h
  rw [agrees]
  refine ⟨(works c rfl).1,fun ok => ?_⟩
  obtain ⟨x,v,sol,unique,err⟩ := (works c rfl).2 ok
  exact ⟨x,v,(arc ..).mp sol,fun y u a => unique y u ((arc ..).mpr a),(readout ..).mp err⟩

theorem relative_domain (q : Query) (d b : ℕ) :
    (∃ x v, motion (fun i => q.m i) (fun i k => q.x i k) (fun i k => q.v i k) q.T x v) ↔
      ∃ c, Equations.Relative q c (Equations.guard q c d b) := by
  rw [← Equations.complete]
  exact exists_congr fun x => exists_congr fun v => (arc q.input q.T x v).symm

theorem one_family (q : Query) (d b : ℕ) :
    ∃ n ≤ (d+1)^21, ∃ g : Fin n → MvPolynomial Coord ℚ,
      (∀ i, (g i).totalDegree ≤ d) ∧
      ∀ T : ℚ, T ≠ 0 → ∀ (p : ℕ) (c : Data), let r := {q with T := T,p := p}
        (¬ ∃ v, eval v (Equations.check r c g)) ↔ Equations.Supported r c d b := by
  obtain ⟨n,bound,g,deg,_,ok⟩ := Equations.all_dates q d b
  refine ⟨n,bound,g,deg,?_⟩
  intro T ne p c r
  rw [agrees]
  exact (ok T ne p c).1

theorem short_mask (q : Query) (d : ℕ) (v : Fin 3 → Coord → ℝ) :
    (Restricted.basis q d).n ≤ (d+1)^21 ∧
    (eval v (Restricted.mask q d) ↔
      ∀ a, ∀ p ∈ Equations.learn q q.T d d, p.totalDegree ≤ d →
        (∀ e, height d (p.coeff e)) → MvPolynomial.aeval (v a) p = 0) := by
  refine ⟨(Restricted.basis q d).count,?_⟩
  have agreesAt (f : Signs.Formula) : eval v f ↔ Signs.meaning v f := by
    induction f <;> simp_all [eval,Signs.meaning]
  rw [agreesAt]
  simp only [Restricted.mask,Signs.each_iff,Equations.equations_iff,← (Restricted.basis q d).spec]
  exact ⟨fun h a p mem deg ht => h a p ⟨mem,deg,fun e => ⟨(ht e).1,(ht e).2⟩⟩,
    fun h a p hp => h a p hp.1 hp.2.degree (fun e => ⟨(hp.2.coeff e).num,(hp.2.coeff e).den⟩)⟩

-- No height on the cofactor matrix, bound on the number of rows,
-- supplied equations or separators, or rule premise off the hidden set.
theorem relative_search :
    ∃ W C S G : Polynomial ℕ, ∀ (q : Query) (o : Tape → Bool),
      (∀ f, o (Signs.wire.put f) = true ↔ ∃ v, eval v f) →
      ∀ (d l m r t D H N h : ℕ) (g : Fin l → MvPolynomial Coord ℚ)
        (U : Fin l → Fin l → MvPolynomial Coord ℚ)
        (A E : ℕ × Bool → Z → Z → Prop) (z : Answer),
      (∀ i, (g i).totalDegree ≤ d ∧ ∀ e, height d ((g i).coeff e)) →
      (∀ i j, (U i j).totalDegree ≤ d) →
      (∀ i, MvPolynomial.aeval (EndpointRelation.start q) (g i) = 0) →
      (∀ i, MvPolynomial.mkDerivation ℚ (Signs.vector q.m q.T) (g i) = ∑ j, U i j * g j) →
      let V := fun x : Z => valid x ∧ ∀ i, MvPolynomial.aeval x (g i) = 0
      (∀ i, 0 < q.m i) → (∀ i j, i ≠ j → 0 < q.square i j) →
      BlockLearn.Cell.Safe q.m (q.T/2^m) ((2:ℝ)^r) →
      (∀ i, height h (z i)) → 0 < N →
      (∀ k x y, A k x y → ‖x‖ ≤ 2^r ∧ ‖y‖ ≤ 2^r) →
      (∀ k x y, V x → V y → (k.2 = false → x = y) → ¬ E k x y →
        ∃ P : MvPolynomial (Coord ⊕ Coord) ℝ, P.totalDegree ≤ D ∧
          (∑ e ∈ P.support, |P.coeff e|) ≤ 2^H ∧
          (∀ u v, A k u v → |value r u v P| ≤ 1) ∧
          1+1/(N:ℝ) < |value r x y P|) →
      A (m,false) (EndpointRelation.start q) (EndpointRelation.start q) →
      (∀ x, V x → E (0,false) x x → ‖x‖+1 ≤ 2^r) →
      (∀ j < m, ∀ x, V x → E (j+1,false) x x → A (j,false) x x) →
      (∀ j < m, ∀ x y, V x → V y → E (j+1,false) x x → E (j,true) x y → A (j,false) y y) →
      (∀ j < m, ∀ x y w, V x → V y → V w → E (j+1,false) x x →
        E (j,true) x y → E (j,true) y w → A (j+1,true) x w) →
      (∀ x y, V x → E (0,false) x x → V y →
        (∀ i, |(∑ l ∈ Finset.range (t+1), MvPolynomial.eval x
          (BlockLearn.Cell.poly q.m (q.T/2^m) l i)) - y i| ≤ (2:ℝ)^r * (1/2^t)) →
        A (0,true) x y) →
      (∀ y, V y → E (m,true) (EndpointRelation.start q) y →
        ∀ i, |y (.inl i) - (z i:ℝ)| ≤ 1/(10*2^q.p)) →
      let boost := N*(1024*(D+N+1))
      let b := max d (m+r+t+boost*D+H*boost+h)
      let u := (query.put q).length+b
      ∃ n ≤ b, (∀ i < n, Restricted.scan q i o = none) ∧
        Patterns.Reads (W.eval u) (C.eval u) (Restricted.scan q n) ∧
        ∃ e, Restricted.scan q n o = some e ∧ (Storage.recordWire.put e).length ≤ S.eval u ∧
          ∃ j ≤ n, (Signs.wire.put (Restricted.mask q j)).length ≤ G.eval j ∧
            (¬ ∃ v, eval v ((Restricted.mask q j).both (Signs.violation q e))) ∧
            Equations.Supported q e j j ∧ predicts q e.answer := by
  refine ⟨Restricted.widthCost,Restricted.countCost,Hull.dataCost.comp Hull.budget,
    Restricted.maskCost,?_⟩
  intro q o ok d l m r t D H N h g U A E z rows mult pin law V
    mass apart safe ans pos cube sep launch room nest mid join base last
  have truth : Signs.Answers o := fun f => (ok f).trans (agrees f)
  have short : ∀ i, Storage.Short d d (g i) :=
    fun i => ⟨(rows i).1,fun e => ⟨((rows i).2 e).1,((rows i).2 e).2⟩⟩
  have small : ∀ i, BlockLearn.Bits h (z i) := fun i => ⟨(ans i).1,(ans i).2⟩
  obtain ⟨n,le,miss,tree,e,win,size,j,hj,mask,pass,x,v,sol,unique,err⟩ :=
    Restricted.first_acceptance (m := m) (t := t) (r := r) (D₀ := D) (H := H) (E := E)
      truth g U short mult pin law ⟨mass,apart,safe,launch,room,nest,mid,join,base,last⟩
      small pos cube sep
  refine ⟨n,le,miss,tree,e,win,size,j,hj,mask,?_,
    Equations.supported_iff.mpr (Restricted.strengthen pass),x,v,(arc ..).mp sol,
    fun y u a => unique y u ((arc ..).mpr a),(readout ..).mp err⟩
  rw [agrees]
  exact (Equations.check_iff _ _ (Restricted.basis q j).spec (Restricted.initial q j)).mpr pass

theorem relative_local (q : Query) (mass : ∀ i, 0 < q.m i)
    (apart : ∀ i j, i ≠ j → 0 < q.square i j) (m : ℕ) :
    ∃ (k : ℕ) (δ : ℝ), 0 < δ ∧ ∀ T : ℚ, |(T:ℝ)| < δ →
      ∀ o : Tape → Bool, (∀ f, o (Signs.wire.put f) = true ↔ ∃ z, eval z f) →
      let input := {q with T := T}
      ∃ e, Restricted.scan input k o = some e ∧ predicts input e.answer := by
  obtain ⟨B,δ,pos,locality⟩ := Hull.Affine.local_margin q mass apart m
  refine ⟨Hull.Affine.order B m q.p,δ,pos,?_⟩
  intro T small o ok input
  have truth : Signs.Answers o := fun f => (ok f).trans (agrees f)
  obtain ⟨e,win⟩ := Restricted.baseline truth (locality T small).2.2 0
  rw [Nat.zero_max] at win
  obtain ⟨_,_,_,_,x,v,sol,unique,err⟩ := Restricted.accepted truth win
  exact ⟨e,win,x,v,(arc ..).mp sol,fun y u a => unique y u ((arc ..).mpr a),(readout ..).mp err⟩

-- A single-cell clock and an inverse bound, with no long-time endpoint,
-- membership oracle, readout witness or separation assumption.
noncomputable def eccentric (x : Z) : ℂ :=
  ⟨x (.inl (.inl (2,0))) + 3/5,5/4 * x (.inl (.inl (2,1)))⟩

noncomputable def meanPhase (x : Z) :=
  eccentric x * Complex.exp (Complex.I * ((-(3/5) * (eccentric x).im : ℝ) : ℂ))

theorem four_features (q : Query) (d m : ℕ) (K : Z → Prop) (U : ℕ → ℂ)
    (sub : ∀ x, Restricted.zone q d x → K x)
    (mass : ∀ i, 0 < q.m i) (apart : ∀ i j, i ≠ j → 0 < q.square i j)
    (safe : BlockLearn.Cell.Safe q.m (q.T/2^m) 4)
    (init : valid (EndpointRelation.start q))
    (room : ∀ x, valid x ∧ K x → ‖x‖+1 ≤ 4)
    (circle : ∀ x, valid x ∧ K x → ‖eccentric x‖ = 1)
    (unit : ∀ j, ‖U j‖ = 1) (sq : ∀ j < m, U (j+1) = U j ^ 2)
    (cell : ∀ x, valid x ∧ K x → ∃ y, (valid y ∧ K y) ∧ meanPhase y = U 0 * meanPhase x ∧
      BlockLearn.Cell.Arc q.m (q.T/2^m) 4 x y)
    (decode : ∀ x y, valid x ∧ K x → valid y ∧ K y → ∀ i : Physical,
      |x (.inl i) - y (.inl i)| ≤ 8 * ‖eccentric x - eccentric y‖)
    (o : Tape → Bool) (ok : ∀ a, o (Signs.wire.put a) = true ↔ ∃ v, eval v a) :
    let t := q.p+8*m+32
    let c : Hull.Job 4 := ⟨m,4,t,t,Phase.Eccentric.features t⟩
    ∃ e, Hull.trial c q (q.p+8) (Restricted.restrict (Restricted.mask q d) o) = some e ∧
      (¬ ∃ v, eval v ((Restricted.mask q d).both (Signs.violation q e))) ∧
      predicts q e.answer := by
  have truth : Signs.Answers o := fun a => (ok a).trans (agrees a)
  obtain ⟨e,hit,pass,x,v,sol,unique,err⟩ := Phase.Eccentric.recover sub mass apart safe
    ⟨init,sub _ (Restricted.initial q d)⟩ room circle unit sq cell decode truth
  refine ⟨e,hit,?_,x,v,(arc ..).mp sol,fun y u a => unique y u ((arc ..).mpr a),(readout ..).mp err⟩
  rw [agrees]
  exact (Equations.check_iff _ _ (Restricted.basis q d).spec (Restricted.initial q d)).mpr pass

def ellipseLaunch (T : ℚ) (p : ℕ) : Query :=
  ⟨![20/7,2/7,20/7],![![-2/5,0,0],![0,0,0],![2/5,0,0]],
    ![![0,-2,0],![0,0,0],![0,2,0]],T,p⟩

theorem ellipse_trial (T : ℚ) (p l d : ℕ) (ht : |T| ≤ 2^l)
    (sub : ∀ x, Restricted.zone (ellipseLaunch T p) d x → ∃ a, Phase.Eccentric.orbit a = x)
    (o : Tape → Bool) (ok : ∀ f, o (Signs.wire.put f) = true ↔ ∃ v, eval v f) :
    let q := ellipseLaunch T p
    let t := p+8*(l+24)+32
    let c : Hull.Job 4 := ⟨l+24,4,t,t,Phase.Eccentric.features t⟩
    ∃ e, Hull.trial c q (p+8) (Restricted.restrict (Restricted.mask q d) o) = some e ∧
      predicts q e.answer := by
  have truth : Signs.Answers o := fun f => (ok f).trans (agrees f)
  obtain ⟨e,hit,_,x,v,sol,unique,err⟩ := Phase.Eccentric.predict ht sub truth
  exact ⟨e,hit,x,v,(arc ..).mp sol,fun y u a => unique y u ((arc ..).mpr a),(readout ..).mp err⟩

-- Only short arithmetic error bounds. No guard, solver, triangle
-- equations, exact long rotation or physical motion premise.
open Complex in
theorem ellipse_replay (T : ℚ) (p m : ℕ) (A : ℕ → ℂ) (s : ℝ) (z : ℂ)
    (base : ‖A 0 - exp (((T:ℝ)/2^m:ℝ) * I)‖ ≤ 7 * (1/2^(p+10*m+48)))
    (step : ∀ j < m, ‖A (j+1) - A j ^ 2‖ ≤ 2 * (1/2^(p+10*m+48)))
    (eval : ‖z - A m * exp (I * ((3/5*s : ℝ) : ℂ))‖ ≤ 31 * (1/2^(p+32)))
    (test : |s-z.im| ≤ 4096 * (1/2^(p+32))) :
    let q := ellipseLaunch T p
    let X := ![z.re-3/5,4/5*z.im,0]
    let V := ![-z.im/(1-3/5*z.re),4/5*z.re/(1-3/5*z.re),0]
    let ans : Physical → ℝ := Sum.elim (fun (i,k) => ![-1,0,1] i * X k)
      (fun (i,k) => ![-1,0,1] i * V k)
    let moves := motion (fun i => q.m i) (fun i k => q.x i k) (fun i k => q.v i k) T
    ∃ x v, moves x v ∧
      (∀ y u, moves y u → ∀ t ∈ Set.uIcc 0 (T:ℝ), x t = y t ∧ v t = u t) ∧
      Real.sqrt (∑ i, (BlockArc.physical (x T) (v T) i - ans i)^2) ≤ 1/2^p := by
  intro q X V ans moves
  have eq : ans = Phase.Eccentric.state z := by
    funext i
    rcases i with ⟨_,_⟩|⟨_,_⟩ <;> rfl
  rw [eq]
  obtain ⟨x,v,sol,unique,err⟩ := Phase.Eccentric.direct T p m A s z base step eval test
  exact ⟨x,v,(arc ..).mp sol,fun y u a => unique y u ((arc ..).mpr a),err⟩

-- A list has length r+1. Its last row must really close, even if
-- several consecutive derivative evaluations happen to vanish.
noncomputable def derivative (q : Query) (p : MvPolynomial Coord ℚ) (j : ℕ) :=
  (fun f => MvPolynomial.mkDerivation ℚ (Signs.vector q.m 1) f)^[j] p

section
variable {l : ℕ} (q : Query) (g : Fin l → MvPolynomial Coord ℚ) (r : Fin l → ℕ)
    (U : ∀ i, Fin (r i+1) → MvPolynomial Coord ℚ)
    (zeros : ∀ i, ∀ j : Fin (r i+1),
      MvPolynomial.aeval (EndpointRelation.start q) (derivative q (g i) j) = 0)
    (law : ∀ i, derivative q (g i) (r i+1) = ∑ j, U i j * derivative q (g i) j)
include zeros law

-- No kernel, ideal membership, date sign, degree or cost premise.
theorem seed_prediction (e : Data)
    (pass : ¬ ∃ v, eval v (Equations.check q e g)) : predicts q e.answer := by
  rw [agrees] at pass
  have checks : ∀ i, JetSeeds.Closes q (g i) (r i) (U i) := fun i => ⟨zeros i,law i⟩
  obtain ⟨x,v,sol,unique,err⟩ := JetSeeds.sound checks e pass
  exact ⟨x,v,(arc ..).mp sol,fun y u a => unique y u ((arc ..).mpr a),(readout ..).mp err⟩

theorem seed_kernel (D k : ℕ) (degree : ∀ i, (g i).totalDegree ≤ D)
    (covers : ∀ p : MvPolynomial Coord ℚ, p.totalDegree ≤ D →
      (∀ j ≤ k, MvPolynomial.aeval (EndpointRelation.start q) (derivative q p j) = 0) →
        p ∈ Submodule.span ℚ (Set.range g)) :
    (∀ p : MvPolynomial Coord ℚ, p.totalDegree ≤ D →
      ((∀ j ≤ k, MvPolynomial.aeval (EndpointRelation.start q) (derivative q p j) = 0) ↔
       ∀ j, MvPolynomial.aeval (EndpointRelation.start q) (derivative q p j) = 0)) ∧
    ∀ e : Data, (¬ ∃ v, eval v (Equations.check q e g)) ↔
      ∃ n, ∃ f : Fin n → MvPolynomial Coord ℚ, (∀ i, (f i).totalDegree ≤ D) ∧
        (∀ i j, MvPolynomial.aeval (EndpointRelation.start q) (derivative q (f i) j) = 0) ∧
        Equations.Relative q e (fun x => ∀ i, MvPolynomial.aeval x (f i) = 0) := by
  have checks : ∀ i, JetSeeds.Closes q (g i) (r i) (U i) := fun i => ⟨zeros i,law i⟩
  refine ⟨fun _ hp => JetSeeds.kernel checks covers hp,fun e => ?_⟩
  rw [agrees]
  exact JetSeeds.equivalent checks degree covers e
end

end IntegerSigns

namespace LaunchCost
open BlockLearn.Binary Turing StateTransition

-- Force a compilable function on q alone. Both directions include tight
-- safety, and the cost is on the expanded record, not just its parameters.
def recover (q : Query) := OneStage.run q

theorem one_stage (q : Query) :
    ((recover q).isSome = true ↔
      (∀ i, 0 < q.m i) ∧ (∀ i j, i ≠ j → 0 < q.square i j) ∧
      20 * |(q.T:ℝ)| * BlockLearn.Cell.scale q.m * (1+‖EndpointRelation.start q‖)^5 ≤ 1) ∧
    ((recover q).isSome = true ↔ ∃ d, Pass q d ∧ d.stages.length = 1) ∧
    ∀ v, recover q = some v →
      let d := OneStage.Packet.expand q v
      d.stages.length = 1 ∧ Pass q d ∧ predicts q v.y ∧
      (Storage.recordWire.put d).length ≤ 10^22*((query.put q).length+1) := by
  have spec := (OneStage.success q).trans (OneStage.complete q).symm
  refine ⟨spec.trans ?_,?_,fun v hit => ?_⟩
  · rw [OneStage.fits_iff,OneStage.A,Rat.cast_mul,Rat.cast_mul,Rat.cast_ofNat,
      Rat.cast_abs,Signs.scale_eq]
  · constructor
    · intro yes
      exact ⟨_,OneStage.accepted (spec.mp yes),rfl⟩
    · rintro ⟨d,ok,one⟩
      exact (OneStage.success q).mpr ⟨d,ok,by rw [top,one]⟩
  · obtain ⟨ok,short⟩ := OneStage.verified (q := q) (v := v) hit
    unfold Wire.len at short
    have phys := domains q (OneStage.Packet.expand q v) ok
    change predicts q v.y at phys
    exact ⟨rfl,ok,phys,short⟩

-- A single machine on all queries. Count every stack in every reachable
-- configuration. Both outcomes must halt, with the actual expanded wire.
theorem one_stage_machine :
    ∃ (e : Engine) (P S : Polynomial ℕ), ∀ q : Query,
      let input := query.put q
      let writes := fun out => Nonempty (TM2OutputsInTime e.machine input
        (some out) (P.eval input.length))
      (∀ z : e.machine.Cfg, EvalsTo e.machine.step (initList e.machine input) (some z) →
        ∑ k : e.K, (z.stk k).length ≤ S.eval input.length) ∧
      ((¬ ∃ d, Pass q d ∧ d.stages.length = 1) ∧ writes [false] ∨
       ∃ d, Pass q d ∧ d.stages.length = 1 ∧ predicts q d.answer ∧
         (Storage.recordWire.put d).length ≤ 10^22*(input.length+1) ∧
         writes (true :: Storage.recordWire.put d)) := by
  obtain ⟨e,P,S,cost⟩ := OneStage.Clock.resources
  refine ⟨e,P,S,fun q => ?_⟩
  obtain ⟨time,space⟩ := cost q
  refine ⟨space,?_⟩
  rw [OneStage.Clock.reply_eq] at time
  cases h : OneStage.run q with
  | none =>
    rw [h] at time
    exact Or.inl ⟨fun hit => by simpa [recover,h] using (one_stage q).2.1.mpr hit,time⟩
  | some v =>
    rw [h] at time
    obtain ⟨one,ok,phys,size⟩ := (one_stage q).2.2 v h
    exact Or.inr ⟨v.expand q,ok,one,phys,size,time⟩

theorem first_cell (q : Query) (d : Data) (ok : Pass q d) (p : ℕ) :
    let r := {q with T := q.T / 2^(d.stages.length-1), p := p}
    ∃ v, recover r = some v ∧ predicts r v.y := by
  intro r
  have hit : (recover r).isSome = true :=
    ((OneStage.success r).trans (OneStage.complete r).symm).mpr (OneStage.first_cell ok p)
  obtain ⟨v,h⟩ := Option.isSome_iff_exists.mp hit
  exact ⟨v,h,((one_stage r).2.2 v h).2.2.1⟩

-- Keep all higher tests; replace only the base inclusion. State the
-- radius and signed step independently of the robustness predicate.
def flowTest (q : Query) (d : Data) :=
  Tests q d ∧ ∀ x y, domain d 0 x → valid y →
    dist (PredictionTarget.realStep q.m (q.T / 2^(d.stages.length-1)) x) y ≤
      3 * ((d.R:ℝ) * (1/2^d.order)) / 4 → link d 0 x y

private theorem flow_eq (q : Query) (d : Data) : flowTest q d ↔ Robust q d :=
  ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.toTests,h.ball⟩⟩

theorem one_bit (q : Query) (d : Data) :
    (Pass q d → flowTest q d) ∧
    (flowTest q d → ∀ n > d.order, Pass q {d with order := n} ∧ predicts q d.answer) ∧
    (Pass q d →
      let l := fun u => (Storage.recordWire.put u).length
      let s := sInf {k | ∃ u, Pass q u ∧ l u = k}
      let r := sInf {k | ∃ u, flowTest q u ∧ l u = k}
      (∃ u, flowTest q u ∧ l u = r) ∧ r ≤ s ∧ s ≤ r+1) := by
  refine ⟨fun h => (flow_eq ..).mpr h.robust,fun h n hn => ?_,fun h => ?_⟩
  · have ok := ((flow_eq q d).mp h).raise hn
    exact ⟨ok,domains q {d with order := n} ok⟩
  · simp only [flow_eq]
    exact robust_size h

open BlockArc in
theorem middle_room (q : Query) (d : Data) (ok : Pass q d)
    (j : ℕ) (lt : j < d.stages.length-1) (x : Z) (hx : domain d (j+1) x) :
    let f := PredictionTarget.realStep q.m (q.T / 2^(d.stages.length-1))
    let y := f^[2^j] x
    valid y ∧ ∀ z, valid z → dist y z ≤ 1/2^(Storage.recordWire.put d).length →
      domain d j z := by
  obtain ⟨vy,ball⟩ := ok.middle_ball lt hx
  exact ⟨vy,fun z vz hz => ball z vz (hz.trans (noise_floor ok le_rfl))⟩

open BlockArc in
theorem disturbances (q : Query) (d : Data) (ok : Pass q d)
    (s : ℕ) (len : (Storage.recordWire.put d).length ≤ s)
    (z : ℕ → Z) (init : z 0 = EndpointRelation.start q) :
    let m := d.stages.length - 1
    let f := PredictionTarget.realStep q.m (q.T / 2^m)
    (∀ k < 2^m, valid (z (k+1)) ∧ dist (f (z k)) (z (k+1)) ≤ 1/2^s) →
      (∀ k < 2^m, domain d 0 (z k) ∧ ‖z k‖+1 ≤ (d.R:ℝ) ∧
        BlockLearn.Cell.Arc q.m (q.T / 2^m) d.R (z k) (f (z k))) ∧
      ∀ i, |z (2^m) (.inl i) - (d.answer i:ℝ)| ≤ 1/(10*2^q.p) := by
  intro m f h
  have steps := fun k hk => And.intro (h k hk).1 ((h k hk).2.trans (noise_floor ok len))
  have all := (ok.robust.covers _ le_rfl z (init.symm ▸ ok.launch) steps).1
  obtain ⟨room,last⟩ := ok.disturbed z init steps
  exact ⟨fun k hk => ⟨(all k hk).1,room k hk,(all k hk).2⟩,last⟩

-- Fixed masses, positive dates. The minimum has no trial, grid or
-- retention restriction. Require both a small witness and eventual
-- success of the search that incurs the lower bound.
def closeLaunch (c n : ℕ) : Query :=
  ⟨fun _ => 1,fun i k => if k = 0 then (![-1,0,1] : Fin 3 → ℚ) i / 2^n else 0,
    fun _ _ => 0,1/(c*2^n*(2^(n+1))^6),n⟩

theorem shortest_separation :
    ∃ c : ℕ, 0 < c ∧ ∀ P : Polynomial ℕ, ∀ᶠ n : ℕ in Filter.atTop,
      let q := closeLaunch c n
      let d := ShortStage.propose q
      let L := (query.put q).length
      let s := sInf {l | ∃ a, Pass q a ∧ (Storage.recordWire.put a).length = l}
      0 < q.T ∧ d.R = 2^(n+1) ∧ d.order = 2*n+7 ∧ d.stages.length = 1 ∧
      Pass q d ∧ predicts q d.answer ∧ L + (Storage.recordWire.put d).length ≤ 10^20*(c+n+1) ∧
      (∃ a, Pass q a ∧ (Storage.recordWire.put a).length = s) ∧
      P.eval (L+s) < 2^n ∧ (∃ i, Pass q (Mesh.trial truth q i)) ∧
      ∀ i test, Pass q (Mesh.trial test q i) → 2^n < i := by
  obtain ⟨c,hc,all⟩ := ShortStage.separation_cost
  refine ⟨c,hc,fun P => ?_⟩
  filter_upwards [all P] with n h
  obtain ⟨pos,ok,minimum,cost,late,_⟩ := h
  obtain ⟨x,v,moves,_⟩ := domains _ _ ok
  obtain ⟨i,_,yes,_⟩ := (discovery_domain (closeLaunch c n)).mp ⟨x,v,moves⟩
  exact ⟨pos,rfl,rfl,rfl,ok,domains _ _ ok,ShortStage.linear c n,minimum,cost,⟨i,yes⟩,late⟩

-- Require the lower bound for *every* halted run. A timeout can
-- discard a trial, but an impossible slot still has to advance.
theorem sequential (q : Query) (e : Engine)
    (reject : ∀ i, (∀ test, ¬ Pass q (Mesh.trial test q i)) →
      Nonempty (EvalsTo e.machine.step (e.frame (query.put q) i (some e.start))
        (some (e.frame (query.put q) i none))))
    (z : e.machine.Cfg)
    (run : EvalsTo e.machine.step (initList e.machine (query.put q)) (some z))
    (halt : e.machine.step z = none) (a b : Body) (ne : a ≠ b) :
    (distance (fun k => q.x a k) (fun k => q.x b k))⁻¹ + 1 ≤ (run.steps:ℝ) :=
  Mesh.time reject run halt a b ne

theorem gap (x v : State) (z : Answer) (p k : ℕ) (r : ℚ)
    (err : accurate x v z p) (scale : (1:ℚ)/2^k ≤ r) (prec : k+4 ≤ p) (a b : Body) :
    let s := ∑ l, (z (.inl (b,l)) - z (.inl (a,l)))^2
    (distance (x a) (x b) ≤ (r:ℝ)/2 → s < r^2) ∧
    (2*(r:ℝ) ≤ distance (x a) (x b) → r^2 < s) :=
  distance_gap (x := x) (v := v) (y := z) scale prec ((readout ..).mpr err) a b

-- Positive comparison: only the query is on the input tape. The
-- scale may occur anywhere in the interval; no promise on later scales.
theorem block :
    ∃ e : Engine, ∀ r : ℕ, ∃ T : ℕ, ∀ W : Polynomial ℕ, ∃ Q : Polynomial ℕ, ∀ q : Query,
      (∀ i, 0 < q.m i) → (∀ i j, i ≠ j → 0 < ∑ k, (q.x j k - q.x i k)^2) →
      (∃ t, T ≤ t ∧ q.p+4 ≤ t ∧ t ≤ W.eval (query.put q).length ∧
        BlockLearn.Uniform.Horizon q r t) →
      ∃ j steps, let c := BlockLearn.Search.trial q j
        (∀ i < j, check q (BlockLearn.Search.trial q i) = none) ∧
        check q c = some c.answer ∧
        Nonempty (TM2OutputsInTime e.machine (query.put q) (some (candidate.put c)) steps) ∧
        steps + (query.put q).length +
          (∑ i ∈ Finset.range (j+1), (candidate.put (BlockLearn.Search.trial q i)).length) ≤
          Q.eval (query.put q).length ∧ predicts q c.answer := by
  obtain ⟨e,proof⟩ := launch_cost
  refine ⟨e,fun r => ?_⟩
  obtain ⟨T,threshold⟩ := proof r
  refine ⟨T,fun W => ?_⟩
  obtain ⟨Q,bound⟩ := threshold W
  refine ⟨Q,?_⟩
  intro q mass apart h
  obtain ⟨j,steps,first,run,cost,_⟩ := bound q mass apart h
  exact ⟨j,steps,fun i => first.skipped i (Nat.zero_le _),first.accepted,run,cost,
    certificate _ _ _ first.accepted⟩

end LaunchCost

-- Even if there is no carrier, no gain bound and no truthful oracle.
theorem real_queries {b c n : ℕ} (g : Grid b c n) (r j : ℕ)
    (box : ∀ i, (g.tile i).radius ≤ 2^r)
    (maps : g.maps.J ≤ 2^j) (guards : g.guards.J ≤ 2^j)
    (mapUnit : ∀ i, g.maps.RegularOn (g.tile i))
    (guardUnit : ∀ i, g.guards.RegularOn (g.tile i))
    (q : Query) (D : EndpointForms.Mask) :
    let cost := fun (b a s : ℕ) => (n+1) *
      (1 + (b*b+a*b) * (1 + (r+(s+(j+(b+b+(b*b+a*b)))+1)+1) * 2^18))
    let M := cost b (g.F+g.bits) g.bits
    let G := cost c g.H g.guardBits
    Questions ((g.m+1) * (g.m*(M+G)+M)+M) (fun test => g.record test q D) :=
  g.questions box maps guards mapUnit guardUnit q D

-- Count the failed attempts too, with a separate Boolean acceptance
-- function. The bound counts intersections, not acceptance or bit work.
theorem failed_trials (q : Query) (verify : Data → Bool)
    (checker : ∀ d, verify d = true ↔ Pass q d)
    (x v : History)
    (h : motion (fun i => q.m i) (fun i k => q.x i k) (fun i k => q.v i k) q.T x v) :
    ∃ i, Mesh.scan verify q i truth = none ∧
      Mesh.scan verify q (i+1) truth = some (Mesh.trial truth q i) ∧
      predicts q (Mesh.trial truth q i).answer ∧
      Questions (∑ j ∈ Finset.range (i+1), Mesh.charge j) (Mesh.scan verify q (i+1)) := by
  obtain ⟨i,miss,hit,pass,_⟩ :=
    Mesh.success q truth truth_exact verify checker ⟨x,v,(arc ..).mpr h⟩
  exact ⟨i,miss,hit,domains _ _ pass,Mesh.scan_queries ..⟩

-- A label is the result of the recursion, including its rounded second
-- start. Count calls even at hits, without assuming a successful record.
theorem recursive_label {b n : ℕ} (p : Learner b n) (M : Learner.Model b n)
    (ok : p.Spec M) (k : ℕ) (hk : k ≤ M.m) (x : Answer)
    (hx : (fun i => (x i : ℝ)) ∈ M.W k) :
    let z := p.run k (p.fresh k) x
    dist (fun i => (z.1.1 i : ℝ)) (M.A k (fun i => (x i : ℝ))) ≤ M.E k ∧
    z.1.2 ≤ 1 + 2 * (k * (n * (b*b + p.a*b))) :=
  Learner.label ok hk x hx

-- Test the actual record for any eligible top mask, not just existence
-- of some passing record or a guarantee conditional on its acceptance.
theorem discovery {b c n : ℕ} (q : Query) (a : Recipe b c) (p : Learner b n)
    (M : Learner.Model b n) (C : Carriers) (D : EndpointForms.Mask)
    (depth : a.m ≤ M.m) (g : Margins q (a.trained p).trial C M.A M.L)
    (spec : p.Spec M) (maps : a.Training C M) (guards : a.GuardInputs C M.A)
    (root : EndpointForms.region D ⊆ C a.m)
    (launch : (fun i => EndpointRelation.start q (.inl i)) ∈ EndpointForms.region D) :
    let data := (a.trained p).trial.build q D
    data.stages.length = a.m + 1 ∧ Pass q data ∧ predicts q data.answer := by
  have ok := Recipe.discover depth g spec maps guards root launch
  exact ⟨List.length_ofFn,ok,domains _ _ ok⟩

-- One rational certificate before all dates. Require arbitrarily many
-- levels, both signs, all ordinary rational launches and all precisions.
theorem endpoint_neighborhood (m : Fin 3 → ℚ) (x v : Fin 3 → Fin 3 → ℚ) (p k : ℕ)
    (hm : ∀ i, 0 < m i) (hx : ∀ i j, i ≠ j → 0 < ∑ l, (x j l - x i l)^2) :
    ∃ (data : Data) (δ : ℝ), data.stages.length = k + 1 ∧ 0 < δ ∧
      ∀ T : ℚ, |(T:ℝ)| < δ →
        Pass ⟨m,x,v,T,p⟩ data ∧ predicts ⟨m,x,v,T,p⟩ data.answer := by
  let q : Query := ⟨m,x,v,0,p⟩
  obtain ⟨d,R,ε,δ,_,pos,ok⟩ := local_pass q hm hx k
  let t := localTrial (EndpointForms.launch q) k d R ε
  refine ⟨t.build q (EndpointForms.seed (EndpointForms.launch q)),δ,
    List.length_ofFn,pos,fun T ht => ?_⟩
  exact ⟨ok T ht,domains _ _ (ok T ht)⟩

end Review

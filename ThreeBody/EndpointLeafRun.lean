module
public import ThreeBody.EndpointMeter
public import ThreeBody.EndpointTableRun

/-! TB-119. Run Taylor convolution with arbitrary rational step on
integer tensor sites. No clipping or rounding of the coefficient rows. -/
@[expose] public section
namespace ThreeBody.EndpointTensor.Machine
open BlockArc BlockLearn BlockLearn.Binary Wire Polynomial BlockCheck

def jets (m : Body → ℚ) (h : ℚ) (x : Start) (n : ℕ) :=
  List.ofFn fun j : Fin (n+1) => Cell.table m h x n j.val

theorem append_jet (m : Body → ℚ) (h : ℚ) (x : Start) (n : ℕ) :
    jets m h x (n+1) = jets m h x n ++
      [fun i => h * Cell.rhs m (fun j k => Cell.table m h x n k j) i n / (n+1)] := by
  rw [jets,List.ofFn_succ',List.concat_eq_append,Cell.table,BlockTrain.Net.tabulate_eq]
  simp only [Fin.val_last,Function.update_self]
  congr 1
  exact congrArg List.ofFn (funext fun j => Function.update_of_ne j.isLt.ne _ _)

theorem jets_len (m : Body → ℚ) {h : ℚ} {n d e : ℕ} (unit : |h| ≤ 1)
    (j : Node (order d e 0)) (hn : n ≤ d) :
    state.list.len (jets m h (site j) n) ≤ span (d+1) (21*(4*baseBits (scale m h) d e+7)) := by
  obtain ⟨pos,small,hm,step,hx⟩ := leaf_grid m h d e unit j
  apply ofFn_bound (Nat.succ_le_succ hn)
  intro k; apply index_bound; intro i; apply rat_bound
  have le := (Nat.le_of_lt_succ k.isLt).trans hn
  have g := Cell.table_grid hm step hx hn i k.val (Nat.le_of_lt_succ k.isLt)
  have r := g.bits (Nat.mul_pos (Nat.factorial_pos _) (by positivity)) (Cell.denom_bound small)
  apply r.mono
  unfold baseBits
  apply le_trans _ (Nat.le_add_right ..)
  exact Nat.add_le_add ((Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _).trans
    (Nat.le_add_left ..)) (Nat.add_le_add (Nat.mul_le_mul le le) (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _)))

variable {ι : Type} {s : Scope ι} {d e b : ι → ℕ} {q : ι → Query} {h : ι → ℚ}
  {j : ∀ i, Node (order (d i) (e i) 0)}

theorem jets_bounded {seed : ι → Start} (a : s.Has query q) (u : s.Has rat h)
    (k : s.Has unary d) (x : s.Has state seed) (P : ℕ[X])
    (room : ∀ i n, n ≤ d i →
      state.list.len (jets (q i).m (h i) (seed i) n) ≤ P.eval (s.word i).length) :
    s.Has state.list (fun i => jets (q i).m (h i) (seed i) (d i)) := by
  let f (i : ι) := jets (q i).m (h i) (seed i)
  refine Scope.Has.iterate state_scan.list f k ?_ ?_ P room
  · exact (x.singleton state_scan).congr fun i => by simp [f,jets,Cell.table]
  · let t := s.stage d state_scan.list f
    have ctx := t.start.head s.scan (Scan.unary.pair state_scan.list)
    have y := t.start.tail s.scan
    have l := y.tail Scan.unary
    have z := y.head Scan.unary state_scan.list
    have data := (t.constant (Budget.setup.pair unary) (Search.decode 0)).pair
      (a.pull (a := Sigma.fst) ctx)
    have coeff : t.Has state (fun p => fun i => h p.1 * Cell.rhs (q p.1).m
        (fun r k => Cell.table (q p.1).m (h p.1) (seed p.1) p.2.val k r) i p.2.val /
        (p.2.val+1)) := by
      refine Scope.Has.index (w := rat) number ?_
      intro i
      have v := Scope.rhs (s := t) (x := fun p => (Search.decode 0,q p.1))
        (n := fun p => p.2.val)
        (z := fun p => Cell.table (q p.1).m (h p.1) (seed p.1) p.2.val) data z l i
      exact ((u.pull (a := Sigma.fst) ctx).qmul v).qdiv
        ((z.map Fast.castUnary).qadd (t.constant rat 1))
    exact (l.apply₂ (coeff.singleton state_scan) (Fast.joinList state_scan)).congr
      fun _ => (append_jet ..).symm

theorem jets_run (a : s.Has query q) (u : s.Has rat h) (k : s.Has unary d)
    (x : s.Has state (fun i => site (j i))) (unit : ∀ i, |h i| ≤ 1)
    (cap : s.Has unary b) (room : ∀ i, meter (scale (q i).m (h i)) (d i) (e i) 0 ≤ b i) :
    s.Has state.list (fun i => jets (q i).m (h i) (site (j i)) (d i)) := by
  have r := (s.constant unary 21).mul (((s.constant unary 4).mul cap).add (s.constant unary 7))
  have w := k.map Fast.succ
  obtain ⟨P,p⟩ := ((w.map Fast.succ).add (w.mul r)).cost
  refine jets_bounded a u k x P ?_
  · intro i n hn
    have le : baseBits (scale (q i).m (h i)) (d i) (e i) ≤ b i :=
      (Nat.le_add_left ..).trans (room i)
    refine (jets_len _ (unit i) (j i) hn).trans (le_trans ?_ (p i))
    rw [unary_len]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _))) _).trans (Nat.le_succ _)

theorem leaf_run (a : s.Has query q) (u : s.Has rat h) (k : s.Has unary d)
    (c : s.Has unary e) (x : s.Has state (fun i => site (j i))) (unit : ∀ i, |h i| ≤ 1)
    (cap : s.Has unary b) (room : ∀ i, meter (scale (q i).m (h i)) (d i) (e i) 0 ≤ b i) :
    s.Has row (fun i => leaf (q i).m (h i) (d i) (e i) (site (j i))) := by
  have g := jets_run a u k x unit cap room
  simp only [leaf,BlockTrain.Net.tabulate_eq]
  refine Scope.Has.pair (w := state) (v := state) ?_ ?_
  · refine Scope.Has.index (w := rat) number ?_
    intro r
    have v := g.map (Fast.mapList state_scan Scan.rat (Fast.atIndex Scan.rat number r))
    refine (v.map Dense.sum_fast).congr fun i => ?_
    simp only [jets,List.map_ofFn,Function.comp_def,List.sum_ofFn]
    exact Fin.sum_univ_eq_sum_range (fun l => Cell.table (q i).m (h i) (site (j i)) (d i) l r) _
  · exact Scope.Has.index number fun r => c.apply₂ (x.coord r) Fraction.power

end ThreeBody.EndpointTensor.Machine

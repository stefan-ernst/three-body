module
public import ThreeBody.BlockJetSize

/-! TB-70. Machine execution of one leaf, producing both the cached
right endpoint and the requested scalar for a compiled column. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary
open Wire BlockArc BlockTrain
namespace Jet

def coefficient (x : Trial.Data) (z : Start) (n : ℕ) : Start := fun i =>
  x.1.1.step x.2 * Cell.rhs x.2.m (fun j k => values x z n k j) i n / (n+1)

theorem next (x : Trial.Data) (z : Start) (n : ℕ) :
    prefixAt x z (n+1) = prefixAt x z n ++ [coefficient x z n] := by
  rw [prefixAt,List.ofFn_succ',List.concat_eq_append]
  have e : values x z (n+1) = Function.update (values x z n) (n+1) (coefficient x z n) := by
    unfold coefficient values; rw [Cell.table,Net.tabulate_eq]
  rw [e,Fin.val_last,Function.update_self]
  refine congrArg (· ++ [coefficient x z n]) (congrArg List.ofFn ?_)
  funext j
  exact Function.update_of_ne j.isLt.ne _ _
end Jet

namespace Scope.Has
variable {ι : Type} {s : Scope ι} {x : ι → Trial.Data} {z : ι → Start}

theorem singleton {α : Type} {w : Wire α} {f : ι → α} (t : Scan w) (h : s.Has w f) :
    s.Has w.list (fun i => [f i]) := h.apply₂ (s.constant w.list []) (Fast.cons t)

theorem jets (a : s.Has Trial.data x) (b : s.Has state z) (dy : ∀ i, (x i).1.1.Dyadic (z i)) :
    s.Has state.list (fun i => Jet.prefixAt (x i) (z i) (x i).1.1.D) := by
  obtain ⟨p,h⟩ := Jet.short.use a
  let f (i : ι) := Jet.prefixAt (x i) (z i)
  let n (i : ι) := (x i).1.1.D
  refine iterate state_scan.list f (a.map Trial.degree) ?_ ?_ p
    (fun i j e => (Jet.small _ _ (dy i) _ e).trans (h i))
  · exact ((a.apply₂ b Trial.clip).singleton state_scan).congr fun i => by
      simp [f,Jet.prefixAt,Jet.values,Cell.table]
  · let t := s.stage n state_scan.list f
    have ctx := t.start.map (Fast.fst s.scan (Scan.unary.pair state_scan.list))
    have y := t.start.map (Fast.snd s.scan (unary.pair state.list))
    have u := a.pull (a := Sigma.fst) ctx
    have k := y.head Scan.unary state_scan.list
    have l := y.tail Scan.unary
    have c : t.Has state (fun p => Jet.coefficient (x p.1) (z p.1) p.2.val) := by
      apply index number
      intro j
      have v := Scope.rhs (s := t) (n := fun p => p.2.val)
        (z := fun p => Jet.values (x p.1) (z p.1) p.2.val) u k l j
      exact ((u.map Trial.step).qmul v).qdiv ((k.map Fast.castUnary).qadd (t.constant rat 1))
    exact (l.apply₂ (c.singleton state_scan) (Fast.joinList state_scan)).congr
      fun _ => (Jet.next ..).symm

def endpoint (x : Trial.Data) (z : Start) : Start :=
  fun j => (x.1.1.program x.2).leaf z ([],none,j)

theorem leaf (a : s.Has Trial.data x) (b : s.Has state z) (dy : ∀ i, (x i).1.1.Dyadic (z i))
    {k : ∀ i, Fin ((x i).1.1.D+1)} (key : s.Has unary (fun i => (k i).val)) (j : Coord) :
    s.Has (state.pair rat) (fun i => (endpoint (x i) (z i),
      ((x i).1.1.program (x i).2).leaf (z i) ([],some (k i),j))) := by
  have l := a.jets b dy
  have d := a.map Trial.degree
  apply pair
  · apply index number
    intro r
    have v := l.map (Fast.mapList state_scan Scan.rat (Fast.atIndex Scan.rat number r))
    refine (d.apply₂ (v.map Dense.sum_fast) Fraction.chopped).congr ?_
    intro i
    simp only [Jet.prefixAt,List.map_ofFn,Function.comp_def,List.sum_ofFn,endpoint,
      Setup.program,Setup.leaf,Net.tabulate_eq]
    exact congrArg (chop _) (Fin.sum_univ_eq_sum_range
      (fun j => Jet.values (x i) (z i) (x i).1.1.D j r) _)
  · have v := l.atFn (a := fun i r => Jet.values (x i) (z i) (x i).1.1.D r.val)
      state_scan (j := k) key
    exact d.apply₂ (v.coord j) Fraction.chopped
end Scope.Has
end ThreeBody.BlockLearn.Binary

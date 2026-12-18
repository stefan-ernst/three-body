module

public import ThreeBody.EndpointOneGate
public import ThreeBody.EndpointRationalRows

/-! TB-108. Binary evaluation of the accepted leaf. Equality of the
18 physical seed fields is exact; only the three radicals are rounded. -/
@[expose] public section
namespace ThreeBody.EndpointDiscovery.OneStage.Clock
open BlockArc BlockCheck BlockLearn.Binary Wire
open BlockLearn (number)
open EndpointTensor.Machine (jets)

variable {ι : Type} {s : Scope ι} {q : ι → Query}

def places (q : Query) := order q + order q + 4

private theorem rounded (x : s.Has query q) (p : s.Has unary (fun i => places (q i))) :
    s.Has state (fun i => Taylor.rounded (places (q i)) (EndpointForms.launch (q i))) := by
  refine Scope.Has.index number ?_
  rintro (j|e)
  · exact x.map (Input.phys j)
  · exact p.apply₂ (x.map (Input.square (left e) (right e))) Fraction.inverseRoot

theorem component (x : s.Has query q) (ok : ∀ i, fits (q i) = true) (j : Physical) :
    s.Has rat (fun i => answer (q i) j) := by
  have d := (orders x).2
  have p := (d.add d).add (s.constant unary 4)
  have rows := RationalRows.compute x (x.map Input.date) d (rounded x p) (fun i => unit (ok i))
  have col := rows.map (Fast.mapList state_scan Scan.rat (Fast.atIndex Scan.rat number (.inl j)))
  refine (p.apply₂ (col.map Dense.sum_fast) Fraction.chopped).congr fun i => ?_
  simp only [jets,List.map_ofFn,Function.comp_def,List.sum_ofFn,answer,Taylor.leaf,
    BlockLearn.Cell.endpoint,BlockTrain.Net.tabulate_eq]
  exact congrArg (BlockLearn.chop (places (q i))) (Fin.sum_univ_eq_sum_range
    (fun k => BlockLearn.Cell.table (q i).m (q i).T
      (Taylor.rounded (places (q i)) (EndpointForms.launch (q i))) (order (q i)) k (.inl j)) _)

end ThreeBody.EndpointDiscovery.OneStage.Clock

module

public import ThreeBody.EndpointRadiusSearch

/-! From an ungrouped sign vocabulary to an endpoint. Try size caps,
dictionary indices and depths, including all earlier rejections.
The passing record, its length and the pattern count are proof only. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Patterns
open BlockArc BlockCheck Storage Signs EndpointDomain BlockLearn.Binary Polynomial
open Request (Solver)

abbrev Attempt := Solver → Option Data

def first (f : ℕ → Attempt) : ℕ → Attempt
  | 0 => fun _ => none
  | n+1 => fun o => match first f n o with
    | none => f n o
    | some d => some d

def round (q : Query) (ps : Row) (b : ℕ) : Attempt :=
  if polyWire.list.len ps ≤ b then first (fun m => search q m b ps b) (b+1)
  else fun _ => none

def scan (q : Query) (v : ℕ → Row) (n : ℕ) : Attempt :=
  first (fun b => first (fun j => round q (v j) b) (b+1)) (n+1)

variable {q : Query} {v : ℕ → Row} {ps : Row} {b n w m j : ℕ} {o : Solver} {d : Data}

theorem first_source {f : ℕ → Attempt} (hit : first f n o = some d) :
    ∃ i < n, f i o = some d := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    simp only [first] at hit
    split at hit
    · exact ⟨n,by omega,hit⟩
    · rename_i e
      obtain rfl := Option.some.inj hit
      obtain ⟨i,lt,h⟩ := ih e
      exact ⟨i,by omega,h⟩

theorem first_hit {f : ℕ → Attempt} (lt : j < n) (hit : ∃ e, f j o = some e) :
    ∃ e, first f n o = some e := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [first]
    split
    · rename_i miss
      rcases (Nat.le_of_lt_succ lt).eq_or_lt with rfl | lower
      · exact hit
      · obtain ⟨e,h⟩ := ih lower
        simp [miss] at h
    · exact ⟨_,rfl⟩

theorem source (hit : scan q v n o = some d) :
    ∃ b ≤ n, ∃ j ≤ b, polyWire.list.len (v j) ≤ b ∧ ∃ m ≤ b, search q m b (v j) b o = some d := by
  obtain ⟨b,hb,h⟩ := first_source hit
  obtain ⟨j,hj,h⟩ := first_source h
  unfold round at h
  split at h
  · obtain ⟨m,hm,e⟩ := first_source h
    exact ⟨b,Nat.le_of_lt_succ hb,j,Nat.le_of_lt_succ hj,by assumption,m,Nat.le_of_lt_succ hm,e⟩
  · contradiction

theorem depth_le (d : Data) : top d ≤ recordWire.len d := by
  have le := (unpack (w := formWire.pair formWire) (xs := d.stages) le_rfl).1
  simp only [top,recordWire,Wire.via_len,Wire.pair_len]
  omega

theorem scan_hit (ok : Answers o) (index : j ≤ n) (size : polyWire.list.len (v j) ≤ n)
    (depth : m ≤ n) (win : ∃ e, search q m n (v j) n o = some e ∧ Pass q e) :
    ∃ e, scan q v n o = some e ∧ Pass q e ∧ Correct q.input q.T q.p (fun i => (e.answer i:ℝ)) := by
  obtain ⟨e,hit,_⟩ := win
  have found : ∃ t, scan q v n o = some t := by
    apply first_hit (Nat.lt_succ_self n)
    apply first_hit (Nat.lt_succ_of_le index)
    rw [round,ite_eq_left size]
    exact first_hit (Nat.lt_succ_of_le depth) ⟨e,hit⟩
  obtain ⟨t,h⟩ := found
  obtain ⟨_,_,_,_,_,_,_,win⟩ := source h
  exact ⟨t,h,(sound ok win).2⟩

theorem recover (ok : Answers o) (pass : Pass q d) (cover : covered (v j) d)
    (index : j ≤ n) (size : polyWire.list.len (v j) ≤ n) (len : recordWire.len d ≤ n)
    (enough : 2*(top d+1)*(realized (v j)).card < n) :
    ∃ e, scan q v n o = some e ∧ Pass q e ∧ Correct q.input q.T q.p (fun i => (e.answer i:ℝ)) :=
  scan_hit ok index size ((depth_le d).trans len) (search_success ok pass rfl cover len enough)

theorem read_first {f : ℕ → Attempt} {k : ℕ} (cost : ∀ i < n, Reads w k (f i)) :
    Reads w (n*k) (first f n) := by
  induction n with
  | zero => exact .pure _
  | succ n ih =>
    rw [Nat.succ_mul]
    refine Reads.seq (fun r o => match r with
      | none => f n o
      | some d => some d) (ih (fun i hi => cost i (by omega))) ?_
    rintro (_|d) _
    · exact cost n (by omega)
    · exact .pure _

def capacity (q : Query) (n : ℕ) :=
  query.len q + ((4*(3*n+2)+7) + ((2*n+1)+1 +
    (n+n+(Wire.rat.indexed physical).len 0+n))) + 18*(4*(3*n+2)+7)

def perTrial (n : ℕ) := n*(2*(n+1)+n) + (18*cuts n (3*n+2)+1)
def perDepth (n : ℕ) := cuts n (3*n+2) (perTrial n) + perTrial n
def prefixCalls (n : ℕ) := (n+1)*((n+1)*((n+1)*perDepth n))

theorem capacity_le (q : Query) (hb : b ≤ n) (hm : m ≤ b)
    (len : polyWire.list.len ps ≤ b) {R : ℚ} (small : BlockLearn.Bits (3*b+2) R) :
    input (plan m b ps R) q b b ≤ capacity q n := by
  have h := Wire.rat_bound small
  simp only [input,size,plan,capacity]
  omega

theorem read_search (q : Query) (hb : b ≤ n) (hm : m ≤ b) (len : polyWire.list.len ps ≤ b) :
    Reads (messages.eval (capacity q n)) (perDepth n) (search q m b ps b) := by
  have one (R) (small : BlockLearn.Bits (3*b+2) R) :
      Reads (messages.eval (capacity q n)) (perTrial n) (solve (plan m b ps R) q b b) := by
    apply ((solve_cost _ _ _ _).1.widen (Engine.monotone _ (capacity_le q hb hm len small))).mono
    have count := (unpack len).1
    simp only [calls,plan,perTrial,cuts]
    apply Nat.add_le_add
    · exact Nat.mul_le_mul hb (by omega)
    · omega
  have tree : Reads (messages.eval (capacity q n)) (cuts b (3*b+2) (perTrial n))
      (radius q m b ps b) := by
    refine read_pick (lower q m b ps b) (fun _ => upper q m b ps) (u := 0) ?_ (by simp)
    intro R small
    exact (one R small).map fun out => (!upper q m b ps R && out.isNone,upper q m b ps R)
  have le : cuts b (3*b+2) (perTrial n) ≤ cuts n (3*n+2) (perTrial n) := by
    unfold cuts
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
  refine Reads.seq (fun R => solve (plan m b ps R) q b b) (tree.mono le) ?_
  rintro _ ⟨u,rfl⟩
  exact one _ (radius_bits ..)

theorem scan_cost (q : Query) (v : ℕ → Row) (n : ℕ) :
    Reads (messages.eval (capacity q n)) (prefixCalls n) (scan q v n) := by
  apply read_first
  intro b hb
  apply Reads.mono (m := (n+1)*((n+1)*perDepth n)) _ (Nat.mul_le_mul_right _ (Nat.succ_le_succ
    (Nat.le_of_lt_succ hb)))
  apply read_first
  intro j _
  unfold round
  split
  · apply Reads.mono _ (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.le_of_lt_succ hb)))
    apply read_first
    intro m hm
    exact read_search q (Nat.le_of_lt_succ hb) (Nat.le_of_lt_succ hm) (by assumption)
  · exact .pure _

theorem solution_eq {c : Plan} (hit : solve c q b n o = some d) :
    d = candidate c q o b n := by
  simp only [solve] at hit
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  exact (Option.some.inj hit).symm

theorem output_bound (hit : scan q v n o = some d) :
    recordWire.len d ≤ expanded.eval (capacity q n) := by
  obtain ⟨b,hb,j,_,len,m,hm,win⟩ := source hit
  let R := radius q m b (v j) b o
  have le := capacity_le q hb hm len (radius_bits q m b (v j) b o)
  have h := ((solve_cost (plan m b (v j) R) q b b).2 o).trans (Engine.monotone expanded le)
  rw [Request.checkWire,Wire.pair_len] at h
  rw [solution_eq win]
  exact (Nat.le_add_left ..).trans h

def vocabulary (d : Data) : Row := d.stages.flatMap fun t => (t.1 ++ t.2).flatten

theorem contains (d : Data) : covered (vocabulary d) d := by
  intro t ht r hr p hp
  exact List.mem_flatMap.mpr ⟨t,ht,List.mem_flatten.mpr ⟨r,hr,hp⟩⟩

private theorem join_len (xs ys : Row) :
    polyWire.list.len (xs ++ ys) + 1 = polyWire.list.len xs + polyWire.list.len ys := by
  simp only [Wire.list_len,List.length_append,List.map_append,List.sum_append]
  omega

private theorem flatten_len (f : EndpointRelation.Form) :
    polyWire.list.len f.flatten ≤ formWire.len f := by
  induction f with
  | nil => simp [formWire,Wire.list_len]
  | cons r f ih =>
    rw [List.flatten_cons]
    have h := join_len r f.flatten
    simp only [formWire,Wire.list_len,List.length_cons,List.map_cons,List.sum_cons] at *
    omega

theorem vocabulary_len (d : Data) : polyWire.list.len (vocabulary d) ≤ recordWire.len d := by
  have aux (ts : List (EndpointRelation.Form × EndpointRelation.Form)) :
      polyWire.list.len (ts.flatMap fun t => (t.1 ++ t.2).flatten) ≤
        (formWire.pair formWire).list.len ts := by
    induction ts with
    | nil => simp [Wire.list_len]
    | cons t ts ih =>
      rw [List.flatMap_cons,List.flatten_append]
      have a := join_len t.1.flatten t.2.flatten
      have z := join_len (t.1.flatten ++ t.2.flatten) (ts.flatMap fun t => (t.1 ++ t.2).flatten)
      have l := flatten_len t.1
      have r := flatten_len t.2
      rw [Wire.list_len (formWire.pair formWire)] at ih ⊢
      rw [List.length_cons,List.map_cons,List.sum_cons,Wire.pair_len]
      omega
  apply (aux d.stages).trans
  simp only [recordWire,Wire.via_len,Wire.pair_len]
  omega

theorem shortest_cover (ok : Pass q d) :
    ∃ e ps, Pass q e ∧ recordWire.len e = shortest q ∧ covered ps e ∧
      polyWire.list.len ps ≤ shortest q := by
  obtain ⟨e,pass,len⟩ := (shortest_spec ok).1
  exact ⟨e,vocabulary e,pass,len,contains e,(vocabulary_len e).trans_eq len⟩

def capPoly : ℕ[X] :=
  X + ((4*(3*X+2)+7) + ((2*X+1)+1 +
    (X+X+C ((Wire.rat.indexed physical).len 0)+X))) + 18*(4*(3*X+2)+7)

def callPoly : ℕ[X] :=
  let stages := 2*(2*X+2)+2
  let t := X*(2*(X+1)+X) + (18*(2*stages+2*(3*X+2))+1)
  (X+1)*((X+1)*((X+1)*(t*stages+t*(3*X+2)+t)))

theorem uniform :
    ∃ W N S : ℕ[X], ∀ q v n, let k := query.len q + n
      Reads (W.eval k) (N.eval k) (scan q v n) ∧
      ∀ o d, scan q v n o = some d → recordWire.len d ≤ S.eval k := by
  refine ⟨messages.comp capPoly,callPoly,expanded.comp capPoly,fun q v n => ?_⟩
  intro k
  have le : capacity q n ≤ capPoly.eval k := by
    simp only [capacity,capPoly,eval_add,eval_mul,eval_X,eval_C,eval_ofNat,eval_one]
    unfold k
    omega
  have count : prefixCalls n = callPoly.eval n := by
    simp only [prefixCalls,perDepth,perTrial,cuts,callPoly,eval_add,eval_mul,eval_X,eval_ofNat,eval_one]
  rw [eval_comp,eval_comp]
  exact ⟨((scan_cost q v n).widen (Engine.monotone _ le)).mono
    (count.le.trans (Engine.monotone _ (Nat.le_add_left ..))),
    fun _ _ hit => (output_bound hit).trans (Engine.monotone _ le)⟩

end ThreeBody.EndpointDiscovery.Patterns

module

public import ThreeBody.EndpointVocabulary
public import ThreeBody.SignRegions

/-! TB-108. A polynomial saturation budget follows from the actual
vocabulary tape. Neither a component bound nor a list of witnesses
is an input to the scan. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Patterns
open BlockArc BlockCheck Storage Signs EndpointDomain
open BlockLearn.Binary (Wire query Engine)

open MvPolynomial in
theorem degree_wire (p : SignPoly) :
    (p.map (algebraMap ℚ ℝ)).totalDegree ≤ polyWire.len p := by
  refine Finset.sup_le fun e he => ?_
  have mem := support_map_subset _ _ he
  have entry : exponentWire.len e + Wire.rat.len (p.coeff e) ≤ polyWire.len p := by
    rw [polyWire,Wire.via_len]
    have h := (exponentWire.pair Wire.rat).member
      (List.mem_map_of_mem (f := fun e => (e,p.coeff e)) (Finset.mem_toList.mpr mem))
    simpa only [Wire.pair_len] using h
  apply le_trans _ ((Nat.le_add_right ..).trans entry)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),exponentWire,Wire.via_len,Wire.indexed,
    Wire.via_len,Wire.tab_len,← coords.sum_comp]
  apply Finset.sum_le_sum
  intro i _
  simp [Wire.unary_len]

theorem pattern_bound (ps : Row) :
    (realized ps).card ≤ (3 + 2 * polyWire.list.len ps)^42 := by
  classical
  have rep (r : realized ps) : ∃ x y, r.val = pattern ps x y :=
    (Finset.mem_filter.mp r.property).2
  choose x y h using rep
  let p := fun i => (ps.get i).map (algebraMap ℚ ℝ)
  have bound := SignCount.weak_bound p (fun r => Sum.elim (x r) (y r)) (by
    intro a b eq
    apply Subtype.ext
    rw [h a,h b,pattern,pattern]
    apply List.filter_congr
    intro u hu
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hu
    exact decide_eq_decide.mpr (eq i))
  rw [Fintype.card_coe,Fintype.card_congr coords,Fintype.card_fin] at bound
  apply bound.trans
  apply Nat.pow_le_pow_left
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  apply le_trans (b := ∑ i, polyWire.len (ps.get i)) (Finset.sum_le_sum fun i _ => degree_wire _)
  rw [Wire.list,Wire.via_len,Wire.dep_len,Wire.tab_len]
  exact Nat.le_add_left ..

open Polynomial

def scanBudget : ℕ[X] := X + 2*(X+1)*(3+2*X)^42 + 1

variable {q : Query} {d : Data} {v : ℕ → Row} {o : Request.Solver} {j k n : ℕ}

/-- No charge for any grouping, repetition or number of rows in
the hidden record. The list and numerical fields alone are bounded. -/
structure CoverAt (v : ℕ → Row) (j k : ℕ) (d : Data) : Prop where
  index : j ≤ k
  size : polyWire.list.len (v j) ≤ k
  uses : covered (v j) d
  depth : top d ≤ k
  order : d.order ≤ k
  radius : BlockLearn.Bits k d.R
  answer : ∀ i, BlockLearn.Bits k (d.answer i)

theorem cover_of_length (cover : covered (v j) d) (index : j ≤ k)
    (size : polyWire.list.len (v j) ≤ k) (len : recordWire.len d ≤ k) :
    CoverAt v j k d := by
  refine ⟨index,size,cover,(depth_le d).trans len,?_,?_,?_⟩
  all_goals
    simp only [recordWire,Wire.via_len,Wire.pair_len,Wire.unary_len] at len
  · omega
  · exact (BlockLearn.Binary.Fraction.height _).mono (by omega)
  · exact fun i => (BlockLearn.Binary.Fraction.height _).mono
      ((indexed _ physical d.answer i).trans (by omega))

theorem bounded_recovery (ok : Answers o) (pass : Pass q d) (c : CoverAt v j k d)
    (cap : scanBudget.eval k ≤ n) :
    ∃ e, scan q v n o = some e ∧ Pass q e ∧ Correct q.input q.T q.p (fun i => (e.answer i:ℝ)) := by
  simp only [scanBudget,eval_add,eval_mul,eval_X,eval_one,eval_ofNat,eval_pow] at cap
  have le : k ≤ n := by omega
  apply scan_hit ok (c.index.trans le) (c.size.trans le) (c.depth.trans le)
  apply search_fields ok pass rfl c.uses (c.order.trans le) (c.radius.mono le)
    (fun i => (c.answer i).mono le)
  have a := c.depth
  have size := c.size
  have b : (realized (v j)).card ≤ (3+2*k)^42 :=
    (pattern_bound _).trans (Nat.pow_le_pow_left (by omega) _)
  exact (Nat.mul_le_mul (show 2 * (top d+1) ≤ 2*(k+1) by omega) b).trans_lt (by omega)

theorem Fits.covered {c : Plan} (h : Fits c d) : covered c.signs d := by
  intro t ht r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ht
  have le : i ≤ c.m := by rw [← h.1,top]; omega
  rcases List.mem_append.mp hr with left | right
  · exact h.2.2.2 (i,false) le r (by simpa [field,hi] using left)
  · exact h.2.2.2 (i,true) le r (by simpa [field,hi] using right)

/-- A converse for the very same list sequence, including the index. -/
theorem cover_of_hit (ok : Answers o) (hit : scan q v n o = some d) :
    Pass q d ∧ ∃ i ≤ n, CoverAt v i (3*n+2) d := by
  obtain ⟨b,hb,i,hi,size,m,hm,win⟩ := source hit
  obtain ⟨fit,pass,_⟩ := sound ok win
  refine ⟨pass,i,by omega,by omega,by omega,fit.covered,?_,?_,?_,?_⟩
  · rw [fit.1]; exact hm.trans (by omega)
  · rw [fit.2.2.1]; simp only [plan]; omega
  · rw [fit.2.1]; exact (radius_bits ..).mono (by omega)
  · rw [solution_eq win]
    intro a
    exact (select_bits ..).mono (by omega)

/-- Uniform decision interaction up to the first acceptance. The
prefix index is an output of this theorem, not advice to the search. -/
theorem first_acceptance :
    ∃ W N S : ℕ[X], ∀ {q v j k d o}, Answers o → Pass q d → CoverAt v j k d →
      let u := query.len q + k
      ∃ n ≤ scanBudget.eval k, (∀ i < n, scan q v i o = none) ∧
        Reads (W.eval u) (N.eval u) (scan q v n) ∧
        ∃ e, scan q v n o = some e ∧ recordWire.len e ≤ S.eval u ∧ Pass q e ∧
          Correct q.input q.T q.p (fun i => (e.answer i:ℝ)) := by
  classical
  obtain ⟨W,N,S,price⟩ := uniform
  let B := X + scanBudget
  refine ⟨W.comp B,N.comp B,S.comp B,?_⟩
  intro q v j k d o ok pass cover u
  obtain ⟨t,hit,_⟩ := bounded_recovery ok pass cover le_rfl
  have ex : ∃ n, scan q v n o ≠ none := ⟨_,by rw [hit]; simp⟩
  let n := Nat.find ex
  have high : n ≤ scanBudget.eval k := Nat.find_min' ex (by rw [hit]; simp)
  have le : query.len q + n ≤ B.eval u := by
    rw [show B = X + scanBudget from rfl,eval_add,eval_X]
    exact Nat.add_le_add (Nat.le_add_right ..) (high.trans (Engine.monotone _ (Nat.le_add_left ..)))
  obtain ⟨e,eq⟩ := Option.ne_none_iff_exists'.mp (Nat.find_spec ex)
  obtain ⟨tree,out⟩ := price q v n
  have good := (cover_of_hit ok eq).1
  rw [eval_comp,eval_comp,eval_comp]
  exact ⟨n,high,fun i hi => not_not.mp (Nat.find_min ex hi),
    (tree.widen (Engine.monotone W le)).mono (Engine.monotone N le),
    e,eq,(out o e eq).trans (Engine.monotone S le),good,good.certified.sound⟩

end ThreeBody.EndpointDiscovery.Patterns

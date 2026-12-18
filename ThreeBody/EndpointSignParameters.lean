module

public import ThreeBody.EndpointSignInput

/-! TB-108. Recover the parameters of fixed-block real elimination
from arbitrary encoded formulas, including repetitions and zeros.
This bounds the input to the decision theorem, not its running time. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Signs
open BlockLearn.Binary MvPolynomial

theorem parameters (a : Formula) :
    let k := wire.len a
    (code a).length ≤ k ∧ ∀ z ∈ code a,
      z.2.2.support.card ≤ k ∧ z.2.2.totalDegree ≤ 63*k ∧
      ∀ e, (z.2.2.coeff e).natAbs.size ≤ k := by
  intro k
  have data := unpack (w := token) (xs := code a) (le_refl k)
  refine ⟨data.1,?_⟩
  rintro ⟨b,c,p⟩ hz
  have le := data.2 _ hz
  simp only [token,Wire.pair_len] at le
  have len : integer.len p ≤ k := by omega
  rw [integer,Wire.via_len] at len
  have terms := unpack len
  have entry (e) (he : e ∈ p.support) : powers.len e + Wire.int.len (p.coeff e) ≤ k := by
    have h := terms.2 (e,p.coeff e) (List.mem_map_of_mem (Finset.mem_toList.mpr he))
    simpa only [Wire.pair_len] using h
  refine ⟨by simpa using terms.1,?_,?_⟩
  · refine Finset.sup_le fun e he => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    apply (Finset.sum_le_card_nsmul _ _ k ?_).trans
    · simp [Fintype.card_congr indices]
    · intro i _
      have h : Wire.unary.len (e i) ≤ powers.len e := by
        rw [powers,Wire.via_len]
        exact indexed Wire.unary indices (Finsupp.equivFunOnFinite e) i
      rw [Wire.unary_len] at h
      exact (Nat.le_succ _).trans (h.trans ((Nat.le_add_right ..).trans (entry e he)))
  · intro e
    by_cases he : e ∈ p.support
    · have h := entry e he
      simp only [Wire.int,Wire.via_len,Wire.pair_len,Wire.nat_len] at h
      exact (show (p.coeff e).natAbs.size ≤ k by omega)
    · simp [notMem_support_iff.mp he]

open Classical in
theorem semantic_oracle : ∃ oracle, Answers oracle := by
  refine ⟨fun xs => decide (Sat (wire.get xs).1),?_⟩
  intro a
  have read := wire.parse a []
  simp only [List.append_nil] at read
  simp [read]

end ThreeBody.EndpointDiscovery.Signs

module

public import ThreeBody.EndpointRobust
public import ThreeBody.EndpointShortest
import Mathlib.Tactic.Linarith

/-! TB-108. The shortest exact-flow robust record measures the
shortest polynomial certificate to within one bit, at every depth. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery
open BlockArc BlockCheck BlockLearn.Binary Storage EndpointDomain
open BlockLearn (ulp ulp_anti ulp_pos)

def robustSize (q : Query) := sInf {k | ∃ d, Robust q d ∧ recordWire.len d = k}

theorem raise_size (d : Data) :
    recordWire.len {d with order := d.order+1} = recordWire.len d + 1 := by
  simp only [recordWire,Wire.via_len,Wire.pair_len,Wire.unary_len]
  omega

variable {q : Query} {d : Data}

theorem robust_size (ok : Pass q d) :
    (∃ u, Robust q u ∧ recordWire.len u = robustSize q) ∧
    robustSize q ≤ shortest q ∧ shortest q ≤ robustSize q + 1 := by
  let S := {k | ∃ u, Robust q u ∧ recordWire.len u = k}
  obtain ⟨c,hc,len⟩ := (shortest_spec ok).1
  have mem : shortest q ∈ S := ⟨c,hc.robust,len⟩
  have h := Nat.sInf_mem (Set.nonempty_of_mem mem)
  refine ⟨h,Nat.sInf_le mem,?_⟩
  obtain ⟨u,r,e⟩ := h
  have p := (shortest_spec (r.raise (Nat.lt_succ_self _))).2
  rw [raise_size,e] at p
  exact p

/-- A common disturbance scale read solely from a bit budget.
The witness can be any passing record within that budget. -/
theorem noise_floor (ok : Pass q d) {s : ℕ} (small : recordWire.len d ≤ s) :
    ulp s ≤ noise d := by
  have lt : d.order + 1 ≤ s := by
    simp only [recordWire,Wire.via_len,Wire.pair_len,Wire.unary_len] at small
    omega
  apply (ulp_anti lt).trans
  rw [noise,show ulp (d.order+1) = ulp d.order / 2 by rw [ulp,ulp,pow_succ,div_div]]
  have pos := ulp_pos d.order
  linarith only [pos,le_mul_of_one_le_left pos.le ok.small.1]

end ThreeBody.EndpointDiscovery

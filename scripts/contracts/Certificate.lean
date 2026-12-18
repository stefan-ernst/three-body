import Ordinary
import ThreeBody.BlockStart
import ThreeBody.BlockMachine
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace Review
open ThreeBody BlockCheck BlockLearn Set

def accurate (x v : State) (z : Answer) (p : ℕ) :=
  Real.sqrt ((∑ i : Fin 3, ∑ k : Fin 3, (x i k - (z (.inl (i,k)) : ℝ))^2) +
             (∑ i : Fin 3, ∑ k : Fin 3, (v i k - (z (.inr (i,k)) : ℝ))^2)) ≤ 1/2^p

theorem readout (x v : State) (z : Answer) (p : ℕ) :
    (Real.sqrt (∑ i, (BlockArc.physical x v i - (z i : ℝ))^2) ≤ 1/2^p) ↔
      accurate x v z p := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rfl

-- No existence, stability, or accuracy assumption; uniqueness is against
-- independently specified motions, including both endpoints in either order.
theorem certificate (q : Query) (c : Candidate) (z : Answer) (ok : check q c = some z) :
    let moves := motion (fun i => q.m i) (fun i k => q.x i k) (fun i k => q.v i k) q.T
    ∃ x v, moves x v ∧
      (∀ y u, moves y u → ∀ t ∈ Icc (min 0 (q.T:ℝ)) (max 0 (q.T:ℝ)),
        x t = y t ∧ v t = u t) ∧ accurate (x q.T) (v q.T) z q.p := by
  obtain ⟨x,v,h,unique,err⟩ := BlockCheck.sound q c ok
  exact ⟨x,v,(arc ..).mp h,fun y u g => unique y u ((arc ..).mpr g),(readout ..).mp err⟩

-- One candidate must accept both a strictly negative and a strictly positive date.
theorem two_dates (m : Fin 3 → ℚ) (x v : Fin 3 → Fin 3 → ℚ) (p : ℕ)
    (hm : ∀ i, 0 < m i) (hx : ∀ i j, i ≠ j → 0 < ∑ k, (x j k - x i k)^2) :
    ∃ (T : ℚ) (c : Candidate) (z : Answer), 0 < T ∧
      check ⟨m,x,v,T,p⟩ c = some z ∧ check ⟨m,x,v,-T,p⟩ c = some z := by
  obtain ⟨d,c,h⟩ := local_acceptance ⟨m,x,v,0,p⟩ hm hx
  have hp : 0 < (1:ℚ)/2^d := by positivity
  exact ⟨_,c,_,hp,h _ (abs_of_pos hp).le,h _ (by rw [abs_neg,abs_of_pos hp])⟩

-- Instantiate the hypotheses with unequal masses, a triangle, and a velocity
-- out of its plane. No particular time scale is inferred from this witness.
theorem witness (p : ℕ) :
    let m : Fin 3 → ℚ := ![1,2,3]
    let x : Fin 3 → Fin 3 → ℚ := ![0, ![1,0,0], ![0,1,0]]
    let v : Fin 3 → Fin 3 → ℚ := ![![0,0,1], 0, 0]
    ∃ (T : ℚ) (c : Candidate) (z : Answer), 0 < T ∧
      check ⟨m,x,v,T,p⟩ c = some z ∧ check ⟨m,x,v,-T,p⟩ c = some z := by
  apply two_dates
  · intro i; fin_cases i <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | norm_num [Fin.sum_univ_three]

-- A lossy input or output encoding could make a complexity bound meaningless.
theorem wire {α : Type} (w : Binary.Wire α) : Function.Injective w.put := by
  intro x y e
  have h := w.parse x []
  rw [e,w.parse] at h
  exact (Prod.mk.inj h).1.symm

theorem encodings : Function.Injective Binary.query.put ∧ Function.Injective Binary.candidate.put :=
  ⟨wire _,wire _⟩

theorem search (r d : ℕ) :
    ∃ P : Polynomial ℕ, ∀ B q, Uniform.Promised r d B q →
      ∃ j < P.eval (B + (q.T.num.natAbs.size + q.T.den.size + 1) + q.p + 1),
        (∀ i < j, check q (Search.trial q i) = none) ∧
        check q (Search.trial q j) = some (Search.trial q j).answer ∧
        Search.run q = some (Search.trial q j) := by
  obtain ⟨P,h⟩ := Uniform.search r d
  refine ⟨P, fun B q a => ?_⟩
  obtain ⟨j,ltj,f,out,_⟩ := h B q a
  exact ⟨j,ltj,fun i => f.skipped i (Nat.zero_le i),f.accepted,out⟩

end Review

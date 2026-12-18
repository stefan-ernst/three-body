module
public import ThreeBody.BlockMachine

/-! TB-70. It suffices to have the analytic witnesses at one finite
scale. The bound and the choice of scale are external to the machine. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary
open Turing Polynomial BlockCheck ThreeBody.BlockLearn.Uniform

def FiniteGuarantee (e : Engine) :=
  ∀ r d : ℕ, ∃ (T : ℕ) (Q : ℕ[X]), ∀ (B : ℕ) (q : Query),
    let N := inputSize B q
    InputBits q N → (∀ i, 0 < q.m i) → (∀ i j, i ≠ j → 0 < q.square i j) →
    Horizon q r (T+(N+4)^d+(N+4)) →
    ∃ j, Result q B j ∧ Nonempty (TM2OutputsInTime e.machine (query.put q)
      (some (candidate.put (Search.trial q j))) (Q.eval N))

theorem Engine.oneScale {e : Engine} {p : ℕ[X]} (body : e.Trial p) : FiniteGuarantee e := by
  intro r d
  obtain ⟨T,h⟩ := Uniform.scheduled r
  let P := attempts r d T
  refine ⟨T,Engine.time P p,?_⟩
  intro B q N bits mass apart theory
  let t := T+(N+4)^d+(N+4)
  obtain ⟨j,bound,first,out⟩ := h t (by unfold t; omega) q
    (by unfold t N inputSize; omega) mass apart theory
  have le : j ≤ P.eval N := by
    simpa only [P,attempts,eval_add,eval_pow,eval_C,eval_X,eval_ofNat,eval_one,
      Uniform.width,t] using bound.le
  let m := p.eval (22*(4*N+7)+(N+1)+P.eval N)
  have size := (query_len bits).trans
    (Nat.add_le_add_left (show q.p+1 ≤ N+1 by unfold N inputSize; omega) _)
  have cost (i) (hi : i ≤ j) := (body q i).mono
    (Engine.monotone p (Nat.add_le_add size (hi.trans le)))
  refine ⟨j,⟨first,out,fun i _ => Heights.trial bits i,BlockCheck.sound _ _ first.accepted⟩,?_⟩
  have run := e.execute (query.put q) (candidate.put (Search.trial q j)) j m
  have reject (i) (hi : i < j) := cost i hi.le
  have accept := cost j le_rfl
  simp only [first.accepted] at accept
  have result := run (fun i hi => by
    simpa only [first.skipped i (Nat.zero_le _) hi] using reject i hi) accept
  apply Engine.Steps.mono result
  simp only [Engine.time,eval_add,eval_mul,eval_comp,eval_X,eval_ofNat,eval_one]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _
end ThreeBody.BlockLearn.Binary

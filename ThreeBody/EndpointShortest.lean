module

public import ThreeBody.EndpointShortLaunch
public import ThreeBody.EndpointMeshTime
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Positivity

/-! TB-108. Compare the literal search with the minimum number of
bits of any passing record. Neither a mesh restriction nor a cap
appears in the minimum. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery
open BlockCheck BlockLearn.Binary Storage EndpointDomain Filter Polynomial
open Turing StateTransition

def shortest (q : Query) := sInf {k | ∃ d, Pass q d ∧ recordWire.len d = k}

theorem shortest_spec {q : Query} {d : Data} (ok : Pass q d) :
    (∃ u, Pass q u ∧ recordWire.len u = shortest q) ∧ shortest q ≤ recordWire.len d := by
  let S := {k | ∃ u, Pass q u ∧ recordWire.len u = k}
  have mem : recordWire.len d ∈ S := ⟨d,ok,rfl⟩
  exact ⟨Nat.sInf_mem (Set.nonempty_of_mem mem),Nat.sInf_le mem⟩

namespace ShortStage

theorem constants : ∃ c : ℕ, 0 < c ∧ 320*BlockLearn.Cell.scale (fun _ => 1) ≤ (c:ℝ) := by
  obtain ⟨c,h⟩ := exists_nat_gt (320*BlockLearn.Cell.scale (fun _ => 1))
  exact ⟨c+1,Nat.succ_pos _,h.le.trans (Nat.cast_le.mpr (Nat.le_succ _))⟩

theorem slow {c : ℕ} (hc : 0 < c) (large : 320*BlockLearn.Cell.scale (fun _ => 1) ≤ (c:ℝ))
    (P : ℕ[X]) :
    ∀ᶠ n : ℕ in atTop, let q := family c n
      P.eval (query.len q + shortest q) < 2^n := by
  let B : ℕ[X] := C (10^20) * (C c + X + 1)
  filter_upwards [(Mesh.slower (P.comp B)).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))]
    with n small
  intro q
  have le : query.len q + shortest q ≤ B.eval n := by
    simp only [B,eval_mul,eval_C,eval_add,eval_one,eval_X]
    exact (Nat.add_le_add_left (shortest_spec (accepted hc large n)).2 _).trans (linear c n)
  rw [eval_comp] at small
  apply (Engine.monotone P le).trans_lt
  have lt := (div_lt_iff₀ (by positivity : (0:ℝ) < 2^n)).mp small
  rw [one_mul] at lt
  exact_mod_cast lt

theorem separation_cost :
    ∃ c : ℕ, 0 < c ∧ ∀ P : ℕ[X], ∀ᶠ n : ℕ in atTop, let q := family c n
      0 < q.T ∧ Pass q (witness c n) ∧
      (∃ u, Pass q u ∧ recordWire.len u = shortest q) ∧
      P.eval (query.len q + shortest q) < 2^n ∧
      (∀ i test, Pass q (Mesh.trial test q i) → 2^n < i) ∧
      ∀ e : Engine, Mesh.Sequential e q → ∀ z : e.machine.Cfg,
        ∀ run : EvalsTo e.machine.step (initList e.machine (query.put q)) (some z),
          e.machine.step z = none → 2^n < run.steps := by
  obtain ⟨c,hc,large⟩ := constants
  refine ⟨c,hc,fun P => ?_⟩
  filter_upwards [slow hc large P] with n small
  have ok := accepted hc large n
  refine ⟨positive hc n,ok,(shortest_spec ok).1,small,?_,?_⟩
  · intro i test pass
    have le := Mesh.delay pass 0 1 (by decide)
    rw [reciprocal] at le
    exact_mod_cast (lt_add_one _).trans_le le
  · intro e seq z run halt
    have le := Mesh.time seq run halt 0 1 (by decide)
    rw [reciprocal] at le
    exact_mod_cast (lt_add_one _).trans_le le

end ShortStage
end ThreeBody.EndpointDiscovery

module

public import ThreeBody.EndpointMeshScale
public import ThreeBody.EndpointScheduler

/-! TB-108. A bit-step lower bound for engines respecting the literal
mesh order. No bounds on individual trials, solver or workspace. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Mesh
open BlockCheck BlockLearn.Binary Turing StateTransition Filter

/-- On impossible slots the engine must reach the reject instruction.
No behavior is specified on any slot where some test could pass. -/
def Sequential (e : Engine) (q : Query) :=
  ∀ i, (∀ test, ¬ EndpointDomain.Pass q (trial test q i)) →
    Nonempty (EvalsTo e.machine.step (e.frame (query.put q) i (some e.start))
      (some (e.frame (query.put q) i none)))

theorem time {e : Engine} {q : Query} (seq : Sequential e q) {z : e.machine.Cfg}
    (run : EvalsTo e.machine.step (initList e.machine (query.put q)) (some z))
    (halt : e.machine.step z = none) (a b : Body) (ne : a ≠ b) :
    (separation (q.input.p a) (q.input.p b))⁻¹ + 1 ≤ (run.steps:ℝ) := by
  obtain ⟨i,le,test,ok⟩ := EndpointTensor.Machine.counter_lower
    (eligible := fun i => ∃ test, EndpointDomain.Pass q (trial test q i))
    (fun i no => seq i (fun test pass => no ⟨test,pass⟩)) run halt
  exact (delay ok a b ne).trans (Nat.cast_le.mpr le)

theorem slow (q : Query) (h : (q.T:ℝ) ∈ Spatial.Clip.domain q.input) (P : Polynomial ℕ) :
    ∀ᶠ n : ℕ in atTop, let u := shrink q n
      ∀ e : Engine, Sequential e u → ∀ z : e.machine.Cfg,
        ∀ run : EvalsTo e.machine.step (initList e.machine (query.put u)) (some z),
        e.machine.step z = none → P.eval (query.len u) < run.steps := by
  filter_upwards [gap_cost q h P] with n small
  intro u e seq z run halt
  exact_mod_cast (small.trans (lt_add_one _)).trans_le (time seq run halt 0 1 (by decide))

end ThreeBody.EndpointDiscovery.Mesh

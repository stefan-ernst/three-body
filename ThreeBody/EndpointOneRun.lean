module

public import ThreeBody.EndpointOneStage
public import ThreeBody.EndpointSharpWeight

/-! TB-108. A rational program and its exact success domain. The
fixed affine forms are implicit in the returned packet. -/
@[expose] public section
namespace ThreeBody.EndpointDiscovery.OneStage
open BlockCheck EndpointDomain BlockLearn.Binary

structure Packet where
  R : ℚ
  d : ℕ
  y : Answer

def run (q : Query) : Option Packet :=
  let w := 20 * |q.T| * EndpointPolynomial.size q.m
  if decide ((∀ i, 0 < q.m i) ∧ (∀ i j, i ≠ j → 0 < q.square i j) ∧
      0 ≤ Fifth.a w (u q) ∧ 0 ≤ Fifth.gap w (u q)) then
    some ⟨1 + Fifth.upper w (u q) (height q),order q,answer q⟩
  else none

noncomputable def Packet.expand (q : Query) (v : Packet) : Data :=
  ⟨v.R,v.d,[(EndpointForms.maskForm (EndpointForms.seed (EndpointForms.launch q)),
    [EndpointForms.box q.tolerance fun i => MvPolynomial.X (.inr (.inl i) : Storage.Vars) -
      MvPolynomial.C (v.y i)])],v.y⟩

theorem run_eq (q : Query) : run q =
    if fits q then some ⟨radius q,order q,answer q⟩ else none := by
  by_cases mass : ∀ i, 0 < q.m i
  · unfold run
    rw [← EndpointPolynomial.sharp mass]
    rfl
  · simp [run,fits,mass]

theorem success (q : Query) : (run q).isSome = true ↔ ∃ d, Pass q d ∧ top d = 0 := by
  rw [← complete,run_eq]
  cases fits q <;> simp

theorem verified {q : Query} {v : Packet} (hit : run q = some v) :
    Pass q (v.expand q) ∧ Storage.recordWire.len (v.expand q) ≤ 10^22*(query.len q+1) := by
  rw [run_eq] at hit
  split at hit
  next ok =>
    obtain rfl := Option.some.inj hit
    exact ⟨accepted ok,linear ok⟩
  next => contradiction

end ThreeBody.EndpointDiscovery.OneStage

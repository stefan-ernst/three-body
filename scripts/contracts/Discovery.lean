import Endpoints
import ThreeBody.EndpointLabels
import ThreeBody.EndpointLocal

namespace Review
open ThreeBody BlockCheck EndpointDomain EndpointDiscovery

-- A label is the result of the recursion, including its rounded second
-- start. Count calls even at hits, without assuming a successful record.
theorem recursive_label {b n : ℕ} (p : Learner b n) (M : Learner.Model b n)
    (ok : p.Spec M) (k : ℕ) (hk : k ≤ M.m) (x : Answer)
    (hx : (fun i => (x i : ℝ)) ∈ M.W k) :
    let z := p.run k (p.fresh k) x
    dist (fun i => (z.1.1 i : ℝ)) (M.A k (fun i => (x i : ℝ))) ≤ M.E k ∧
    z.1.2 ≤ 1 + 2 * (k * (n * (b*b + p.a*b))) :=
  Learner.label ok hk x hx

-- Test the actual record for any eligible top mask, not just existence
-- of some passing record or a guarantee conditional on its acceptance.
theorem discovery {b c n : ℕ} (q : Query) (a : Recipe b c) (p : Learner b n)
    (M : Learner.Model b n) (C : Carriers) (D : EndpointForms.Mask)
    (depth : a.m ≤ M.m) (g : Margins q (a.trained p).trial C M.A M.L)
    (spec : p.Spec M) (maps : a.Training C M) (guards : a.GuardInputs C M.A)
    (root : EndpointForms.region D ⊆ C a.m)
    (launch : (fun i => EndpointRelation.start q (.inl i)) ∈ EndpointForms.region D) :
    let data := (a.trained p).trial.build q D
    data.stages.length = a.m + 1 ∧ Pass q data ∧ predicts q data.answer := by
  have ok := Recipe.discover depth g spec maps guards root launch
  exact ⟨List.length_ofFn,ok,domains _ _ ok⟩

-- One rational certificate before all dates. Require arbitrarily many
-- levels, both signs, all ordinary rational launches and all precisions.
theorem endpoint_neighborhood (m : Fin 3 → ℚ) (x v : Fin 3 → Fin 3 → ℚ) (p k : ℕ)
    (hm : ∀ i, 0 < m i) (hx : ∀ i j, i ≠ j → 0 < ∑ l, (x j l - x i l)^2) :
    ∃ (data : Data) (δ : ℝ), data.stages.length = k + 1 ∧ 0 < δ ∧
      ∀ T : ℚ, |(T:ℝ)| < δ →
        Pass ⟨m,x,v,T,p⟩ data ∧ predicts ⟨m,x,v,T,p⟩ data.answer := by
  let q : Query := ⟨m,x,v,0,p⟩
  obtain ⟨d,R,ε,δ,_,pos,ok⟩ := local_pass q hm hx k
  let t := localTrial (EndpointForms.launch q) k d R ε
  refine ⟨t.build q (EndpointForms.seed (EndpointForms.launch q)),δ,
    List.length_ofFn,pos,fun T ht => ?_⟩
  exact ⟨ok T ht,domains _ _ (ok T ht)⟩

end Review

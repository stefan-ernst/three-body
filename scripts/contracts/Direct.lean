import Certificate
import ThreeBody.EndpointMachine
import ThreeBody.BlockMargin

namespace Review.Direct
open ThreeBody BlockLearn BlockCheck Turing

def solves (q : Query) := motion (fun i => q.m i) (fun i k => q.x i k)
  (fun i k => q.v i k) q.T

def encode := (Binary.Wire.rat.indexed Binary.physicalIndex).put

def timed (e : Binary.Engine) (q : Query) (t : ℕ) :=
  ∃ z, Nonempty (TM2OutputsInTime e.machine (Binary.query.put q) (some (encode z)) t) ∧
    ∃ x v, solves q x v ∧ accurate (x q.T) (v q.T) z q.p

-- Quantify over every terminal configuration, even one with leftover
-- scratch data. The converse must work at all precisions for one motion.
def ordinary (e : Binary.Engine) :=
  (∀ (q : Query) (c : e.machine.Cfg),
    StateTransition.EvalsTo e.machine.step (initList e.machine (Binary.query.put q)) (some c) →
    e.machine.step c = none →
    ∃ z, c = haltList e.machine (encode z) ∧ ∃ x v, solves q x v ∧
      (∀ y u, solves q y u → ∀ t ∈ Set.Icc (min 0 (q.T:ℝ)) (max 0 (q.T:ℝ)),
        x t = y t ∧ v t = u t) ∧ accurate (x q.T) (v q.T) z q.p) ∧
  (∀ q x v, solves q x v → ∃ Q : Polynomial ℕ, ∀ p : ℕ, ∃ z,
    Nonempty (TM2OutputsInTime e.machine (Binary.query.put {q with p := p})
      (some (encode z)) (Q.eval p)) ∧ accurate (x q.T) (v q.T) z p)

def direct (e : Binary.Engine) :=
  ordinary e ∧
  (∀ (q : Query) (σ : ℚ), (∀ i, 0 < q.m i) → (∀ i j, i ≠ j → 0 < q.square i j) →
    ReturnCell.Geometry q σ → ∃ Q : Polynomial ℕ, ∀ (T : ℚ) (p : ℕ),
    (if T < 0 then -1 else 1 : ℚ) = σ → timed e {q with T, p}
      (Q.eval (T.num.natAbs.size + T.den.size + 1 + p + 1))) ∧
  (∀ q z t, Nonempty (TM2OutputsInTime e.machine (Binary.query.put q) (some (encode z)) t) →
    (t:ℚ) < |q.T| → ∃ i ≤ t, check q (Search.trial q i) = some z) ∧
  (∃ P : Polynomial ℕ, ∀ q i, check q (Search.trial q i) ≠ none →
    timed e q (P.eval ((Binary.query.put q).length + i)))

open EndpointTensor.Machine

theorem result {e q t} (h : Answered e q t) : timed e q t := by
  obtain ⟨z,r,x,v,s,_,err⟩ := h
  exact ⟨z,r,x,v,(arc ..).mp s,(readout ..).mp err⟩

theorem base {e P} (h : General e P) : ordinary e := by
  constructor
  · intro q c r stop
    obtain ⟨z,eq,x,v,s,uniq,err⟩ := h.halts q c r stop
    exact ⟨z,eq,x,v,(arc ..).mp s,fun y u g => uniq y u ((arc ..).mpr g),(readout ..).mp err⟩
  · intro q x v sol
    have s := (arc q.input q.T x v).mpr sol
    obtain ⟨Q,all⟩ := h.fixed q ⟨x,v,s⟩
    refine ⟨Q,fun p => ?_⟩
    obtain ⟨z,r,y,u,_,uniq,err⟩ := all p
    obtain ⟨ex,ev⟩ := uniq x v s _ Set.right_mem_uIcc
    rw [← ex,← ev]
    exact ⟨z,r,(readout ..).mp err⟩

theorem contract {e P} (h : Guarantees e P) : direct e := by
  refine ⟨base h.toGeneral,?_,h.fast,P,fun q i ok => result (h.block q i ok)⟩
  intro q σ pos apart geom
  obtain ⟨Q,all⟩ := h.recurrent q σ pos apart geom
  exact ⟨Q,fun T p sign => result (all T p sign)⟩

theorem tables : ∃ e, ordinary e ∧ ∀ q z t,
    Nonempty (TM2OutputsInTime e.machine (Binary.query.put q) (some (encode z)) t) →
      |q.T| ≤ (t:ℚ) := by
  obtain ⟨e,_,h,cost⟩ := tensor_only
  exact ⟨e,base h,cost⟩

theorem checked : Function.Injective encode ∧ ∃ e, direct e := by
  obtain ⟨e,_,h⟩ := universal
  exact ⟨wire _,e,contract h⟩

/-- Real comparison starts need no encoding. Both flights use the
requested direction, with the velocity flipped for backward dates. -/
theorem separated (q : Query) (a : Spatial.Input) (x v y w : Path 3) (g : ℕ)
    (first : Spatial.Clip.Flight (BlockArc.launch q.input (decide ((q.T:ℝ) < 0)))
      x v |(q.T:ℝ)|)
    (second : Spatial.Clip.Flight (BlockArc.launch a (decide ((q.T:ℝ) < 0)))
      y w |(q.T:ℝ)|)
    (same : a.m = q.input.m)
    (near : dist (BlockArc.graph q.input.p q.input.v) (BlockArc.graph a.p a.v) ≤
      1/(2:ℝ)^g)
    (apart : 2*(1/(2:ℝ)^q.p) < separation (x |(q.T:ℝ)| 0) (x |(q.T:ℝ)| 1) -
      separation (y |(q.T:ℝ)| 0) (y |(q.T:ℝ)| 1)) :
    (∀ c z, check q c = some z → g ≤ 9*(Binary.candidate.put c).length+5) ∧
    (∀ (e : Binary.Engine) (P : Polynomial ℕ), BodyRuns (race fallback) e P →
      ∀ z t, Nonempty (TM2OutputsInTime e.machine (Binary.query.put q)
        (some (encode z)) t) → |q.T| ≤ (t.sqrt:ℚ) ∨ g ≤ 54*t.sqrt+41) := by
  have lower := fun (c : Candidate) (h : ℕ) (z : Answer) (ok : check q c = some z)
      (bits : BlockMargin.Header c h) =>
    BlockMargin.separation_cost (g := g) first second same near apart ok bits
  exact ⟨fun c z ok => lower c _ z ok (BlockMargin.serialized c),
    fun _ _ r _ _ out => BlockMargin.runtime r out lower⟩

end Review.Direct

import EulerCircle
import EulerRuntime

noncomputable section
namespace Review.EulerOrder
open ThreeBody ThreeBody.Local BlockCheck EndpointDomain EndpointDiscovery
open BlockLearn.Binary Filter Polynomial

def input (n : ℕ) : Query :=
  ⟨![20/7,2/7,20/7], ![![-1,0,0],![0,0,0],![1,0,0]],
    ![![0,1,0],![0,0,0],![0,-1,0]], n, 88⟩

def minimum (q : Query) := sInf {l | ∃ d, Pass q d ∧ Storage.recordWire.len d = l}

open Foundation Foundation.EulerTail Foundation.EulerTail.Precision
open Set Real

theorem rotation (n : ℕ) :
    let x := fun t : ℝ => unpack (line (cos (-t) • A + sin (-t) • B))
    let v := fun t : ℝ => unpack (-line ((-sin (-t)) • A + cos (-t) • B))
    Local.Spatial.Clip.Arc (input n).input x v n ∧
    (∀ y w, Local.Spatial.Clip.Arc (input n).input y w n →
      ∀ t ∈ Icc (0:ℝ) n, x t = y t ∧ v t = w t) ∧
    ∀ t ∈ Icc (0:ℝ) n, separation (x t 0) (x t 1) = 1 ∧
      gap (revX (turnDate n)) t < 1 :=
  Foundation.EulerTail.Precision.direct n

theorem every_record (n : ℕ) (hn : 1 ≤ n) :
    (∀ d, Pass (input n) d → 3*n < d.order) ∧
    (∃ d, Pass (input n) d ∧ Storage.recordWire.len d = minimum (input n)) ∧
    3*n < minimum (input n) :=
  Foundation.EulerTail.Precision.required_order hn

theorem wire_lower (n : ℕ) (hn : 1 ≤ n) (d : EndpointDomain.Data) (a : Pass (input n) d) :
    3*n < d.order ∧ 3*n < Storage.recordWire.len d := by
  have lt := (every_record n hn).1 d a
  refine ⟨lt,lt.trans_le ?_⟩
  simp only [Storage.recordWire,Wire.via_len,Wire.pair_len,Wire.unary_len]
  omega

theorem binary (P : ℕ[X]) :
    ∀ᶠ j : ℕ in atTop, P.eval (query.len (input (2^j))) < minimum (input (2^j)) :=
  Foundation.EulerTail.Precision.expensive P

theorem every_block (n : ℕ) (hn : 1 ≤ n) (c : Candidate) (y : Answer)
    (pass : BlockCheck.check (input n) c = some y) :
    3*n ≤ 9*(candidate.put c).length+5 :=
  Precision.every_block hn c y pass

open EndpointTensor.Machine Turing

def output (e : Engine) (n : ℕ) (y : Answer) (t : ℕ) :=
  Nonempty (TM2OutputsInTime e.machine (query.put (input n))
    (some ((Wire.rat.indexed physicalIndex).put y)) t)

/-- Require actual runs and the lower bound for the same machine.
The multiplier is on elapsed time, not on the binary input length. -/
theorem combined :
    ∃ (e : Engine) (U P : ℕ[X]), BodyRuns (race fallback) e U ∧ Guarantees e P ∧
      (∀ n, ∃ y t, output e n y t) ∧
      (∀ n y t, output e n y t → n ≤ 18*t.sqrt+13) ∧
      (∀ Q : ℕ[X], ∀ᶠ j : ℕ in atTop, ∀ y t, output e (2^j) y t →
        Q.eval (query.put (input (2^j))).length < t) := by
  obtain ⟨e,U,run⟩ := implementation
  refine ⟨e,U,_,run,of_runs run,?_,fun _ _ _ r => paid_date run r,
    no_uniform_bound run⟩
  intro n
  have ord : ((input n).T:ℝ) ∈ Local.Spatial.Clip.domain (input n).input := by
    refine ⟨fun t => unpack (orbit t),fun t => unpack (spin t),?_⟩
    simpa only [input,Precision.circle,Rat.cast_natCast] using (Precision.direct n).1
  obtain ⟨P,all⟩ := (of_runs run).fixed _ ord
  obtain ⟨y,hit,_⟩ := all 88
  exact ⟨y,P.eval 88,hit⟩

open Foundation.EulerCircle

/-- Count both rational coefficients at every height in the binary
encoding. The launch, date and precision determine the dimensions. -/
theorem short (n p : ℕ) :
    let k := 2*n.size+p+6
    let d := 7*k+p+6
    let t : Fin (4*k+1) → ℚ × ℚ := build n p
    check n p t = true ∧
    ((Wire.rat.pair Wire.rat).table (4*k+1)).len t ≤ (4*k+1)*(2*(4*(1+d)+7)) :=
  ⟨accepted n p,length_bound n p⟩

theorem on_circle (n p : ℕ) (x y : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (near : ‖y - Complex.exp (((-(n:ℝ) / 2^(4*(2*n.size+p+6)) : ℝ) : ℂ) * Complex.I)*x‖ ≤
      3/(2:ℝ)^(7*(2*n.size+p+6)+p+6)) :
    ‖y - value (row n p 0)*x‖ ≤ 4/(2:ℝ)^(7*(2*n.size+p+6)+p+6) := by
  have a : (angle n p : ℝ) = -(n:ℝ) / 2^(4*(2*n.size+p+6)) := by
    simp [angle,depth,blocks]
  have e := EulerCircle.first (n := n) (p := p) hx hy (by
    rw [a,BlockLearn.ulp,mul_one_div]
    exact near)
  simpa only [EulerCircle.radius,pow_zero,mul_one,BlockLearn.ulp,mul_one_div,digits,blocks] using e.2.2

theorem constrained (n p j : ℕ) (h : j < 4*(2*n.size+p+6))
    (x y z : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (xy : ‖y - value (row n p j)*x‖ ≤ 4*3^j/(2:ℝ)^(7*(2*n.size+p+6)+p+6))
    (yz : ‖z - value (row n p j)*y‖ ≤ 4*3^j/(2:ℝ)^(7*(2*n.size+p+6)+p+6)) :
    ‖z - value (row n p (j+1))*x‖ ≤ 4*3^(j+1)/(2:ℝ)^(7*(2*n.size+p+6)+p+6) := by
  have r (k : ℕ) : radius n p k = 4*3^k/(2:ℝ)^(7*(2*n.size+p+6)+p+6) :=
    mul_one_div _ _
  rw [← r] at xy yz ⊢
  exact (closes (n := n) (p := p) (j := j) h
    (x := x) (y := y) (z := z) ⟨hx,hy,xy⟩ ⟨hy,hz,yz⟩).2.2

theorem physical (n p : ℕ) (t : Fin (4*(2*n.size+p+6)+1) → ℚ × ℚ)
    (ok : check n p t = true) :
    ∃ x v, Local.Spatial.Clip.Arc (input n).input x v n ∧
      (∀ y u, Local.Spatial.Clip.Arc (input n).input y u n →
        ∀ s ∈ uIcc (0:ℝ) n, x s = y s ∧ v s = u s) ∧
      Real.sqrt (∑ i, (BlockArc.physical (x n) (v n) i -
        (answer (n := n) (p := p) t i : ℝ))^2) ≤ 1/2^p :=
  EulerCircle.sound ok

end Review.EulerOrder

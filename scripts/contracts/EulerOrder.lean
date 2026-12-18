import EulerSwitch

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

theorem binary (P : ℕ[X]) :
    ∀ᶠ j : ℕ in atTop, P.eval (query.len (input (2^j))) < minimum (input (2^j)) :=
  Foundation.EulerTail.Precision.expensive P

end Review.EulerOrder

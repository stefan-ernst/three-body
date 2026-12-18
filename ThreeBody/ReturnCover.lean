module

public import ThreeBody.ReturnSheets
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-98. A pointwise real sheet supplies inverse charts flattening
the whole nearby carrier, uniformly after a compactness argument. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open PredictionTarget BlockArc Filter Topology Metric Set
open Chart (CZ)

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {k : ℕ}
  {G : M → Slide → Z} {g g' : Slide → Z} {J : Vec 3}
  {D : Frame → CZ} {P : CZ → Frame} {r r' : ℝ} {y : M} {read : Reader}

private theorem replaceGerm (q : Panel p g read r D P) (eq : g' =ᶠ[𝓝 0] g) :
    Panel p g' read r D P := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [eq.eq_of_nhds]; exact q.chart
  · rw [eq.eq_of_nhds]; exact q.inverse
  · filter_upwards [q.ground,eq] with a ha ea
    rw [ea,ha]
  · rw [eq.eq_of_nhds]; exact q.cal
  · filter_upwards [q.row,eq,eq.fderiv (𝕜 := ℝ)] with a ha ea da
    intro v
    simp only [stamp,ea,da]
    exact ha v

def Covers (p : Body → ℚ) (G : M → Slide → Z) (r : ℝ) (y : M) : Prop :=
  ∃ D P, Panel p (G y) axesRead r D P ∧
    ∀ z : M, dist z y ≤ r → (P (Chart.embed z.val)).2 = 0

theorem Covers.shrink (c : Covers p G r y) (le : r' ≤ r) : Covers p G r' y := by
  obtain ⟨D,P,a,fix⟩ := c
  exact ⟨D,P,⟨fun z hz => a.chart z (by linarith),fun x hx => a.inverse x (by linarith),
    a.ground,a.cal,a.row⟩,fun z hz => fix z (hz.trans le)⟩

theorem commonRadius [CompactSpace M] (Q : ℝ → M → Prop)
    (shrink : ∀ {r r' : ℝ} {y}, Q r y → r' ≤ r → Q r' y)
    (nearby : ∀ y, ∃ r : ℝ, 0 < r ∧ ∀ᶠ z in 𝓝 y, Q r z) :
    ∃ r : ℝ, 0 < r ∧ ∀ z, Q r z := by
  suffices ∃ r : ℝ, 0 < r ∧ ∀ z ∈ (univ : Set M), Q r z by
    obtain ⟨r,hr,all⟩ := this
    exact ⟨r,hr,fun z => all z trivial⟩
  apply isCompact_univ.induction_on (p := fun U : Set M =>
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ U, Q r z)
  · exact ⟨1,zero_lt_one,by simp⟩
  · rintro _ _ sub ⟨r,hr,all⟩
    exact ⟨r,hr,fun z hz => all z (sub hz)⟩
  · rintro _ _ ⟨r,hr,a⟩ ⟨s,hs,b⟩
    exact ⟨min r s,lt_min hr hs,fun z hz => hz.elim
      (fun h => shrink (a z h) (min_le_left ..))
      (fun h => shrink (b z h) (min_le_right ..))⟩
  · intro z _
    obtain ⟨r,hr,near⟩ := nearby z
    exact ⟨_,mem_nhdsWithin_of_mem_nhds near,r,hr,fun _ hz => hz⟩

namespace Pattern
variable (t : Pattern p h S k G)
include t

theorem clear (y : M) (e : Body) : y.val (.inr e) ≠ 0 := by
  have fix := (t.graph y).self_of_nhds
  rw [t.center] at fix
  rw [← fix]
  exact inv_ne_zero (t.regular y (left e) (right e) (by fin_cases e <;> decide)).ne'

theorem inverse (hm : ∀ i, 0 < p i) (rank : Function.Injective (fderiv ℝ (G y) 0))
    (spin : J 2 ≠ 0) (flat : Flat p J (G y)) :
    ∃ D P, LocalCoordinates p (G y) axesRead D P := by
  have reg : Regular (G y 0) := (t.room y).1
  have h := t.hol y
  have c := flat.self_of_nhds.1
  have rows := section_of_germ hm h rank (t.graph y)
    (by rw [t.center]; exact t.clear y) (flat.mono fun _ e => e.2)
    (by rw [c]; exact spin) (flat.mono fun _ e => e.1.trans c.symm)
  exact rows.germChart (axes_read_germ p _ (h.continuousAt.eventually reg.near)) (t.graph y)

theorem nearby (hm : ∀ i, 0 < p i) (rank : Function.Injective (fderiv ℝ (G y) 0))
    (spin : J 2 ≠ 0) (flat : Flat p J (G y)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ z in 𝓝 y, Covers p G r z := by
  obtain ⟨D,P,l⟩ := t.inverse hm rank spin flat
  obtain ⟨r,hr,V,hV,near⟩ := l.recenterOn (t.hol y).continuousAt
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp (t.overlap y V hV)
  refine ⟨min r (δ/2),by positivity,?_⟩
  filter_upwards [t.overlap y _ near,ball_mem_nhds y (by positivity : 0 < δ/2)]
    with z hz close
  obtain ⟨a,⟨D',P',panel,layer⟩,same⟩ := hz
  have q := replaceGerm panel same
  refine ⟨D',P',⟨fun u hu => q.chart u (by linarith [min_le_left r (δ/2)]),
    fun u hu => q.inverse u (by linarith [min_le_left r (δ/2)]),q.ground,q.cal,q.row⟩,?_⟩
  intro w hw
  have mem : w ∈ ball y δ := mem_ball.mpr ((dist_triangle w z y).trans_lt
    (by linarith [mem_ball.mp close,min_le_right r (δ/2)]))
  obtain ⟨v,hv,eq⟩ := sub mem
  have atZero : w.val = G y v := by simpa [t.center] using eq.eq_of_nhds
  rw [atZero]
  exact layer v hv

theorem cover [CompactSpace M] (hm : ∀ i, 0 < p i)
    (rank : ∀ y, Function.Injective (fderiv ℝ (G y) 0))
    (spin : J 2 ≠ 0) (flat : ∀ z, Flat p J (G z)) : ∃ r : ℝ, 0 < r ∧ ∀ z, Covers p G r z :=
  commonRadius (Covers p G) Covers.shrink fun z => t.nearby hm (rank z) spin (flat z)

end Pattern
end ThreeBody.ReturnRows

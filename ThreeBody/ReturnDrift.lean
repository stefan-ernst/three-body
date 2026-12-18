module

public import ThreeBody.BlockComplete

/-! TB-98. Exact rational centering and signed inertial readout.
Both transformations are polynomial-time prefix programs. -/
@[expose] public section
namespace ThreeBody.ReturnCell
open BlockArc BlockCheck BlockLearn BlockLearn.Binary Wire

def mean (m : Body → ℚ) (z : Points) (k : Body) : ℚ :=
  (∑ i, m i * z i k) / ∑ i, m i

def relative (m : Body → ℚ) (z : Points) : Points := fun i k => z i k - mean m z k

def center (q : Query) : Query := {q with x := relative q.m q.x, v := relative q.m q.v}

def offset (q : Query) : Answer :=
  physical (fun _ k => mean q.m q.x k + q.T * mean q.m q.v k) (fun _ => mean q.m q.v)

def restore (q : Query) (a : Answer) := a + offset q

theorem square (q : Query) (i j : Body) : (center q).square i j = q.square i j := by
  simp [Query.square,center,relative]

namespace Program

private theorem average {z : Query → Points} (a : Fast query Input.points z) (k : Body) :
    Fast query rat (fun q => mean q.m (z q) k) := by
  unfold mean
  apply Fast.qdiv _ _ Scan.query
  · apply Fast.sum Scan.query
    intro i
    exact (Input.massAt i).qmul ((Input.component i k).comp a) Scan.query
  · exact Fast.sum Scan.query _ Input.massAt

private theorem subtract {z : Query → Points} (a : Fast query Input.points z) :
    Fast query Input.points (fun q => relative q.m (z q)) := by
  apply Fast.tab Scan.query
  intro i
  apply Fast.tab Scan.query
  intro k
  exact ((Input.component i k).comp a).qsub (average a k) Scan.query

theorem centered : Fast query query center := by
  have tail := (subtract Input.velocities).pair Input.after_vel Scan.query
  exact (Input.mass.pair ((subtract Input.positions).pair tail Scan.query) Scan.query).recode
    fun _ => rfl

theorem read : Fast (query.pair answers) answers (fun x => restore x.1 x.2) := by
  have s := Scan.query.pair Report.answerScan
  apply Fast.tabIndex s physicalIndex
  intro i
  have h : Fast query rat (fun q => offset q i) := by
    rcases i with ⟨_,k⟩ | ⟨_,k⟩
    · exact (average Input.positions k).qadd
        (Input.date.qmul (average Input.velocities k) Scan.query) Scan.query
    · exact average Input.velocities k
  exact ((Fast.atIndex Scan.rat physicalIndex i).comp (Fast.snd Scan.query answers)).qadd
    (h.comp (Fast.fst Scan.query Report.answerScan)) s

end Program

noncomputable section
open Spatial Spatial.Clip Set

def drift (q : Query) (t : ℝ) : Vec 3 :=
  fun k => (mean q.m q.x k : ℝ) + t * (mean q.m q.v k : ℝ)

def boost (q : Query) : Vec 3 := fun k => mean q.m q.v k

theorem inertial {q : Query} {x v : Path 3} (a : Arc (center q).input x v q.T) :
    Arc q.input (fun t i => x t i + drift q t) (fun t i => v t i + boost q) q.T := by
  have gap (y z c : Vec 3) : separation (y+c) (z+c) = separation y z := by simp [separation]
  refine ⟨⟨a.sol.positive,fun t ht i j ij => ?_,fun t ht i k => ?_,fun t ht i k => ?_⟩,?_,?_⟩
  · rw [gap]; exact a.sol.apart t ht i j ij
  · have d : HasDerivAt (fun s => drift q s k) (boost q k) t := by
      simpa [drift,boost] using
        (((hasDerivAt_id' t).mul_const (mean q.m q.v k : ℝ)).const_add (mean q.m q.x k : ℝ))
    exact (a.sol.velocity t ht i k).add d
  · simpa [accel,gap,center,Query.input] using (a.sol.gravity t ht i k).add_const (boost q k)
  · funext i k
    simp [a.pos,center,Query.input,relative,drift]
  · funext i k
    simp [a.speed,center,Query.input,relative,boost]

theorem residual (q : Query) (x v : Body → Vec 3) (a : Answer) (i : Physical) :
    physical (fun j => x j + drift q q.T) (fun j => v j + boost q) i -
      (restore q a i : ℝ) = physical x v i - (a i : ℝ) := by
  rcases i with ⟨j,k⟩ | ⟨j,k⟩ <;>
    simp [physical,restore,offset,drift,boost]

end
end ThreeBody.ReturnCell

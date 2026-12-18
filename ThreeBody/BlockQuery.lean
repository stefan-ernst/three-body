module
public import ThreeBody.BlockFixed

/-! TB-70. Extract the actual physical fields and construct the full
rounded launch. Includes the sign of the physical date. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary
open Wire Fast BlockCheck BlockArc

def state : Wire Start := rat.indexed number
theorem state_scan : Scan state := indexed_scan Scan.rat number

namespace Input
def row := rat.table 3
def points := row.table 3
def last := rat.pair unary
def rest := points.pair (points.pair last)

theorem rows : Scan row := Scan.rat.table _
theorem pts : Scan points := rows.table _
theorem end_scan : Scan last := Scan.rat.pair Scan.unary
theorem fields : Fast query (row.pair rest) (fun q => (q.m,q.x,q.v,q.T,q.p)) :=
  view fun _ => rfl
theorem mass : Fast query row Query.m :=
  ((fst rows (pts.pair (pts.pair end_scan))).comp fields).congr fun _ => rfl
theorem after_mass : Fast query rest (fun q => (q.x,q.v,q.T,q.p)) :=
  ((snd rows rest).comp fields).congr fun _ => rfl
theorem positions : Fast query points Query.x :=
  ((fst pts (pts.pair end_scan)).comp after_mass).congr fun _ => rfl
theorem after_pos : Fast query (points.pair last) (fun q => (q.v,q.T,q.p)) :=
  ((snd pts (points.pair last)).comp after_mass).congr fun _ => rfl
theorem velocities : Fast query points Query.v :=
  ((fst pts end_scan).comp after_pos).congr fun _ => rfl
theorem after_vel : Fast query last (fun q => (q.T,q.p)) :=
  ((snd pts last).comp after_pos).congr fun _ => rfl
theorem date : Fast query rat Query.T :=
  ((fst Scan.rat Scan.unary).comp after_vel).congr fun _ => rfl
theorem precision : Fast query unary Query.p :=
  ((snd Scan.rat unary).comp after_vel).congr fun _ => rfl
theorem direction : Fast query rat Query.σ := by
  refine (Fast.ite Scan.query (Fraction.negative.comp date)
    (const Scan.query rat (-1)) (const Scan.query rat 1)).congr ?_
  intro q; simp only [Query.σ,decide_eq_true_eq]
theorem tolerance : Fast query rat Query.tolerance := by
  refine ((invShift (m := 10) (by decide)).comp precision).congr ?_
  intro q; simp [Query.tolerance]

theorem massAt (i : Body) : Fast query rat (fun q => q.m i) :=
  (atFin Scan.rat i).comp mass
theorem component (i k : Body) : Fast points rat (fun x => x i k) :=
  (atFin Scan.rat k).comp (atFin rows i)
theorem phys (i : Physical) : Fast query rat (fun q => physical q.x q.v i) := by
  rcases i with ⟨i,k⟩ | ⟨i,k⟩
  · exact (component i k).comp positions
  · exact (component i k).comp velocities

theorem square (i j : Body) : Fast query rat (fun q => q.square i j) := by
  unfold Query.square
  apply Fast.sum Scan.query
  intro k
  exact Fraction.square.comp (((component j k).comp positions).qsub
    ((component i k).comp positions) Scan.query)

theorem ordinary : Fast query bit (fun q => decide ((∀ i, 0 < q.m i) ∧
    (∀ i j, i ≠ j → 0 < q.square i j))) := by
  have zero := const Scan.query rat 0
  refine Fast.both ?_ ?_ Scan.query
  · apply Fast.all Scan.query
    intro i; exact zero.qlt (massAt i) Scan.query
  · apply Fast.all Scan.query
    intro i
    apply Fast.all Scan.query
    intro j
    by_cases h : i = j
    · simpa [h] using const Scan.query bit true
    · simpa [h] using zero.qlt (square i j) Scan.query

theorem launch_fast : Fast (unary.pair query) state
    (fun p => BlockLearn.launch p.2 p.1) := by
  apply tabIndex (Scan.unary.pair Scan.query) number
  intro i
  have eq (p : ℕ × Query) : BlockLearn.launch p.2 p.1 i =
      match i with
      | .inl j => chop p.1 (physical p.2.x p.2.v j)
      | .inr e => radical p.1 (p.2.square (BlockArc.left e) (BlockArc.right e)) := by
    rw [BlockLearn.launch,BlockTrain.Net.tabulate_eq]; cases i <;> rfl
  simp only [eq]
  cases i with
  | inl i => exact (Fraction.chopped.comp ((phys i).right Scan.unary)).congr fun _ => rfl
  | inr e =>
    exact (Fraction.inverseRoot.comp
      ((square (BlockArc.left e) (BlockArc.right e)).right Scan.unary)).congr fun _ => rfl

end Input
end ThreeBody.BlockLearn.Binary

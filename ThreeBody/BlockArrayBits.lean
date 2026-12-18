module
public import ThreeBody.BlockInputBits

/-! TB-70. Propagate height and degree together through the actual
join corrections, cofactor expansion, signed Jacobian and kernel. -/
@[expose] public section
namespace ThreeBody.BlockLearn
open BlockArc BlockCheck BlockTrain BlockColumns Flat
variable {n h k : ℕ}

namespace Fold.Entries
variable {a b : Net n}

theorem mono (e : Entries a h) (le : h ≤ k) : Entries a k :=
  ⟨fun i => (e.row i).mono le,fun i => (e.col i).mono le,
    fun l t i j => (e.step l t i j).mono le⟩
theorem single {x : ℚ} (hx : Bits h x) : Entries (Net.single (n := n) x) h :=
  ⟨fun _ => hx,fun _ => Bits.one _,fun _ _ _ _ => Bits.one _⟩
theorem map (e : Entries a h) (f : Digit → Digit) : Entries (a.map f) h :=
  ⟨e.row,e.col,fun l t => e.step l (f t)⟩
theorem plus (e : Entries a h) (f : Entries b h) : Entries (a.plus b) h := by
  constructor
  · rintro (i|i)
    · exact e.row i
    · exact f.row i
  · rintro (i|i)
    · exact e.col i
    · exact f.col i
  · rintro l t (i|i) (j|j)
    · exact e.step l t i j
    · exact Bits.zero _
    · exact Bits.zero _
    · exact f.step l t i j
theorem pack {w : ℕ} (e : Entries a h) (f : Fin w ≃ a.ι) :
    Entries (Flat.pack a f).net h :=
  ⟨fun i => e.row (f i),fun i => e.col (f i),
    fun l t i j => e.step l.rev.rev (t.1,t.2.1,0) (f i) (f j)⟩
theorem machine {s : Digit → Bit → Bit → ℚ} (e : ∀ t i j, Bits 0 (s t i j)) (i : Bit) :
    Entries (BlockTrain.machine (n := n) s i) 0 := by
  refine ⟨fun j => ?_,fun j => ?_,fun _ => e⟩ <;>
    simp only [BlockTrain.machine] <;> split <;> first | exact Bits.one _ | exact Bits.zero _
theorem next : Entries (BlockTrain.machine (n := n) nextStep 1) 0 := by
  refine machine (fun t i j => ?_) _
  unfold nextStep
  split_ifs <;> first | exact Bits.one _ | exact Bits.zero _
theorem previous {p : Column n} (e : Entries p.net h) :
    Entries (Flat.previous p).net (2*(h+1)) := by
  apply pack
  have g := next.times (e.map fun d => (0,d.2.2,0))
  refine ⟨fun i => (g.row i).mono (by omega),fun i => (g.col i).mono (by omega),?_⟩
  intro l t i j
  exact (Bits.sum (Finset.univ : Finset Bit) _ (fun b _ =>
    g.step l (t.1,t.2.1,b) i j)).mono (by simp [Bit])
theorem scale {p : Column n} {x : ℚ} (e : Entries p.net h) (f : Bits k x) :
    Entries (Flat.scale x p).net (k+h) :=
  (((single f).pack finOneEquiv).times e).pack _
theorem sign {p : Column n} (e : Entries p.net h) : Entries (Flat.scale (-1) p).net h :=
  (e.scale (Bits.one 0).neg).mono (by omega)
end Fold.Entries

namespace Heights
open Fold

def LineOK (h : ℕ) (p : Line n) :=
  ∀ a ∈ p, a.1 ≤ h ∧ Entries a.2.net h
def PairOK (h : ℕ) (p : Pair n) :=
  ∀ a ∈ p, a.1+a.2.1 ≤ h ∧ Entries a.2.2.net h

namespace LineOK
variable {p q : Line n}
theorem mono (e : LineOK h p) (le : h ≤ k) : LineOK k p :=
  fun a ha => ⟨(e a ha).1.trans le,(e a ha).2.mono le⟩
theorem fixed {x : ℚ} (hx : Bits h x) : LineOK h (Flat.fixed (n := n) x) := by
  intro a ha
  obtain rfl := List.mem_singleton.mp ha
  exact ⟨Nat.zero_le _,(Entries.single hx).pack _⟩
theorem plus (e : LineOK h p) (f : LineOK h q) : LineOK h (p ++ q) :=
  fun a ha => (List.mem_append.mp ha).elim (e a) (f a)
theorem mul (e : LineOK h p) (f : LineOK k q) : LineOK (h+k) (times p q) := by
  intro a ha
  obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp ha
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hm
  exact ⟨Nat.add_le_add (e _ hb).1 (f _ hc).1,((e _ hb).2.times (f _ hc).2).pack _⟩
theorem scalar {x : ℚ} (e : LineOK h p) (a : Bits k x) : LineOK (k+h) (factor x p) :=
  (fixed a).mul e
theorem sub (e : LineOK h p) (f : LineOK h q) : LineOK h (minus p q) :=
  e.plus ((f.scalar (Bits.one 0).neg).mono (by omega))
theorem cube (e : LineOK h p) : LineOK (h+h+h) (triple p) := (e.mul e).mul e
theorem sum {d : ℕ} {f : Fin d → Line n} (e : ∀ i, LineOK h (f i)) : LineOK h (sumFin f) := by
  intro a ha
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ha
  exact e i a hi
theorem outer (e : LineOK h p) (f : LineOK k q) : PairOK (h+k) (Flat.outer p q) := by
  intro a ha
  obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp ha
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hm
  refine ⟨Nat.add_le_add (e _ hb).1 (f _ hc).1,?_⟩
  exact ((((e _ hb).2.map _).pack _).times (((f _ hc).2.map _).pack _)).pack _
theorem collect (e : LineOK h p) {v : ℚ} (hv : Bits 0 v) : Entries (Flat.collect v p).net h := by
  induction p with
  | nil => exact (Entries.single (Bits.zero _)).pack _
  | cons a p ih =>
    have r := (e a (by simp)).2.scale (hv.pow a.1)
    rw [Flat.collect]
    exact ((r.mono (by simp)).plus (ih fun b hb => e b (List.mem_cons_of_mem _ hb))).pack _

theorem repair (e : LineOK h p) : LineOK (2*h+4) (Flat.repair p) := by
  have a := (e.collect (Bits.one 0)).previous
  have b := (Entries.previous (p := const (n := n) 1)
    ((Entries.single (Bits.one 0)).pack _)).times (e.collect (Bits.zero 0))
  have d : Entries (correction p).net (2*h+4) :=
    ((a.mono (by omega)).plus (b.pack _ |>.sign |>.mono (by omega))).pack _
  intro t ht
  simp only [Flat.repair,List.mem_cons] at ht
  rcases ht with rfl|rfl|ht
  · exact ⟨Nat.zero_le _,d⟩
  · exact ⟨show 1 ≤ 2*h+4 by omega,d.sign⟩
  · exact e.mono (by omega) t ht

theorem series {d : ℕ} {f : Fin d → Column n} (le : d ≤ h)
    (e : ∀ i, Entries (f i).net h) : LineOK h (Flat.series f) := by
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  exact ⟨i.isLt.le.trans le,e i⟩

theorem det (d : ℕ) {A : Fin d → Fin d → Line n} (e : ∀ i j, LineOK h (A i j)) :
    LineOK (h*d) (laplace d A) := by
  induction d with
  | zero => rw [laplace]; exact fixed (Bits.one _)
  | succ d ih =>
    rw [laplace]
    refine sum fun j => ?_
    exact (((e 0 j).scalar ((Bits.one 0).neg.pow j.val)).mul
      (ih fun a b => e a.succ (j.succAbove b))).mono (by rw [Nat.mul_succ]; omega)
end LineOK

theorem kernel {a : Start} {z : State n} {u : Rows n} (ha : ∀ i, Bits h (a i))
    (hz : ∀ i, LineOK h (z i)) (hu : ∀ i j, LineOK h (u i j)) (i j : Coord) :
    PairOK (58*h) (Flat.kernel u (inverse a z u) i j) := by
  have g (e : Body) : LineOK (h+h) (gap z e) :=
    LineOK.sum fun _ => ((hz _).sub (hz _)).mul ((hz _).sub (hz _))
  have f (e : Body) := (((hz (.inr e)).scalar (ha (.inr e))).mul (g e)).cube
  have w : LineOK (36*h) (weight a z) :=
    (((f 0).mul (f 1)).mul (f 2)).mono (by omega)
  have cof (b l : Coord) : LineOK (h*21) (cofactor u b l) := by
    apply LineOK.det
    intro _ _
    split
    · apply LineOK.fixed
      split
      · exact Bits.one _
      · exact Bits.zero _
    · exact hu _ _
  intro t ht
  obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp ht
  rw [show 58*h = h+(36*h+h*21) by omega]
  exact (hu i (number.symm r)).outer (w.mul (cof _ j)) t hr

theorem jac {q : Query} {z : State n} (hm : ∀ i, Bits h (q.m i))
    (hz : ∀ i, LineOK h (z i)) (i j : Coord) :
    LineOK (6*h+2) (jacobian q z i j) := by
  have d (l) : LineOK h (basis (n := n) j l) := by
    apply LineOK.fixed
    split
    · exact Bits.one _
    · exact Bits.zero _
  have dc (e) := (((hz e).mul (hz e)).mul (d e)).scalar (show Bits 2 3 by constructor <;> decide)
  suffices a : LineOK (6*h+2) (linear q.m z (basis j) i) from
    (a.scalar (InputBits.sign _)).mono (by omega)
  rcases i with (⟨i,l⟩|⟨i,l⟩)|e
  · exact (d _).mono (by omega)
  · rw [linear]
    refine LineOK.sum fun b => ?_
    split
    · exact fun _ ht => by simp at ht
    refine (LineOK.scalar (h := 5*h+2) ?_ (hm b)).mono (by omega)
    exact (((d _).sub (d _)).mul (hz _).cube |>.mono (by omega)).plus
      ((((hz _).sub (hz _)).mul (dc _)).mono (by omega))
  · rw [linear]
    refine (LineOK.scalar (h := 6*h+2) ?_ (Bits.one 0).neg).mono (by omega)
    refine LineOK.plus ?_ ?_
    · exact ((dc _).mul (LineOK.sum fun _ =>
        ((hz _).sub (hz _)).mul ((hz _).sub (hz _)))).mono (by omega)
    · exact ((hz _).cube.mul (LineOK.sum fun _ =>
        (((d _).sub (d _)).mul ((hz _).sub (hz _))).plus
          (((hz _).sub (hz _)).mul ((d _).sub (d _))))).mono (by omega)

def base (c : Setup) (h : ℕ) := c.level h c.n+c.D+(6*c.u+1)+c.D+1
def size (c : Setup) (h : ℕ) := 2*base c h+4+InputBits.seed h c.D+h

theorem slope_bits {c : Setup} {q : Query} (m : InputBits q h) (o : c.Output) (j : Coord) :
    Entries ((c.batch q).slopeColumn o j).net (base c h) := by
  have inc : Bits (6*c.u+1) c.increment⁻¹ := by simpa [Setup.increment] using Bits.two (6*c.u+1)
  have center := Setup.column_bits m.mass (c.launch_grid q) o
  have shift := Setup.column_bits m.mass (c.bump_grid q j) o
  apply Entries.mono (h := 6*c.u+1+(c.level h c.n+c.D)) _ (by unfold base; omega)
  exact Entries.scale ((shift.plus center.sign).pack _) inc

theorem arrays {c : Setup} {q : Query} (m : InputBits q h) :
    let H := size c h
    (∀ i, LineOK H ((c.arrays q).Y i)) ∧
    (∀ i j, LineOK (6*H+2) ((c.arrays q).A i j)) ∧
    (∀ i j, PairOK (58*H) ((c.arrays q).K i j)) := by
  have center (o : c.Output) := Setup.column_bits m.mass (c.launch_grid q) o
  have state (i) : LineOK (size c h) ((c.batch q).states i) :=
    (LineOK.series (h := base c h) (f := fun k => Setup.column (k,i) (c.batch q).center)
      (by unfold base; omega)
      (fun k => (center (k,i)).mono (by unfold base; omega))).repair.mono (by unfold size; omega)
  have tangent (i j) : LineOK (size c h) ((c.batch q).tangents i j) :=
    (LineOK.series (h := base c h) (f := fun k => (c.batch q).slopeColumn (k,i) j)
      (by unfold base; omega) (fun k => slope_bits m (k,i) j)).repair.mono (by unfold size; omega)
  simp only [Setup.arrays]
  exact ⟨state,jac (h := size c h) (fun i => (m.mass i).mono (Nat.le_add_left _ _)) state,
    kernel (h := size c h) (fun i => (m.launch_bits c.D i).mono (by unfold size; omega))
      state tangent⟩

end Heights
end ThreeBody.BlockLearn

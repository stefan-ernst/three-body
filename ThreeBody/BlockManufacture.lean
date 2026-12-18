module
public import ThreeBody.BlockSerialize

/-! TB-70. Compile the fixed-dimensional cofactor and kernel formulas
on the output of the trace compiler. All variable products are charged. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Trial
open Wire BlockArc BlockColumns

abbrev Lines := (x : Data) → Line x.1.1.n
abbrev Pairs := (x : Data) → Pair x.1.1.n
def Made (p : Lines) := source.Has Dense.terms (fun x => Dense.expandLine (p x))
def Paired (p : Pairs) := source.Has Dense.kernels (fun x => Dense.expandKernel (p x))

theorem depth : source.Has unary (fun x => x.1.1.n) :=
  source.start.map ((Fast.fst Scan.unary Scan.unary).comp header)

namespace Made
variable {p q : Lines}
theorem empty : Made (fun _ => []) := source.constant Dense.terms []
theorem add (a : Made p) (b : Made q) : Made (fun x => p x ++ q x) := by
  exact (Scope.Has.apply₂ a b (Fast.joinList Dense.es)).congr fun _ => (List.map_append).symm
theorem mul (a : Made p) (b : Made q) : Made (fun x => Flat.times (p x) (q x)) :=
  (Scope.Has.apply₂ a b Dense.prod_fast).congr fun _ => Dense.prod_eq _ _
theorem outer (a : Made p) (b : Made q) : Paired (fun x => Flat.outer (p x) (q x)) :=
  (Scope.Has.apply₂ a b Dense.outer_fast).congr fun _ => Dense.outer_eq _ _
theorem repair (a : Made p) : Made (fun x => Flat.repair (p x)) :=
  (depth.apply₂ a Dense.repair_fast).congr fun _ => Dense.repair_eq _
theorem fixed {r : Data → ℚ} (h : source.Has rat r) : Made (fun x => Flat.fixed (r x)) := by
  have c := (depth.apply₂ h Dense.fixed_fast).congr
    (f' := fun x => Dense.expand (Flat.const (n := x.1.1.n) (r x))) fun _ => Dense.fixed_eq _
  exact ((source.constant unary 0).pair c).apply₂ (source.constant Dense.terms []) (Fast.cons Dense.es)
theorem scalar (r : ℚ) : Made (fun _ => Flat.fixed r) := fixed (source.constant rat r)
theorem factor {r : Data → ℚ} (a : Made p) (h : source.Has rat r) :
    Made (fun x => Flat.factor (r x) (p x)) := (fixed h).mul a
theorem scale (a : Made p) (r : ℚ) : Made (fun x => Flat.factor r (p x)) :=
  a.factor (source.constant rat r)
theorem sub (a : Made p) (b : Made q) : Made (fun x => Flat.minus (p x) (q x)) :=
  a.add (b.scale (-1))
theorem cube (a : Made p) : Made (fun x => Flat.triple (p x)) := (a.mul a).mul a
theorem dcube (a : Made p) (b : Made q) : Made (fun x => Flat.dcube (p x) (q x)) :=
  ((a.mul a).mul b).scale 3

theorem sum {d : ℕ} {f : (x : Data) → Fin d → Line x.1.1.n}
    (a : ∀ j, Made (fun x => f x j)) : Made (fun x => Flat.sumFin (f x)) := by
  unfold Flat.sumFin Flat.total
  generalize List.finRange d = l
  induction l with
  | nil => exact empty
  | cons j l ih => exact (a j).add ih

theorem laplace (d : ℕ) {f : (x : Data) → Fin d → Fin d → Line x.1.1.n}
    (h : ∀ i j, Made (fun x => f x i j)) : Made (fun x => Flat.laplace d (f x)) := by
  induction d with
  | zero => exact scalar 1
  | succ d ih =>
    simp only [Flat.laplace]
    apply sum; intro j
    apply mul
    · exact (h 0 j).scale _
    · apply ih; intro i k; exact h _ _

variable {z : (x : Data) → Flat.State x.1.1.n} {u v : (x : Data) → Flat.Rows x.1.1.n}
theorem cofactor (h : ∀ i j, Made (fun x => u x i j)) (i j : Coord) :
    Made (fun x => Flat.cofactor (u x) i j) := by
  unfold Flat.cofactor
  apply laplace; intro a b
  by_cases e : number.symm a = j
  · simp only [e,↓reduceIte]; exact scalar _
  · simp only [e,↓reduceIte]; exact h _ _

theorem gap (h : ∀ i, Made (fun x => z x i)) (e : Body) :
    Made (fun x => Flat.gap (z x) e) := by
  unfold Flat.gap
  apply sum; intro k
  have a := (h (.inl (.inl (right e,k)))).sub (h (.inl (.inl (left e,k))))
  exact a.mul a

theorem weight (h : ∀ i, Made (fun x => z x i)) :
    Made (fun x => Flat.weight (launch x.2 x.1.1.D) (z x)) := by
  have f (e : Body) := (((h (.inr e)).factor (source.start.map
    ((Fast.atIndex Scan.rat number (.inr e)).comp center))).mul (gap h e)).cube
  exact ((f 0).mul (f 1)).mul (f 2)

theorem inverse (a : ∀ i, Made (fun x => z x i)) (h : ∀ i j, Made (fun x => u x i j))
    (i j : Coord) : Made (fun x => Flat.inverse (launch x.2 x.1.1.D) (z x) (u x) i j) :=
  (weight a).mul (cofactor h i j)

theorem kernel (a : ∀ i j, Made (fun x => u x i j)) (h : ∀ i j, Made (fun x => v x i j))
    (i j : Coord) : Paired (fun x => Flat.kernel (u x) (v x) i j) := by
  unfold Flat.kernel
  generalize List.finRange 21 = l
  induction l with
  | nil => exact source.constant Dense.kernels []
  | cons k l ih =>
    have p := (a i (number.symm k)).outer (h (number.symm k) j)
    exact (Scope.Has.apply₂ p ih (Fast.joinList (Scan.unary.pair Dense.es))).congr
      fun _ => List.map_append.symm
end Made
end ThreeBody.BlockLearn.Binary.Trial

module
public import ThreeBody.BlockManufacture

/-! TB-70. From the 22 compiled families of Taylor columns to the
compact certificate, including finite differences and join repair. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Trial
open Wire BlockArc BlockColumns
namespace Made
variable {z d : (x : Data) → Flat.State x.1.1.n}

theorem diff (h : ∀ i, Made (fun x => z x i)) (i j k : Body) :
    Made (fun x => Flat.diff (z x) i j k) :=
  (h (.inl (.inl (j,k)))).sub (h (.inl (.inl (i,k))))
theorem speed (h : ∀ i, Made (fun x => z x i)) (i j k : Body) :
    Made (fun x => Flat.speed (z x) i j k) :=
  (h (.inl (.inr (j,k)))).sub (h (.inl (.inr (i,k))))

theorem linear (a : ∀ i, Made (fun x => z x i)) (b : ∀ i, Made (fun x => d x i)) (i : Coord) :
    Made (fun x => Flat.linear x.2.m (z x) (d x) i) := by
  rcases i with ((⟨i,k⟩|⟨i,k⟩)|e)
  · exact b (.inl (.inr (i,k)))
  · simp only [Flat.linear]; apply sum; intro j
    by_cases eq : i = j
    · simp only [eq,↓reduceIte]; exact empty
    · simp only [eq,↓reduceIte]
      let e : Coord := .inr (edgeId i j)
      exact (((diff b i j k).mul (a e).cube).add
        ((diff a i j k).mul ((a e).dcube (b e)))).factor
        (source.start.map ((Input.massAt j).comp input))
  · simp only [Flat.linear]
    apply scale; apply add
    · apply mul ((a (.inr e)).dcube (b (.inr e)))
      apply sum; intro k; exact (diff a _ _ _).mul (speed a _ _ _)
    · apply mul (a (.inr e)).cube
      apply sum; intro k
      exact ((diff b _ _ _).mul (speed a _ _ _)).add ((diff a _ _ _).mul (speed b _ _ _))

theorem jacobian (a : ∀ i, Made (fun x => z x i)) (i j : Coord) :
    Made (fun x => Flat.jacobian x.2 (z x) i j) :=
  (linear (d := fun _ => Flat.basis j) a (fun _ => scalar _) i).factor
    (source.start.map (Input.direction.comp input))
end Made

abbrev Family := (x : Data) → Fin (x.1.1.D+1) → Column x.1.1.n
def Compiled (p : Family) := source.Has Dense.core.list
  (fun x => List.ofFn fun k => Dense.expand (p x k))

namespace Compiled
variable {p q : Family}
theorem series (h : Compiled p) : Made (fun x => Flat.series (p x)) := by
  have a := source.start.map (Fast.enumerate.comp (Fast.succ.comp degree))
  refine (a.apply₂ h (Fast.zip Scan.unary Dense.cs)).congr ?_
  intro x
  simp only [source,id,Fast.indices,show List.zip = List.zipWith (@Prod.mk ℕ Dense.Core) from rfl,
    Fast.zipOfFn,Dense.expandLine,Flat.series,List.map_ofFn,Function.comp_def]
theorem plus (a : Compiled p) (b : Compiled q) :
    Compiled (fun x k => Flat.add (p x k) (q x k)) := by
  refine (Scope.Has.apply₂ a b (Fast.zipWith Dense.cs Dense.cs Dense.cs Dense.plus_fast)).congr ?_
  intro x; simp only [Fast.zipOfFn,Dense.plus_eq]
theorem scale {r : Data → ℚ} (a : Compiled p) (b : source.Has rat r) :
    Compiled (fun x k => Flat.scale (r x) (p x k)) := by
  have h := Dense.scale_fast.comp (Pass.swap Dense.cs Scan.rat)
  refine (Scope.Has.apply₂ a b (Fast.mapWith Dense.cs Scan.rat Dense.cs h)).congr ?_
  intro x; simp only [List.map_ofFn,Function.comp_def,Prod.swap,Dense.scale_eq]
end Compiled

def Traces := (∀ i, Compiled (fun x k => Setup.column (k,i) (x.1.1.batch x.2).center)) ∧
  ∀ i j, Compiled (fun x k => Setup.column (k,i) ((x.1.1.batch x.2).shifted j))

theorem from_traces (h : Traces) : Columns := by
  have y (i : Coord) : Made (fun x => (x.1.1.batch x.2).states i) :=
    (h.1 i).series.repair
  have u (i j : Coord) : Made (fun x => (x.1.1.batch x.2).tangents i j) :=
    (((h.2 i j).plus ((h.1 i).scale (source.constant rat (-1)))).scale
      (source.start.map (Fraction.inv.comp increment))).series.repair
  have a := Made.jacobian y
  have k := Made.kernel u (Made.inverse y u)
  apply serialize
  simp only [Dense.expandAll,Setup.arrays]
  apply Scope.Has.pair
  · exact Scope.Has.index number y
  apply Scope.Has.pair
  · apply Scope.Has.index number; intro i; exact Scope.Has.index number (a i)
  · apply Scope.Has.index number; intro i; exact Scope.Has.index number (k i)

end ThreeBody.BlockLearn.Binary.Trial

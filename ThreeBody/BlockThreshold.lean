module
public import ThreeBody.BlockGrowth
import Mathlib.Tactic.Positivity

/-! TB-70. One threshold for every loss in the state, variation,
cofactor and verifier estimates. -/
@[expose] public section
noncomputable section
namespace ThreeBody.BlockLearn.Uniform
open BlockArc Form Form.Near Filter
variable {r : ℕ}

namespace Modest

local macro "combine_bounds" : tactic => `(tactic|
  repeat' first
    | with_reducible assumption
    | apply Modest.add
    | apply Modest.supremum
    | apply Modest.pow
    | apply Modest.mul
    | exact Modest.const (by positivity))

theorem widths : Modest (fun x : Window r => (Size.kernelSize (Size.base x.c):ℝ)) := by
  have w := base (r := r)
  simp only [Size.kernelSize,Size.sourceSize,Size.volume,Nat.cast_mul,Nat.cast_add,Nat.cast_pow]
  combine_bounds

theorem defect : Modest (fun x : Window r => (Size.defectSize (Size.base x.c):ℝ)) := by
  have w := base (r := r)
  simp only [Size.defectSize,Size.fieldSize,Size.jacSize,Nat.cast_mul,Nat.cast_add,Nat.cast_pow]
  combine_bounds

theorem backward : Modest (fun x : Window r => (Size.backwardSize (Size.base x.c):ℝ)) := by
  have w := base (r := r)
  have k := widths (r := r)
  simp only [Size.backwardSize,Size.jacSize,Nat.cast_mul,Nat.cast_add,Nat.cast_pow]
  combine_bounds

theorem diagonal : Modest (fun x : Window r => ((2+Size.kernelSize (Size.base x.c):ℕ):ℝ)) := by
  simp only [Nat.cast_add]
  exact (const (by positivity)).add widths

theorem kernel {f : Window r → ℝ} (e : Modest f) :
    Modest (fun x => kernelSize (f x)) := by
  unfold kernelSize multSize gapSize adjSize many Form.cross
  combine_bounds

theorem jac {f : Window r → ℝ} (e : Modest f) :
    Modest (fun x => jacSize (f x)) := by
  unfold jacSize Near.slope dcube pair delta cube many Form.cross
  combine_bounds

theorem state {f : Window r → ℝ} (e : Modest f) :
    Modest (fun x => stateSize (f x)) := by
  have j := jac e
  unfold stateSize force pair delta cube many Form.cross
  combine_bounds

theorem back {f : Window r → ℝ} (e : Modest f) :
    Modest (fun x => backSize (f x)) := by
  have j := jac e
  have k := kernel e
  unfold backSize many Form.cross
  combine_bounds

theorem repair {f g : Window r → ℝ} (a : Modest f) (b : Modest g) :
    Modest (fun x => loss x.c.D (f x) (g x)) := by
  have d := D (r := r)
  unfold loss
  combine_bounds

theorem factor : Modest (fun x : Window r => x.F.factor) := by
  have j := J (r := r)
  unfold Setup.Data.factor
  combine_bounds
theorem hits : Modest (fun x : Window r =>
    2+x.c.b*x.F.M+x.c.b*(2*(x.F.factor+1))) := by
  have w := b (r := r)
  have m := M (r := r)
  have f := factor (r := r)
  combine_bounds

theorem eventually {f : Window r → ℝ} (a : Modest f) :
    ∀ᶠ x in comap Window.t atTop, 0 ≤ f x ∧ f x ≤ 2^(x.t^2) := by
  obtain ⟨C,h⟩ := a.fit
  exact eventually_comap.mpr (eventually_atTop.mpr ⟨C,fun _ hc x e => h x (e.symm ▸ hc)⟩)
end Modest

def S (t : ℕ) : ℝ := 2^(t^2)
def Limited (t : ℕ) (x : ℝ) := 0 ≤ x ∧ x ≤ S t

structure Ready (x : Window r) : Prop where
  starts : Limited x.t (2+x.F.J)
  joins : Limited x.t x.F.factor
  hits : Limited x.t (2+x.c.b*x.F.M+x.c.b*(2*(x.F.factor+1)))
  path : Limited x.t (loss x.c.D 2 1)
  variation : Limited x.t (loss x.c.D (8+x.F.J) x.H)
  stateCost : Limited x.t (price x.c.n (Size.defectSize (Size.base x.c)))
  kernelCost : Limited x.t (price x.c.n (Size.kernelSize (Size.base x.c)))
  backCost : Limited x.t (price x.c.n (Size.backwardSize (Size.base x.c)))
  diagCost : Limited x.t (price x.c.n (2+Size.kernelSize (Size.base x.c)))
  state : Limited x.t (stateSize (x.H+x.E) + |(rate x.c:ℝ)| * (x.H+x.E))
  kernel : Limited x.t (kernelSize (x.H+x.E))
  back : Limited x.t (|(rate x.c:ℝ)| * kernelSize (x.H+x.E) + backSize (x.H+x.E))
  tail : Limited x.t (many Coord (x.H*x.H))

theorem threshold (r : ℕ) : ∃ T, ∀ x : Window r, T ≤ x.t → Ready x := by
  have one (a : ℝ) (h : 0 ≤ a) : Modest (fun _ : Window r => a) := Modest.const h
  have B := (Modest.H (r := r)).add Modest.E
  have K := Modest.kernel B
  have e : ∀ᶠ x : Window r in comap Window.t atTop, Ready x := by
    filter_upwards [((one 2 (by norm_num)).add Modest.J).eventually,
      (Modest.factor (r := r)).eventually,(Modest.hits (r := r)).eventually,
      (Modest.repair (one 2 (by norm_num)) (one 1 (by norm_num))).eventually,
      (Modest.repair ((one 8 (by norm_num)).add Modest.J) Modest.H).eventually,
      (Modest.price (r := r) Modest.defect).eventually,
      (Modest.price (r := r) Modest.widths).eventually,
      (Modest.price (r := r) Modest.backward).eventually,
      (Modest.price (r := r) Modest.diagonal).eventually,
      ((Modest.state B).add (Modest.rate.mul B)).eventually,K.eventually,
      ((Modest.rate.mul K).add (Modest.back B)).eventually,
      ((one (Fintype.card Coord) (by positivity)).mul (Modest.H.mul Modest.H)).eventually]
      with x a b c d e f g h i j k l m
    exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,m⟩
  obtain ⟨T,h⟩ := eventually_atTop.mp (eventually_comap.mp e)
  exact ⟨T,fun x hx => h _ hx x rfl⟩

end ThreeBody.BlockLearn.Uniform

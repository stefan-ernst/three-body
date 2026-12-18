module

public import ThreeBody.EndpointExchange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-108. R20a §3. A Boolean intersection test suffices, even for
an isolated irrational point. No witness or hidden carrier in the API. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery
open BlockArc BlockCheck EndpointForms MvPolynomial

structure Tile where
  center : Answer
  radius : ℚ
  nonneg : 0 ≤ radius

namespace Tile
variable (t : Tile)

def guard : Row := box t.radius fun i => X i - C (t.center i)
def contains (x : State) := dist x (EndpointForms.cast t.center) ≤ (t.radius : ℝ)

theorem applies_iff (x : State) : applies t.guard x ↔ t.contains x := by
  simp only [guard,applies,value,box_iff,contains,dist_pi_le_iff (Rat.cast_nonneg.mpr t.nonneg)]
  simp [Real.dist_eq,EndpointForms.cast]

def child (side : Physical → Bool) : Tile where
  center i := t.center i + if side i then t.radius/2 else -(t.radius/2)
  radius := t.radius/2
  nonneg := div_nonneg t.nonneg (by norm_num)

theorem covers {x : State} (hx : t.contains x) : ∃ side, (t.child side).contains x := by
  classical
  refine ⟨fun i => decide ((t.center i : ℝ) ≤ x i),?_⟩
  have hr : 0 ≤ (t.radius:ℝ) := by exact_mod_cast t.nonneg
  unfold contains
  apply (dist_pi_le_iff (Rat.cast_nonneg.mpr (child ..).nonneg)).mpr
  intro i
  have e := (dist_le_pi_dist _ _ i).trans hx
  rw [Real.dist_eq] at e ⊢
  simp only [child,EndpointForms.cast] at e ⊢
  split <;> rename_i h <;> simp at h <;> push_cast <;>
    exact abs_le.mpr ⟨by linarith [(abs_le.mp e).1], by linarith [(abs_le.mp e).2]⟩

theorem nested (side) {x} (hx : (t.child side).contains x) : t.contains x := by
  have hr : 0 ≤ (t.radius:ℝ) := by exact_mod_cast t.nonneg
  apply (dist_pi_le_iff hr).mpr
  intro i
  have e := (dist_le_pi_dist _ _ i).trans hx
  rw [Real.dist_eq] at e ⊢
  simp only [child,EndpointForms.cast] at e ⊢
  split at e <;> push_cast at e <;>
    exact abs_le.mpr ⟨by linarith [(abs_le.mp e).1], by linarith [(abs_le.mp e).2]⟩

def children := (Finset.univ : Finset (Physical → Bool)).toList.map t.child

def bisect (test : Tile → Bool) : ℕ → Tile → Answer
  | 0,u => u.center
  | k+1,u => bisect test k ((u.children.find? test).getD u)

theorem locate (test : Tile → Bool) (S : Set State)
    (truth : ∀ u, test u = true ↔ ∃ x ∈ S, u.contains x) (k : ℕ) (ok : test t = true) :
    let z := EndpointForms.cast (bisect test k t)
    t.contains z ∧ ∃ x ∈ S, t.contains x ∧ dist z x ≤ (t.radius:ℝ)/2^k := by
  induction k generalizing t with
  | zero =>
    obtain ⟨x,hx,d⟩ := (truth t).mp ok
    refine ⟨?_,x,hx,d,?_⟩
    · simp [bisect,contains,t.nonneg]
    · simpa [bisect,dist_comm,contains] using d
  | succ k ih =>
    cases e : t.children.find? test with
    | none =>
      obtain ⟨x,hx,d⟩ := (truth t).mp ok
      obtain ⟨s,hs⟩ := t.covers d
      have mem : t.child s ∈ t.children := List.mem_map.mpr ⟨s,by simp,rfl⟩
      exact (List.find?_eq_none.mp e _ mem ((truth _).mpr ⟨x,hx,hs⟩)).elim
    | some u =>
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some e)
      obtain ⟨inside,x,hx,d,close⟩ := ih _ (List.find?_some e)
      simp only [bisect,e,Option.getD_some]
      refine ⟨t.nested s inside,x,hx,t.nested s d,close.trans_eq ?_⟩
      simp only [child,Rat.cast_div,Rat.cast_ofNat,pow_succ']
      ring

end Tile

inductive Source where
  | mask (D : Mask)
  | band (D : Mask) (ps : List Piece) (s : ℚ)

def Source.points : Source → Set State
  | .mask D => region D
  | .band D ps s => temporary D ps s

abbrev Test := Source → Option (List Poly) → Tile → Bool

def Source.wanted (V : Source) (w : Option (List Poly)) : Set State :=
  {x | x ∈ V.points ∧ match w with
    | none => True
    | some ps => ∃ p ∈ ps, 3 < |value p x|}

def Exact (test : Test) := ∀ V w u,
  test V w u = true ↔ ∃ x ∈ V.wanted w, u.contains x

open Classical in
def truth : Test := fun V w u => decide (∃ x ∈ V.wanted w, u.contains x)

theorem truth_exact : Exact truth := by
  intro V w u
  simp [truth]

structure Features (b : ℕ) where
  poly : Fin b → Poly
  J : ℚ
  nonneg : 0 ≤ J

namespace Features
variable {b : ℕ} (f : Features b)

def φ (x : State) (i : Fin b) := value (f.poly i) x
def row (z : Answer) (i : Fin b) := eval z (f.poly i)

structure RegularOn (u : Tile) : Prop where
  unit : ∀ x, u.contains x → ∀ i, |f.φ x i| ≤ 1
  lip : ∀ x, u.contains x → ∀ y, u.contains y → ∀ i,
    |f.φ x i - f.φ y i| ≤ f.J * dist x y

theorem row_eq (z : Answer) (i : Fin b) :
    (f.row z i : ℝ) = f.φ (EndpointForms.cast z) i :=
  (eval₂_comp (algebraMap ℚ ℝ) z (f.poly i)).trans (eval₂_eq_eval_map ..)

def weights (t : Samples b) (i : Fin b) : Poly := ∑ k, f.poly k * C (t.dual k i)

def sumDual (t : Samples b) : ℚ := ∑ i, ∑ k, |t.dual k i|

def depth (u : Tile) (t : Samples b) (s : ℕ) :=
  Nat.size ⌈u.radius * (2^s + f.J * sumDual t)⌉₊

def violations (t : Samples b) := some (List.ofFn (f.weights t))

def select (test : Test) (V : Source) (u : Tile) (s : ℕ) (t : Samples b) :=
  let ask := test V (f.violations t)
  if ask u then some (Tile.bisect ask (f.depth u t s) u) else none

def patch (test : Test) (V : Source) (u : Tile) (s a : ℕ) : Patch b :=
  ⟨u.guard,f.poly,a,f.select test V u s⟩

private theorem limit (u : Tile) (t : Samples b) (s : ℕ) :
    let d := (u.radius:ℝ) / 2^(f.depth u t s)
    d ≤ BlockLearn.ulp s ∧ f.J * d * (sumDual t : ℝ) ≤ 1 := by
  let v : ℚ := u.radius * (2^s + f.J * sumDual t)
  have h : v ≤ (2:ℚ)^(f.depth u t s) :=
    (Nat.le_ceil v).trans (by exact_mod_cast (Nat.lt_size_self ⌈v⌉₊).le)
  have nn : 0 ≤ sumDual t := by unfold sumDual; positivity
  have r := u.nonneg
  have j := f.nonneg
  have a : u.radius * 2^s ≤ (2:ℚ)^f.depth u t s :=
    le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg j nn)) r) h
  have c : u.radius * (f.J * sumDual t) ≤ (2:ℚ)^f.depth u t s :=
    le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) r) h
  dsimp only
  constructor
  · rw [BlockLearn.ulp,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast a
  · have e : (u.radius:ℝ) * (f.J * (sumDual t:ℝ)) ≤ (2:ℝ)^f.depth u t s := by exact_mod_cast c
    field_simp
    linarith

theorem weight_eq (t : Samples b) (x : State) (i : Fin b) :
    value (f.weights t i) x = ∑ k, f.φ x k * (t.dual k i : ℝ) := by
  simp only [value,weights,map_sum,map_mul,map_C,eval_C]
  rfl

theorem solve_eq (t : Samples b) (z : Answer) (i : Fin b) :
    (t.solve (f.row z) i : ℝ) = value (f.weights t i) (EndpointForms.cast z) := by
  rw [BlockLearn.Table.solve,BlockTrain.Net.tabulate_eq,BlockLearn.mix_apply,f.weight_eq]
  simp only [Rat.cast_sum,Rat.cast_mul,f.row_eq]

private theorem move {u : Tile} (reg : f.RegularOn u) (t : Samples b) (s : ℕ)
    {x y : State} (hx : u.contains x) (hy : u.contains y)
    (d : dist x y ≤ (u.radius:ℝ)/2^f.depth u t s) (i : Fin b) :
    |value (f.weights t i) x - value (f.weights t i) y| ≤ 1 := by
  let a := (f.J:ℝ) * ((u.radius:ℝ)/2^f.depth u t s)
  have j : 0 ≤ (f.J:ℝ) := by exact_mod_cast f.nonneg
  have na : 0 ≤ a := (mul_nonneg j (dist_nonneg.trans d))
  rw [weight_eq,weight_eq,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply le_trans _ (f.limit u t s).2
  have col : ∑ k, |(t.dual k i : ℝ)| ≤ (sumDual t:ℝ) := by
    simp only [sumDual,Rat.cast_sum,Rat.cast_abs]
    exact Finset.single_le_sum (f := fun l => ∑ k, |(t.dual k l : ℝ)|)
      (fun _ _ => by positivity) (Finset.mem_univ i)
  apply le_trans _ (mul_le_mul_of_nonneg_left col na)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right ((reg.lip x hx y hy k).trans
    (mul_le_mul_of_nonneg_left d j)) (abs_nonneg _)

theorem selects {test : Test} (ok : Exact test) (V : Source) {u : Tile} (reg : f.RegularOn u)
    (s a : ℕ) : (f.patch test V u s a).Selects V.points (BlockLearn.ulp s) := by
  constructor
  · intro t _ e x hx gx i
    change f.select test V u s t = none at e
    by_contra! bad
    have yes : test V (f.violations t) u = true :=
      (ok ..).mpr ⟨x,⟨hx,_,List.mem_ofFn.mpr ⟨i,rfl⟩,bad⟩,(u.applies_iff x).mp gx⟩
    simp [select,yes] at e
  · intro t _ z e
    change f.select test V u s t = some z at e
    unfold select at e
    dsimp only at e
    split at e
    · rename_i yes
      obtain rfl := Option.some.inj e
      obtain ⟨inside,x,⟨hx,bad⟩,gx,dist⟩ := u.locate _ _ (ok V (f.violations t)) (f.depth u t s) yes
      obtain ⟨p,hp,big⟩ := bad
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
      refine ⟨⟨(u.applies_iff _).mpr inside,x,hx,(u.applies_iff _).mpr gx,
        dist.trans (f.limit u t s).1⟩,?_,i,?_⟩
      · intro k
        have unit := reg.unit _ inside k
        rw [← f.row_eq] at unit
        exact_mod_cast unit
      · have small := f.move reg t s inside gx dist i
        rw [abs_sub_comm] at small
        have lt : 2 < |value (f.weights t i) (EndpointForms.cast
            (Tile.bisect (test V (f.violations t)) (f.depth u t s) u))| := by
          linarith [abs_sub_abs_le_abs_sub (value (f.weights t i) x)
            (value (f.weights t i) (EndpointForms.cast
              (Tile.bisect (test V (f.violations t)) (f.depth u t s) u)))]
        rw [← f.solve_eq] at lt
        exact_mod_cast lt
    · contradiction

end Features
end ThreeBody.EndpointDiscovery

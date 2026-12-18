module
public import ThreeBody.BlockAttempt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-70. Bound the total padded width of a sparse array, charging
one unit per term in addition to its internal dimension. This covers
repeated powers, even when the verifier will later collect them. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Size
open BlockArc BlockColumns BlockTrain Flat
variable {n : ℕ}

def cost (p : Line n) := (p.map fun t => t.2.width+1).sum
def paired (p : Pair n) := (p.map fun t => t.2.2.width+1).sum

@[simp] theorem nil : cost ([] : Line n) = 0 := rfl
@[simp] theorem cons (a : ℕ × Column n) (p : Line n) :
    cost (a::p) = (a.2.width+1) + cost p := rfl
@[simp] theorem plus (p q : Line n) : cost (p ++ q) = cost p + cost q := by simp [cost]
@[simp] theorem pair_plus (p q : Pair n) :
    paired (p ++ q) = paired p + paired q := by simp [paired]
@[simp] theorem scalar (r : ℚ) : cost (fixed (n := n) r) = 2 := rfl

theorem list_bound {α β : Type} (s : List β → ℕ) (zero : s [] = 0)
    (append : ∀ a b, s (a ++ b) = s a + s b)
    (l : List α) (f : α → List β) {B : ℕ} (h : ∀ i, s (f i) ≤ B) :
    s (l.flatMap f) ≤ l.length * B := by
  induction l with
  | nil => simp [zero]
  | cons i l ih =>
    rw [List.flatMap_cons,append,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (h i)

theorem sum {d B : ℕ} {p : Fin d → Line n} (h : ∀ i, cost (p i) ≤ B) :
    cost (sumFin p) ≤ d*B := by
  simpa only [sumFin,total,List.length_finRange] using list_bound cost nil plus (List.finRange d) p h

@[simp] theorem scale (x : ℚ) (p : Line n) : cost (factor x p) = cost p := by
  simp only [factor,times,fixed,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    cost,List.map_map,Function.comp_def,mul,pack,const,one_mul]

@[simp] theorem sub (p q : Line n) : cost (minus p q) = cost p + cost q := by
  simp [minus]

theorem multiply (p q : Line n) : cost (times p q) ≤ cost p * cost q := by
  induction p with
  | nil => simp [times]
  | cons a p ih =>
    rw [times,List.flatMap_cons,plus,cons,add_mul]
    refine Nat.add_le_add ?_ ih
    clear ih
    induction q with
    | nil => simp
    | cons b q ih =>
      rw [List.map_cons,cons,cons,mul_add]
      refine Nat.add_le_add ?_ ih
      change a.2.width*b.2.width+1 ≤ _
      nlinarith

theorem tensor (p q : Line n) : paired (outer p q) ≤ cost p * cost q := by
  induction p with
  | nil => simp [outer,paired]
  | cons a p ih =>
    rw [outer,List.flatMap_cons,pair_plus,cons,add_mul]
    refine Nat.add_le_add ?_ ih
    clear ih
    induction q with
    | nil => simp [paired]
    | cons b q ih =>
      rw [List.map_cons,cons,mul_add]
      refine Nat.add_le_add ?_ ih
      change a.2.width*b.2.width+1 ≤ _
      nlinarith

theorem collect_bound (p : Line n) (x : ℚ) : (collect x p).width ≤ cost p + 1 := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    rw [collect,cons]
    change 1*a.2.width + (collect x p).width ≤ _
    omega

theorem repair_bound (p : Line n) : cost (repair p) ≤ 9*cost p + 10 := by
  have h : (correction p).width ≤ 4*(cost p+1) := by
    change 2*(collect 1 p).width + 1*(2*1*(collect 0 p).width) ≤ _
    have := collect_bound p 1
    have := collect_bound p 0
    omega
  rw [repair,cons,cons]
  change (correction p).width+1+(1*(correction p).width+1+cost p) ≤ _
  omega

theorem series_bound {d W : ℕ} {s : Fin d → Column n} (h : ∀ k, (s k).width ≤ W) :
    cost (series s) ≤ d*(W+1) := by
  rw [cost,series,List.map_ofFn,List.sum_ofFn]
  exact (Finset.sum_le_card_nsmul _ _ (W+1) (fun k _ => Nat.add_le_add_right (h k) 1)).trans
    (by simp)

theorem laplace_bound {d W : ℕ} (A : Fin d → Fin d → Line n)
    (h : ∀ i j, cost (A i j) ≤ W) :
    cost (laplace d A) ≤ 2*d.factorial*W^d := by
  induction d with
  | zero => simp [laplace]
  | succ d ih =>
    rw [laplace]
    refine le_trans (b := (d+1)*(W*(2*d.factorial*W^d))) (sum fun j => ?_) ?_
    · refine (multiply _ _).trans (Nat.mul_le_mul ?_ (ih _ fun _ _ => h _ _))
      rw [scale]
      exact h _ _
    · rw [Nat.factorial_succ,pow_succ]
      exact le_of_eq (by ring)

variable {W : ℕ} {z : State n} {U : Rows n}

theorem adj_bound (hu : ∀ i j, cost (U i j) ≤ W) (i j : Coord) :
    cost (cofactor U i j) ≤ 2*Nat.factorial 21*(W+2)^21 := by
  refine laplace_bound _ fun a b => ?_
  split
  · rw [scalar]; omega
  · exact (hu _ _).trans (Nat.le_add_right _ _)

theorem cube_bound {p : Line n} (hp : cost p ≤ W) : cost (triple p) ≤ W^3 := by
  rw [show W^3 = W*W*W by ring]
  exact (multiply _ _).trans (Nat.mul_le_mul ((multiply _ _).trans (Nat.mul_le_mul hp hp)) hp)

theorem gap_bound (hz : ∀ i, cost (z i) ≤ W) (e : Body) : cost (gap z e) ≤ 3*((W+W)*(W+W)) := by
  refine sum fun j => (multiply _ _).trans ?_
  simp only [sub,pos]
  exact Nat.mul_le_mul (Nat.add_le_add (hz _) (hz _)) (Nat.add_le_add (hz _) (hz _))

def volume (W : ℕ) := (W*(3*((W+W)*(W+W))))^3
def sourceSize (W : ℕ) := volume W ^ 3 * (2*Nat.factorial 21*(W+2)^21)
def kernelSize (W : ℕ) := 21 * (W * sourceSize W)

theorem inverse_bound (a : Start) (hz : ∀ i, cost (z i) ≤ W)
    (hu : ∀ i j, cost (U i j) ≤ W) (i j : Coord) :
    cost (inverse a z U i j) ≤ sourceSize W := by
  have h (e : Body) :
      cost (triple (times (factor (a (.inr e)) (z (.inr e))) (gap z e))) ≤ volume W := by
    apply cube_bound
    refine (multiply _ _).trans (Nat.mul_le_mul ?_ (gap_bound hz e))
    rw [scale]
    exact hz _
  refine (multiply _ _).trans (Nat.mul_le_mul ?_ (adj_bound hu i j))
  rw [show volume W^3 = volume W*volume W*volume W by ring]
  exact (multiply _ _).trans (Nat.mul_le_mul ((multiply _ _).trans
    (Nat.mul_le_mul (h 0) (h 1))) (h 2))

theorem kernel_bound (a : Start) (hz : ∀ i, cost (z i) ≤ W)
    (hu : ∀ i j, cost (U i j) ≤ W) (i j : Coord) :
    paired (kernel U (inverse a z U) i j) ≤ kernelSize W := by
  unfold kernel kernelSize
  conv_rhs => rw [← List.length_finRange (n := 21)]
  exact list_bound paired rfl pair_plus _ _ fun k =>
    (tensor _ _).trans (Nat.mul_le_mul (hu _ _) (inverse_bound a hz hu _ _))

def base (c : Setup) := 9*((c.D+1)*(2*c.cap+1))+10

theorem states {c : Setup} (a : c.Batch) (i : Coord) : cost (a.states i) ≤ base c :=
  (repair_bound _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (series_bound fun _ => show c.cap ≤ 2*c.cap by omega)) _)

theorem tangents {c : Setup} (a : c.Batch) (i j : Coord) :
    cost (a.tangents i j) ≤ base c := by
  refine (repair_bound _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (series_bound fun k => ?_)) _)
  change 1*(c.cap+1*c.cap) ≤ 2*c.cap
  omega

def jacSize (W : ℕ) :=
  2 + 3*(4*W^3 + (W+W)*(W*W*2)) +
  ((W*W*2)*(3*((W+W)*(W+W))) + W^3*(3*(4*(W+W)+(W+W)*4)))

theorem jac_bound (q : BlockCheck.Query) (hz : ∀ i, cost (z i) ≤ W) (i j : Coord) :
    cost (jacobian q z i j) ≤ jacSize W := by
  have dz (i k l) : cost (diff z i k l) ≤ W+W := by
    rw [diff,sub]; exact Nat.add_le_add (hz _) (hz _)
  have vz (i k l) : cost (speed z i k l) ≤ W+W := by
    rw [speed,sub]; exact Nat.add_le_add (hz _) (hz _)
  have db (i k l) : cost (diff (basis (n := n) j) i k l) ≤ 4 := by
    simp [diff,basis,pos]
  have vb (i k l) : cost (speed (basis (n := n) j) i k l) ≤ 4 := by
    simp [speed,basis,vel]
  have dc (e) : cost (dcube (z e) (basis j e)) ≤ W*W*2 := by
    rw [dcube,scale]
    exact (multiply _ _).trans (Nat.mul_le_mul
      ((multiply _ _).trans (Nat.mul_le_mul (hz _) (hz _))) le_rfl)
  rw [jacobian,scale,jacSize]
  rcases i with (⟨i,k⟩|⟨i,k⟩)|e
  · rw [linear,vel,basis,scalar]; omega
  · refine le_trans ?_ (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
    rw [linear]
    refine sum fun b => ?_
    split
    · exact Nat.zero_le _
    rw [scale,plus]
    exact Nat.add_le_add
      ((multiply _ _).trans (Nat.mul_le_mul (db _ _ _) (cube_bound (hz _))))
      ((multiply _ _).trans (Nat.mul_le_mul (dz _ _ _) (dc _)))
  · refine le_trans ?_ (Nat.le_add_left _ _)
    rw [linear,scale,plus]
    refine Nat.add_le_add ((multiply _ _).trans (Nat.mul_le_mul (dc _) (sum fun b =>
      (multiply _ _).trans (Nat.mul_le_mul (dz _ _ _) (vz _ _ _)))))
      ((multiply _ _).trans (Nat.mul_le_mul (cube_bound (hz _)) (sum fun b => ?_)))
    rw [plus]
    exact Nat.add_le_add
      ((multiply _ _).trans (Nat.mul_le_mul (db _ _ _) (vz _ _ _)))
      ((multiply _ _).trans (Nat.mul_le_mul (dz _ _ _) (vb _ _ _)))

theorem compiled (c : Setup) (q : BlockCheck.Query) (i j : Coord) :
    paired ((c.arrays q).K i j) ≤ kernelSize (base c) := by
  simp only [Setup.arrays]
  exact kernel_bound _ (states _) (tangents _) _ _

end ThreeBody.BlockLearn.Size

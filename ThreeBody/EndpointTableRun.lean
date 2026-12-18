module
public import ThreeBody.BlockComplete
public import ThreeBody.EndpointTableSize

/-! TB-119. A variable-degree tensor transform on binary stacks. Rows
are stored in the same order as `wire`, preceded by a list count. -/
@[expose] public section
namespace ThreeBody.EndpointTensor.Machine
open BlockArc BlockLearn BlockLearn.Binary Wire Polynomial

def row := state.pair state
theorem rows : Scan row := state_scan.pair state_scan
def pack {D : ℕ} (t : Table D) := List.ofFn fun j => t ((index D).symm j)

theorem multiply : Fast rat.list rat List.prod := by
  have h : Fast (rat.list.pair rat) rat (fun p => p.1.foldr (·*·) p.2) := by
    refine Fast.foldRight Scan.rat Scan.rat Fraction.times (4*X+7) ?_
    intro l y
    have b : Bits (rat.list.len l+rat.len y) (l.foldr (·*·) y) := by
      induction l with
      | nil => exact (Fraction.height y).mono (Nat.le_add_left ..)
      | cons a l ih =>
        rw [List.foldr_cons,cons_len]
        exact ((Fraction.height a).mul ih).mono (by omega)
    rw [pair_len,eval_add,eval_mul,eval_X,eval_ofNat,eval_ofNat]
    exact rat_bound b
  refine (h.comp ((Fast.identity _).pair (Fast.const Scan.rat.list rat 1) Scan.rat.list)).congr ?_
  intro l
  change l.foldr (·*·) 1 = l.prod
  induction l <;> simp_all

variable {ι : Type} {s : Scope ι} {D : ι → ℕ} {x : ι → Start}
  {t : ∀ i, Table (D i)}

theorem digit (d : s.Has unary D) (k : Coord) :
    (s.each (fun i => width (D i))).Has unary
      (fun p => ((index (D p.1)).symm p.2 k).val) := by
  let n := fun i => width (D i)
  have b := (d.map Fast.succ).up n
  exact ((s.counter n).div (b.pow (number k).val) (fun _ => pow_pos (Nat.succ_pos _) _)).rem
    b (fun _ => Nat.succ_pos _)

theorem sites (d : s.Has unary D) :
    (s.each (fun i => width (D i))).Has state
      (fun p => site ((index (D p.1)).symm p.2)) := by
  apply Scope.Has.index number
  intro k
  exact (((digit d k).map Fast.castUnary).qadd ((s.each _).constant rat 1)).map Fraction.neg

theorem basis_run {j : ∀ i, Fin (D i+1)} {v : ι → ℚ}
    (d : s.Has unary D) (a : s.Has unary (fun i => (j i).val)) (b : s.Has rat v) :
    s.Has rat (fun i => basis (j i) (v i)) := by
  let n := fun i => D i+1
  let u := s.each n
  let f (i : ι) (k : Fin (n i)) :=
    if (j i).val = k.val then (1:ℚ) else (node (j i)-node k)⁻¹ * (v i-node k)
  have r := ((a.map Fast.castUnary).qadd (s.constant rat 1)).map Fraction.neg
  have k := s.counter n
  have y := ((k.map Fast.castUnary).qadd (u.constant rat 1)).map Fraction.neg
  have z := (((r.up n).qsub y).map Fraction.inv).qmul ((b.up n).qsub y)
  have g := (d.map Fast.succ).gen Scan.rat (a := f)
    (Scope.Has.ifThen Scan.rat ((a.up n).eq k) (u.constant rat 1) z)
  refine (g.map multiply).congr fun i => ?_
  rw [List.prod_ofFn,← Finset.mul_prod_erase _ _ (Finset.mem_univ (j i))]
  simp only [f,↓reduceIte,one_mul,basis]
  exact Finset.prod_congr rfl fun k hk => ite_eq_right (fun e =>
    (Finset.mem_erase.mp hk).1 (Fin.ext e.symm))

private theorem reduce_sum {m : ι → ℕ} (d : s.Has unary m)
    {f : ∀ i, Node (m i) → ℚ}
    (h : (s.each (fun i => width (m i))).Has rat
      (fun p => f p.1 ((index (m p.1)).symm p.2))) :
    s.Has rat (fun i => ∑ j, f i j) :=
  (((d.map Fast.succ).pow 21).sum (a := fun i j => f i ((index (m i)).symm j)) h).congr
    fun i => Equiv.sum_comp (index (m i)).symm (f i)

theorem weights (d : s.Has unary D) (b : s.Has state x) :
    (s.each (fun i => width (D i))).Has rat
      (fun p => weight ((index (D p.1)).symm p.2) (x p.1)) := by
    let n := fun i => width (D i)
    unfold weight
    apply Scope.Has.product
    intro k
    exact basis_run (s := s.each n) (D := fun p => D p.1) (v := fun p => x p.1 k)
      (j := fun p => (index (D p.1)).symm p.2 k) (d.up n)
      (digit d k) ((b.coord k).up n)

private theorem lookup {α : Type} [Inhabited α] {w : Wire α} (t : Scan w)
    {n : ι → ℕ} (f : ∀ i, Fin (n i) → α)
    (a : s.Has w.list (fun i => List.ofFn (f i))) :
    (s.each n).Has w (fun p => f p.1 p.2) :=
  ((a.up n).get t (s.counter n)).congr fun p => Fast.lookup_eq (f p.1) default p.2

theorem entry (a : s.Has row.list (fun i => pack (t i))) :
    (s.each (fun i => width (D i))).Has row
      (fun p => t p.1 ((index (D p.1)).symm p.2)) := by
  exact lookup rows (n := fun i => width (D i)) (fun i j => t i ((index (D i)).symm j)) a

theorem component {f : ∀ i, Node (D i) → ℚ}
    (d : s.Has unary D) (b : s.Has state x)
    (a : (s.each (fun i => width (D i))).Has rat
      (fun p => f p.1 ((index (D p.1)).symm p.2))) :
    s.Has rat (fun i => ∑ j, f i j * weight j (x i)) :=
  reduce_sum d (f := fun i j => f i j * weight j (x i)) (a.qmul (weights d b))

theorem read_run (d : s.Has unary D) (a : s.Has row.list (fun i => pack (t i)))
    (b : s.Has state x) : s.Has row (fun i => read (t i) (x i)) := by
  have r := entry a
  have f := Scope.Has.index number fun k =>
    component d b (f := fun i j => (t i j).1 k) ((r.head state_scan state_scan).coord k)
  have g := Scope.Has.index number fun k =>
    component d b (f := fun i j => (t i j).2 k) ((r.tail state_scan).coord k)
  exact (f.pair g).congr fun i => by simp only [read,BlockTrain.Net.tabulate_eq]

theorem twice_run (d : s.Has unary D) (a : s.Has row.list (fun i => pack (t i)))
    (b : s.Has state x) : s.Has row (fun i => twice (read (t i)) (x i)) := by
  have y := read_run d a b
  have z := read_run d a (y.head state_scan state_scan)
  apply Scope.Has.pair (z.head state_scan state_scan)
  exact Scope.Has.index number fun k =>
    ((y.tail state_scan).coord k).qadd ((z.tail state_scan).coord k)

end ThreeBody.EndpointTensor.Machine

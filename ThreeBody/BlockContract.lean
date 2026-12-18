module
public import ThreeBody.BlockVector

/-! TB-70. Execute `Net.fold` on variable-size dense tables. Charge
each layer's encoded length once in the denominator exponent, even
though all rows use the same suffix. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Dense
open Wire Fast Polynomial BlockTrain

def layers := mat.list
def problem := vec.pair (layers.pair vec)
theorem ls : Scan layers := ms.list
theorem ps : Scan problem := vs.pair (ls.pair vs)

def Fits (L : ℕ) (v : Vec) : Prop :=
  v.length ≤ L ∧ ∃ d, 0 < d ∧ d ≤ 2^L ∧ ∀ x ∈ v, Grid d (2*L) x

theorem fold_fits (A : List Mat) (v : Vec) :
    Fits (layers.len A + vec.len v) (A.foldr applyMat v) := by
  induction A with
  | nil =>
    obtain ⟨d,hd,l,g⟩ := clearVec v
    exact ⟨(count_le rat v).trans (Nat.le_add_left ..),d,hd,
      l.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)),
      fun x hx => (g x hx).weaken dvd_rfl (by omega)⟩
  | cons a A ih =>
    obtain ⟨_,d,hd,ld,g⟩ := ih
    obtain ⟨e,he,le,h⟩ := clearList vec id clearVec a
    change e ≤ 2^mat.len a at le
    change ∀ x ∈ a, ∀ y ∈ x, Grid e (mat.len a) y at h
    rw [List.foldr_cons,applyMat]
    have eq : layers.len (a::A) = 1+mat.len a+layers.len A := cons_len ..
    rw [eq]
    refine ⟨?_,e*d,Nat.mul_pos he hd,?_,?_⟩
    · rw [List.length_map]
      have : a.length ≤ mat.len a := count_le vec a
      omega
    · refine (Nat.mul_le_mul le ld).trans ?_
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      have : x.length ≤ mat.len a := (count_le rat x).trans (member vec hx)
      exact (dot_grid (h x hx) g).weaken dvd_rfl (by omega)

theorem fold_fast : Fast (layers.pair vec) vec (fun p => p.1.foldr applyMat p.2) := by
  refine foldRight ms vs apply_fast (X+1+X*(12*X+7)) ?_
  intro A v
  obtain ⟨w,d,hd,dl,h⟩ := fold_fits A v
  simp only [pair_len,eval_add,eval_X,eval_one,eval_mul,eval_ofNat]
  refine (bound_list rat (k := 12*(layers.len A+vec.len v)+7) ?_).trans
    (Nat.add_le_add (Nat.succ_le_succ w) (Nat.mul_le_mul_right _ w))
  intro x hx
  have := rat_bound ((h x hx).bits hd dl)
  omega

def run (p : Vec × List Mat × Vec) := dot p.1 (p.2.1.foldr applyMat p.2.2)
theorem run_fast : Fast problem rat run :=
  (dot_fast.comp (fold_fast.right vs)).congr fun _ => rfl

variable {ι : Type} [Fintype ι] {w n : ℕ}
def row (e : Fin w ≃ ι) (v : ι → ℚ) := List.ofFn (fun i => v (e i))
def matrix (e : Fin w ≃ ι) (A : ι → ι → ℚ) := List.ofFn (fun i => row e (A (e i)))

theorem dot_row (e : Fin w ≃ ι) (x y : ι → ℚ) :
    dot (row e x) (row e y) = ∑ i, x i*y i := by
  rw [row,row,dot_ofFn]
  exact Equiv.sum_comp e (fun i => x i*y i)

theorem fold_eq [DecidableEq ι] (e : Fin w ≃ ι) (A : Fin n → ι → ι → ℚ) (v : ι → ℚ) :
    (List.ofFn (fun i => matrix e (A i))).foldr applyMat (row e v) =
      row e (Net.fold A v) := by
  induction n with
  | zero => simp [Net.fold]
  | succ n ih =>
    rw [List.ofFn_succ,List.foldr_cons,ih (fun i => A i.succ),Net.fold,Net.tabulate_eq,
      applyMat,matrix,List.map_ofFn]
    exact congrArg List.ofFn (funext fun i => dot_row e (A 0 (e i)) _)

def job (a : Net n) (e : Fin w ≃ a.ι) (A : Fin n → a.ι → a.ι → ℚ) :=
  (row e a.row,List.ofFn (fun i => matrix e (A i)),row e a.col)

theorem atWord (a : Net n) (e : Fin w ≃ a.ι) (b : Word n) :
    run (job a e (fun l => a.step l (b l))) = a.atWord b := by
  simp only [run,job,fold_eq,dot_row,Net.atWord]

theorem contract (a : Net n) (e : Fin w ≃ a.ι) :
    run (job a e (fun l i j => ∑ b, a.step l b i j)) = a.contract := by
  simp only [run,job,fold_eq,dot_row,Net.contract]

end ThreeBody.BlockLearn.Binary.Dense

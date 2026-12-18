module
public import ThreeBody.BlockTensor

/-! TB-70. Contract a pair of networks. The word sum appears only
in the specification. Each layer sums the eight digit matrices. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Tensor
open Wire Fast Binary.Dense BlockTrain BlockColumns

def addMat : Mat → Mat → Mat := List.zipWith (List.zipWith (·+·))
def sumBits (f : Bit → Mat) := addMat (f 0) (f 1)
def collapse (x : Layer) := sumBits fun i => sumBits fun j => sumBits fun k => x (i,j,k)
def reduce (x : Train) := Dense.run (x.1,x.2.1.map collapse,x.2.2)
def inner (x y : Train) := reduce (times x y)

theorem add_fast : Fast (mat.pair mat) mat (fun p => addMat p.1 p.2) :=
  zipWith vs vs vs (zipWith Scan.rat Scan.rat Scan.rat Fraction.plus)

theorem sum_fast {α : Type} {w : Wire α} (s : Scan w) {f : α → Bit → Mat}
    (h : ∀ i, Fast w mat (fun x => f x i)) : Fast w mat (fun x => sumBits (f x)) :=
  (add_fast.comp ((h 0).pair (h 1) s)).congr fun _ => rfl

theorem collapse_fast : Fast layer mat collapse := by
  unfold collapse
  apply sum_fast scanL; intro i
  apply sum_fast scanL; intro j
  apply sum_fast scanL; intro k
  exact digit (i,j,k)

theorem reduce_fast : Fast train rat reduce := by
  have a := (mapList scanL ms collapse_fast).comp middle
  exact (run_fast.comp (first.pair (a.pair last scanT) scanT)).congr fun _ => rfl

theorem inner_fast : Fast (train.pair train) rat (fun p => inner p.1 p.2) :=
  (reduce_fast.comp times_fast).congr fun _ => rfl

variable {n w : ℕ} {ι : Type}
theorem sum_eq (e : Fin w ≃ ι) (x : Bit → ι → ι → ℚ) :
    sumBits (fun i => matrix e (x i)) = matrix e (fun j k => ∑ i, x i j k) := by
  simp only [sumBits,addMat,matrix,row,zipOfFn,Fin.sum_univ_two]

theorem collapse_eq (e : Fin w ≃ ι) (x : Digit → ι → ι → ℚ) :
    collapse (fun d => matrix e (x d)) = matrix e (fun i j => ∑ d, x d i j) := by
  unfold collapse
  simp only [sum_eq,Digit,Fintype.sum_prod_type]

theorem Represents.reduce_eq {a : Net n} {x : Train} (h : Represents x a) :
    reduce x = a.contract := by
  obtain ⟨w,e,rfl⟩ := h
  rw [← Dense.contract a e]
  simp only [reduce,encode,Dense.job,List.map_ofFn,Function.comp_def,collapse_eq]

theorem Represents.inner_eq {a b : Net n} {x y : Train} (h : Represents x a)
    (g : Represents y b) : inner x y = ∑ s, a.read s*b.read s := by
  rw [inner,(h.mul g).reduce_eq,Net.contract_eq]; simp only [Net.read_times]

def single (n : ℕ) (q : ℚ) : Train := ([q],List.replicate n (fun _ => [[1]]),[1])
def automaton (step : Digit → Bit → Bit → ℚ) (start : Bit) (n : ℕ) : Train :=
  (List.ofFn (fun i : Bit => if i = start then 1 else 0),
    List.replicate n (fun d => rows (step d)),
    List.ofFn (fun i : Bit => if i = 0 then 1 else 0))

theorem single_fast : Fast (unary.pair rat) train (fun p => single p.1 p.2) := by
  have s := Scan.unary.pair Scan.rat
  have a := (cons Scan.rat).comp ((snd Scan.unary rat).pair (const s vec []) s)
  have b := (repeatList scanL).comp
    ((fst Scan.unary Scan.rat).pair (const s layer (fun _ => [[1]])) s)
  exact (a.pair (b.pair (const s vec [1]) s) s).congr fun _ => rfl

theorem single_eq (q : ℚ) : Represents (single n q) (Net.single (n := n) q) := by
  refine ⟨1,finOneEquiv,?_⟩
  simp only [single,encode,Net.single,row,matrix,List.ofFn_const]
  rfl

theorem auto_fast (step : Digit → Bit → Bit → ℚ) (start : Bit) :
    Fast unary train (automaton step start) := by
  have s := Scan.unary
  have a := (repeatList scanL).comp
    ((identity unary).pair (const s layer (fun d => rows (step d))) s)
  exact ((const s vec (automaton step start 0).1).pair
    (a.pair (const s vec (automaton step start 0).2.2) s) s).congr fun _ => rfl

theorem auto_eq (step : Digit → Bit → Bit → ℚ) (start : Bit) :
    Represents (automaton step start n) (machine (n := n) step start) := by
  refine ⟨2,Equiv.refl _,?_⟩
  simp only [encode,machine,List.ofFn_const]
  rfl

end ThreeBody.BlockLearn.Binary.Tensor

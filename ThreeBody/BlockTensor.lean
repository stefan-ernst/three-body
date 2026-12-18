module
public import ThreeBody.BlockCombinators

/-! TB-70. Explicit product networks with the same finite index
order as `Flat.mul`. A layer has eight rational matrices. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Tensor
open Wire Fast Binary.Dense BlockTrain

abbrev Layer := Digit → Mat
abbrev Train := Dense.Vec × List Layer × Dense.Vec
def index : Digit ≃ Fin 8 :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv
def layer := mat.indexed index
def train := vec.pair (layer.list.pair vec)
theorem scanL : Scan layer := indexed_scan ms index
theorem scanT : Scan train := vs.pair (scanL.list.pair vs)

theorem first : Fast train vec Prod.fst := fst vs (scanL.list.pair vs)
theorem middle : Fast train layer.list (fun x => x.2.1) :=
  (fst scanL.list vs).comp (snd vs (layer.list.pair vec))
theorem last : Fast train vec (fun x => x.2.2) :=
  (snd scanL.list vec).comp (snd vs (layer.list.pair vec))
theorem digit (d : Digit) : Fast layer mat (fun x => x d) := atIndex ms index d

def vecMul : Dense.Vec → Dense.Vec → Dense.Vec := Fast.cross (·*·)
def matMul : Mat → Mat → Mat := Fast.cross vecMul
def layerMul (x y : Layer) : Layer := fun d => matMul (x d) (y d)
def times (x y : Train) : Train :=
  (vecMul x.1 y.1,List.zipWith layerMul x.2.1 y.2.1,vecMul x.2.2 y.2.2)
def relabel (f : Digit → Digit) (x : Train) : Train :=
  (x.1,x.2.1.map (fun a => a ∘ f),x.2.2)

theorem vecMul_fast : Fast (vec.pair vec) vec (fun p => vecMul p.1 p.2) :=
  crossWith Scan.rat Scan.rat Scan.rat Fraction.times
theorem matMul_fast : Fast (mat.pair mat) mat (fun p => matMul p.1 p.2) :=
  crossWith vs vs vs vecMul_fast
theorem layerMul_fast : Fast (layer.pair layer) layer (fun p => layerMul p.1 p.2) := by
  apply tabIndex (scanL.pair scanL) index
  intro d; exact (matMul_fast.comp ((digit d).parallel (digit d) scanL)).congr fun _ => rfl

theorem times_fast : Fast (train.pair train) train (fun p => times p.1 p.2) := by
  have s := scanT.pair scanT
  have x := vecMul_fast.comp (first.parallel first scanT)
  have y := vecMul_fast.comp (last.parallel last scanT)
  have a := (zipWith scanL scanL scanL layerMul_fast).comp (middle.parallel middle scanT)
  exact (x.pair (a.pair y s) s).congr fun _ => rfl

theorem relabel_fast (f : Digit → Digit) : Fast train train (relabel f) := by
  have h : Fast layer layer (fun a => a ∘ f) := tabIndex scanL index fun d => digit (f d)
  exact (first.pair (((mapList scanL scanL h).comp middle).pair last scanT) scanT).congr
    fun _ => rfl

variable {n w k : ℕ}
def encode (a : Net n) (e : Fin w ≃ a.ι) : Train :=
  (row e a.row,List.ofFn (fun i d => matrix e (a.step i d)),row e a.col)
def Represents (x : Train) (a : Net n) := ∃ w, ∃ e : Fin w ≃ a.ι, x = encode a e

def prod {ι κ : Type} (e : Fin w ≃ ι) (f : Fin k ≃ κ) : Fin (w*k) ≃ ι × κ :=
  finProdFinEquiv.symm.trans (e.prodCongr f)

theorem vecMul_eq {ι κ : Type} (e : Fin w ≃ ι) (f : Fin k ≃ κ) (x : ι → ℚ) (y : κ → ℚ) :
    vecMul (row e x) (row f y) = row (prod e f) (fun i => x i.1*y i.2) :=
  crossOfFn (·*·) (fun i => x (e i)) (fun j => y (f j))

theorem matMul_eq {ι κ : Type} (e : Fin w ≃ ι) (f : Fin k ≃ κ)
    (x : ι → ι → ℚ) (y : κ → κ → ℚ) :
    matMul (matrix e x) (matrix f y) =
      matrix (prod e f) (fun i j => x i.1 j.1*y i.2 j.2) := by
  rw [matMul,matrix,matrix,crossOfFn,matrix]
  exact congrArg List.ofFn (funext fun i => vecMul_eq e f
    (x (prod e f i).1) (y (prod e f i).2))

theorem times_eq (a b : Net n) (e : Fin w ≃ a.ι) (f : Fin k ≃ b.ι) :
    times (encode a e) (encode b f) = encode (a.times b) (prod e f) := by
  simp only [times,encode,vecMul_eq,zipOfFn]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  exact congrArg List.ofFn (funext fun i => funext fun d => matMul_eq e f (a.step i d) (b.step i d))

theorem Represents.mul {a b : Net n} {x y : Train} (h : Represents x a) (g : Represents y b) :
    Represents (times x y) (a.times b) := by
  obtain ⟨_,e,rfl⟩ := h
  obtain ⟨_,f,rfl⟩ := g
  exact ⟨_,_,times_eq a b e f⟩

theorem Represents.map {a : Net n} {x : Train} (h : Represents x a) (f : Digit → Digit) :
    Represents (relabel f x) (a.map f) := by
  obtain ⟨_,e,rfl⟩ := h
  refine ⟨_,e,?_⟩
  rw [relabel,encode,List.map_ofFn]; rfl

end ThreeBody.BlockLearn.Binary.Tensor

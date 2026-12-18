module
public import ThreeBody.BlockSpan

/-! TB-70. Products, address substitutions and predecessor at the
exact internal widths of the constructor. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Dense
open Wire Fast BlockTrain BlockColumns

def fixed (n : ℕ) (q : ℚ) := Tensor.pack (Tensor.single n q)
def multiply (x y : Core) := Tensor.pack (Tensor.times (Tensor.ofCore x) (Tensor.ofCore y))
def scale (q : ℚ) (x : Core) := multiply (fixed x.2.1.length q) x
def subst (f : Digit → Digit) (x : Core) := Tensor.pack (Tensor.relabel f (Tensor.ofCore x))
def third (x : Tensor.Layer) : Tensor.Layer :=
  fun d => Tensor.sumBits fun b => x (d.1,d.2.1,b)
def eliminate (x : Tensor.Train) : Tensor.Train := (x.1,x.2.1.map third,x.2.2)
def prev (x : Core) := Tensor.pack (eliminate (Tensor.times
  (Tensor.automaton nextStep 1 x.2.1.length)
  (Tensor.relabel (fun d => (0,d.2.2,0)) (Tensor.ofCore x))))

theorem fixed_fast : Fast (unary.pair rat) core (fun p => fixed p.1 p.2) :=
  (Tensor.pack_fast.comp Tensor.single_fast).congr fun _ => rfl
theorem multiply_fast : Fast (core.pair core) core (fun p => multiply p.1 p.2) :=
  (Tensor.pack_fast.comp (Tensor.times_fast.comp
    (Tensor.ofCore_fast.parallel Tensor.ofCore_fast cs))).congr fun _ => rfl
theorem depth_fast : Fast core unary (fun x => x.2.1.length) :=
  (length panelScan).comp Tensor.panelsFast
theorem scale_fast : Fast (rat.pair core) core (fun p => scale p.1 p.2) := by
  have s := Scan.rat.pair cs
  have x := snd Scan.rat core
  have c := fixed_fast.comp ((depth_fast.comp x).pair (fst Scan.rat cs) s)
  exact (multiply_fast.comp (c.pair x s)).congr fun _ => rfl
theorem subst_fast (f : Digit → Digit) : Fast core core (subst f) :=
  (Tensor.pack_fast.comp ((Tensor.relabel_fast f).comp Tensor.ofCore_fast)).congr fun _ => rfl
theorem eliminate_fast : Fast Tensor.train Tensor.train eliminate := by
  have a : Fast Tensor.layer Tensor.layer third := by
    apply tabIndex Tensor.scanL Tensor.index
    intro d
    exact Tensor.sum_fast Tensor.scanL (fun b => Tensor.digit (d.1,d.2.1,b))
  have t := Tensor.scanT
  have m := (mapList Tensor.scanL Tensor.scanL a).comp Tensor.middle
  exact (Tensor.first.pair (m.pair Tensor.last t) t).congr fun _ => rfl
theorem prev_fast : Fast core core prev := by
  have a := (Tensor.auto_fast nextStep 1).comp depth_fast
  have b := (Tensor.relabel_fast (fun d => (0,d.2.2,0))).comp Tensor.ofCore_fast
  exact (Tensor.pack_fast.comp (eliminate_fast.comp
    (Tensor.times_fast.comp (a.pair b cs)))).congr fun _ => rfl

variable {n w : ℕ}
theorem fixed_eq (q : ℚ) : fixed n q = expand (Flat.const (n := n) q) := by
  erw [fixed,Flat.const,← Tensor.pack_eq]
  congr 1
  simp only [Tensor.single,Tensor.encode,Net.single,row,matrix,List.ofFn_const]; rfl
theorem multiply_eq (x y : Column n) :
    multiply (expand x) (expand y) = expand (Flat.mul x y) := by
  erw [multiply,Tensor.ofCore_eq,Tensor.ofCore_eq,Tensor.times_eq,Tensor.pack_eq]
  rfl
theorem depth_eq (x : Column n) : (expand x).2.1.length = n := List.length_ofFn
theorem scale_eq (q : ℚ) (x : Column n) :
    scale q (expand x) = expand (Flat.scale q x) := by
  rw [scale,depth_eq,fixed_eq,multiply_eq]; rfl
theorem relabel_eq (f : Digit → Digit) (a : Net n) (e : Fin w ≃ a.ι) :
    Tensor.relabel f (Tensor.encode a e) = Tensor.encode (a.map f) e := by
  rw [Tensor.relabel,Tensor.encode,List.map_ofFn]; rfl
theorem subst_eq (f : Digit → Digit) (x : Column n) :
    subst f (expand x) = expand (Flat.pack (x.net.map f) (Equiv.refl (Fin x.width))) := by
  erw [subst,Tensor.ofCore_eq,relabel_eq,Tensor.pack_eq]
theorem eliminate_eq (a : Net n) (e : Fin w ≃ a.ι) :
    eliminate (Tensor.encode a e) = Tensor.encode (Flat.eliminate a) e := by
  unfold eliminate third
  simp only [Tensor.encode,List.map_ofFn,Function.comp_def,Tensor.sum_eq,Flat.eliminate]
theorem prev_eq (x : Column n) : prev (expand x) = expand (Flat.previous x) := by
  have h : Tensor.automaton nextStep 1 n =
      Tensor.encode (machine (n := n) nextStep 1) (Equiv.refl (Fin 2)) := by
    simp only [Tensor.encode,machine,List.ofFn_const]; rfl
  erw [prev,depth_eq,h,Tensor.ofCore_eq,relabel_eq,Tensor.times_eq,eliminate_eq,Tensor.pack_eq]
  rfl

end ThreeBody.BlockLearn.Binary.Dense

module

public import ThreeBody.EndpointFeaturePrice

/-! Bounds on every reachable dictionary, independently of the
geometric promise and of the truth of the solver replies. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Hull
open BlockArc BlockCheck Storage Signs Polynomial BlockLearn.Binary
open Request (Solver)
open BlockLearn (Bits Table)

variable {b k : ℕ} {c : Job b} {q : Query} {s : Bank b}

structure Fits (c : Job b) (q : Query) (k : ℕ) : Prop where
  input : query.len q ≤ k
  size : b ≤ k
  depth : c.m ≤ k
  order : c.order ≤ k
  radius : Bits k c.R
  height : c.height ≤ k
  cuts : precision b c.height ≤ k
  feature : ∀ i, Short k k (c.features i)
  wire : ∀ i, polyWire.len (c.features i) ≤ k

def Small (c : Job b) (s : Bank b) (k : ℕ) :=
  ∀ l, (s l).Valid c.height ∧ ∀ i j, Bits (k + centerH k) ((s l).rows i j)

theorem initial (f : Fits c q k) : Small c (fun _ => Table.initial c.height none) k := by
  refine fun _ => ⟨Table.start ..,fun i j => ?_⟩
  simp only [Table.initial,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  split
  · rw [mul_one]; exact (Bits.two _).inv.mono (f.height.trans (Nat.le_add_right ..))
  · rw [mul_zero]; exact Bits.zero _

theorem Small.update (g : Small c s k) (l : Patterns.Key) {r : BlockLearn.Row b}
    (h : ∀ i, Bits (centerH k) (r i) ∧ |r i| ≤ 1) : Small c (replace s l r) k := by
  unfold replace
  split
  · exact g
  rename_i j pivot
  intro u
  by_cases e : u = l
  · subst u
    rw [Function.update_self]
    refine ⟨Table.valid_replace _ (g l).1 (fun i => (h i).2) pivot _,fun i v => ?_⟩
    simp only [Table.replace,Matrix.updateRow_apply]
    split
    · exact (h v).1.mono (Nat.le_add_left ..)
    · exact (g l).2 _ _
  · rw [Function.update_of_ne e]; exact g _

def coeffH : ℕ[X] :=
  let d := X*X+(X+X*(X+1))*(X*X)*X
  X+(2+X*(X+(d+d)+1)+1)

theorem sign_size (f : Fits c q k) (g : Small c s k) (l : Patterns.Key) :
    FormSize 1 (k*2) k (coeffH.eval k) (form c.features (s l)) := by
  have le := f.size
  have dualLe : dualHeight b (k + centerH k) ≤ dualHeight k (k + centerH k) := by
    unfold dualHeight detHeight
    gcongr
  have wt (i : Fin b) : Short k (b*(k+dualHeight k (k+centerH k)+1)) (weight c.features (s l) i) :=
    Short.sum fun j => (f.feature j).scale ((dual (g l).1 (g l).2 j i).mono dualLe)
  refine ⟨le_rfl,fun r hr => ?_⟩
  obtain rfl := List.mem_singleton.mp hr
  apply line_mono (boxed (show Bits 2 3 from ⟨by decide,by decide⟩) wt)
  · simpa using Nat.mul_le_mul_right 2 le
  · exact le_rfl
  · simp only [coeffH,eval_add,eval_mul,eval_X,eval_one,eval_ofNat,dualHeight,detHeight,centerH]
    apply le_trans _ (Nat.le_add_left ..)
    gcongr

def dataCost : ℕ[X] :=
  let list (n h : ℕ[X]) := n+1+n*h
  let p := list ((X+1)^42) (42*(X+1)+(4*coeffH+7))
  let a := list 1 (list (X*2) p)
  X + (4*coeffH+7 + (X+1 + (list (X+1) (a+a) + 18*(4*X+7))))

theorem data_size (f : Fits c q k) (g : Small c s k) {z : Answer} (ans : ∀ i, Bits k (z i)) :
    Request.checkWire.len (q,c.data s z) ≤ dataCost.eval k := by
  have rad : Bits (coeffH.eval k) c.R := f.radius.mono (by
    rw [coeffH,eval_add,eval_X]; exact Nat.le_add_right ..)
  have bound : recordWire.len (c.data s z) ≤ recordCost k c.order 1 (k*2) k (coeffH.eval k) k := by
    apply record_len (d := c.data s z) rad _ ans
    refine ⟨by simpa only [Job.data,List.length_ofFn] using Nat.succ_le_succ f.depth,?_⟩
    intro t ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    exact ⟨sign_size f g _,sign_size f g _⟩
  rw [Request.checkWire,Wire.pair_len]
  apply (Nat.add_le_add f.input bound).trans
  simp only [dataCost,eval_add,eval_mul,eval_pow,eval_one,eval_X,eval_ofNat,
    recordCost,listCost,formCost,polyCost]
  have := f.order
  gcongr

theorem sample_cost (f : Fits c q k) (l : Patterns.Key) {w : ℕ}
    (room : wire.len (Patterns.gap q (c.data s 0) l) + b*precision b c.height*extra k ≤ w) :
    Patterns.Reads w (b*precision b c.height) (fun o => sample c q o s l) ∧
    ∀ o i, Bits (centerH k) (sample c q o s l i) ∧ |sample c q o s l i| ≤ 1 := by
  have size (i) : Short (Sized.deg.eval k) (Sized.height.eval k)
      (pair 0 (Patterns.slot l) (c.features i)) := by
    simpa only [Sized.deg,Sized.height,eval_add,eval_mul,eval_X,eval_ofNat,eval_one]
      using pair_short (f.wire i) 0 (Patterns.slot l)
  obtain ⟨tree,output⟩ := read_locate (g := Patterns.gap q (c.data s 0) l) (w := w)
    size f.cuts (List.finRange b) (by simpa using room)
  rw [List.length_finRange] at tree
  exact ⟨tree.map Prod.snd,output⟩

theorem Small.loop_bound (g : Small c s k) (f : Fits c q k) (n : ℕ) (o : Solver) :
    Small c (loop c q o n s) k := by
  induction n generalizing s with
  | zero => exact g
  | succ n ih =>
    rw [loop]
    split
    · exact g
    · exact ih (g.update _ ((sample_cost (s := s) f _ le_rfl).2 o))

end ThreeBody.EndpointDiscovery.Hull

module
public import ThreeBody.BlockProduce

/-! TB-70. Dependent enumeration with a shared input. The loop
counter on tape is a natural; its range proof lives only in Lean. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Scope
open Wire
variable {ι κ α β : Type} {s : Scope ι} {w : Wire α} {v : Wire β}
  {f : ι → α} {g : ι → β} {n : ι → ℕ}

def each (s : Scope ι) (n : ι → ℕ) : Scope (Σ i, Fin (n i)) :=
  ⟨_,s.wire.pair unary,s.scan.pair Scan.unary,fun p => (s.input p.1,p.2.val)⟩

theorem Has.pull {t : Scope κ} {a : κ → ι} (h : s.Has w f)
    (k : t.Has s.wire (fun j => s.input (a j))) : t.Has w (fun j => f (a j)) :=
  Pass.seq k (Pass.pull h a)

theorem Has.up (n : ι → ℕ) (h : s.Has w f) :
    (s.each n).Has w (fun j => f j.1) :=
  h.pull (a := Sigma.fst) ((s.each n).start.map (Fast.fst s.scan Scan.unary))

theorem counter (s : Scope ι) (n : ι → ℕ) :
    (s.each n).Has unary (fun j => j.2.val) :=
  (s.each n).start.map (Fast.snd s.scan unary)

theorem Has.gen [Inhabited α] (t : Scan w) (size : s.Has unary n)
    {a : ∀ i, Fin (n i) → α}
    (h : (s.each n).Has w (fun p => a p.1 p.2)) :
    s.Has w.list (fun i => List.ofFn (a i)) := by
  let l (i : ι) := List.ofFn fun j : Fin (n i) => (⟨i,j⟩ : Σ k, Fin (n k))
  have same (i) (p) (hp : p ∈ l i) : s.input p.1 = s.input i := by
    obtain ⟨j,rfl⟩ := (List.mem_ofFn' _ _).mp hp; rfl
  have z := Pass.gather (raw := fun p : Σ i, Fin (n i) => unary.put p.2.val)
    (ctx := fun p : Σ i, Fin (n i) => s.input p.1) (out := fun p => a p.1 p.2)
    s.scan t h s.input l same
  have k := s.start.pair (size.map Fast.enumerate)
  have b := (Pass.fast (Pass.swap s.scan Scan.unary) (fun i => (s.input i,n i))).tail
    (fun i => (Fast.indices (n i)).flatMap unary.put)
  refine Pass.seq k ((b.seq (z.congr ?_ ?_)).congr ?_ (fun _ => rfl))
  · intro i
    simp only [l,List.length_ofFn,List.flatMap_def,List.map_ofFn,Function.comp_def,
      Fast.indices,Trial.put_pair,Prod.swap,List.append_assoc]
  · intro i; simp only [l,List.map_ofFn,Function.comp_def]
  · intro i; simp only [Trial.put_pair,list_put,Fast.indices,List.length_ofFn,List.append_assoc]

theorem Has.get [Inhabited α] (t : Scan w) {l : ι → List α} (h : s.Has w.list l)
    (k : s.Has unary n) : s.Has w (fun i => (l i)[n i]?.getD default) :=
  k.apply₂ h (Fast.lookup t default)

theorem Has.atFn [Inhabited α] (t : Scan w) {a : ∀ i, Fin (n i) → α}
    (h : s.Has w.list (fun i => List.ofFn (a i))) {j : ∀ i, Fin (n i)}
    (k : s.Has unary (fun i => (j i).val)) : s.Has w (fun i => a i (j i)) :=
  (h.get t k).congr fun _ => Fast.lookup_eq ..

theorem Has.sum {a : ∀ i, Fin (n i) → ℚ} (size : s.Has unary n)
    (h : (s.each n).Has rat (fun p => a p.1 p.2)) :
    s.Has rat (fun i => ∑ j, a i j) :=
  ((size.gen Scan.rat h).map Dense.sum_fast).congr fun _ => List.sum_ofFn

theorem Has.ifThen {P : ι → Prop} [DecidablePred P] {g : ι → α} (t : Scan w)
    (c : s.Checks P) (a : s.Has w f) (b : s.Has w g) :
    s.Has w (fun i => if P i then f i else g i) := by
  have d := Fast.branch (Fast.fst t t) (Fast.snd t w)
  exact (Has.apply₂ c (a.pair b) d).congr fun _ => by simp

theorem Has.eq {m : ι → ℕ} (a : s.Has unary n) (b : s.Has unary m) :
    s.Checks (fun i => n i = m i) := a.apply₂ b Fast.unaryEq
theorem Has.add {m : ι → ℕ} (a : s.Has unary n) (b : s.Has unary m) :
    s.Has unary (fun i => n i + m i) := b.apply₂ a Fast.add
theorem Has.sub {m : ι → ℕ} (a : s.Has unary n) (b : s.Has unary m) :
    s.Has unary (fun i => n i - m i) := b.apply₂ a Fast.sub
theorem Has.mul {m : ι → ℕ} (a : s.Has unary n) (b : s.Has unary m) :
    s.Has unary (fun i => n i * m i) := by
  have l := a.apply₂ b (Fast.repeatList Scan.unary)
  have k := l.map (Fast.mapList Scan.unary Scan.bit.list
    ((Fast.repeatList Scan.bit).comp ((Fast.identity unary).pair
      (Fast.const Scan.unary bit false) Scan.unary)))
  refine ((k.map (Fast.flatten Scan.bit)).map (Fast.length Scan.bit)).congr ?_
  intro i; simp

theorem Has.pow (a : s.Has unary n) (k : ℕ) : s.Has unary (fun i => n i ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using s.constant unary 1
  | succ k ih => simpa only [pow_succ] using ih.mul a

theorem Has.product (t : Finset κ) {a : ι → κ → ℚ}
    (h : ∀ j, s.Has rat (fun i => a i j)) : s.Has rat (fun i => ∏ j ∈ t, a i j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using s.constant rat 1
  | @insert i t hi ih => exact ((h i).qmul ih).congr fun _ => (Finset.prod_insert hi).symm
end ThreeBody.BlockLearn.Binary.Scope

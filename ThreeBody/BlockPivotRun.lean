module
public import ThreeBody.BlockLeafRun

/-! TB-70. Exact dual solve and pivot update on dense rows. Pick the
first large coordinate in the specified order; zero means no pivot. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary
open Wire BlockTrain

def tag (j : Option ℕ) := (j.map Nat.succ).getD 0
def chosen {b : ℕ} (v : Row b) := tag ((pick v).map Fin.val)

namespace Scope.Has
variable {ι α : Type} {s : Scope ι} {w : Wire α} {b : ι → ℕ}
  {v : ∀ i, Row (b i)} {L : ι → Type} {t : ∀ i, Table (b i) (L i)}

theorem solve (d : s.Has Dense.mat (fun i => Dense.rows (t i).dual))
    (x : s.Has Dense.vec (fun i => List.ofFn (v i))) :
    s.Has Dense.vec (fun i => List.ofFn ((t i).solve (v i))) := by
  have n := x.map (Fast.length Scan.rat)
  have a := n.apply₂ d Dense.transpose_fast
  refine (a.apply₂ x Dense.apply_fast).congr ?_
  intro i
  simp only [List.length_ofFn]
  rw [Dense.transpose_rows (t i).dual]
  simp only [Dense.applyMat,Dense.rows,List.map_ofFn,
    Function.comp_def,Dense.dot_ofFn,Table.solve,Net.tabulate_eq]
  apply congrArg List.ofFn
  funext j; rw [mix_apply]; simp only [mul_comm]

theorem getChoice (n : s.Has unary b) (x : s.Has Dense.vec (fun i => List.ofFn (v i))) :
    s.Has unary (fun i => chosen (v i)) := by
  let a (i : ι) (j : Fin (b i)) := (j.val+1,decide (2 < |v i j|))
  have t := Scan.unary.pair Scan.bit
  have g : s.Has (unary.pair bit).list (fun i => List.ofFn (a i)) := by
    apply gen t n
    have k := s.counter b
    have u := (x.up b).atFn Scan.rat (j := fun p => p.2) k
    exact (k.map Fast.succ).pair (((s.each b).constant rat 2).apply₂
      (u.map Fraction.absolute) Fraction.less)
  have h := g.map (Fast.filterList t (Fast.snd Scan.unary bit))
  refine ((h.map (Fast.head t (0,false))).map (Fast.fst Scan.unary Scan.bit)).congr ?_
  intro i
  simp only [List.headD_eq_head?_getD,List.head?_filter,List.ofFn_eq_map,List.find?_map]
  unfold chosen pick tag
  change ((Option.map (a i) ((List.finRange (b i)).find? (fun j => decide (2 < |v i j|)))).getD
    (0,false)).1 = _
  cases (List.finRange (b i)).find? (fun j => decide (2 < |v i j|)) <;> rfl

theorem pivotRow {x u : ∀ i, Row (b i)} {j : ∀ i, Fin (b i)} (n : s.Has unary b)
    (a : s.Has Dense.vec (fun i => List.ofFn (x i))) (g : s.Has Dense.vec (fun i => List.ofFn (u i)))
    (k : s.Has unary (fun i => (j i).val)) :
    s.Has Dense.vec (fun i => List.ofFn (pivot (x i) (j i) (u i))) := by
  have q := (g.atFn Scan.rat (j := j) k).qdiv (a.atFn Scan.rat (j := j) k)
  apply gen Scan.rat n
  have m := s.counter b
  have r := (g.up b).atFn Scan.rat (j := fun p => p.2) m
  have v := (a.up b).atFn Scan.rat (j := fun p => p.2) m
  have c := ifThen Scan.rat (m.eq (k.up b)) (q.up b) ((s.each b).constant rat 0)
  refine ((r.qsub ((q.up b).qmul v)).qadd c).congr ?_
  intro i; simp only [pivot,Fin.val_inj]

theorem pivotMatrix {j : ∀ i, Fin (b i)} (n : s.Has unary b)
    (a : s.Has Dense.vec (fun i => List.ofFn (v i)))
    (d : s.Has Dense.mat (fun i => Dense.rows (t i).dual))
    (k : s.Has unary (fun i => (j i).val)) (l : ∀ i, L i) :
    s.Has Dense.mat (fun i => Dense.rows ((t i).replace (v i) (j i) (l i)).dual) := by
  have x := solve d a
  simp only [Dense.rows,Table.replace,Net.tabulate_eq]
  apply gen Dense.vs n
  have e := (d.up b).atFn (s := s.each b) (n := fun p => b p.1)
    (a := fun p r => List.ofFn ((t p.1).dual r))
    Dense.vs (j := fun p => p.2) (s.counter b)
  exact pivotRow (n.up b) (x.up b) e (j := fun p : Σ i, Fin (b i) => j p.1) (k.up b)

theorem update [Inhabited α] (u : Scan w) {j : ∀ i, Fin (b i)} {f : ∀ i, Fin (b i) → α}
    {y : ι → α} (n : s.Has unary b) (a : s.Has w.list (fun i => List.ofFn (f i)))
    (k : s.Has unary (fun i => (j i).val)) (v : s.Has w y) :
    s.Has w.list (fun i => List.ofFn (Function.update (f i) (j i) (y i))) := by
  apply gen u n
  have m := s.counter b
  have g := (a.up b).atFn u (j := fun p => p.2) m
  refine (ifThen u (m.eq (k.up b)) (v.up b) g).congr ?_
  intro p; simp only [Fin.val_inj,Function.update_apply]
end Scope.Has
end ThreeBody.BlockLearn.Binary

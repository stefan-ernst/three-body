module
public import ThreeBody.BlockWire
import Mathlib.Tactic.GCongr

/-! TB-70. Size of the serialized query and of every candidate,
including every dense transition matrix of every listed column. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary
open BlockCheck BlockArc BlockColumns Wire
variable {n h k W : ℕ} {q : Query}

theorem query_len (m : InputBits q h) : query.len q ≤ 22*(4*h+7)+(q.p+1) := by
  have a := tab_bound (fun i => rat_bound (m.mass i))
  have b := tab_bound (fun i => tab_bound (fun j => rat_bound (m.pos i j)))
  have c := tab_bound (fun i => tab_bound (fun j => rat_bound (m.vel i j)))
  have d := rat_bound m.date
  simp only [query,via_len,pair_len,unary_len]
  omega

def columnSize (n h w : ℕ) :=
  w+1+(w*(4*h+7)+(n*(2*(2*(w*(w*(4*h+7)))))+w*(4*h+7)))

theorem column_len {p : Column n} (e : Fold.Entries p.net h) (le : p.width ≤ W) :
    (column n).len p ≤ columnSize n h W := by
  have b (l s t i j) : rat.len (p.step l s t i j) ≤ 4*h+7 := by
    have a := e.step l.rev (s,t,0) j i
    simp only [Column.net,Fin.rev_rev] at a
    exact rat_bound a
  have v := tab_bound (fun l => tab_bound (fun s => tab_bound (fun t =>
    tab_bound (fun i => tab_bound (fun j => b l s t i j)))))
  refine le_trans (b := columnSize n h p.width) ?_ (by unfold columnSize; gcongr)
  simp only [column,via_len,dep_len,pair_len,unary_len]
  exact Nat.add_le_add_left (Nat.add_le_add (tab_bound fun i => rat_bound (e.col i))
    (Nat.add_le_add v (tab_bound fun i => rat_bound (e.row i)))) _

theorem list_bound {α : Type} (w : Wire α) (l : List α) (cnt : α → ℕ)
    (le : (l.map (fun t => cnt t+1)).sum ≤ W)
    (e : ∀ t ∈ l, cnt t ≤ W → w.len t ≤ h) :
    w.list.len l ≤ W+1+W*h := by
  rw [list_len]
  have a : l.length ≤ (l.map (fun t => cnt t+1)).sum ∧
      (l.map w.len).sum ≤ (l.map (fun t => cnt t+1)).sum * h := by
    induction l with
    | nil => simp
    | cons b l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons] at le ⊢
      obtain ⟨a,d⟩ := ih (by omega) (fun t ht => e t (List.mem_cons_of_mem _ ht))
      have f := e b (by simp) (by omega)
      rw [add_mul,Nat.succ_mul]
      constructor <;> omega
  exact Nat.add_le_add (Nat.add_le_add_right (a.1.trans le) 1)
    (a.2.trans (Nat.mul_le_mul_right h le))

def sequenceSize (n h w : ℕ) := w+1+w*(h+2+columnSize n h w)

theorem line_len {p : Line n} (e : Heights.LineOK h p) (le : Size.cost p ≤ W) :
    (line n).len p ≤ sequenceSize n h W := by
  refine list_bound _ p (fun t => t.2.width) le ?_
  intro t ht hw
  rw [pair_len,unary_len]
  exact Nat.add_le_add (by have := (e t ht).1; omega) (column_len (e t ht).2 hw)

theorem kernel_len {p : Pair n} (e : Heights.PairOK h p) (le : Size.paired p ≤ W) :
    (kernel n).len p ≤ sequenceSize n h W := by
  refine list_bound _ p (fun t => t.2.2.width) le ?_
  intro t ht hw
  simp only [pair_len,unary_len,← add_assoc]
  exact Nat.add_le_add (by have := (e t ht).1; omega) (column_len (e t ht).2 hw)

def arraySize (n h w : ℕ) :=
  21*sequenceSize n h w + (21*(21*sequenceSize n (6*h+2) (Size.jacSize w)) +
    21*(21*sequenceSize n (58*h) (Size.kernelSize w)))

theorem arrays_len (c : Setup) (m : InputBits q h) :
    (arrays c.n).len (c.arrays q) ≤ arraySize c.n (Heights.size c h) (Size.base c) := by
  obtain ⟨Y,A,K⟩ := Heights.arrays (c := c) m
  have y := Size.states (c.batch q)
  have a := Size.jac_bound q y
  simp only [arrays,via_len,pair_len]
  exact Nat.add_le_add (index_bound number fun i => line_len (Y i) (y i))
    (Nat.add_le_add (index_bound number fun i => index_bound number fun j => line_len (A i j) (a i j))
      (index_bound number fun i => index_bound number fun j =>
        kernel_len (K i j) (Size.compiled c q i j)))

def candidateSize (c : Setup) (h k p : ℕ) :=
  c.n+1+(c.depth+1+(arraySize c.n (Heights.size c h) (Size.base c)+
    (5*(4*(4+k*6)+7)+18*(4*(Heights.outputSize c h+1+(p+4))+7))))

theorem candidate_len (c : Setup) (m : InputBits q h) (k : ℕ) :
    candidate.len (c.candidate q k) ≤ candidateSize c h k q.p := by
  let a := c.candidate q k
  have r : Bits (4+k*6) a.r := ((Bits.one 0).div ((Bits.two k).pow 4)).mono (by omega)
  have z : Bits 4 16 := by constructor <;> decide
  have b : Bits (4+k*6) a.B :=
    ((Bits.one 0).div (z.mul ((Bits.two k).pow 6))).mono (by omega)
  have δ : Bits (4+k*6) a.δ := b
  have ε : Bits (4+k*6) a.ε := ((Bits.one 0).div (z.mul (Bits.two k))).mono (by omega)
  have M : Bits (4+k*6) a.M := (Bits.two k).mono (by omega)
  have out := index_bound physicalIndex (fun i => rat_bound ((Heights.readout c m k).2.2 i))
  simp only [candidate,via_len,dep_len,pair_len,unary_len]
  refine Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add (arrays_len c m) ?_) _) _
  have len {x : ℚ} (e : Bits (4+k*6) x) := rat_bound e
  have parts := Nat.add_le_add (len r) (Nat.add_le_add (len δ)
    (Nat.add_le_add (len M) (Nat.add_le_add (len ε) (Nat.add_le_add (len b) out))))
  exact parts.trans (by omega)

theorem encoded (r d : ℕ) :
    ∃ P : Polynomial ℕ, ∀ (B : ℕ) (q : Query), Uniform.Promised r d B q →
      ∃ j < P.eval (Uniform.inputSize B q), Uniform.Result q B j ∧
      run (query.put q) = some (candidate.put (Search.trial q j)) ∧
      ∀ i ≤ j, let (c,k) := Search.decode i
               candidate.len (Search.trial q i) ≤ candidateSize c (Uniform.inputSize B q) k q.p := by
  obtain ⟨P,h⟩ := Uniform.search r d
  refine ⟨P,fun B q a => ?_⟩
  obtain ⟨j,le,e⟩ := h B q a
  exact ⟨j,le,e,(result e.2.1).1,fun i _ => candidate_len _ a.bits _⟩

end ThreeBody.BlockLearn.Binary

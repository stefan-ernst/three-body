module
public import ThreeBody.BlockPad

/-! TB-70. Additive control of rows and dimensions for the variable
length sum in `Flat.collect`. Works also for ragged input lists. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Dense
open Wire Fast Polynomial

structure Span (L : ℕ) (a : Core) : Prop where
  row : vec.len a.1 ≤ L
  col : vec.len a.2.2 ≤ L
  depth : a.2.1.length ≤ L
  width : ∀ p ∈ a.2.1, ∀ i j, (p i j).length ≤ L
  entries : ∀ p ∈ a.2.1, ∀ i j, ∀ r ∈ p i j, vec.len r ≤ 10*L

namespace Span
variable {a b : Core} {L R : ℕ}
theorem init (a : Core) : Span (core.len a) a := by
  have h (p) (hp : p ∈ a.2.1) (i j) : mat.len (p i j) ≤ core.len a := by
    have l := (Trial.field mat (p i) j).trans (Trial.field (mat.table 2) p i)
    have k := l.trans (member panel hp)
    rw [core,pair_len,pair_len]; omega
  constructor
  · rw [core,pair_len]; omega
  · rw [core,pair_len,pair_len]; omega
  · rw [core,pair_len,pair_len]; have := count_le panel a.2.1; omega
  · exact fun p hp i j => (count_le vec _).trans (h p hp i j)
  · intro p hp i j r hr
    have := (member vec hr).trans (h p hp i j)
    omega

theorem pad (n : ℕ) : vec.len (List.replicate n 0) ≤ 10*n+1 := by
  rw [vec,list_len,List.map_replicate,List.sum_replicate,List.length_replicate,
    smul_eq_mul,show rat.len 0 = 5 by decide]
  omega

theorem plusSpan (h : Span L a) (g : Span R b) : Span (L+R) (plus a b) := by
  have r := h.row
  have s := g.row
  have t := h.col
  have u := g.col
  have get (p) (hp : p ∈ (plus a b).2.1) :
      ∃ x ∈ a.2.1, ∃ y ∈ b.2.1, p = combine x y := by
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hp
    change k < (List.zipWith combine a.2.1 b.2.1).length at hk
    have e := List.getElem_zipWith (h := hk)
    exact ⟨_,List.getElem_mem _,_,List.getElem_mem _,e⟩
  constructor
  · exact (Nat.le_succ _).trans ((appendLen rat a.1 b.1).le.trans (Nat.add_le_add r s))
  · exact (Nat.le_succ _).trans ((appendLen rat a.2.2 b.2.2).le.trans (Nat.add_le_add t u))
  · simp only [plus,List.length_zipWith]
    exact (min_le_left ..).trans (h.depth.trans (Nat.le_add_right ..))
  · intro p hp i j
    obtain ⟨x,hx,y,hy,rfl⟩ := get p hp
    simp only [combine,block,List.length_append,List.length_map]
    exact Nat.add_le_add (h.width _ hx i j) (g.width _ hy i j)
  · intro p hp i j v hv
    obtain ⟨x,hx,y,hy,rfl⟩ := get p hp
    simp only [combine,block] at hv
    rcases List.mem_append.mp hv with hv|hv
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
      have A := h.entries _ hx i j z hz
      have B := g.width _ hy i j
      have C := pad (y i j).length
      have D := appendLen rat z (List.replicate (y i j).length 0)
      unfold vec at *; omega
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
      have A := g.entries _ hy i j z hz
      have B := h.width _ hx i j
      have C := pad (x i j).length
      have D := appendLen rat (List.replicate (x i j).length 0) z
      unfold vec at *; omega

theorem length (h : Span L a) :
    core.len a ≤ L+(L+1+L*(2*(2*(L+1+L*(10*L))))+L) := by
  have bound (p) (hp : p ∈ a.2.1) : panel.len p ≤ 2*(2*(L+1+L*(10*L))) := by
    apply tab_bound; intro i; apply tab_bound; intro j
    have w := h.width p hp i j
    exact (bound_list vec (h.entries p hp i j)).trans
      (Nat.add_le_add (Nat.succ_le_succ w) (Nat.mul_le_mul_right _ w))
  rw [core,pair_len,pair_len]
  exact Nat.add_le_add h.row (Nat.add_le_add ((bound_list panel bound).trans
    (Nat.add_le_add (Nat.succ_le_succ h.depth) (Nat.mul_le_mul_right _ h.depth))) h.col)

theorem sums (l : List Core) (a : Core) :
    Span (core.list.len l + core.len a) (l.foldr plus a) := by
  have mono {L R x} (h : Span L x) (e : L ≤ R) : Span R x :=
    ⟨h.row.trans e,h.col.trans e,h.depth.trans e,fun p hp i j => (h.width p hp i j).trans e,
      fun p hp i j r hr => (h.entries p hp i j r hr).trans (Nat.mul_le_mul_left _ e)⟩
  induction l with
  | nil => exact mono (init a) (Nat.le_add_left ..)
  | cons b l ih =>
    rw [List.foldr_cons,cons_len]
    exact mono ((init b).plusSpan ih) (by omega)

end Span

theorem sums_fast : Fast (core.list.pair core) core (fun p => p.1.foldr plus p.2) := by
  refine foldRight cs cs plus_fast (X+(X+1+X*(2*(2*(X+1+X*(10*X))))+X)) ?_
  intro l a
  simp only [pair_len,eval_add,eval_mul,eval_X,eval_one,eval_ofNat]
  exact (Span.sums l a).length

end ThreeBody.BlockLearn.Binary.Dense

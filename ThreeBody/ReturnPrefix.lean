module

public import ThreeBody.ReturnWindow
import Mathlib.Tactic.Linarith

/-! Recover the local clock and readout from short-prefix representatives.
The finite coverage test is purely symbolic; its size does not grow
with precision. No recurrence of the exact physical state is assumed. -/
@[expose] public section
namespace ThreeBody.ReturnClock.Rule
open Set

variable {a B k : ℕ} {r : Rule a} {s : ℤ → Fin a}

def Covers (s : ℤ → Fin a) (B : ℕ) :=
  ∀ n : ℕ, ∃ j : Fin B, triple s j.val = triple s n

theorem covers_exists (s : ℤ → Fin a) : ∃ B, Covers s B := by
  let f := fun n : ℕ => triple s n
  let g := Function.invFun f
  obtain ⟨b,hb⟩ := Finite.bddAbove_range g
  refine ⟨b+1,fun n => ⟨⟨g (f n),Nat.lt_succ_of_le (hb (mem_range_self _))⟩,?_⟩⟩
  exact Function.invFun_eq (f:=f) (mem_range_self n)

theorem Fixed.cover (h : r.Fixed s) (pos : 0 < B)
    (test : ∀ i : Fin (2*B), ∃ j : Fin B, triple s j.val = triple s i.val) :
    Covers s B := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · exact ⟨⟨0,pos⟩,by simp [hn]⟩
    obtain ⟨j,hj⟩ := ih (n/2) (by omega)
    let b := n%2
    obtain ⟨l,hl⟩ := test ⟨2*j.val+b,by unfold b; omega⟩
    have same : state 0 s j.val = state 0 s (↑(n/2:ℕ)) := by
      simp [state,offset,hj]
    have step := congrArg (r.next 0 b) same
    rw [← h.transition 0 _ _ (by omega) (by unfold b; omega),
        ← h.transition 0 _ _ (by omega) (by unfold b; omega)] at step
    refine ⟨l,hl.trans ?_⟩
    have v : (2:ℤ)*↑(n/2:ℕ)+↑b = n := by unfold b; omega
    simpa only [state,pow_zero,Int.ediv_one,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,v]
      using congrArg Prod.fst step

theorem Fixed.representative (h : r.Fixed s) (cov : Covers s B) (k n : ℕ) :
    ∃ j : Fin (B*2^k), around k s j.val = around k s n := by
  obtain ⟨i,hi⟩ := cov (n / 2^k)
  have hr := Nat.mod_lt n (Nat.two_pow_pos k)
  let j := 2^k*i.val + n%2^k
  have hj : j < B*2^k := by
    rw [mul_comm]
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_left _ i.isLt)
    unfold j
    rw [Nat.mul_succ]
    omega
  have div : j / 2^k = i.val := by
    unfold j
    rw [Nat.mul_add_div (Nat.two_pow_pos k),Nat.div_eq_of_lt hr,add_zero]
  have rem : j % 2^k = n%2^k := (Nat.mul_add_mod _ _ _).trans (Nat.mod_eq_of_lt hr)
  have same : state k s j = state k s n := by
    simp only [state,offset,← Nat.cast_ofNat (n:=2) (R:=ℤ),← Nat.cast_pow,
      ← Int.natCast_ediv,← Int.natCast_emod,div,rem,hi]
  refine ⟨⟨j,hj⟩,?_⟩
  rw [← h.decode,← h.decode]
  simp only [labels,same]

/-- Short prefix only. A dummy value for unused contexts is harmless.
`data` may be a duration or a function of rational phase. -/
def lookup {α : Type} {N : ℕ} (ctx : Fin N → Window a k)
    (data : Fin N → α) (fallback : α) (z : Window a k) : α :=
  match (List.finRange N).find? (fun i => decide (ctx i = z)) with
  | some i => data i
  | none => fallback

theorem Fixed.lookup_eq (h : r.Fixed s) (cov : Covers s B)
    {ctx : Fin (B*2^k) → Window a k} (hc : ∀ j, ctx j = around k s j.val)
    {α : Type} (data : Fin (B*2^k) → α) (fallback : α) (n : ℕ) :
    ∃ j : Fin (B*2^k), around k s j.val = around k s n ∧
      lookup ctx data fallback (around k s n) = data j := by
  unfold lookup
  split
  next j e =>
    have matchFound := List.find?_some e
    exact ⟨j,(hc _).symm.trans (of_decide_eq_true matchFound),rfl⟩
  next e =>
    obtain ⟨j,hj⟩ := h.representative cov k n
    exact False.elim ((List.find?_eq_none.mp e j (List.mem_finRange j))
      (decide_eq_true ((hc j).trans hj)))

noncomputable def sample (τ : ℕ → ℝ) (x : Path 3) (i j : Body) (n : ℕ) (u : ℚ) :=
  let t := τ n + (u:ℝ)*(τ (n+1)-τ n)
  separation (x t i) (x t j)

/-- No decoder for distant returns is supplied. If matching windows
have small physical variation, early data suffice even at distant times. -/
theorem Fixed.fromPrefix (h : r.Fixed s) (cov : Covers s B)
    {ctx : Fin (B*2^k) → Window a k} (hc : ∀ j, ctx j = around k s j.val)
    {τ : ℕ → ℝ} (hz : τ 0 = 0) (hm : StrictMono τ)
    {m : Body → ℝ} {x v : Path 3} (sol : Solves m (Ici 0) x v)
    (i j : Body) (p d b : ℕ)
    (speed : ∀ u ≥ 0, ∀ l c, |v u l c| ≤ 2^b/4)
    (span : Fin (B*2^k) → ℚ) (readout : Fin (B*2^k) → ℚ → ℚ)
    {μ t : ℚ} (pos : 0 < μ) (floor : ∀ z, μ ≤ span z)
    (ht : 0 ≤ t) (hi : t ≤ 2^d*μ)
    (earlyTime : ∀ l, |τ (l.val+1)-τ l.val-(span l:ℝ)| ≤ 1/2^(p+d+b+3))
    (earlyValue : ∀ l, ∀ u ∈ Icc (0:ℚ) 1,
      |(readout l u:ℝ) - sample τ x i j l.val u| ≤ 1/2^(p+d+b+3))
    (variation : ∀ l n, around k s l = around k s n →
      |(τ (n+1)-τ n)-(τ (l+1)-τ l)| ≤ 1/2^(p+d+b+3) ∧
      ∀ u ∈ Icc (0:ℚ) 1, |sample τ x i j l u - sample τ x i j n u| ≤ 1/2^(p+d+b+3)) :
    ∃ q, r.query k d (triple s 0) (lookup ctx span μ) (lookup ctx readout (fun _ => 0)) t =
      some q ∧ |(q:ℝ) - separation (x t i) (x t j)| ≤ 1/2^(p+1) := by
  have half : (1:ℝ)/2^(p+d+b+3) + 1/2^(p+d+b+3) = 1/2^(p+d+b+2) := by
    rw [pow_succ _ (p+d+b+2)]
    ring
  apply h.forecast hz hm sol i j p d b k speed _ _ pos _ ht hi
  · intro n
    obtain ⟨l,hl,eq⟩ := h.lookup_eq cov hc span μ n
    rw [eq,← half]
    exact (abs_sub_le _ _ _).trans (add_le_add (variation _ _ hl).1 (earlyTime l))
  · intro n u hu
    obtain ⟨l,hl,eq⟩ := h.lookup_eq cov hc readout (fun _ => 0) n
    rw [eq,← half]
    exact (abs_sub_le _ _ _).trans (add_le_add (earlyValue l u hu) ((variation _ _ hl).2 u hu))
  · intro z
    unfold lookup
    split
    · exact floor _
    · exact le_rfl

end ThreeBody.ReturnClock.Rule

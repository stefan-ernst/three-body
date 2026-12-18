module
public import ThreeBody.BlockTaylorBits
public import ThreeBody.BlockFoldBits
public import ThreeBody.BlockProduct
import Mathlib.Tactic.Positivity

/-! TB-70. Heights of cached endpoints and the actual compiled edges.
Only splits train a new row; the saved endpoint at level k+1 therefore
has the height bound of a level k output, even on rejected trials. -/
@[expose] public section
namespace ThreeBody.BlockLearn
open BlockArc BlockCheck BlockTrain

theorem chop_grid {h : ℕ} {x : ℚ} (hx : |x| ≤ 2^h) (p : ℕ) :
    Grid (2^p) (h+1) (chop p x) := by
  have err : |chop p x - x| ≤ 1 := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact (chop_error _ _).trans (ulp_le_one _)
  refine ⟨Grid.chop_den ..,?_⟩
  rw [pow_succ,mul_two]
  have diff := ((abs_sub_abs_le_abs_sub (chop p x) x).trans err).trans
    (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) (n := h))
  exact (sub_le_iff_le_add.mp diff).trans (add_le_add le_rfl hx)

theorem Grid.add {d h : ℕ} {x y : ℚ} (a : Grid d h x) (b : Grid d h y) :
    Grid d (h+1) (x+y) := by
  refine ⟨(Rat.add_den_dvd_lcm ..).trans (Nat.lcm_dvd a.den b.den),?_⟩
  rw [pow_succ,mul_two]
  exact (abs_add_le ..).trans (add_le_add a.mag b.mag)

namespace Setup
variable {c : Setup} {q : Query} {M n : ℕ} {x : Start}

def leafHeight (c : Setup) (M : ℕ) :=
  let L := M+c.box
  c.D+1+(Cell.growth L c.D*c.D+L)+1

def level (c : Setup) (M n : ℕ) := c.leafHeight M + (c.b+3)*n

theorem leaf_grid (dx : c.Dyadic x) (m : ∀ i, Bits M (q.m i)) (u : c.Key) :
    Grid (2^c.D) (c.leafHeight M) ((c.program q).leaf x u) := by
  obtain ⟨hm,ht,hx⟩ := inputs dx m
  rcases u with ⟨w,_|j,i⟩
  · simp only [program,leaf,Net.tabulate_eq]
    exact chop_grid (Cell.endpoint_grid hm ht hx i _ (Finset.Subset.refl _)).mag _
  · simp only [program,leaf]
    have a := Cell.endpoint_grid hm ht hx i {j.val}
      (show _ ⊆ Finset.range (c.D+1) from Finset.singleton_subset_iff.mpr
        (Finset.mem_range.mpr j.isLt))
    rw [Finset.sum_singleton] at a
    exact chop_grid a.mag _

def Cached (c : Setup) (M n : ℕ) (z : c.Label) :=
  ∀ i, Grid (2^c.D) (c.level M n) (z ([],none,i))
def Saved (c : Setup) (M n : ℕ) (t : Table c.b c.Label) :=
  ∀ j, c.Cached M (n-1) (t.saved j)

def CompiledGrid (c : Setup) (M n : ℕ) (z : Tree c.Label) :=
  c.Cached M n z.out ∧
  (∀ o : c.Output, ∀ i, Grid (2^c.D) (c.level M n) (enter o n z i)) ∧
  (∀ o : c.Output, ∀ k j b i, Grid (2^c.D) (c.level M n) (bank o n z k j b i))

theorem level_succ (c : Setup) (M n : ℕ) :
    c.level M (n+1) = c.level M n + (c.b+3) := by
  rw [level,level,Nat.mul_succ,add_assoc]

theorem hit_grid {t : Table c.b c.Label} {v : Row c.b}
    (s : c.Saved M (n+1) t) (e : pick (t.solve v) = none) (q : Query) (x : Start) :
    c.CompiledGrid M (n+1) (.stop x ((c.program q).blend t v) ((c.program q).edges t v)) := by
  have weight (j : Fin c.b) : Grid (2^c.D) 2 (chop c.D (t.solve v j)) :=
    chop_grid (h := 1) (by simpa using small e j) _
  refine ⟨fun i => ?_,fun o i => ?_,fun _ _ _ _ _ => Grid.zero _ _⟩
  · simp only [Tree.out,Plan.blend,program,Net.tabulate_eq,cache_eq,interpolate,
      Option.isNone_none,ite_true]
    have a := Grid.sum Finset.univ _ (fun j _ => (weight j).mul (s j i))
    rw [Finset.card_univ,Fintype.card_fin,Nat.add_sub_cancel] at a
    exact (chop_grid a.mag c.D).weaken dvd_rfl (by rw [level_succ]; omega)
  · rw [enter,Plan.edges]
    refine (Grid.sum Finset.univ _ (h := 2) (d := 2^c.D) ?_).weaken dvd_rfl ?_
    · intro j _
      split
      · exact weight j
      · exact Grid.zero _ _
    · rw [Finset.card_univ,Fintype.card_fin,level_succ]; omega

theorem fork_grid {l r : Tree c.Label} (hl : c.CompiledGrid M n l)
    (hr : c.CompiledGrid M n r) (x : Start) (id : ℕ) :
    c.CompiledGrid M (n+1) (.fork x (c.join l.out r.out) id l r) := by
  have lift {y : ℚ} (h : Grid (2^c.D) (c.level M n) y) :=
    h.weaken dvd_rfl (show c.level M n ≤ c.level M (n+1) by rw [level_succ]; omega)
  refine ⟨fun i => lift (hr.1 i),fun o i => ?_,fun o k j b i => ?_⟩
  · simp only [enter]
    split
    · exact Grid.one _ _
    · exact Grid.zero _ _
  · simp only [bank]
    split
    · split
      · cases b
        · exact lift (hl.2.1 o i)
        · exact lift (hr.2.1 o i)
      · exact Grid.zero _ _
    · exact ((hl.2.2 o k j b i).add (hr.2.2 o k j b i)).weaken dvd_rfl
        (by rw [level_succ]; omega)

theorem trace_grid (m : ∀ i, Bits M (q.m i)) (n : ℕ) (s : Book c.b c.Label n) (x : Start)
    (ok : All (c.Saved M) n s) (dx : c.Dyadic x) :
    let z := (c.program q).run n s x
    c.CompiledGrid M n z.1 ∧ All (c.Saved M) n z.2 := by
  induction n generalizing x with
  | zero =>
    have leaf (u : c.Key) : Grid (2^c.D) (c.level M 0) ((c.program q).leaf x u) := by
      simpa only [level,mul_zero,add_zero] using leaf_grid dx m u
    refine ⟨⟨fun i => leaf _,fun o i => ?_,fun _ _ _ _ _ => Grid.zero _ _⟩,ok⟩
    simp only [Plan.run,enter,Tree.out,Pi.single_apply]
    split
    · exact leaf _
    · exact Grid.zero _ _
  | succ n ih =>
    obtain ⟨t,s⟩ := s
    rw [All] at ok
    rw [Plan.run]
    dsimp only
    cases e : pick (t.solve ((c.program q).row x)) with
    | none => exact ⟨hit_grid ok.1 e q x,ok⟩
    | some j =>
      obtain ⟨hl,sl⟩ := ih s x ok.2 dx
      let l := ((c.program q).run n s x).1
      have mid : c.Dyadic ((c.program q).middle l.out) := by
        intro i
        rw [Plan.middle,Net.tabulate_eq]
        exact (Grid.chop_den _ _).trans (Nat.pow_dvd_pow 2 (Nat.le_succ c.D))
      obtain ⟨hr,sr⟩ := ih _ _ sl mid
      refine ⟨fork_grid hl hr _ _,fun a => ?_,sr⟩
      simp only [Table.replace,Function.update_apply]
      split
      · exact hr.1
      · exact ok.1 a

theorem column_bits (m : ∀ i, Bits M (q.m i)) (dx : c.Dyadic x) (o : c.Output) :
    Fold.Entries (column o (c.build q x)).net (c.level M c.n+c.D) := by
  have ok := all_fresh c.a (c.program q).zero (c.Saved M)
    (fun _ _ _ => Grid.zero _ _) c.n
  have g : c.CompiledGrid M c.n (c.build q x) := (trace_grid m _ _ _ ok dx).1
  exact ⟨fun _ => Bits.one _,fun i => (g.2.1 o i).bits (by positivity) le_rfl,
    fun l d i j => (g.2.2 o _ _ _ i).bits (by positivity) le_rfl⟩

end Setup
end ThreeBody.BlockLearn

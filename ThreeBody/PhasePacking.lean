module

public import ThreeBody.PhaseScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A rational family requiring a growing number of distinguishable
predictions. The initialization may be arbitrary, even discontinuous. -/
@[expose] public section
noncomputable section
namespace ThreeBody.PhaseDrift
open Set

variable {m : Body → ℝ} {x v : Path 3} {H : ℝ}

/-- The same time and scale units work for every grid size. -/
structure Schedule (H : ℝ) where
  L : ℚ
  D : ℚ
  large : 1 ≤ L
  late : H ≤ rate H*L
  pos : 0 < D
  small : D ≤ 1
  early : 12*((D:ℝ)*L) ≤ lag H

theorem Safe.schedule (s : Safe m x v H) {r : ℝ} (hr : 0 < r) :
    ∃ p : Schedule H, (p.D:ℝ) < r := by
  let z := max 1 (H/rate H)
  obtain ⟨L,l,_⟩ := exists_rat_btwn (show z < z+1 by linarith)
  obtain ⟨l₁,l₂⟩ := max_lt_iff.mp l
  have lp : (0:ℝ) < L := by linarith
  have hp := s.hpos
  have h : 0 < lag H := by unfold lag width; positivity
  obtain ⟨D,d,e⟩ := exists_rat_btwn (show (0:ℝ) < min r (min 1 (lag H/(12*L))) by positivity)
  obtain ⟨dr,de⟩ := lt_min_iff.mp e
  obtain ⟨d₁,d₂⟩ := lt_min_iff.mp de
  refine ⟨⟨L,D,by exact_mod_cast l₁.le,?_,by exact_mod_cast d,by exact_mod_cast d₁.le,?_⟩,dr⟩
  · rw [mul_comm]
    exact ((div_lt_iff₀ s.rate_pos).mp l₂).le
  · linarith [(lt_div_iff₀ (by positivity : (0:ℝ) < 12*L)).mp d₂]

namespace Schedule
variable (p : Schedule H) {n : ℕ}

def grid (n : ℕ) (i : Fin (n+1)) : ℚ := 1 + i.val*p.D/n

def gap := rate H*((p.D:ℝ)*p.L)

theorem gap_pos (s : Safe m x v H) : 0 < p.gap := by
  have l : 0 < p.L := zero_lt_one.trans_le p.large
  exact mul_pos s.rate_pos (by have := p.pos; positivity)

theorem inside (hn : 0 < n) (i : Fin (n+1)) :
    1 ≤ p.grid n i ∧ p.grid n i ≤ 1+p.D := by
  have h : (i.val:ℚ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have := p.pos
  unfold grid
  refine ⟨le_add_of_nonneg_right (by positivity),add_le_add_right ?_ _⟩
  rw [div_le_iff₀ (by positivity),mul_comm p.D]
  exact mul_le_mul_of_nonneg_right h p.pos.le

/-- Each pair has a rational distinguishing date, not necessarily the
same date for the whole grid. -/
theorem witness (s : Safe m x v H) {i j : Fin (n+1)} (ij : i < j) :
    ∃ t : ℚ, p.L ≤ t ∧ t ≤ p.L*n ∧
      p.gap ≤ dist (vel v (p.grid n j) t) (vel v (p.grid n i) t) := by
  have hn : 0 < n := by omega
  have l : 0 < p.L := zero_lt_one.trans_le p.large
  have d := p.pos
  let k : ℚ := (j.val:ℚ)-i.val
  have k₁ : 1 ≤ k := by
    have b : (i.val:ℚ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val by omega)
    unfold k
    linarith
  have k₂ : k ≤ n := by
    have b : (j.val:ℚ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    unfold k
    linarith [(show (0:ℚ) ≤ i.val by positivity)]
  have kp : 0 < k := zero_lt_one.trans_le k₁
  let t := p.L*n/k
  have tl : p.L ≤ t := (le_div_iff₀ kp).mpr (mul_le_mul_of_nonneg_left k₂ l.le)
  have tu : t ≤ p.L*n := (div_le_iff₀ kp).mpr (le_mul_of_one_le_right (by positivity) k₁)
  have diff : p.grid n j-p.grid n i = k*p.D/n := by unfold grid k; ring
  have lt : p.grid n i < p.grid n j := sub_pos.mp (diff.symm ▸
    (by positivity : 0 < k*p.D/n))
  have eq : ((p.grid n j:ℝ)-p.grid n i)*t = (p.D:ℝ)*p.L := by
    have e : (p.grid n j-p.grid n i)*t = p.D*p.L := by
      rw [diff]
      unfold t
      field_simp
    exact_mod_cast e
  have tj : p.grid n j ≤ 2 := by linarith [(p.inside hn j).2,p.small]
  have hi := s.sensitivity (a:=p.grid n i) (b:=p.grid n j) (t:=t)
    (by exact_mod_cast (p.inside hn i).1) (by exact_mod_cast lt) (by exact_mod_cast tj)
    (by exact_mod_cast p.large.trans tl)
    (p.late.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast tl) s.rate_pos.le))
    (by rw [eq]; exact p.early)
  exact ⟨t,tl,tu,by rw [eq] at hi; exact hi.1⟩

/-- Any reusable summary which is the only launch input to the time
query must have at least n+1 distinguishable values by date L*n. -/
theorem count (s : Safe m x v H) {β : Type} [Fintype β] (encode : Fin (n+1) → β)
    (read : β → ℚ → Triple)
    (ok : ∀ i, ∀ t : ℚ, p.L ≤ t → t ≤ p.L*n →
      dist (read (encode i) t) (vel v (p.grid n i) t) < p.gap/2) :
    n+1 ≤ Fintype.card β := by
  have distinct : ∀ i j, i < j → encode i ≠ encode j := by
    intro i j ij e
    obtain ⟨t,lo,hi,h⟩ := p.witness s ij
    have x := ok i t lo hi
    rw [e] at x
    linarith only [x,ok j t lo hi,h,dist_triangle_left (vel v (p.grid n j) t)
      (vel v (p.grid n i) t) (read (encode j) t)]
  have inj : Function.Injective encode := by
    intro i j e
    exact le_antisymm (le_of_not_gt fun h => distinct j i h e.symm)
      (le_of_not_gt fun h => distinct i j h e)
  simpa using Fintype.card_le_of_injective encode inj

/-- A fixed compact phase space with common isometric evolution and a
continuous velocity decoder cannot cover even this rational scale grid.
There is no continuity requirement on the map from launch to phase. -/
theorem noFixedPhase (s : Safe m x v H) {P : Type} [MetricSpace P] [CompactSpace P]
    (step : ℚ → P → P) (iso : ∀ t, Isometry (step t))
    (read : P → Triple) (cont : Continuous read) (init : ℚ → P) :
    ∃ a ∈ Icc 1 (1+p.D), ∃ t : ℚ, p.L ≤ t ∧
      p.gap/4 < dist (read (step t (init a))) (vel v a t) := by
  have hp := p.gap_pos s
  obtain ⟨δ,hδ,u⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous cont) (p.gap/4) (by positivity)
  obtain ⟨S,_,hf,cover⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_univ (X:=P)).totallyBounded δ hδ
  let := hf.fintype
  have near : ∀ a, ∃ y : S, dist (init a) y.val < δ := by
    intro a
    obtain ⟨y,hy,e⟩ := Set.mem_iUnion₂.mp (cover (Set.mem_univ (init a)))
    exact ⟨⟨y,hy⟩,e⟩
  choose code close using near
  let N := Fintype.card S + 1
  by_contra! bound
  have impossible := p.count s (n:=N) (fun i => code (p.grid N i))
    (fun y t => read (step t y.val)) (by
      intro i t lo _
      let a := p.grid N i
      have h := u (a:=step t (code a).val) (b:=step t (init a))
        (by rw [(iso t).dist_eq,dist_comm]; exact close a)
      have e := bound a (p.inside (by unfold N; omega) i) t lo
      apply lt_of_le_of_lt (dist_triangle _ (read (step t (init a))) _)
      exact (add_lt_add_of_lt_of_le h e).trans_eq (by ring))
  unfold N at impossible
  omega

end Schedule
end ThreeBody.PhaseDrift

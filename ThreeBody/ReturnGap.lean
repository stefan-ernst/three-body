module

public import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An obstruction to reading a periodic signal on a uniform grid by
finite binary states. Shared with the separate foundation workspace. -/
@[expose] public section
namespace ThreeBody.ReturnClock
open Set

/-- Equal states remain equal when the same bit is appended. -/
def BinaryStates {α : Type} (c : ℕ → α) : Prop :=
  ∀ i j, c i = c j → ∀ b : ℕ, b < 2 → c (2*i+b) = c (2*j+b)

theorem BinaryStates.block {α : Type} {c : ℕ → α} (hc : BinaryStates c)
    {i j : ℕ} (same : c i = c j) (k m : ℕ) (hm : m < 2^k) :
    c (2^k*i+m) = c (2^k*j+m) := by
  induction k generalizing m with
  | zero => simp [show m = 0 by rw [pow_zero] at hm; omega,same]
  | succ k ih =>
    rw [pow_succ] at hm
    have e := hc _ _ (ih (m/2) (by omega)) (m%2) (by omega)
    rw [pow_succ, mul_right_comm _ 2 i, mul_right_comm _ 2 j]
    convert e using 2 <;> omega

/-- A repeated state with a physical discrepancy at the very same
rational phase. The indices need not be within any prescribed horizon. -/
def Gap (f : ℝ → ℝ) (h δ : ℝ) : Prop :=
  ∀ (α : Type) [Finite α] (c : ℕ → α), BinaryStates c →
    ∃ i j : ℕ, c i = c j ∧ ∃ u ∈ Icc (0:ℚ) 1,
      δ < |f (((i:ℝ)+u)*h) - f (((j:ℝ)+u)*h)|

theorem Gap.noReadout {f : ℝ → ℝ} {h δ : ℝ} (gap : Gap f h δ)
    {α : Type} [Finite α] {c : ℕ → α} (hc : BinaryStates c) (read : α → ℚ → ℝ) :
    ∃ i : ℕ, ∃ u ∈ Icc (0:ℚ) 1, δ/2 < |read (c i) u - f (((i:ℝ)+u)*h)| := by
  obtain ⟨i,j,e,u,hu,big⟩ := gap α c hc
  by_contra! bound
  have a := bound i u hu
  rw [e,abs_sub_comm] at a
  exact (not_lt_of_ge ((abs_sub_le _ (read (c j) u) _).trans
    ((add_le_add a (bound j u hu)).trans (by linarith)))) big

private theorem expand {x : ℝ} (hx : Irrational x) :
    ∃ n : ℕ, ∃ z : ℤ, 1/4 ≤ 2^n*x-z ∧ 2^n*x-z ≤ 3/4 := by
  let m := ⌊x+1/2⌋
  let y := x-m
  have small : |y| ≤ 1/2 := by
    unfold y m
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (x+1/2),Int.lt_floor_add_one (x+1/2)]
  have pos : 0 < |y| := abs_pos.mpr (sub_ne_zero.mpr (hx.ne_int m))
  have ex : ∃ n : ℕ, 1/4 ≤ 2^n*|y| := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((1/4)/|y|) (by norm_num : (1:ℝ) < 2)
    exact ⟨n,((div_lt_iff₀ pos).mp hn).le⟩
  let n := Nat.find ex
  have lo : 1/4 ≤ 2^n*|y| := Nat.find_spec ex
  have hi : 2^n*|y| ≤ 1/2 := by
    by_cases h : n = 0
    · simpa [h] using small
    have prev : ¬ 1/4 ≤ 2^(n-1)*|y| := Nat.find_min ex (show n-1 < n by omega)
    rw [← Nat.sub_add_cancel (show 1 ≤ n by omega),pow_succ]
    linarith
  have eq : 2^n*x - (((2:ℤ)^n*m:ℤ):ℝ) = 2^n*y := by
    unfold y
    push_cast
    ring
  rcases le_total 0 y with hy|hy
  · rw [abs_of_nonneg hy] at lo hi
    exact ⟨n,2^n*m,by linarith,by linarith⟩
  · rw [abs_of_nonpos hy] at lo hi
    refine ⟨n,2^n*m-1,?_⟩
    rw [Int.cast_sub,Int.cast_one]
    constructor <;> linarith

/-- If a long block contains a large discrepancy, some common rational
phase in a pair of corresponding leaves still witnesses it. -/
private theorem rationalPhase {g : ℝ → ℝ} {x δ : ℝ} {N : ℕ}
    (cg : Continuous g) (hx : 0 ≤ x) (hn : x < N) (big : δ < g x) :
    ∃ m : ℕ, m < N ∧ ∃ u ∈ Icc (0:ℚ) 1, δ < g (m+u) := by
  obtain ⟨ε,hε,he⟩ := Metric.continuousAt_iff.mp (cg.continuousAt (x:=x))
    _ (sub_pos.mpr big)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right x hε) hn)
  have hq0 : 0 ≤ q := by exact_mod_cast hx.trans hq.le
  let m := ⌊q⌋₊
  have hm : (m:ℚ) ≤ q := Nat.floor_le hq0
  have hm' : q < (m:ℚ)+1 := Nat.lt_floor_add_one q
  obtain ⟨a,b⟩ := lt_min_iff.mp hq'
  have hN : q < (N:ℚ) := by exact_mod_cast b
  refine ⟨m,by exact_mod_cast hm.trans_lt hN,q-m,⟨by linarith,by linarith⟩,?_⟩
  have e := he (x:=q) (by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hq)]; linarith)
  rw [Real.dist_eq,abs_lt] at e
  rw [Rat.cast_sub,Rat.cast_natCast,add_sub_cancel]
  linarith

/-- Irrational sampling of a periodic signal that stays away from its
initial value over the middle half-cycle. No equidistribution estimate
or bound on the number of states is needed. -/
theorem phaseGap {f : ℝ → ℝ} {P h δ : ℝ}
    (cf : Continuous f) (per : Function.Periodic f P) (hp : 0 < P)
    (hh : 0 < h) (irr : Irrational (h/P))
    (far : ∀ t ∈ Icc (P/4) (3*P/4), δ < |f 0 - f t|) : Gap f h δ := by
  intro α _ c hc
  obtain ⟨i,j,ne,same⟩ := Finite.exists_ne_map_eq_of_infinite c
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (P/h) (by norm_num : (1:ℝ) < 2)
  have hx := (irr.intCast_mul (show (j:ℤ)-i ≠ 0 by omega)).natCast_mul (Nat.two_pow_pos k).ne'
  push_cast at hx
  obtain ⟨n,z,lo,hi⟩ := expand hx
  let N := 2^(n+k)
  let A : ℕ := N*i
  let B : ℕ := N*j
  let t := ((B:ℝ)-A)*h-z*P
  have ht : t ∈ Icc (P/4) (3*P/4) := by
    have e : t = (2^n*(2^k*((j-i:ℝ)*(h/P)))-z)*P := by
      unfold t A B N
      push_cast
      rw [pow_add]
      field_simp
    rw [e]
    exact ⟨by linarith [mul_le_mul_of_nonneg_right lo hp.le],
      by linarith [mul_le_mul_of_nonneg_right hi hp.le]⟩
  have span : P < (N:ℝ)*h := by
    apply (div_lt_iff₀ hh).mp
    unfold N
    push_cast
    exact hk.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  let l := ⌈A*h/P⌉
  let x := ((l:ℝ)*P-A*h)/h
  have x0 : 0 ≤ x := div_nonneg (sub_nonneg.mpr ((div_le_iff₀ hp).mp (Int.le_ceil _))) hh.le
  have xn : x < N := by
    apply (div_lt_iff₀ hh).mpr
    have e : (l:ℝ) < (A*h+P)/P := by rw [add_div,div_self hp.ne']; exact Int.ceil_lt_add_one _
    linarith [(lt_div_iff₀ hp).mp e]
  let g := fun y : ℝ => |f ((A+y)*h) - f ((B+y)*h)|
  have big : δ < g x := by
    have e : ((A:ℝ)+x)*h = l • P := by
      unfold x
      rw [zsmul_eq_mul,add_mul,div_mul_cancel₀ _ hh.ne']
      ring
    have e' : ((B:ℝ)+x)*h = t + (l+z) • P := by
      rw [zsmul_eq_mul,Int.cast_add]
      rw [zsmul_eq_mul] at e
      unfold t
      linarith
    unfold g
    rw [e,e',per.zsmul_eq l,per.zsmul (l+z)]
    exact far t ht
  obtain ⟨m,hm,u,hu,hu'⟩ := rationalPhase (g:=g) (by unfold g; fun_prop) x0 xn big
  refine ⟨A+m,B+m,hc.block same (n+k) m hm,u,hu,?_⟩
  simpa only [Nat.cast_add,add_assoc] using hu'

/-- In the commensurate case, a residue suffices for exact agreement,
even throughout each segment. -/
theorem residue {f : ℝ → ℝ} {P h : ℝ} (per : Function.Periodic f P) (hp : 0 < P)
    {q : ℚ} (eq : (q:ℝ) = h/P) (i : ℕ) (u : ℝ) :
    f ((i+u)*h) = f (((i%q.den:ℕ)+u)*h) := by
  have step : (q.den:ℝ)*h = q.num*P := by
    rw [Rat.cast_def] at eq
    have pos : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
    linarith [(div_eq_div_iff pos.ne' hp.ne').mp eq]
  have e : (i%q.den:ℕ) + (q.den:ℝ)*(i/q.den:ℕ) = i := by
    exact_mod_cast Nat.mod_add_div i q.den
  have p : Function.Periodic f ((q.den:ℝ)*h) := step.symm ▸ per.int_mul q.num
  convert (p.nat_mul (i/q.den)) (((i%q.den:ℕ)+u)*h) using 2
  linarith [congrArg (fun x : ℝ => x*h) e]

theorem phaseGap_iff {f : ℝ → ℝ} {P h δ : ℝ}
    (cf : Continuous f) (per : Function.Periodic f P) (hp : 0 < P)
    (hh : 0 < h) (hd : 0 ≤ δ)
    (far : ∀ t ∈ Icc (P/4) (3*P/4), δ < |f 0 - f t|) :
    Gap f h δ ↔ Irrational (h/P) := by
  refine ⟨?_,fun irr => phaseGap cf per hp hh irr far⟩
  rintro gap ⟨q,eq⟩
  let c := fun i : ℕ => (⟨i%q.den,Nat.mod_lt i q.den_pos⟩ : Fin q.den)
  have hc : BinaryStates c := by
    intro i j e b _
    have hmod : i ≡ j [MOD q.den] := congrArg Fin.val e
    exact Fin.ext ((hmod.mul_left 2).add (Nat.ModEq.refl b))
  obtain ⟨i,j,e,u,_,big⟩ := gap _ c hc
  have m : i%q.den = j%q.den := congrArg Fin.val e
  rw [residue per hp eq i,residue per hp eq j,m,sub_self,abs_zero] at big
  exact hd.not_gt big

end ThreeBody.ReturnClock

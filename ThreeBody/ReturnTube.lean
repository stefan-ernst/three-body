module

public import ThreeBody.ReturnCell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-98. A local weighted error bound, with no iterate in its
statement, suffices for all dyadic normal tubes. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnCell
open BlockArc BlockLearn PredictionTarget ReturnGroup Set Metric
open Chart (CZ)

variable {M : Set Z} {S : M → M} {p : Body → ℚ} {h : ℚ} {x : M}
  {k : ℕ} {r A : ℝ} {a : M} {K : M → CZ → CZ}

/-- The gauge may depend on the current center and on the scalar
width. It is tested on arbitrary small errors, not on an orbit. -/
def Weighted (p : Body → ℚ) (h : ℚ) (S : M → M) (k : ℕ) (r A : ℝ)
    (K : M → CZ → CZ) : Prop :=
  ∀ u ∈ ball (0:CZ) r, ∀ l : ℝ, 0 < l → 4*A*l ≤ 1 →
    ∃ W : M → CZ → ℝ, ∀ y e,
      ‖e‖ ≤ W y e ∧ (‖e‖ ≤ l → l^2 * W y e ≤ A * ‖e‖) ∧
      (W y e ≤ l →
        let z := raw k (K y u)
        W (S y) (complexStep p h (z+e) - complexStep p h z) ≤ W y e + A*l^2)

theorem cubic_budget (hr : 0 < r) (ha : 1 ≤ A) (k d : ℕ) :
    ∃ b : ℕ, 4*(1/(2:ℝ)^b) < r ∧
      ∀ n : ℕ, ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ 4*A*l ≤ 1 ∧
        2^n*(A*l^2) ≤ l/2 ∧ A*(2^k * Chart.radius b d n) ≤ l^3/2 := by
  have hp := zero_lt_one.trans_le ha
  obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt
    (max (4/r) (2*A*2^k*((2:ℝ)^d)^3*(4*A)^3)) (by norm_num : (1:ℝ) < 2)
  obtain ⟨left,right⟩ := max_lt_iff.mp hb
  refine ⟨b,?_,fun n => ?_⟩
  · rw [← mul_div_assoc,mul_one]
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith [(div_lt_iff₀ hr).mp left])
  have big : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  refine ⟨1/(4*A*2^n),by positivity,(div_le_one (by positivity)).mpr
    (one_le_mul_of_one_le_of_one_le (by linarith) big),?_,?_,?_⟩
  · field_simp
    exact big
  · field_simp
    norm_num
  · unfold Chart.radius Chart.horizon
    field_simp
    linarith

theorem Germ.bounded (g : Germ S k r a K) (ret : Returns p h S x)
    (rot : Rotation S x) (safe : Cell.Safe p h (2^k+1))
    (ha : 1 ≤ A) (w : Weighted p h S k r A K)
    {u v : CZ} (hu : u ∈ ball 0 r) {l : ℝ} (hl : 0 < l) (small : l ≤ 1)
    (room : 4*A*l ≤ 1) (init : A * ‖raw k v - raw k (K a u)‖ ≤ l^3/2)
    {i : ℕ} (hi : i*(A*l^2) ≤ l/2) : ‖longMap p h k i v‖ ≤ 2^k := by
  obtain ⟨W,bound⟩ := w u hu l hl room
  let y := fun j : ℕ => S^[j] a
  let z := fun j => raw k (K (y j) u)
  let e := fun j => longMap p h k j v - z j
  have start : A * ‖e 0‖ ≤ l^3/2 := init
  have near : ‖e 0‖ ≤ l := by
    have le := le_mul_of_one_le_left (norm_nonneg (e 0)) ha
    linarith [pow_le_of_le_one hl.le small (by decide : 3 ≠ 0)]
  have hp := zero_lt_one.trans_le ha
  have step (j : ℕ) : e (j+1) = complexStep p h (z j + e j) - complexStep p h (z j) := by
    have eq : z (j+1) = complexStep p h (z j) := by
      unfold z y
      rw [Function.iterate_succ_apply',g.intertwine ret rot safe _ hu]
    rw [show z j + e j = longMap p h k j v by unfold e; abel]
    unfold e longMap
    rw [eq,Function.iterate_succ_apply']
  have control (j : ℕ) (hj : j ≤ i) : W (y j) (e j) ≤ l/2+j*(A*l^2) := by
    induction j with
    | zero =>
      have first := (bound (y 0) (e 0)).2.1 near
      simp only [Nat.cast_zero,zero_mul,add_zero]
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos hl)
      linarith
    | succ j ih =>
      have prev := ih (by omega)
      have time := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_succ_le hj))
        (by positivity : 0 ≤ A*l^2)).trans hi
      have next := (bound (y j) (e j)).2.2 (by linarith)
      rw [step,show y (j+1) = S (y j) from Function.iterate_succ_apply' S j a,Nat.cast_succ]
      exact next.trans (by linarith)
  have err := (bound (y i) (e i)).1.trans (control i le_rfl)
  have triangle : ‖longMap p h k i v‖ ≤ ‖e i‖ + ‖z i‖ := norm_le_norm_sub_add _ _
  have cap : ‖z i‖ + 1 ≤ 2^k := g.cap _ _ hu
  linarith

structure Local (p : Body → ℚ) (h : ℚ) (S : M → M) (k : ℕ) : Prop where
  inside : ∀ y : M, ‖scaled k y‖ ≤ 1/2
  charts : ∃ r A : ℝ, 0 < r ∧ 1 ≤ A ∧ ∀ a : M, ∃ K,
    Germ S k r a K ∧ Weighted p h S k r A K

theorem Local.patches [CompactSpace M] (geom : Local p h S k)
    (ret : Returns p h S x) (safe : Cell.Safe p h (2^k+1)) (d : ℕ) :
    ∃ b, ∀ n, Patches p h k d n b (scaled k '' M) := by
  obtain ⟨rot⟩ := ret.rotation
  obtain ⟨r,A,hr,ha,charts⟩ := geom.charts
  obtain ⟨b,hb,width⟩ := cubic_budget hr ha k d
  refine ⟨b,fun n => ⟨?_,?_⟩⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact geom.inside ⟨y,hy⟩
  rintro _ ⟨y,hy,rfl⟩
  let a : M := ⟨y,hy⟩
  obtain ⟨K,g,w⟩ := charts a
  let c := inputPoint k y
  have sub (u : CZ) (hu : u ∈ closedBall c (4*(1/(2:ℝ)^b))) : u-c ∈ ball 0 r :=
    mem_ball_zero_iff.mpr ((mem_closedBall_iff_norm.mp hu).trans_lt hb)
  refine ⟨fun u => K a (u-c),fun u hu =>
    (g.hol a _ (sub u hu)).comp (f := fun v => v-c) (analyticAt_id.sub analyticAt_const),?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩ h
    exact g.fix ⟨z,hz⟩ (mem_ball_zero_iff.mp (sub _ h))
  intro i hi u hu v hv
  obtain ⟨l,hl,small,room,time,init⟩ := width n
  refine g.bounded ret rot safe ha w (sub u hu) hl small room ?_ ?_
  · apply le_trans _ init
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans ha)
    rw [raw,raw,← smul_sub,norm_smul,norm_pow,Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hv) (by positivity)
  · have hp := zero_lt_one.trans_le ha
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hi : (i:ℝ) ≤ 2^n)
      (by positivity)).trans time

end ThreeBody.ReturnCell

module

public import ThreeBody.PredictionTubes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-73. Recover flow composition, mesh transport and the real cell
bound from actual solutions in the same tube as the complex extension. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc BlockCheck BlockLearn Set Filter Topology

def vector (m : Body → ℚ) (h : ℚ) (x : Z) : Z :=
  (h:ℝ) • field (fun i => (m i:ℝ)) x

variable {m : Body → ℚ} {h : ℚ} {R : ℝ}

theorem speed (safe : Cell.Safe m h R) {x : Z} (hx : ‖x‖ ≤ R) :
    ‖vector m h x‖ ≤ 1/20 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  have a := safe.small
  have eq : vector m h x i = MvPolynomial.eval x (Cell.vector m h i) := by
    simp [vector,Cell.vector,Cell.map_raw]
  rw [Real.norm_eq_abs,eq]
  apply (CellLie.eval_box safe.1 hx _).trans
  exact (mul_le_mul (a.size i) (pow_le_pow_right₀ a.box (a.degree i))
    (pow_nonneg (zero_le_one.trans a.box) _) a.nonneg).trans (by linarith [a.step])

theorem unit_bound (safe : Cell.Safe m h R) {w : ℝ → Z} (start : ‖w 0‖+1 ≤ R)
    (dw : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt w (vector m h (w s)) s) :
    ∀ s ∈ Icc (0:ℝ) 1, ‖w s‖ ≤ R := by
  let S := {s | ‖w s‖ ≤ R}
  have cont : ContinuousOn w (Icc (0:ℝ) 1) :=
    fun s hs => (dw s hs).continuousAt.continuousWithinAt
  have cl : IsClosed (S ∩ Icc (0:ℝ) 1) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_le cont.norm continuousOn_const
  apply cl.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset (show ‖w 0‖ ≤ R by linarith)
  intro t ht past
  have sub : Icc 0 t ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right ht.2.le
  have move := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (dw s (sub hs)).hasDerivWithinAt)
    (fun _ hs => speed safe (past hs)) (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
  rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg ht.1] at move
  have lt : ‖w t‖ < R := by linarith [norm_le_norm_sub_add (w t) (w 0),ht.2]
  apply mem_nhdsWithin_of_mem_nhds
  exact ((dw t (Ico_subset_Icc_self ht)).continuousAt.norm.eventually
    (gt_mem_nhds lt)).mono fun _ hs => le_of_lt hs

/-- Physical input at just one sign. The step is signed; the time
parameter of a path is measured in whole cells. No tube derivatives,
composition law or one-cell bound are part of this hypothesis. -/
structure RealFlow (m : Body → ℚ) (h : ℚ) (start : Z) (n : ℕ)
    (z : ℕ → Z) (flow : ℕ → Z → Z) : Prop where
  zero : ∀ x, flow 0 x = x
  samples : ∀ i ≤ 2^n, z i = flow i start
  solve : ∀ i ≤ 2^n, ∀ x, ‖x-z i‖ ≤ ulp ((n+1)^2) → ∃ w : ℝ → Z,
    (∀ j : ℕ, j ≤ 2^n → w j = flow j x) ∧
    ∀ s ∈ Icc (0:ℝ) (2^n), HasDerivAt w (vector m h (w s)) s

variable {n : ℕ} {start : Z} {z : ℕ → Z} {flow : ℕ → Z → Z}

theorem RealFlow.initial (a : RealFlow m h start n z flow) : z 0 = start :=
  (a.samples 0 (Nat.zero_le _)).trans (a.zero _)

theorem RealFlow.compose (a : RealFlow m h start n z flow)
    {i j k : ℕ} (le : i+j+k ≤ 2^n) {x : Z}
    (hx : ‖x-z i‖ ≤ ulp ((n+1)^2))
    (hy : ‖flow j x-z (i+j)‖ ≤ ulp ((n+1)^2)) :
    flow (j+k) x = flow k (flow j x) := by
  obtain ⟨w,sw,dw⟩ := a.solve i (by omega) x hx
  obtain ⟨v,sv,dv⟩ := a.solve (i+j) (by omega) _ hy
  have jk : (j:ℝ)+k ≤ 2^n := by exact_mod_cast (show j+k ≤ 2^n by omega)
  rw [← sw (j+k) (by omega),← sv k (by omega),Nat.cast_add]
  apply unique_cell (smooth_field (fun l => (m l:ℝ)) (h:ℝ))
    (z := fun s => w (j+s)) (by positivity)
  · intro s hs
    have ds := dw (j+s) ⟨add_nonneg (by positivity) hs.1,by linarith [hs.2]⟩
    simpa only [one_smul,vector] using! ds.scomp s ((hasDerivAt_id' s).const_add (j:ℝ))
  · exact fun s hs => dv s ⟨hs.1,by linarith [hs.2,Nat.cast_nonneg (α := ℝ) j]⟩
  · have init : v 0 = flow j x := by simpa [a.zero] using sv 0 (Nat.zero_le _)
    simpa using (sw j (by omega)).trans init.symm

theorem RealFlow.along (a : RealFlow m h start n z flow) (i j : ℕ) (le : i+j ≤ 2^n) :
    flow j (z i) = z (i+j) := by
  rw [a.samples i (by omega),a.samples _ le]
  apply (a.compose (i := 0) (by omega) _ _).symm
  · rw [a.initial,sub_self,norm_zero]; exact (ulp_pos _).le
  · rw [zero_add,a.samples i (by omega),sub_self,norm_zero]; exact (ulp_pos _).le

theorem RealFlow.motion {c : Setup} {q : Query} {M : ℕ} {r ρ : ℝ}
    {G : Set Z} {φ : ℕ → Chart.CZ → Chart.CZ}
    (a : RealFlow q.m (c.step q) (graph q.input.p q.input.v) c.n z flow)
    (tubes : Chart.Tubes M c.depth c.box c.n r ρ z flow G φ)
    (hr : 0 ≤ r) (hρ : ρ ≤ Chart.clearance M c.depth c.n) (hd : c.depth ≤ M)
    (hn : 20*M+10 ≤ c.n) (hu : (c.n+1)^2 ≤ 2*c.u)
    (safe : Cell.Safe q.m (c.step q) R) (boxR : 2^c.box+1 ≤ R) :
    Cell.Motion c q z flow R := by
  have hs : (c.n+1)^2 ≤ 4*c.u := by omega
  refine ⟨a.initial,a.zero,a.along,?_,?_⟩
  · intro i j k le x hx
    apply a.compose le (hx.trans (ulp_anti hs))
    rw [← a.along i j (by omega)]
    have hz : ‖z i - z i‖ ≤ ulp (4*c.u) := by
      rw [sub_self,norm_zero]; exact (ulp_pos _).le
    apply (tubes.flow_lip hr hρ hd hn hs (by omega : i+j ≤ 2^c.n) hx hz).trans
    apply (mul_le_mul_of_nonneg_left hx (by positivity : (0:ℝ) ≤ 2^(3*c.n+2*M+1))).trans
    have room : 3*c.n+2*M+1 ≤ 2*c.u := by nlinarith
    apply le_trans _ (ulp_anti hu)
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) room)
      (ulp_pos _).le).trans
    rw [ulp,ulp,show 4*c.u = 2*c.u+2*c.u by omega,pow_add]
    exact le_of_eq (by field_simp)
  · intro i hi x hx
    obtain ⟨w,sw,dw⟩ := a.solve i hi.le x (hx.trans (ulp_anti hs))
    have init : w 0 = x := by simpa [a.zero] using sw 0 (Nat.zero_le _)
    have one : 1 ≤ (2:ℕ)^c.n := Nat.one_le_pow _ _ (by decide)
    have stop : w 1 = flow 1 x := by simpa using sw 1 one
    have bound : ‖w 0‖+1 ≤ R := by
      rw [init]
      exact (add_le_add_left ((pi_norm_le_iff_of_nonneg (by positivity)).mpr
        (tubes.box_bound hρ hd hn hs hi.le hx)) _).trans boxR
    have sub : Icc (0:ℝ) 1 ⊆ Icc 0 (2^c.n) := Icc_subset_Icc_right (by exact_mod_cast one)
    exact ⟨w,init,stop,fun s hs => ⟨unit_bound safe bound (fun t ht => dw t (sub ht)) s hs,
      dw s (sub hs)⟩⟩

end ThreeBody.PredictionTarget

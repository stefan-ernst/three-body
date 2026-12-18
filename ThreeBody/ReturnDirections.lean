module

public import ThreeBody.ReturnNormalize

/-! TB-98. Transfer readings of individual curves, possibly at
different bases, to sequences of actual visits at launch. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows.NormalRows
open BlockArc PredictionTarget ReturnGroup Filter Topology Set Mixed Metric

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {x y : M} {k : ℕ}
  {A : Z → Rows5} {D : Five → Matrix5} {V : Set M} {G : Five → Z} {L : ℝ}
  {P : Rows5} {u v : Five}

private theorem sample (R : Rotation S x) (y : M) {z : ℕ → M} (t : Tendsto z atTop (𝓝 x))
    (lim : Tendsto (fun n => scale n • obs P x (z n)) atTop (𝓝 u)) :
    ∃ j : ℕ → ℕ, Tendsto (fun n => S^[j n] y) atTop (𝓝 x) ∧
      Tendsto (fun n => scale n • obs P x (S^[j n] y)) atTop (𝓝 u) := by
  let r (n : ℕ) := 1/((n:ℝ)+1)
  have hit (n : ℕ) : ∃ j : ℕ, dist (z n) (S^[j] y) < r n ∧
      dist (scale n • obs P x (z n)) (scale n • obs P x (S^[j] y)) < r n := by
    have pos : 0 < r n := by unfold r; positivity
    have c := (tendsto_const_nhds (x := scale n)).smul ((obs_cont P x).tendsto (z n))
    obtain ⟨j,h,g⟩ := (denseFrom R y).mem_nhds
      ((eventually_mem_set.mpr (ball_mem_nhds _ pos)).and (c.eventually (ball_mem_nhds _ pos)))
    exact ⟨j,(dist_comm _ _).trans_lt (mem_ball.mp h),(dist_comm _ _).trans_lt (mem_ball.mp g)⟩
  choose j hj using hit
  exact ⟨j,t.congr_dist (squeeze_zero (fun _ => dist_nonneg)
    (fun n => (hj n).1.le) tendsto_one_div_add_atTop_nhds_zero_nat),
    lim.congr_dist (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (hj n).2.le) tendsto_one_div_add_atTop_nhds_zero_nat)⟩

variable (a : NormalRows S x A D G V) (m : Mesh p h S k) (R : Rotation S x)
  (carry : Carries p h S A) (paths : Paths M L) (hl : 1 ≤ L)

include a m R carry paths hl

private theorem move {γ : ℝ → M} {w : Z}
    (d : HasDerivAt (fun t => (γ t).val) w 0) (r : ℝ) :
    ∃ j, Ray S x (A x) j (r • A (γ 0) w) := by
  let P := A x
  obtain ⟨j,hj⟩ := (denseFrom R (γ 0)).mem_nhds (a.opened.mem_nhds a.start)
  let δ := S^[j] ∘ γ
  let y := δ 0
  obtain ⟨w',dw,eq⟩ := carry.along m (γ := γ) (by simp) d.hasDerivWithinAt j
  have dd : HasDerivAt (fun t => (δ t).val) w' 0 := by
    have diff := (m.hol j (γ 0)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 d
    simp only [Function.comp_def,m.along] at diff
    have uniq := uniqueDiffOn_Icc (show (0:ℝ) < 1 from zero_lt_one) 0 (by simp)
    rwa [← dw.derivWithin uniq,diff.hasDerivWithinAt.derivWithin uniq]
  have vel : Velocity y w' := ⟨δ,0,by simp,rfl,dw⟩
  have value : D (obs P x y) (P w') = A (γ 0) w := (a.value y hj w' vel).trans eq
  let s (n : ℕ) := (scale n)⁻¹ • r
  have small : Tendsto s atTop (𝓝 0) := by
    simpa only [s,scale,inv_pow,zero_smul] using!
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹)
        (by norm_num)).smul (tendsto_const_nhds (x := r))
  have cont : ContinuousAt δ 0 := tendsto_subtype_rng.mpr dd.continuousAt
  have der : HasDerivAt (fun t => obs P x (δ t)) (P w') 0 :=
    P.hasFDerivAt.comp_hasDerivAt 0 (dd.sub_const x.val)
  have big : Tendsto (fun n => ‖scale n‖) atTop atTop := by
    simpa [scale] using tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  have lim : Tendsto (fun n => scale n • (obs P x (δ (s n)) - obs P x y)) atTop
      (𝓝 (r • P w')) := by
    simpa [s,y] using! der.hasFDerivAt.lim r (c := scale) big
  obtain ⟨l,t,zero⟩ := sample (P := P) R y (z := fun _ => x) tendsto_const_nhds
    (u := 0) (by simp)
  obtain ⟨arrive,send⟩ := a.send m R carry paths hl hj a.start (cont.tendsto.comp small) t lim
  apply sample R x arrive
  change D (obs (A x) x (S^[j] (γ 0))) (A x w') = _ at value
  simpa only [y,δ,P,Function.comp_apply,smul_sub,sub_add_cancel,obs_zero,dual,a.base,
    Ring.inverse_one,one_apply_eq_self,map_smul,value,add_zero] using! send.add zero

private theorem add {j l : ℕ → ℕ} (first : Ray S x (A x) j u) (second : Ray S x (A x) l v) :
    Ray S x (A x) (fun n => j n + l n) (u+v) := by
  have lim : Tendsto (fun n => scale n • (obs (A x) x (S^[l n] x) - obs (A x) x x))
      atTop (𝓝 v) := by rw [obs_zero]; simpa only [sub_zero] using! second.2
  obtain ⟨arrive,send⟩ := a.send m R carry paths hl a.start a.start second.1 first.1 lim
  refine ⟨by simpa only [Function.iterate_add_apply] using arrive,?_⟩
  rw [undo_left (a.unit _ a.start)] at send
  simpa only [Function.iterate_add_apply,obs,scale,smul_sub,add_sub_cancel] using! first.2.add send

theorem rays (span : RowSpan M A) (u : Five) : ∃ j, Ray S x (A x) j u := by
  have mem : u ∈ Submodule.span ℝ {v : Five | ∃ (γ : ℝ → M) (w : Z),
      HasDerivAt (fun t => (γ t).val) w 0 ∧ A (γ 0) w = v} := by rw [span]; trivial
  suffices ∀ r : ℝ, ∃ j, Ray S x (A x) j (r • u) by simpa using this 1
  induction mem using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨γ,w,d,rfl⟩ := hv
    exact a.move m R carry paths hl (γ := γ) d
  | zero =>
    intro r
    exact ⟨fun _ => 0,by simp [Ray,observe_zero]⟩
  | add u v _ _ hu hv =>
    intro r
    obtain ⟨j,f⟩ := hu r
    obtain ⟨l,g⟩ := hv r
    rw [smul_add]
    exact ⟨_,a.add m R carry paths hl f g⟩
  | smul t v _ hv =>
    intro r
    rw [smul_smul]
    exact hv _

theorem shifts (span : RowSpan M A) : ∃ i, ShiftTest S x (A x) (dual D) i := by
  choose i h using a.rays m R carry paths hl span
  refine ⟨i,a.cut,a.hol,by simp [dual,a.base],fun u => (h u).1,?_⟩
  filter_upwards [a.opened.mem_nhds a.start] with y hy
  rintro j rfl u
  have lim : Tendsto (fun n => scale n • (obs (A x) x (S^[i u n] x) - obs (A x) x x))
      atTop (𝓝 u) := by rw [obs_zero]; simpa only [sub_zero] using! (h u).2
  have t := a.send m R carry paths hl a.start hy (h u).1 (j := fun _ => j) tendsto_const_nhds lim
  simpa only [obs_zero,a.base,one_apply_eq_self,← Function.iterate_add_apply,add_comm j] using! t.2

end ThreeBody.ReturnRows.NormalRows

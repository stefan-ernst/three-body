module
public import ThreeBody.CellScaleRestart
public import ThreeBody.CellScalePromise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-153. Compare the two radii only after rephasing. The independent
restart tube has width proportional to the inverse square of the horizon. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget.CellScale
open BlockArc BlockLearn Metric Filter Topology Set
open Chart (CZ)

variable {μ h : ℚ} {K : Five → Relative} {D : Five → Frame → CZ}
    {J : CTrack →L[ℂ] Sliding} {P : Five → CZ → Frame}
    {ρ r B η τ : ℝ} {k n s m : ℕ} {z : ℕ → Z}

def rad (m n : ℕ) : ℝ := 1/2^(2*n+m)

def Tubular (μ h : ℚ) (k m n : ℕ) (z : ℕ → Z) : Prop :=
  ∀ i ≤ 2^n, ∀ j ≤ 2^n,
    let U := closedBall (inputPoint k (z i)) (rad m n)
    AnalyticOnNhd ℂ (longMap (masses μ) h k j) U ∧
    ∀ v ∈ U, ‖longMap (masses μ) h k j v‖ ≤ 2^k

theorem ticks {i : ℕ} (hi : i ≤ 2^n) : (i:ℝ)*(1/2^n) ≤ 1 := by
  rw [← div_eq_mul_one_div,div_le_one (by positivity)]
  exact_mod_cast hi

theorem carrier (a : Atlas μ K J D P ρ) (hb : 0 < B) {u : Z}
    (hu : u ∈ range (angles μ k K)) : Sheet D k B (Chart.embed u) := by
  obtain ⟨t,rfl⟩ := hu
  exact ⟨t,0,by simpa using hb.le,by rw [map_zero,a.origin]; exact unscale _ _⟩

theorem disks (a : Atlas μ K J D P ρ) (b : Patches μ K D k B r)
    (hb : 0 < B) (restart : Restart μ h D k B η)
    (safe : Cell.Safe (masses μ) h (2^k+1))
    (inside : ∀ u ∈ range (angles μ k K), ‖u‖ ≤ 1/2)
    (hτ : 0 < τ) (room : 2*τ ≤ r/4) (budget : (1+r⁻¹)*(2*τ) ≤ η)
    (large : 2 ≤ m) (slack : 1/(2:ℝ)^m ≤ τ) (hs : 2*n+m ≤ s)
    (track : ∀ i ≤ 2^n, bias (Chart.embed (z i)) = 0 ∧
      ∃ u ∈ range (angles μ k K), ‖scaled k (z i)-u‖ ≤ τ*(1/2^n)) :
    Tubular μ h k m n z ∧ Disks (masses μ) h k m n s r z (range (angles μ k K)) := by
  let l := 1/(2:ℝ)^n
  have hl : 0 < l := by unfold l; positivity
  have low : l ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have hr := b.pos
  have paid : 2*τ ≤ η := by nlinarith [mul_pos (inv_pos.mpr hr) hτ]
  have pos : 0 < η := by linarith
  have width : rad m n ≤ τ*l^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right slack (sq_nonneg l))
    unfold rad l
    rw [pow_add,Nat.mul_comm 2 n,pow_mul]
    exact le_of_eq (by field_simp)
  have thin : rad m n ≤ τ*l :=
    width.trans (mul_le_mul_of_nonneg_left (by nlinarith) hτ.le)
  have ur : ulp s ≤ rad m n := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) hs)
  have ind : rad m n ≤ η*l^2 :=
    width.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg l))
  have meet {x} (hx : x ∈ starts k n s z) :
      (∃ u ∈ range (angles μ k K), ‖x-u‖ ≤ 2*τ*l) ∧
      ∃ y : CZ, ‖Chart.embed x-y‖ ≤ η*l^2 ∧ bias (expand k y) = 0 := by
    obtain ⟨i,hi,v,hv,rfl⟩ := hx
    obtain ⟨zero,u,hu,d⟩ := track i hi
    have ne := (Chart.scaled_dist k v (z i)).trans (hv.trans ur)
    refine ⟨⟨u,hu,(norm_sub_le_norm_sub_add_norm_sub _ (scaled k (z i)) _).trans ?_⟩,
      inputPoint k (z i),?_,?_⟩
    · change ‖scaled k (z i)-u‖ ≤ τ*l at d
      linarith
    · rw [inputPoint,← Chart.embed_sub,Chart.norm_embed]; exact ne.trans ind
    · rw [expand,unscale,zero]
  have cover (x) (hx : x ∈ starts k n s z) : ∃ u ∈ range (angles μ k K), ‖x-u‖ ≤ r/4 := by
    obtain ⟨u,hu,hx'⟩ := (meet hx).1
    exact ⟨u,hu,hx'.trans ((mul_le_of_le_one_right (by positivity) low).trans room)⟩
  refine ⟨?_,inside,cover,b.small,?_⟩
  · intro i hi j hj
    obtain ⟨zero,u,hu,near⟩ := track i hi
    have line := (restart l hl low _ (carrier a hb hu)).2
    have bound (q) (hq : q ≤ 2^n) (v) (hv : v ∈ closedBall (inputPoint k (z i)) (rad m n)) :
        ‖longMap (masses μ) h k q v‖ ≤ 2^k := by
      have dist : ‖inputPoint k (z i)-Chart.embed u‖ ≤ τ*l := by
        rwa [inputPoint,← Chart.embed_sub,Chart.norm_embed]
      have hit : ‖v-Chart.embed u‖ ≤ η*l := by
        apply (norm_sub_le_norm_sub_add_norm_sub _ (inputPoint k (z i)) _).trans
        linarith [mem_closedBall_iff_norm.mp hv,mul_le_mul_of_nonneg_right paid hl.le]
      have ok := line v (inputPoint k (z i)) hit ((mem_closedBall_iff_norm.mp hv).trans ind)
        (by rw [expand,unscale,zero]) 1 (by simp) q (ticks hq)
      simpa only [one_smul,add_sub_cancel,longMap,expand] using ok
    exact ⟨longMap_hol safe (fun q hq => bound q (hq.trans hj)),bound j hj⟩
  · intro u hu
    obtain ⟨Q,hol,sheet,lip,fix,_⟩ := b.charts u hu
    refine ⟨Q,hol,?_,?_,?_⟩
    · intro v hv
      have size : ‖Q v‖ ≤ 1 := by
        have test := restart l hl low _ (sheet v hv)
        have cap := test.2 (Q v) (Q v) (by rw [sub_self,norm_zero]; positivity)
          (by rw [sub_self,norm_zero]; positivity) test.1 0 (by simp) 0 (by simp)
        simp only [Function.iterate_zero_apply,zero_smul,add_zero,expand,norm_smul,norm_pow,
          Complex.norm_ofNat] at cap
        exact (mul_le_mul_iff_right₀ (by positivity : 0 < (2:ℝ)^k)).mp (by simpa using cap)
      have vcap := norm_le_norm_sub_add v (Chart.embed u)
      rw [Chart.norm_embed] at vcap
      apply (norm_sub_le _ _).trans
      linarith [inside u hu,mem_closedBall_iff_norm.mp hv,b.small,
        pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) large]
    · intro y hy v hv j hj
      have rad' : Chart.radius m 0 n ≤ rad m n := by
        have eq : Chart.radius m 0 n = 1/(2:ℝ)^(3*n+m) := by
          unfold Chart.radius Chart.horizon
          rw [pow_add,Nat.mul_comm 3 n,pow_mul]; field_simp
        rw [eq]
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
      have near := (mem_closedBall_iff_norm.mp hv).trans rad'
      have test := restart l hl low _ (sheet y hy)
      have ok := test.2 v (Q y) (near.trans (thin.trans
        (mul_le_mul_of_nonneg_right (by linarith) hl.le))) (near.trans ind)
        test.1 1 (by simp) j (ticks hj)
      simpa only [one_smul,add_sub_cancel,longMap,expand] using ok
    · intro x hx hx' c hc j hj
      obtain ⟨⟨v,hv,dist⟩,z',nz,zero⟩ := meet hx
      have here : Chart.embed x ∈ closedBall (Chart.embed u) (2*r) := by
        rw [mem_closedBall_iff_norm,← Chart.embed_sub,Chart.norm_embed]; linarith
      have there : Chart.embed v ∈ closedBall (Chart.embed u) (2*r) := by
        rw [mem_closedBall_iff_norm,← Chart.embed_sub,Chart.norm_embed]
        linarith [norm_sub_le_norm_sub_add_norm_sub v x u,norm_sub_rev v x,
          mul_le_of_le_one_right (by positivity : 0 ≤ 2*τ) low]
      have close := lip _ here _ there
      rw [fix v hv there,← Chart.embed_sub,Chart.norm_embed] at close
      apply (restart l hl low _ (sheet _ here)).2 _ z' _ nz zero c hc j (ticks hj)
      apply (norm_sub_le_norm_sub_add_norm_sub _ (Chart.embed v) _).trans
      rw [norm_sub_rev (Chart.embed v),← Chart.embed_sub,Chart.norm_embed]
      apply le_trans _ (mul_le_mul_of_nonneg_right budget hl.le)
      rw [mul_assoc,add_mul,one_mul]
      exact add_le_add dist (close.trans (mul_le_mul_of_nonneg_left dist (by positivity)))

end ThreeBody.PredictionTarget.CellScale

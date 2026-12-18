module

public import ThreeBody.EndpointTrack
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! R20a §4. A collar for each dyadic duration. Control the complete
image, including points which no trial will ever reach. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Track
open BlockArc BlockCheck EndpointForms Set
variable {q : Query} (t : Track q)

def L := t.K ^ (2^t.m : ℕ)
def w (j : ℕ) := t.d / t.L / (8*t.L)^j
def W : Carriers := fun j => tube t.z (2^t.m - 2^j) (t.w j)
def C : Carriers := fun j => tube t.z (2^t.m - 2^j) (t.w j / 2)
def A : Maps := fun j => (physicalStep q t.m)^[2^j]

theorem large : 1 ≤ t.L := one_le_pow₀ t.one
theorem width (j : ℕ) : 0 < t.w j := by
  have := t.pos
  have := t.large
  unfold w
  positivity

theorem anti {i j : ℕ} (h : i ≤ j) : t.w j ≤ t.w i := by
  have := t.large
  have := t.pos
  exact div_le_div_of_nonneg_left (by positivity)
    (by positivity) (pow_le_pow_right₀ (by linarith : 1 ≤ 8*t.L) h)

theorem shrink (j : ℕ) : t.L * t.w (j+1) = t.w j / 8 := by
  have := t.large
  simp only [w,pow_succ]
  field_simp

theorem fits (j : ℕ) : t.L * t.w j ≤ t.d := by
  have p := zero_lt_one.trans_le t.large
  refine (mul_le_mul_of_nonneg_left (t.anti (Nat.zero_le j)) p.le).trans_eq ?_
  simp [w,mul_div_cancel₀ _ p.ne']

theorem inner (j : ℕ) : t.C j ⊆ t.W j := by
  rintro x ⟨s,hs,dx⟩
  exact ⟨s,hs,dx.trans (half_le_self (t.width j).le)⟩

theorem start : view (EndpointRelation.start q) ∈ t.C t.m := by
  exact ⟨0,⟨le_rfl,by simp⟩,by rw [t.initial,dist_self]; exact (half_pos (t.width _)).le⟩

theorem nest (j : ℕ) : t.W (j+1) ⊆ t.W j := by
  rintro x ⟨s,⟨lo,hi⟩,dx⟩
  rw [pow_succ] at hi
  exact ⟨s,⟨lo,by linarith [show (0:ℝ) < 2^j by positivity]⟩,dx.trans (t.anti (by omega))⟩

theorem compose (j) (x) : t.A (j+1) x = t.A j (t.A j x) := by
  simp only [A,pow_succ,mul_two,Function.iterate_add_apply]

private theorem factor {j i : ℕ} (hj : j ≤ t.m) (hi : i ≤ 2^j) : t.K^i ≤ t.L :=
  pow_le_pow_right₀ t.one (hi.trans (Nat.pow_le_pow_right (by decide) hj))

private theorem follow {j : ℕ} (hj : j ≤ t.m) {s : ℝ} (hs : s ∈ Icc (0:ℝ) (2^t.m - 2^j))
    {x} (dx : dist x (t.z s) ≤ t.w j) (i : ℕ) (hi : i ≤ 2^j) :
    let y := (physicalStep q t.m)^[i] x
    dist y (t.z (s+i)) ≤ t.K^i * t.w j ∧ y ∈ tube t.z (2^t.m) t.d := by
  have time (k : ℕ) (hk : k ≤ 2^j) : s+k ∈ Icc (0:ℝ) (2^t.m) := by
    have e : (k:ℝ) ≤ 2^j := by exact_mod_cast hk
    exact ⟨add_nonneg hs.1 (by positivity),by linarith [hs.2]⟩
  induction i with
  | zero =>
    have e := t.fits j
    have d := dx.trans ((le_mul_of_one_le_left (t.width j).le t.large).trans e)
    exact ⟨by simpa using dx, s+↑(0:ℕ),time _ hi,by simpa using d⟩
  | succ i ih =>
    obtain ⟨d,inside⟩ := ih (by omega)
    have st := time i (by omega)
    have en := time _ hi
    have on : t.z (s+i) ∈ tube t.z (2^t.m) t.d := ⟨_,st,by simpa using t.pos.le⟩
    have eq := t.advance _ st.1 (by push_cast at en; linarith [en.2])
    have est := (t.lip _ inside _ on).trans
      (mul_le_mul_of_nonneg_left d (zero_le_one.trans t.one))
    rw [eq,← mul_assoc,← pow_succ',add_assoc,← Nat.cast_succ] at est
    rw [Function.iterate_succ_apply']
    exact ⟨est,_,en,est.trans ((mul_le_mul_of_nonneg_right (t.factor hj hi)
      (t.width j).le).trans (t.fits j))⟩

theorem gain {j : ℕ} (hj : j ≤ t.m) {x y} (hx : x ∈ t.W j) (hy : y ∈ t.W j) :
    dist (t.A j x) (t.A j y) ≤ t.L * dist x y := by
  obtain ⟨s,hs,dx⟩ := hx
  obtain ⟨r,hr,dy⟩ := hy
  have aux (i : ℕ) (hi : i ≤ 2^j) :
      dist ((physicalStep q t.m)^[i] x) ((physicalStep q t.m)^[i] y) ≤ t.K^i * dist x y := by
    induction i with
    | zero => simp
    | succ i ih =>
      have lt : i ≤ 2^j := by omega
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ',mul_assoc]
      exact (t.lip _ (t.follow hj hs dx i lt).2 _ (t.follow hj hr dy i lt).2).trans
        (mul_le_mul_of_nonneg_left (ih lt) (zero_le_one.trans t.one))
  exact (aux _ le_rfl).trans (mul_le_mul_of_nonneg_right (t.factor hj le_rfl) dist_nonneg)

theorem roomW {j} (hj : j ≤ t.m) {x} (hx : x ∈ t.W j) :
    PredictionTarget.Regular (inflate x) ∧ ‖inflate x‖+1 ≤ (t.R:ℝ) := by
  obtain ⟨s,hs,dx⟩ := hx
  exact t.room x (t.follow hj hs dx 0 (Nat.zero_le _)).2

private theorem bound {x : State} (hx : x ∈ tube t.z (2^t.m) t.d) : ‖x‖ ≤ (t.R:ℝ) := by
  have r := (t.room x hx).2
  apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans t.small.1)).mpr
  intro i
  rw [← view_inflate x]
  exact (norm_le_pi_norm (inflate x) (.inl i)).trans (by linarith)

theorem bounded {j} (hj : j ≤ t.m) {x} (hx : x ∈ t.W j) :
    ‖x‖ ≤ (t.R:ℝ) ∧ ‖t.A j x‖ ≤ (t.R:ℝ) := by
  obtain ⟨s,hs,dx⟩ := hx
  exact ⟨t.bound (t.follow hj hs dx 0 (Nat.zero_le _)).2,
    t.bound (t.follow hj hs dx _ le_rfl).2⟩

theorem middle {j : ℕ} (hj : j < t.m) {x} (hx : x ∈ t.W (j+1)) :
    t.A j x ∈ tube t.z (2^t.m - 2^j) (t.w j / 8) := by
  obtain ⟨s,hs,dx⟩ := hx
  have est := (t.follow hj hs dx (2^j) (Nat.pow_le_pow_right (by decide) (by omega))).1
  have le := (mul_le_mul_of_nonneg_right (t.factor hj.le (le_refl (2^j)))
    (t.width (j+1)).le).trans_eq (t.shrink j)
  rw [Nat.cast_pow,Nat.cast_ofNat] at est
  have high := hs.2
  rw [pow_succ] at high
  exact ⟨_,⟨add_nonneg hs.1 (by positivity),by linarith⟩,est.trans le⟩

theorem outer {j : ℕ} (hj : j < t.m) {r : ℝ} (hr : r ≤ t.w j / 16)
    {y} (hy : y ∈ t.C (j+1) ∪ {z | ∃ x ∈ t.C (j+1), dist z (t.A j x) ≤ 3*r})
    {z} (dz : dist z y ≤ t.w j / 16) : z ∈ t.C j := by
  rcases hy with ⟨s,⟨lo,hi⟩,dy⟩ | ⟨x,hx,dy⟩
  · have le := (le_mul_of_one_le_left (t.width (j+1)).le t.large).trans_eq (t.shrink j)
    rw [pow_succ] at hi
    exact ⟨s,⟨lo,by linarith [show (0:ℝ) < 2^j by positivity]⟩,
      by linarith [dist_triangle z y (t.z s),t.width j]⟩
  · obtain ⟨s,hs,e⟩ := t.middle hj (t.inner _ hx)
    refine ⟨s,hs,?_⟩
    linarith [dist_triangle z y (t.z s),dist_triangle y (t.A j x) (t.z s),t.width j]

end ThreeBody.EndpointDiscovery.Track

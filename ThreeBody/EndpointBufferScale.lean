module

public import ThreeBody.EndpointBufferSplit
import ThreeBody.EndpointSignInput
import ThreeBody.EndpointTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-121. Uniform bit cost of a simultaneous metric buffer, even
when the original record has equality in both room and safety. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Buffer
open BlockArc BlockCheck BlockLearn EndpointDomain
open BlockLearn.Binary (query)

variable {q : Query} {d : Data} {r l s m t : ℕ} {x y : Z}

def reserve (s r l k : ℕ) := s+2+(r+6)*(2^l-k)
def tol (s r l k : ℕ) := ulp (reserve s r l k)

theorem next {k : ℕ} (hk : k < 2^l) :
    tol s r l (k+1) = 64 * (2:ℝ)^r * tol s r l k := by
  have eq : reserve s r l k = reserve s r l (k+1) + (r+6) := by
    unfold reserve
    rw [show 2^l-k = (2^l-(k+1))+1 by omega,mul_add,mul_one,← add_assoc]
  unfold tol ulp
  rw [eq,pow_add,pow_add]
  field_simp
  ring

theorem tol_small (s r l k : ℕ) : tol s r l k ≤ 1/4 := by
  apply (ulp_anti (show 2 ≤ reserve s r l k by unfold reserve; omega)).trans
  norm_num [ulp]

theorem advance (safe : Cell.Safe q.m (q.T/2^m) (2^r))
    {a b : Z} {R : ℝ} (arc : Cell.Arc q.m (q.T/2^m) R a b)
    (size : R + 2 ≤ 2^r) {e : ℝ} (small : e ≤ 1/4) (le : ulp t ≤ e)
    (dx : dist x a ≤ 3*e) (test : cell q m r t x y) :
    dist y b + e ≤ 64 * (2:ℝ)^r * e := by
  have ha : ‖a‖ ≤ R := by
    obtain ⟨z,rfl,_,h⟩ := arc
    exact (h 0 ⟨le_rfl,zero_le_one⟩).1
  have big : R ≤ 2^r := by linarith
  have hx : ‖x‖ ≤ 2^r := by linarith [size_dist x a]
  have arc' : Cell.Arc q.m (q.T/2^m) (2^r) a b := by
    obtain ⟨z,init,fin,h⟩ := arc
    exact ⟨z,init,fin,fun u hu => ⟨(h u hu).1.trans big,(h u hu).2⟩⟩
  have ep := (ulp_pos t).trans_le le
  have ge := le_mul_of_one_le_left ep.le safe.1
  have tail := mul_le_mul_of_nonneg_left le (show (0:ℝ) ≤ 2^r by positivity)
  rw [← le_sub_iff_add_le]
  apply (dist_pi_le_iff (by linarith : (0:ℝ) ≤ 64*2^r*e-e)).mpr
  intro i
  have diff := EndpointSquare.jet_gain safe hx (ha.trans big) i (t+1)
  rw [← dist_eq_norm] at diff
  have gain := mul_le_mul_of_nonneg_left dx (show (0:ℝ) ≤ 10*2^r by positivity)
  rw [Real.dist_eq]
  exact (abs_le.mpr (by
    constructor <;> linarith only [abs_le.mp (test i),abs_le.mp diff,
      abs_le.mp (safe.quarter arc' i t),gain,ge,tail,ep]))

theorem split_joint (ok : Pass q d) (cost : Storage.recordWire.len d ≤ s)
    (hl : 0 < l) (big : (d.R:ℝ) + 3 ≤ 2^r)
    (safe : Cell.Safe q.m (q.T/2^(top d+l)) (2^r)) :
    ∃ A B, Joint q d.answer (top d+l) r (reserve s r l 0)
      (ulp (reserve s r l 0 + (top d+l) + 2)) A B := by
  let m := top d+l
  let t := reserve s r l 0
  let b := tol s r l
  let w := fun j => ulp (t+j)
  let e := ulp (t+m+2)
  have pos : ∀ j, 0 ≤ w j := fun _ => (ulp_pos _).le
  have ep : 0 ≤ e := (ulp_pos _).le
  have floor : e ≤ w m := ulp_anti (by omega)
  have cheap : ∀ j, w j ≤ 1/4 :=
    fun j => (ulp_anti (Nat.le_add_right t j)).trans (tol_small s r l 0)
  have decay (j) (hj : j ≤ m) : w (j+1) + 2*e ≤ w j := by
    have a : e ≤ ulp (t+j+2) := ulp_anti (by omega)
    have eq : w (j+1) + 2*ulp (t+j+2) = w j := by
      simp only [w,ulp,pow_add]
      field_simp
      ring
    linarith
  have endpt : b (2^l) ≤ noise d := by
    apply le_trans _ (noise_floor ok cost)
    apply ulp_anti
    unfold reserve
    omega
  have chain := splice ok (show 0 ≤ b 0 from (ulp_pos _).le) endpt
  have head (u) (hu : starts q d l b 0 u) :
      ∃ f, Track q d l f ∧ ∃ k < 2^l, dist u (f k) ≤ b k := by
    rw [starts,ite_eq_left hl] at hu
    simpa using hu.2
  have run (u x y) (dx : dist x u ≤ w 0 + e) (test : cell q m r t x y)
      (f) (hf : Track q d l f) (k) (hk : k < 2^l) (du : dist u (f k) ≤ b k) :
      dist y (f (k+1)) + w 0 ≤ b (k+1) := by
    have le : ulp t ≤ b k := by
      apply ulp_anti
      unfold t reserve
      gcongr
      omega
    have first : w 0 = ulp t := rfl
    have near : dist x (f k) ≤ 3 * b k := by
      have em : e ≤ ulp t := ulp_anti (by omega)
      linarith [dist_triangle x u (f k)]
    exact (add_le_add_right (first.le.trans le) _).trans
      ((advance safe (hf.arc k hk) (by linarith) (tol_small s r l k) le near test).trans_eq
        (next hk).symm)
  refine ⟨_,_,thicken chain safe ?_ w e pos ep
    (fun j => by linarith [cheap j,cheap m]) decay floor ?_ ?_⟩
  · intro x hx
    obtain ⟨f,hf,k,hk,a⟩ := head x hx
    have tiny : b k ≤ 1/4 := tol_small ..
    linarith [size_dist x (f k),hf.size k hk.le]
  · intro x y u v _ dx test vv dy
    rw [stops,ite_eq_left hl]
    refine ⟨vv,?_⟩
    intro f hf k hk du
    rw [pow_zero] at hk ⊢
    linarith [run u x y dx test f hf k hk du,dist_triangle v y (f (k+1)),dist_comm v y]
  · intro x y u hu dx test
    obtain ⟨f,hf,k,hk,a⟩ := head u hu
    have tiny : b (k+1) ≤ 1/4 := tol_small ..
    linarith [run u x y dx test f hf k hk a,size_dist y (f (k+1)),hf.size (k+1) hk]

theorem dyadic (ok : Pass q d) (size : (d.R:ℝ) ≤ 2^s) :
    ∃ r ≤ s+2, (d.R:ℝ)+3 ≤ 2^r ∧ Cell.Safe q.m (q.T/2^(top d+15)) (2^r) := by
  classical
  have ex : ∃ r : ℕ, 4*(d.R:ℝ) ≤ 2^r := ⟨s+2,by rw [pow_add]; linarith⟩
  let r := Nat.find ex
  have ge : 4*(d.R:ℝ) ≤ 2^r := Nat.find_spec ex
  have lo := ok.small.1
  have lt : (2:ℝ)^r ≤ 8*(d.R:ℝ) := by
    have h : r ≠ 0 := by intro a; rw [a,pow_zero] at ge; linarith
    have less : ¬ 4*(d.R:ℝ) ≤ 2^(r-1) := Nat.find_min ex (show r-1 < r by omega)
    rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h),pow_succ]
    linarith
  refine ⟨r,Nat.find_min' ex (by rw [pow_add]; linarith),by linarith,
    one_le_pow₀ (by norm_num),?_⟩
  have nn : 0 ≤ Cell.scale q.m := Finset.sum_nonneg fun _ _ => Chart.mass_nonneg _
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) lt 5)
    (show 0 ≤ 5*(|(step q d:ℝ)| * Cell.scale q.m) by positivity)
  rw [pow_add,div_mul_eq_div_div,← show step q d = q.T / 2^top d from rfl,
    Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^15)]
  norm_num
  linarith only [a,ok.small.2]

/-- All hidden rule families except for the polynomial value gap.
The radius, order and negative logarithm of the metric buffer have
one common linear bound in the query and shortest record lengths. -/
theorem shortest_joint (ok : Pass q d) :
    let L := query.len q + shortest q
    ∃ m ≤ L+15, ∃ r ≤ L+2, ∃ t ≤ 32769*L+262146, ∃ z : Answer,
      (∀ i, Bits L (z i)) ∧ ∃ A B, Joint q z m r t (ulp (t+m+2)) A B := by
  intro L
  obtain ⟨c,hc,len⟩ := (shortest_spec ok).1
  have le : Storage.recordWire.len c ≤ L := by unfold L; omega
  have a : Signs.Record q c L := Signs.record_input (by
    rw [Request.checkWire,Binary.Wire.pair_len,len])
  have hr : (c.R:ℝ) ≤ 2^L := by exact_mod_cast (le_abs_self c.R).trans a.radius.mag
  obtain ⟨r,small,big,safe⟩ := dyadic hc hr
  refine ⟨_,Nat.add_le_add_right a.depth _,r,small,_,?_,c.answer,a.answer,
    split_joint hc le (by decide : 0 < 15) big safe⟩
  unfold reserve
  norm_num
  omega

end ThreeBody.EndpointDiscovery.Buffer

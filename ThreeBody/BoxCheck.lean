module

public import ThreeBody.BoxResidual
public import ThreeBody.PredictionLaunch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-67. One finite certificate for a real spatial launch cell and
both signed horizons. The checker is independent of the constructor. -/
@[expose] public section
namespace ThreeBody.BoxCheck
open BlockArc BlockTrain PredictionTarget Set

structure Cell where
  μ : ℚ
  corner : Launch
  B : ℕ
  p : ℕ

variable {n : ℕ} (q : Cell)

def axis (j : Fin 12) : Family n := [(Pi.single j 1,Poly.const 1)]
def relativeCoord (b i : Fin 2) (k : Body) : Family n :=
  let j := index ((b,i),k)
  num (q.corner j) ++ scale (1/2^q.B) (axis j)
def place (b : Fin 2) (j k : Body) : Family n :=
  let u := relativeCoord (n := n) q b 0 k
  let v := relativeCoord (n := n) q b 1 k
  let a := scale (-q.μ/(1+2*q.μ)) (u ++ v)
  ![a,u ++ a,v ++ a] j
def gap (i j : Body) : Family n :=
  three fun k => let d := diff (place q 0 j k) (place q 0 i k); times d d
def lower (p : Family n) :=
  let a := initial p 0
  a - cost (diff p (num a))

structure Certificate where
  n : ℕ
  d : ℕ
  data : Bool → Data n
  r : ℚ
  δ : ℚ
  M : ℚ
  ε : ℚ
  defect : ℚ
  floor : ℚ

def direction (rev : Bool) : ℚ := if rev then -1 else 1
variable (c : Certificate)

def start (rev : Bool) : Prop :=
  (∀ l, cost (diff (physical (place q 0) (place q 1) l)
    (lines ((c.data rev).Y (.inl l)))) ≤ c.δ) ∧
  (∀ e, let w := lines ((c.data rev).Y (.inr e))
    0 ≤ lower w ∧
    cost (diff (times (gap q (left e) (right e)) (times w w)) (num 1)) ≤ c.floor*c.δ)

instance (rev : Bool) : Decidable (start q c rev) := by unfold start; infer_instance

def acceptsAt (H : ℚ) : Prop :=
  0 < q.μ ∧ 0 < c.floor ∧
  (∀ i j, i ≠ j → c.floor^2 ≤ lower (gap (n := c.n) q i j)) ∧
  H * 2^c.d ≤ (2:ℚ)^c.n ∧
  0 < c.r ∧ c.r ≤ 1/(10*2^q.p) ∧
  0 ≤ c.δ ∧ 0 ≤ c.M ∧ 0 ≤ c.ε ∧ 0 ≤ c.defect ∧
  2*(c.M*c.δ + H*(c.ε*c.r+c.M*c.defect)) < c.r ∧
  ∀ rev, start q c rev ∧ (c.data rev).passes (masses q.μ) (direction rev)
    (2^c.d) c.r c.M c.ε c.defect

instance (H : ℚ) : Decidable (acceptsAt q c H) := by unfold acceptsAt; infer_instance
def checkAt (H : ℚ) := decide (acceptsAt q c H)
abbrev accepts := acceptsAt q c (horizon q.B)
def check := checkAt q c (horizon q.B)

def atAddress (z : Launch) (s : ℚ) (p : Lines n) : ℚ :=
  let j := min ⌊s⌋₊ (2^n-1)
  (p.map fun t => (∏ i, z i ^ t.1 i) *
    Poly.atPoint (BlockColumns.line t.2) (word n 0 j 0) 0 (s-j)).sum

def readout (z : Launch) (T : ℚ) (l : Physical) : ℚ :=
  atAddress z (|T| * 2^c.d) ((c.data (decide (T < 0))).Y (.inl l))

noncomputable section
def launchAt (z : Param) : Space := fun j => q.corner j + (1:ℝ)/2^q.B * z j
def input (z : Param) : Spatial.Input :=
  ⟨fun i => masses q.μ i,absolute q.μ (flatten.symm (launchAt q z) 0),
    absolute q.μ (flatten.symm (launchAt q z) 1)⟩
def answer (z : Param) (T : ℝ) (l : Physical) :=
  (c.data (decide (T < 0))).state z (2^c.d) |T| (.inl l)

theorem readout_eq (z : Launch) (T : ℚ) (l : Physical) :
    (readout c z T l : ℝ) = answer c (embed z) T l := by
  have eq : ⌊|(T:ℝ)| * (2:ℝ)^c.d⌋₊ = ⌊|T| * (2:ℚ)^c.d⌋₊ := by
    apply (Nat.floor_eq_iff (by positivity : 0 ≤ |(T:ℝ)| * (2:ℝ)^c.d)).mpr
    exact_mod_cast (Nat.floor_eq_iff (by positivity : 0 ≤ |T| * (2:ℚ)^c.d)).mp rfl
  simp only [readout,atAddress,answer,Data.state,BlockMesh.glue,BlockMesh.frac,BlockMesh.idx,
    Data.y,eq,Rat.cast_lt_zero]
  induction (c.data (decide (T < 0))).Y (.inl l) with
  | nil => simp [lines,value]
  | cons a p ih =>
    simp only [lines,List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_mul,Rat.cast_prod,
      Rat.cast_pow,Poly.atPoint_eq,Rat.cast_sub,Rat.cast_abs,Rat.cast_ofNat,
      Rat.cast_natCast,Rat.cast_zero,value] at *
    rw [ih]
    rfl

def atZero (z : Param) (p : Family n) := value z (word n 0 0 0) 0 0 0 p

theorem lower_bound {z : Param} (hz : ‖z‖ ≤ 1) (p : Family n) :
    (lower p:ℝ) ≤ atZero z p := by
  have h := start_bound z (diff p (num (initial p 0))) hz
  rw [value_diff,value_num] at h
  simp only [lower,atZero,Rat.cast_sub]
  linarith [(abs_le.mp h).1]

theorem axis_eq (z : Param) (j : Fin 12) : atZero z (axis (n := n) j) = z j := by
  simp only [atZero,axis,value,Poly.val_const,Rat.cast_one,mul_one,add_zero,weight]
  rw [Finset.prod_eq_single j]
  · simp
  · intro k _ h
    simp [Pi.single_eq_of_ne h]
  · simp

theorem place_eq (z : Param) (b : Fin 2) (i k : Body) :
    atZero z (place (n := n) q b i k) = absolute q.μ (flatten.symm (launchAt q z) b) i k := by
  have h (j) := axis_eq (n := n) z j
  unfold atZero at *
  fin_cases i <;>
    simp [place,relativeCoord,h,absolute,flatten,launchAt,div_eq_mul_inv,add_assoc,mul_assoc,mul_left_comm,
      mul_comm]

theorem gap_eq (z : Param) (i j : Body) :
    atZero z (gap (n := n) q i j) = separation ((input q z).p i) ((input q z).p j) ^ 2 := by
  have h := place_eq (n := n) q z
  unfold atZero at *
  rw [gap,value_three,separation,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [value_times,value_diff,h,input,sq]

theorem reciprocal_bound {s w b δ : ℝ} (hb : 0 < b) (hs : b ≤ s) (hw : 0 ≤ w)
    (h : |s^2*(w*w)-1| ≤ b*δ) : |s⁻¹ - w| ≤ δ := by
  have hp := hb.trans_le hs
  have key : (s⁻¹-w)*(s*(1+s*w)) = -(s^2*(w*w)-1) := by field_simp; ring
  have le : b ≤ s*(1+s*w) :=
    hs.trans (le_mul_of_one_le_right hp.le (le_add_of_nonneg_right (by positivity)))
  apply le_of_mul_le_mul_left _ hb
  apply (mul_le_mul_of_nonneg_right le (abs_nonneg (s⁻¹-w))).trans
  rwa [mul_comm,← abs_of_pos (hb.trans_le le),← abs_mul,key,abs_neg]

variable {q c} {z : Param}
theorem launch_bound_at {H : ℚ} (ok : acceptsAt q c H) (hz : ‖z‖ ≤ 1) (rev : Bool) :
    (∀ i j, i ≠ j → 0 < separation ((input q z).p i) ((input q z).p j)) ∧
    ‖graph (input q z).p (input q z).v - (c.data rev).state z (2^c.d) 0‖ ≤ (c.δ:ℝ) := by
  obtain ⟨_,positive,gaps,_,_,_,nn,_,_,_,_,tests⟩ := ok
  have hp : 0 < (c.floor:ℝ) := by exact_mod_cast positive
  have safe (i j : Body) (ij : i ≠ j) :
      (c.floor:ℝ) ≤ separation ((input q z).p i) ((input q z).p j) := by
    apply le_of_sq_le_sq _ (show 0 ≤ separation _ _ from Real.sqrt_nonneg _)
    rw [← gap_eq (n := c.n)]
    exact le_trans (by exact_mod_cast gaps i j ij) (lower_bound hz _)
  refine ⟨fun i j ij => hp.trans_le (safe i j ij),
    (pi_norm_le_iff_of_nonneg (by exact_mod_cast nn)).mpr fun l => ?_⟩
  have state (l) : (c.data rev).state z (2^c.d) 0 l =
      atZero z (lines ((c.data rev).Y l)) := by
    simp [Data.state,BlockMesh.glue,BlockMesh.idx,BlockMesh.frac,Data.y,atZero]
  rw [Real.norm_eq_abs,Pi.sub_apply,state]
  rcases l with l|e
  · have h := (start_bound z _ hz).trans (Rat.cast_le.mpr ((tests rev).1.1 l))
    rw [value_diff] at h
    have ph : atZero z (physical (place (n := c.n) q 0) (place q 1) l) =
        graph (input q z).p (input q z).v (.inl l) := by
      rcases l with ⟨i,k⟩|⟨i,k⟩ <;> apply place_eq
    rw [← ph]
    exact h
  · obtain ⟨lo,err⟩ := (tests rev).1.2 e
    have h := (start_bound z _ hz).trans (Rat.cast_le.mpr err)
    rw [value_diff,value_times,value_times,value_num,Rat.cast_one,Rat.cast_mul] at h
    have ne : left e ≠ right e := by fin_cases e <;> decide
    rw [graph]
    apply reciprocal_bound hp (safe _ _ ne) ((Rat.cast_nonneg.mpr lo).trans (lower_bound hz _))
    rw [← gap_eq (n := c.n)]
    exact h

theorem launch_bound (ok : accepts q c) (hz : ‖z‖ ≤ 1) (rev : Bool) :
    (∀ i j, i ≠ j → 0 < separation ((input q z).p i) ((input q z).p j)) ∧
    ‖graph (input q z).p (input q z).v - (c.data rev).state z (2^c.d) 0‖ ≤ (c.δ:ℝ) :=
  launch_bound_at ok hz rev

theorem approximate_at {H : ℚ} (ok : checkAt q c H = true) (hz : ‖z‖ ≤ 1)
    (T : ℝ) (date : |T| ≤ H)
    {out : Physical → ℝ} (close : ∀ i, |answer c z T i - out i| ≤ 1/(10*2^q.p)) :
    Correct (input q z) T q.p out := by
  have all : acceptsAt q c H := of_decide_eq_true ok
  let rev := decide (T < 0)
  obtain ⟨apart,init⟩ := launch_bound_at all hz rev
  obtain ⟨pos,_,_,len,hr,rad,_,hm,he,hb,test,tests⟩ := all
  have dir : sign rev = (direction rev:ℝ) := by simp [sign,direction,apply_ite Rat.cast]
  have res := (c.data rev).residual (input := input q z) (H := H)
    (tests rev).2 hz rfl dir (by positivity) (by exact_mod_cast len)
    (by exact_mod_cast hr) (by exact_mod_cast hm) (by exact_mod_cast he)
    (by exact_mod_cast hb) (by simpa using init) (by exact_mod_cast test)
  have tol : (c.r:ℝ) ≤ 1/(10*2^q.p) := by simpa using Rat.cast_le (K := ℝ) |>.mpr rad
  refine BlockArc.sound ?_ apart date res tol ?_
  · intro i
    fin_cases i <;> simp [input,masses,pos]
  · intro i
    simpa only [answer,rev,Rat.cast_pow,Rat.cast_ofNat] using close i

theorem approximate (ok : check q c = true) (hz : ‖z‖ ≤ 1) (T : ℝ) (date : |T| ≤ horizon q.B)
    {out : Physical → ℝ} (close : ∀ i, |answer c z T i - out i| ≤ 1/(10*2^q.p)) :
    Correct (input q z) T q.p out :=
  approximate_at (H := horizon q.B) ok hz T date close

theorem sound (ok : check q c = true) (hz : ‖z‖ ≤ 1) (T : ℝ) (date : |T| ≤ horizon q.B) :
    Correct (input q z) T q.p (answer c z T) :=
  approximate ok hz T date fun _ => by rw [sub_self,abs_zero]; positivity

open Spatial Spatial.Clip in
theorem interval_at {D : ℚ} (hd : 0 < D) (ok : checkAt q c D = true) (hz : ‖z‖ ≤ 1) :
    let a := input q z
    let H : ℝ := D
    ∃ x v, Solves a.m (Icc (-H) H) x v ∧ x 0 = a.p ∧ v 0 = a.v ∧
      ∀ t ∈ Icc (-H) H, distance (x t) (v t) (answer c z t) ≤ 1/2^q.p := by
  intro a H
  have hp : 0 < H := by unfold H; exact_mod_cast hd
  have exactOut (t : ℝ) (ht : |t| ≤ H) : Correct a t q.p (answer c z t) :=
    approximate_at ok hz t ht fun _ => by rw [sub_self,abs_zero]; positivity
  have mem (t : ℝ) (ht : |t| ≤ H) : t ∈ domain a := by
    obtain ⟨x,v,arc,_⟩ := exactOut t ht
    exact ⟨x,v,arc⟩
  have sub : Icc (-H) H ⊆ domain a :=
    (Clip.interval a).out (mem (-H) (by rw [abs_neg,abs_of_pos hp])) (mem H (abs_of_pos hp).le)
  obtain ⟨x,v,s,hx,hv⟩ := Clip.maximal (mem 0 (by simpa using hp.le))
  refine ⟨x,v,⟨s.positive,fun t h => s.apart t (sub h),fun t h => s.velocity t (sub h),
    fun t h => s.gravity t (sub h)⟩,hx,hv,?_⟩
  intro t ht
  obtain ⟨_,_,_,uniq,err⟩ := exactOut t (abs_le.mpr ht)
  obtain ⟨ex,ev⟩ := uniq _ _ (restrict_motion s hx hv (prefix_mem (sub ht))) _ right_mem_uIcc
  rwa [ex,ev] at err

theorem interval (ok : check q c = true) (hz : ‖z‖ ≤ 1) :
    let a := input q z
    let H : ℝ := horizon q.B
    ∃ x v, Solves a.m (Icc (-H) H) x v ∧ x 0 = a.p ∧ v 0 = a.v ∧
      ∀ t ∈ Icc (-H) H, distance (x t) (v t) (answer c z t) ≤ 1/2^q.p :=
  interval_at (D := horizon q.B) (by unfold horizon; positivity) ok hz

end
end ThreeBody.BoxCheck

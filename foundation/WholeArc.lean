module

public import Bridge
public import Envelope
public import ThreeBody.SpaceNewtonTightSeparated
public import ThreeBody.SpaceNewtonPanel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single signed physical-time polynomial, with no intermediate
state boxes. Reuse the pinned Newton force bounds and exact defects. -/
@[expose] public section
namespace ThreeBody.Foundation.WholeArc
open Set ThreeBody.Release ThreeBody.Space ThreeBody.Space.Newton ThreeBody.Space.Newton.Tight

section Real
noncomputable section

variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {F p v a : ℝ → Triple3}
  {h δ d e g u : ℝ} {n : ℕ}

structure Tube (M : Masses) (Q V : Triple3) (p v a : ℝ → Triple3)
    (h δ d e g : ℝ) (n : ℕ) : Prop where
  span : h ≠ 0
  base : 0 < δ
  ab : 0 < d
  bc : 0 < e
  ac : 0 < g
  order : 4*(h^2 * Tight.growth M d e g + 1) ≤ (n+2:ℝ)*(n+1)
  pos : ‖Q - p 0‖ < δ
  vel : ‖h • V - v 0‖ ≤ δ * (n+2)
  first : ∀ x, HasDerivAt p (v x) x
  second : ∀ x, HasDerivAt v (a x) x
  margin : ∀ x ∈ Icc (0:ℝ) 1, Separated (p x)
    (d+2*(δ*2^(n+2))) (e+2*(δ*2^(n+2))) (g+2*(δ*2^(n+2)))
  residual : ∀ x ∈ Icc (0:ℝ) 1, ‖h^2 • M.accel (p x) - a x‖ ≤ δ

private theorem ordinary {P : Triple3} (hd : 0 < d) (he : 0 < e) (hg : 0 < g)
    (s : Separated P d e g) : Sundman.ordinary P := by
  rw [ordinary_edges,← norm_pos_iff,← norm_pos_iff,← norm_pos_iff,norm_sub_rev P.1]
  exact ⟨hd.trans_le s.ab,he.trans_le s.bc,hg.trans_le s.ac⟩

namespace Tube
variable (r : Tube M Q V p v a h δ d e g n)
include r

theorem floors : Separated Q d e g :=
  (r.margin 0 (left_mem_Icc.mpr zero_le_one)).transfer
    (r.pos.le.trans (le_mul_of_one_le_right r.base.le (one_le_pow₀ (by norm_num))))

theorem launch : Sundman.ordinary Q := ordinary r.ab r.bc r.ac r.floors

/-- Even a perfect local check of the residual cannot avoid this budget
while retaining the global comparison. No trial basis is assumed. -/
theorem budget {bits : ℕ} (width : 2 * (δ * 2^(n+2)) ≤ 1 / 2^bits) :
    4 * (h^2 * Tight.growth M ‖(gaps Q).1‖ ‖(gaps Q).2.1‖ ‖(gaps Q).2.2‖ + 1)
      ≤ (n+2:ℝ)*(n+1) ∧ δ ≤ 1 / 2^(bits+n+3) := by
  constructor
  · apply le_trans _ r.order
    have := M.grav
    have := M.h₁
    have := M.h₂
    have := M.h₃
    have := r.ab
    have := r.bc
    have := r.ac
    obtain ⟨ha,hb,hc⟩ := r.floors
    unfold Tight.growth gaps
    gcongr
  · rw [le_div_iff₀ (by positivity)] at width ⊢
    rw [pow_add,pow_add]
    rw [pow_add] at width
    linarith only [width]

theorem enclose (H : MaximalFlight M Q V D F) (hu : u ∈ Icc (0:ℝ) 1) :
    h*u ∈ D ∧ Sundman.ordinary (F (h*u)) ∧
    ‖F (h*u) - p u‖ < δ * 2^(n+2) ∧
    ‖deriv F (h*u) - h⁻¹ • v u‖ ≤ δ * (n+2) * 2^(n+1) / |h| := by
  let Y := filled M Q V D F
  let f := fun x => Y (h*x) - p x
  let w := fun x => h • deriv Y (h*x) - v x
  let b := fun x => h^2 • M.accel (Y (h*x)) - a x
  have hd := r.base
  have dY : Newton.Dynamics M Y := Newton.dynamics H
  have cp : Continuous p := continuous_iff_continuousAt.mpr fun t => (r.first t).continuousAt
  have cf : Continuous f := (dY.cont.comp (continuous_const.mul continuous_id)).sub cp
  have init : F =ᶠ[nhds 0] Y := inside H H.flight.origin
  have start : ‖f 0‖ < δ := by simpa only [f,mul_zero,← init.eq_of_nhds,H.position] using r.pos
  have speed : ‖w 0‖ ≤ δ*(n+2) := by
    simpa only [w,mul_zero,← init.deriv_eq,H.velocity.deriv] using r.vel
  have hc : 0 ≤ h^2 * Tight.growth M d e g := by
    have := M.grav
    have := M.h₂
    have := M.h₃
    have := r.ab
    have := r.ac
    unfold Tight.growth
    exact mul_nonneg (sq_nonneg _) (le_max_of_le_left (by positivity))
  have margin (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hfx : ‖f x‖ ≤ δ*2^(n+2)) :=
    (r.margin x hx).transfer (Q:=Y (h*x)) hfx
  have bounds : ‖f u‖ < δ*2^(n+2) ∧ ‖w u‖ ≤ δ*(n+2)*2^(n+1) := by
    refine Envelope.compare (a:=b) hd.le hc r.order cf start speed ?_ hu
    intro x hx he
    have sep := margin x hx he
    obtain ⟨dy,ddy⟩ := dY.laws _ (ordinary r.ab r.bc r.ac sep)
    have dt : HasDerivAt (fun x => h*x) h x := by
      simpa using (hasDerivAt_id' x).const_mul h
    refine ⟨(dy.scomp x dt).sub (r.first x),?_,?_⟩
    · have dv := ((ddy.scomp x dt).const_smul h).sub (r.second x)
      rw [smul_smul,←sq] at dv
      exact dv
    · have lip := accel_response M r.ab r.bc r.ac sep ((r.margin x hx).relax (by positivity))
      apply (norm_sub_le_norm_sub_add_norm_sub _ (h^2 • M.accel (p x)) _).trans
      rw [← smul_sub,norm_smul,Real.norm_of_nonneg (sq_nonneg _),add_comm,
        mul_assoc (h^2)]
      exact add_le_add (r.residual x hx) (mul_le_mul_of_nonneg_left lip (sq_nonneg _))
  have ord := ordinary r.ab r.bc r.ac (margin u hu bounds.1.le)
  have mem := inside_of_apart ord
  have eq : F =ᶠ[nhds (h*u)] Y := inside H mem
  rw [eq.eq_of_nhds,eq.deriv_eq]
  refine ⟨mem,ord,bounds.1,?_⟩
  rw [le_div_iff₀ (abs_pos.mpr r.span),mul_comm,← Real.norm_eq_abs,← norm_smul,
    smul_sub,smul_inv_smul₀ r.span]
  exact bounds.2

theorem solves (H : MaximalFlight M Q V D F) :
    Solves (weights M) (uIcc 0 h) (fun t => unpack (F t)) (fun t => unpack (deriv F t)) := by
  apply (solves_iff M _ _ _).mpr
  simp only [pack_unpack]
  intro t ht
  have unit : t/h ∈ Icc (0:ℝ) 1 := by
    rcases lt_or_gt_of_ne r.span with hneg|hpos
    · rw [uIcc_of_ge hneg.le] at ht
      exact ⟨div_nonneg_of_nonpos ht.2 hneg.le,(div_le_iff_of_neg hneg).mpr (by simpa using ht.1)⟩
    rw [uIcc_of_le hpos.le] at ht
    exact ⟨div_nonneg ht.1 hpos.le,(div_le_one hpos).mpr ht.2⟩
  obtain ⟨mem,ord,_⟩ := r.enclose H unit
  rw [mul_div_cancel₀ _ r.span] at mem ord
  obtain ⟨_,dy,ddy⟩ := (H.flight.laws t mem).regular ord
  exact ⟨ord,dy.hasDerivAt,ddy⟩

end Tube
end
end Real

structure Request where
  law : Law
  q : Search.Positions
  v : Search.Positions
  h : ℚ
  bits : ℕ

structure Trial where
  R : ℕ
  pos : Lines
  poles : Newton.Vec
  ab : ℚ
  bc : ℚ
  ac : ℚ
  δ : ℚ
  n : ℕ

namespace Trial
variable (b : Trial) (r : Request)

def dq := b.δ * 2^(b.n+2)
def dv := b.δ * (b.n+2) * 2^(b.n+1) / |r.h|
def gap := min b.ab (min b.bc b.ac)
def response :=
  let L := r.law
  max (4*(L.b/b.ab^3 + L.c/b.ac^3))
    (max (4*(L.c/b.bc^3 + L.a/b.ab^3)) (4*(L.a/b.ac^3 + L.b/b.bc^3)))

def cost := discrepancy r.law b.R r.h b.gap b.pos
  (differentiate (differentiate b.pos)) b.poles

def margins : Bool :=
  let l := directed b.pos
  clearance b.R (b.ab+2*b.dq) (squareZ l.1) b.poles.1 &&
  clearance b.R (b.bc+2*b.dq) (squareZ l.2.1) b.poles.2.1 &&
  clearance b.R (b.ac+2*b.dq) (squareZ l.2.2) b.poles.2.2

def output : Box :=
  ⟨r.h,terminal b.R 1 b.pos,terminal b.R r.h (differentiate b.pos),b.dq,b.dv r⟩

def Valid : Prop :=
  0 < b.R ∧ r.h ≠ 0 ∧ 0 < b.δ ∧ 0 < b.gap ∧
  4*(r.h^2 * b.response r + 1) ≤ (b.n+2:ℚ)*(b.n+1) ∧
  delta r.q (initial b.R 1 b.pos) < b.δ ∧
  |r.h| * delta r.v (initial b.R r.h (differentiate b.pos)) ≤ b.δ*(b.n+2) ∧
  2*b.dq ≤ 1/2^r.bits ∧ 2*b.dv r ≤ 1/2^r.bits ∧
  b.margins = true ∧ pairChecks b.R b.gap b.pos b.poles = true ∧ b.cost r ≤ b.δ

instance : Decidable (b.Valid r) := by unfold Valid; infer_instance
def check : Bool := decide (b.Valid r)

variable {b r} {M : Masses}

private theorem response_eq (hl : r.law.Matches M) (b : Trial) :
    (b.response r:ℝ) = Tight.growth M b.ab b.bc b.ac := by
  simp only [response,Tight.growth,Rat.cast_max,Rat.cast_mul,Rat.cast_add,Rat.cast_div,
    Rat.cast_pow,Rat.cast_ofNat,hl.1,hl.2.1,hl.2.2]

private theorem separated (hr : 0 < b.R) (hm : b.margins = true)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    Separated (curve b.R b.pos x) ((b.ab:ℝ)+2*b.dq) ((b.bc:ℝ)+2*b.dq)
      ((b.ac:ℝ)+2*b.dq) := by
  simp only [margins,Bool.and_eq_true] at hm
  have z : ((b.ab+2*b.dq:ℚ):ℝ) ≤ ‖(curve b.R (directed b.pos) x).1‖ ∧
      ((b.bc+2*b.dq:ℚ):ℝ) ≤ ‖(curve b.R (directed b.pos) x).2.1‖ ∧
      ((b.ac+2*b.dq:ℚ):ℝ) ≤ ‖(curve b.R (directed b.pos) x).2.2‖ :=
    ⟨(pair_ok hr hm.1.1 hx).1,(pair_ok hr hm.1.2 hx).1,(pair_ok hr hm.2 hx).1⟩
  rw [directed_eq] at z
  simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat] at z
  exact ⟨z.1,z.2.1,z.2.2⟩

theorem tube (ok : b.check r = true) (hl : r.law.Matches M) :
    Tube M (Search.realize r.q) (Search.realize r.v) (curve b.R b.pos)
      (curve b.R (differentiate b.pos)) (curve b.R (differentiate (differentiate b.pos)))
      r.h b.δ b.ab b.bc b.ac b.n := by
  obtain ⟨hr,hh,hd,hg,order,hq,hv,_,_,hm,hp,hc⟩ := (of_decide_eq_true ok : b.Valid r)
  obtain ⟨h₁,h₂,h₃⟩ := (show 0 < b.ab ∧ 0 < b.bc ∧ 0 < b.ac by
    simpa only [gap,lt_min_iff] using hg)
  refine ⟨by exact_mod_cast hh,by exact_mod_cast hd,by exact_mod_cast h₁,
    by exact_mod_cast h₂,by exact_mod_cast h₃,?_,?_,?_,curve_deriv _ _,curve_deriv _ _,?_,?_⟩
  · rw [← response_eq hl]
    exact_mod_cast order
  · have z := delta_ok r.q (initial b.R 1 b.pos)
    rw [initial_ok,Rat.cast_one,inv_one,one_smul] at z
    exact z.trans_lt (by exact_mod_cast hq)
  · have z := delta_ok r.v (initial b.R r.h (differentiate b.pos))
    rw [initial_ok] at z
    have hnr : (r.h:ℝ) ≠ 0 := by exact_mod_cast hh
    have w := mul_le_mul_of_nonneg_left z (norm_nonneg (r.h:ℝ))
    rw [← norm_smul,smul_sub,smul_inv_smul₀ hnr,Real.norm_eq_abs] at w
    exact w.trans (by exact_mod_cast hv)
  · intro x hx
    simpa only [dq,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat] using separated hr hm hx
  · intro x hx
    exact (discrepancy_bound hl hr hg le_rfl hp hx r.h _).trans (Rat.cast_le.mpr hc)

theorem verified (ok : b.check r = true) (hl : r.law.Matches M) :
    ∃ D F, MaximalFlight M (Search.realize r.q) (Search.realize r.v) D F ∧
      Solves (weights M) (uIcc 0 (r.h:ℝ)) (fun t => unpack (F t)) (fun t => unpack (deriv F t)) ∧
      Holds (b.output r) F ∧ 2*(b.output r).eq ≤ 1/2^r.bits ∧
        2*(b.output r).ev ≤ 1/2^r.bits := by
  have s := tube ok hl
  obtain ⟨D,F,H⟩ := spatial M _ _ s.launch
  obtain ⟨_,_,_,_,_,_,_,q,v,_⟩ := (of_decide_eq_true ok : b.Valid r)
  refine ⟨D,F,H,s.solves H,?_,q,v⟩
  obtain ⟨_,_,pos,vel⟩ := s.enclose H (right_mem_Icc.mpr zero_le_one)
  simp only [mul_one] at pos vel
  simp only [Holds,output,terminal_ok,Rat.cast_one,inv_one,one_smul,dq,dv,
    Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_div,Rat.cast_abs,
    Rat.cast_add,Rat.cast_natCast]
  exact ⟨pos.le,vel⟩

end Trial

section Obstruction
open Local

private theorem upper (p : Coeff) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ev p x + (low p:ℝ) ≤ 2 * ev p 0 := by
  cases p with
  | nil => simp [ev,low,Local.cost]
  | cons a p =>
    simp only [ev,low,List.headD_cons,List.tail_cons,Int.cast_sub,Int.cast_natCast]
    have h := mul_le_of_le_one_left (abs_nonneg (ev p x)) hx.2
    linarith only [h,ev_bound p hx,mul_le_mul_of_nonneg_left (le_abs_self (ev p x)) hx.1]

/-- The one-center test itself imposes a growth limit, independently of
the method used to generate a trial. -/
theorem clearance_ceiling {R : ℕ} {d : ℚ} {U : Newton.Vec} {w : Coeff}
    (hr : 0 < R) (hd : 0 < d) (h : clearance R d (squareZ U) w = true)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖(R:ℝ)⁻¹ • vec U x‖^2 < 2 * ‖(R:ℝ)⁻¹ • vec U 0‖^2 := by
  have pos : 0 < (R:ℝ) := by exact_mod_cast hr
  have lo : 0 < (low (squareZ U):ℚ) :=
    lt_of_lt_of_le (by positivity : (0:ℚ) < (R*d)^2) (of_decide_eq_true h).1
  have hi := upper (squareZ U) hx
  have z : 0 < (low (squareZ U):ℝ) := by exact_mod_cast lo
  have bound := (lt_add_of_pos_right _ z).trans_le hi
  simp only [squareZ,size_eq] at bound
  rw [norm_smul,norm_smul,mul_pow,mul_pow,mul_left_comm 2]
  exact mul_lt_mul_of_pos_left bound (by rw [Real.norm_of_nonneg (by positivity)]; positivity)

/-- `gaps` uses the maximum of the three Euclidean edge lengths.
Any accepted single-center trial bounds even the *true* diameter. -/
theorem Trial.diameter {b : Trial} {r : Request} {M : Masses} {D : Set ℝ}
    {F : ℝ → Triple3} (ok : b.check r = true) (hl : r.law.Matches M)
    (H : MaximalFlight M (Search.realize r.q) (Search.realize r.v) D F)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖gaps (F (r.h*x))‖ < 3/2 * ‖gaps (F 0)‖ + 5 * b.dq := by
  obtain ⟨hr,_,_,hd,_,_,_,_,_,_,pairs,_⟩ := (of_decide_eq_true ok : b.Valid r)
  simp only [pairChecks,Bool.and_eq_true] at pairs
  let P := curve b.R b.pos
  have edge (U : Newton.Vec) (w : Coeff) (h : clearance b.R b.gap (squareZ U) w = true) :
      ‖(b.R:ℝ)⁻¹ • vec U x‖ < 3/2 * ‖(b.R:ℝ)⁻¹ • vec U 0‖ := by
    apply (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp
    nlinarith [clearance_ceiling hr hd h hx]
  have cap : ‖gaps (P x)‖ < 3/2 * ‖gaps (P 0)‖ := by
    unfold P
    rw [← directed_eq,← directed_eq,Prod.norm_def,Prod.norm_def,Prod.norm_def,Prod.norm_def]
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3/2),
      mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3/2)]
    exact max_lt_max (edge _ _ pairs.1.1) (max_lt_max (edge _ _ pairs.1.2) (edge _ _ pairs.2))
  have close (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      ‖gaps (F (r.h*u)) - gaps (P u)‖ ≤ 2 * (b.dq:ℝ) := by
    apply gaps_close
    simpa only [Trial.dq,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat] using
      ((Trial.tube ok hl).enclose H hu).2.2.1.le
  have init := close 0 (left_mem_Icc.mpr zero_le_one)
  rw [mul_zero,norm_sub_rev] at init
  linarith only [init,cap,close x hx,norm_le_norm_sub_add (gaps (P 0)) (gaps (F 0)),
    norm_le_norm_sub_add (gaps (F (r.h*x))) (gaps (P x))]

end Obstruction

def accept (r : Request) (b : Trial) : Bool :=
  decide (0 < r.law.a ∧ 0 < r.law.b ∧ 0 < r.law.c) && b.check r

/-- No launch or solution assumptions beyond the Boolean check. -/
theorem sound {r : Request} {b : Trial} (ok : accept r b = true) :
    ∃ M : Masses, ∃ D F, M.G = 1 ∧ r.law.Matches M ∧
      MaximalFlight M (Search.realize r.q) (Search.realize r.v) D F ∧
      Solves (weights M) (uIcc 0 (r.h:ℝ)) (fun t => unpack (F t)) (fun t => unpack (deriv F t)) ∧
      Holds (b.output r) F ∧ 2*(b.output r).eq ≤ 1/2^r.bits ∧
        2*(b.output r).ev ≤ 1/2^r.bits := by
  obtain ⟨m,h⟩ := Bool.and_eq_true _ _ |>.mp ok
  obtain ⟨ha,hb,hc⟩ := of_decide_eq_true m
  let M : Masses := ⟨r.law.a,r.law.b,r.law.c,1,by exact_mod_cast ha,
    by exact_mod_cast hb,by exact_mod_cast hc,zero_lt_one⟩
  have hl : r.law.Matches M := by simp [Law.Matches,M]
  obtain ⟨D,F,res⟩ := Trial.verified h hl
  exact ⟨M,D,F,rfl,hl,res⟩

end ThreeBody.Foundation.WholeArc

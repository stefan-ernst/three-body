module

public import ThreeBody.EndpointTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-114. A rational semidecision for the full signed ordinary
domain. The compactness argument selects an eventual success in the
proof. The executable search does not receive that bound. -/
@[expose] public section
namespace ThreeBody.EndpointSquare
open BlockArc BlockLearn BlockCheck Spatial Spatial.Clip Set Filter Topology
open EndpointRelation (Runs start rev)

namespace Plan
variable {a : Plan} {q : Query}

/-- The three search parameters can be chosen in this order.
In particular, increasing precision does not force a new depth. -/
theorem unit_budgets (q : Query) (box : ℕ) (hb : 1 ≤ box) :
    ∃ n d, |q.T / 2^n| ≤ 1 ∧ Budget ⟨box,n,d⟩ q := by
  let r := 4*(box:ℚ)
  obtain ⟨n,both⟩ := pow_unbounded_of_one_lt
    (max |q.T| (20 * |q.T| * EndpointPolynomial.size q.m * r^5)) (by norm_num : (1:ℚ) < 2)
  obtain ⟨short,hn⟩ := max_lt_iff.mp both
  have tol : 0 < q.tolerance := by unfold Query.tolerance; positivity
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt
    ((11*r)^((2:ℕ)^n) / q.tolerance) (by norm_num : (1:ℚ) < 2)
  refine ⟨n,d,?_,by change (1:ℚ) ≤ box; exact_mod_cast hb,?_,?_⟩
  · rw [abs_div,abs_of_pos (by positivity : (0:ℚ) < 2^n),div_le_iff₀ (by positivity),one_mul]
    exact short.le
  · change 5 * (|q.T / 2^n| * EndpointPolynomial.size q.m) * r^5 ≤ 1/4
    rw [abs_div,abs_of_pos (by positivity : (0:ℚ) < 2^n)]
    field_simp
    linarith
  · change (11*r)^((2:ℕ)^n) * (1/2^d) ≤ q.tolerance
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),mul_comm q.tolerance]
    exact ((div_lt_iff₀ tol).mp hd).le

theorem budgets (q : Query) (box : ℕ) (hb : 1 ≤ box) :
    ∃ n d, Budget ⟨box,n,d⟩ q := by
  obtain ⟨n,d,_,g⟩ := unit_budgets q box hb
  exact ⟨n,d,g⟩

private theorem track {z : ℝ → Z} (g : a.Budget q)
    (apart : ∀ i j, i ≠ j → 0 < q.square i j)
    (dz : Runs q z |(q.T:ℝ)|) (init : z 0 = start q)
    (stay : ∀ t ∈ Icc 0 |(q.T:ℝ)|, ‖z t‖+1 ≤ (a.B:ℝ)) :
    ∀ k < a.N, ‖a.point q k‖ ≤ (a.B:ℝ) := by
  let u := |(a.h q : ℝ)|
  have hu : 0 ≤ u := abs_nonneg _
  have date : (a.N:ℝ)*u = |(q.T:ℝ)| := by
    unfold u h N
    push_cast
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^a.n),mul_div_cancel₀ _ (by positivity)]
  have signed : u * sign (rev q) = (a.h q:ℝ) := by
    unfold u h
    push_cast
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^a.n)]
    by_cases neg : (q.T:ℝ) < 0
    · simp [rev,sign,neg,abs_of_neg neg,neg_div]
    · simp [rev,sign,neg,abs_of_nonneg (le_of_not_gt neg)]
  have sample (k : ℕ) (hk : k ≤ a.N) : ‖z (k*u)‖+1 ≤ (a.B:ℝ) :=
    stay _ ⟨by positivity,(mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hu).trans_eq date⟩
  have inside (k : ℕ) (hk : k ≤ a.N) (near : a.close q k (z (k*u))) :
      ‖a.point q k‖ ≤ (a.B:ℝ) := by
    unfold close at near
    linarith [sample k hk,g.small hk,norm_le_norm_sub_add (a.point q k) (z (k*u))]
  have cell (k : ℕ) (hk : k+1 ≤ a.N) :
      Cell.Arc q.m (a.h q) a.R (z (k*u)) (z ((↑(k+1:ℕ):ℝ)*u)) := by
    refine ⟨fun t => z (((k:ℝ)+t)*u),by simp,by simp,?_⟩
    intro t ht
    have mem : ((k:ℝ)+t)*u ∈ Icc 0 |(q.T:ℝ)| := by
      have b : (k:ℝ)+1 ≤ a.N := by exact_mod_cast hk
      exact ⟨mul_nonneg (add_nonneg (by positivity) ht.1) hu,
        (mul_le_mul_of_nonneg_right (by linarith [ht.2]) hu).trans_eq date⟩
    refine ⟨by linarith [stay _ mem,g.radius.1,g.big],?_⟩
    simpa only [one_mul,smul_smul,signed,Query.input] using!
      (dz _ mem).scomp t (((hasDerivAt_id' t).const_add (k:ℝ)).mul_const u)
  have follow (k : ℕ) (hk : k ≤ a.N) : a.close q k (z (k*u)) := by
    induction k with
    | zero => simpa only [close,Nat.cast_zero,zero_mul,init] using a.initial q apart
    | succ k ih =>
      have prev := Nat.le_of_succ_le hk
      have near := ih prev
      exact g.advance (cell k hk) ((inside k prev near).trans
        (by linarith [g.radius.1,g.big])) near
  exact fun k hk => inside k hk.le (follow k hk.le)

/-- One offset suffices simultaneously for all requested precisions. -/
theorem uniform (q : Query) (ordinary : (q.T:ℝ) ∈ domain q.input) :
    ∃ b n d : ℕ, |q.T / 2^n| ≤ 1 ∧
      ∀ p, Test ⟨b,n,d+p⟩ {q with p := p} := by
  obtain ⟨x,v,sol⟩ := ordinary
  have mass (i) : 0 < q.m i := by
    have p : 0 < (q.m i:ℝ) := sol.sol.positive i
    exact_mod_cast p
  have apart (i j) (ne : i ≠ j) : 0 < q.square i j := by
    have b := sol.sol.apart 0 left_mem_uIcc i j ne
    rw [sol.pos,square_eq,Real.sqrt_pos] at b
    exact_mod_cast b
  have physical : ∃ X V, Flight (BlockArc.launch q.input (rev q)) X V |(q.T:ℝ)| := by
    by_cases neg : (q.T:ℝ) < 0
    · refine ⟨fun t => x (-t),fun t => -v (-t),(arc_iff (abs_nonneg _)).mp ?_⟩
      simpa [BlockArc.launch,rev,neg,abs_of_neg neg] using sol.reverse
    · refine ⟨x,v,(arc_iff (abs_nonneg _)).mp ?_⟩
      simpa [BlockArc.launch,rev,neg,abs_of_nonneg (le_of_not_gt neg)] using sol
  obtain ⟨X,V,f⟩ := physical
  let z := trace (rev q) X V
  have dz : Runs q z |(q.T:ℝ)| := fun _ ht => trace_deriv f ht
  have cz : ContinuousOn z (Icc 0 |(q.T:ℝ)|) :=
    fun _ ht => (dz _ ht).continuousAt.continuousWithinAt
  obtain ⟨t,_,peak⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (abs_nonneg _)) cz.norm
  obtain ⟨b,hb⟩ := exists_nat_gt (‖z t‖+1)
  have one : 1 ≤ b := by exact_mod_cast (show (1:ℝ) ≤ b by linarith [norm_nonneg (z t)])
  obtain ⟨n,d,short,g₀⟩ := unit_budgets {q with p := 0} b one
  refine ⟨b,n,d,short,fun p => ?_⟩
  let a : Plan := ⟨b,n,d+p⟩
  let r := {q with p := p}
  have g : a.Budget r := by
    refine ⟨g₀.box,g₀.step,?_⟩
    have fine := g₀.fine
    simp only [a,r,err,R,B,N,Query.tolerance,pow_zero,mul_one,pow_add] at fine ⊢
    simpa only [div_div_eq_mul_div, mul_div_assoc,div_div] using
      div_le_div_of_nonneg_right fine (show (0:ℚ) ≤ 2^p by positivity)
  have stay (s) (hs : s ∈ Icc 0 |(q.T:ℝ)|) : ‖z s‖+1 ≤ (a.B:ℝ) := by
    have bd : ‖z s‖ ≤ ‖z t‖ := peak hs
    simp only [a,B,Rat.cast_natCast]
    linarith
  exact ⟨mass,apart,g.box,g.step,g.fine,a.affordable r
    (track g apart dz (trace_start f) stay)⟩

theorem complete (q : Query) (ordinary : (q.T:ℝ) ∈ domain q.input) :
    ∃ a : Plan, a.Test q := by
  obtain ⟨b,n,d,_,ok⟩ := uniform q ordinary
  exact ⟨⟨b,n,d+q.p⟩,ok q.p⟩

end Plan

def decode (i : ℕ) : Plan :=
  ⟨i.unpair.1,i.unpair.2.unpair.1,i.unpair.2.unpair.2⟩

def scan (q : Query) (i : ℕ) : Option {a : Plan // a.Test q} :=
  if ok : (decode i).Test q then some ⟨decode i,ok⟩ else scan q (i+1)
partial_fixpoint

/-- Rational input only. The subtype proof is erased in execution. -/
def run (q : Query) : Option Answer :=
  (scan q 0).map fun a => a.val.result q

theorem sound {q : Query} {z : Answer} (ok : run q = some z) :
    Correct q.input q.T q.p (fun i => (z i:ℝ)) := by
  obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact Plan.sound a.property

private theorem reaches (q : Query) {stop : ℕ} (ok : (decode stop).Test q)
    (i : ℕ) (hi : i ≤ stop) :
    ∃ j ≤ stop, (∀ k, i ≤ k → k < j → ¬ (decode k).Test q) ∧
      ∃ pass : (decode j).Test q, scan q i = some ⟨decode j,pass⟩ := by
  rw [scan]
  split
  · rename_i pass
    exact ⟨i,hi,fun k lo lt => (lt.not_ge lo).elim,pass,rfl⟩
  · rename_i miss
    have lt : i < stop := hi.lt_of_ne (by rintro rfl; exact miss ok)
    obtain ⟨j,hj,skip,h⟩ := reaches q ok (i+1) lt
    refine ⟨j,hj,fun k lo high => ?_,h⟩
    rcases lo.eq_or_lt with rfl|gt
    · exact miss
    · exact skip k gt high
termination_by stop-i

theorem first (q : Query) (ordinary : (q.T:ℝ) ∈ domain q.input) :
    ∃ j, (∀ i < j, ¬ (decode i).Test q) ∧ (decode j).Test q ∧
      run q = some ((decode j).result q) := by
  obtain ⟨a,ha⟩ := Plan.complete q ordinary
  let stop := Nat.pair a.box (Nat.pair a.n a.d)
  have eq : decode stop = a := by simp [decode,stop]
  obtain ⟨j,_,skip,ok,hv⟩ := reaches q (stop := stop) (by rwa [eq]) 0 (Nat.zero_le _)
  exact ⟨j,fun i => skip i (Nat.zero_le _),ok,by rw [run,hv]; rfl⟩

theorem complete (q : Query) (ordinary : (q.T:ℝ) ∈ domain q.input) :
    ∃ z, run q = some z := by
  obtain ⟨_,_,_,out⟩ := first q ordinary
  exact ⟨_,out⟩

/-- Both directions for arbitrary masses, launch, sign and precision.
No future separation estimate, recurrence or certificate is an input. -/
theorem exact_domain (q : Query) :
    (q.T:ℝ) ∈ domain q.input ↔
      ∃ z, run q = some z ∧ Correct q.input q.T q.p (fun i => (z i:ℝ)) := by
  constructor
  · intro h
    obtain ⟨z,ok⟩ := complete q h
    exact ⟨z,ok,sound ok⟩
  · rintro ⟨_,_,x,v,h,_⟩
    exact ⟨x,v,h⟩

/-- A single signed physical motion for all requested precisions.
The error tends to zero in the joint position/velocity norm. -/
theorem representation (q : Query) (ordinary : (q.T:ℝ) ∈ domain q.input) :
    ∃ x v, ∃ z : ℕ → Answer, Arc q.input x v q.T ∧
      (∀ y u, Arc q.input y u q.T → ∀ t ∈ uIcc 0 (q.T:ℝ), x t = y t ∧ v t = u t) ∧
      (∀ p, run {q with p := p} = some (z p) ∧
        BlockArc.distance (x q.T) (v q.T) (fun i => (z p i:ℝ)) ≤ 1/2^p) ∧
      Tendsto (fun p => BlockArc.distance (x q.T) (v q.T) (fun i => (z p i:ℝ)))
        atTop (𝓝 0) := by
  obtain ⟨x,v,h⟩ := ordinary
  have answers (p : ℕ) := complete {q with p := p} ⟨x,v,h⟩
  choose z hz using answers
  have err (p : ℕ) : BlockArc.distance (x q.T) (v q.T) (fun i => (z p i:ℝ)) ≤ 1/2^p := by
    obtain ⟨y,u,sol,_,bd⟩ := sound (hz p)
    obtain ⟨ex,ev⟩ := h.unique sol right_mem_uIcc
    rw [ex,ev]
    exact bd
  refine ⟨x,v,z,h,fun _ _ g _ ht => h.unique g ht,fun p => ⟨hz p,err p⟩,?_⟩
  apply squeeze_zero (fun _ => Real.sqrt_nonneg _) err
  simpa only [one_div_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)

end ThreeBody.EndpointSquare

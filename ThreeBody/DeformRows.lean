module

public import ThreeBody.DeformForce
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Each force coefficient is a finite expression in earlier position
coefficients. Two elementary primitives then give the next position. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Escape.Coupling.Deform
open Filter Topology Metric Set

private theorem project (p : Axis) {f : ℂ → V} (d : DifferentiableOn ℂ f D) (n : ℕ) :
    iteratedDeriv n (fun z => p (f z)) 0 = p (iteratedDeriv n f 0) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ',iteratedDeriv_succ',← ih (d.deriv isOpen_ball)]
    apply EventuallyEq.iteratedDeriv_eq
    filter_upwards [zero_mem] with z hz
    exact (p.hasFDerivAt.comp_hasDerivAt z
      (d.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).deriv

private theorem acc_cont (z : ℂ) (hz : z ∈ D) : ContinuousOn (acceleration z) ray :=
  (flow.reg hz).cont_acc _
private theorem acc_holo (t : ℝ) (ht : 0 ≤ t) :
    DifferentiableOn ℂ (fun z => acceleration z t) D :=
  accel_holo (fun _ hz => flow.reg hz) flow.holo ht
private theorem acc_le (z : ℂ) (hz : z ∈ D) (t : ℝ) (ht : 0 ≤ t) :
    ‖acceleration z t‖ ≤ 8 :=
  (flow.bound hz ht).trans (div_le_self (by norm_num) (one_le_pow₀ (by linarith)))

variable {n : ℕ} {p : Axis} {f : Scalar}
def vjet (p : Axis) (n : ℕ) (t : ℝ) := p (iteratedDeriv n (fun z => flow.v z t) 0)
def Component (p : Axis) (f : Scalar) :=
  ∀ t ≥ 0, ∀ z, p (acceleration z t) = w z * f t z / U t^2

theorem x_force : Component xAxis horizontal := by
  intro t ht z
  rw [physical_force ht]
  rfl
theorem y_force : Component yAxis vertical := by
  intro t ht z
  rw [physical_force ht]
  rfl

theorem velocity_rule (a : Known n f) (e : Component p f) {t : ℝ} (ht : 0 ≤ t) :
    vjet p (n+1) t = p (iteratedDeriv (n+1) launch 0) +
      (21/40*(n+1:ℂ)) * prim (fun s => jet f n s / U s^2) t := by
  have eq : (fun z => flow.v z t) =ᶠ[𝓝 (0:ℂ)]
      (fun z => launch z + prim (acceleration z) t) :=
    (eventually_mem_set.mpr zero_mem).mono fun _ hz => flow.eqn hz ht
  have h := prim_holo acc_cont acc_holo acc_le ht
  have r := prim_jet acc_cont acc_holo acc_le ht (n+1) (mem_of_mem_nhds zero_mem)
  rw [vjet,eq.iteratedDeriv_eq,iteratedDeriv_fun_add (dl.analyticAt zero_mem).contDiffAt
    (h.analyticAt zero_mem).contDiffAt,r.2,map_add]
  congr 1
  unfold prim
  rw [← p.intervalIntegral_comp_comm r.1,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht] at hs
  dsimp only
  rw [← project p (acc_holo s hs.1)]
  simp only [e s hs.1,iteratedDeriv_div_const]
  have d : AnalyticAt ℂ (fun z => z * f s z) 0 :=
    (analyticAt_id (𝕜:=ℂ) (z:=(0:ℂ))).fun_mul (a.analytic s hs.1)
  rw [show (fun z => w z * f s z) = fun z => 21/40*(z*f s z) by
    funext z; unfold w; ring,iteratedDeriv_const_mul _ d.contDiffAt,a.shift s hs.1]
  ring

theorem position_rule (p : Axis) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    jet (coord p) (n+1) t = prim (vjet p (n+1)) t / U t := by
  have c := fun z (hz : z ∈ D) => (flow.reg hz).cont
  have b := fun z (hz : z ∈ D) => (flow.reg hz).bound
  have h := prim_holo c flow.holo b ht
  have r := prim_jet c flow.holo b ht (n+1) (mem_of_mem_nhds zero_mem)
  unfold jet coord
  rw [iteratedDeriv_div_const,project p (path_holo ht)]
  unfold path
  rw [iteratedDeriv_fun_add analyticAt_const.contDiffAt (h.analyticAt zero_mem).contDiffAt,
    iteratedDeriv_const,ite_eq_right (by omega),zero_add,r.2]
  exact congrArg (· / U t) (p.intervalIntegral_comp_comm r.1).symm

private theorem initial (p : Axis) (hp : p = xAxis ∨ p = yAxis) (n : ℕ) :
    p (iteratedDeriv (n+1) launch 0) ∈ K := by
  obtain ⟨c,hc,e⟩ : ∃ c ∈ K, (fun z => p (launch z)) = fun z => 5 + c*z := by
    have m : (21/20:ℂ) ∈ K := K.div_mem (by simp) (by simp)
    rcases hp with rfl|rfl
    · refine ⟨_,K.neg_mem m,?_⟩
      funext z
      change 5 - 2*(21/40*z) = _
      ring
    · refine ⟨_,m,?_⟩
      funext z
      change 5 + 2*(21/40*z) = _
      ring
  have d : deriv (fun z : ℂ => 5 + c*z) = fun _ => c := by
    funext z
    simp
  rw [← project p dl,e,iteratedDeriv_succ',d,iteratedDeriv_const]
  split <;> simp [hc]

private theorem advance (a : Known n f) (e : Component p f) (b : Known n (coord p))
    (hp : p = xAxis ∨ p = yAxis) :
    Known (n+1) (coord p) := by
  have m : 21/40*(n+1:ℂ) ∈ K :=
    K.mul_mem (K.div_mem (by simp) (by simp)) (K.add_mem (by simp) K.one_mem)
  have v : Rows 1 (n+1) (vjet p (n+1)) :=
    ((Rows.const _ (initial p hp n)).add ((a.rows n le_rfl).kick.scale _ m)).congr
      fun _ ht => (velocity_rule a e ht).symm
  refine ⟨b.analytic,fun i hi => ?_⟩
  rcases Nat.eq_or_lt_of_le hi with rfl|l
  · exact (v.drift (by omega)).congr fun _ ht => (position_rule p n ht).symm
  · exact b.rows i (by omega)

/-- The triangular support is exact as an upper bound: no row above n
and no power of log above its row number is needed at order n. -/
theorem all_orders (n : ℕ) : Known n (coord xAxis) ∧ Known n (coord yAxis) := by
  induction n with
  | zero =>
    have base (p : Axis) (hp : p start = 1) : Known 0 (coord p) := by
      refine ⟨fun _ ht => coord_analytic p ht,fun i hi => ?_⟩
      obtain rfl : i = 0 := by omega
      exact (Rows.const 1 K.one_mem).congr fun _ ht => by simp [jet,coord_zero p hp ht]
    exact ⟨base _ rfl,base _ rfl⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := force_known ih.1 ih.2
    exact ⟨advance a x_force ih.1 (.inl rfl),advance b y_force ih.2 (.inr rfl)⟩

def term (p : Axis) (n : ℕ) (t : ℝ) := p (target^n • coeff (path t) n) / U t

theorem finite_rows (p : Axis) (n : ℕ) (h : Known n (coord p)) :
    Rows 0 n (term p n) := by
  have ht : target ∈ K := K.div_mem (ofNat_mem K 40) (ofNat_mem K 21)
  apply ((h.rows n le_rfl).scale _ (K.mul_mem (K.pow_mem ht n)
    (K.inv_mem (natCast_mem K n.factorial)))).congr
  intro t ht
  unfold term jet coord
  rw [iteratedDeriv_div_const,project p (path_holo ht),coeff,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul]
  ring

theorem expansion (f : Flight 1) :
    (∀ n, Rows 0 n (term xAxis n) ∧ Rows 0 n (term yAxis n)) ∧
    ∀ t ≥ 0, HasSum (fun n => U t * term xAxis n t) (f.x t : ℂ) ∧
      HasSum (fun n => U t * term yAxis n t) (f.y t : ℂ) := by
  refine ⟨fun n => ⟨finite_rows _ n (all_orders n).1,finite_rows _ n (all_orders n).2⟩,
    fun t ht => ?_⟩
  have a (p : Axis) := ((predict f ht 0).1.map p p.continuous).congr_fun
    (g:=fun n => U t * term p n t) fun n => by
      rw [term,mul_div_cancel₀ _ (nz ht)]
      rfl
  exact ⟨a xAxis,a yAxis⟩

end ThreeBody.Escape.Coupling.Deform

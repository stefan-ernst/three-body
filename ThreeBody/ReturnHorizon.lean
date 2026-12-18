module

public import ThreeBody.ReturnTube
public import ThreeBody.ReturnCriteria
public import ThreeBody.JetUniform
public import ThreeBody.BlockTrial
import Mathlib.Tactic.Positivity

/-! TB-98. One launch, no grid. The same constants work for every
date of the chosen sign, including small dates and unbounded precision. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnCell
open BlockArc BlockCheck BlockLearn PredictionTarget Set

def ask (q : Query) (T : ℚ) (j : ℕ) : Query := {q with T := T, p := j}

/-- Only one safe signed mesh is required. Its depth is fixed before
the date and precision. `q.T` and `q.p` are unused. -/
def Geometry (q : Query) (σ : ℚ) : Prop :=
  ∃ (M : Set Z) (_ : CompactSpace M) (x : M) (S : M → M) (d k : ℕ),
    x.val = graph q.input.p q.input.v ∧
    Cell.Safe q.m (σ/2^d) (2^k+1) ∧
    Constrained q.m (σ/2^d) S x ∧ Local q.m (σ/2^d) S k

private theorem date (q : Query) (n d : ℕ) (le : d + Uniform.dateBits q ≤ n) :
    |q.T| ≤ (2:ℚ)^n / 2^d := by
  have b : Bits (Uniform.dateBits q) q.T := by
    constructor <;> exact (Nat.lt_size_self _).le.trans
      (Nat.pow_le_pow_right (by decide) (by unfold Uniform.dateBits; omega))
  rw [le_div_iff₀' (by positivity)]
  exact (mul_le_mul_of_nonneg_left b.mag (by positivity)).trans
    (by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) le)

def mesh (q : Query) (σ : ℚ) (d i : ℕ) :=
  samples q.m (σ/2^d) i (graph q.input.p q.input.v)

/-- A forward-invariant set suffices; it need not be the orbit
closure or have a specified return rate. -/
def Patched (q : Query) (σ : ℚ) : Prop :=
  ∃ (M : Set Z) (d k b : ℕ), graph q.input.p q.input.v ∈ M ∧
    Cell.Safe q.m (σ/2^d) (2^k+1) ∧ MapsTo (realStep q.m (σ/2^d)) M M ∧
    ∀ n, Patches q.m (σ/2^d) k d n b (scaled k '' M)

theorem Geometry.patched {q : Query} {σ : ℚ} (geom : Geometry q σ) : Patched q σ := by
  obtain ⟨M,compact,x,S,d,k,start,safe,con,loc⟩ := geom
  obtain ⟨b,patches⟩ := loc.patches (con.returns safe loc.inside) safe d
  refine ⟨M,d,k,b,start ▸ x.property,safe,?_,patches⟩
  intro y hy
  rw [show realStep q.m (σ/2^d) y = _ from con.step ⟨y,hy⟩]
  exact (S ⟨y,hy⟩).property

theorem Patched.tubes {q : Query} {σ : ℚ} (geom : Patched q σ) :
    ∃ d k b m : ℕ, d ≤ m ∧ b ≤ m ∧ Cell.Safe q.m (σ/2^d) (2^k+1) ∧
      ∀ n ≥ 20*m+10, let h := σ/2^d
        RealFlow q.m h (graph q.input.p q.input.v) n (mesh q σ d) (samples q.m h) ∧
        ∃ G, Chart.Tubes m d k n (1/2^b) 0 (mesh q σ d) (samples q.m h) G
          (longMap q.m h k) := by
  obtain ⟨M,d,k,b,start,safe,step,patches⟩ := geom
  let m := d+k+b+2
  have dm : d ≤ m := by unfold m; omega
  have bm : b ≤ m := by unfold m; omega
  have km : k ≤ m := by unfold m; omega
  refine ⟨d,k,b,m,dm,bm,safe,?_⟩
  intro n hn h
  have patch := patches n
  have tube : Chart.Tubes m d k n (1/2^b) 0 (mesh q σ d) (samples q.m h)
      (scaled k '' M) (longMap q.m h k) := by
    apply patch.tube safe bm km (by unfold m; omega)
    intro i _
    exact ⟨_,mem_image_of_mem _ ((step.iterate i) start),by simp [samples]⟩
  have clearance : 0 ≤ Chart.clearance m d n :=
    div_nonneg (by positivity) (pow_nonneg (Chart.horizon_pos _ _).le _)
  exact ⟨patch.real safe bm dm hn clearance tube,_,tube⟩

/-- In particular the polynomial witnesses are shared across all
eligible starts, not selected after the start or the perturbation. -/
theorem Patched.common {q : Query} {σ : ℚ} (geom : Patched q σ) :
    ∃ d k N : ℕ, ∃ Q : Polynomial ℕ, Q.natDegree ≤ 2 ∧
      ∀ n ≥ N, ∀ s ≥ (n+1)^2, let h := σ/2^d
        RealFlow q.m h (graph q.input.p q.input.v) n (mesh q σ d) (samples q.m h) ∧
        Promise (mesh q σ d) (samples q.m h) n s k (Q.eval (n+s)) (Q.eval (n+s)) := by
  obtain ⟨d,k,b,m,dm,bm,_,tubes⟩ := geom.tubes
  obtain ⟨Q,deg,fit⟩ := Chart.promise m d k dm (show 1/(2:ℝ)^m ≤ 1/2^b from
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) bm))
  refine ⟨d,k,20*m+10,Q,deg,fun n hn s hs => ?_⟩
  obtain ⟨motion,G,tube⟩ := tubes n hn
  exact ⟨motion,fit n hn s hs 0
    (div_nonneg (by positivity) (pow_nonneg (Chart.horizon_pos _ _).le _)) _ _ G _ tube⟩

theorem Patched.promised {q : Query} {σ : ℚ} (geom : Patched q σ)
    (pos : ∀ i, 0 < q.m i) (apart : ∀ i j, i ≠ j → 0 < q.square i j) :
    ∃ B, ∀ T j, (ask q T j).σ = σ → Uniform.Promised 9 2 B (ask q T j) := by
  obtain ⟨d,k,b,m,dm,bm,safe,tubes⟩ := geom.tubes
  let R := (2:ℝ)^k+1
  have hR : 1 ≤ R := le_add_of_nonneg_left (by positivity)
  have hr : 1/(2:ℝ)^m ≤ 1/2^b :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) bm)
  obtain ⟨Q,deg,learn⟩ := Cell.learner m d k dm hr
  obtain ⟨a,jets⟩ := Cell.local_jets q.m m d R hR
  let B := Binary.query.len q + 25*Q.eval 1 + 81 + 20*m+10 + k + a + d
  have bits := (Binary.Trial.fields q).1
  have cost : Binary.query.len q ≤ B := by unfold B; omega
  refine ⟨B,fun T j sign => ⟨fun i => (bits.mass i).mono cost,
    fun i l => (bits.pos i l).mono cost,fun i l => (bits.vel i l).mono cost,pos,apart,?_⟩⟩
  let u := ask q T j
  let n := B + Uniform.dateBits u
  have hn : 20*m+10 ≤ n := by unfold n B; omega
  have cap : R ≤ 2^n := by
    apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show k+1 ≤ n by unfold n B; omega))
    rw [pow_succ]
    unfold R
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k)]
  let h := σ/(2:ℚ)^d
  let z := mesh q σ d
  let flow := samples q.m h
  let φ := longMap q.m h k
  obtain ⟨motion,G,tube⟩ := tubes n hn
  have clearance : 0 ≤ Chart.clearance m d n :=
    div_nonneg (by positivity) (pow_nonneg (Chart.horizon_pos _ _).le _)
  intro t ht
  have room : (n+1)^2 ≤ t := (Nat.pow_le_pow_left
    (by unfold n u Uniform.inputSize; omega) 2).trans ht
  have hu : (n+1)^2 ≤ 2*t^4 :=
    room.trans ((Nat.le_pow (by decide : 0 < 4)).trans (by omega))
  let c := Cell.setup n (t^4) d k (Q.eval (n+4*t^4))
  have eq : c.step u = h := congrArg (fun s : ℚ => s/2^d) sign
  have safe' : Cell.Safe u.m (c.step u) R := eq.symm ▸ safe
  have real : RealFlow u.m (c.step u) (graph u.input.p u.input.v) c.n z flow := by
    rw [eq]; exact motion
  have law := real.motion (c := c) (q := u) tube (by positivity) clearance dm hn hu safe' le_rfl
  obtain ⟨analytic,variation⟩ := learn n hn _ hu u z flow R (t^2) le_rfl cap safe' law
    0 clearance G φ tube
  let F := Cell.data c u z flow R (Cell.loss m n R) (t^2)
  refine ⟨c,F,Cell.slope F,2^(a*(n+1)),?_,date u n d (by unfold n B; omega),
    analytic,variation,?_⟩
  · exact cell_range (a := a) deg (by unfold n B; omega) (by unfold n B; omega)
      dm hn (by unfold n B; omega) (by unfold n B; omega) room hR cap (by positivity)
      le_rfl u z flow
  · exact jets c rfl dm hn le_rfl u rfl apart safe' z flow law _ (by positivity)
      0 clearance G φ tube _ _

abbrev Geometry.tubes {q : Query} {σ : ℚ} (geom : Geometry q σ) := geom.patched.tubes
abbrev Geometry.common {q : Query} {σ : ℚ} (geom : Geometry q σ) := geom.patched.common
abbrev Geometry.promised {q : Query} {σ : ℚ} (geom : Geometry q σ) := geom.patched.promised

end ThreeBody.ReturnCell

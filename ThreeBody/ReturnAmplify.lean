module

public import ThreeBody.ReturnSecants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-98. Amplify a first-order return limit by repeated doubling.
The total scaled coordinate controls every intermediate landing,
so an identity of germs is never used outside its domain. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open BlockArc PredictionTarget ReturnGroup Filter Topology Metric Set

variable {M : Set Z} {S : M → M} {x : M} {P : Z →L[ℝ] Five}
  {H : Five → Five} {G : Five → Z} {Q : Z → Five} {R : Rotation S x}
  {r : ℝ} {i : ℕ → ℕ} {u : Five}

def gain (i : ℕ → ℕ) (n : ℕ) := 2^n * i n

structure Amplifier (S : M → M) (x : M) (Q : Z → Five) (G : Five → Z) (r : ℝ) : Prop where
  pos : 0 < r
  back : AnalyticAt ℝ G 0
  center : G 0 = x.val
  hol : AnalyticAt ℝ Q x.val
  zero : Q x.val = 0
  decode : ∀ᶠ y in 𝓝 x, G (Q y.val) = y.val
  read : ∀ v ∈ ball 0 r, AnalyticAt ℝ G v ∧ AnalyticAt ℝ Q (G v)
  grow : ∀ᶠ y in 𝓝 x, ∀ j : ℕ, S^[j] x = y → ∀ n : ℕ, ‖(2:ℝ)^n • Q y.val‖ < r →
    G ((2:ℝ)^n • Q y.val) = (S^[2^n*j] x).val ∧
    Q (S^[2^n*j] x).val = (2:ℝ)^n • Q y.val

theorem Decoder.amplifier (a : Decoder S x P H G) (R : Rotation S x) :
    ∃ r, Amplifier S x (H ∘ observe P x) G r := by
  let Q := H ∘ observe P x
  have hol : AnalyticAt ℝ Q x.val := by
    have h : AnalyticAt ℝ H (observe P x x.val) := by rw [observe_zero]; exact a.hol
    exact h.comp (observe_hol P x)
  have dbl : Continuous (fun y => R.add y y) :=
    R.joint.comp (f := fun y => (y,y)) (continuous_id.prodMk continuous_id)
  have c := dbl.tendsto x
  rw [R.zero] at c
  have near := a.scale.and (c.eventually a.decode)
  obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.mp near
  have t := a.back.continuousAt.tendsto
  rw [a.center] at t
  obtain ⟨r,hr,ok⟩ := Metric.mem_nhds_iff.mp
    (a.back.eventually_analyticAt.and (t.eventually
      (hol.eventually_analyticAt.and (show ∀ᶠ z in 𝓝 x.val, z ∈ ball x.val ε from
        ball_mem_nhds x.val he))))
  refine ⟨r,hr,a.back,a.center,hol,by simp [observe_zero,a.zero],a.decode,
    fun v hv => ⟨(ok hv).1,(ok hv).2.1⟩,?_⟩
  filter_upwards [a.decode] with y decode
  rintro j rfl n small
  change ‖(2:ℝ)^n • Q (S^[j] x).val‖ < r at small
  induction n with
  | zero =>
    simp only [pow_zero,one_smul,one_mul]
    exact ⟨decode,trivial⟩
  | succ n ih =>
    let z := (2:ℝ)^n • Q (S^[j] x).val
    have next : (2:ℝ)^(n+1) • Q (S^[j] x).val = (2:ℝ) • z := by rw [pow_succ',mul_smul]
    rw [next,norm_smul,Real.norm_ofNat] at small
    have hz : ‖z‖ < r := by linarith
    obtain ⟨e,l⟩ := ih hz
    have close : S^[2^n*j] x ∈ ball x ε := by
      have mem : G z ∈ ball x.val ε := (ok (mem_ball_zero_iff.mpr hz)).2.2
      rw [show G z = _ from e] at mem
      exact mem
    obtain ⟨law,inv⟩ := sub close
    have step : Q (S^[2^n*j+2^n*j] x).val = (2:ℝ) • z :=
      (law _ rfl).trans (congrArg (fun w => (2:ℝ) • w) l)
    have undo : G (Q (S^[2^n*j+2^n*j] x).val) = (S^[2^n*j+2^n*j] x).val := by
      rw [Function.iterate_add_apply,← R.shift (2^n*j)]
      exact inv
    change G ((2:ℝ)^(n+1) • Q (S^[j] x).val) = _ ∧ Q _ = (2:ℝ)^(n+1) • Q (S^[j] x).val
    rw [next,pow_succ',mul_assoc,two_mul,← step]
    exact ⟨undo,rfl⟩

theorem Amplifier.limit (a : Amplifier S x (H ∘ observe P x) G r)
    (d : Decoder S x P H G) (ray : Ray S x P i u) (hu : u ∈ ball 0 r) :
    Tendsto (fun n => (S^[gain i n] x).val) atTop (𝓝 (G u)) ∧ H (observe P x (G u)) = u := by
  let Q := H ∘ observe P x
  have t : Tendsto (fun n => (2:ℝ)^n • Q (S^[i n] x).val) atTop (𝓝 u) :=
    ray.map d.tangent d.zero
  have e := (ray.1.eventually a.grow).and (t.eventually (isOpen_ball.mem_nhds hu))
  obtain ⟨g,q⟩ := a.read u hu
  have lim : Tendsto (fun n => (S^[gain i n] x).val) atTop (𝓝 (G u)) := by
    refine (g.continuousAt.tendsto.comp t).congr' ?_
    filter_upwards [e] with n h
    exact (h.1 (i n) rfl n (mem_ball_zero_iff.mp h.2)).1
  refine ⟨lim,tendsto_nhds_unique_of_eventuallyEq (q.continuousAt.tendsto.comp lim) t ?_⟩
  filter_upwards [e] with n h
  exact (h.1 (i n) rfl n (mem_ball_zero_iff.mp h.2)).2

theorem Amplifier.localLaw [CompactSpace M] (a : Amplifier S x (H ∘ observe P x) G r)
    (d : Decoder S x P H G) (pairs : Pairs S x P) (R : Rotation S x) :
    ∃ K, LocalLaw R K (H ∘ observe P x) (r/2) := by
  classical
  let Q := H ∘ observe P x
  have full (v : Five) (hv : v ∈ ball 0 r) : G v ∈ M ∧ Q (G v) = v := by
    obtain ⟨_,_,ray,_⟩ := pairs v 0
    obtain ⟨lim,left⟩ := a.limit d ray hv
    have closed := (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace M)).isClosed
    exact ⟨closed.mem_of_tendsto lim (Eventually.of_forall fun _ => Subtype.property _),left⟩
  let K (v : Five) : M := if h : G v ∈ M then ⟨G v,h⟩ else x
  have val (v) (hv : v ∈ ball 0 r) : (K v).val = G v := by
    simp only [K,dite_eq_left (full v hv).1]
  have eq : G =ᶠ[𝓝 0] point K := by
    filter_upwards [ball_mem_nhds _ a.pos] with v hv
    exact (val v hv).symm
  have land : Landing x K Q := by
    refine ⟨Subtype.ext (eq.self_of_nhds.symm.trans a.center),a.back.congr eq,a.hol,?_,?_⟩
    · filter_upwards [ball_mem_nhds _ a.pos] with v hv
      rw [readAt,val v hv]
      exact (full v hv).2
    have t := a.hol.continuousAt.tendsto.comp (continuous_subtype_val.tendsto x)
    rw [a.zero] at t
    filter_upwards [a.decode,t.eventually eq] with y hy ey
    exact Subtype.ext (ey.symm.trans hy)
  have arrive {j : ℕ → ℕ} {w : Five} (ray : Ray S x P j w) (hw : w ∈ ball 0 r) :
      Tendsto (fun n => S^[gain j n] x) atTop (𝓝 (K w)) := by
    rw [tendsto_subtype_rng,val w hw]
    exact (a.limit d ray hw).1
  refine ⟨K,land,half_pos a.pos,?_⟩
  intro v hv w hw
  obtain ⟨j,l,first,second,sum,_⟩ := pairs v w
  have sub : ball (0:Five) (r/2) ⊆ ball 0 r := ball_subset_ball (half_le_self a.pos.le)
  have small : v+w ∈ ball 0 r := mem_ball_zero_iff.mpr ((norm_add_le v w).trans_lt
    (by linarith [mem_ball_zero_iff.mp hv,mem_ball_zero_iff.mp hw]))
  have add := (R.joint.tendsto (K v,K w)).comp ((arrive first (sub hv)).prodMk_nhds
    (arrive second (sub hw)))
  refine tendsto_nhds_unique_of_eventuallyEq add (arrive sum small) (Eventually.of_forall ?_)
  intro n
  change R.add (S^[gain j n] x) (S^[gain l n] x) = S^[2^n*(j n+l n)] x
  rw [R.shift,gain,gain,mul_add,Function.iterate_add_apply]

end ThreeBody.ReturnRows

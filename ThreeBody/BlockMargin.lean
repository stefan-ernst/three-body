module
public import ThreeBody.EndpointMachine
import ThreeBody.BlockRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-240. Even at an exact rational input, a passing block proof
has to work on nearby real starts. Price the forced tolerance from
the binary header, independently of the arrays and their construction. -/
@[expose] public noncomputable section
namespace ThreeBody.BlockMargin
open BlockArc BlockCheck BlockLearn BlockLearn.Binary Set

structure Header (c : Candidate) (h : ℕ) : Prop where
  time : Bits h c.horizon
  rad : Bits h c.r
  start : Bits h c.δ
  gain : Bits h c.M
  source : Bits h c.ε
  defect : Bits h c.B

theorem serialized (c : Candidate) : Header c (candidate.len c) := by
  have bound : Bits (c.n+c.d) c.horizon := (Bits.two c.n).div (Bits.two c.d)
  refine ⟨bound.mono ?_,(Fraction.height _).mono ?_,(Fraction.height _).mono ?_,
    (Fraction.height _).mono ?_,(Fraction.height _).mono ?_,(Fraction.height _).mono ?_⟩ <;>
    simp only [candidate,Wire.via_len,Wire.dep_len,Wire.pair_len,Wire.unary_len] <;> omega

variable {c : Candidate} {q : Query} {h g : ℕ} {z : Answer}

theorem slack (size : Header c h) (ok : budget q c) (large : 9*h+5 < g) :
    2*(c.M*(c.δ+1/2^g)+c.horizon*(c.ε*c.r+c.M*c.B)) < c.r := by
  let s := c.r-2*(c.M*c.δ+c.horizon*(c.ε*c.r+c.M*c.B))
  have pos : 0 < s := sub_pos.mpr ok.2.2.2.2.2.2.2
  have two : Bits 1 2 := by constructor <;> decide
  have bits : Bits (8*h+4) s := by
    exact (size.rad.sub (two.mul ((size.gain.mul size.start).add
      (size.time.mul ((size.source.mul size.rad).add (size.gain.mul size.defect)))))).mono
        (by omega)
  have upper : 2*c.M/s < 2^g :=
    (le_abs_self _).trans_lt (((two.mul size.gain).div bits).mag.trans_lt
      (pow_lt_pow_right₀ (by norm_num) (by omega)))
  have inc : 2*c.M*(1/2^g) < s := by
    rw [← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity),mul_comm s]
    exact (div_lt_iff₀ pos).mp upper
  unfold s at inc
  linarith

/-- Keep the arrays, including the backward kernel, unchanged. The
alternative need not have a finite encoding or pass `launchTest`. -/
theorem thick (ok : check q c = some z) (size : Header c h) (large : 9*h+5 < g)
    (a : Spatial.Input) (mass : a.m = q.input.m)
    (near : dist (graph q.input.p q.input.v) (graph a.p a.v) ≤ ulp g) :
    Nonempty (Residual a (decide ((q.T:ℝ) < 0)) c.horizon c.r
      (c.cores.state c.rate)) := by
  obtain ⟨b,start,_,_,_⟩ := evidence q c ok
  have test := slack size b large
  obtain ⟨_,hr,_,nn,hm,he,hb,_⟩ := b
  have init : ‖graph a.p a.v - c.cores.state c.rate 0‖ ≤ ((c.δ+1/2^g:ℚ):ℝ) := by
    rw [dist_comm,dist_eq_norm] at near
    apply (norm_sub_le_norm_sub_add_norm_sub _ (graph q.input.p q.input.v) _).trans
    apply (add_le_add near (launch_bound q c start nn)).trans
    simp [ulp,add_comm]
  have rate : 0 < (c.rate:ℝ) := by unfold Candidate.rate; positivity
  have len : (c.horizon:ℝ)*c.rate ≤ (↑(2^c.n:ℕ):ℝ) := by
    simp [Candidate.horizon,div_mul_cancel₀ _ rate.ne']
  have σ : sign (decide ((q.T:ℝ) < 0)) = (q.σ:ℝ) := by
    by_cases ht : q.T < 0 <;> simp [Query.σ,sign,ht]
  unfold check at ok
  split at ok
  · rename_i pass
    exact ⟨c.cores.residual pass.2.2.2 mass σ rate len
      (by exact_mod_cast hr) (by exact_mod_cast hm) (by exact_mod_cast he)
      (by exact_mod_cast hb) init (by exact_mod_cast test)⟩
  · contradiction

/-- A single separated endpoint rules out *every* short header. Only
the reference input is rational. Both paths use elapsed time, with
the velocity sign restored in `trace` for a negative date. -/
theorem separation_cost {x v y w : Path 3} {a : Spatial.Input}
    (f : Spatial.Clip.Flight (launch q.input (decide ((q.T:ℝ) < 0))) x v |(q.T:ℝ)|)
    (u : Spatial.Clip.Flight (launch a (decide ((q.T:ℝ) < 0))) y w |(q.T:ℝ)|)
    (mass : a.m = q.input.m)
    (near : dist (graph q.input.p q.input.v) (graph a.p a.v) ≤ ulp g)
    (apart : 2*ulp q.p < separation (x |(q.T:ℝ)| 0) (x |(q.T:ℝ)| 1) -
      separation (y |(q.T:ℝ)| 0) (y |(q.T:ℝ)| 1))
    (ok : check q c = some z) (size : Header c h) : g ≤ 9*h+5 := by
  by_contra! large
  obtain ⟨⟨date,_,rad,_⟩,_,_,_,⟨cert⟩⟩ := evidence q c ok
  obtain ⟨other⟩ := thick ok size large a mass near
  have ht : |(q.T:ℝ)| ∈ Icc (0:ℝ) c.horizon := ⟨abs_nonneg _,by exact_mod_cast date⟩
  have second := (other.track ht u).le
  rw [norm_sub_rev] at second
  have gap := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (cert.track ht f).le second)
  have diff (i j) : |x |(q.T:ℝ)| i j-y |(q.T:ℝ)| i j| ≤ (c.r:ℝ)+c.r :=
    (norm_le_pi_norm (trace (decide ((q.T:ℝ) < 0)) x v |(q.T:ℝ)| -
      trace (decide ((q.T:ℝ) < 0)) y w |(q.T:ℝ)|) (.inl (.inl (i,j)) : Coord)).trans gap
  have r : (c.r:ℝ) ≤ 1/(10*2^q.p) := by
    simpa [Query.tolerance] using (Rat.cast_le (K := ℝ)).mpr rad
  have small : 4*((c.r:ℝ)+c.r) ≤ 2*ulp q.p := by
    unfold ulp
    linarith [show (0:ℝ) < 1/2^q.p by positivity,
      show (1:ℝ)/(10*2^q.p) = 1/2^q.p/10 by ring]
  exact apart.not_ge (((le_abs_self _).trans (Spatial.change_bound _ _ 0 1
    (by linarith [cert.radius]) diff)).trans small)

theorem proposal (s : Setup) (q : Query) (k j : ℕ) (n : s.n ≤ j) (d : s.depth ≤ j)
    (limit : k ≤ j) : Header (s.candidate q k) (4+6*j) := by
  have z : Bits 4 16 := by constructor <;> decide
  have low := (Bits.one 0).div (z.mul ((Bits.two k).pow 6))
  exact ⟨((Bits.two s.n).div (Bits.two s.depth)).mono (by omega),
    ((Bits.one 0).div ((Bits.two k).pow 4)).mono (by omega),
    low.mono (by omega),(Bits.two k).mono (by omega),
    ((Bits.one 0).div (z.mul (Bits.two k))).mono (by omega),low.mono (by omega)⟩

theorem components (i : ℕ) : i.unpair.1 ≤ i.sqrt ∧ i.unpair.2 ≤ i.sqrt := by
  have pair := Nat.max_sq_add_min_le_pair i.unpair.1 i.unpair.2
  rw [Nat.pair_unpair] at pair
  have both : max i.unpair.1 i.unpair.2 ≤ i.sqrt := Nat.le_sqrt.mpr (by
    rw [← sq]; omega)
  exact max_le_iff.mp both

theorem scheduled (q : Query) (i : ℕ) : Header (Search.trial q i) (4+6*i.sqrt) := by
  obtain ⟨hs,hk⟩ := components i
  have small (j : ℕ) (le : j ≤ i.sqrt) : j.unpair.1 ≤ i.sqrt ∧ j.unpair.2 ≤ i.sqrt :=
    ⟨(Nat.unpair_left_le j).trans le,(Nat.unpair_right_le j).trans le⟩
  unfold Search.trial
  apply proposal
  · exact (small _ (small _ (small _ hs).1).1).1
  · exact (small _ (small _ (small _ hs).1).2).1
  · exact hk

open EndpointTensor.Machine

/-- Cost of the combined program, including the tensor escape route. -/
theorem runtime {e : Engine} {P : Polynomial ℕ} {t : ℕ}
    (machine : BodyRuns (race fallback) e P) (out : Outputs e q z t)
    (lower : ∀ (a : Candidate) (h : ℕ) (y : Answer), check q a = some y →
      Header a h → g ≤ 9*h+5) :
    |q.T| ≤ (t.sqrt:ℚ) ∨ g ≤ 54*t.sqrt+41 := by
  obtain ⟨i,le,_,hit,_⟩ := terminal machine (q := q)
    (z := Turing.haltList e.machine (answers.put z)) out.some.toEvalsTo rfl
  have root := Nat.sqrt_le_sqrt (le.trans out.some.steps_le_m)
  unfold race at hit
  split at hit
  · rename_i pass
    obtain ⟨_,ok⟩ := Option.isSome_iff_exists.mp pass
    have := lower _ _ _ ok (scheduled q i)
    right
    omega
  · exact Or.inl ((cap_delay hit).trans (by exact_mod_cast (components i).2.trans root))

end ThreeBody.BlockMargin

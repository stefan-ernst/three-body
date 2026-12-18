module

public import ThreeBody.EndpointEccentric
public import ThreeBody.EndpointEllipseReadout
import ThreeBody.EndpointPolynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-125. Eccentric anomaly parameterizes the entire constrained leaf.
Invert mean anomaly only in the proof of the signed cell law. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Phase.Eccentric
open BlockArc BlockCheck EndpointDomain Restricted Real

def masses : Body → ℚ := ![20/7,2/7,20/7]
def unitAt (a : ℝ) : ℂ := ⟨cos a,sin a⟩
def r (a : ℝ) := 1 - 3/5 * cos a
def orbit (a : ℝ) : Z
  | .inl i => state (unitAt a) i
  | .inr e => ![1,1,1/2] e / r a

theorem unit_norm (a : ℝ) : ‖unitAt a‖ = 1 := by
  have h : unitAt a = Complex.exp (a * Complex.I) := by
    apply Complex.ext <;> simp [unitAt]
  rw [h,Complex.norm_exp_ofReal_mul_I]

theorem extract (a : ℝ) : anomaly (orbit a) = unitAt a := by
  apply Complex.ext <;> norm_num [anomaly,pos,orbit,state,unitAt]
  ring

theorem lower (a : ℝ) : 2/5 ≤ r a := clearance (z := unitAt a) (unit_norm a)

theorem regular (a : ℝ) : valid (orbit a) := by
  have hp : 0 < r a := by linarith [lower a]
  apply (Signs.graph_iff _).mpr
  intro e
  fin_cases e <;> norm_num [PredictionTarget.squareGap,orbit,pos,state,left,right,unitAt,
    Fin.sum_univ_three,hp] <;> field_simp <;> unfold r <;> linarith [sin_sq_add_cos_sq a]

theorem space (a : ℝ) : ‖orbit a‖+1 ≤ 4 := by
  suffices ‖orbit a‖ ≤ 3 by linarith
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 3)).mpr
  have hr := lower a
  have hp : 0 < r a := by linarith
  intro i
  rw [Real.norm_eq_abs]
  rcases i with (⟨i,k⟩|⟨i,k⟩)|e
  · fin_cases i <;> fin_cases k <;> norm_num [orbit,state,unitAt,abs_mul] <;>
      linarith [abs_sin_le_one a,abs_sub (cos a) (3/5),abs_sub (3/5) (cos a),
        abs_cos_le_one a,show |(3:ℝ)/5| = 3/5 by norm_num]
  · change 0 < radius (unitAt a) at hp
    change 2/5 ≤ radius (unitAt a) at hr
    fin_cases i <;> fin_cases k <;>
      norm_num [orbit,state,abs_div,abs_of_pos hp,abs_mul,div_le_iff₀ hp] <;>
      linarith [show |(unitAt a).im| ≤ 1 from abs_sin_le_one a,
        show |(unitAt a).re| ≤ 1 from abs_cos_le_one a]
  · fin_cases e <;> norm_num [orbit,abs_div,abs_of_pos hp,div_le_iff₀ hp,inv_le_iff_one_le_mul₀ hp] <;>
      linarith

def elapsed (a : ℝ) := a - 3/5 * sin a

theorem elapsed_rate (a : ℝ) : HasDerivAt elapsed (r a) a :=
  (hasDerivAt_id' a).sub ((hasDerivAt_sin a).const_mul _)

def timeMap : ℝ ≃o ℝ := by
  refine StrictMono.orderIsoOfSurjective elapsed (strictMono_of_deriv_pos ?_) ?_
  · intro a
    rw [(elapsed_rate a).deriv]
    linarith [lower a]
  · intro t
    have h : t ∈ Set.Icc (elapsed (t-1)) (elapsed (t+1)) := by
      constructor <;> unfold elapsed <;>
        linarith [sin_le_one (t+1),neg_one_le_sin (t-1)]
    have cont : Continuous elapsed := continuous_iff_continuousAt.mpr fun a =>
      (elapsed_rate a).continuousAt
    obtain ⟨a,_,ha⟩ := intermediate_value_Icc (by linarith : t-1 ≤ t+1) cont.continuousOn h
    exact ⟨a,ha⟩

theorem time_rate (t : ℝ) : HasDerivAt timeMap.symm (r (timeMap.symm t))⁻¹ t :=
  (elapsed_rate _).of_local_left_inverse timeMap.symm.continuous.continuousAt
    (by linarith [lower (timeMap.symm t)]) (Filter.Eventually.of_forall timeMap.apply_symm_apply)

theorem phase (a : ℝ) : clock (orbit a) = Complex.exp (timeMap a * Complex.I) := by
  have h : unitAt a = Complex.exp (a * Complex.I) := by
    apply Complex.ext <;> simp [unitAt]
  rw [clock,extract,mean,show (unitAt a).im = sin a from rfl,h,← Complex.exp_add,
    show timeMap a = elapsed a from rfl,elapsed]
  push_cast
  ring_nf

private theorem gravity (a : ℝ) (i k : Body) :
    field (fun j => (masses j : ℝ)) (orbit a) (.inl (.inr (i,k))) =
      -pos (orbit a) i k / r a ^ 3 := by
  fin_cases i <;> norm_num [field,Fin.sum_univ_three,edgeId,masses,pos,orbit,state] <;> ring

private theorem reciprocal_rate (a : ℝ) (e : Body) :
    r a * field (fun j => (masses j : ℝ)) (orbit a) (.inr e) =
      -( ![1,1,1/2] e * (3/5 * sin a)) / r a ^ 2 := by
  have hp : 0 < r a := by linarith [lower a]
  have eq : radius (unitAt a) = r a := rfl
  fin_cases e <;> norm_num [field,Fin.sum_univ_three,left,right,vel,pos,orbit,state,eq] <;>
    field_simp <;> simp only [unitAt,r] <;> ring

theorem orbit_rate (a : ℝ) :
    HasDerivAt orbit (r a • field (fun j => (masses j : ℝ)) (orbit a)) a := by
  have hp : 0 < r a := by linarith [lower a]
  have dr : HasDerivAt r (3/5*sin a) a := by
    apply (((hasDerivAt_cos a).const_mul (3/5)).const_sub 1).congr_deriv
    ring
  apply hasDerivAt_pi.mpr
  rintro ((⟨i,k⟩|⟨i,k⟩)|e) <;> rw [Pi.smul_apply,smul_eq_mul]
  · rw [field]
    fin_cases k
    · apply (((hasDerivAt_cos a).sub_const (3/5)).const_mul (![-1,0,1] i)).congr_deriv
      change _ = r a * (![-1,0,1] i * (-sin a/r a))
      field_simp
    · apply (((hasDerivAt_sin a).const_mul (4/5)).const_mul (![-1,0,1] i)).congr_deriv
      change _ = r a * (![-1,0,1] i * (4/5*cos a/r a))
      field_simp
    · simp [orbit,state,vel,hasDerivAt_const]
  · rw [gravity]
    fin_cases k
    · apply ((((hasDerivAt_sin a).neg.div dr hp.ne')).const_mul (![-1,0,1] i)).congr_deriv
      change _ = r a * (-(![-1,0,1] i * (cos a-3/5))/r a ^ 3)
      field_simp
      rw [r]
      rw [Pi.neg_apply]
      linear_combination 3 * ![-1,0,1] i * (sin_sq_add_cos_sq a)
    · apply ((((hasDerivAt_cos a).const_mul (4/5)).div dr hp.ne').const_mul
        (![-1,0,1] i)).congr_deriv
      change _ = r a * (-(![-1,0,1] i * (4/5*sin a))/r a ^ 3)
      field_simp
      rw [r]
      ring
    · simp [orbit,state,pos,hasDerivAt_const]
  · rw [reciprocal_rate]
    apply ((hasDerivAt_const a (![(1:ℝ),1,1/2] e)).div dr hp.ne').congr_deriv
    ring

def rotation (h : ℚ) (j : ℕ) := Complex.exp (((2:ℝ)^j * h : ℝ) * Complex.I)

theorem rotation_sq (h : ℚ) (j : ℕ) : rotation h (j+1) = rotation h j ^ 2 := by
  rw [rotation,rotation,pow_two,← Complex.exp_add,pow_succ]
  push_cast
  ring_nf

def path (t : ℝ) := orbit (timeMap.symm t)

theorem rate (t : ℝ) :
    HasDerivAt path (field (fun j => (masses j : ℝ)) (path t)) t := by
  have hp : 0 < r (timeMap.symm t) := by linarith [lower (timeMap.symm t)]
  apply ((orbit_rate _).scomp t (time_rate t)).congr_deriv
  rw [smul_smul,inv_mul_cancel₀ hp.ne',one_smul]
  rfl

theorem cell (h : ℚ) (a : ℝ) :
    ∃ b, clock (orbit b) = rotation h 0 * clock (orbit a) ∧
      BlockLearn.Cell.Arc masses h 4 (orbit a) (orbit b) := by
  let angle (t : ℝ) := timeMap.symm (timeMap a + h*t)
  refine ⟨angle 1,?_,fun t => orbit (angle t),by simp [angle],rfl,?_⟩
  · rw [phase,phase,rotation,← Complex.exp_add]
    simp [angle,add_mul,add_comm]
  intro t _
  refine ⟨by linarith [space (angle t)],?_⟩
  apply ((rate _).scomp t (((hasDerivAt_id' t).const_mul (h:ℝ)).const_add (timeMap a))).congr_deriv
  rw [mul_one]
  rfl

def launch (T : ℚ) (p : ℕ) : Query :=
  ⟨masses,![![-2/5,0,0],![0,0,0],![2/5,0,0]],
    ![![0,-2,0],![0,0,0],![0,2,0]],T,p⟩

private theorem size : BlockLearn.Cell.scale masses ≤ 252 := by
  apply (EndpointPolynomial.scale_le _).trans
  have h : EndpointPolynomial.size masses ≤ 252 := by
    apply le_trans (b := ∑ _ : Coord, (12:ℚ))
    · apply Finset.sum_le_sum
      rintro ((⟨i,k⟩|⟨i,k⟩)|e) _
      · norm_num [EndpointPolynomial.raw,vel,EndpointPolynomial.var,EndpointPolynomial.weight]
      · fin_cases i <;> fin_cases k <;> decide +kernel
      · fin_cases e <;> decide +kernel
    · norm_num [Coord,Physical,Body]
  exact_mod_cast h

theorem safe {T : ℚ} {l : ℕ} (ht : |T| ≤ 2^l) :
    BlockLearn.Cell.Safe masses (T/2^(l+24)) 4 := by
  refine ⟨by norm_num,?_⟩
  push_cast
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^(l+24)),pow_add]
  have h : |(T:ℝ)| ≤ 2^l := by exact_mod_cast ht
  field_simp
  linarith [mul_le_mul_of_nonneg_left size (abs_nonneg (T:ℝ)),show (0:ℝ) < 2^l by positivity]

theorem predict {T : ℚ} {l p d : ℕ} (ht : |T| ≤ 2^l)
    (sub : ∀ x, zone (launch T p) d x → x ∈ Set.range orbit)
    {o : Request.Solver} (ok : Signs.Answers o) :
    let m := l+24
    let t := p+8*m+32
    let q := launch T p
    ∃ e, Hull.trial (job m t (features t)) q (p+8) (restrict (mask q d) o) = some e ∧
      Equations.Relative q e (zone q d) ∧ Correct q.input q.T q.p (fun i => (e.answer i:ℝ)) := by
  intro m t q
  let h := T / 2^m
  apply recover (q := q) (U := rotation h) sub _ _ (safe ht) _ _ _ _ _ _ _ ok
  · intro i
    fin_cases i <;> norm_num [q,launch,masses]
  · intro i j ne
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim |
      norm_num [q,launch,Query.square,Fin.sum_univ_three]
  · have h₀ := sub _ (initial q d)
    obtain ⟨a,ha⟩ := h₀
    exact ⟨ha ▸ regular a,a,ha⟩
  · rintro _ ⟨_,a,rfl⟩
    exact space a
  · rintro _ ⟨_,a,rfl⟩
    rw [extract,unit_norm]
  · intro j
    exact Complex.norm_exp_ofReal_mul_I _
  · exact fun j _ => rotation_sq h j
  · rintro _ ⟨_,a,rfl⟩
    obtain ⟨b,hb,arc⟩ := cell h a
    exact ⟨orbit b,⟨regular b,b,rfl⟩,hb,arc⟩
  · rintro _ _ ⟨_,a,rfl⟩ ⟨_,b,rfl⟩ i
    rw [extract,extract]
    exact decode (unit_norm b) (by change 1/3 ≤ r a; linarith [lower a]) i

end ThreeBody.EndpointDiscovery.Phase.Eccentric

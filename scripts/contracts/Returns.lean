import Endpoints
import ThreeBody.ReturnMesh
import ThreeBody.ReturnPower
import ThreeBody.ReturnShear
import ThreeBody.ReturnTarget

namespace Review
open ThreeBody List

-- A bound on only the whole product would not suffice to skip a digit.
theorem all_runs {R : Type*} [NormedRing R] (l : List (R × R))
    (M ε : ℝ) (hm : 1 ≤ M) (he : 0 ≤ ε)
    (stable : ∀ u, u <:+: l → ‖(u.map Prod.fst).prod‖ ≤ M)
    (close : ∀ x ∈ l, ‖x.1 - x.2‖ ≤ ε)
    (small : 2 * l.length * M * ε ≤ 1) (u : List (R × R)) (part : u <:+: l) :
    ‖(u.map Prod.snd).prod‖ ≤ 2*M ∧
    ‖(u.map Prod.fst).prod - (u.map Prod.snd).prod‖ ≤ 2 * u.length * M^2 * ε :=
  ReturnString.transfer l hm he stable close small u part

-- An internal frame can have a large norm; only the ends are charged.
theorem two_ends {R : Type*} [NormedRing R] (A D P : ℕ → R) (k n : ℕ) (Q : R)
    (step : ∀ i, k ≤ i → i < k+n → A i * P i = P (i+1) * D i)
    (back : P k * Q = 1) (B M : ℝ) (left : ‖P (k+n)‖ ≤ B) (right : ‖Q‖ ≤ B)
    (stable : ‖((range' k n).reverse.map D).prod‖ ≤ M) :
    ‖((range' k n).reverse.map A).prod‖ ≤ B^2*M := by
  have h := (ReturnString.join left stable right).1
  rwa [← ReturnString.frame_run A D P k n step, mul_assoc, back, mul_one] at h

-- No bound on the next denominator, even if the trial rotation is rational.
theorem previous_start (p q r s : ℤ) (hq : 0 < q) (bezout : p*r - q*s = 1)
    (β : ℝ) (near : |(q:ℝ)*β - p| ≤ 1/q) :
    ∀ x : ℝ, ∃ k z : ℤ, 0 ≤ k ∧ k < q ∧ |x - k*β - z| ≤ 2/(q:ℝ) :=
  fun x => ReturnString.cover p q r s hq bezout β x near

-- The unknown maximum must disappear from the conclusion.
theorem tower_budget (W C B F : ℝ) (hw : 0 ≤ W) (hb : 1 ≤ B) (hf : 1 ≤ F)
    (runs : C ≤ F + W / (2*B^2)) (cut : W ≤ max (B^2) (B^2*C)) :
    B*C ≤ 2*F*B ∧ W ≤ (2*F*B)^2 := by
  have h := ReturnString.absorb (ε := 1/(2*B^2)) hw hf (by positivity)
    (by simpa [div_eq_mul_inv, mul_comm] using runs) cut (by
      rw [mul_one_div, div_self (by positivity)])
  exact ⟨by rw [mul_comm]; exact mul_le_mul_of_nonneg_right h.1 (by linarith), h.2.2⟩

open BlockArc BlockCheck ReturnTower

-- The whole matrix word must be controlled at *every* real phase.
-- Only the one-step complex bound is an input to the sampling estimate.
theorem two_copies (A : ℝ → Op) (β : ℝ) (q bits L : ℕ)
    (ext : ReturnMesh.Extension A L) (r B S : ℝ) (hq : 0 < q)
    (hl : 1 ≤ L) (width : r*q ≤ 16) (hs : 1 ≤ S) (hb : 1 ≤ B) (charge : B ≤ 2^bits)
    (a : List ℕ) (len : a.sum = q) (p u v : ℤ) (bez : p*u - q*v = 1)
    (drift : |(q:ℝ)*β-p| ≤ 1/q) (room : 2/(q:ℝ) ≤ r) (per : Function.Periodic A 1)
    (parts : ∀ x, |x| ≤ r → ∀ y ∈ tiles A β x (a++a), Child B y) :
    ∃ grid : Finset ℝ, grid.card ≤ (96*L+1)*(2*(512*(2*bits+4)^2)+1) ∧
      ((∀ t ∈ grid, Check S ((tiles A β t (a++a)).map prod)) →
        ∀ y n, n ≤ q → ‖(word A β y n).prod‖ ≤ 2*B^2*(2*S)) := by
  obtain ⟨grid,ε,card,he,small,sample⟩ := ReturnMesh.finite_mesh β ext hq hl width hs hb charge
  have bound (x : ℝ) : ‖A x‖ ≤ Real.exp L := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (Real.exp_pos _).le
    intro z hz
    have h := (ext.f x).le_of_opNorm_le (ext.bound _ (by simp)) (ReturnMesh.lift z)
    rwa [ext.real,ReturnMesh.lift_norm,ReturnMesh.lift_norm,hz,mul_one] at h
  refine ⟨grid,card,fun checks => ?_⟩
  exact (level per (Real.one_le_exp (by positivity)) bound a len hq p u v bez drift room hb
    (by linarith) he small parts sample (fun t ht => (checks t ht).sound)).1

-- No existence assumption in the certificate direction.
theorem return_signed (q : Query) (z : Answer)
    (pass : ReturnArc.Pass q.input q.T q.p (fun i => (z i:ℝ))) : predicts q z := by
  obtain ⟨x,v,sol,unique,err⟩ := ReturnArc.sound pass
  exact ⟨x,v,(arc ..).mp sol,fun y u g => unique y u ((arc ..).mpr g),(readout ..).mp err⟩

-- No certificate, future state or orbit encoding in the program input.
theorem torus_terminates (q : Query) (s : ReturnTarget.Carrier q.input) (T : ℚ) (p : ℕ) :
    ∃ z, EndpointSquare.run {q with T,p} = some z ∧ predicts {q with T,p} z ∧
      accurate (s.x T) (s.v T) z p := by
  obtain ⟨z,run,⟨x,v,sol,unique,err⟩,acc⟩ := ReturnTarget.finite_search q s T p
  exact ⟨z,run,⟨x,v,(arc ..).mp sol,fun y u g => unique y u ((arc ..).mpr g),
    (readout ..).mp err⟩,(readout ..).mp acc⟩

-- Acceptance without a growth premise, with the precision and
-- all-subproduct budgets written out independently.
theorem checked_power (a b : ReturnPower.Q) (h n p : ℕ) (l : List Op)
    (approx : Forall₂ (fun x y => ‖x-y‖ ≤ 1/2^(n+2*((h+6)*(n+1))+p+2))
      (replicate (2^n) (ReturnPower.real a)) l)
    (ok : ReturnPower.run h ((h+8)*n+(p+1)+5) a n = some b) :
    (∀ u, u <:+: l → ‖u.prod‖ ≤ 2*2^((h+6)*(n+1))) ∧
      ‖ReturnPower.real b - l.prod‖ ≤ 1/2^p :=
  ReturnPower.certified (n := n) (h := h) (p := p) approx ok

theorem power_succeeds (a : ReturnPower.Q) (c k n p : ℕ) (l : List Op)
    (stable : ∀ u, u <:+: l → ‖u.prod‖ ≤ 2^c*(1+u.length:ℝ)^k)
    (approx : Forall₂ (fun x y => ‖x-y‖ ≤ 1/2^(n+2*((c+(n+1)*k+1+6)*(n+1))+p+2))
      (replicate (2^n) (ReturnPower.real a)) l) :
    ∃ b, ReturnPower.run (c+(n+1)*k+1) ((c+(n+1)*k+1+8)*n+(p+1)+5) a n = some b ∧
      ‖ReturnPower.real b - l.prod‖ ≤ 1/2^p :=
  ReturnPower.polynomial_growth (n := n) (p := p) stable approx

theorem power_tables (a : ReturnPower.Q) (h n w t : ℕ)
    (small : ∀ ij, BlockLearn.Bits t (a ij)) :
    ReturnPower.volume h w a n ≤ (n+1)*(441*(4*(t+24+2*h+3*w)+7)) :=
  ReturnPower.volume_le h w n t a small

-- One fixed analytic periodic operator family for all rotation rates.
theorem drift_is_insufficient :
    ∃ A : ℝ → Op, Function.Periodic A 1 ∧ (∀ x, AnalyticAt ℝ A x) ∧
      (∀ β x n l, l <:+: word A β x n → ‖l.prod‖ ≤ 1 + (l.length:ℝ)) ∧
      ∀ d : ℕ, 24 ≤ d → ∀ β : ℝ, 1 ≤ d^2*β → d^2*β ≤ 2 →
        (2*d:ℝ)*|β| ≤ 4/d ∧
        ∀ P : Op, ∃ u, u <:+: word A β 0 (d+d) ∧ u.length = d ∧ 1 ≤ ‖u.prod - P‖ :=
  ⟨ReturnShear.A,ReturnShear.periodic,ReturnShear.analytic,ReturnShear.growth,
    fun d hd β lo hi => ⟨(ReturnShear.separated d hd β lo hi).1,
      ReturnShear.obstruction d hd β lo hi⟩⟩

end Review

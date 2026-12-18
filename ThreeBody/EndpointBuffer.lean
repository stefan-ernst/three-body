module

public import ThreeBody.EndpointConstraint
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! TB-105. Thicken coarse domains independently of the accuracy of
the fine relations. A second derivative estimate on the outer collar
controls a chord from the inner collar, not from its outer boundary. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointBuffer
open Set Metric EndpointConstraint

section Metric
variable {X : Type*} [MetricSpace X]

def band (D : Set X) (r : ℝ) : Set X :=
  {x | ∃ a ∈ D, dist x a ≤ r}

theorem room {D : Set X} {r h : ℝ} {x : X} (hx : x ∈ band D r) (hh : h ≤ r) :
    closedBall x h ⊆ band D (2*r) := by
  obtain ⟨a,ha,da⟩ := hx
  intro y hy
  exact ⟨a,ha,(dist_triangle y x a).trans (by linarith [mem_closedBall.mp hy])⟩

/-- A coarse point may be off the physical leaf. Only the auxiliary
map `A` needs a gain between it and the nearby starting point. -/
theorem children {D P : Set X} {A : X → X} {L r s ε : ℝ} {x y : X}
    (nest : P ⊆ D) (mid : MapsTo A P D) (hl : 1 ≤ L)
    (hs : 0 ≤ s) (scale : 4*L*s ≤ r) (fine : ε ≤ r/4)
    (hx : x ∈ band P (2*s)) (hy : dist y (A x) ≤ 2*ε)
    (gain : ∀ a ∈ P, dist x a ≤ 2*s → dist (A x) (A a) ≤ L * dist x a) :
    x ∈ band D r ∧ y ∈ band D r := by
  obtain ⟨a,ha,da⟩ := hx
  refine ⟨⟨a,nest ha,by nlinarith⟩, ⟨A a,mid ha,?_⟩⟩
  have b := (gain a ha da).trans (mul_le_mul_of_nonneg_left da (zero_le_one.trans hl))
  linarith [dist_triangle y (A x) (A a)]

/-- A displaced sample can still be used as a root of the fine
learner. The two displacements share the coarse reserve. -/
theorem sample {D W : Set X} {r ρ : ℝ} {x y : X} (margin : band D ρ ⊆ W)
    (small : 4*r ≤ ρ) (hx : x ∈ band D (2*r)) (hy : dist y x ≤ ρ/2) : y ∈ W := by
  obtain ⟨a,ha,da⟩ := hx
  exact margin ⟨a,ha,by linarith [dist_triangle y x a]⟩
end Metric

section Quotient
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The available tube and the value error can both shrink with `d`.
Only the ratio enters the noise term. `a` is the noisy difference,
`v` the true derivative and `b` the exact difference. -/
theorem first_jet {a b v : F} {d k ε B q : ℝ} (hd : 0 < d) (hk : 0 < k)
    (samples : ‖a-b‖ ≤ 4*d*ε)
    (bend : ‖b - (d*k) • v‖ ≤ B*(d*k)*(d*k))
    (relative : 8*ε ≤ q*k) (scale : 2*B*(d*k) ≤ q) :
    ‖(d*k)⁻¹ • a - v‖ ≤ q := by
  have h := mul_pos hd hk
  have eq : (d*k) • ((d*k)⁻¹ • a - v) = a - (d*k) • v := by
    rw [smul_sub,smul_smul,mul_inv_cancel₀ h.ne',one_smul]
  apply le_of_mul_le_mul_left _ h
  have scaled := congrArg norm eq
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos h] at scaled
  rw [scaled]
  refine (norm_sub_le_norm_sub_add_norm_sub _ b _).trans ?_
  linarith [mul_le_mul_of_nonneg_left relative hd.le,
    mul_le_mul_of_nonneg_right scale h.le]
end Quotient

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Directional tests on one full ball certify the operator norm at
its center. Nothing is differentiated on the boundary of a fit. -/
theorem reset_ball {f : E → F} {D : E → E →L[ℝ] F}
    {H : E → E →L[ℝ] (E →L[ℝ] F)} {x : E} {h M B L δ : ℝ}
    (hh : 0 < h) (hm : 0 ≤ M) (hb : 0 ≤ B)
    (smooth : ∀ y ∈ closedBall x h, HasFDerivAt f (D y) y ∧ HasFDerivAt D (H y) y)
    (size : ∀ y ∈ closedBall x h, ‖H y‖ ≤ B)
    (gain : ∀ v : E, ‖v‖ = 1 → ‖f (x + h • v) - f x‖ ≤ L*h + δ)
    (budget : L*h + δ + B*h*h ≤ M*h) : ‖D x‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hm fun v hv => ?_
  let z (t : ℝ) := x + t • v
  have inside (t : ℝ) (ht : t ∈ Icc 0 h) : z t ∈ closedBall x h := by
    simpa [z,mem_closedBall,dist_eq_norm,norm_smul,hv,abs_of_nonneg ht.1] using ht.2
  have dz (t : ℝ) : HasDerivAt z v t := ((hasDerivAt_id' t).smul_const v).const_add x
    |>.congr_deriv (one_smul ℝ v)
  have df (t : ℝ) (ht : t ∈ Icc 0 h) : HasDerivAt (fun u => f (z u)) (D (z t) v) t :=
    (smooth _ (inside t ht)).1.comp_hasDerivAt t (dz t)
  have bend (t : ℝ) (ht : t ∈ Icc 0 h) : ‖D (z t) v - D (z 0) v‖ ≤ B*h := by
    have b := (convex_closedBall x h).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y hy => (smooth y hy).2.hasFDerivWithinAt) size (mem_closedBall_self hh.le) (inside t ht)
    have d := mem_closedBall.mp (inside t ht)
    rw [dist_eq_norm] at d
    have est := (D (z t) - D x).le_opNorm v
    rw [hv,mul_one] at est
    simpa [z] using est.trans (b.trans (mul_le_mul_of_nonneg_left d hb))
  simpa [z] using reset hh df bend (by simpa [z] using gain v hv) budget

/-- `D` are the coarse sets. A curvature bound on both children and
the chain rule suffice on the outer band. The chord resets only on
the inner band. The admitted middle, not an unknown path, is tested. -/
theorem propagate {m : ℕ} {D : ℕ → Set E} {r B : ℕ → ℝ} {A : ℕ → E → E}
    {S : ℕ → E → E → Prop} {J : ℕ → E → E →L[ℝ] E}
    {H : ℕ → E → E →L[ℝ] (E →L[ℝ] E)} {c : ℕ → E → ℝ} {M L h δ : ℝ}
    (hm : 1 ≤ M) (hh : 0 < h) (rad : ∀ j ≤ m, h ≤ r j)
    (pos : ∀ j ≤ m, 0 ≤ B j) (scale : ∀ j < m, B (j+1) = 3*M^2*B j)
    (budget : ∀ j ≤ m, L*h + δ + B j*h*h ≤ M*h)
    (base : ∀ x ∈ band (D 0) (2*r 0), S 0 x (A 0 x) ∧ ‖H 0 x‖ ≤ B 0 ∧ c 0 x ≤ (B 0)^2)
    (first : ∀ j < m, band (D (j+1)) (2*r (j+1)) ⊆ band (D j) (r j))
    (middle : ∀ j < m, ∀ x ∈ band (D (j+1)) (2*r (j+1)), ∀ y, S j x y → y ∈ band (D j) (r j))
    (join : ∀ j < m, ∀ x ∈ band (D (j+1)) (2*r (j+1)), ∀ y z,
      S j x y → S j y z → S (j+1) x z)
    (flow : ∀ j < m, ∀ x ∈ band (D (j+1)) (2*r (j+1)), A (j+1) x = A j (A j x))
    (chain : ∀ j < m, ∀ x ∈ band (D (j+1)) (2*r (j+1)),
      (∀ y ∈ ({x,A j x} : Set E), ‖J j y‖ ≤ M ∧ ‖H j y‖ ≤ B j ∧ c j y ≤ (B j)^2) →
      ‖H (j+1) x‖ ≤ B j*M^2 + M*B j ∧
      c (j+1) x ≤ (B j)^2*M^3 + 3*B j*B j*M + M*(B j)^2)
    (smooth : ∀ j ≤ m, ∀ x ∈ band (D j) (2*r j),
      HasFDerivAt (A j) (J j x) x ∧ HasFDerivAt (J j) (H j x) x)
    (pairs : ∀ j ≤ m, ∀ x ∈ band (D j) (r j), ∀ v : E, ‖v‖ = 1 →
      ∀ y z, S j (x+h • v) y → S j x z → ‖y-z‖ ≤ L*h + δ) :
    ∀ j ≤ m, (∀ x ∈ band (D j) (2*r j), S j x (A j x) ∧ ‖H j x‖ ≤ B j ∧ c j x ≤ (B j)^2) ∧
      (∀ x ∈ band (D j) (r j), ‖J j x‖ ≤ M) := by
  have finish (j : ℕ) (hj : j ≤ m)
      (outer : ∀ x ∈ band (D j) (2*r j), S j x (A j x) ∧ ‖H j x‖ ≤ B j ∧ c j x ≤ (B j)^2)
      (x : E) (hx : x ∈ band (D j) (r j)) : ‖J j x‖ ≤ M := by
    have sub := room hx (rad j hj)
    apply reset_ball hh (zero_le_one.trans hm) (pos j hj) (fun y hy => smooth j hj y (sub hy))
      (fun y hy => (outer y (sub hy)).2.1) _ (budget j hj)
    intro v hv
    exact pairs j hj x hx v hv _ _ (outer _ (sub (by
      simp [mem_closedBall,dist_eq_norm,norm_smul,hv,abs_of_pos hh]))).1
      (outer _ (sub (mem_closedBall_self hh.le))).1
  intro j hj
  induction j with
  | zero => exact ⟨base,finish 0 hj base⟩
  | succ j ih =>
    have lt : j < m := hj
    obtain ⟨out,inner⟩ := ih lt.le
    have prev (y : E) (hy : y ∈ band (D j) (r j)) :=
      out y (room hy (rad j lt.le) (mem_closedBall_self hh.le))
    suffices next : ∀ x ∈ band (D (j+1)) (2*r (j+1)), S (j+1) x (A (j+1) x) ∧
        ‖H (j+1) x‖ ≤ B (j+1) ∧ c (j+1) x ≤ (B (j+1))^2 from
      ⟨next,finish _ hj next⟩
    intro x hx
    have a := first j lt hx
    have b := middle j lt x hx _ (prev x a).1
    have both (y : E) (hy : y ∈ ({x,A j x} : Set E)) : y ∈ band (D j) (r j) := by
      rcases hy with rfl | h
      · exact a
      · exact (Set.mem_singleton_iff.mp h).symm ▸ b
    have est := chain j lt x hx fun y hy =>
      ⟨inner y (both y hy),(prev y (both y hy)).2⟩
    rw [flow j lt x hx,scale j lt]
    exact ⟨join j lt x hx _ _ (prev x a).1 (prev _ b).1,
      double (pos j lt.le) hm est.1 est.2⟩

end ThreeBody.EndpointBuffer

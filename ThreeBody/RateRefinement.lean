module

public import ThreeBody.PlanetaryBlocks
public import ThreeBody.MatchedRates
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-160 / R17c. An approximate adjoint is enough for all orders
of a correction. The auxiliary complex variable is not physical time.
The intended Banach space consists of continuous paths on a fixed interval. -/
@[expose] public noncomputable section
namespace ThreeBody.RateRefinement
open Set Metric PlanetaryBlocks
open scoped NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `J` integrates from zero, `D = 1-PQ`, `A = Q' + Q F'_w`,
`b` is the constant path `Q(0)e₀`. `N` includes the launch
profile's differential defect but omits the subtracted linear term. -/
def update (D P Q J A : E →L[ℂ] E) (b : E) (N : ℂ × E → E) (u : ℂ × E) :=
  u.1 • (D u.2 + P (b + J (A u.2 + Q (N u))))

theorem bound {D P Q J A : E →L[ℂ] E} {b : E} {N : ℂ × E → E}
    {R d M H ε δ B : ℝ}
    (hd : ‖D‖ ≤ d) (hp : ‖P‖ ≤ M) (hq : ‖Q‖ ≤ M)
    (hj : ‖J‖ ≤ H) (ha : ‖A‖ ≤ ε) (hb : ‖b‖ ≤ M*δ)
    (hn : ∀ u : ℂ × E, ‖u.1‖ ≤ 2 → ‖u.2‖ ≤ 4*R → ‖N u‖ ≤ B)
    (test : 2*(d*(4*R) + M*(M*δ + H*(ε*(4*R)+M*B))) ≤ R/4)
    (u : ℂ × E) (hz : ‖u.1‖ ≤ 2) (hx : ‖u.2‖ ≤ 4*R) :
    ‖update D P Q J A b N u‖ ≤ R/4 := by
  have lin (L : E →L[ℂ] E) {a : ℝ} (h : ‖L‖ ≤ a) (v : E) {l : ℝ} (hv : ‖v‖ ≤ l) :
      ‖L v‖ ≤ a*l :=
    (L.le_of_opNorm_le h v).trans (mul_le_mul_of_nonneg_left hv ((norm_nonneg _).trans h))
  unfold update
  rw [norm_smul]
  refine le_trans ?_ test
  refine mul_le_mul hz ((norm_add_le ..).trans (add_le_add (lin _ hd _ hx)
    (lin _ hp _ ?_))) (norm_nonneg _) (by norm_num)
  refine (norm_add_le ..).trans (add_le_add hb (lin _ hj _ ?_))
  exact (norm_add_le ..).trans (add_le_add (lin _ ha _ hx) (lin _ hq _ (hn u hz hx)))

/-- At parameter one the integral equation is exact; no exact
inverse or derivative of the approximate forward frame is used. -/
theorem integral_iff (P Q J A : E →L[ℂ] E) (b : E) (N : ℂ × E → E)
    (inj : Function.Injective P) (e : E) :
    update (1-P*Q) P Q J A b N (1,e) = e ↔
    Q e = b + J (A e + Q (N (1,e))) := by
  simp only [update, one_smul, sub_apply, one_apply_eq_self, mul_apply_eq_comp]
  constructor
  · intro h
    apply inj
    exact add_left_cancel ((sub_add_cancel e (P (Q e))).trans h.symm)
  · intro h
    rw [← h, sub_add_cancel]

variable {F : ℂ × E → E} {R : ℝ}

def stage (F : ℂ × E → E) : ℕ → ℂ → E
  | 0, _ => 0
  | j+1, z => F (z, stage F j z)

private theorem shrink (hr : 0 < R)
    (hol : ∀ u : ℂ × E, ‖u.1‖ ≤ 2 → ‖u.2‖ ≤ 4*R → DifferentiableAt ℂ F u)
    (size : ∀ u : ℂ × E, ‖u.1‖ ≤ 2 → ‖u.2‖ ≤ 4*R → ‖F u‖ ≤ R/4)
    (x y : E) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    dist (F (1,x)) (F (1,y)) ≤ 1/2 * dist x y := by
  have near (v : E) (hv : v ∈ ball y (3*R)) : ‖v‖ ≤ 4*R := by
    rw [mem_ball, dist_eq_norm_sub] at hv
    linarith [norm_sub_norm_le v y]
  have h : DifferentiableOn ℂ (fun v => F (1,v)) (ball y (3*R)) := by
    intro v hv
    exact ((hol (1,v) (by simp) (near v hv)).comp v
      (f := fun w => ((1:ℂ),w)) (by fun_prop)).differentiableWithinAt
  have step := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := R/2) (z := x) h
    (by
      intro v hv
      rw [mem_closedBall, dist_eq_norm_sub]
      refine (norm_sub_le ..).trans ?_
      linarith [size (1,v) (by change ‖(1:ℂ)‖ ≤ 2; norm_num) (near v hv),
        size (1,y) (by change ‖(1:ℂ)‖ ≤ 2; norm_num) (by change ‖y‖ ≤ _; linarith)])
    (by rw [mem_ball, dist_eq_norm_sub]; linarith [norm_sub_le x y])
  exact step.trans (mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (by positivity)).mpr (by linarith)) dist_nonneg)

/-- The degree below `n` of the `n`th finite iterate suffices. The
geometric iteration error and the Cauchy error are charged separately. -/
theorem refine_disk [CompleteSpace E] (hr : 0 < R)
    (hol : ∀ u : ℂ × E, ‖u.1‖ ≤ 2 → ‖u.2‖ ≤ 4*R → DifferentiableAt ℂ F u)
    (size : ∀ u : ℂ × E, ‖u.1‖ ≤ 2 → ‖u.2‖ ≤ 4*R → ‖F u‖ ≤ R/4) :
    ∃ e : E, ‖e‖ ≤ R ∧ F (1,e) = e ∧
      ∀ n : ℕ, ‖(∑ j ∈ Finset.range n, coeff (stage F n) j) - e‖ ≤ 3*R/2^n := by
  let s := closedBall (0:E) R
  let f := fun x => F (1,x)
  have inside {v : E} (hv : v ∈ s) : ‖v‖ ≤ R := by simpa [s,mem_closedBall] using hv
  have self : MapsTo f s s := by
    intro v hv
    rw [mem_closedBall, dist_zero_right]
    exact (size (1,v) (by change ‖(1:ℂ)‖ ≤ 2; norm_num)
      (by change ‖v‖ ≤ _; linarith [inside hv])).trans (by linarith)
  have ctr : ContractingWith (1/2 : ℝ≥0) (self.restrict f s s) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (f x) (f y) ≤ ((1/2 : ℝ≥0) : ℝ) * dist (x:E) (y:E)
    simpa [f] using shrink hr hol size x y (inside x.property) (inside y.property)
  obtain ⟨e,he,fix,_,_⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete self ctr (mem_closedBall_self hr.le) (edist_ne_top _ _)
  have eq : F (1,e) = e := fix
  have disk (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 2) :
      ‖stage F n z‖ ≤ R ∧ DifferentiableAt ℂ (stage F n) z := by
    induction n with
    | zero => exact ⟨by simpa [stage] using hr.le, differentiableAt_const _⟩
    | succ n ih =>
      have small : ‖stage F n z‖ ≤ 4*R := by linarith [ih.1]
      exact ⟨(size (z,stage F n z) hz small).trans (by linarith),
        (hol (z,stage F n z) hz small).comp z (differentiableAt_id.prodMk ih.2)⟩
  have err (n : ℕ) : dist (stage F n 1) e ≤ R/2^n := by
    induction n with
    | zero => simpa [stage] using inside he
    | succ n ih =>
      have h := shrink hr hol size _ e (disk n 1 (by norm_num)).1 (inside he)
      rw [eq] at h
      refine h.trans ((mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_)
      rw [pow_succ]
      ring
  refine ⟨e,inside he,eq,fun n => ?_⟩
  have diff : DifferentiableOn ℂ (stage F n) (closedBall 0 2) := by
    intro z hz
    exact (disk n z (by simpa [mem_closedBall] using hz)).2.differentiableWithinAt
  have t := normal_tail (diff.mono closure_ball_subset_closedBall).diffContOnCl
    (fun z hz => (disk n z (by simpa [mem_sphere] using (mem_sphere.mp hz).le)).1) n
  have h := err n
  rw [dist_eq_norm_sub] at h
  exact (norm_sub_le_norm_sub_add_norm_sub _ (stage F n 1) _).trans
    ((add_le_add t h).trans_eq (by ring))

/-- A single set of operator bounds works for every requested order. -/
theorem refine_frame [CompleteSpace E] {P Q J A : E →L[ℂ] E} {b : E} {N : ℂ × E → E}
    {d M H ε δ B : ℝ} (hr : 0 < R) (inj : Function.Injective P)
    (hd : ‖1-P*Q‖ ≤ d) (hp : ‖P‖ ≤ M) (hq : ‖Q‖ ≤ M)
    (hj : ‖J‖ ≤ H) (ha : ‖A‖ ≤ ε) (hb : ‖b‖ ≤ M*δ)
    (hn : ∀ u : ℂ × E, ‖u.1‖ ≤ 2 → ‖u.2‖ ≤ 4*R →
      DifferentiableAt ℂ N u ∧ ‖N u‖ ≤ B)
    (test : 2*(d*(4*R) + M*(M*δ + H*(ε*(4*R)+M*B))) ≤ R/4) :
    ∃ e : E, ‖e‖ ≤ R ∧ Q e = b + J (A e + Q (N (1,e))) ∧
      ∀ n : ℕ, ‖(∑ j ∈ Finset.range n,
        coeff (stage (update (1-P*Q) P Q J A b N) n) j) - e‖ ≤ 3*R/2^n := by
  have hol (u : ℂ × E) (hz : ‖u.1‖ ≤ 2) (hx : ‖u.2‖ ≤ 4*R) :
      DifferentiableAt ℂ (update (1-P*Q) P Q J A b N) u := by
    have := (hn u hz hx).1
    unfold update
    fun_prop
  obtain ⟨e,he,fix,acc⟩ := refine_disk hr hol
    (bound hd hp hq hj ha hb (fun u z x => (hn u z x).2) test)
  exact ⟨e,he,(integral_iff P Q J A b N inj e).mp fix,acc⟩

/-- Factoring out a nearby rate leaves a cubic. After `j` derivatives
the Taylor length is `4-j` and the prefactor gains `j` small factors.
Here `v = i Δ`, `u = v t` and `a = H |Δ|` with `H ≥ 1`. -/
theorem snap {v u : ℂ} {a : ℝ} (hv : ‖v‖ ≤ a) (hu : ‖u‖ ≤ a) (ha : a ≤ 1)
    {j : ℕ} (hj : j ≤ 2) :
    ‖v^j * (Complex.exp u - ∑ k ∈ Finset.range (4-j), u^k / k.factorial)‖ ≤ 2*a^4 := by
  have pos := (norm_nonneg _).trans hu
  have tail := Complex.exp_bound' (x := u) (n := 4-j) (by
    rw [div_le_iff₀ (by positivity)]
    have : (3:ℝ) ≤ ((4-j).succ : ℝ) := by exact_mod_cast (show 3 ≤ (4-j).succ by omega)
    linarith)
  have hf : (1:ℝ) ≤ ((4-j).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (4-j)
  rw [norm_mul, norm_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hv j) tail (norm_nonneg _)
    (by positivity)).trans ?_
  calc
    _ ≤ a^j * (a^(4-j) / 1 * 2) := by gcongr
    _ = 2*a^4 := by
      rw [div_one, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : j ≤ 4), mul_comm]

/-- Counting sums of up to `m` seed rates needs no separation and no
independence of the generators. The zero rate can pad shorter sums. -/
theorem sums {𝕜 : Type} [CommRing 𝕜] [DecidableEq 𝕜] {r m L : ℕ} (g : Fin r → 𝕜) (s : Finset 𝕜)
    (rep : ∀ x ∈ s, ∃ k : Fin m → Fin r → ℤ,
      (∀ i j, |k i j| ≤ L) ∧ x = ∑ i, ∑ j, (k i j : 𝕜)*g j) :
    s.card ≤ (2*m*L+1)^r := by
  let box := Fintype.piFinset fun _ : Fin r => Finset.Icc (-(↑(m*L):ℤ)) (↑(m*L):ℤ)
  let val := fun k : Fin r → ℤ => ∑ j, (k j : 𝕜)*g j
  have sub : s ⊆ box.image val := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := rep x hx
    refine Finset.mem_image.mpr ⟨fun j => ∑ i, k i j, ?_, ?_⟩
    · apply Fintype.mem_piFinset.mpr
      intro j
      apply Finset.mem_Icc.mpr
      apply abs_le.mp
      exact (Finset.abs_sum_le_sum_abs ..).trans
        ((Finset.sum_le_sum (fun i _ => hk i j)).trans_eq (by simp))
    · simp only [val, Int.cast_sum, Finset.sum_mul]
      exact Finset.sum_comm
  refine ((Finset.card_le_card sub).trans Finset.card_image_le).trans_eq ?_
  simp only [box, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Int.card_Icc]
  congr 1
  rw [mul_assoc]
  omega

end ThreeBody.RateRefinement

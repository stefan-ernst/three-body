import Direct
import ThreeBody.PointResponse
import ThreeBody.PointGrid
import ThreeBody.LagBand
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Review.PointPrediction
open ThreeBody BlockCheck BlockLearn Filter Set Metric

section Column
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

-- A is the adjoint defect, not the field Jacobian. Only the
-- initial value b = Q(0)e₀ depends on the perturbed coordinate.
private def pass (P Q J A : E →L[ℂ] E) (b c : E) (N : ℂ × E → E)
    (ξ z : ℂ) : ℕ → E
  | 0 => 0
  | n+1 =>
    let v := pass P Q J A b c N ξ z n
    z • ((1-P*Q) v + P (b + ξ • c + J (A v + Q (N (z,v)))))

private theorem pass_eq (P Q J A : E →L[ℂ] E) (b c : E) (N : ℂ × E → E)
    (ξ z : ℂ) (n : ℕ) : pass P Q J A b c N ξ z n =
      RateRefinement.stage (RateRefinement.update (1-P*Q) P Q J A (b + ξ • c) N) n z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pass,RateRefinement.stage,ih]; rfl

theorem column [CompleteSpace E] (P Q J A : E →L[ℂ] E) (b c : E) (N : ℂ × E → E)
    {R ρ d M H ε δ B : ℝ} (hr : 0 < R) (hρ : 0 < ρ) (room : 2*M^2*ρ ≤ R/8)
    (inj : Function.Injective P) (hd : ‖1-P*Q‖ ≤ d) (hp : ‖P‖ ≤ M) (hq : ‖Q‖ ≤ M)
    (hj : ‖J‖ ≤ H) (ha : ‖A‖ ≤ ε) (hb : ‖b‖ ≤ M*δ) (hc : ‖c‖ ≤ M)
    (origin : AnalyticAt ℂ N (0,0))
    (hn : ∀ u : ℂ × E, ‖u.1‖ ≤ 2 → ‖u.2‖ ≤ 4*R →
      DifferentiableAt ℂ N u ∧ ‖N u‖ ≤ B)
    (test : 2*(d*(4*R) + M*(M*δ + H*(ε*(4*R)+M*B))) ≤ R/8) :
    let approx := fun (n : ℕ) (ξ : ℂ) => ∑ j ∈ Finset.range n,
      (j.factorial : ℂ)⁻¹ • iteratedDeriv j (fun z => pass P Q J A b c N ξ z n) 0
    ∃ e : ℂ → E, (∀ ξ ∈ ball (0:ℂ) ρ, ‖e ξ‖ ≤ R ∧
      Q (e ξ) = b + ξ • c + J (A (e ξ) + Q (N (1,e ξ))) ∧
      ∀ n, ‖approx n ξ - e ξ‖ ≤ 3*R/2^n) ∧
      DifferentiableOn ℂ e (ball 0 ρ) ∧ ‖deriv e 0‖ ≤ 2*R/ρ ∧
      ∀ n, ‖deriv (approx n) 0 - deriv e 0‖ ≤ 6*R/2^n/ρ := by
  simp only [pass_eq]
  exact PointResponse.response P Q J A b c N hr hρ room inj hd hp hq hj ha hb hc origin hn test

theorem real_rates {m L : ℕ} (g : Fin 5 → ℝ) (s : Finset ℝ)
    (rep : ∀ x ∈ s, ∃ k : Fin m → Fin 5 → ℤ,
      (∀ i j, |k i j| ≤ L) ∧ x = ∑ i, ∑ j, (k i j : ℝ)*g j) :
    s.card ≤ (2*m*L+1)^5 := RateRefinement.sums g s rep
end Column

-- TB-225. Independent input syntax, with actual signed integrals.
-- Weight bounds factors and primitives on an expanded product.
-- There is deliberately no bound on the number of summands.
inductive Recipe (L : ℕ) where
  | const (z : ℂ)
  | seed (k : Fin 5 → ℤ) (j : ℕ) (labels : ∀ i, |k i| ≤ L) (degree : j ≤ 1)
  | sum (x y : Recipe L)
  | product (x y : Recipe L)
  | integral (x : Recipe L)

namespace Recipe
variable {L : ℕ}

def weight : Recipe L → ℕ
  | .const _ => 0
  | .seed .. => 1
  | .sum x y => max x.weight y.weight
  | .product x y => x.weight + y.weight
  | .integral x => x.weight + 1

def value (g : Fin 5 → ℝ) : Recipe L → ℝ → ℂ
  | .const z, _ => z
  | .seed k j _ _, t => (t:ℂ)^j * Complex.exp
      (Complex.I * ((∑ i, (k i:ℝ) * g i : ℝ):ℂ) * t)
  | .sum x y, t => x.value g t + y.value g t
  | .product x y, t => x.value g t * y.value g t
  | .integral x, t => ∫ u in (0:ℝ)..t, x.value g u

theorem band (g : Fin 5 → ℝ) (x : Recipe L) :
    LagBand.Band g (x.weight*L) x.weight (x.value g) := by
  induction x with
  | const z => exact .const z
  | seed k j hk hj =>
    rw [weight,one_mul]
    exact .atom hk hj
  | sum x y a b =>
    have l := le_max_left x.weight y.weight
    have r := le_max_right x.weight y.weight
    exact (a.mono (Nat.mul_le_mul_right L l) l).add (b.mono (Nat.mul_le_mul_right L r) r)
  | product x y a b =>
    rw [weight,add_mul]
    exact a.mul b
  | integral x a =>
    rw [weight]
    exact a.integral.mono (Nat.mul_le_mul_right _ (Nat.le_succ _)) le_rfl

/-- Includes products of primitives and integrals of products, with
one real dictionary before all expressions, shifts and cut levels. -/
theorem rows (g : Fin 5 → ℝ) (L n : ℕ) {σ H : ℝ} (hs : |σ| ≤ 1) (hh : 0 ≤ H) :
    ∃ a : Fin (2*(n+1)*(2*(n*L)+1)^5) → ℝ → ℝ,
      ∀ x : Recipe L, x.weight ≤ n → ∀ (f : ℝ → ℝ) (ε : ℝ),
      (∀ t, |t| ≤ H → |f t - (x.value g t).re| ≤ ε) →
      ∀ j : ℕ, ∃ w : Fin (2^j) → Fin (2*(n+1)*(2*(n*L)+1)^5) → ℝ,
      let D := H/2^j
      ∀ i v, v ∈ Icc 0 D → |f (σ*(i.val*D+v)) - ∑ l, w i l * a l v| ≤ ε := by
  obtain ⟨a,ok⟩ := LagBand.aligned g (n*L) n hh hs
  exact ⟨a,fun x hx => ok _ ((band g x).mono (Nat.mul_le_mul_right _ hx) hx)⟩
end Recipe

/-- The branch budget is a premise only on the finite *values* of
the correction iterates. No spectral representation of the derivative
or coefficients varying smoothly in the initial defect is assumed. -/
theorem correction_rows {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (P Q J A : E →L[ℂ] E) (b c : E) (N : ℂ × E → E)
    {R ρ d M H ε δ B : ℝ} (hr : 0 < R) (hρ : 0 < ρ) (room : 2*M^2*ρ ≤ R/8)
    (inj : Function.Injective P) (hd : ‖1-P*Q‖ ≤ d) (hp : ‖P‖ ≤ M) (hq : ‖Q‖ ≤ M)
    (hj : ‖J‖ ≤ H) (ha : ‖A‖ ≤ ε) (hb : ‖b‖ ≤ M*δ) (hc : ‖c‖ ≤ M)
    (origin : AnalyticAt ℂ N (0,0))
    (hn : ∀ u : ℂ × E, ‖u.1‖ ≤ 2 → ‖u.2‖ ≤ 4*R →
      DifferentiableAt ℂ N u ∧ ‖N u‖ ≤ B)
    (test : 2*(d*(4*R) + M*(M*δ + H*(ε*(4*R)+M*B))) ≤ R/8)
    (g : Fin 5 → ℝ) (L C loss : ℕ) (guard : max (3*R) (6*R/ρ) ≤ 2^loss)
    (obs : ℝ → E →L[ℂ] ℂ) (bound : ∀ t, |t| ≤ H → ‖obs t‖ ≤ 1)
    (finite : ∀ m : ℕ, ∀ ξ ∈ ball (0:ℂ) ρ, ∃ x : Recipe L, x.weight ≤ C*(m+1) ∧
      ∀ t, |t| ≤ H → x.value g t = obs t (∑ j ∈ Finset.range m,
        (j.factorial : ℂ)⁻¹ • iteratedDeriv j (fun z => pass P Q J A b c N ξ z m) 0)) :
    ∃ e : ℂ → E, DifferentiableOn ℂ e (ball 0 ρ) ∧ ‖deriv e 0‖ ≤ 2*R/ρ ∧
      (∀ ξ ∈ ball (0:ℂ) ρ, ‖e ξ‖ ≤ R ∧
        Q (e ξ) = b + ξ • c + J (A (e ξ) + Q (N (1,e ξ)))) ∧
      ∀ k : ℕ, ∀ σ : ℝ, |σ| ≤ 1 →
      let n := C*(k+loss+1)
      let r := 2*(n+1)*(2*(n*L)+1)^5
      ∃ a : Fin r → ℝ → ℝ, ∀ y : E, y = e 0 ∨ y = deriv e 0 →
        ∀ j : ℕ, ∃ w : Fin (2^j) → Fin r → ℝ,
          let D := H/2^j
          ∀ i v, v ∈ Icc 0 D →
            |(obs (σ*(i.val*D+v)) y).re - ∑ l, w i l * a l v| ≤ 1/2^k := by
  obtain ⟨e,he,de,size,err⟩ :=
    PointResponse.response P Q J A b c N hr hρ room inj hd hp hq hj ha hb hc origin hn test
  refine ⟨e,de,size,fun ξ h => ⟨(he ξ h).1,(he ξ h).2.1⟩,fun k σ hs => ?_⟩
  let m := k+loss
  let n := C*(m+1)
  obtain ⟨a,fit⟩ := LagBand.transfer (E := E) g (n*L) n ((norm_nonneg _).trans hj) hs
  have budget (u : ℝ) (hu : u ≤ 2^loss) : u/2^m ≤ 1/2^k := by
    rw [show m = k+loss from rfl,pow_add]
    exact (div_le_div_of_nonneg_right hu (by positivity)).trans_eq (by field_simp)
  refine ⟨a,fun y hy => fit obs bound (PointResponse.trunc P Q J A b c N m)
    (PointResponse.trunc_hol P Q J A b c N origin m 0) ?_ y _ ?_⟩
  · filter_upwards [ball_mem_nhds (0:ℂ) hρ] with ξ hx
    obtain ⟨x,sz,eq⟩ := finite m ξ hx
    simp only [pass_eq] at eq
    exact ⟨_,(x.band g).mono (Nat.mul_le_mul_right _ sz) sz,eq⟩
  · rcases hy with rfl|rfl
    · exact Or.inl (((he 0 (mem_ball_self hρ)).2.2 m).trans (budget _ (le_max_left .. |>.trans guard)))
    · exact Or.inr ((err m).trans (by rw [div_right_comm]; exact budget _ ((le_max_right ..).trans guard)))

-- The two paper obligations meet at this interface. State alone
-- does not qualify: U includes the independent reciprocal columns.
def narrow (P : Polynomial ℕ) (l : ℕ) (H : ℝ) (f : ℝ → ℝ) :=
  (∀ t ∈ Icc 0 H, |f t| ≤ 2^P.eval l) ∧
  ∀ j k : ℕ, ∃ r ≤ P.eval (l+j+k+1), ∃ (a : Fin r → ℝ → ℝ) (w : Fin (2^j) → Fin r → ℝ),
    let D := H/2^j
    ∀ i v, v ∈ Icc 0 D → |f (i.val*D+v) - ∑ h, w i h * a h v| ≤ 1/2^k

open BlockArc in
def profiles (P : Polynomial ℕ) (l : ℕ) (q : Query) :=
  let σ : ℝ := if q.T < 0 then -1 else 1
  let H := |(q.T : ℝ)|
  ∃ x v, Direct.solves q x v ∧
  let z := fun t => graph (x (σ*t)) (v (σ*t))
  ∃ U : ℝ → Op, U 0 = 1 ∧
    (∀ t ∈ Icc 0 H, HasDerivAt U
      (σ • (fderiv ℝ (field (fun i => (q.m i : ℝ))) (z t) * U t)) t) ∧
    (∀ i, narrow P l H (fun t => z t i)) ∧
    (∀ i j, narrow P l H (fun t => U t (Pi.single j 1) i))

private theorem grow {P : Polynomial ℕ} {l m : ℕ} {q : Query}
    (le : l ≤ m) (h : profiles P l q) : profiles P m q := by
  have widen {H f} (a : narrow P l H f) : narrow P m H f := by
    refine ⟨fun t ht => (a.1 t ht).trans
      (pow_le_pow_right₀ (by norm_num) (Binary.Engine.monotone _ le)),fun j k => ?_⟩
    obtain ⟨r,hr,fit⟩ := a.2 j k
    exact ⟨r,hr.trans (Binary.Engine.monotone _ (by omega)),fit⟩
  obtain ⟨x,v,hx,U,h0,de,size,cols⟩ := h
  exact ⟨x,v,hx,U,h0,de,fun i => widen (size i),fun i j => widen (cols i j)⟩

def center (μ : ℚ) (y : Fin 12 → ℚ) (b : Fin 2) :=
  let u := fun (i : Fin 2) (k : Fin 3) => y (finProdFinEquiv (finProdFinEquiv (b,i),k))
  let a := fun k => -μ * (u 0 k + u 1 k) / (1 + 2*μ)
  ![a,u 0 + a,u 1 + a]

def input (μ : ℚ) (y : Fin 12 → ℚ) (T : ℚ) (p : ℕ) : Query :=
  ⟨![1,μ,μ],center μ y 0,center μ y 1,T,p⟩

def launch (q : Query) :=
  (Binary.Wire.rat.table 3).put q.m ++ ((Binary.Wire.rat.table 3).table 3).put q.x ++
    ((Binary.Wire.rat.table 3).table 3).put q.v

def bits (q : Query) := (launch q).length + q.T.num.natAbs.size + q.T.den.size + 1

-- The learner is a single machine; neither the polynomial nor the mesh
-- nor the witnesses are part of the input. Direct.timed requires a TM2
-- run on the query alone and joint Euclidean accuracy in 18 entries.
theorem grid {μ : ℚ} (hm : 0 < μ) {S : Set PredictionTarget.Relative}
    (pos : 0 < MeasureTheory.volume S) (budgets : ℕ → Polynomial ℕ)
    (physical : ∀ x ∈ S, ∃ b : ℕ, ∀ᶠ B : ℕ in atTop, ∀ y : Fin 12 → ℚ,
      ‖PredictionTarget.flatten x - (fun i => (y i:ℝ))‖ ≤ 1/2^B →
      ∀ T : ℚ, |T| ≤ ((2:ℚ)^B)^2 → ∀ p : ℕ, profiles (budgets b)
        (B + T.num.natAbs.size + T.den.size + 1) (input μ y T p))
    (e : Binary.Engine)
    (learner : ∀ P : Polynomial ℕ, ∃ Q : Polynomial ℕ, ∀ q : Query,
      profiles P (bits q) q → Direct.timed e q (Q.eval (bits q + q.p + 1))) :
    0 < μ ∧ ∃ (a : Fin 12 → ℤ) (η : ℝ) (Q : Polynomial ℕ), 0 < η ∧
    ∀ᶠ B : ℕ in atTop, ∃ mesh G : Finset (Fin 12 → ℚ),
      (∀ y, y ∈ mesh ↔ (∀ i, (y i:ℝ) ∈ Ico (a i:ℝ) (a i+1)) ∧
        (∀ i, ∃ z : ℤ, y i = z / (2:ℚ)^B)) ∧
      mesh.card = (2^B)^12 ∧ G ⊆ mesh ∧ η * ((2:ℝ)^B)^12 ≤ G.card ∧
      ∀ y ∈ G, B ≤ (launch (input μ y 0 0)).length ∧
        ∀ T : ℚ, |T| ≤ ((2:ℚ)^B)^2 → ∀ p : ℕ,
          Direct.timed e (input μ y T p) (Q.eval (bits (input μ y T p) + p + 1)) := by
  obtain ⟨a,b,η,hη,ev⟩ := PointGrid.select μ (fun b B y =>
    ∀ T : ℚ, |T| ≤ ((2:ℚ)^B)^2 → ∀ p : ℕ, profiles (budgets b)
      (B + T.num.natAbs.size + T.den.size + 1) (input μ y T p)) pos physical
  obtain ⟨Q,hQ⟩ := learner (budgets b)
  refine ⟨hm,a,η,Q,hη,ev.mono ?_⟩
  rintro B ⟨G,sub,sz,all⟩
  refine ⟨_,G,fun y => ?_,PredictionTarget.mesh_card a B,sub,sz,fun y hy => ?_⟩
  · rw [PredictionTarget.mem_mesh]
    exact and_congr_left' ⟨fun h i => h i trivial,fun h i _ => h i⟩
  obtain ⟨len,ok⟩ := all y hy
  have word (T : ℚ) (p : ℕ) : launch (input μ y T p) = PointGrid.word μ y := by
    rw [launch,List.append_assoc]; rfl
  refine ⟨by rw [word]; exact len,fun T ht p => hQ _ (grow ?_ (ok T ht p))⟩
  rw [bits,word]
  change B + T.num.natAbs.size + T.den.size + 1 ≤
    (PointGrid.word μ y).length + T.num.natAbs.size + T.den.size + 1
  omega

end Review.PointPrediction

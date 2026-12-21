import Newton
import ThreeBody.EncounterWord
import ThreeBody.EncounterAudit
import ThreeBody.EncounterSignal
import ThreeBody.EncounterRange
import ThreeBody.EncounterBend
import ThreeBody.EncounterOrbit
import ThreeBody.EncounterPrefix
import ThreeBody.EncounterSchedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Review.Encounter
open ThreeBody EncounterWord

-- Consume bits in order by applying the two shears to an arbitrary column.
def applyBit (z : ℚ × ℚ) (b : Bool) : ℚ × ℚ :=
  if b then (z.1,z.2-z.1/6) else (z.1+z.2/6,z.2)

private theorem column (w : List Bool) (z : ℚ × ℚ) :
    w.foldl applyBit z =
      ((run w).a*z.1 + (run w).b*z.2, (run w).c*z.1 + (run w).d*z.2) := by
  induction w generalizing z with
  | nil => simp [run,one]
  | cons b w ih =>
    rw [List.foldl_cons,ih]
    cases b <;> simp [applyBit,run,mul,gen] <;> constructor <;> ring

theorem evaluator (σ : ℕ → Bool) (φ : Formula) (x y : ℚ) :
    (bits (compile σ φ) false).foldl applyBit (x,y) =
      (if truth σ φ then x+y/6 else x, y) := by
  rw [column,correct]
  cases truth σ φ <;> simp [EncounterWord.code,gen,one]
  ring

theorem examples (σ : ℕ → Bool) :
    let f := bits (compile σ (.all 0 (.var 0))) false
    let t := bits (compile σ (.ex 0 (.var 0))) false
    f.length = 3968 ∧ t.length = 4096 ∧
      f.foldl applyBit (0,1) = (0,1) ∧ t.foldl applyBit (0,1) = (1/6,1) := by
  dsimp only
  rw [evaluator,evaluator]
  simp only [compile,truth,Function.update_self]
  decide +kernel

theorem errors (e : ℕ → Fin 2 → ℝ) (seed : Fin 2 → ℝ)
    (A : ℕ → (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
    (P : ℕ → ℕ → (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
    (N : ℕ) (K R d : ℝ) (hk : 0 ≤ K) (hd : 0 ≤ d)
    (start : ‖e 0 - seed‖ ≤ d)
    (step : ∀ i < N, ‖e i‖ ≤ R → ‖e (i+1) - A i (e i)‖ ≤ d)
    (diag : ∀ j ≤ N, ∀ x, P j j x = x)
    (next : ∀ j ≤ N, ∀ i < j, ∀ x, P i j x = P (i+1) j (A i x))
    (bound : ∀ j ≤ N, ∀ i ≤ j, ∀ x, ‖P i j x‖ ≤ K * ‖x‖)
    (small : K * ‖seed‖ + (N+1 : ℝ) * (K*d) ≤ R) :
    ‖e N - P 0 N seed‖ ≤ (N+1 : ℝ) * (K*d) :=
  (EncounterAudit.accumulate e seed A P N K R d hk hd start step diag next bound small N le_rfl).2

theorem units (m : Fin 3 → ℝ) (x v : History) (a b F : ℝ)
    (ha : 0 < a) (hb : 0 < b) (sol : newton m (Set.Icc 0 (b*F)) x v) :
    let y : History := fun t i k => a*x (b*t) i k
    newton (fun i => a^3*b^2*m i) (Set.Icc 0 F) y (fun t i k => a*b*v (b*t) i k) ∧
    distance (y F 0) (y F 1) = a * distance (x (b*F) 0) (x (b*F) 1) :=
  ⟨(equations ..).mp (EncounterAudit.rescale ha hb ((equations ..).mpr sol)),
    EncounterAudit.scale_length _ _ ha⟩

-- D is in the original output units. In F.2 the scaled distance divided
-- by the dyadic threshold lies in [D,2D); for the main theorem it is D.
theorem threshold (V : Bool) (L n : ℕ) (u D D' : ℝ) (r y : ℚ)
    (big : 7 ≤ n) (size : L ≤ n^5) (hr : 0 < r)
    (last : let q := (2:ℝ)^n
            1/2 ≤ (if V then q^12 else q^7)*|u| ∧ (if V then q^12 else q^7)*|u| ≤ 5)
    (physical : 26 ≤ ((2:ℝ)^n)^9 * |u| * D ∧ ((2:ℝ)^n)^9 * |u| * D ≤ 28)
    (ratio : D ≤ D' / r ∧ D' / r ≤ 2*D)
    (approx : let ρ := (2:ℝ)^((L:ℝ)^(1/(5:ℝ)))
              D'/ρ ≤ y ∧ (y:ℝ) ≤ ρ*D') : r < y ↔ V = true := by
  have rp : 0 < (r:ℝ) := by exact_mod_cast hr
  have dp : 0 ≤ D' / r := by linarith [ratio.1,ratio.2]
  have pos : 0 ≤ D' := by simpa using (le_div_iff₀ rp).mp dp
  have f := EncounterAudit.factor size
  obtain ⟨lo,hi⟩ := approx
  rw [div_le_iff₀ (by positivity)] at lo
  have yp : 0 ≤ (y:ℝ) := nonneg_of_mul_nonneg_left (pos.trans lo) (by positivity)
  rw [← Rat.cast_lt (K := ℝ),← one_lt_div rp]
  apply EncounterAudit.readout V (q := (2:ℝ)^n) (u := |u|) (D := D) _ last physical
  · constructor
    · refine ratio.1.trans ?_
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (lo.trans
        ((mul_le_mul_of_nonneg_left f yp).trans_eq (mul_comm ..))) rp.le
    · calc
        _ ≤ (2:ℝ)^n * (D'/r) := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (hi.trans (mul_le_mul_of_nonneg_right f pos)) rp.le
        _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left ratio.2 (by positivity : 0 ≤ (2:ℝ)^n)]
  · exact (show (128:ℝ) ≤ 2^7 by norm_num).trans (pow_le_pow_right₀ (by norm_num) big)

-- TB-178. A chronological cut strictly before the left word. Test it
-- by direct application to arbitrary coordinates, not matrix equality.
theorem cut (σ : Env) (f φ : Formula) (hf : truth σ f = false) :
    ∃ w : List Bool,
      bits (compile σ (.or f φ)) false = w ++ bits (compile σ f) false ∧
      ∀ x y : ℚ, w.foldl applyBit (x,y) =
        (if truth σ φ then x+y/6 else x,y) := by
  obtain ⟨eq,h⟩ := EncounterSignal.incoming σ f φ hf
  refine ⟨_,eq,fun x y => ?_⟩
  rw [column,h]
  cases truth σ φ <;> simp [EncounterWord.code,gen,one]
  ring

theorem windows {N r M : ℕ} (u : ℕ → ℝ) (s a b : Fin N → ℕ)
    (U V : ℕ → Fin r → ℝ) (δ ε g : ℝ)
    (hd : 0 ≤ δ) (he : 0 ≤ ε) (room : ((N:ℝ)+1)*(δ+2*ε) < g)
    (inside : ∀ i j, ∀ t ∈ ({a j,b j} : Finset ℕ), s i+t ∈ Set.Icc 1 M)
    (same : ∀ i j, i ≠ j → |u (s i+a j) - u (s i+b j)| ≤ δ)
    (different : ∀ i, |u (s i+a i) - u (s i+b i) - g| ≤ δ)
    (fit : ∀ x y, x+y ∈ Set.Icc 1 M →
      |(∑ l, U x l * V y l) - u (x+y)| ≤ ε) : N ≤ r := by
  apply EncounterSignal.marker u s a b U V hd he room _ (fun i j t h => fit _ _ (inside i j t h))
  intro i j
  by_cases eq : i = j
  · subst j; simpa using different i
  · simpa [eq] using same i j eq

theorem resolution (φ : Formula) (σ : Env) (θ t u : ℝ) (b : ℚ) (n : ℕ)
    (lo : 1 < θ) (hi : θ < 11/10) (root : 6*(θ-1)*(θ+1)^3 = θ^2)
    (base : |(b:ℝ)-t| ≤ (1/2^(7*n))/256)
    (physical : |u+t - (if truth σ φ then (1+1/θ)^2*(1/2^(7*n)) else 0)|
      ≤ (1/2^(7*n))/256) :
    |(-(b:ℝ)+127/64*(1/2^(7*n))) - u| ≤ 2*(1/2^(7*n)) ∧
      ∀ z : ℚ, |(z:ℝ)-u| ≤ 1/2^(7*n) →
        (7/4*(1/2^(7*n)) < (z:ℝ)+b ↔ truth σ φ = true) := by
  obtain ⟨cheap,hard⟩ := EncounterSignal.one_bit (truth σ φ)
    (by positivity) (EncounterSignal.coefficient lo hi root).2 base physical
  exact ⟨cheap,fun z => hard z⟩

-- TB-181. Use only rational dates, thresholds and distance answers in
-- the decision. The line, center, scales and response are hypotheses.
theorem ranges (φ : Formula) (σ : Env) (X : History)
    (T step cut : ℚ) (answer : ℚ → ℚ) (p : ℕ)
    (A z S M u t k d R : ℝ)
    (ht : 2/3 ≤ t ∧ t ≤ 3/4) (hd : 0 < d) (small : d ≤ 1/128)
    (hk : 7/2 ≤ k ∧ k ≤ 127/32)
    (response : |u+t-(if truth σ φ then k*d else 0)| ≤ d/256)
    (projection : |M-u^2| ≤ d/8) (rounding : |cut/S-(t^2-2*d)| ≤ d/8)
    (scale : 0 < S) (fast : 100*(S*d/32) ≤ A) (center : |z| ≤ 1/4)
    (budget : (1/2^p)*(2*R+1/2^p) ≤ S*d/64)
    (samples : ∀ i ∈ ({1,2,3} : Finset ℚ),
      let date := T-i*step
      let D := distance (X date 0) (X date 1)
      |D| ≤ R ∧ |D^2 - (A*(i-z)^2+S*M)| ≤ S*d/64 ∧
        |(answer date : ℝ)-D| ≤ 1/2^p) :
    let y (i : ℚ) := (answer (T-i*step))^2 - cut
    let a := (y 1 - 2*y 2 + y 3)/2
    let b := y 2 - y 1 - 3*a
    4*a*(y 1-a-b) < b^2 ↔ truth σ φ = true := by
  intro y a b
  obtain ⟨margin,sign⟩ := EncounterRange.separation (truth σ φ)
    ht hd small hk response projection rounding
  have eq : S*M-cut = S*(M-cut/S) := by rw [mul_sub,mul_div_cancel₀ _ scale.ne']
  have room : 18*(S*d/32) ≤ |S*M-cut| := by
    rw [eq,abs_mul,abs_of_pos scale]
    linarith [mul_le_mul_of_nonneg_left margin scale.le,mul_pos scale hd]
  have err (i : ℚ) (hi : i ∈ ({1,2,3} : Finset ℚ)) :
      |(y i : ℝ)-(A*(i-z)^2+(S*M-cut))| ≤ S*d/32 := by
    obtain ⟨bound,model,read⟩ := samples i hi
    obtain ⟨l,h⟩ := abs_le.mp ((EncounterRange.squared bound read).trans budget)
    obtain ⟨l',h'⟩ := abs_le.mp model
    unfold y
    rw [Rat.cast_sub,Rat.cast_pow]
    apply abs_le.mpr
    constructor <;> linarith
  have test := EncounterRange.discriminate (y₁ := y 1) (y₂ := y 2) (y₃ := y 3)
    (by positivity) fast center room (by simpa using err 1 (by simp))
    (by simpa using err 2 (by simp)) (by simpa using err 3 (by simp))
  have result : S*M-cut < 0 ↔ truth σ φ = true := by
    rw [eq,← sign]
    simpa only [mul_zero] using
      (mul_lt_mul_iff_right₀ scale : S*(M-cut/S) < S*0 ↔ M-cut/S < 0)
  unfold b a
  exact_mod_cast test.trans result

theorem minimum (φ : Formula) (σ : Env) (L n : ℕ) (t k D : ℝ)
    (ht : 2/3 ≤ t ∧ t ≤ 3/4) (hk : 7/2 ≤ k ∧ k ≤ 127/32)
    (model : let e := 1/(2:ℝ)^(7*L+7*n)
             |1/2^(7*L+1)-D-(if truth σ φ then k/(2*t)*e else 0)| ≤ e/16) :
    let B := 1/(2:ℚ)^(7*L+1)
    let e := 1/(2:ℚ)^(7*L+7*n)
    |((B-3/2*e : ℚ) : ℝ)-D| ≤ 2*(e:ℝ) ∧
      ∀ y : ℚ, |(y:ℝ)-D| ≤ e → (7/6*e < B-y ↔ truth σ φ = true) := by
  have tp : 0 < 2*t := by linarith [ht.1]
  have size : 7/3 ≤ k/(2*t) ∧ k/(2*t) ≤ 3 := by
    rw [le_div_iff₀ tp,div_le_iff₀ tp]
    constructor <;> linarith [ht.1,ht.2,hk.1,hk.2]
  obtain ⟨cheap,hard⟩ := EncounterRange.window (truth σ φ) (by positivity) size model
  dsimp only
  push_cast
  refine ⟨cheap,fun y hy => ?_⟩
  rw [← Rat.cast_lt (K := ℝ)]
  push_cast
  exact hard y hy

-- TB-183. State the expansions in components, without importing the
-- polynomial used in the proof. Only one physical reading is needed.
theorem single (φ : Formula) (σ : Env) (X : History) (T B : ℚ) (p : ℕ)
    (x y dx dy R D a q b : ℝ)
    (hq : 0 < q) (small : q ≤ 1/10000) (hb : 0 < b) (tiny : b ≤ q^3)
    (radial : |x+2*q+2*q^3/3| ≤ q^3/10000)
    (side : |y+2*q-q^3/3| ≤ q^3/10000)
    (dr : |dx-(if truth σ φ then b*(q/2+q^3/6) else 0)| ≤ b*q^3/10000)
    (ds : |dy-(if truth σ φ then b*(-q/2+q^3/12) else 0)| ≤ b*q^3/10000)
    (ref : R^2 = x^2+y^2) (obs : D^2 = (x+dx)^2+(y+dy)^2)
    (pos : 0 < R+D) (ha : 0 < a)
    (units : distance (X T 0) (X T 1) = a*D)
    (tune : let e := 1/(2:ℝ)^p
            29/10*e*(R+D) ≤ 2*a*b*q^4 ∧ 2*a*b*q^4 ≤ 31/10*e*(R+D))
    (base : |B-a*R| ≤ (1/(2:ℝ)^p)/32) :
    let e := 1/(2:ℚ)^p
    let mid := B-3/2*e
    let d := distance (X T 0) (X T 1)
    |(mid:ℝ)-d| ≤ 2*(e:ℝ) ∧ ∀ z : ℚ, |(z:ℝ)-d| ≤ e → (z < mid ↔ truth σ φ = true) := by
  have model := EncounterBend.drop (truth σ φ) (x := x) (y := y) (dx := dx) (dy := dy)
    hq small hb tiny
    (by convert radial using 2; unfold EncounterBend.arc; ring)
    (by convert side using 2; unfold EncounterBend.arc; ring)
    (by cases h : truth σ φ <;> rw [h] at dr <;> convert dr using 2 <;>
        simp [EncounterBend.arc]; ring)
    (by cases h : truth σ φ <;> rw [h] at ds <;> convert ds using 2 <;>
        simp [EncounterBend.arc]; ring)
  rw [← ref,← obs] at model
  obtain ⟨cheap,hard⟩ := EncounterBend.readout (truth σ φ) ha (by positivity) pos model tune base
  dsimp only
  rw [units]
  push_cast
  refine ⟨cheap,fun z hz => ?_⟩
  rw [← Rat.cast_lt (K := ℝ),← hard z hz]
  push_cast
  constructor <;> intro <;> linarith

-- TB-199. The correction used for prediction is independent
-- of the hidden amplitude, whether or not the impulse has occurred.
theorem signs (σ h b dr dt de : ℝ) (sign : σ^2 = 1)
    (radial : dr = -σ*b/2) (side : dt = σ*b/2)
    (eccentricity : de = -(σ*h)*(h*dt)) :
    2*σ*dt = b ∧ σ*dt+σ*dr = 0 ∧ de = -h^2*b/2 ∧ -h^2*b = 2*de := by
  obtain ⟨x,y,e,m⟩ := EncounterOrbit.impulse (h := h) (b := b) sign
  subst de dr dt
  exact ⟨x,by linarith,e,by linarith⟩

theorem inverse_rate (e s c h b de dM du : ℝ)
    (hh : 0 < h) (hb : 0 ≤ b) (circle : c^2+s^2 = 1)
    (minor : h^2/4 ≤ 1-e^2) (gap : h^2/8 ≤ 1-e*c)
    (shape : |de| ≤ h^2*b) (phase : |dM| ≤ h^3*b)
    (rate : dM = (1-e*c)*du-s*de) : |du| ≤ 10*h*b :=
  EncounterOrbit.anomaly hh hb circle minor gap shape phase (by linarith)

theorem radial_rate (e s c de dM du : ℝ) (circle : c^2+s^2 = 1)
    (elliptic : e^2 < 1)
    (rate : dM = (1-e*c)*du-s*de) :
    |e-c| ≤ 1-e*c ∧
    (1-e*c)*(e*s*du-c*de) = (e-c)*de+e*s*dM :=
  EncounterOrbit.radial circle (by linarith) (by linarith)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem uniform_range (X : History) (T out : ℚ) (p : ℕ)
    (z w y : E) (η A : ℝ) (slack : 0 < η)
    (units : distance (X T 0) (X T 1) = ‖y‖)
    (radius : ‖w‖ ≤ 2+η/4)
    (budget : A ≤ (1-η)*(1/(2:ℝ)^p))
    (response : ∃ k : ℝ, 0 ≤ k ∧ k ≤ A ∧ ‖y-(z+k • w)‖ ≤ η*(1/(2:ℝ)^p)/4)
    (rounding : let e := 1/(2:ℝ)^p
                |(out:ℝ)-‖z+((1-η)*e/2) • w‖| ≤ η*e/4) :
    |(out:ℝ)-distance (X T 0) (X T 1)| ≤ 1/2^p := by
  obtain ⟨k,lo,hi,model⟩ := response
  rw [units]
  exact EncounterOrbit.predict (by positivity) slack ⟨lo,hi.trans budget⟩ radius model rounding

theorem outgoing (X : History) (T B cut : ℚ) (p : ℕ)
    (φ : Formula) (σ : Env) (u w y : E) (A η r : ℝ)
    (units : distance (X T 0) (X T 1) = ‖y‖)
    (ha : 0 < A) (slack : 0 < η) (far : 2*A ≤ r)
    (unit : ‖u‖ = 1) (direction : ‖w+(2:ℝ) • u‖ ≤ η/8)
    (model : ‖y-(r • u+(if truth σ φ then A else 0) • w)‖ ≤ η*A/8)
    (base : |B-r| ≤ η*A/8) (scale : |cut-A| ≤ η*A/8)
    (budget : 1/(2:ℝ)^p ≤ (1-η)*A) :
    ∀ z : ℚ, |(z:ℝ)-distance (X T 0) (X T 1)| ≤ 1/2^p →
      (z < B-cut ↔ truth σ φ = true) := by
  intro z hz
  rw [units] at hz
  rw [← Rat.cast_lt (K := ℝ),Rat.cast_sub]
  exact EncounterOrbit.distinguish (truth σ φ) ha slack far unit direction model
    base scale (hz.trans budget)

-- TB-200. A completed false program and an internal cut of its actual
-- chronological expansion. State the projected modes in matrix entries.
theorem transient (σ : Env) (f x z : Formula) (k : ℕ) (t : ℝ)
    (hf : truth σ f = false) (hz : truth σ z = false) :
    let φ := Formula.or f (.and x (EncounterPrefix.nest z k))
    let w := bits (compile σ φ) false
    run w = one ∧ ∃ pre tail, w = pre ++ bits (compile σ z) false ++ tail ∧
      let M := run pre
      27*((M.b-t*M.a)-(M.d-t*M.c)) =
        2^k*(if truth σ x then 10*(t-3) else 15*(t-1)) -
        (1/2)^k*(if truth σ x then 16*t+6 else 24*t+12) := by
  obtain ⟨⟨tail,eq⟩,act,done⟩ := EncounterPrefix.inside σ f x z k hf hz
  refine ⟨done,EncounterPrefix.cut σ f x z k,tail,eq,?_⟩
  rw [act]
  exact EncounterPrefix.contrast t (truth σ x) k

theorem reciprocal_sum (a b u : ℕ → ℝ) (n : ℕ) (d : ℝ)
    (step : ∀ j < n, |(b (j+1)-a (j+1))-(b j-a j)-1/u j| ≤ d) :
    |(b n-a n)-(b 0-a 0)-∑ j ∈ Finset.range n, 1/u j| ≤ n*d :=
  EncounterPrefix.telescope (fun j => b j-a j) u d n step

theorem amplified (σ : Env) (x : Formula) (X : History) (T B : ℚ)
    (p : ℕ) (t : ℝ) (lo : 1 < t) (hi : t < 11/10)
    (model : let e := 1/(2:ℝ)^p
             |distance (X T 0) (X T 1)-B-
               (9*(t-1)/(t+3)-(if truth σ x then 3 else 0))*e| ≤ e/16) :
    let e := 1/(2:ℚ)^p
    let mid := B-3/2*e
    let D := distance (X T 0) (X T 1)
    |(mid:ℝ)-D| ≤ 2*(e:ℝ) ∧ ∀ z : ℚ, |(z:ℝ)-D| ≤ e → (z < mid ↔ truth σ x = true) := by
  obtain ⟨cheap,hard⟩ := EncounterPrefix.decideBits (truth σ x)
    (by positivity) (EncounterPrefix.offset lo hi) model
  dsimp only
  push_cast
  refine ⟨cheap,fun z hz => ?_⟩
  rw [← Rat.cast_lt (K := ℝ)]
  push_cast
  exact hard z hz

-- TB-202. Recover a gate-incidence column from the first label,
-- including data-wire bias and the unknown sign on that wire.
theorem incidence (Q m c label z : ℤ) (T S r : ℝ) (d : ℕ)
    (cop : IsCoprime Q m) (pos : 0 < (Q:ℝ)*m)
    (source : Q ∣ label-c) (support : m ∣ c)
    (readout : Q ∣ label-z) (multiple : m ∣ z) (centered : 2*|z| < Q*m)
    (ht : 4 ≤ T) (sum : 3*S = T-1) (size : (d:ℝ) ≤ T+2*S)
    (data : 0 ≤ r ∧ r ≤ 1/4)
    (err : |(|(c:ℝ)| / (Q*m) * (4*T-1))-(d+r)| < 1/8) :
    z = c ∧ ⌊|(z:ℝ)| / (Q*m) * (4*T-1)+1/2⌋ = (d:ℤ) := by
  obtain ⟨small,digit⟩ := EncounterSchedule.wire ht sum size data err
  have hp : 0 < 4*T-1 := by linarith
  have nn := mul_nonneg (div_nonneg (abs_nonneg (c:ℝ)) pos.le) hp.le
  rw [abs_of_nonneg nn] at small digit
  have bound : |(c:ℝ)| / (Q*m) < 1/2 := by
    apply lt_of_mul_lt_mul_right _ hp.le
    linarith
  have sz : 2*|c| < Q*m := by
    have real : 2*|(c:ℝ)| < (Q:ℝ)*m := by linarith [(div_lt_iff₀ pos).mp bound]
    exact_mod_cast real
  have eq := EncounterSchedule.slot cop source support readout multiple sz centered
  exact ⟨eq,eq.symm ▸ digit⟩

theorem bit_order (w : ℕ) (label : ℕ → ℤ) (m r s : ℕ) (width : 2^w ≤ 4*m)
    (sorted : ∀ i j, 1 ≤ i → i < j → j ≤ 4*m+1 → label j < label i)
    (hr : 0 < r) (hs : 0 < s) (rw : r ≤ w) (sw : s ≤ w) :
    label (1+2^s) < label (1+2^r) ↔ r < s := by
  have h := (EncounterSchedule.order (4*m+1) w label (by omega) sorted hr hs rw sw).2.2
  simpa [EncounterSchedule.flip,hr.ne',hs.ne'] using h

theorem clock (a b : ℕ → ℝ) (t e : ℝ) (n q r : ℕ)
    (aq : q ≤ n) (br : r ≤ n)
    (real : ∀ i < n, a i ≤ t ↔ i < q)
    (dyadic : ∀ i < n, b i ≤ t ↔ i < r)
    (close : ∀ i < n, |a i-b i| ≤ e)
    (gap : ∀ i j, i < j → j < n → 4*e < a j-a i) (pos : 0 < e) :
    q = r ∨ (r = q+1 ∧ |a q-t| ≤ e) ∨ (q = r+1 ∧ |a r-t| ≤ e) := by
  apply EncounterSchedule.locate _ _ close
  · intro i j h jn
    linarith [gap i j h jn]
  · intro i j h jn
    linarith [gap i j h jn,(abs_le.mp (close i (by omega))).1,(abs_le.mp (close j jn)).2]
  · exact ⟨aq,fun i h => (real i (by omega)).mpr h,
      fun i h hn => lt_of_not_ge (fun le => (Nat.not_lt.mpr h) ((real i hn).mp le))⟩
  · exact ⟨br,fun i h => (dyadic i (by omega)).mpr h,
      fun i h hn => lt_of_not_ge (fun le => (Nat.not_lt.mpr h) ((dyadic i hn).mp le))⟩

theorem scheduled (X : History) (T out : ℚ) (p : ℕ)
    (z w y : E) (A u r : ℝ) (units : distance (X T 0) (X T 1) = ‖y‖)
    (response : ‖y-(z+(A*u) • w)‖ ≤ 1/2^p/4)
    (small : |A*(u-r)| * ‖w‖ ≤ 1/2^p/2)
    (rounding : |(out:ℝ)-‖z+(A*r) • w‖| ≤ 1/2^p/4) :
    |(out:ℝ)-distance (X T 0) (X T 1)| ≤ 1/2^p := by
  rw [units]
  rw [mul_sub] at small
  exact EncounterSchedule.predict response small rounding

theorem read_projection (X : History) (T B S : ℚ) (p : ℕ) (v y : E)
    (f e : ℝ) (units : distance (X T 0) (X T 1) = ‖y‖)
    (pos : 0 < S) (unit : ‖v‖ = 1) (far : 0 ≤ (B:ℝ)-S*f)
    (model : ‖y-((B:ℝ)-S*f) • v‖ ≤ S*e/2)
    (budget : 1/(2:ℝ)^p ≤ S*e/2) :
    ∀ x : ℚ, |(x:ℝ)-distance (X T 0) (X T 1)| ≤ 1/2^p →
      |(((B-x)/S:ℚ):ℝ)-f| ≤ e := by
  intro x hx
  rw [units] at hx
  push_cast
  exact EncounterSchedule.recover (by exact_mod_cast pos) unit far model (hx.trans budget)

end Review.Encounter

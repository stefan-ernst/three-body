import Ordinary
import ThreeBody.EndpointCompile
import ThreeBody.EndpointStencil

namespace Review
open Set ThreeBody

-- A single physical output component as a function of two launch
-- increments. The four enclosure errors are independent. Existence
-- of these enclosures at polynomial cost is a paper theorem.
theorem mixed_readout (f p w : ℝ → ℝ → ℝ) (r δ b : ℝ) (hr : 0 < r)
    (df : ∀ s ∈ Icc 0 r, ∀ t ∈ Icc 0 (r^2), HasDerivAt (fun u => f u t) (p s t) s)
    (dp : ∀ s ∈ Icc 0 r, ∀ t ∈ Icc 0 (r^2), HasDerivAt (p s) (w s t) t)
    (variation : ∀ s ∈ Icc 0 r, ∀ t ∈ Icc 0 (r^2), |w s t - w 0 0| ≤ b)
    (x y z u : ℝ) (hx : |x - f r (r^2)| ≤ δ) (hy : |y - f r 0| ≤ δ)
    (hz : |z - f 0 (r^2)| ≤ δ) (hu : |u - f 0 0| ≤ δ) :
    |((x-y) - (z-u))/r^3 - w 0 0| ≤ 4*δ/r^3 + b := by
  have samples : ‖((x-y) - (z-u)) - ((f r (r^2) - f r 0) - (f 0 (r^2) - f 0 0))‖ ≤
      r^3 * (4*δ/r^3) := by
    rw [Real.norm_eq_abs,mul_div_cancel₀ _ (by positivity : r^3 ≠ 0)]
    rw [abs_le] at *
    constructor <;> linarith
  have est := EndpointArea.mixed hr df dp (b := b)
    (fun s hs t ht => by simpa using variation s hs t ht) samples
  simpa only [Real.norm_eq_abs, smul_eq_mul, div_eq_inv_mul] using est

-- The hypotheses include a nonzero mixed derivative, even for very
-- thin rectangles and a perturbed upper-right sample.
theorem bilinear_probe (r x δ : ℝ) (hr : 0 < r) (hx : |x-r^3| ≤ δ) :
    |x/r^3 - 1| ≤ 4*δ/r^3 := by
  have hd := (abs_nonneg _).trans hx
  simpa using mixed_readout (fun s t => s*t) (fun _ t => t) (fun _ _ => 1) r δ 0 hr
    (fun s _ t _ => by simpa using (hasDerivAt_id' s).mul_const t)
    (fun _ _ t _ => hasDerivAt_id' t) (by simp)
    x 0 0 0 (by rwa [show r*r^2 = r^3 by ring]) (by simpa) (by simpa) (by simpa)

-- TB-113. Neither differentiability nor the derivative value can be
-- supplied by a caller. Relate the same function to the Cartesian
-- solution at every point of an open rectangle around the launch.
open BlockCheck EndpointTicket

def measured (m : Fin 3 → ℚ) (P V : ℝ → ℝ → State) (T r a : ℝ)
    (i : BlockArc.Physical) (p : ℕ) : Prop :=
  0 < r ∧ ∃ g : ℝ → ℝ → ℝ,
    (∀ s t, |s| < r → |t| < r^2 →
      let moves := motion (fun j => m j) (P s t) (V s t) T
      (∃ x v, moves x v ∧
        (∀ y u, moves y u → ∀ τ ∈ Icc (min 0 T) (max 0 T), x τ = y τ ∧ v τ = u τ) ∧
        g s t = Sum.elim (fun j : Fin 3 × Fin 3 => x T j.1 j.2)
          (fun j : Fin 3 × Fin 3 => v T j.1 j.2) i) ∧
      DifferentiableAt ℝ (fun y => g y t) s ∧
      DifferentiableAt ℝ (fun w => deriv (fun y => g y w) s) t) ∧
    |a - deriv (fun w => deriv (fun y => g y w) 0) 0| ≤ 1/2^p

theorem signed_mixed (q : Query) (c : Data) (k : ChartData) (i : BlockArc.Physical)
    (ok : Pass c q k i) :
    let P := fun s t j l => start k s t (.inl (.inl (j,l)))
    let V := fun s t j l => start k s t (.inl (.inr (j,l)))
    P 0 0 = (fun j l => (q.x j l:ℝ)) ∧ V 0 0 = (fun j l => (q.v j l:ℝ)) ∧
    measured q.m P V q.T c.r c.answer i q.p := by
  obtain ⟨pin,hr,le,g,sol,diff,err⟩ := EndpointTicket.sound ok
  refine ⟨?_,?_,hr,g,?_,err⟩
  · funext j l; exact congrFun pin (.inl (.inl (j,l)))
  · funext j l; exact congrFun pin (.inl (.inr (j,l)))
  intro s t hs ht
  obtain ⟨x,v,h,u,out⟩ := sol s t hs.le ht.le
  have small := ok.tests.small
  refine ⟨⟨x,v,(arc ..).mp h,fun y w other => u y w ((arc ..).mpr other),?_⟩,
    diff s t (hs.trans_le le) (by nlinarith)⟩
  cases i <;> exact out

-- A fixed non-affine chart and a nonzero mixed derivative. The depth
-- and precision precede the certificate, which precedes both signs.
theorem actual_mixed (m : Fin 3 → ℚ) (x v : Fin 3 → Fin 3 → ℚ) (p n : ℕ)
    (mass : ∀ i, 0 < m i) (apart : ∀ i j, i ≠ j → 0 < ∑ l, (x j l - x i l)^2) :
    ∃ (c : Data) (k : ChartData) (δ : ℝ), c.n = n ∧ c.answer = 1 ∧ 0 < δ ∧
      ∀ T : ℚ, |(T:ℝ)| < δ → Pass c ⟨m,x,v,T,p⟩ k (.inr (0,0)) ∧
      measured m (fun _ _ j l => x j l)
        (fun s t j l => (v j l:ℝ) + if (j,l) = (0,0) then s+s*t else t)
        T c.r 1 (.inr (0,0)) p := by
  let q : Query := ⟨m,x,v,0,p⟩
  obtain ⟨c,δ,depth,ans,hr,hδ,works⟩ := EndpointCompile.certified_family q mass apart n
  refine ⟨c,EndpointCompile.chart q,δ,depth,ans,hδ,fun T ht => ?_⟩
  obtain ⟨ok,g,sol,diff,err⟩ := works T ht
  refine ⟨ok,hr,g,?_,err⟩
  intro s t hs hu
  obtain ⟨x',v',h,u,out⟩ := sol s t hs.le hu.le
  have small := ok.tests.small
  exact ⟨⟨x',v',(arc ..).mp h,fun y w other => u y w ((arc ..).mpr other),out⟩,
    diff s t hs (by nlinarith)⟩

-- TB-116. Free affine directions, including repeated coordinates.
-- Fix the signed query before all precision requests. No chart, test
-- result, smoothness, separation scale or auxiliary orbit is input.
theorem affine_domain (q : Query) (A B C D : Points) :
    (∃ z, EndpointStencil.run q ⟨A,B⟩ ⟨C,D⟩ = some z) ↔
    ∃ x v, motion (fun i => q.m i) (fun i k => q.x i k) (fun i k => q.v i k) q.T x v := by
  rw [EndpointStencil.exact_domain]
  exact exists_congr fun x => exists_congr fun v => arc _ _ x v

theorem affine_all_bits (q : Query) (A B C D : Points)
    (ordinary : ∃ x v, motion (fun i => q.m i) (fun i k => q.x i k) (fun i k => q.v i k) q.T x v) :
    ∃ (d : ℝ) (g : BlockArc.Physical → ℝ → ℝ → ℝ), 0 < d ∧
      (∀ s t, |s| < d → |t| < d →
        let moves := motion (fun i => q.m i)
          (fun i k => (q.x i k:ℝ) + s*A i k + t*C i k)
          (fun i k => (q.v i k:ℝ) + s*B i k + t*D i k) q.T
        ∃ x v, moves x v ∧
          (∀ y w, moves y w → ∀ τ ∈ Icc (min 0 (q.T:ℝ)) (max 0 (q.T:ℝ)),
            x τ = y τ ∧ v τ = w τ) ∧
          ∀ i, g i s t = Sum.elim (fun j : Fin 3 × Fin 3 => x q.T j.1 j.2)
            (fun j : Fin 3 × Fin 3 => v q.T j.1 j.2) i ∧
            DifferentiableAt ℝ (fun y => g i y t) s ∧
            DifferentiableAt ℝ (fun w => deriv (fun y => g i y w) s) t) ∧
      ∀ p, ∃ z, EndpointStencil.run {q with p := p} ⟨A,B⟩ ⟨C,D⟩ = some z ∧
        ∀ i, |(z i:ℝ) - deriv (fun w => deriv (fun y => g i y w) 0) 0| ≤ 1/2^p := by
  obtain ⟨x,v,h⟩ := ordinary
  obtain ⟨d,g,hd,patch,smooth,all⟩ := EndpointStencil.representation q ⟨A,B⟩ ⟨C,D⟩
    ⟨x,v,(arc ..).mpr h⟩
  refine ⟨d,g,hd,?_,all⟩
  intro s t hs ht
  obtain ⟨y,w,f,out⟩ := patch s t hs.le ht.le
  refine ⟨y,w,(arc ..).mp f,fun _ _ other _ hτ => f.unique ((arc ..).mpr other) hτ,
    fun i => ⟨?_,smooth i s t hs ht⟩⟩
  cases i <;> exact out _

end Review

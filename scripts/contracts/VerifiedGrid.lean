import Grid
import Direct
import Prediction

-- Grid.target independently specifies the observable consequences.
-- The optional build must supply its premise with no additional hypotheses.
namespace Review
open ThreeBody.PredictionTarget

theorem verified : R16c := r16c
#check target verified

open ThreeBody Filter Set

theorem combined :
    ∃ e, Direct.direct e ∧
    ∃ μ : ℚ, 0 < μ ∧ ∃ (a : Fin 12 → ℤ) (η : ℝ), 0 < η ∧
    ∃ Q : Polynomial ℕ, ∀ᶠ B : ℕ in atTop, ∃ G : Finset (Fin 12 → ℚ),
      η * (((2:ℕ)^B)^12 : ℕ) ≤ (G.card:ℝ) ∧ ∀ y ∈ G,
      (∀ i, (y i:ℝ) ∈ Ico (a i:ℝ) (a i + 1)) ∧
      (∀ i, ∃ z : ℤ, y i = z / (2:ℚ)^B) ∧
      ∀ T : ℚ, |T| ≤ 2^(B/5) → ∀ p : ℕ, Direct.timed e (query μ y T p)
        (Q.eval (B+(T.num.natAbs.size+T.den.size+1)+p+1)) := by
  obtain ⟨e,_,h,μ,hm,a,η,pos,Q,ev⟩ := full_grid
  refine ⟨e,Direct.contract h,μ,hm,a,η,pos,Q,ev.mono fun B hb => ?_⟩
  obtain ⟨G,size,all⟩ := hb
  refine ⟨G,size,fun y hy => ?_⟩
  obtain ⟨inside,dy,dates⟩ := all y hy
  exact ⟨fun i => inside i trivial,dy,fun T ht p => Direct.result (dates T ht p)⟩

end Review

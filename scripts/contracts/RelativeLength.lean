import ThreeBody.RelativeLength
import Mathlib.Tactic.Linarith

noncomputable section
namespace Review.RelativeLength
open Set

/-- One instant. The other two lengths are `a,b`, and `p,q` are
the signed projections towards the third body. `m,k` are the pair
sum and remaining mass in clock units. `U` bounds the inward radial
components. There is no bound on the ratio of lengths or masses. -/
def projections (g U : ℝ) : Prop :=
  ∃ (a b d p q m k : Fin 3 → ℝ) (j : Fin 3),
    g = ∑ i, m i / d i^3 ∧
    ∀ i, 0 < d i ∧ 0 < a i ∧ 0 < b i ∧ 0 < m i ∧ 0 < k i ∧
      |p i| ≤ a i ∧ |q i| ≤ b i ∧ p i + q i = d i ∧ |a i - b i| ≤ d i ∧
      a i ≤ d j ∧ b i ≤ d j ∧ d j ≤ max (d i) (max (a i) (b i)) ∧
      m i + k i = m j + k j ∧
      m i / d i^3 + k i / d i * (p i / a i^3 + q i / b i^3) ≤ U

theorem acceleration {g U : ℝ} (h : projections g U) : g ≤ 75*U := by
  obtain ⟨a,b,d,p,q,m,k,j,rfl,edge⟩ := h
  obtain ⟨hd,ha,hb,_,hk,hp,hq,hs,_,ad,bd,_,_,hf⟩ := edge j
  have all := ThreeBody.RelativeLength.longest hd ha hb ad bd hp hq hs hk.le hf
  have each (i : Fin 3) : m i / d i^3 ≤ 25*U := by
    obtain ⟨e,x,y,u,v,r,t,l,w,_,_,diam,total,f⟩ := edge i
    rw [← total] at all
    exact ThreeBody.RelativeLength.pair e x y hd u.le v.le r t l w diam all f
  rw [Fin.sum_univ_three]
  linarith [each 0,each 1,each 2]

theorem clock {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S K : ℝ} {c A r B : ℝ → E} {t v z : ℝ → ℝ}
    (hs : 0 ≤ S) (hk : 0 ≤ K) (elapsed : t S - t 0 = 1)
    (dt : ∀ s ∈ Icc 0 S, HasDerivAt t (z s) s)
    (dv : ∀ s ∈ Icc 0 S, HasDerivAt v ‖c s‖ s)
    (dc : ∀ s ∈ Icc 0 S, HasDerivAt c (A s + r s) s)
    (da : ∀ s ∈ Icc 0 S, HasDerivAt A (B s) s)
    (small : ∀ s ∈ Icc 0 S, ‖c s‖ ≤ 1)
    (tick : ∀ s ∈ Icc 0 S, z s ∈ Icc (0:ℝ) 1)
    (newton : ∀ s ∈ Icc 0 S, projections (1 - z s^2 - ‖c s‖^2) ‖A s‖)
    (size : ∀ s ∈ Icc 0 S, ‖A s‖ ≤ K)
    (rate : ∀ s ∈ Icc 0 S, ‖B s‖ ≤ K)
    (loss : ∀ s ∈ Icc 0 S, ‖r s‖ ≤ K*‖c s‖) :
    S ≤ 2 + 11250*K + (2+5625*(K+K^2))*(v S - v 0) :=
  ThreeBody.RelativeLength.duration hs hk elapsed dt dv dc da small tick
    (fun s h => acceleration (newton s h)) size rate loss

end Review.RelativeLength

import ThreeBody.ReturnGrid

namespace Review.ReturnGrid
open ThreeBody Kick Complex Set

-- A rotation at the corrected rate, with no O(d) loss at the two ends.
theorem mode {d T ω k : ℝ} (pos : 0 ≤ d) (freq : |ω*k| ≤ 1)
    {u p r l : ℝ → ℂ} {J : ℝ → ℝ} (rates : LocalRates d T ω u p r l J)
    (law : ∀ t ∈ Icc (0:ℝ) 1, r t + l t = ω * I * (p t - k*J t*u t)) :
    ‖u 1 + d*p 1 - exp ((T*ω*(1-k*d):ℝ)*I) * (u 0 + d*p 0)‖ ≤
      4096 * |T| * d^2 :=
  ThreeBody.ReturnGrid.corrected pos freq rates law

-- A centered residual with a short displacement identifies the block.
theorem location {p H a q k j l : ℤ} (unit : p*q = a*H+1)
    (eq : p*j = k + H*l) (small : 2*|q*k| < H) :
    ∃ b : ℤ, j = H*b + q*k ∧ 2*|j-H*b| < H ∧ p*j = k + H*(p*b+a*k) := by
  have e := ThreeBody.ReturnGrid.address unit j k l eq
  let b := q*l-a*j
  have loc : j = H*b+q*k := e.trans (add_comm ..)
  refine ⟨b,loc,?_,?_⟩
  · rw [loc,add_comm,add_sub_cancel_right]
    exact small
  · rw [loc]
    exact ThreeBody.ReturnGrid.slot unit _ _

theorem band {x b h u z r e : ℝ} {k l α β : ℤ}
    (pos : 0 < h)
    (model : |b-x - (z^2+r)| ≤ h/16)
    (square : |z^2 - h*(3*(k:ℝ)+1)^2| ≤ h/16)
    (slope : |r - h*(α:ℝ)*l| ≤ h/16)
    (center : |u - (b-h*(β:ℝ))| ≤ h/32)
    (noise : |e| ≤ h/32) :
    (|(x+e)-u| ≤ h/3 ↔ (3*k+1)^2+α*l = β) ∧
    ((3*k+1)^2+α*l ≠ β → 2*h/3 < |(x+e)-u|) :=
  ThreeBody.ReturnGrid.read pos model square slope center noise

theorem localize {u x b y h e : ℝ}
    (lower : y^2 ≤ b-x + h + e*|y|)
    (budget : b-u ≤ h) (hit : |u-x| ≤ h) :
    y^2 ≤ 6*h + e^2 :=
  ThreeBody.ReturnGrid.localize lower budget hit

end Review.ReturnGrid

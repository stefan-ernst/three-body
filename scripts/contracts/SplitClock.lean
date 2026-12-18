import ThreeBody.SplitClock

namespace Review
open Complex Set ThreeBody.Split

-- Both rates may change, and neither squared amplitude is assumed fixed.
theorem split_read {M D a b c : ℝ} {u v f g : ℝ → ℂ} {ω : ℝ → ℝ}
    (hm : 0 ≤ M) (hd : 0 ≤ D)
    (first : ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivAt u ((c-a*‖u t‖^2-b*‖v t‖^2:ℝ) * I * u t + f t) t ∧
      ‖u t‖ ≤ M ∧ ‖f t‖ ≤ D)
    (second : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt v (ω t * I * v t + g t) t ∧
      ‖v t‖ ≤ M ∧ ‖g t‖ ≤ D) :
    (∀ t ∈ Icc (0:ℝ) 1, |‖v t‖^2-‖v 0‖^2| ≤ 2*M*D) ∧
    ‖u 1 - exp ((c-a*‖u 0‖^2-b*‖v 0‖^2:ℝ)*I)*u 0‖ ≤
      D + (|a|+|b|)*(2*M*D)*M :=
  ⟨drift hm hd second, predict (a := a) (b := b) (c := c) hm hd first second⟩

theorem split_join {M D a b c δ : ℝ} {x X z y Y P Q S : ℂ}
    (hm : 0 ≤ M) (hd : 0 ≤ D) (cap : M ≤ 2)
    (hx : ‖x‖ ≤ M) (hX : ‖X‖ ≤ M)
    (dx : |‖X‖^2 - ‖x‖^2| ≤ 2*M*D) (dy : |‖Y‖^2 - ‖y‖^2| ≤ 2*M*D)
    (p : ‖exp ((c-a*‖x‖^2-b*‖y‖^2:ℝ)*I)-P‖ ≤ δ)
    (q : ‖exp ((c-a*‖X‖^2-b*‖Y‖^2:ℝ)*I)-Q‖ ≤ δ)
    (s : ‖exp ((c-a*‖x‖^2-b*‖y‖^2:ℝ)*I)^2-S‖ ≤ δ)
    (left : ‖X-P*x‖ ≤ D+(|a|+|b|)*(2*M*D)*M-6*δ)
    (right : ‖z-Q*X‖ ≤ D+(|a|+|b|)*(2*M*D)*M-6*δ) :
    ‖z-S*x‖ ≤ 2*D+2*(|a|+|b|)*(2*M*(2*D))*M-6*δ :=
  ThreeBody.Split.join (a := a) (b := b) (c := c) hm hd cap hx hX dx dy p q s left right

theorem split_rates (a b c d : ℝ) (energy : a + b/21 = c + d/21) :
    radial a b - radial c d = 105/644*(a-c) ∧
    axial a b - axial c d = -8925/5152*(a-c) :=
  partition a b c d energy

theorem split_separation {T s w : ℝ} (date : T*s^2 = 14) (hw : w^2 = 6) (pos : 0 < w) :
    3/2 < ‖exp ((T*w*(1-(861/644*(s/5)^2 + 753/5152*(2*s/5)^2)):ℝ)*I) -
      exp ((T*w*(1-(861/644*(s/11)^2 + 753/5152*(10*s/11)^2)):ℝ)*I)‖ :=
  separate date hw pos

end Review

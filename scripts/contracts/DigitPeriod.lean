import ThreeBody.DigitPeriod

noncomputable section
namespace Review.DigitPeriod
open ThreeBody Module Submodule Set

/-- The cut may include further rows of arbitrary data. The required
prefix consists of ordinary fractional bits of a/(2a+1), defined by
the parity of the shifted integer part. -/
theorem launch (n k a N : ℕ) (shape : 3^(n+2) = 2*a+1)
    (width : 2*3^(n+1) ≤ 2^(k+1)) (height : 3^(n+1) ≤ N)
    (table : Fin N → Fin (2^(k+1)) → ZMod 2)
    (bits : ∀ i : Fin N, i.val < 3^(n+1) → ∀ j : Fin (2^(k+1)),
      table i j = ((2^(i.val * 2^(k+1) + j.val + 1) * a / (2*a+1) : ℕ) : ZMod 2)) :
    3^n ≤ finrank (ZMod 2) (span (ZMod 2) (range table)) := by
  have unit : Nat.Coprime (3^(n+2)) a := by
    rw [shape,Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,add_comm,Nat.gcd_add_mul_right_right]
    simp
  refine (DigitPeriod.fractional n k a unit width).trans (finrank_mono (span_mono ?_))
  rintro _ ⟨i,rfl⟩
  refine ⟨⟨i.val,i.isLt.trans_le height⟩,?_⟩
  funext j
  apply ZMod.val_injective
  rw [bits _ i.isLt,shape]
  simp only [DigitPeriod.digit,DigitPeriod.rem,ZMod.val_natCast]
  rw [← Nat.mod_mul_right_div_self, pow_succ' 2, mul_assoc,
    mul_comm (2*a+1) 2, Nat.mul_mod_mul_left]
  symm
  apply Nat.mod_eq_of_lt
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (by positivity)) (by decide)

end Review.DigitPeriod

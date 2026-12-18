module

public import ThreeBody.EndpointRecordWire

/-! TB-108. Clear each sign separately by a strictly positive multiplier.
Keep the support (including the empty support) and control the integer
heights without needing a common denominator across different atoms. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Signs
open MvPolynomial BlockLearn

variable {ι : Type} [DecidableEq ι] (p : MvPolynomial ι ℚ)

def factor := ∏ e ∈ p.support, (p.coeff e).den

omit [DecidableEq ι] in
theorem factor_pos : 0 < factor p :=
  Finset.prod_pos fun _ _ => Rat.den_pos _

def scaled (e : ι →₀ ℕ) : ℤ :=
  (∏ d ∈ p.support.erase e, (p.coeff d).den : ℕ) * (p.coeff e).num

def clear := ∑ e ∈ p.support, monomial e (scaled p e)

theorem coeff_clear (e) : (clear p).coeff e = scaled p e := by
  by_cases he : e ∈ p.support
  · simp [clear,coeff_monomial,he]
  · simp [clear,coeff_monomial,he,scaled,notMem_support_iff.mp he]

theorem clear_eq : (clear p).map (Int.castRingHom ℚ) = C (factor p : ℚ) * p := by
  ext e
  simp only [coeff_map,coeff_clear,coeff_C_mul,Int.coe_castRingHom,scaled,Int.cast_mul,Int.cast_natCast]
  by_cases he : e ∈ p.support
  · rw [factor,← Finset.prod_erase_mul _ _ he,Nat.cast_mul,mul_assoc,Rat.den_mul_eq_num]
  · simp [notMem_support_iff.mp he]

theorem support_clear : (clear p).support = p.support := by
  have inj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  rw [← support_map_of_injective _ inj,clear_eq]
  have pos : (factor p : ℚ) ≠ 0 := by exact_mod_cast (factor_pos p).ne'
  ext e
  rw [mem_support_iff,mem_support_iff,coeff_C_mul]
  exact mul_ne_zero_iff.trans (and_iff_right pos)

theorem clear_size {h : ℕ} (bound : ∀ e, Bits h (p.coeff e)) (e) :
    ((clear p).coeff e).natAbs ≤ 2^(h*p.support.card) := by
  by_cases he : e ∈ p.support
  · rw [coeff_clear,scaled,Int.natAbs_mul,Int.natAbs_natCast]
    have le := Finset.prod_le_prod (s := p.support.erase e) fun i _ => (bound i).den
    refine (Nat.mul_le_mul le (bound e).num).trans ?_
    rw [Finset.prod_const,← pow_succ,Finset.card_erase_add_one he,pow_mul]
  · rw [notMem_support_iff.mp (by rwa [support_clear] : e ∉ (clear p).support)]
    exact Nat.zero_le _

theorem sign (x : ι → ℝ) :
    0 ≤ eval x ((clear p).map (Int.castRingHom ℝ)) ↔
    0 ≤ eval x (p.map (algebraMap ℚ ℝ)) := by
  have eq := congrArg (map (algebraMap ℚ ℝ)) (clear_eq p)
  rw [map_map,map_mul,map_C] at eq
  have hom : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ := by
    ext; simp
  rw [hom] at eq
  rw [eq,map_mul,eval_C,mul_nonneg_iff_of_pos_left]
  simpa using (show 0 < (factor p : ℝ) by exact_mod_cast factor_pos p)

end ThreeBody.EndpointDiscovery.Signs

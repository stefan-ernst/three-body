module

public import ThreeBody.ShiftWidth
public import ThreeBody.EncounterWord
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! TB-178. Matched encounter windows and one interior response.
The physical error hypotheses are external. -/
@[expose] public noncomputable section
namespace ThreeBody.EncounterSignal
open EncounterWord

-- The two windows have the same row shifts. Subtract their columns
-- without paying twice for the row dimension.
theorem marker {N r : ℕ} (u : ℕ → ℝ) (s a b : Fin N → ℕ)
    (U V : ℕ → Fin r → ℝ) {gap δ ε : ℝ} (hd : 0 ≤ δ) (he : 0 ≤ ε)
    (room : ((N:ℝ)+1)*(δ+2*ε) < gap)
    (contrast : ∀ i j, |u (s i+a j) - u (s i+b j) -
      (if i = j then gap else 0)| ≤ δ)
    (fit : ∀ i j, ∀ t ∈ ({a j,b j} : Finset ℕ),
      |(∑ l, U (s i) l * V t l) - u (s i+t)| ≤ ε) : N ≤ r := by
  let M : Matrix (Fin N) (Fin r) ℝ := Matrix.of fun i => U (s i)
  let C : Matrix (Fin r) (Fin N) ℝ := Matrix.of fun l j => V (a j) l - V (b j) l
  apply ShiftWidth.wide M C (A := gap/2) (ε := δ+2*ε) (by linarith) (by linarith)
  intro i j
  rw [Matrix.mul_apply,show 2*(gap/2) = gap by ring]
  simp only [M,C,Matrix.of_apply,mul_sub,Finset.sum_sub_distrib]
  obtain ⟨l,h⟩ := abs_le.mp (contrast i j)
  obtain ⟨la,ha⟩ := abs_le.mp (fit i j (a j) (by simp))
  obtain ⟨lb,hb⟩ := abs_le.mp (fit i j (b j) (by simp))
  apply abs_le.mpr
  constructor <;> linarith

-- Written word X Y C⁻¹ acts in chronological order C⁻¹ then Y then X.
-- The whole prefix before X does not need the truth value of Y as input.
def before (x y : Expr) := Expr.seq y (.inv (conj x y))

theorem incoming (σ : Env) (f φ : Formula) (hf : truth σ f = false) :
    let x := compile σ f
    let y := compile σ φ
    bits (compile σ (.or f φ)) false = bits (before x y) false ++ bits x false ∧
      run (bits (before x y) false) = EncounterWord.code (truth σ φ) := by
  have val (ψ : Formula) : value (compile σ ψ) = EncounterWord.code (truth σ ψ) := by
    simpa only [expanded,Bool.false_eq_true,↓reduceIte] using correct σ ψ
  have zero := val (.and f φ)
  simp only [compile,truth,hf,Bool.false_and] at zero
  refine ⟨rfl,?_⟩
  simp only [expanded,Bool.false_eq_true,↓reduceIte,before,value,zero,val]
  cases truth σ φ <;> decide +kernel

-- First-coordinate change brought by the incoming seed (0,-d),
-- conjugating the upper shear by [[1,t],[t,1]].
theorem coefficient {t : ℝ} (lo : 1 < t) (hi : t < 11/10)
    (root : 6*(t-1)*(t+1)^3 = t^2) :
    1/(6*(t^2-1)) = (1+1/t)^2 ∧
      7/2 ≤ (1+1/t)^2 ∧ (1+1/t)^2 ≤ 127/32 := by
  have tp : 0 < t := by linarith
  have h : 101/100 < t := by
    by_contra! h
    have b := pow_le_pow_left₀ (show 0 ≤ t+1 by linarith)
      (show t+1 ≤ 21/10 by linarith) 3
    nlinarith [mul_le_mul_of_nonneg_left b (show 0 ≤ 6*(t-1) by linarith)]
  have inv := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 101/100) h.le
  have low := one_div_le_one_div_of_le tp hi.le
  have hp : 0 < t^2-1 := by nlinarith
  refine ⟨?_,?_,?_⟩
  · field_simp
    linarith
  · nlinarith [sq_nonneg (1/t-10/11)]
  · nlinarith [mul_nonneg (show 0 ≤ 100/101-1/t by linarith)
      (show 0 ≤ 100/101+1/t by linarith)]

-- At one more bit every permissible answer identifies the truth value.
-- At the coarser request the same simple answer covers both possibilities.
theorem one_bit (v : Bool) {u t b c d : ℝ} (hd : 0 < d)
    (hc : 7/2 ≤ c ∧ c ≤ 127/32) (base : |b-t| ≤ d/256)
    (response : |u+t - (if v then c*d else 0)| ≤ d/256) :
    |(-b+127/64*d) - u| ≤ 2*d ∧
      ∀ z : ℝ, |z-u| ≤ d → (7/4*d < z+b ↔ v = true) := by
  have L := mul_le_mul_of_nonneg_right hc.1 hd.le
  have H := mul_le_mul_of_nonneg_right hc.2 hd.le
  obtain ⟨l,h⟩ := abs_le.mp base
  cases v <;> simp only [Bool.false_eq_true,↓reduceIte] at response ⊢
  · obtain ⟨a,g⟩ := abs_le.mp response
    refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,fun z hz => ?_⟩
    obtain ⟨_,m⟩ := abs_le.mp hz
    exact ⟨fun _ => by linarith,False.elim⟩
  · obtain ⟨a,g⟩ := abs_le.mp response
    refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,fun z hz => ?_⟩
    obtain ⟨m,_⟩ := abs_le.mp hz
    exact ⟨fun _ => trivial,fun _ => by linarith⟩

end ThreeBody.EncounterSignal

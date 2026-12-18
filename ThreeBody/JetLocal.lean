module

public import ThreeBody.JetCancel
public import ThreeBody.JetCost
public import ThreeBody.JetQuadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-75. Assemble the exact Local contract, with no computed certificate,
finite difference or residual as input. -/
@[expose] public noncomputable section
namespace ThreeBody.BlockLearn.Reference
open BlockArc BlockCheck Chart JetSeam JetTail Form

def budget (r B K : ℝ) :=
  max B (max K (max (odeSize r B) (max (transportSize r B) (diagonalSize B))))

namespace Cells
variable {c : Setup} {q : Query} {mesh : ℕ → Z} {flow : ℕ → Z → Z}
  {R : ℝ} {m i : ℕ} (h : Cells c q mesh flow R m) (J : ℝ) (g : ℕ)
include h

theorem initial (l : Coord) : |mesh 0 l| ≤ R := by
  have e := z_bound h.safe h.motion 0 (by positivity) l 0
  simpa [z, Cell.coeff_poly, Cell.poly] using e

theorem state_bound (hi : i < 2^c.n) (l : Coord) :
    jet ((ref c q mesh flow R J g).z i l) ≤ 4*R := by
  simp only [ref, reference, path_eq]
  exact jet_series _ fun j => z_bound h.safe h.motion i hi l j.val

theorem tangent_bound (t : Axis) (hi : i < 2^c.n) (l b : Coord) :
    jet ((ref c q mesh flow R J g).U t i l b) ≤ 4*(R / ulp (Cell.bits m c.n)) := by
  simp only [ref, reference, Matrix.of_apply, tangent_eq hi]
  exact jet_series _ fun j => U_bound h.tubes h.width h.room h.depth h.large h.box
    h.safe h.motion i hi l b j.val

theorem join (hi : i+1 < 2^c.n) (l b : Coord) :
    let V := Cell.slope (Cell.data c q mesh flow R J g)
    |ends (tangent V i l b) 1 - ends (tangent V (i+1) l b) 0| ≤
      2*(R / ulp (Cell.bits m c.n))*ulp c.D := by
  have lt : i < 2^c.n := by omega
  have eq := U_tail h.tubes h.width h.room h.depth h.large h.box h.safe h.motion i hi l b
  rw [← Fin.sum_univ_eq_sum_range] at eq
  dsimp only
  rw [tangent_eq lt, tangent_eq hi, ends, ends, Fin.sum_univ_succ (f :=
    fun j : Fin (c.D+1) => PowerSeries.coeff j.val (U c q mesh flow (i+1) l b) * (0:ℝ)^j.val)]
  simpa only [one_pow,mul_one,Fin.val_zero,pow_zero,Fin.val_succ,zero_pow (Nat.succ_ne_zero _),
    mul_zero,Finset.sum_const_zero,add_zero,PowerSeries.coeff_zero_eq_constantCoeff] using eq

theorem control {B : ℝ} (size : 3 ≤ B) (mass : ∀ j, |(q.m j:ℝ)| ≤ B)
    (hr : 4*R ≤ B) (ht : 4*(R / ulp (Cell.bits m c.n)) ≤ B) (hi : i < 2^c.n) :
    Control dbl (ref c q mesh flow R J g) q i B := by
  refine ⟨dbl_C,mass_dbl_deriv,size,mass,?_,?_,?_⟩
  · intro l
    simp only [ref,reference,Cell.data,dbl_C,jet_C]
    exact (h.initial l).trans (by linarith [h.safe.1])
  · intro l
    simp only [ref,reference,path_eq]
    exact (jet_dbl_series _ (fun j => z_bound h.safe h.motion i hi l j.val)).trans hr
  · intro l b
    simp only [ref,reference,Matrix.of_apply,tangent_eq hi]
    exact (jet_dbl_series _ (fun j => U_bound h.tubes h.width h.room h.depth h.large h.box
      h.safe h.motion i hi l b j.val)).trans ht

theorem assemble {A B K H : ℝ} (size : 3 ≤ A) (mass : ∀ j, |(q.m j:ℝ)| ≤ A)
    (hr : 4*R ≤ A) (ab : A ≤ B) (ht : 4*(R / ulp (Cell.bits m c.n)) ≤ B)
    (quad : JetQuadratic.Law A K)
    (big : budget |(rate c:ℝ)| B K ≤ H) :
    let F := Cell.data c q mesh flow R J g
    Local F (Cell.slope F) q H := by
  simp only [budget,max_le_iff] at big
  obtain ⟨hb,hk,ho,hw,hd⟩ := big
  have bound {i} (hi : i < 2^c.n) :=
    h.control J g (size.trans ab) (fun j => (mass j).trans ab) (hr.trans ab) ht hi
  have ha := ab.trans hb
  have pay {p : P} (e : Agree c.D p 0) (le : Chart.mass (dbl p) ≤ H) :
      Chart.mass p ≤ H * ulp c.D :=
    e.tail.trans (mul_le_mul_of_nonneg_right le (ulp_pos _).le)
  refine ⟨size.trans ha,fun j => (mass j).trans ha,
    fun l => (h.initial l).trans (le_trans (by linarith [h.safe.1]) ha),
    fun _ hi l => (h.state_bound J g hi l).trans (hr.trans ha),
    fun t _ hi l b => (h.tangent_bound J g t hi l b).trans (ht.trans hb),?_,?_,?_,?_,?_⟩
  · intro j hj l b
    apply (h.join J g hj l b).trans
    have nn := div_nonneg (zero_le_one.trans h.safe.1) (ulp_pos (Cell.bits m c.n)).le
    exact mul_le_mul_of_nonneg_right (by linarith) (ulp_pos _).le
  · exact fun _ hi l => pay (ode_cancel J g l) (((bound hi).ode _ l).trans ho)
  · intro i hi l r he
    exact (quad q (ref c q mesh flow R J g) i (fun j =>
      (value_le _).trans ((h.state_bound J g hi j).trans hr)) mass l r he).trans
        (mul_le_mul_of_nonneg_right hk (sq_nonneg _))
  · exact fun _ hi l b => pay (h.transport_cancel J g hi l b) (((bound hi).back _ l b).trans hw)
  · exact fun _ hi l b => pay (h.diagonal_cancel J g hi l b) (((bound hi).diag l b).trans hd)

end Cells
end ThreeBody.BlockLearn.Reference

module

public import ThreeBody.JetEndpoint
public import ThreeBody.JetInverse
public import ThreeBody.JetLinear
public import ThreeBody.JetSeam

/-! TB-75. The formal cell at every address has the correct determinant
constant. The induction is a proof about the flow, not an evaluation rule. -/
@[expose] public noncomputable section
namespace ThreeBody.BlockLearn.Reference
open BlockArc BlockVolume BlockCheck Chart JetSeam

structure Cells (c : Setup) (q : Query) (mesh : ℕ → Z) (flow : ℕ → Z → Z)
    (R : ℝ) (m : ℕ) where
  r : ℝ
  ρ : ℝ
  G : Set Z
  φ : ℕ → CZ → CZ
  tubes : Tubes m c.depth c.box c.n r ρ mesh flow G φ
  width : 0 ≤ r
  room : ρ ≤ clearance m c.depth c.n
  depth : c.depth ≤ m
  large : 20*m+10 ≤ c.n
  box : 2^c.box+1 ≤ R
  safe : Cell.Safe q.m (c.step q) R
  motion : Cell.Motion c q mesh flow R
  apart : ∀ i j, i ≠ j → 0 < q.square i j

def source (x : Z) (y : Coord → S) (W : FM) : FM :=
  multiplier (fun l => PowerSeries.C (x l)) y • W.adjugate

namespace Cells
variable {c : Setup} {q : Query} {mesh : ℕ → Z} {flow : ℕ → Z → Z}
  {R : ℝ} {m : ℕ} (h : Cells c q mesh flow R m)

theorem start (i : ℕ) : PowerSeries.constantCoeff ∘ z c q mesh i = mesh i := by
  funext l
  simp [Function.comp, ← PowerSeries.coeff_zero_eq_constantCoeff, z, Cell.coeff_poly, Cell.poly]

include h
theorem linear {i : ℕ} (hi : i < 2^c.n) (l b : Coord) :
    PowerSeries.derivative (U c q mesh flow i l b) = ∑ k,
      (PowerSeries.C (c.step q:ℝ) * Flat.directional (fun j => PowerSeries.C (q.m j:ℝ))
        (z c q mesh i) (Pi.single k 1) l) * U c q mesh flow i k b := by
  have eq := JetLinear.formal_ode q.m (c.step q)
    (x := fun s => flow i (mesh 0 + Pi.single b s))
    (JetLinear.flow_differentiable h.tubes h.width h.room h.depth h.large h.box h.motion hi.le b) l
  have along : flow i (mesh 0) = mesh i := by simpa using h.motion.along 0 i (by omega)
  simp only [Pi.single_zero, add_zero, along] at eq
  exact eq

theorem identities {i : ℕ} (hi : i < 2^c.n)
    (v : Valid (mesh 0) (mesh i) (base (U c q mesh flow i))) :
    (∀ e, z c q mesh i (.inr e)^2 * gaps (z c q mesh i) e = 1) ∧
    (U c q mesh flow i).det * weight (fun l => PowerSeries.C (mesh 0 l)) =
      weight (z c q mesh i) := by
  have ode := Cell.formal_ode q.m (c.step q) (mesh i)
  have e := start (c := c) (q := q) (mesh := mesh) i
  exact ⟨JetInv.graph ode (e.symm ▸ v.1), JetInv.volume ode (h.linear hi)
    (v.2.trans (congrArg weight e.symm))⟩

theorem valid {i : ℕ} (hi : i < 2^c.n) :
    Valid (mesh 0) (mesh i) (base (U c q mesh flow i)) := by
  induction i with
  | zero =>
    rw [first_matrix h.motion (fun _ _ => by simp only [U, Matrix.of_apply, PowerSeries.coeff_mk])]
    exact ⟨at_launch h.apart h.motion.initial, by simp⟩
  | succ i ih =>
    have lt : i < 2^c.n := by omega
    obtain ⟨g,w⟩ := h.identities lt (ih lt)
    exact pass (z_sum h.safe h.motion i lt)
      (U_sum h.tubes h.width h.room h.depth h.large h.box h.safe h.motion i hi) g w

theorem inverse {i : ℕ} (hi : i < 2^c.n) :
    U c q mesh flow i * source (mesh 0) (z c q mesh i) (U c q mesh flow i) = 1 := by
  obtain ⟨g,w⟩ := h.identities hi (h.valid hi)
  exact JetInv.inverse (at_launch h.apart h.motion.initial) g w

theorem backward {i : ℕ} (hi : i < 2^c.n) (l b : Coord) :
    let V := source (mesh 0) (z c q mesh i) (U c q mesh flow i)
    PowerSeries.derivative (V l b) + ∑ k, V l k * (PowerSeries.C (c.step q:ℝ) *
      Flat.directional (fun j => PowerSeries.C (q.m j:ℝ)) (z c q mesh i) (Pi.single b 1) k) = 0 :=
  JetInv.transport (h.linear hi) (h.inverse hi) l b

end Cells
end ThreeBody.BlockLearn.Reference

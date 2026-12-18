module

public import ThreeBody.EndpointPatternCount
public import ThreeBody.EndpointQueries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-108. Round a feature vector without extracting a real point.
Retain every branch constraint so all coordinates refer to one
common witness, even on a semialgebraic set with empty interior. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Hull
open Signs
open Patterns (askBit)
open Request (Solver)
open BlockLearn (ulp realRow)
open MvPolynomial (C)

def cut (o : Solver) (p : Poly) : ℕ → ℚ → ℚ → Formula → Formula × ℚ
  | 0,c,_,g => (g,c)
  | n+1,c,r,g =>
    let left := ge (C c - p)
    if askBit o (g.both left) then cut o p n (c-r/2) (r/2) (g.both left)
    else cut o p n (c+r/2) (r/2) (g.both left.neg)

variable {b : ℕ} {o : Solver} {α : Type} {π : α → Point}

def SatAt (π : α → Point) (g : Formula) := ∃ v, meaning (π v) g
def AnswersAt (π : α → Point) (o : Solver) :=
  ∀ g, o (wire.put g) = true ↔ SatAt π g

theorem cut_at (ok : AnswersAt π o) (p : Poly) (n : ℕ) (c r : ℚ) (g : Formula)
    (sat : SatAt π g) (unit : |c| + r ≤ 1)
    (box : ∀ v, meaning (π v) g → |val (π v) p - c| ≤ (r:ℝ)) :
    let u := cut o p n c r g
    SatAt π u.1 ∧ |u.2| ≤ 1 ∧ ∀ v, meaning (π v) u.1 →
      meaning (π v) g ∧ |val (π v) p - u.2| ≤ (r:ℝ)/2^n := by
  induction n generalizing c r g with
  | zero =>
    obtain ⟨v,hv⟩ := sat
    have nn : 0 ≤ r := by exact_mod_cast (abs_nonneg _).trans (box v hv)
    exact ⟨⟨v,hv⟩,by dsimp [cut]; linarith,fun v h => ⟨h,by simpa [cut] using box v h⟩⟩
  | succ n ih =>
    let l := ge (C c - p)
    have iff (v) : meaning v l ↔ val v p ≤ c := by simp [l,val]
    obtain ⟨w,hw⟩ := sat
    have nn : 0 ≤ r := by exact_mod_cast (abs_nonneg _).trans (box w hw)
    have u1 := (abs_le.mp (show |c| ≤ 1-r by linarith))
    simp only [cut]
    split
    · rename_i yes
      have small : |c-r/2| + r/2 ≤ 1 := by
        apply (le_sub_iff_add_le).mp
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      have inside (v) (h : meaning (π v) (g.both l)) :
          |val (π v) p - (↑(c-r/2:ℚ):ℝ)| ≤ ↑(r/2:ℚ) := by
        have a := abs_le.mp (box v h.1)
        have y := (iff (π v)).mp h.2
        push_cast
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      obtain ⟨s,u,h⟩ := ih _ _ _ ((ok _).mp yes) small inside
      refine ⟨s,u,fun v hv => ⟨(h v hv).1.1,?_⟩⟩
      simpa only [Rat.cast_div,Rat.cast_ofNat,div_div,pow_succ'] using (h v hv).2
    · rename_i no
      have s : SatAt π (g.both l.neg) := ⟨w,hw,fun h => no ((ok _).mpr ⟨w,hw,h⟩)⟩
      have small : |c+r/2| + r/2 ≤ 1 := by
        apply (le_sub_iff_add_le).mp
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      have inside (v) (h : meaning (π v) (g.both l.neg)) :
          |val (π v) p - (↑(c+r/2:ℚ):ℝ)| ≤ ↑(r/2:ℚ) := by
        have a := abs_le.mp (box v h.1)
        have y := lt_of_not_ge fun he => h.2 ((iff (π v)).mpr he)
        push_cast
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      obtain ⟨s,u,h⟩ := ih _ _ _ s small inside
      refine ⟨s,u,fun v hv => ⟨(h v hv).1.1,?_⟩⟩
      simpa only [Rat.cast_div,Rat.cast_ofNat,div_div,pow_succ'] using (h v hv).2

theorem cut_spec (ok : Answers o) (p : Poly) (n : ℕ) (c r : ℚ) (g : Formula)
    (sat : Sat g) (unit : |c| + r ≤ 1)
    (box : ∀ v, meaning v g → |val v p - c| ≤ (r:ℝ)) :
    let u := cut o p n c r g
    Sat u.1 ∧ |u.2| ≤ 1 ∧ ∀ v, meaning v u.1 →
      meaning v g ∧ |val v p - u.2| ≤ (r:ℝ)/2^n :=
  cut_at (π := id) ok p n c r g sat unit box

def locate (o : Solver) (p : Fin b → Poly) (n : ℕ) :
    List (Fin b) → Formula → Formula × BlockLearn.Row b
  | [],g => (g,0)
  | i::is,g =>
    let u := cut o (p i) n 0 1 g
    let t := locate o p n is u.1
    (t.1,Function.update t.2 i u.2)

theorem locate_at (ok : AnswersAt π o) (p : Fin b → Poly) (n : ℕ) (is : List (Fin b))
    (g : Formula) (sat : SatAt π g) (unit : ∀ v, meaning (π v) g → ∀ i, |val (π v) (p i)| ≤ 1) :
    let u := locate o p n is g
    SatAt π u.1 ∧ (∀ i, |u.2 i| ≤ 1) ∧ ∀ v, meaning (π v) u.1 →
      meaning (π v) g ∧ ∀ i ∈ is, |val (π v) (p i) - realRow u.2 i| ≤ ulp n := by
  induction is generalizing g with
  | nil => exact ⟨sat,by simp [locate],fun _ h => ⟨h,by simp⟩⟩
  | cons i is ih =>
    let u := cut o (p i) n 0 1 g
    obtain ⟨s,small,h⟩ := cut_at ok (p i) n 0 1 g sat (by norm_num)
      (fun v hv => by simpa using unit v hv i)
    obtain ⟨t,bounds,inside⟩ := ih u.1 s (fun v hv => unit v (h v hv).1)
    simp only [locate]
    refine ⟨t,fun j => ?_,fun v hv => ⟨(h v (inside v hv).1).1,?_⟩⟩
    · by_cases e : j = i
      · simpa [e] using small
      · simpa [e] using bounds j
    · intro j hj
      by_cases e : j = i
      · simpa [e,realRow,ulp] using (h v (inside v hv).1).2
      · simpa [e,realRow,u] using (inside v hv).2 j ((List.mem_cons.mp hj).resolve_left e)

theorem locate_spec (ok : Answers o) (p : Fin b → Poly) (n : ℕ) (is : List (Fin b))
    (g : Formula) (sat : Sat g) (unit : ∀ v, meaning v g → ∀ i, |val v (p i)| ≤ 1) :
    let u := locate o p n is g
    Sat u.1 ∧ (∀ i, |u.2 i| ≤ 1) ∧ ∀ v, meaning v u.1 →
      meaning v g ∧ ∀ i ∈ is, |val v (p i) - realRow u.2 i| ≤ ulp n :=
  locate_at (π := id) ok p n is g sat unit

end ThreeBody.EndpointDiscovery.Hull

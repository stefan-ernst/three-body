module
public import ThreeBody.BlockSigned

/-! TB-70. Polynomial bit-stack programs on reduced signed rationals.
Every binary operation returns the exact `Wire.rat` encoding. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Fraction
open Wire Fast

theorem parts : Fast rat Signed.zn (fun x => (x.num,x.den)) := view fun _ => rfl
theorem num : Fast rat int Rat.num := (Signed.top.comp parts).congr fun _ => rfl
theorem den : Fast rat nat Rat.den := (Signed.bottom.comp parts).congr fun _ => rfl
theorem denominator : Fast rat int (fun x => (x.den : ℤ)) := Signed.ofNat.comp den
theorem negative : Fast rat bit (fun x => decide (x < 0)) :=
  (Signed.negative.comp num).congr fun x => by simp [Rat.num_neg]

theorem reduced {α : Type} {w : Wire α} {f : α → ℚ}
    (h : Fast w Signed.zn (fun x => ((f x).num,(f x).den))) : Fast w rat f :=
  h.recode fun _ => rfl

theorem normalize : Fast Signed.zn rat (fun x => mkRat x.1 x.2) := by
  have s := Signed.scanZN
  have g := Mag.gcd.comp (Signed.bottom.pair (Signed.magnitude.comp Signed.top) s)
  have a := Signed.floorDiv.comp (Signed.top.pair g s)
  have b := Mag.quotient.comp (Signed.bottom.pair g s)
  have nz := pos.comp Signed.bottom
  apply reduced
  refine (Fast.ite s nz (a.pair b s) (const s Signed.zn (0,1))).congr ?_
  rintro ⟨n,d⟩
  simp only [Rat.num_mkRat,Rat.den_mkRat,decide_eq_true_eq]
  by_cases e : d = 0
  · simp [e]
  simp [e,Nat.pos_of_ne_zero e]

theorem divInt : Fast Signed.zz rat (fun p => Rat.divInt p.1 p.2) := by
  have n := Fast.ite Signed.scan (Signed.negative.comp Signed.y)
    (Signed.neg.comp Signed.x) Signed.x
  refine (normalize.comp (n.pair (Signed.magnitude.comp Signed.y) Signed.scan)).congr ?_
  rintro ⟨a,b⟩
  simp only [Rat.mkRat_eq_divInt,Int.natCast_natAbs,decide_eq_true_eq]
  split
  · rename_i h; rw [abs_of_neg h,Rat.divInt_neg,neg_neg]
  · rw [abs_of_nonneg (by omega)]

theorem integer : Fast int rat (fun n => (n : ℚ)) := by
  apply reduced
  simpa only [Rat.num_intCast,Rat.den_intCast,Signed.zn] using
    (identity int).pair (const Scan.int nat 1) Scan.int

theorem natural : Fast nat rat (fun n => (n : ℚ)) := asRat Scan.nat (identity nat)

theorem neg : Fast rat rat (fun x => -x) := by
  apply reduced
  simpa only [Rat.neg_num,Rat.neg_den,Signed.zn] using (Signed.neg.comp num).pair den Scan.rat

theorem inv : Fast rat rat (fun x => x⁻¹) :=
  (divInt.comp (denominator.pair num Scan.rat)).congr fun x => (Rat.inv_def x).symm

theorem absolute : Fast rat rat (fun x => |x|) := by
  refine (Fast.ite Scan.rat negative neg (identity rat)).congr ?_
  intro x
  simp only [decide_eq_true_eq]
  split
  · exact (abs_of_neg (by assumption)).symm
  · exact (abs_of_nonneg (by exact not_lt.mp (by assumption))).symm

theorem floor : Fast rat int (fun x => ⌊x⌋) :=
  (Signed.floorDiv.comp parts).congr fun x => (Rat.floor_def x).symm

theorem floorNat : Fast rat nat (fun x => ⌊x⌋₊) :=
  (Signed.toNat.comp floor).congr Int.floor_toNat

def qq := rat.pair rat
theorem scan : Scan qq := Scan.rat.pair Scan.rat
theorem x : Fast qq rat Prod.fst := fst Scan.rat Scan.rat
theorem y : Fast qq rat Prod.snd := snd Scan.rat rat

theorem plus : Fast qq rat (fun p => p.1+p.2) := by
  have a := Signed.times.comp ((num.comp x).pair (denominator.comp y) scan)
  have b := Signed.times.comp ((denominator.comp x).pair (num.comp y) scan)
  have d := Signed.times.comp ((denominator.comp x).pair (denominator.comp y) scan)
  exact (divInt.comp ((Signed.plus.comp (a.pair b scan)).pair d scan)).congr
    fun p => (Rat.add_num_den ..).symm

theorem times : Fast qq rat (fun p => p.1*p.2) := by
  have a := Signed.times.comp ((num.comp x).pair (num.comp y) scan)
  have d := Mag.times.comp ((den.comp x).pair (den.comp y) scan)
  exact (normalize.comp (a.pair d scan)).congr fun p => (Rat.mul_eq_mkRat ..).symm

theorem minus : Fast qq rat (fun p => p.1-p.2) :=
  (plus.comp (x.pair (neg.comp y) scan)).congr fun _ => (sub_eq_add_neg ..).symm

theorem divide : Fast qq rat (fun p => p.1/p.2) :=
  (times.comp (x.pair (inv.comp y) scan)).congr fun _ => (div_eq_mul_inv ..).symm

theorem less : Fast qq bit (fun p => decide (p.1 < p.2)) :=
  (negative.comp minus).congr fun _ => by simp

theorem le : Fast qq bit (fun p => decide (p.1 ≤ p.2)) := by
  have rev := less.comp (y.pair x scan)
  refine (Fast.ite scan rev (const scan bit false) (const scan bit true)).congr ?_
  intro p
  simp only [decide_eq_true_eq]
  split
  · rename_i h; exact (decide_eq_false (not_le.mpr h)).symm
  · rename_i h; exact (decide_eq_true (not_lt.mp h)).symm

theorem equal : Fast qq bit (fun p => decide (p.1 = p.2)) := by
  refine (Fast.ite scan le (le.comp (y.pair x scan)) (const scan bit false)).congr ?_
  intro p
  simp only [decide_eq_true_eq]
  split
  · rename_i h
    exact decide_eq_decide.mpr (show p.2 ≤ p.1 ↔ p.1 = p.2 from
      ⟨fun r => le_antisymm h r,fun e => e ▸ le_rfl⟩)
  · rename_i h
    exact (decide_eq_false (fun e => h (le_of_eq e))).symm

end ThreeBody.BlockLearn.Binary.Fraction

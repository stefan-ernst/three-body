module
public import ThreeBody.BlockPowers

/-! TB-70. A coefficient is a sum of trains. Its energy includes
every ordered pair, so cancellation between equal powers is exact. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Tensor
open Wire Fast BlockTrain

variable {n : ℕ}
def Matches (x : Term) (a : Power × Net n) := x.1 = a.1 ∧ Represents x.2 a.2
abbrev Models (x : Series) (p : Poly n) := List.Forall₂ Matches x p

theorem Models.keys_eq {x : Series} {p : Poly n} (h : Models x p) :
    (keys x).toFinset = p.keys := by
  have e : x.map Prod.fst = p.map Prod.fst := by
    induction h with
    | nil => rfl
    | cons h _ ih => rw [List.map_cons,List.map_cons,h.1,ih]
  rw [keys,e,List.toFinset_dedup]; rfl

/-- Only for the proof. No expansion over words is run. -/
inductive Total : List Train → (Word n → ℚ) → Prop
  | empty : Total [] (fun _ => 0)
  | add {x l f} {a : Net n} : Represents x a → Total l f →
      Total (x::l) (fun w => a.read w + f w)

theorem Models.mask {x : Series} {p : Poly n} {m : Train} {a : Net n}
    (h : Models x p) (g : Represents m a) (e : Power) :
    Total (masked m x e) (a.times (Poly.coeff e p)).read := by
  induction h with
  | nil =>
    have z : (a.times (Poly.coeff e [])).read = fun _ => 0 := by
      funext w; simp [Poly.coeff]
    rw [z]; exact .empty
  | @cons x y l p h _ ih =>
    rw [Poly.coeff]
    by_cases he : e = y.1
    · have eq : (a.times (y.2.plus (Poly.coeff e p))).read =
          fun w => (a.times y.2).read w + (a.times (Poly.coeff e p)).read w := by
        funext w; simp [mul_add]
      rw [ite_eq_left he,eq]
      have m' : masked m (x::l) e = times m x.2 :: masked m l e := by
        simp [masked,select,h.1,he]
      rw [m']; exact .add (g.mul h.2) ih
    · rw [ite_eq_right he]
      have m' : masked m (x::l) e = masked m l e := by simp [masked,select,h.1,he]
      rw [m']; exact ih

theorem Total.one {y : List Train} {f : Word n → ℚ} {x : Train} {a : Net n}
    (h : Total y f) (g : Represents x a) :
    (y.map (inner x)).sum = ∑ w, a.read w * f w := by
  induction h with
  | empty => simp
  | add k _ ih =>
    simp only [List.map_cons,List.sum_cons,ih,g.inner_eq k,mul_add,Finset.sum_add_distrib]

theorem Total.pairs {x y : List Train} {f g : Word n → ℚ}
    (h : Total x f) (k : Total y g) :
    (Fast.cross inner x y).sum = ∑ w, f w*g w := by
  induction h with
  | empty => simp [Fast.cross]
  | add a _ ih =>
    rw [Fast.cross,List.flatMap_cons,List.sum_append,k.one a,← Fast.cross,ih]
    simp only [add_mul,Finset.sum_add_distrib]

theorem Models.gram_eq {x : Series} {p : Poly n} {m : Train} {a : Net n}
    (h : Models x p) (g : Represents m a) (e : Power) :
    gram (masked m x e) = (a.times (Poly.coeff e p)).energy := by
  rw [gram,(h.mask g e).pairs (h.mask g e),Net.energy_eq]; simp only [sq]

abbrev Task := Series × Train × ℚ
def task := series.pair (train.pair rat)
theorem scanTask : Scan task := scanS.pair (scanT.pair Scan.rat)
theorem data : Fast task series Prod.fst := fst scanS (scanT.pair Scan.rat)
theorem mask : Fast task train (fun p => p.2.1) :=
  (fst scanT Scan.rat).comp (snd scanS (train.pair rat))
theorem bound : Fast task rat (fun p => p.2.2) :=
  (snd scanT rat).comp (snd scanS (train.pair rat))

def good (t : Task) (e : Power) := decide
  (((keys t.1).length : ℚ)^2 * gram (masked t.2.1 t.1 e) ≤ t.2.2^2)
def test (t : Task) := decide (0 ≤ t.2.2) && (keys t.1).all (good t)

theorem Models.test_eq {x : Series} {p : Poly n} {m : Train} {a : Net n}
    (h : Models x p) (g : Represents m a) (b : ℚ) :
    test (x,m,b) = Poly.test a p b := by
  have card : (keys x).length = p.keys.card := by
    rw [← h.keys_eq]; exact (List.toFinset_card_of_nodup (List.nodup_dedup _)).symm
  apply Bool.eq_iff_iff.mpr
  simp only [test,good,Poly.test,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    card,h.gram_eq g,← h.keys_eq,List.mem_toFinset]

theorem good_fast : Fast (power.pair task) bit (fun p => good p.2 p.1) := by
  have s := scanP.pair scanTask
  have t := snd scanP task
  have p := data.comp t
  have count := (length scanP).comp (keys_fast.comp p)
  have a := Fraction.square.comp (castUnary.comp count)
  have b := Fraction.square.comp (bound.comp t)
  have terms := masked_fast.comp ((p.pair (fst scanP scanTask) s).pair (mask.comp t) s)
  exact ((a.qmul (gram_fast.comp terms) s).qle b s).congr fun _ => rfl

theorem test_fast : Fast task bit test := by
  have h := (allWith scanP scanTask good_fast).comp
    ((keys_fast.comp data).pair (identity _) scanTask)
  refine (Fast.ite scanTask ((const scanTask rat 0).qle bound scanTask) h
    (const scanTask bit false)).congr ?_
  intro p
  change (if decide (0 ≤ p.2.2) then (keys p.1).all (good p) else false) = _
  unfold test
  cases decide (0 ≤ p.2.2) <;> rfl

end ThreeBody.BlockLearn.Binary.Tensor

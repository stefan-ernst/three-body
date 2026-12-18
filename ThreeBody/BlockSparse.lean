module
public import ThreeBody.BlockConvert

/-! TB-70. Evaluate the actual sparse arithmetic of `Poly` by list
operations on explicit trains. Derivatives delete zero powers. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Tensor
open Wire Fast BlockTrain

def product (x y : Term) : Term := (x.1+y.1,times x.2 y.2)
def mul (x y : Series) := Fast.cross product x y
def atom (n : ℕ) (e : Power) (q : ℚ) : Series := [(e,single n q)]
def diag (x : Term) : Term :=
  ((0,x.1.1+x.1.2.1,x.1.2.2),relabel (fun d => (d.2.1,d.2.1,d.2.2)) x.2)
def edge (old : Bool) (n : ℕ) (x : Term) : Term :=
  ((x.1.1,0,x.1.2.2),times (single n ((if old then 1 else 0 : ℚ)^x.1.2.1))
    (relabel (fun d => (d.1,if old then d.2.2 else d.2.1,d.2.2)) x.2))
def diff (n : ℕ) (x : Term) : Term :=
  ((x.1.1,x.1.2.1-1,x.1.2.2),times (single n x.1.2.1) x.2)
def deriv (n : ℕ) (x : Series) :=
  (x.filter fun t => t.1.2.1 != 0).map (diff n)

theorem product_fast : Fast (term.pair term) term (fun p => product p.1 p.2) :=
  ((powerPlus.comp (key.parallel key scanA)).pair
    (times_fast.comp (network.parallel network scanA)) (scanA.pair scanA)).congr fun _ => rfl

theorem mul_fast : Fast (series.pair series) series (fun p => mul p.1 p.2) :=
  crossWith scanA scanA scanA product_fast

theorem atom_fast (e : Power) : Fast (unary.pair rat) series (fun p => atom p.1 e p.2) := by
  have s := Scan.unary.pair Scan.rat
  have a := (const s power e).pair single_fast s
  exact ((cons scanA).comp (a.pair (const s series []) s)).congr fun _ => rfl

theorem diag_fast : Fast series series (List.map diag) := by
  have h := Fast.add.comp ((v.comp key).pair (u.comp key) scanA)
  have a := (const scanA unary 0).pair (h.pair (ex.comp key) scanA) scanA
  have b := (relabel_fast (fun d => (d.2.1,d.2.1,d.2.2))).comp network
  exact mapList scanA scanA ((a.pair b scanA).congr fun _ => rfl)

theorem edge_fast (old : Bool) :
    Fast (series.pair unary) series (fun p => p.1.map (edge old p.2)) := by
  have s := scanA.pair Scan.unary
  have x := fst scanA Scan.unary
  have n := snd scanA unary
  have k := key.comp x
  have a := (u.comp k).pair ((const s unary 0).pair (ex.comp k) s) s
  have q := Fraction.power.comp ((v.comp k).pair (const s rat (if old then 1 else 0)) s)
  have c := single_fast.comp (n.pair q s)
  have b := (relabel_fast (fun d => (d.1,if old then d.2.2 else d.2.1,d.2.2))).comp
    (network.comp x)
  exact (mapWith scanA Scan.unary scanA
    (a.pair (times_fast.comp (c.pair b s)) s)).congr fun _ => rfl

theorem deriv_fast : Fast (series.pair unary) series (fun p => deriv p.2 p.1) := by
  have h : Fast term bit (fun t => t.1.2.1 != 0) :=
    (positive.comp (v.comp key)).congr fun _ => Bool.eq_iff_iff.mpr
      (by simp only [decide_eq_true_eq,bne_iff_ne,Nat.pos_iff_ne_zero])
  have s := scanA.pair Scan.unary
  have x := fst scanA Scan.unary
  have n := snd scanA unary
  have k := key.comp x
  have a := (u.comp k).pair ((pred.comp (v.comp k)).pair (ex.comp k) s) s
  have c := single_fast.comp (n.pair (castUnary.comp (v.comp k)) s)
  have b := times_fast.comp (c.pair (network.comp x) s)
  exact ((mapWith scanA Scan.unary scanA (a.pair b s)).comp
    ((filterList scanA h).left unary)).congr fun _ => rfl

namespace Models
variable {n : ℕ} {x y : Series} {p q : Poly n}
theorem append (h : Models x p) (g : Models y q) : Models (x++y) (p++q) := by
  induction h with
  | nil => exact g
  | cons a _ ih => exact .cons a ih

theorem multiply (h : Models x p) (g : Models y q) : Models (mul x y) (Poly.mul p q) := by
  induction h with
  | nil => exact .nil
  | cons a _ ih =>
    rw [mul,Fast.cross,List.flatMap_cons,Poly.mul,List.flatMap_cons]
    refine append ?_ ih
    rw [Models,List.forall₂_map_left_iff,List.forall₂_map_right_iff]
    exact g.imp (fun b c r => ⟨congrArg₂ (·+·) a.1 r.1,a.2.mul r.2⟩)

theorem diagonal (h : Models x p) : Models (x.map diag) (Poly.diag p) := by
  rw [Poly.diag,Models,List.forall₂_map_left_iff,List.forall₂_map_right_iff]
  exact h.imp (fun _ _ r => ⟨by simp only [diag,r.1],r.2.map _⟩)

theorem boundary (h : Models x p) (old : Bool) :
    Models (x.map (edge old n)) (Poly.boundary p old) := by
  rw [Poly.boundary,Models,List.forall₂_map_left_iff,List.forall₂_map_right_iff]
  refine h.imp fun _ _ r => ?_
  simp only [Matches,edge,r.1]
  exact ⟨trivial,(single_eq _).mul (r.2.map _)⟩

theorem derivative (h : Models x p) : Models (deriv n x) (Poly.derivV p) := by
  unfold deriv Poly.derivV
  induction h with
  | nil => exact .nil
  | @cons a b l p r _ ih =>
    simp only [List.filter_cons,r.1]
    split
    · apply List.Forall₂.cons _ ih
      simp only [Matches,diff,r.1]
      exact ⟨trivial,(single_eq _).mul r.2⟩
    · exact ih

end Models
end ThreeBody.BlockLearn.Binary.Tensor

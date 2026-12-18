module
public import ThreeBody.BlockSolveBits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-70. Arithmetic in Taylor leaves, without analytic hypotheses.
Order `j` has a common denominator `j! * A^(7j+1)`. The product of
two smaller factorials divides the factorial of their sum. The
exponent is linear in the order even for the quintic field. -/
@[expose] public section
namespace ThreeBody.BlockLearn
open BlockArc BlockCheck

theorem Grid.neg {d m : ℕ} {x : ℚ} (h : Grid d m x) : Grid d m (-x) :=
  ⟨by simpa using h.den,by simpa using h.mag⟩

namespace Cell
variable {D A R n u v h k M : ℕ} {p q : Seq}

def denom (A n u : ℕ) := n.factorial * A^(7*n+u)

def Level (A R n u h : ℕ) (p : Seq) :=
  ∀ j ≤ n, Grid (denom A j u) (R*j+h) (p j)

theorem Level.sub (a : Level A R n u h p) (b : Level A R n u h q) :
    Level A R n u (h+1) (p-q) := by
  intro i hi
  refine ⟨(Rat.sub_den_dvd_lcm ..).trans (Nat.lcm_dvd (a i hi).den (b i hi).den),?_⟩
  rw [Pi.sub_apply,← add_assoc,pow_succ,mul_two]
  exact (abs_sub ..).trans (add_le_add (a i hi).mag (b i hi).mag)

theorem Level.partial_conv (a : Level A R n u h p) (b : Level A R n v k q)
    (i : ℕ) (hi : i ≤ n) (s : Finset (ℕ × ℕ)) (hs : s ⊆ Finset.antidiagonal i) :
    Grid (denom A i (u+v)) (R*i+(h+k+(n+1))) (∑ l ∈ s, p l.1 * q l.2) := by
  have card := Finset.card_le_card hs
  rw [Finset.Nat.card_antidiagonal] at card
  refine (Grid.sum s _ (d := denom A i (u+v)) (h := R*i+(h+k)) ?_).weaken dvd_rfl (by omega)
  intro l hl
  have e := Finset.mem_antidiagonal.mp (hs hl)
  refine ((a l.1 (by omega)).mul (b l.2 (by omega))).weaken ?_ ?_
  · unfold denom
    rw [mul_mul_mul_comm,← pow_add,
      show 7*l.1+u+(7*l.2+v) = 7*i+(u+v) by omega,← e]
    exact Nat.mul_dvd_mul (Nat.factorial_mul_factorial_dvd_factorial_add _ _) dvd_rfl
  · rw [← e,mul_add]; omega

theorem Level.mul (a : Level A R n u h p) (b : Level A R n v k q) :
    Level A R n (u+v) (h+k+(n+1)) (conv p q) :=
  fun i hi => a.partial_conv b i hi _ (Finset.Subset.refl _)

theorem Level.cube (a : Level A R n 1 M p) :
    Level A R n 3 (M+M+(n+1)+M+(n+1)) (Cell.cube p) := (a.mul a).mul a

def growth (M D : ℕ) := 7*M+5*(D+1)+10

theorem rhs_grid {m : Body → ℚ} {z : Coord → Seq}
    (hm : ∀ i, Grid A M (m i)) (hz : ∀ i, Level A R n 1 M (z i)) (l : Coord) :
    Grid (denom A n 6) (R*n+growth M n) (rhs m z l n) := by
  rcases l with (⟨i,j⟩|⟨i,j⟩)|e
  · exact (hz _ n le_rfl).weaken
      (Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow _ (by omega))) (by unfold growth; omega)
  · rw [rhs]
    refine (Grid.sum Finset.univ _ (d := denom A n 6)
      (h := R*n+5*M+3*(n+1)+1) ?_).weaken dvd_rfl ?_
    · intro b _
      split
      · exact Grid.zero _ _
      refine ((hm b).mul ((((hz _).sub (hz _)).mul (hz _).cube) n le_rfl)).weaken ?_ (by omega)
      unfold denom
      rw [mul_left_comm,← pow_succ']
      exact Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow _ (by omega))
    · simp only [Finset.card_univ,Fintype.card_fin,Body,growth]; omega
  · rw [rhs]
    apply Grid.neg
    refine (Grid.sum Finset.univ _ (d := denom A n 6)
      (h := R*n+5*M+4*(n+1)+2) ?_).weaken dvd_rfl ?_
    · intro b _
      refine (((hz _).cube.mul (((hz _).sub (hz _)).mul ((hz _).sub (hz _)))) n
        le_rfl).weaken ?_ (by omega)
      exact Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow _ (by omega))
    · simp only [Finset.card_univ,Fintype.card_fin,Body,growth]; omega

theorem table_grid {m : Body → ℚ} {step : ℚ} {x : Start}
    (hm : ∀ i, Grid A M (m i)) (hs : Grid A 0 step) (hx : ∀ i, Grid A M (x i))
    (hn : n ≤ D) (i : Coord) :
    Level A (growth M D) n 1 M (fun j => table m step x n j i) := by
  induction n generalizing i with
  | zero =>
    intro j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    simpa [denom,table] using hx i
  | succ n ih =>
    intro j hj
    rw [table,BlockTrain.Net.tabulate_eq]
    dsimp only
    by_cases eq : j = n+1
    · subst j
      rw [Function.update_self,div_eq_mul_inv]
      have d : Grid (n+1) 0 ((n:ℚ)+1)⁻¹ := by
        constructor
        · rw [← Nat.cast_add_one,Rat.den_inv,Rat.num_natCast]
          rw [ite_eq_right (by omega),Int.natAbs_natCast]
        · rw [abs_of_pos (by positivity),pow_zero]
          exact inv_le_one_of_one_le₀ (by simp)
      have z := rhs_grid (n := n) (z := fun b j => table m step x n j b) hm
        (fun b => ih (by omega) b) i
      refine ((hs.mul z).mul d).weaken ?_ ?_
      · unfold denom
        rw [mul_left_comm A,← pow_succ',Nat.factorial_succ,mul_comm _ (n+1),← mul_assoc]
        exact Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow _ (by omega))
      · rw [Nat.mul_succ]
        unfold growth
        omega
    · rw [Function.update_of_ne eq]
      exact ih (by omega) i j (by omega)

theorem endpoint_grid {m : Body → ℚ} {step : ℚ} {x : Start}
    (hm : ∀ i, Grid A M (m i)) (hs : Grid A 0 step) (hx : ∀ i, Grid A M (x i))
    (i : Coord) (s : Finset ℕ) (sub : s ⊆ Finset.range (D+1)) :
    Grid (denom A D 1) (D+1+(growth M D*D+M)) (∑ j ∈ s, table m step x D j i) := by
  refine (Grid.sum s _ (h := growth M D*D+M) (d := denom A D 1) ?_).weaken dvd_rfl ?_
  · intro j hj
    have le := Nat.le_of_lt_succ (Finset.mem_range.mp (sub hj))
    exact (table_grid hm hs hx (le_refl D) i j le).weaken
      (Nat.mul_dvd_mul (Nat.factorial_dvd_factorial le) (Nat.pow_dvd_pow _ (by omega)))
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _)
  · exact Nat.add_le_add_right (by simpa using Finset.card_le_card sub) _

theorem denom_bound (hA : A ≤ 2^k) :
    denom A n u ≤ 2^(n*n+k*(7*n+u)) := by
  rw [denom]
  conv_rhs => rw [pow_add,pow_mul,pow_mul]
  exact Nat.mul_le_mul ((Nat.factorial_le_pow n).trans
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n)) (Nat.pow_le_pow_left hA _)

end Cell

namespace Setup
variable {c : Setup} {q : Query} {M : ℕ}

def commonDen (c : Setup) (q : Query) :=
  2^(c.D+1+c.depth) * ∏ i, (q.m i).den
def denBits (c : Setup) (M : ℕ) := c.D+1+c.depth+M*3

theorem common_pos (c : Setup) (q : Query) : 0 < c.commonDen q :=
  Nat.mul_pos (by positivity) (Finset.prod_pos fun _ _ => Rat.den_pos _)

theorem common_le (c : Setup) (m : ∀ i, Bits M (q.m i)) :
    c.commonDen q ≤ 2^(c.denBits M) := by
  rw [commonDen,denBits]
  conv_rhs => rw [pow_add,pow_mul]
  refine Nat.mul_le_mul_left _ ?_
  simpa [Body] using Finset.prod_le_pow_card Finset.univ
    (fun i => (q.m i).den) (2^M) (fun i _ => (m i).den)

theorem inputs {x : Start} (dx : c.Dyadic x) (m : ∀ i, Bits M (q.m i)) :
    (∀ i, Grid (c.commonDen q) (M+c.box) (q.m i)) ∧
    Grid (c.commonDen q) 0 (c.step q) ∧
    (∀ i, Grid (c.commonDen q) (M+c.box) (c.clip x i)) := by
  have le := Nat.dvd_mul_right (2^(c.D+1+c.depth)) (∏ i, (q.m i).den)
  refine ⟨fun i => ⟨dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem
    (fun j => (q.m j).den) (Finset.mem_univ i)) _,((m i).mono (Nat.le_add_right _ _)).mag⟩,
    ?_,fun i => ⟨(c.clipped dx i).trans ((Nat.pow_dvd_pow _ (Nat.le_add_right _ _)).trans le),
      (c.clip_bound x i).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))⟩⟩
  have g : Grid (2^c.depth) 0 (1/2^c.depth) :=
    ⟨by simp,by
      rw [pow_zero,one_div,abs_of_pos (by positivity)]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))⟩
  have a := g.weaken ((Nat.pow_dvd_pow _ (Nat.le_add_left _ _)).trans le) le_rfl
  unfold step Query.σ
  split
  · rw [neg_div]; exact a.neg
  · exact a

theorem taylor_bits {x : Start} (dx : c.Dyadic x) (m : ∀ i, Bits M (q.m i))
    (i : Coord) (s : Finset ℕ) (hs : s ⊆ Finset.range (c.D+1)) :
    let L := M+c.box
    Bits (c.D+1+(Cell.growth L c.D*c.D+L) + (c.D*c.D+c.denBits M*(7*c.D+1)))
      (∑ j ∈ s, Cell.table q.m (c.step q) (c.clip x) c.D j i) := by
  obtain ⟨hm,ht,hx⟩ := inputs dx m
  have hd := common_pos c q
  exact (Cell.endpoint_grid hm ht hx i s hs).bits
    (Nat.mul_pos (Nat.factorial_pos _) (by positivity)) (Cell.denom_bound (common_le c m))

end Setup
end ThreeBody.BlockLearn

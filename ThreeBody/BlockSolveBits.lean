module
public import ThreeBody.BlockBits
public import ThreeBody.BlockDifference
import Mathlib.Tactic.Positivity

/-! TB-70. Bit heights at the dictionary solves, including every
trial with incorrect budgets. A Cramer bound is used afresh for
each dual, so heights do not accumulate multiplicatively on pivots. -/
@[expose] public section
namespace ThreeBody.BlockLearn
open Matrix BlockArc BlockCheck
variable {b a r : ℕ} {L : Type}

abbrev UnitGrid (r : ℕ) (x : ℚ) := Grid (2^r) 0 x
def detBits (b r : ℕ) := b*b+r*b
def weightBits (b r : ℕ) := detBits b r + detBits b r

theorem det_bits {A : Basis b} (h : ∀ i j, UnitGrid r (A i j)) :
    Bits (detBits b r) A.det := by
  apply Grid.bits (d := (2^r)^b) _ (by positivity) (by rw [pow_mul])
  rw [det_apply']
  have entry (σ : Equiv.Perm (Fin b)) :
      Grid ((2^r)^b) 0 ((↑(↑(Equiv.Perm.sign σ):ℤ):ℚ) * ∏ i, A (σ i) i) := by
    have e : Grid 1 0 (↑(↑(Equiv.Perm.sign σ):ℤ):ℚ) := by
      constructor
      · simp
      · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with eq|eq <;> simp [eq]
    simpa only [Finset.card_univ,Fintype.card_fin,zero_mul,one_mul,zero_add] using
      e.mul (Grid.prod Finset.univ (fun i => A (σ i) i) (fun i _ => h _ _))
  refine ⟨(Grid.sum Finset.univ _ (fun i _ => entry i)).den,?_⟩
  refine (Finset.abs_sum_le_sum_abs ..).trans
    ((Finset.sum_le_card_nsmul _ _ (2^0:ℚ) (fun i _ => (entry i).mag)).trans ?_)
  simp only [nsmul_eq_mul,pow_zero,mul_one,Finset.card_univ,Fintype.card_perm,Fintype.card_fin]
  rw [pow_mul]
  exact_mod_cast (Nat.factorial_le_pow b).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le b)

def Table.OnGrid (a r : ℕ) (_ : ℕ) (t : Table b L) :=
  t.Valid a ∧ ∀ i j, UnitGrid r (t.rows i j)

namespace Table
variable {t : Table b L} {k : ℕ}

theorem solve_bits (ok : OnGrid a r k t) {x v : Row b} (hv : ∀ i, UnitGrid r (v i))
    (eq : mix t.rows x = v) (j : Fin b) : Bits (weightBits b r) (x j) := by
  have nz : t.rows.det ≠ 0 := by
    intro e
    have := ok.1.volume
    rw [e,abs_zero,zero_mul] at this
    exact (by positivity : (0:ℚ) < 2^t.used).not_ge this
  have ratio : x j = (t.rows.updateRow j v).det / t.rows.det := by
    rw [eq_div_iff nz,← eq,exchange]
  rw [ratio]
  refine (det_bits (r := r) ?_).div (det_bits ok.2)
  intro i l
  rw [updateRow_apply]
  split
  · exact hv _
  · exact ok.2 _ _

theorem dual_bits (ok : OnGrid a r k t) (i j : Fin b) :
    Bits (weightBits b r) (t.dual i j) := by
  refine solve_bits ok ?_ (ok.1.duality i) j
  intro l
  by_cases e : l = i
  · rw [e,Pi.single_eq_same]; exact Grid.one _ _
  · rw [Pi.single_eq_of_ne e]; exact Grid.zero _ _

theorem pivot_bits (ok : OnGrid a r k t) {v : Row b} (hv : ∀ i, UnitGrid r (v i))
    (i j l : Fin b) :
    let W := weightBits b r
    Bits (W+(W+W+W)+1+(W+W)+1) (pivot (t.solve v) j (t.dual i) l) := by
  have d := dual_bits ok i
  have s := solve_bits ok hv (exact_solve v ok.1)
  have q := (d j).div (s j)
  refine ((d l).sub (q.mul (s l))).add ?_
  split
  · exact q
  · exact Bits.zero _

theorem partial_sum (ok : OnGrid a r k t) {v : Row b} (hv : ∀ i, UnitGrid r (v i))
    (s : Finset (Fin b)) (l : Fin b) :
    Bits (b*(r+weightBits b r+1)) (∑ i ∈ s, v i * t.dual i l) := by
  have vb (i) : Bits r (v i) := by
    simpa only [zero_add] using (hv i).bits (by positivity) le_rfl
  exact (Bits.sum _ _ (fun i _ => (vb i).mul (dual_bits ok i l))).mono
    (Nat.mul_le_mul_right _ (by simpa using Finset.card_le_univ s))

theorem preserve (ok : OnGrid a r k t) {v : Row b} (hv : ∀ i, UnitGrid r (v i))
    {j : Fin b} (p : pick (t.solve v) = some j) (z : L) :
    OnGrid a r k (t.replace v j z) := by
  refine ⟨valid_replace _ ok.1 (fun i => by simpa using (hv i).mag) p z,fun i l => ?_⟩
  simp only [replace,updateRow_apply]
  split
  · exact hv _
  · exact ok.2 _ _

end Table

theorem div_dyadic (z : ℤ) (p : ℕ) : ((z:ℚ)/2^p).den ∣ 2^p := by
  apply Int.natCast_dvd_natCast.mp
  simpa [Rat.divInt_eq_div] using Rat.den_dvd z ((2:ℤ)^p)

theorem dummy_grid (le : a ≤ r) (z : L) (k : ℕ) :
    Table.OnGrid (b := b) a r k (Table.initial a z) := by
  have h := Table.start (b := b) a z
  refine ⟨h,fun i j => ⟨?_,by simpa using h.box i j⟩⟩
  by_cases e : i = j
  · simpa [Table.initial,e,one_div] using
      (div_dyadic 1 a).trans (Nat.pow_dvd_pow 2 le)
  · simp [Table.initial,e]

namespace Setup
variable (c : Setup)
/- The extra bit covers the launch shift even on a failed `u=0` trial. -/
def rowScale := c.a + (c.D+1+c.box)*c.deg*21
def Dyadic (x : Start) := ∀ i, (x i).den ∣ 2^(c.D+1)

theorem clipped {x : Start} (h : c.Dyadic x) (i : Coord) :
    ((c.clip x) i).den ∣ 2^(c.D+1) := by
  rw [clip,BlockTrain.Net.tabulate_eq]
  rcases max_choice (-(2:ℚ)^c.box) (min (2^c.box) (x i)) with e|e <;> rw [e]
  · simp [Rat.den_pow]
  rcases min_choice ((2:ℚ)^c.box) (x i) with e|e <;> rw [e]
  · simp [Rat.den_pow]
  exact h i

theorem scaled_grid {x : Start} (h : c.Dyadic x) (i : Coord) :
    UnitGrid (c.D+1+c.box) (c.clip x i / 2^c.box) := by
  constructor
  · rw [div_eq_mul_inv,pow_add]
    refine (Rat.mul_den_dvd ..).trans (Nat.mul_dvd_mul (c.clipped h i) ?_)
    simp
  · rw [abs_div,pow_zero,abs_of_pos (by positivity : (0:ℚ)<2^c.box)]
    exact (div_le_one (by positivity)).mpr (c.clip_bound _ _)

theorem feature_grid {x : Start} (h : c.Dyadic x) (i : Fin c.b) :
    UnitGrid c.rowScale (features c.box c.deg (c.clip x) i) := by
  let d := (c.D+1+c.box)*c.deg
  have term (j : Coord) : UnitGrid d
      ((c.clip x j / 2^c.box)^((index c.deg).symm i j).val) := by
    refine ((c.scaled_grid h j).pow _).weaken ?_ (by simp)
    rw [← pow_mul]
    exact Nat.pow_dvd_pow _ (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (Fin.isLt _)))
  refine (Grid.prod Finset.univ _ (fun j _ => term j)).weaken ?_ (by simp)
  rw [Finset.card_univ,Fintype.card_congr number,Fintype.card_fin,← pow_mul]
  exact Nat.pow_dvd_pow _ (Nat.le_add_left _ _)

theorem row_grid (q : Query) {x : Start} (h : c.Dyadic x) (i : Fin c.b) :
    UnitGrid c.rowScale ((c.program q).row x i) := by
  have inside := unitRow_eq (features c.box c.deg (c.clip x))
    (fun j => by simpa using (c.feature_grid h j).mag)
  simp only [Plan.row,program,inside]
  exact c.feature_grid h _

theorem launch_grid (q : Query) : c.Dyadic (launch q c.D) := by
  intro i
  apply dvd_trans _ (Nat.pow_dvd_pow 2 (Nat.le_succ c.D))
  rw [launch,BlockTrain.Net.tabulate_eq]
  rcases i with i|e
  · exact Grid.chop_den _ _
  · simp only [radical]
    simpa using div_dyadic (↑(Nat.sqrt ⌊(2^c.D:ℚ)^2 *
      (q.square (left e) (right e))⁻¹⌋₊)) c.D

theorem bump_grid (q : Query) (j : Coord) : c.Dyadic (c.bump q j) := by
  intro i
  rw [bump,Pi.add_apply]
  refine (Rat.add_den_dvd_lcm ..).trans (Nat.lcm_dvd (c.launch_grid q i) ?_)
  by_cases e : i = j
  · rw [e,Pi.single_eq_same]
    simpa [increment] using (div_dyadic 1 (6*c.u+1)).trans
      (Nat.pow_dvd_pow 2 (by unfold D; omega : 6*c.u+1 ≤ c.D+1))
  · rw [Pi.single_eq_of_ne e]; simp

def Priced (t : Table c.b c.Label) (v : Row c.b) :=
  let W := weightBits c.b c.rowScale
  (∀ j, Bits c.rowScale (v j)) ∧ (∀ i j, Bits W (t.dual i j)) ∧
  (∀ j, Bits W (t.solve v j)) ∧
  (∀ s : Finset (Fin c.b), ∀ j, Bits (c.b*(c.rowScale+W+1)) (∑ i ∈ s, v i * t.dual i j)) ∧
  (∀ i j l, Bits (W+(W+W+W)+1+(W+W)+1) (pivot (t.solve v) j (t.dual i) l))

/-- Instrument the same control path as `Plan.run`, testing the
dictionary before each pivot or interpolation. -/
def During (q : Query) : (n : ℕ) → Book c.b c.Label n → Start → Prop
  | 0,_,x => c.Dyadic x
  | n+1,(t,s),x =>
    let p := c.program q
    let v := p.row x
    c.Dyadic x ∧ c.Priced t v ∧
      match pick (t.solve v) with
      | none => True
      | some _ =>
        let l := p.run n s x
        During q n s x ∧ During q n l.2 (p.middle l.1.out)

theorem run_grid (q : Query) (n : ℕ) (s : Book c.b c.Label n) (x : Start)
    (ok : All (Table.OnGrid c.a c.rowScale) n s) (h : c.Dyadic x) :
    c.During q n s x ∧ All (Table.OnGrid c.a c.rowScale) n ((c.program q).run n s x).2 := by
  induction n generalizing x with
  | zero => exact ⟨h,ok⟩
  | succ n ih =>
    obtain ⟨t,s⟩ := s
    rw [All] at ok
    have v := c.row_grid q h
    have price : c.Priced t ((c.program q).row x) :=
      ⟨fun j => by simpa only [zero_add] using (v j).bits (by positivity) le_rfl,
       Table.dual_bits ok.1,Table.solve_bits ok.1 v (Table.exact_solve _ ok.1.1),
       Table.partial_sum ok.1 v,Table.pivot_bits ok.1 v⟩
    rw [During,Plan.run]
    dsimp only
    cases e : pick (t.solve ((c.program q).row x)) with
    | none => exact ⟨⟨h,price,trivial⟩,ok⟩
    | some j =>
      obtain ⟨hl,sl⟩ := ih s x ok.2 h
      let l := ((c.program q).run n s x).1
      have mid : c.Dyadic ((c.program q).middle l.out) := by
        intro i
        rw [Plan.middle,BlockTrain.Net.tabulate_eq]
        exact (Grid.chop_den _ _).trans (Nat.pow_dvd_pow 2 (Nat.le_succ c.D))
      obtain ⟨hr,sr⟩ := ih _ _ sl mid
      exact ⟨⟨h,price,hl,hr⟩,Table.preserve ok.1 v e _,sr⟩

theorem solves (q : Query) :
    let s := fresh c.a (c.program q).zero c.n
    c.During q c.n s (launch q c.D) ∧ ∀ j, c.During q c.n s (c.bump q j) := by
  have ok := all_fresh c.a (c.program q).zero (Table.OnGrid (b := c.b) c.a c.rowScale)
    (fun k => dummy_grid (Nat.le_add_right _ _) _ _) c.n
  exact ⟨(c.run_grid q _ _ _ ok (c.launch_grid q)).1,
    fun j => (c.run_grid q _ _ _ ok (c.bump_grid q j)).1⟩

end Setup
end ThreeBody.BlockLearn

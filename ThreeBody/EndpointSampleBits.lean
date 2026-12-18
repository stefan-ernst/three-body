module

public import ThreeBody.EndpointQueries
public import ThreeBody.EndpointMonomials
public import ThreeBody.BlockInputBits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-108. R20a §§3–4. Arbitrary rational tiles and varying
subdivision depths. Clear the *current* rows, not the pivot history. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Storage
open BlockArc BlockCheck EndpointForms Matrix
open BlockLearn (Bits)

theorem product {ι : Type} {h : ℕ} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, Bits h (f i)) : Bits (s.card*h) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact Bits.one _
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.succ_mul,add_comm]
    exact (hf i (by simp)).mul (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

variable {h b a : ℕ}

def detHeight (b h : ℕ) := b*b + h*(b*b)*b
def dualHeight (b h : ℕ) := detHeight b h + detHeight b h

theorem matrix {A : BlockLearn.Basis b} (sz : ∀ i j, Bits h (A i j))
    (unit : ∀ i j, |A i j| ≤ 1) : Bits (detHeight b h) A.det := by
  let f (ij : Fin b × Fin b) := (A ij.1 ij.2).den
  let d := ∏ ij, f ij
  have pos : 0 < d := Finset.prod_pos fun _ _ => Rat.den_pos _
  have small : d ≤ 2^(h*(b*b)) := by
    rw [pow_mul]
    simpa [d] using Finset.prod_le_pow_card Finset.univ f (2^h)
      (fun i _ => (sz i.1 i.2).den)
  have entry (i j) : BlockLearn.Grid d 0 (A i j) :=
    ⟨Finset.dvd_prod_of_mem f (Finset.mem_univ (i,j)),by simpa using unit i j⟩
  have mag : |A.det| ≤ (2:ℚ)^(b*b) := by
    refine (BlockLearn.Table.det_unit unit).trans ?_
    rw [pow_mul]
    exact_mod_cast (Nat.factorial_le_pow b).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le b)
  apply BlockLearn.Grid.bits (d := d^b) _ (pow_pos pos _) (by
    rw [pow_mul _ (h*(b*b))]; exact Nat.pow_le_pow_left small _)
  refine ⟨?_,mag⟩
  rw [det_apply']
  apply (BlockLearn.Grid.sum (d := d^b) (h := 0) _ _ ?_).den
  intro σ _
  have sign : BlockLearn.Grid 1 0 (↑(↑(Equiv.Perm.sign σ):ℤ):ℚ) := by
    constructor
    · simp
    · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simp [e]
  simpa only [Finset.card_univ,Fintype.card_fin,zero_mul,one_mul,zero_add] using
    sign.mul (BlockLearn.Grid.prod Finset.univ (fun i => A (σ i) i) (fun i _ => entry _ _))

theorem dual {t : Samples b} (ok : t.Valid a) (sz : ∀ i j, Bits h (t.rows i j)) (i j) :
    Bits (dualHeight b h) (t.dual i j) := by
  have nz : t.rows.det ≠ 0 := by
    intro e
    have v := ok.volume
    rw [e,abs_zero,zero_mul] at v
    exact (by positivity : (0:ℚ) < 2^t.used).not_ge v
  have eq : t.dual i j = (t.rows.updateRow j (Pi.single i 1)).det / t.rows.det := by
    rw [eq_div_iff nz,← ok.duality,BlockLearn.exchange]
  rw [eq]
  apply Bits.div (matrix ?_ ?_) (matrix sz ok.box)
  · intro k l
    rw [updateRow_apply,Pi.single_apply]
    split
    · split
      · exact Bits.one _
      · exact Bits.zero _
    · exact sz _ _
  · intro k l
    rw [updateRow_apply,Pi.single_apply]
    split
    · split <;> norm_num
    · exact ok.box _ _

structure TileSize (h : ℕ) (u : Tile) : Prop where
  center : ∀ k, Bits h (u.center k)
  radius : Bits h u.radius

private theorem descent (test : Tile → Bool) (n : ℕ) (u : Tile) (i : Physical) :
    (Tile.bisect test n u i).den ∣ (u.center i).den * u.radius.den * 2^n := by
  suffices aux : ∀ (k : ℕ) (v : Tile) (d : ℕ), (v.center i).den ∣ d → v.radius.den ∣ d →
      (Tile.bisect test k v i).den ∣ d * 2^k from
    aux n u _ (dvd_mul_right ..) (dvd_mul_left ..)
  intro k
  induction k with
  | zero => intro v d hd _; simpa [Tile.bisect] using hd
  | succ k ih =>
    intro v d hc hr
    rw [Tile.bisect,pow_succ',← mul_assoc]
    cases e : v.children.find? test with
    | none => exact ih v _ (dvd_mul_of_dvd_left hc _) (dvd_mul_of_dvd_left hr _)
    | some w =>
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some e)
      have half : (v.radius / 2).den ∣ d * 2 := by
        rw [div_eq_mul_inv]
        exact (Rat.mul_den_dvd ..).trans (Nat.mul_dvd_mul hr (by norm_num))
      refine ih (v.child s) _ ?_ half
      apply (Rat.add_den_dvd_lcm ..).trans
      apply Nat.lcm_dvd (dvd_mul_of_dvd_left hc _)
      split <;> simpa using half

def sampleHeight (h n : ℕ) := h+1+(h+h+n)

theorem sample {u : Tile} (sz : TileSize h u) (test : Tile → Bool) (n : ℕ) (i : Physical) :
    Bits (sampleHeight h n) (Tile.bisect test n u i) := by
  let z := Tile.bisect test n u
  have d := (dist_le_pi_dist _ _ i).trans (Tile.inside test n u)
  have e : |z i - u.center i| ≤ u.radius := by
    rw [Real.dist_eq] at d
    exact_mod_cast (show |(z i:ℝ) - u.center i| ≤ (u.radius:ℝ) from d)
  apply BlockLearn.Grid.bits (d := (u.center i).den * u.radius.den * 2^n)
    _ (by positivity) (by
      rw [pow_add,pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul (sz.center i).den sz.radius.den) le_rfl)
  refine ⟨descent ..,?_⟩
  rw [pow_succ,mul_two]
  have tri := abs_sub_le (z i) (u.center i) 0
  rw [sub_zero,sub_zero] at tri
  exact tri.trans (add_le_add (e.trans ((le_abs_self _).trans sz.radius.mag)) (sz.center i).mag)

def rowHeight (h d : ℕ) := h*d + 18*(h*d)

theorem row {m : Monomials b} (size : Bits h m.K) {x : Answer} (small : ∀ i, Bits h (x i))
    (j : Fin b) : Bits (rowHeight h m.D) (m.features.row x j) := by
  simp only [Features.row,Monomials.features,MvPolynomial.eval_monomial,Finsupp.prod_pow]
  apply Bits.mul (((size.pow _).inv).mono (Nat.mul_le_mul_left _ (m.degree j)))
  have deg (k) : m.power j k ≤ m.D := (Finsupp.le_degree k _).trans (m.degree j)
  simpa [Physical,Body] using product Finset.univ (fun i => x i ^ m.power j i)
    (fun i _ => ((small i).pow _).mono (Nat.mul_le_mul_left h (deg i)))

def rows (b a s h d : ℕ) :=
  a + rowHeight (sampleHeight h (Features.levels b a s h d)) d

theorem table {m : Monomials b} {u : Tile} (sz : TileSize h u) (size : Bits h m.K)
    (box : ∀ x, u.contains x → ‖x‖ ≤ (m.K:ℝ)) (test : Test) (V : Source) (s a n : ℕ) :
    let p := m.features.patch test V u s a
    let t := p.loop n p.startTable
    t.Valid a ∧ (∀ i j, Bits (rows b a s h m.D) (t.rows i j)) ∧
      ∀ i j, Bits (dualHeight b (rows b a s h m.D)) (t.dual i j) := by
  let p := m.features.patch test V u s a
  let H := rows b a s h m.D
  have loop (k : ℕ) (t : Samples b) (ok : t.Valid a) (sm : ∀ i j, Bits H (t.rows i j)) :
      (p.loop k t).Valid a ∧ ∀ i j, Bits H ((p.loop k t).rows i j) := by
    induction k generalizing t with
    | zero => exact ⟨ok,sm⟩
    | succ k ih =>
      rw [Patch.loop]
      cases e : p.select t with
      | none => exact ⟨ok,sm⟩
      | some x =>
        simp only
        cases v : BlockLearn.pick (t.solve (p.row x)) with
        | none => exact ⟨ok,sm⟩
        | some j =>
          change m.features.select test V u s t = some x at e
          simp only [Features.select] at e
          split at e
          · obtain rfl := Option.some.inj e
            let ask := test V (m.features.violations t)
            let d := m.features.depth u t s
            let z := Tile.bisect ask d u
            have big : m.features.J ≤ 2^m.D := by
              change (m.D:ℚ) ≤ _
              exact_mod_cast (Nat.lt_two_pow_self (n := m.D)).le
            have limit := Features.depth_bound ((le_abs_self _).trans sz.radius.mag) big s ok
            have unit (i) : |m.features.row z i| ≤ 1 := by
              have le := (m.regular box).unit _ (Tile.inside ask d u) i
              rw [← Features.row_eq] at le
              exact_mod_cast le
            apply ih _ (BlockLearn.Table.valid_replace _ ok unit v _)
            intro i l
            simp only [BlockLearn.Table.replace,updateRow_apply]
            split
            · have inputs (i) : Bits (sampleHeight h (Features.levels b a s h m.D)) (z i) :=
                (sample sz ask d i).mono (by unfold sampleHeight d; omega)
              exact (row (size.mono (by unfold sampleHeight; omega)) inputs l).mono
                (Nat.le_add_left ..)
            · exact sm _ _
          · contradiction
  have init (i j : Fin b) : Bits H (p.startTable.rows i j) := by
    simp only [p,Patch.startTable,Features.patch,BlockLearn.Table.initial,Matrix.smul_apply,
      smul_eq_mul,Matrix.one_apply]
    split
    · rw [mul_one]; exact (Bits.two a).inv.mono (Nat.le_add_right ..)
    · rw [mul_zero]; exact Bits.zero _
  obtain ⟨ok,sm⟩ := loop n p.startTable (BlockLearn.Table.start ..) init
  exact ⟨ok,sm,dual ok sm⟩

end ThreeBody.EndpointDiscovery.Storage

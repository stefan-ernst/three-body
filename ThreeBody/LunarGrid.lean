module
public import ThreeBody.CellScaleLearner
public import ThreeBody.BlockComplete
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-149. A single binary machine for all mass triples, from an
ambient family of stable physical graphs. The hypothesis only tests
derivatives and complex patches at the reference motions. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget.Lunar
open BlockArc BlockCheck BlockLearn Filter MeasureTheory Set

def center {F : Type} [Field F] (m : Body → F) (x : Fin 12 → F) (b : Fin 2) :=
  let r := fun i k => x (index ((b,i),k))
  let s := fun k => -(m 1 * r 0 k + m 2 * r 1 k) / (m 0 + m 1 + m 2)
  ![s,r 0 + s,r 1 + s]

variable {m : Body → ℚ} (hm : ∀ i, 0 < m i)

def state (m : Body → ℚ) (x : Space) := center (fun i => (m i:ℝ)) x

def Family (m : Body → ℚ) : Prop :=
  ∃ S : Set Space, 0 < volume S ∧ ∀ x ∈ S,
    (∀ i j : Body, i ≠ j → 0 < separation (state m x 0 i) (state m x 0 j)) ∧
    StableGraph m (graph (state m x 0) (state m x 1))

include hm

theorem centered_zero (y : Launch) (b : Fin 2) (k : Body) :
    ∑ i, m i * center m y b i k = 0 := by
  have h := add_pos (add_pos (hm 0) (hm 1)) (hm 2)
  simp [Fin.sum_univ_three,center]
  field_simp
  ring

private theorem change_center (x : Space) (y : Launch) (b : Fin 2) (i k : Body) :
    |state m x b i k - ((center m y b i k : ℚ):ℝ)| ≤ 2 * ‖x - embed y‖ := by
  let r := ‖x - embed y‖
  let u := fun (z : Space) j => z (index ((b,j),k))
  have near (j) : |u x j - u (embed y) j| ≤ r :=
    norm_le_pi_norm (x-embed y) (index ((b,j),k))
  have pos (j) : (0:ℝ) < m j := by exact_mod_cast hm j
  have shift : |state m x b 0 k - state m (embed y) b 0 k| ≤ r := by
    change |-(↑(m 1) * u x 0 + ↑(m 2) * u x 1) / _ -
      -(↑(m 1) * u (embed y) 0 + ↑(m 2) * u (embed y) 1) / _| ≤ r
    have total := add_pos (add_pos (pos 0) (pos 1)) (pos 2)
    rw [← sub_div,neg_sub_neg,abs_div,abs_sub_comm,abs_of_pos total,
      div_le_iff₀ total,add_sub_add_comm,← mul_sub,← mul_sub]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos (pos 1),abs_of_pos (pos 2)]
    exact (add_le_add (mul_le_mul_of_nonneg_left (near 0) (pos 1).le)
      (mul_le_mul_of_nonneg_left (near 1) (pos 2).le)).trans
        (by nlinarith [mul_nonneg (pos 0).le (show 0 ≤ r from norm_nonneg _)])
  have cast : ((center m y b i k : ℚ):ℝ) = state m (embed y) b i k := by
    fin_cases i <;> simp [center,state,embed]
  rw [cast]
  have other (j : Fin 2) :
      |u x j + state m x b 0 k - (u (embed y) j + state m (embed y) b 0 k)| ≤ 2*r := by
    rw [add_sub_add_comm,two_mul]
    exact (abs_add_le _ _).trans (add_le_add (near j) shift)
  fin_cases i
  · exact shift.trans (by change r ≤ 2*r; linarith [show 0 ≤ r from norm_nonneg _])
  · exact other 0
  · exact other 1

private theorem sizes (a : Anchor) :
    ∃ h : ℕ, ∀ B y, embed y ∈ box a → dyadic B y →
      ∀ T p, let q : Query := ⟨m,center m y 0,center m y 1,T,p⟩
      (∀ i j, i ≠ j → 0 < q.square i j) →
      (∀ t, (Uniform.inputSize B q+4)^2 ≤ t → Uniform.Horizon q 9 t) →
      Uniform.Promised 9 2 (height h B) q := by
  obtain ⟨h₀,f⟩ := fixed 0 a
  let h := h₀ + ∑ i, ((m i).num.natAbs + (m i).den)
  have bits (i) : Bits h (m i) := by
    have bound : (m i).num.natAbs + (m i).den ≤ h :=
      le_add_left (Finset.single_le_sum (f := fun j => (m j).num.natAbs + (m j).den)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    have := Nat.lt_two_pow_self (n := h)
    constructor <;> omega
  refine ⟨2*h+1,?_⟩
  intro B y hy grid T p q apart theory
  have input (b : Fin 2) (i k : Body) : Bits (height (2*h+1) B) (center m y b i k) := by
    have row (j) := f.relative_bits hy grid (index ((b,j),k))
    have base := (((bits 1).mul (row 0)).add ((bits 2).mul (row 1))).neg.div
      (((bits 0).add (bits 1)).add (bits 2))
    have : h₀ ≤ h := Nat.le_add_right _ _
    fin_cases i
    · exact base.mono (by unfold height; omega)
    · exact ((row 0).add base).mono (by unfold height; omega)
    · exact ((row 1).add base).mono (by unfold height; omega)
  exact ⟨fun i => (bits i).mono (by unfold height; omega),input 0,input 1,hm,apart,
    fun t ht => theory t ((Nat.pow_le_pow_left (by unfold Uniform.inputSize height; omega) 2).trans ht)⟩

private theorem ready {x : Space}
    (apart : ∀ i j : Body, i ≠ j → 0 < separation (state m x 0 i) (state m x 0 j))
    (stable : StableGraph m (graph (state m x 0) (state m x 1))) :
    ∃ C start, InputReady horizon m (center m) C start x := by
  let z := graph (state m x 0) (state m x 1)
  let δ := 1/(‖z‖+1)
  have hd : 0 < δ := by unfold δ; positivity
  have gap (i j) (ij : i ≠ j) : δ ≤ separation (state m x 0 i) (state m x 0 j) := by
    have g := apart i j ij
    have inv := norm_le_pi_norm z (.inr (edgeId i j))
    unfold z at inv
    rw [reciprocal _ _ i j ij,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr g),
      ← one_div,div_le_iff₀ g] at inv
    unfold δ z
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hl : 0 < loss δ := by unfold loss; positivity
  obtain ⟨k,all⟩ := stable.tubes apart (loss δ) hl
  obtain ⟨e,safe⟩ := Cell.depth m (show 1 ≤ (2:ℝ)^k+1 from le_add_of_nonneg_left (by positivity))
  obtain ⟨d,de,l,dl,kl,r,hr,tubes⟩ := all e
  obtain ⟨Q,deg,fit⟩ := Chart.promise l d k dl hr
  obtain ⟨C,N,run⟩ := CellScale.training_input m k d l dl kl Q deg
  have small := PlanetaryBlocks.horizons (b := 1) (by norm_num) (by norm_num : (0:ℝ) ≤ 16) hd
  obtain ⟨s,late⟩ := eventually_atTop.1 (tubes.and small)
  refine ⟨C,s+5*(N+20*l+10+d),?_⟩
  intro B big y _ near T ht p q
  obtain ⟨tube,room⟩ := late B (by omega)
  have le : 16 * ‖x - embed y‖ ≤ δ := by
    apply (mul_le_mul_of_nonneg_left near (by norm_num : (0:ℝ) ≤ 16)).trans
    simpa [div_eq_mul_inv] using (room 1 zero_le_one (by simp)).le
  obtain ⟨sep,dist⟩ := input_graph_transfer (q := q) (v := state m x 1) hd gap
    (norm_nonneg _) le (change_center hm x y 0) (change_center hm x y 1)
  have sign : |q.σ| = 1 := by unfold Query.σ; split <;> norm_num
  have close : ‖z - graph q.input.p q.input.v‖ ≤ loss δ / 2^B := by
    rw [div_eq_mul_one_div]
    exact dist.trans (mul_le_mul_of_nonneg_left near hl.le)
  obtain ⟨w,flow,G,φ,real,bounds⟩ := tube q close q.σ sign
  let n := d+B/5
  have hn : 20*l+10 ≤ n := by unfold n; omega
  have clear := Chart.mesh_le (m := l) (d := d) (B := B) le_rfl
  exact ⟨sep,(run n (by unfold n; omega) B (by unfold n; omega) q rfl sep (date_cover ht)
    (safe d de q.σ sign.le) w flow r G φ (le_trans (by positivity) hr) real _ clear bounds
    (fun u hu => fit n hn u hu _ clear w flow G φ bounds)).1⟩

theorem transfer (A : Algorithm) (family : Family m) : GridInput horizon m (center m) A := by
  obtain ⟨S,pos,ok⟩ := family
  obtain ⟨_,done⟩ := grid_input A m (center m) (sizes hm) pos (fun _ => horizon)
    (fun _ _ => by unfold horizon; positivity)
    (fun x hx => ⟨0,ready hm (ok x hx).1 (ok x hx).2⟩)
  exact done

omit hm in
theorem machine : ∃ A : Algorithm, ∀ mass : Body → ℚ, (∀ i, 0 < mass i) →
    Family mass → GridInput horizon mass (center mass) A := by
  obtain ⟨e,Q,trial⟩ := Binary.Trial.implementation
  exact ⟨⟨e,Q,trial⟩,fun _ pos => transfer pos _⟩

end ThreeBody.PredictionTarget.Lunar

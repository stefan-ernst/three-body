module
public import EulerPrecision
public import WindowLocal.EndpointSwitch
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! TB-108. Fixed rational data, integer physical dates. The second
solution witnesses a permitted change at the first cell endpoint. -/
@[expose] public noncomputable section
namespace ThreeBody.Foundation.EulerTail.Precision
open Space (Triple3)
open Space.Newton Space.Tidal.Scattering Real Set
open Local Local.BlockArc Local.BlockCheck

def circle (n : ℕ) : Query :=
  ⟨![20/7,2/7,20/7], ![![-1,0,0],![0,0,0],![1,0,0]],
    ![![0,1,0],![0,0,0],![0,-1,0]], n, 88⟩

theorem launch (n : ℕ) :
    (circle n).input.m = weights M ∧ unpack (orbit 0) = (circle n).input.p ∧
    unpack (spin 0) = (circle n).input.v := by
  rw [reference.1,reference.2]
  refine ⟨?_,?_,?_⟩
  · funext i
    fin_cases i <;> norm_num [Query.input,circle,weights,M]
  · funext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Query.input,circle,line,A,unpack,PiLp.neg_apply]
  · funext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Query.input,circle,line,B,unpack,PiLp.neg_apply]

theorem gap_eq (x : Curve) (t : ℝ) :
    separation (unpack (x t) 0) (unpack (x t) 1) = gap x t := by
  rw [← norm_gap]; rfl

theorem component (P : Triple3) (i j : Body) : |unpack P i j| ≤ ‖P‖ := by
  rw [Prod.norm_def,Prod.norm_def]
  fin_cases i
  · exact (PiLp.norm_apply_le P.1 j).trans (le_max_left ..)
  · exact (PiLp.norm_apply_le P.2.1 j).trans ((le_max_left ..).trans (le_max_right ..))
  · exact (PiLp.norm_apply_le P.2.2 j).trans ((le_max_right ..).trans (le_max_right ..))

theorem coordinate (P Q : Triple3) (i j : Body) :
    |unpack P i j - unpack Q i j| ≤ ‖P-Q‖ := by
  have le := component (P-Q) i j
  fin_cases i <;> exact le

theorem lift_bound {P V : Triple3} (a : Apart P (19/20)) (b : ‖P‖ ≤ 2) (d : ‖V‖ ≤ 2) :
    ‖graph (unpack P) (unpack V)‖ ≤ 2 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  rintro ((⟨i,j⟩|⟨i,j⟩)|e) <;> rw [Real.norm_eq_abs]
  · exact (component P i j).trans b
  · exact (component V i j).trans d
  · have le : 19/20 ≤ separation (unpack P (left e)) (unpack P (right e)) := by
      rw [← norm_gap]
      fin_cases e
      · exact a.1
      · exact a.2.1
      · exact a.2.2
    rw [graph,abs_of_pos (inv_pos.mpr (lt_of_lt_of_le (by norm_num) le))]
    exact (inv_anti₀ (by norm_num) le).trans (by norm_num)

theorem phase (n : ℕ) (t : ℝ) :
    e (turnDate n-t) = e (-t) ∧ f (turnDate n-t) = f (-t) := by
  have c : cos (turnDate n) = 1 := cos_nat_mul_two_pi _
  have s : sin (turnDate n) = 0 := by
    simpa [turnDate] using (sin_periodic.nat_mul ⌈(n:ℝ)/(2*π)⌉₊ 0)
  simp [e,f,turn,side,cos_sub,sin_sub,c,s]

theorem early {n : ℕ} (hn : 1 ≤ n) (t : ℝ) (ht : t ≤ 1) :
    ‖orbit t - revX (turnDate n) t‖ ≤ 1/2^(3*n)/16 ∧
    ‖spin t - revV (turnDate n) t‖ ≤ 1/2^(3*n)/16 := by
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h : 0 ≤ turnDate n-t := by linarith [(window n).1]
  have er : exp (-L*(turnDate n-t)) ≤ 8/2^(3*n) := by
    have le := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ exp 1 by linarith [add_one_le_exp 1]) (3*(n-1))
    rw [← exp_nat_mul,mul_one] at le
    have high : (↑(3*(n-1):ℕ):ℝ) ≤ L*(turnDate n-t) := by
      rw [Nat.cast_mul,Nat.cast_sub hn,Nat.cast_one,Nat.cast_ofNat]
      nlinarith [limits.1,(window n).1]
    rw [neg_mul,exp_neg,show 3*n = 3*(n-1)+3 by omega,pow_add]
    exact (inv_anti₀ (by positivity) (le.trans (exp_le_exp.mpr high))).trans (by
      field_simp
      norm_num)
  obtain ⟨a,b⟩ := approach h
  rw [base,(phase n t).1] at a
  rw [(phase n t).2] at b
  rw [orbit,base,revX,norm_sub_rev,spin,revV,neg_sub_neg]
  unfold amp at a b
  rw [show (8:ℝ)/2^(3*n) = 8*(1/2^(3*n)) by ring] at er
  constructor <;> linarith [exp_pos (-L*(turnDate n-t))]

open Local.EndpointDiscovery Local.EndpointDomain Local.BlockLearn.Binary

theorem box {n : ℕ} {x v : Curve} (ok : Admissible n x v) :
    Switch.PathBox (circle n) (fun t => unpack (x t)) (fun t => unpack (v t)) := by
  constructor
  · rw [(launch n).1]
    simpa only [circle,Rat.cast_natCast] using ok.1
  · intro t ht
    obtain ⟨a,b,d⟩ := ok.2 t (by simpa only [circle,Rat.cast_natCast] using ht)
    exact lift_bound a b d

/-- The actual state requires only a rotation at the requested time.
The alternative fails even the exact first-gap identity, at every
possible switch date (including the final one). -/
theorem direct (n : ℕ) :
    let x := fun t => unpack (orbit t)
    let v := fun t => unpack (spin t)
    Local.Spatial.Clip.Arc (circle n).input x v n ∧
    (∀ y w, Local.Spatial.Clip.Arc (circle n).input y w n →
      ∀ t ∈ Icc (0:ℝ) n, x t = y t ∧ v t = w t) ∧
    ∀ t ∈ Icc (0:ℝ) n, separation (x t 0) (x t 1) = 1 ∧
      gap (revX (turnDate n)) t < 1 := by
  intro x v
  have arc : Local.Spatial.Clip.Arc (circle n).input x v n := by
    apply (Local.Spatial.Clip.arc_iff (Nat.cast_nonneg _)).mpr
    refine ⟨?_,(launch n).2.1,(launch n).2.2⟩
    rw [(launch n).1]
    exact (circular_ok n).1
  refine ⟨arc,fun y w h t ht => arc.unique h (by rwa [uIcc_of_le (Nat.cast_nonneg _)]),?_⟩
  intro t ht
  exact ⟨(gap_eq orbit t).trans (constant t),
    (unequal (sub_nonneg.mpr (ht.2.trans (window n).1))).1⟩

/-- Every proof in this verifier pays for first-cell instability,
even with the exact rational launch and an arbitrary number of levels. -/
theorem required_order {n : ℕ} (hn : 1 ≤ n) :
    (∀ d, Pass (circle n) d → 3*n < d.order) ∧
    (∃ d, Pass (circle n) d ∧ Storage.recordWire.len d = shortest (circle n)) ∧
    3*n < shortest (circle n) := by
  refine Switch.obstruction (box (circular_ok n)) (launch n).2.1 (launch n).2.2 ?_ ?_
    (box (reverse_ok (window n).1)) ?_ ?_
  · apply le_trans _ (norm_le_pi_norm _ (.inl (.inl (0,0))))
    norm_num [Local.EndpointRelation.start,graph,physical,Query.input,circle]
  · simpa [circle] using hn
  · intro t ht i j
    obtain ⟨a,b⟩ := early hn t ht.2
    exact ⟨(coordinate _ _ i j).trans a,(coordinate _ _ i j).trans b⟩
  · rw [gap_eq,gap_eq,constant]
    simp only [circle,Rat.cast_natCast,Local.BlockLearn.ulp]
    linarith only [separated n]

open Filter Polynomial

theorem expensive (P : ℕ[X]) :
    ∀ᶠ j : ℕ in atTop, P.eval (query.len (circle (2^j))) < shortest (circle (2^j)) := by
  filter_upwards [Switch.superpolynomial (circle 0) P] with j small
  have le : P.eval (query.len (circle (2^j))) < 2^j := by
    simpa only [circle,Nat.cast_pow,Nat.cast_ofNat] using small
  exact le.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans_lt
    (required_order (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) (n := j))).2.2)

end ThreeBody.Foundation.EulerTail.Precision

module

public import ThreeBody.BoxCheck
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-67. A second finite test pays for uncertainty in the launch.
Only the centre answer is read. No exact-real choice of a cell. -/
@[expose] public section
namespace ThreeBody.BoxCheck
open BlockArc BlockTrain BlockColumns PredictionTarget Set
variable {n : ℕ}

def oscillation (p : Family n) : Bool :=
  decide (∀ e ∈ keys p, e ≠ 0 → Poly.test order (collect e p) (1 / (keys p).card) = true)

def robust (c : Certificate) : Bool :=
  decide (∀ rev l, oscillation (lines ((c.data rev).Y (.inl l))) = true)

noncomputable section
variable {z : Param} {q : Cell} {c : Certificate}

theorem linear_weight (hz : ‖z‖ ≤ 1) (e : Key) (he : e ≠ 0) :
    weight 0 e = 0 ∧ |weight z e| ≤ ‖z‖ := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  change e i ≠ 0 at hi
  constructor
  · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  let f := e - Pi.single i 1
  have eq : e = Pi.single i 1 + f := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [f]
      omega
    simp [f,Pi.single_eq_of_ne hj]
  have prod : weight z e = z i * weight z f := by
    conv_lhs => rw [eq]
    simp only [weight,Pi.add_apply,pow_add,Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ h
      simp [Pi.single_eq_of_ne h]
    · simp
  rw [prod,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (unit_weight z hz _)).trans
    (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ _)

theorem variation (p : Family n) (ok : oscillation p = true) (hz : ‖z‖ ≤ 1)
    {w : Word n} (active : order.read w = 1) {v : ℝ} (hv : v ∈ Icc 0 1) :
    |value z w 0 v 0 p - value 0 w 0 v 0 p| ≤ ‖z‖ := by
  have h := of_decide_eq_true ok
  rw [regroup z _ _ _ _ p (keys p) (Finset.Subset.refl _),
    regroup 0 _ _ _ _ p (keys p) (Finset.Subset.refl _),← Finset.sum_sub_distrib]
  rcases (keys p).eq_empty_or_nonempty with empty|ne
  · simp [empty]
  have hn : (0:ℝ) < (keys p).card := by exact_mod_cast Finset.card_pos.mpr ne
  refine (Finset.abs_sum_le_sum_abs ..).trans
    ((Finset.sum_le_sum (g := fun _ => ‖z‖ / (keys p).card) ?_).trans ?_)
  case refine_2 => rw [Finset.sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hn.ne']
  intro e mem
  by_cases he : e = 0
  · simp [he,weight]; positivity
  obtain ⟨zero,small⟩ := linear_weight hz e he
  have bd := Poly.certified _ _ 0 v 0 (h e mem he) active ⟨le_rfl,zero_le_one⟩ hv (by simp)
  push_cast at bd
  rw [zero,zero_mul,sub_zero,abs_mul,div_eq_mul_one_div]
  exact mul_le_mul small bd (abs_nonneg _) (norm_nonneg _)

theorem stable_answer (ok : check q c = true) (guard : robust c = true) (hz : ‖z‖ ≤ 1)
    {T : ℝ} (date : |T| ≤ horizon q.B) (l : Physical) :
    |answer c z T l - answer c 0 T l| ≤ ‖z‖ := by
  have len := (show accepts q c from of_decide_eq_true ok).2.2.2.1
  have h : |T| * 2^c.d ∈ Icc 0 (↑(2^c.n:ℕ):ℝ) :=
    ⟨by positivity,(mul_le_mul_of_nonneg_right date (by positivity)).trans (by exact_mod_cast len)⟩
  have j := BlockMesh.index (by positivity : 0 < 2^c.n) (|T| * 2^c.d)
  have hd := of_decide_eq_true guard (decide (T < 0)) l
  have v := variation _ hd hz (ordered _ _ 0 j le_rfl) (BlockMesh.unit h)
  rw [(Data.line_at z _ _ _ _ _ _).1,(Data.line_at 0 _ _ _ _ _ _).1] at v
  exact v

/-- A dyadic reply at precision `B+p+4`, used as the rational anchor,
is sufficient for every passing robust certificate. -/
theorem oracle (ok : check q c = true) (guard : robust c = true)
    (x : Space) (near : ‖x - embed q.corner‖ ≤ 1/2^(q.B+q.p+4))
    (T : ℚ) (date : |T| ≤ horizon q.B) :
    Correct ⟨fun i => masses q.μ i,absolute q.μ (flatten.symm x 0),
      absolute q.μ (flatten.symm x 1)⟩ T q.p (fun i => readout c 0 T i) := by
  let z : Param := (2:ℝ)^q.B • (x - embed q.corner)
  have fit : ‖z‖ ≤ 1/(10*2^q.p) := by
    rw [show z = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left near (by positivity : (0:ℝ) ≤ 2^q.B)).trans ?_
    rw [pow_add,pow_add]
    field_simp
    norm_num
  have hz : ‖z‖ ≤ 1 := fit.trans
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (by linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := q.p)]) |>.trans (by norm_num))
  have eq : launchAt q z = x := by
    funext i
    simp [launchAt,z,embed]
  have ht : |(T:ℝ)| ≤ horizon q.B := by exact_mod_cast date
  have corr := approximate ok hz T ht (out := fun i => (readout c 0 T i : ℝ)) fun i => by
    rw [readout_eq,show embed 0 = 0 by ext; simp [embed]]
    exact (stable_answer ok guard hz ht i).trans fit
  rwa [input,eq] at corr

end
end ThreeBody.BoxCheck

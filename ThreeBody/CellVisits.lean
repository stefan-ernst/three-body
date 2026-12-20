module
public import ThreeBody.CellDegree
public import ThreeBody.PhaseDrift
public import ThreeBody.PredictionTranslate
public import ThreeBody.PredictionModes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! TB-159. Bounded gaps by compactness of the reduced orbit, not
ergodicity of a particular sampled translation. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget.CellDegree
open Set Metric

private theorem gaps (w : Five) (δ : ℝ) (pos : 0 < δ) :
    ∃ R : ℝ, ∀ t : ℝ, ∃ u : ℝ, |u-t| ≤ R ∧ ∃ z : Fin 5 → ℤ,
      ‖u • w - fun i => (z i : ℝ)‖ < δ := by
  let a := fun t : ℝ => fun i => Int.fract (t * w i)
  have sub : range a ⊆ Icc (0 : Five) (fun _ => 1) := by
    rintro _ ⟨t,rfl⟩
    exact ⟨fun _ => Int.fract_nonneg _,fun _ => (Int.fract_lt_one _).le⟩
  obtain ⟨F,sel,fin,cover⟩ :=
    finite_approx_of_totallyBounded (isCompact_Icc.totallyBounded.subset sub) δ pos
  choose! b hb using (show ∀ x ∈ F, ∃ t, a t = x from fun _ h => sel h)
  obtain ⟨R,bd⟩ := (fin.image (fun x => |b x|)).bddAbove
  refine ⟨R,fun t => ?_⟩
  obtain ⟨x,hx,close⟩ := mem_iUnion₂.mp (cover (mem_range_self t))
  refine ⟨t-b x,by simpa using bd (mem_image_of_mem _ hx),
    fun i => ⌊t*w i⌋ - ⌊b x*w i⌋,?_⟩
  rw [mem_ball,dist_eq_norm,← hb x hx] at close
  convert close using 2
  ext i
  simp only [a,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Int.cast_sub,Int.fract]
  ring

private theorem repeat_levels {F : Five → ℝ} (cont : Continuous F) (per : PeriodOne F)
    (θ w : Five) (u v : ℝ) (diff : F (θ+u • w) < F (θ+v • w)) :
    ∃ (m : ℚ) (e l : ℕ), Visits (fun t => F (θ+t • w)) m (1/(e+1:ℝ)) (l+1) := by
  obtain ⟨m,lo,hi⟩ := exists_rat_btwn diff
  obtain ⟨e,small⟩ := exists_nat_one_div_lt
    (lt_min (sub_pos.mpr lo) (sub_pos.mpr hi))
  let ε := 1/(e+1:ℝ)
  have openSet : IsOpen {y : Five | F (θ+u • w+y) < m-ε ∧ (m:ℝ)+ε < F (θ+v • w+y)} :=
    (isOpen_lt (cont.comp (continuous_const.add continuous_id)) continuous_const).inter
      (isOpen_lt continuous_const (cont.comp (continuous_const.add continuous_id)))
  obtain ⟨δ,pos,inside⟩ := isOpen_iff.mp openSet 0 (by
    simp only [mem_ofPred_eq,add_zero,ε]
    constructor <;> linarith [(lt_min_iff.mp small).1,(lt_min_iff.mp small).2])
  obtain ⟨R,returning⟩ := gaps w δ pos
  obtain ⟨l,large⟩ := exists_nat_gt (R+|u|+|v|)
  refine ⟨m,e,l,fun t => ?_⟩
  obtain ⟨a,near,z,hz⟩ := returning t
  let y := a • w - fun i => (z i:ℝ)
  have pair := inside (show y ∈ ball 0 δ by rwa [mem_ball,dist_zero_right])
  have eq (s : ℝ) : F (θ+(a+s) • w) = F (θ+s • w+y) := by
    rw [← per (θ+s • w+y) z,add_smul]
    unfold y
    congr 1
    abel
  have bd (s : ℝ) : |a+s-t| ≤ R+|s| := by
    rw [show a+s-t = a-t+s by ring]
    exact (abs_add_le ..).trans (add_le_add_left near _)
  exact ⟨⟨a+u,by linarith [bd u,abs_nonneg v],(eq u).trans_lt pair.1⟩,
    ⟨a+v,by linarith [bd v,abs_nonneg u],pair.2.trans_eq (eq v).symm⟩⟩

def Motion (μ : ℚ) (x : Space) (q v : Path 3) :=
  Solves (fun i => (masses μ i:ℝ)) univ q v ∧
  q 0 = absolute μ (flatten.symm x 0) ∧ v 0 = absolute μ (flatten.symm x 1)

abbrev Label := Body × Body × ℚ × ℕ × ℕ
def Signal (μ : ℚ) (d : Label) (x : Space) :=
  ∃ q v, Motion μ x q v ∧ Visits (fun t => q t d.1 d.2.1)
    d.2.2.1 (1/(d.2.2.2.1+1:ℝ)) (d.2.2.2.2+1)

theorem visible {μ : ℚ} {K : Five → Relative} {w : Five} (turn : Turns μ K w)
    (cont : Continuous K) (per : PeriodOne K) (θ : Five)
    (spin : 0 < angular (fun i => (masses μ i:ℝ))
      (absolute μ (K θ 0)) (absolute μ (K θ 1)) 2) :
    ∃ d, Signal μ d (flatten (K θ)) := by
  let q := fun t : ℝ => absolute μ (K (θ+t • w) 0)
  have varies : ∃ i k u v, q u i k < q v i k := by
    by_contra! same
    have zero : absolute μ (K θ 1) = 0 := by
      funext i k
      have eq : (fun t => q t i k) = fun _ => q 0 i k :=
        funext fun t => le_antisymm (same i k 0 t) (same i k t 0)
      have h := (turn θ).velocity 0 trivial i k
      change HasDerivAt (fun t => q t i k) _ _ at h
      rw [eq] at h
      simpa using h.unique (hasDerivAt_const (0:ℝ) (q 0 i k))
    simp [zero,angular,weighted,cross] at spin
  obtain ⟨i,k,u,v,lt⟩ := varies
  let F := fun x : Five => absolute μ (K x 0) i k
  have c : Continuous F := by
    fin_cases i <;> simp [F,absolute] <;> fun_prop
  obtain ⟨m,e,l,h⟩ := repeat_levels c (fun x z => by simp [F,per x z]) θ w u v lt
  exact ⟨(i,k,m,e,l),q,_,⟨turn θ,by simp [q],by simp⟩,h⟩

private theorem linear (μ a : ℝ) (x : Pair3) :
    absolute μ (a • x) = a • absolute μ x := by
  funext i k
  fin_cases i <;> simp [absolute] <;> ring

theorem scaled_motion {μ : ℚ} {x : Space} {q v : Path 3} (h : Motion μ x q v)
    {s : ℝ} (hs : 0 < s) :
    Motion μ (scale x s) (PhaseDrift.pos q s⁻¹) (PhaseDrift.vel v s⁻¹) := by
  have scale0 : flatten.symm (scale x s) 0 = s^2 • flatten.symm x 0 := by
    funext i k
    change scale x s (index ((0,i),k)) = s^2 * x (index ((0,i),k))
    simp [scale,weight]
    field_simp
  have scale1 : flatten.symm (scale x s) 1 = s⁻¹ • flatten.symm x 1 := by
    funext i k
    change scale x s (index ((1,i),k)) = s⁻¹ * x (index ((1,i),k))
    simp [scale,weight,div_eq_inv_mul]
  refine ⟨PhaseDrift.similarity_on h.1 (by positivity) (fun _ _ => trivial),?_,?_⟩
  · simp [PhaseDrift.pos,h.2.1,scale0,linear,inv_pow]
  · simp [PhaseDrift.vel,h.2.2,scale1,linear]

end ThreeBody.PredictionTarget.CellDegree

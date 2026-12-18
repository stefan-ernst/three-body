module

public import ThreeBody.EndpointRobustSize
public import ThreeBody.EndpointComplete
public import ThreeBody.SpatialPrediction
import ThreeBody.BlockWireSize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-108. A first-cell switch in a certificate, with one exact
launch. The second physical solution need not start at that launch.
Neither orbit comes with a proof of membership in the tables. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Switch
open BlockArc BlockCheck EndpointDomain PredictionTarget Set
open BlockLearn (ulp ulp_pos ulp_anti)
open EndpointRelation (start)

structure PathBox (q : Query) (x v : Path 3) : Prop where
  sol : Solves q.input.m (Icc 0 q.T) x v
  bound : ∀ t ∈ Icc (0:ℝ) q.T, ‖graph (x t) (v t)‖ ≤ 2

variable {q : Query} {c : Data} {x v y w : Path 3}

theorem step_small (a : Pass q c) : |(step q c : ℝ)| ≤ 1 := by
  have scale : 1 ≤ BlockLearn.Cell.scale q.m := by
    let i : Coord := .inl (.inl (0,0))
    have eq : Chart.mass (BlockLearn.Cell.raw q.m i) = 1 :=
      Chart.mass_X (.inl (.inr (0,0)) : Coord)
    exact eq.ge.trans (Finset.single_le_sum (f := fun j => Chart.mass (BlockLearn.Cell.raw q.m j))
      (fun _ _ => Chart.mass_nonneg _) (Finset.mem_univ i))
  have le := le_mul_of_one_le_right (abs_nonneg (step q c : ℝ)) scale
  have b := le_mul_of_one_le_right (le_trans (abs_nonneg _) le) (one_le_pow₀ a.small.1 (n := 5))
  linarith only [le,b,a.small.2]

def sample (q : Query) (c : Data) (x v : Path 3) (k : ℕ) :=
  graph (x (k*(step q c:ℝ))) (v (k*(step q c:ℝ)))

theorem date (q : Query) (c : Data) : ((2^top c:ℕ):ℝ)*(step q c:ℝ) = q.T := by
  rw [step]
  push_cast
  field_simp

theorem PathBox.advance (p : PathBox q x v) (a : Pass q c) (box : 2 ≤ (c.R:ℝ))
    (pos : 0 ≤ (step q c:ℝ)) (k : ℕ) (lt : k < 2^top c) :
    valid (sample q c x v (k+1)) ∧
    realStep q.m (step q c) (sample q c x v k) = sample q c x v (k+1) := by
  let h := (step q c:ℝ)
  have mem (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (k+t)*h ∈ Icc (0:ℝ) q.T := by
    have b : (k:ℝ)+1 ≤ ((2^top c:ℕ):ℝ) := by exact_mod_cast lt
    exact ⟨mul_nonneg (add_nonneg (by positivity) ht.1) pos,
      (mul_le_mul_of_nonneg_right (by linarith [ht.2]) pos).trans_eq (date q c)⟩
  have final : (↑(k+1:ℕ):ℝ)*h ∈ Icc (0:ℝ) q.T := by
    rw [Nat.cast_add,Nat.cast_one]; exact mem 1 ⟨zero_le_one,le_rfl⟩
  refine ⟨⟨p.sol.apart _ final,rfl⟩,step_eq a.small ?_ ?_⟩
  · exact (p.bound _ (by simpa only [add_zero] using mem 0 ⟨le_rfl,zero_le_one⟩)).trans box
  · let u : Spatial.Input := ⟨q.input.m,x 0,v 0⟩
    have flight : Spatial.Clip.Flight (BlockArc.launch u false) x v q.T := ⟨p.sol,rfl,rfl⟩
    refine ⟨fun t => graph (x ((k+t)*h)) (v ((k+t)*h)),by simp [sample,h],
      by simp [sample,h],fun t ht => ⟨(p.bound _ (mem t ht)).trans box,?_⟩⟩
    have rate := (trace_deriv flight (mem t ht)).scomp t
      (((hasDerivAt_id' t).const_add (k:ℝ)).mul_const h)
    simpa [BlockArc.trace,sign,u,Function.comp_def,h,Query.input] using! rate

/-- Jump at index one, then take exact cells of the other orbit. -/
theorem read (a : Pass q c) (box : 2 ≤ (c.R:ℝ)) (pos : 0 ≤ (step q c:ℝ))
    (p : PathBox q x v) (init : x 0 = q.input.p) (speed : v 0 = q.input.v)
    (u : PathBox q y w)
    (near : dist (sample q c x v 1) (sample q c y w 1) ≤ noise c) :
    ∀ i, |graph (y q.T) (w q.T) (.inl i) - (c.answer i:ℝ)| ≤ 1/(10*2^q.p) := by
  let z (k : ℕ) := if k = 0 then start q else sample q c y w k
  have first : sample q c x v 0 = start q := by simp [sample,init,speed,start]
  have jumps (k : ℕ) (lt : k < 2^top c) :
      valid (z (k+1)) ∧ dist (realStep q.m (step q c) (z k)) (z (k+1)) ≤ noise c := by
    obtain ⟨good,eq⟩ := u.advance a box pos k lt
    simp only [z,Nat.succ_ne_zero,↓reduceIte]
    refine ⟨good,?_⟩
    split
    · subst k
      rw [← first,(p.advance a box pos 0 lt).2]
      exact near
    · rw [eq,dist_self]
      exact dist_nonneg.trans near
  have ans := (a.disturbed z (by simp [z]) jumps).2
  simpa only [z,ne_of_gt (by positivity : (0:ℕ) < 2^top c),↓reduceIte,sample,date] using ans

theorem close {x v y w : Body → Vec 3} {ε : ℝ} (pos : 0 ≤ ε)
    (b : ‖graph x v‖ ≤ 2) (d : ‖graph y w‖ ≤ 2)
    (px : ∀ i k, |x i k-y i k| ≤ ε/16) (pv : ∀ i k, |v i k-w i k| ≤ ε/16)
    (ax : ∀ i j, i ≠ j → 0 < separation (x i) (x j))
    (ay : ∀ i j, i ≠ j → 0 < separation (y i) (y j)) :
    dist (graph x v) (graph y w) ≤ ε := by
  apply (dist_pi_le_iff pos).mpr
  intro i
  rw [Real.dist_eq]
  rcases i with ((⟨i,k⟩|⟨i,k⟩)|e)
  · exact (px i k).trans (by linarith)
  · exact (pv i k).trans (by linarith)
  · let u := separation (x (left e)) (x (right e))
    let s := separation (y (left e)) (y (right e))
    have ne : left e ≠ right e := by fin_cases e <;> decide
    have hu : 0 < u := ax _ _ ne
    have hs : 0 < s := ay _ _ ne
    have iu : |u⁻¹| ≤ 2 := (norm_le_pi_norm (graph x v) (.inr e)).trans b
    have is : |s⁻¹| ≤ 2 := (norm_le_pi_norm (graph y w) (.inr e)).trans d
    have gap : |s-u| ≤ 4*(ε/16) := by
      rw [abs_sub_comm]
      exact Spatial.change_bound x y _ _ (by positivity) px
    change |u⁻¹-s⁻¹| ≤ ε
    rw [show u⁻¹-s⁻¹ = (s-u)*(u⁻¹*s⁻¹) by field_simp,abs_mul,abs_mul]
    exact (mul_le_mul gap (mul_le_mul iu is (abs_nonneg _) (by norm_num)) (by positivity)
      (by positivity)).trans (by linarith)

/-- Linear order obstruction from two bounded exact trajectories.
Only the first one has the specified initial state. -/
theorem obstruction (p : PathBox q x v) (init : x 0 = q.input.p) (speed : v 0 = q.input.v)
    (launch : 1 ≤ ‖start q‖) (datePos : 1 ≤ (q.T:ℝ)) (u : PathBox q y w) {k : ℕ}
    (early : ∀ t ∈ Icc (0:ℝ) 1, ∀ i j,
      |x t i j-y t i j| ≤ ulp k/16 ∧ |v t i j-w t i j| ≤ ulp k/16)
    (apart : 2*ulp q.p < separation (x q.T 0) (x q.T 1) - separation (y q.T 0) (y q.T 1)) :
    (∀ d, Pass q d → k < d.order) ∧
      (∃ d, Pass q d ∧ Storage.recordWire.len d = shortest q) ∧ k < shortest q := by
  have lower (d : Data) (a : Pass q d) : k < d.order := by
    by_contra! low
    have box : 2 ≤ (d.R:ℝ) := by linarith [a.launch_room]
    let h := (step q d:ℝ)
    have pos : 0 ≤ h := by
      have nn : 0 ≤ (q.T:ℝ) := by linarith
      rw [show h = (q.T:ℝ)/2^top d by simp [h,step]]
      positivity
    have hs : h ∈ Icc (0:ℝ) 1 := ⟨pos,(le_abs_self _).trans (step_small a)⟩
    have ht : h ∈ Icc (0:ℝ) q.T := ⟨pos,hs.2.trans datePos⟩
    have floor : ulp k ≤ noise d := by
      rw [noise]
      linarith [ulp_anti low,mul_le_mul_of_nonneg_right box (ulp_pos d.order).le,ulp_pos d.order]
    have same := read a box pos p init speed p (by rw [dist_self]; exact (ulp_pos _).le.trans floor)
    have other := read a box pos p init speed u (by
      simp only [sample,Nat.cast_one,one_mul]
      exact (close (ulp_pos k).le (p.bound h ht) (u.bound h ht) (fun i j => (early h hs i j).1)
        (fun i j => (early h hs i j).2) (p.sol.apart h ht) (u.sol.apart h ht)).trans floor)
    have diff (i j) : |x q.T i j-y q.T i j| ≤ 2*(1/(10*2^q.p)) := by
      let z := (d.answer (.inl (i,j)):ℝ)
      have e : |x q.T i j-z| ≤ 1/(10*2^q.p) := same (.inl (i,j))
      have f : |y q.T i j-z| ≤ 1/(10*2^q.p) := other (.inl (i,j))
      linarith [abs_sub_le (x q.T i j) z (y q.T i j),abs_sub_comm z (y q.T i j)]
    have gap := (le_abs_self _).trans (Spatial.change_bound _ _ 0 1 (by positivity) diff)
    have small : 4*(2*(1/(10*2^q.p))) ≤ 2*ulp q.p := by unfold ulp; field_simp; norm_num
    exact apart.not_ge (gap.trans small)
  have arc : Spatial.Clip.Arc q.input x v q.T :=
    (Spatial.Clip.arc_iff (by linarith : 0 ≤ (q.T:ℝ))).mpr ⟨p.sol,init,speed⟩
  obtain ⟨i,pass⟩ := Mesh.complete truth_exact arc
  obtain ⟨d,ok,eq⟩ := (shortest_spec pass).1
  refine ⟨lower,⟨d,ok,eq⟩,?_⟩
  rw [← eq]
  apply (lower d ok).trans_le
  simp only [Storage.recordWire,BlockLearn.Binary.Wire.via_len,BlockLearn.Binary.Wire.pair_len,
    BlockLearn.Binary.Wire.unary_len]
  omega

open BlockLearn.Binary Filter Polynomial

/-- Vary only the date field. A linear lower bound in integer time
beats every polynomial in the actual binary query length. -/
theorem superpolynomial (q : Query) (P : ℕ[X]) :
    ∀ᶠ j : ℕ in atTop, P.eval (query.len {q with T := 2^j}) < 2^j := by
  let B : ℕ[X] := 22*(4*(C (query.len q)+X)+7)+(C q.p+1)
  filter_upwards [(Mesh.slower (P.comp B)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with j small
  have bound : query.len {q with T := 2^j} ≤ B.eval j := by
    simp only [B,eval_add,eval_mul,eval_C,eval_X,eval_one,eval_ofNat]
    have bits := (Trial.fields q).1
    exact query_len (q := {q with T := 2^j}) (h := query.len q+j)
      ⟨fun i => (bits.mass i).mono (Nat.le_add_right ..),
       fun i k => (bits.pos i k).mono (Nat.le_add_right ..),
       fun i k => (bits.vel i k).mono (Nat.le_add_right ..),
       (BlockLearn.Bits.two j).mono (Nat.le_add_left ..)⟩
  rw [eval_comp] at small
  apply (Engine.monotone P bound).trans_lt
  have lt := (div_lt_iff₀ (by positivity : (0:ℝ) < 2^j)).mp small
  rw [one_mul] at lt
  exact_mod_cast lt

end ThreeBody.EndpointDiscovery.Switch

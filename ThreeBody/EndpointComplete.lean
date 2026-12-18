module

public import ThreeBody.EndpointMesh
public import ThreeBody.EndpointTubes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! R20a §4. Finite completeness of the exchange construction on the
entire signed ordinary domain, relative to Boolean real tests. No bound
on the successful index. No flow data occur in `Mesh.trial`. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Mesh
open BlockArc BlockCheck EndpointForms Spatial.Clip Set
open BlockLearn (ulp ulp_pos ulp_anti)
variable {q : Query}

private theorem fine {r : ℝ} (hr : 0 < r) (M : ℝ) : ∃ d, M * ulp d ≤ r := by
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (M/r) (by norm_num : (1:ℝ) < 2)
  refine ⟨d,?_⟩
  rw [ulp,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),mul_comm r]
  exact ((div_lt_iff₀ hr).mp hd).le

private theorem scaling {L : ℝ} {a : ℕ} (ha : 8*L ≤ 2^a) (e m j : ℕ) (hj : j < m) :
    8*L * ulp (e+a*(m-j)) ≤ ulp (e+a*(m-(j+1))) := by
  have eq : e+a*(m-j) = a + (e+a*(m-(j+1))) := by
    rw [show m-j = m-(j+1)+1 by omega,mul_add,mul_one]
    omega
  rw [eq]
  exact (mul_le_mul_of_nonneg_right ha (ulp_pos _).le).trans_eq (by
    unfold ulp; rw [pow_add]; field_simp)

theorem good (t : Track q) (mass : ∀ i, 0 < q.m i)
    (apart : ∀ i j, i ≠ j → 0 < q.square i j) :
    ∃ B d e a p N l, (grid t.m t.R B d e a p N l).Promise q t.C t.W t.A t.L := by
  obtain ⟨B,hB⟩ := pow_unbounded_of_one_lt (t.R:ℝ) (by norm_num : (1:ℝ) < 2)
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt (8*t.L) (by norm_num : (1:ℝ) < 2)
  have w := t.width t.m
  obtain ⟨e,he⟩ := fine (show (0:ℝ) < min (t.w t.m / 16) (1/(100*2^q.p)) by positivity) 1
  rw [one_mul,le_min_iff] at he
  let r (j : ℕ) := ulp (e+a*(t.m-j))
  have small (j : ℕ) (hj : j ≤ t.m) : r j ≤ t.w j / 16 :=
    (ulp_anti (Nat.le_add_right _ _)).trans
      (he.1.trans (div_le_div_of_nonneg_right (t.anti hj) (by norm_num)))
  have zero : 0 < r 0 := ulp_pos _
  obtain ⟨d,hd⟩ := fine (show 0 < r 0 / 8 by positivity) (t.R:ℝ)
  obtain ⟨p,hp⟩ := fine zero
    (1000*((1:ℝ)+1)*(t.L+1)*(Grid.growth 1 t.L)^t.m)
  have lp := zero_lt_one.trans_le t.large
  have up := ulp_pos p
  obtain ⟨l,hl⟩ := fine (show 0 < min (ulp p / t.L) (t.w t.m / 16) by positivity) 2
  obtain ⟨thin,tiny⟩ := le_min_iff.mp hl
  have fit : t.L * (2 * ulp l) ≤ ulp p := by rw [mul_comm]; exact (le_div_iff₀ lp).mp thin
  obtain ⟨N,hN⟩ := exists_nat_gt ((t.R:ℝ) * 2^l)
  let g := grid t.m t.R B d e a p N l
  have rad (j : ℕ) : g.r j = r j := by simp [g,grid,Grid.r,r,ulp]
  have coverW (j) (hj : j ≤ t.m) (x) (hx : x ∈ t.W j) :
      ∃ i, (tile N l i).contains x :=
    cover ((mul_le_mul_of_nonneg_right (t.bounded hj hx).1 (by positivity)).trans hN.le)
  have outer (j) (hj : j < t.m) (x) (hx : x ∈ g.enlarged t.C t.A j) (y)
      (dy : dist y x ≤ 2 * ulp l) : y ∈ t.C j :=
    t.outer hj (show g.r j ≤ t.w j / 16 by rw [rad]; exact small j hj.le) hx
      (dy.trans (tiny.trans (div_le_div_of_nonneg_right (t.anti hj.le) (by norm_num))))
  refine ⟨B,d,e,a,p,N,l,mass,apart,t.small,hB.le,fun _ hx => t.roomW (Nat.zero_le _) hx,
    fun _ _ => rfl,fun j _ x _ => t.compose j x,fun j _ => t.nest j,?_,?_,t.large,
    fun _ hj _ hx _ hy _ => t.gain hj.le hx hy,?_,?_,?_,?_,fun _ => regular _,fun _ => regular _,
    coverW,?_,?_,?_⟩
  · intro j hj x hx y dy
    obtain ⟨s,hs,e⟩ := hx
    have le : g.r 0 ≤ t.w j / 16 := by
      rw [rad]
      exact (ulp_anti (Nat.le_add_right _ _)).trans
        (he.1.trans (div_le_div_of_nonneg_right (t.anti hj) (by norm_num)))
    change dist y x ≤ g.r 0 at dy
    exact ⟨s,hs,by linarith [dist_triangle y x (t.z s),t.width j]⟩
  · intro j hj x hx y dy
    change j < t.m at hj
    obtain ⟨s,hs,e⟩ := t.middle hj hx
    change dist y (t.A j x) ≤ g.r 0 at dy
    rw [rad] at dy
    have le : r 0 ≤ t.w t.m / 16 := (ulp_anti (Nat.le_add_right _ _)).trans he.1
    exact ⟨s,hs,by linarith [dist_triangle y (t.A j x) (t.z s),t.anti hj.le,t.width j]⟩
  · intro j hj
    change 8*t.L*g.r j ≤ g.r (j+1)
    rw [rad,rad]
    exact scaling ha.le e t.m j hj
  · change (t.R:ℝ)*ulp d ≤ g.r 0 / 8
    rwa [rad]
  · change g.r t.m ≤ _
    rw [rad]
    simpa [r] using he.2
  · change 1000*((↑(1:ℕ):ℝ)+1)*(t.L+1)*((Grid.growth 1 t.L)^t.m * ulp p) ≤ g.r 0
    rw [rad,Nat.cast_one,← mul_assoc]
    exact hp
  · intro j hj x hx
    exact coverW j hj.le x (t.inner j (outer j hj x hx x
      (by rw [dist_self]; exact mul_nonneg (by norm_num) (ulp_pos _).le)))
  · intro j hj i k
    exact constant i (t.A j) lp.le fit (fun _ hx _ hy => t.gain hj hx hy)
      (fun _ hx => (t.bounded hj hx).2.trans hB.le) k
  · rintro j hj i ⟨y,hy,iy⟩ x bad ix
    exact (bad (outer j hj y hy x (diameter ix iy))).elim

theorem promised {x v : Path 3} (arc : Arc q.input x v q.T) :
    ∃ t : Track q, ∃ B d e a p N l, (grid t.m t.R B d e a p N l).Promise q t.C t.W t.A t.L := by
  obtain ⟨t⟩ := Track.ofArc arc
  have mass (i) : 0 < q.m i := Rat.cast_pos.mp (arc.sol.positive i)
  have apart (i j) (ij : i ≠ j) : 0 < q.square i j := by
    have h := arc.sol.apart _ left_mem_uIcc i j ij
    rw [arc.pos,square_eq] at h
    exact Rat.cast_pos.mp (Real.sqrt_pos.mp h)
  exact ⟨t,good t mass apart⟩

theorem complete {test : Test} (ok : Exact test) {x v : Path 3}
    (arc : Arc q.input x v q.T) : ∃ i, EndpointDomain.Pass q (trial test q i) := by
  obtain ⟨t,B,d,e,a,p,N,l,h⟩ := promised arc
  let u : Params := (t.m,t.R,B,d,e,a,p,N,l)
  refine ⟨Encodable.encode u,?_⟩
  rw [trial,Encodable.encodek,Option.getD_some]
  exact h.single ok t.start

/-- First success with classical real tests. This is an equivalence
of mathematical predicates, not an implementation of real decision. -/
theorem first (q : Query) (test : Test) (ok : Exact test) :
    (q.T:ℝ) ∈ domain q.input ↔
      ∃ i, (∀ j < i, ¬ EndpointDomain.Pass q (trial test q j)) ∧
        EndpointDomain.Pass q (trial test q i) ∧
        Correct q.input q.T q.p (fun k => ((trial test q i).answer k : ℝ)) := by
  classical
  constructor
  · rintro ⟨x,v,h⟩
    have success := complete ok h
    exact ⟨Nat.find success,fun _ => Nat.find_min success,Nat.find_spec success,
      EndpointDomain.sound (Nat.find_spec success)⟩
  · rintro ⟨_,_,_,x,v,h,_⟩
    exact ⟨x,v,h⟩

end ThreeBody.EndpointDiscovery.Mesh

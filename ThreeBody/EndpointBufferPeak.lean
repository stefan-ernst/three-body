module

public import ThreeBody.EndpointBufferScale
public import ThreeBody.EndpointHullPower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-121. Metric exclusion gives quadratic separation with constant
coefficient mass. Only the inverse value gap has exponential cost. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Buffer
open BlockArc BlockCheck BlockLearn EndpointDomain Storage Hull
open BlockLearn.Binary (query)
open MvPolynomial Chart

def inverseGap (r n : ℕ) := 2^(2*(n+r)+10)

private theorem peak {a : Vars → ℝ} {g : ℝ} (gpos : 0 < g) (one : g ≤ 1) :
    ∃ P : MvPolynomial Vars ℝ, P.totalDegree ≤ 2 ∧ mass P ≤ 2^2 ∧
      (∀ u : Vars → ℝ, (∀ i, |u i| ≤ 1) →
        (∀ i, (u i-a i)^2 ≤ 1024*g) ∨ |eval u P| ≤ 1) ∧
      1+g < |eval a P| := by
  classical
  by_cases small : ∀ i, |a i| ≤ 2
  · let p (i : Vars) := (X i - C (a i) : MvPolynomial Vars ℝ)^2
    let P := C (1+2*g) - C (1/512:ℝ) * ∑ i, p i
    have card : Fintype.card Vars = 42 := Fintype.card_congr Hull.number |>.trans (Fintype.card_fin _)
    have size (i) : mass (p i) ≤ 9 := by
      apply (mass_pow _ _).trans
      have a' := mass_sub (X i) (C (a i))
      rw [mass_X,mass_C] at a'
      nlinarith [mass_nonneg (X i - C (a i)),small i]
    have cost : mass (∑ i, p i) ≤ 378 := by
      apply (mass_sum _ _).trans
      apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => size i)).trans
      norm_num [card]
    refine ⟨P,?_,?_,?_,?_⟩
    · refine (totalDegree_sub ..).trans (max_le (by rw [totalDegree_C]; decide)
        ((totalDegree_mul ..).trans ?_))
      rw [totalDegree_C,zero_add]
      refine totalDegree_finsetSum_le fun i _ => (totalDegree_pow ..).trans ?_
      have deg : (X i - C (a i) : MvPolynomial Vars ℝ).totalDegree ≤ 1 :=
        (totalDegree_sub_C_le _ _).trans_eq (totalDegree_X _)
      omega
    · apply (mass_sub ..).trans
      apply (add_le_add le_rfl (mass_mul ..)).trans
      rw [mass_C,mass_C,abs_of_pos (by positivity : 0 < 1+2*g),abs_of_pos (by norm_num)]
      linarith
    · intro u box
      by_cases close : ∀ i, (u i-a i)^2 ≤ 1024*g
      · exact Or.inl close
      right
      push Not at close
      obtain ⟨i,big⟩ := close
      have low := Finset.single_le_sum (f := fun j => (u j-a j)^2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      have high : ∑ j, (u j-a j)^2 ≤ 378 := by
        have b (j) : (u j-a j)^2 ≤ 9 := by
          have c := abs_le.mp ((abs_sub (u j) (a j)).trans
            (show |u j| + |a j| ≤ 3 by linarith [box j,small j]))
          nlinarith [c.1,c.2]
        apply (Finset.sum_le_sum (s := Finset.univ) (fun j _ => b j)).trans
        norm_num [card]
      simp only [P,p,map_sub,eval_C,map_mul,map_sum,map_pow,eval_X]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · simp only [P,p,map_sub,eval_C,map_mul,map_sum,map_pow,eval_X,sub_self]
      norm_num
      linarith [le_abs_self (1+2*g)]
  push Not at small
  obtain ⟨i,hi⟩ := small
  exact ⟨X i,by simp,by norm_num,fun u hu => Or.inr (by simpa using hu i),
    by rw [eval_X]; linarith⟩

theorem separate {r n : ℕ} {A E : Targets}
    (cube : ∀ l x y, A l x y → ‖x‖ ≤ 2^r ∧ ‖y‖ ≤ 2^r)
    (buffer : ∀ l x y u v, A l u v → dist x u ≤ ulp n → dist y v ≤ ulp n → E l x y) :
    Separated r 2 2 (inverseGap r n) A E := by
  intro l x y _ _ no
  let g := 1/(inverseGap r n:ℝ)
  have pos : 0 < g := by unfold g inverseGap; positivity
  have one : g ≤ 1 := by
    unfold g inverseGap
    push_cast
    exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) (one_le_pow₀ (by norm_num)) |>.trans
      (by norm_num)
  obtain ⟨P,deg,cost,law,ex⟩ := peak (a := Hull.scaled r x y) pos one
  refine ⟨P,deg,cost,?_,ex⟩
  intro u v huv
  have unit (i) : |Hull.scaled r u v i| ≤ 1 := by
    rw [Hull.scaled,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^r),div_le_iff₀ (by positivity),one_mul]
    cases i with
    | inl j => exact (norm_le_pi_norm u j).trans (cube _ _ _ huv).1
    | inr j => exact (norm_le_pi_norm v j).trans (cube _ _ _ huv).2
  apply (law (Hull.scaled r u v) unit).resolve_left
  intro close
  have mag : 1024*g = (ulp n / 2^r)^2 := by
    unfold g inverseGap ulp
    push_cast
    rw [pow_add,mul_comm 2 (n+r),pow_mul,pow_add]
    field_simp
    ring
  have coord (i : Vars) : |Sum.elim x y i - Sum.elim u v i| ≤ ulp n := by
    have h := close i
    rw [mag,Hull.scaled,Hull.scaled,← sub_div] at h
    have a := le_of_sq_le_sq (by rw [sq_abs]; exact h :
      |(Sum.elim u v i - Sum.elim x y i)/2^r|^2 ≤ (ulp n / 2^r)^2)
      (div_nonneg (ulp_pos _).le (by positivity))
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^r),abs_sub_comm] at a
    exact (div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < 2^r)).mp a
  apply no
  exact buffer _ _ _ _ _ huv
    ((dist_pi_le_iff (ulp_pos _).le).mpr fun i => by rw [Real.dist_eq]; exact coord (.inl i))
    ((dist_pi_le_iff (ulp_pos _).le).mpr fun i => by rw [Real.dist_eq]; exact coord (.inr i))

def targets (A : Domains) (B : Links) : Targets := fun k x y =>
  if k.2 then B k.1 x y else A k.1 x ∧ x = y

def allowed (A : Domains) (B : Links) (e : ℝ) : Targets := fun k x y =>
  if k.2 then pair (B k.1) e x y else near (A k.1) e x

theorem Joint.witness {q : Query} {z : Answer} {A : Domains} {B : Links} {m r t n h : ℕ}
    (a : Joint q z m r t (ulp n) A B)
    (positive : ∀ i, 0 < q.m i) (apart : ∀ i j, i ≠ j → 0 < q.square i j)
    (bits : ∀ i, Bits h (z i)) :
    Witness q (allowance m r t 2 2 (inverseGap r n) h) := by
  have cube : ∀ l x y, targets A B l x y → ‖x‖ ≤ 2^r ∧ ‖y‖ ≤ 2^r := by
    rintro ⟨j,_|_⟩ x y
    · rintro ⟨hx,rfl⟩
      exact ⟨a.boxD j x hx,a.boxD j x hx⟩
    · exact a.boxS j x y
  have sep : Separated r 2 2 (inverseGap r n) (targets A B) (allowed A B (ulp n)) := by
    apply separate cube
    rintro ⟨j,_|_⟩ x y u v huv dx dy
    · exact ⟨u,huv.1,dx⟩
    · exact ⟨u,v,huv,dx,dy⟩
  exact Hull.witness positive apart a.safe bits (by unfold inverseGap; positivity) cube sep
    ⟨a.launch,rfl⟩ a.room (fun j hj x vx hx => ⟨a.nest j hj x vx hx,rfl⟩)
    (fun j hj x y vx vy hx hy => ⟨a.middle j hj x y vx vy hx hy,rfl⟩)
    a.join a.base a.last

theorem shortest_witness {q : Query} {d : Data} (ok : Pass q d) :
    let L := query.len q + shortest q
    ∃ m ≤ L+15, ∃ r ≤ L+2, ∃ t ≤ 32769*L+262146,
      Witness q (allowance m r t 2 2 (inverseGap r (t+m+2)) L) := by
  obtain ⟨m,hm,r,hr,t,ht,z,bits,A,B,joint⟩ := shortest_joint ok
  exact ⟨m,hm,r,hr,t,ht,joint.witness ok.mass ok.apart bits⟩

end ThreeBody.EndpointDiscovery.Buffer

module

public import ThreeBody.EndpointLeafRun
public import ThreeBody.EndpointSignInput
import Mathlib.Tactic.Positivity

/-! TB-108. Polynomial bit time for exact Taylor rows on an arbitrary
encoded rational start. No dyadic-start or integer-site restriction. -/
@[expose] public section
namespace ThreeBody.EndpointDiscovery.RationalRows
open BlockArc BlockLearn BlockLearn.Binary Wire BlockCheck Polynomial
open EndpointTensor.Machine (jets jets_bounded)

private theorem common (m : Body → ℚ) (t : ℚ) (x : Start) {H : ℕ}
    (mass : ∀ i, Bits H (m i)) (step : Bits H t) (unit : |t| ≤ 1)
    (seed : ∀ i, Bits H (x i)) :
    ∃ A : ℕ, 0 < A ∧ A ≤ 2^(25*H) ∧
      (∀ i, BlockLearn.Grid A H (m i)) ∧ BlockLearn.Grid A 0 t ∧
      ∀ i, BlockLearn.Grid A H (x i) := by
  let M := ∏ i, (m i).den
  let Z := ∏ i, (x i).den
  have msmall : M ≤ 2^(H*3) := by
    simpa [M,Body,pow_mul] using Finset.prod_le_prod (s := Finset.univ) fun i _ => (mass i).den
  have zsmall : Z ≤ 2^(H*21) := by
    simpa [Z,Coord,Physical,Body,pow_mul] using
      Finset.prod_le_prod (s := Finset.univ) fun i _ => (seed i).den
  refine ⟨t.den*(M*Z),Nat.mul_pos t.den_pos (Nat.mul_pos
    (Finset.prod_pos fun _ _ => Rat.den_pos _) (Finset.prod_pos fun _ _ => Rat.den_pos _)),
    ?_,fun i => ⟨?_,(mass i).mag⟩,⟨dvd_mul_right ..,by rwa [pow_zero]⟩,fun i => ⟨?_,(seed i).mag⟩⟩
  · rw [show 25*H = H+(H*3+H*21) by omega,pow_add,pow_add]
    exact Nat.mul_le_mul step.den (Nat.mul_le_mul msmall zsmall)
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (Finset.dvd_prod_of_mem (fun j => (m j).den) (Finset.mem_univ i)) _) _
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem (fun j => (x j).den) (Finset.mem_univ i)) _) _

def height (H : ℕ) := Cell.growth H H*H+H+(H*H+25*H*(7*H+1))

theorem bound (q : Query) (t : ℚ) (x : Start) {H n : ℕ}
    (a : query.len q ≤ H) (u : rat.len t ≤ H) (v : state.len x ≤ H)
    (unit : |t| ≤ 1) (hn : n ≤ H) :
    state.list.len (jets q.m t x n) ≤ span (H+1) (21*(4*height H+7)) := by
  obtain ⟨A,pos,small,m,step,seed⟩ := common q.m t x
    (fun i => ((BlockLearn.Binary.Trial.fields q).1.mass i).mono a)
    ((Fraction.height t).mono u) unit
    (fun i => (Fraction.height _).mono ((Signs.indexed rat number x i).trans v))
  apply ofFn_bound (Nat.succ_le_succ hn)
  intro k
  apply index_bound
  intro i
  apply rat_bound
  have le := (Nat.le_of_lt_succ k.isLt).trans hn
  have row := Cell.table_grid m step seed hn i k.val (Nat.le_of_lt_succ k.isLt)
  apply (row.bits (Nat.mul_pos (Nat.factorial_pos _) (pow_pos pos _))
    (Cell.denom_bound small)).mono
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _)
    (Nat.add_le_add (Nat.mul_le_mul le le)
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _)))

theorem compute {ι : Type} {s : Scope ι} {q : ι → Query} {t : ι → ℚ} {x : ι → Start}
    {d : ι → ℕ} (a : s.Has query q) (u : s.Has rat t) (k : s.Has unary d)
    (v : s.Has state x) (unit : ∀ i, |t i| ≤ 1) :
    s.Has state.list (fun i => jets (q i).m (t i) (x i) (d i)) := by
  obtain ⟨P,p⟩ := (a.pair (u.pair (v.pair k))).cost
  let h := (7*P+5*(P+1)+10)*P+P+(P*P+25*P*(7*P+1))
  refine jets_bounded a u k v (P+1+1+(P+1)*(21*(4*h+7))) ?_
  intro i n hn
  have le := p i
  simp only [pair_len,unary_len] at le
  have b := bound (q i) (t i) (x i) (H := P.eval (s.word i).length)
    (by omega) (by omega) (by omega) (unit i) (by omega : n ≤ _)
  simpa only [span,height,Cell.growth,h,eval_add,eval_mul,eval_ofNat,eval_one] using b

end ThreeBody.EndpointDiscovery.RationalRows

module

public import ThreeBody.EndpointHullScan
public import ThreeBody.ChartMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Remove the dimension loss from the separation hypothesis.
Each excluded point can have its own polynomial, unknown to the
search. The exponent pays for the dimension *after* powering. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Hull
open BlockArc Storage MvPolynomial

def scaled (r : ℕ) (x y : Z) (i : Vars) := Sum.elim x y i / 2^r
def expOf {d : ℕ} (p : Vars → Fin (d+1)) : Vars →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => (p j).val)

variable {d r a D₀ N H : ℕ} {P : MvPolynomial Vars ℝ} {x y : Z} {U : Target}

theorem tensor (p : Vars → Fin (d+1)) (r : ℕ) (x y : Z) :
    φ (family r d) x y (index d (.inr p)) =
      ∏ i ∈ (expOf p).support, scaled r x y i ^ expOf p i := by
  simp only [φ,family,Equiv.symm_apply_apply,map_monomial,eval_monomial,scaled,div_pow,
    Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,expOf,Finsupp.prod,Finsupp.sum,
    map_inv₀,map_pow]
  rw [div_eq_inv_mul]
  simp

theorem unit_cube (hx : ‖x‖ ≤ 2^r) (hy : ‖y‖ ≤ 2^r) (i : Fin (width d)) :
    |φ (family r d) x y i| ≤ 1 := by
  have bd (j : Vars) : |scaled r x y j| ≤ 1 := by
    rw [scaled,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^r),div_le_iff₀ (by positivity),one_mul]
    cases j with
    | inl u => exact (norm_le_pi_norm x u).trans hx
    | inr u => exact (norm_le_pi_norm y u).trans hy
  obtain ⟨j,rfl⟩ := (index d).surjective i
  cases j with
  | inl j => rw [linear]; exact bd j
  | inr p =>
    rw [tensor,Finset.abs_prod]
    apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
    intro j _
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (bd _)

def functional (d : ℕ) (P : MvPolynomial Vars ℝ) : Functional (width d) where
  toFun v := ∑ p, P.coeff (expOf p) * v (index d (.inr p))
  map_add' := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' := by simp [Finset.mul_sum,mul_left_comm]

theorem represent (deg : P.totalDegree ≤ d) (ht : Chart.mass P ≤ 2^a) :
    Height (functional d P) a ∧
      ∀ r x y, functional d P (φ (family r d) x y) = eval (scaled r x y) P := by
  classical
  constructor
  · intro i
    obtain ⟨j,rfl⟩ := (index d).surjective i
    cases j with
    | inl j => simp [functional]
    | inr p =>
      simpa [functional,Pi.single_apply] using (Chart.coeff_le_mass P (expOf p)).trans ht
  intro r x y
  have inj : Function.Injective (@expOf d) := by
    intro p q eq
    funext j
    exact Fin.ext (DFunLike.congr_fun eq j)
  have sub : P.support ⊆ Finset.univ.image (@expOf d) := by
    intro e he
    let p : Vars → Fin (d+1) := fun i => ⟨e i,Nat.lt_succ_of_le
      ((le_degreeOf_of_mem_support i he).trans ((degreeOf_le_totalDegree P i).trans deg))⟩
    exact Finset.mem_image.mpr ⟨p,Finset.mem_univ _,Finsupp.ext fun _ => rfl⟩
  rw [eval_eq,Finset.sum_subset sub (by intro e _ he; rw [notMem_support_iff.mp he,zero_mul]),
    Finset.sum_image inj.injOn]
  simp only [functional,LinearMap.coe_mk,AddHom.coe_mk,tensor]

def boost (D₀ N : ℕ) := N * (1024*(D₀+N+1))

theorem gain (pos : 0 < N) (D₀ : ℕ) :
    6*(width (boost D₀ N * D₀):ℝ)+1 ≤ (1+1/(N:ℝ))^boost D₀ N := by
  let s := D₀+N+1
  let k := boost D₀ N
  have step : 2 ≤ (1+1/(N:ℝ))^N := by
    have h : -2 ≤ (1:ℝ)/N := le_trans (by norm_num) (show 0 ≤ (1:ℝ)/N by positivity)
    apply le_trans _ (one_add_mul_le_pow h N)
    field_simp
    norm_num
  apply le_trans _ (show (2:ℝ)^(1024*s) ≤ (1+1/(N:ℝ))^k by
    rw [show k = N*(1024*s) from rfl,pow_mul _ N]
    exact pow_le_pow_left₀ (by norm_num) step _)
  suffices 6*width (k*D₀)+1 ≤ 2^(1024*s) by exact_mod_cast this
  let t := N+(10+s)+D₀+1
  have base : k*D₀+1 ≤ 2^t := by
    have le : k*D₀ ≤ 2^(N+(10+s)+D₀) := by
      rw [pow_add,pow_add,pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul Nat.lt_two_pow_self.le
        (Nat.mul_le_mul_left 1024 Nat.lt_two_pow_self.le)) Nat.lt_two_pow_self.le
    rw [show t = _ + 1 from rfl,pow_succ]
    have := Nat.one_le_two_pow (n := N+(10+s)+D₀)
    omega
  have big : (k*D₀+1)^42 ≤ 2^(t*42) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left base _
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 9+t*42 ≤ 1024*s by unfold t s; omega))
  rw [width,pow_add]
  have := Nat.one_le_two_pow (n := t*42)
  omega

theorem attenuate (pos : 0 < N) (deg : P.totalDegree ≤ D₀) (ht : Chart.mass P ≤ 2^H)
    (small : ∀ u v, U u v → |eval (scaled r u v) P| ≤ 1)
    (height : H * boost D₀ N ≤ a)
    (h : outer (family r (boost D₀ N * D₀)) a U x y) :
    |eval (scaled r x y) P| ≤ 1 + 1/(N:ℝ) := by
  let k := boost D₀ N
  have size : Chart.mass (P^k) ≤ 2^a := by
    apply (Chart.mass_pow ..).trans
    apply (pow_le_pow_left₀ (Chart.mass_nonneg _) ht k).trans
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) height
  obtain ⟨bound,eq⟩ := represent ((totalDegree_pow P k).trans (Nat.mul_le_mul_left k deg)) size
  have v := h _ ⟨bound,fun u v mem => by
    rw [eq,map_pow,abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (small _ _ mem)⟩
  rw [eq,map_pow,abs_pow] at v
  exact le_of_pow_le_pow_left₀ (show k ≠ 0 by unfold k boost; positivity) (by positivity)
    (v.trans (gain pos D₀))

open BlockCheck EndpointDomain

/-- The two families are arbitrary predicates; a different real
polynomial may certify each exclusion. Only valid second arguments
matter, and domain predicates are used on the diagonal. -/
def Separated (r D₀ H N : ℕ) (U E : Targets) :=
  ∀ l x y, valid y → (l.2 = false → x = y) → ¬ E l x y →
    ∃ P : MvPolynomial Vars ℝ, P.totalDegree ≤ D₀ ∧ Chart.mass P ≤ 2^H ∧
      (∀ u v, U l u v → |eval (scaled r u v) P| ≤ 1) ∧
      1+1/(N:ℝ) < |eval (scaled r x y) P|

def allowance (m r t D₀ H N h : ℕ) :=
  m+r+t+boost D₀ N*D₀+H*boost D₀ N+h

theorem witness {q : Query} {m t h : ℕ} {A E : Targets} {z : Answer}
    (mass : ∀ i, 0 < q.m i) (apart : ∀ i j, i ≠ j → 0 < q.square i j)
    (safe : BlockLearn.Cell.Safe q.m (q.T/2^m) ((2:ℝ)^r))
    (ans : ∀ i, BlockLearn.Bits h (z i)) (pos : 0 < N)
    (cube : ∀ l x y, A l x y → ‖x‖ ≤ 2^r ∧ ‖y‖ ≤ 2^r)
    (sep : Separated r D₀ H N A E)
    (launch : A (m,false) (EndpointRelation.start q) (EndpointRelation.start q))
    (room : ∀ x, valid x → E (0,false) x x → ‖x‖+1 ≤ 2^r)
    (nest : ∀ j < m, ∀ x, valid x → E (j+1,false) x x → A (j,false) x x)
    (mid : ∀ j < m, ∀ x y, valid x → valid y → E (j+1,false) x x → E (j,true) x y →
      A (j,false) y y)
    (join : ∀ j < m, ∀ x y w, valid x → valid y → valid w → E (j+1,false) x x →
      E (j,true) x y → E (j,true) y w → A (j+1,true) x w)
    (base : ∀ x y, valid x → E (0,false) x x → valid y →
      (∀ i, |(∑ l ∈ Finset.range (t+1), eval x
        (BlockLearn.Cell.poly q.m (q.T/2^m) l i)) - y i| ≤ (2:ℝ)^r * (1/2^t)) →
        A (0,true) x y)
    (last : ∀ y, valid y → E (m,true) (EndpointRelation.start q) y →
      ∀ i, |y (.inl i) - (z i:ℝ)| ≤ 1/(10*2^q.p)) :
    Witness q (allowance m r t D₀ H N h) := by
  let a := allowance m r t D₀ H N h
  let d := boost D₀ N * D₀
  let c := grid m r t d a
  have inside (l : Patterns.Key) (x y) (v : valid y) (diag : l.2 = false → x = y)
      (ho : outer (family r d) a (A l) x y) : E l x y := by
    by_contra no
    obtain ⟨P,deg,ht,small,big⟩ := sep _ _ _ v diag no
    exact big.not_ge (attenuate pos deg ht small (by unfold a allowance; omega) ho)
  have dom {j x} (hx : D c A j x) := inside (j,false) x x hx.1 (fun _ => rfl) hx.2
  have rel {j x y} (hy : S c A j x y) := inside (j,true) x y hy.1 (by simp) hy.2
  refine ⟨a,le_rfl,m,by unfold a allowance; omega,r,by unfold a allowance; omega,
    t,by unfold a allowance; omega,d,by unfold d a allowance; omega,A,z,?_,
    fun i => (ans i).mono (by unfold a allowance; omega)⟩
  refine ⟨mass,apart,?_,fun l x y u => unit_cube (cube l x y u).1 (cube l x y u).2,
    launch,?_,fun j lt x hx => nest j lt x hx.1 (dom hx),
    fun j lt x y hx hy => mid j lt x y hx.1 hy.1 (dom hx) (rel hy),
    fun j lt x y w hx hy hw => join j lt x y w hx.1 hy.1 hw.1 (dom hx) (rel hy) (rel hw),
    ?_,fun y hy => last y hy.1 (rel hy)⟩
  · simpa only [grid,Rat.cast_pow,Rat.cast_ofNat] using safe
  · intro x hx
    simpa only [grid,Rat.cast_pow,Rat.cast_ofNat] using room x hx.1 (dom hx)
  · intro x y hx vy near
    apply base x y hx.1 (dom hx) vy
    simpa only [grid,Rat.cast_pow,Rat.cast_ofNat] using near

end ThreeBody.EndpointDiscovery.Hull

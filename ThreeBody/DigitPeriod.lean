module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Nat.PadicValNat

/-! TB-250. A long odd period of the block shift forces large binary
cut rank. Count orbits of vectors, not just the distinct block rows. -/
@[expose] public noncomputable section
namespace ThreeBody.DigitPeriod
open Function Module Submodule
abbrev F := ZMod 2

private theorem count {X : Type*} (f : X → X) (m : ℕ) (pos : 0 < m)
    (s : Finset X) (closed : ∀ x ∈ s, f x ∈ s)
    (full : ∀ x ∈ s, minimalPeriod f x = m) : m ∣ s.card := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|⟨x,hx⟩
    · simp [h]
    have all (y) (hy : y ∈ s) (i : ℕ) : f^[i] y ∈ s := by
      induction i with
      | zero => exact hy
      | succ i h => rw [iterate_succ_apply']; exact closed _ h
    let t := (Finset.range m).image (fun i => f^[i] x)
    have sub : t ⊆ s := by
      intro y hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      exact all x hx i
    have size : t.card = m := by
      rw [Finset.card_image_of_injOn,Finset.card_range]
      intro i hi j hj e
      apply iterate_injOn_Iio_minimalPeriod (f := f) (x := x) _ _ e
      · rw [Set.mem_Iio, full x hx]; exact Finset.mem_range.mp hi
      · rw [Set.mem_Iio, full x hx]; exact Finset.mem_range.mp hj
    have strict : s \ t ⊂ s := by
      refine ⟨Finset.sdiff_subset,fun h => ?_⟩
      exact (Finset.mem_sdiff.mp (h hx)).2
        (Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr pos,rfl⟩)
    have rest : m ∣ (s \ t).card := by
      apply ih _ strict _ (fun y hy => full y (Finset.mem_sdiff.mp hy).1)
      intro y hy
      obtain ⟨ys,yt⟩ := Finset.mem_sdiff.mp hy
      refine Finset.mem_sdiff.mpr ⟨closed y ys,fun h => yt ?_⟩
      obtain ⟨i,_,e⟩ := Finset.mem_image.mp h
      refine Finset.mem_image.mpr ⟨(m-1+i)%m,Finset.mem_range.mpr (Nat.mod_lt _ pos),?_⟩
      have per : IsPeriodicPt f m x := by rw [← full x hx]; exact isPeriodicPt_minimalPeriod _ _
      rw [per.iterate_mod_apply,iterate_add_apply,e,← iterate_succ_apply,
        Nat.succ_eq_add_one,Nat.sub_add_cancel pos,← full y ys,iterate_minimalPeriod]
    rw [Finset.card_sdiff_of_subset sub,size] at rest
    have le : m ≤ s.card := size ▸ Finset.card_le_card sub
    simpa only [Nat.sub_add_cancel le] using dvd_add rest (dvd_refl m)

/-- The same valuation gives the order test for the digit period
and the dimension test after counting binary vectors. -/
theorem period_test (n d : ℕ) (hd : 0 < d) :
    3^(n+1) ∣ 4^d - 1 ↔ 3^n ∣ d := by
  have h : 4^d - 1 ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hd.ne'))
  have v := Nat.multiplicity_pow_sub_pow (p := 3) (by decide : Odd 3)
    (by decide : 1 < 4) (by decide) (by decide) hd.ne'
  have one : multiplicity 3 (4-1 : ℕ) = 1 :=
    multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  rw [one_pow,one] at v
  rw [Nat.pow_dvd_iff_le_multiplicity (by decide) h,
    Nat.pow_dvd_iff_le_multiplicity (by decide) hd.ne',v]
  omega

theorem dimension {V : Type*} [AddCommGroup V] [Module F V] [Finite V]
    (n : ℕ) (T : V →ₗ[F] V) (cycle : ∀ x, T^[3^(n+1)] x = x)
    (moves : ∃ x, T^[3^n] x ≠ x) : 3^n ≤ finrank F V := by
  classical
  let := Fintype.ofFinite V
  let U := LinearMap.ker (T^(3^n) - LinearMap.id)
  have fixed (x : V) : x ∈ U ↔ T^[3^n] x = x := by
    simp [U,LinearMap.mem_ker,pow_apply_eq_iterate,sub_eq_zero]
  have lt : finrank F U < finrank F V := by
    rw [← finrank_top F V]
    apply Submodule.finrank_lt_finrank_of_lt
    obtain ⟨x,hx⟩ := moves
    exact lt_of_le_not_ge le_top (fun h => hx ((fixed x).mp (h mem_top)))
  let s := Finset.univ.filter (fun x : V => x ∉ U)
  have out (x : V) : x ∈ s ↔ T^[3^n] x ≠ x := by simp [s,fixed]
  have per (x : V) (hx : x ∈ s) : minimalPeriod T x = 3^(n+1) := by
    have h : IsPeriodicPt T (3^(n+1)) x := cycle x
    obtain ⟨j,hj,e⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp h.minimalPeriod_dvd
    rcases hj.eq_or_lt with rfl|hj
    · exact e
    exfalso
    apply (out x).mp hx
    exact isPeriodicPt_iff_minimalPeriod_dvd.mpr (e ▸ Nat.pow_dvd_pow 3 (by omega : j ≤ n))
  have div : 3^(n+1) ∣ s.card := by
    apply count T _ (by positivity) s _ per
    intro x hx
    apply (out _).mpr
    intro h
    have hp : IsPeriodicPt T (3^(n+1)) x := cycle x
    have e := (show IsPeriodicPt T (3^n) (T x) from h).minimalPeriod_dvd
    rw [minimalPeriod_apply (mk_mem_periodicPts (by positivity) hp),per x hx,pow_succ] at e
    have := Nat.le_of_dvd (by positivity) e
    have : 0 < 3^n := by positivity
    omega
  have card : s.card + Fintype.card U = Fintype.card V := by
    rw [Fintype.card_subtype,← Finset.card_univ]
    rw [add_comm]
    exact Finset.card_filter_add_card_filter_not (fun x => x ∈ U)
  rw [Module.card_eq_pow_finrank (K := F) (V := U),
    Module.card_eq_pow_finrank (K := F) (V := V),ZMod.card] at card
  let d := finrank F V - finrank F U
  have eq : s.card = 2^finrank F U * (2^d - 1) := by
    rw [Nat.mul_sub,← pow_add, Nat.add_sub_of_le lt.le, mul_one]
    omega
  rw [eq] at div
  have cop : Nat.Coprime (3^(n+1)) (2^finrank F U) :=
    ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  have sq : 3^(n+1) ∣ 4^d - 1 := by
    rw [show 4 = 2^2 by decide,pow_right_comm]
    simpa using (cop.dvd_of_dvd_mul_left div).trans (Nat.sub_dvd_pow_sub_pow (2^d) 1 2)
  exact (Nat.le_of_dvd (Nat.sub_pos_of_lt lt)
    ((period_test n d (Nat.sub_pos_of_lt lt)).mp sq)).trans (Nat.sub_le _ _)

/-- A literal cut: `3^(n+1)` consecutive rows, each containing at
least one whole period. Only the digit stream is assumed periodic. -/
theorem blocks (n B P : ℕ) (pos : 0 < P) (wide : P ≤ B)
    (a : ℕ → F) (period : ∀ i, a (i % P) = a i)
    (wrap : ∀ i, a (3^(n+1)*B+i) = a i)
    (different : ∃ j < B, a (3^n*B+j) ≠ a j) :
    3^n ≤ finrank F (span F (Set.range (fun i : Fin (3^(n+1)) =>
      fun j : Fin B => a (i.val*B+j.val)))) := by
  classical
  let m := 3^(n+1)
  let R (i : ℕ) (j : Fin B) := a (i*B+j.val)
  let W := span F (Set.range (fun i : Fin m => R i))
  let idx (j : Fin B) : Fin B := ⟨(B+j.val)%P,(Nat.mod_lt _ pos).trans_le wide⟩
  let T : Module.End F (Fin B → F) :=
    ⟨⟨fun v => v ∘ idx,by intros; rfl⟩,by intros; rfl⟩
  have step (i : ℕ) : T (R i) = R (i+1) := by
    ext j
    change a (i*B + (B+j.val)%P) = a ((i+1)*B+j.val)
    rw [add_mul,one_mul,add_assoc,← period (i*B+_),Nat.add_mod_mod,period]
  have back (i : ℕ) : R (m+i) = R i := by
    ext j
    simp only [R,m,add_mul,add_assoc,wrap]
  have keep : W ≤ W.comap T := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    change T (R i) ∈ W
    rw [step]
    rcases (Nat.succ_le_of_lt i.isLt).eq_or_lt with h|h
    · rw [Nat.succ_eq_add_one] at h
      rw [h,← Nat.add_zero m,back]
      exact subset_span ⟨⟨0,by unfold m; positivity⟩,rfl⟩
    · exact subset_span ⟨⟨_,h⟩,rfl⟩
  let S : Module.End F W := T.restrict (p := W) (q := W) (fun _ h => keep h)
  have run (k : ℕ) (v : W) : (S^[k] v).val = T^[k] v.val := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply',iterate_succ_apply',← ih]; rfl
  have shift (k i : ℕ) : T^[k] (R i) = R (k+i) := by
    induction k with
    | zero => simp
    | succ k ih => rw [iterate_succ_apply',ih,step,Nat.succ_add]
  apply dimension (V := W) n S
  · have h : W ≤ LinearMap.ker (T^m - LinearMap.id) := by
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      change R i ∈ LinearMap.ker (T^m - LinearMap.id)
      rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,
        sub_eq_zero,pow_apply_eq_iterate,shift,back]
    intro v
    apply Subtype.ext
    rw [run]
    simpa only [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,
      sub_eq_zero,pow_apply_eq_iterate] using h v.property
  · obtain ⟨j,hj,bad⟩ := different
    let v : W := ⟨R 0,subset_span ⟨⟨0,by unfold m; positivity⟩,rfl⟩⟩
    refine ⟨v,fun eq => bad ?_⟩
    have e := (run (3^n) v).symm.trans (congrArg Subtype.val eq)
    change T^[3^n] (R 0) = R 0 at e
    rw [shift,Nat.add_zero] at e
    simpa [R] using congrFun e ⟨j,hj⟩

def rem (A D i : ℕ) := 2^i*A % D

/-- Fractional digit at zero-based position `i` of `A/D`. -/
def digit (A D i : ℕ) : F := ((2 * rem A D i / D : ℕ) : F)

private theorem next (A D i : ℕ) (hd : 0 < D) :
    rem A D (i+1) + D * (digit A D i).val = 2 * rem A D i := by
  have h : 2 * rem A D i / D < 2 := by
    rw [Nat.div_lt_iff_lt_mul hd]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hd) (by decide)
  rw [digit,ZMod.val_natCast_of_lt h]
  have e : rem A D (i+1) = (2 * rem A D i) % D := by
    simp only [rem,pow_succ',mul_assoc,Nat.mul_mod_mod]
  rw [e,Nat.mod_add_div]

private theorem identify (A D B s t : ℕ) (hd : 0 < D) (big : D ≤ 2^B)
    (same : ∀ j < B, digit A D (s+j) = digit A D (t+j)) :
    rem A D s ≤ rem A D t := by
  by_contra! h
  have sep (j : ℕ) (hj : j ≤ B) : rem A D (t+j) + 2^j ≤ rem A D (s+j) := by
    induction j with
    | zero => simpa using h
    | succ j ih =>
      have hs := next A D (s+j) hd
      have ht := next A D (t+j) hd
      rw [same j hj] at hs
      rw [pow_succ,← Nat.add_assoc,← Nat.add_assoc]
      specialize ih (by omega)
      omega
  have := sep B le_rfl
  have : rem A D (s+B) < D := Nat.mod_lt _ hd
  omega

private theorem even_period (A D d i : ℕ) (dvd : D ∣ 4^d - 1) :
    digit A D (2*d+i) = digit A D i := by
  have h : 1 ≡ 4^d [MOD D] := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mpr dvd
  have e : rem A D (2*d+i) = rem A D i := by
    unfold rem
    rw [pow_add,pow_mul]
    simpa [Nat.ModEq] using ((h.mul_right (2^i)).mul_right A).symm
  rw [digit,digit,e]

/-- Actual positional bits, with power-of-two row length. No rank or
period hypotheses about the output of long division. -/
theorem fractional (n k A : ℕ) (unit : Nat.Coprime (3^(n+2)) A)
    (wide : 2*3^(n+1) ≤ 2^(k+1)) :
    3^n ≤ finrank F (span F (Set.range (fun i : Fin (3^(n+1)) =>
      fun j : Fin (2^(k+1)) => digit A (3^(n+2)) (i.val*2^(k+1)+j.val)))) := by
  let D := 3^(n+2)
  let B := 2^(k+1)
  let P := 2*3^(n+1)
  have hd : 0 < D := by unfold D; positivity
  have hp : 0 < P := by unfold P; positivity
  have even (u : ℕ) (hu : 0 < u) (i : ℕ) :
      digit A D (2*(3^(n+1)*u)+i) = digit A D i :=
    even_period _ _ _ _ ((period_test (n+1) _ (by positivity)).mpr (dvd_mul_right _ _))
  apply blocks n B P hp wide
  · intro i
    by_cases h : i/P = 0
    · rw [Nat.mod_eq_of_lt ((Nat.div_eq_zero_iff.mp h).resolve_left hp.ne')]
    have e := even (i/P) (Nat.pos_of_ne_zero h) (i%P)
    rw [← mul_assoc,show 2 * 3^(n+1) = P from rfl,add_comm,Nat.mod_add_div] at e
    exact e.symm
  · intro i
    rw [show B = 2*2^k from pow_succ' 2 k,mul_left_comm]
    exact even _ (by positivity) i
  · by_contra! h
    have big : D ≤ 2^B := by
      have : 2*B ≤ 2^B := by
        have hw : 0 < B := by unfold B; positivity
        have e : B-1 < 2^(B-1) := Nat.lt_two_pow_self
        have f : 2^B = 2^(B-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hw]
        omega
      apply le_trans _ this
      change 2*3^(n+1) ≤ B at wide
      unfold D
      rw [pow_succ]
      omega
    let s := 3^n*B
    have same (j) (hj : j < B) : digit A D (s+j) = digit A D (0+j) := by
      rw [zero_add]; exact h j hj
    have e := (identify A D B s 0 hd big same).antisymm
      (identify A D B 0 s hd big (fun j hj => (same j hj).symm))
    have z : 1*A ≡ 2^s*A [MOD D] := by simpa [rem,Nat.ModEq] using e.symm
    have v := Nat.ModEq.cancel_right_of_coprime unit z
    rw [show s = 2*(3^n*2^k) by unfold s B; rw [pow_succ' 2 k,mul_left_comm],pow_mul] at v
    have dvd := (period_test (n+1) (3^n*2^k) (by positivity)).mp
      ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp v)
    have cop : Nat.Coprime (3^(n+1)) (2^k) :=
      ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
    exact (Nat.pow_lt_pow_right (by decide : 1 < 3) (Nat.lt_succ_self n)).not_ge
      (Nat.le_of_dvd (by positivity) (cop.dvd_of_dvd_mul_right dvd))

end ThreeBody.DigitPeriod

module
public import ThreeBody.BlockComplete
public import ThreeBody.EndpointTableSize
import Mathlib.Tactic.GCongr

/-! TB-119. Saturate a monotone upper bound *before* allocating a grid.
The cap is decoded from the trial number, never supplied by the user. -/
@[expose] public section
namespace ThreeBody.EndpointTensor.Machine
open BlockArc BlockLearn BlockLearn.Binary Wire Polynomial BlockCheck

def grow (b : ℕ) := b+b+b*b+merge b b (b*b+1)
def meter (L d e : ℕ) : ℕ → ℕ
  | 0 => 1+order d e 0+baseBits L d e
  | j+1 => grow (meter L d e j)

theorem covers (L d e n : ℕ) :
    order d e n ≤ meter L d e n ∧ height L d e n ≤ meter L d e n ∧
    2^n ≤ meter L d e n := by
  induction n with
  | zero => rw [meter,height,pow_zero]; omega
  | succ n ih =>
    obtain ⟨a,b,c⟩ := ih
    rw [meter,height,order,pow_succ,mul_two]
    unfold grow
    refine ⟨(Nat.mul_le_mul a a).trans (by omega),?_,by omega⟩
    apply le_trans _ (Nat.le_add_left ..)
    unfold merge cost factor width
    gcongr

theorem earlier {L d e n j : ℕ} (le : j ≤ n) : meter L d e j ≤ meter L d e n := by
  induction le with
  | refl => exact le_rfl
  | step _ ih => rw [meter,grow]; omega

theorem polynomial (L d e n : ℕ) :
    ∃ P : ℕ[X], ∀ p, meter L (d+p) e n = P.eval p := by
  have price (a b c : ℕ[X]) : ∃ P : ℕ[X], ∀ p, cost (a.eval p) (b.eval p) (c.eval p) = P.eval p := by
    let u := a+1
    refine ⟨u^21 * (b+21*(a*((u+u+1)+(c+u+1)))+1),fun p => ?_⟩
    simp only [cost,width,factor,u,eval_mul,eval_add,eval_one,eval_pow,eval_ofNat]
  induction n with
  | zero =>
    let u := C d + X
    let v := 5*u+1+C e
    let m := C L + (v+1)
    refine ⟨1+v+(u+1+((7*m+5*(u+1)+10)*u+m)+(u*u+C L*(7*u+1))+(v+1)*C e),fun p => ?_⟩
    simp only [meter,baseBits,order,Cell.growth,u,v,m,eval_mul,eval_add,eval_one,
      eval_ofNat,eval_X,eval_C]
  | succ n ih =>
    obtain ⟨P,h⟩ := ih
    obtain ⟨Q,g⟩ := price P P (P*P+1)
    obtain ⟨W,w⟩ := price P P Q
    refine ⟨P+P+P*P+(Q+W+1),fun p => ?_⟩
    simp only [meter,h,grow,merge,eval_mul,eval_add,eval_one,← w,← g]

variable {ι : Type} {s : Scope ι} {L d e n b : ι → ℕ} {q : ι → Query} {h : ι → ℚ}

theorem scale_run (a : s.Has query q) (u : s.Has rat h) :
    s.Has unary (fun i => scale (q i).m (h i)) := by
  have v (j) := a.map (Input.massAt j)
  have t (j) := (v j).map Fraction.den
  have r (j) := (((v j).map Fraction.num).map Signed.magnitude).map Fast.size
  have z := (u.map Fraction.den).apply₂
    (((t 0).apply₂ (t 1) Mag.times).apply₂ (t 2) Mag.times) Mag.times
  simp only [scale,den,Fin.sum_univ_three,Fin.prod_univ_three]
  exact (z.map Fast.size).add (((r 0).add (r 1)).add (r 2))

theorem degree_run (a : s.Has unary d) (c : s.Has unary e) :
    s.Has unary (fun i => order (d i) (e i) 0) :=
  (((s.constant unary 5).mul a).map Fast.succ).add c

theorem init_run (l : s.Has unary L) (a : s.Has unary d) (c : s.Has unary e) :
    s.Has unary (fun i => meter (L i) (d i) (e i) 0) := by
  have v := degree_run a c
  have k := v.map Fast.succ
  have m := l.add k
  have y := a.map Fast.succ
  have g := (((s.constant unary 7).mul m).add ((s.constant unary 5).mul y)).add
    (s.constant unary 10)
  have z := (a.mul a).add (l.mul (((s.constant unary 7).mul a).map Fast.succ))
  exact ((s.constant unary 1).add v).add
    (((y.add ((g.mul a).add m)).add z).add (k.mul c))

theorem grow_run (a : s.Has unary b) : s.Has unary (fun i => grow (b i)) := by
  have u := a.map Fast.succ
  have price {v : ι → ℕ} (c : s.Has unary v) :
      s.Has unary (fun i => cost (b i) (b i) (v i)) := by
    have z := ((u.add u).map Fast.succ).add ((c.add u).map Fast.succ)
    exact ((u.pow 21).mul ((a.add ((s.constant unary 21).mul (a.mul z))).map Fast.succ)).congr
      fun i => by simp only [cost,width,factor,Nat.succ_eq_add_one]
  have y := price ((a.mul a).map Fast.succ)
  exact (((a.add a).add (a.mul a)).add ((y.add (price y)).map Fast.succ)).congr
    fun i => by simp only [grow,merge,Nat.succ_eq_add_one]

theorem cap_run (l : s.Has unary L) (a : s.Has unary d) (c : s.Has unary e)
    (k : s.Has unary n) (u : s.Has unary b) :
    s.Checks (fun i => meter (L i) (d i) (e i) (n i) ≤ b i) := by
  let f (i : ι) (j : ℕ) := min (meter (L i) (d i) (e i) j) (b i+1)
  have cut {κ : Type} {t : Scope κ} {x y : κ → ℕ} (v : t.Has unary x) (w : t.Has unary y) :
      t.Has unary (fun i => min (x i) (y i)) :=
    (Scope.Has.ifThen Scan.unary (v.le w) v w).congr fun _ => (min_def ..).symm
  obtain ⟨P,p⟩ := (u.map Fast.succ).cost
  have run : s.Has unary (fun i => f i (n i)) := by
    refine Scope.Has.iterate Scan.unary f k (cut (init_run l a c) (u.map Fast.succ)) ?_ P ?_
    · let t := s.stage n Scan.unary f
      have ctx := t.start.head s.scan (Scan.unary.pair Scan.unary)
      have v := (t.start.tail s.scan).tail Scan.unary
      refine (cut (grow_run v) ((u.map Fast.succ).pull (a := Sigma.fst) ctx)).congr ?_
      intro r
      change min (grow (f r.1 r.2.val)) (b r.1+1) = f r.1 (r.2.val+1)
      unfold f
      rw [meter]
      rcases le_total (meter (L r.1) (d r.1) (e r.1) r.2.val) (b r.1+1) with z|z
      · rw [min_eq_left z]
      · rw [min_eq_right z]
        unfold grow
        omega
    · intro i j _
      exact le_trans (by rw [unary_len,unary_len]; exact Nat.succ_le_succ (min_le_right ..)) (p i)
  exact Scope.Has.congr (run.le u) fun i => decide_eq_decide.mpr (by unfold f; omega)

end ThreeBody.EndpointTensor.Machine

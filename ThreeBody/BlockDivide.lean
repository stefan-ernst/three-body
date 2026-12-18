module
public import ThreeBody.BlockCarry

/-! TB-70. Binary long division and Euclidean reduction. Two guarded
Euclidean steps remove at least one bit of a nonzero first operand. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Mag
open Wire Polynomial Fast

def divideStep (p : (ℕ × ℕ) × ℕ × ℕ) : ℕ × ℕ :=
  let ((q,r),a,b) := p
  let t := Nat.bit a.bodd r
  let keep := (Nat.bit false q,t)
  if 0 < b then
    if t < b then keep else (Nat.bit true q,t-b)
  else keep

theorem divide_step (a b : ℕ) :
    divideStep ((a.div2/b,a.div2%b),a,b) = (a/b,a%b) := by
  by_cases hb : 0 < b
  · have small := Nat.mod_lt a.div2 hb
    have bit := a.bodd.toNat_le
    have e := Nat.mod_add_div a.div2 b
    have f := Nat.bodd_add_div2 a
    simp only [divideStep,hb,↓reduceIte,Nat.bit_val]
    split
    · have h := (Nat.div_mod_unique (a := a) (d := 2*(a.div2/b))
        (c := 2*(a.div2%b)+a.bodd.toNat) hb).mpr (by
          rw [mul_left_comm b 2]; constructor <;> omega)
      exact (Prod.ext h.1 h.2).symm
    · have h := (Nat.div_mod_unique (a := a) (d := 2*(a.div2/b)+1)
        (c := 2*(a.div2%b)+a.bodd.toNat-b) hb).mpr (by
          rw [mul_add,mul_one,mul_left_comm b 2]; constructor <;> omega)
      exact (Prod.ext h.1 h.2).symm
  · have : b = 0 := by omega
    subst b
    simp [divideStep,Nat.bit_bodd_div2]

theorem divide_fast : Fast (nn.pair nn) nn divideStep := by
  have s := scan.pair scan
  have args := snd scan nn
  have qr := fst scan scan
  have q := x.comp qr
  have b := y.comp args
  have t := pack.comp (((odd.comp (x.comp args))).pair (y.comp qr) s)
  have keep := ((digit false).comp q).pair t s
  have take := ((digit true).comp q).pair (minus.comp (t.pair b s)) s
  have cmp := less.comp (t.pair b s)
  refine (Fast.ite s (pos.comp b) (Fast.ite s cmp keep take) keep).congr ?_
  intro p; simp only [divideStep,decide_eq_true_eq]

theorem divide : Fast nn nn (fun p => (p.1/p.2,p.1%p.2)) := by
  refine binary (identity nat) (fun _ => le_rfl) (const scan nn (0,0)) divide_fast
    (by simp) (fun a b _ => divide_step a b) (2*X) ?_
  intro a b
  simp only [nn,eval_mul,eval_ofNat,eval_X,pair_len,nat_len]
  have := Nat.size_le_size (Nat.div_le_self a b)
  have := Nat.size_le_size (Nat.mod_le a b)
  omega

theorem quotient : Fast nn nat (fun p => p.1/p.2) := x.comp divide
theorem remainder : Fast nn nat (fun p => p.1%p.2) := y.comp divide

def euclid (p : ℕ × ℕ) := if 0 < p.1 then (p.2%p.1,p.1) else p

theorem euclid_fast : Fast nn nn euclid := by
  have r := remainder.comp (y.pair x scan)
  refine (Fast.ite scan (pos.comp x) (r.pair x scan) (identity nn)).congr ?_
  intro p; simp only [euclid,decide_eq_true_eq]

theorem euclid_gcd (p : ℕ × ℕ) : (euclid p).1.gcd (euclid p).2 = p.1.gcd p.2 := by
  unfold euclid
  split
  · exact (Nat.gcd_rec ..).symm
  · rfl

theorem euclid_len (p : ℕ × ℕ) : nn.len (euclid p) ≤ nn.len p := by
  unfold euclid
  split
  · simp only [nn,pair_len,nat_len]
    have := Nat.size_le_size (Nat.mod_le p.2 p.1)
    omega
  · exact le_rfl

def twice (p : ℕ × ℕ) := euclid (euclid p)

theorem shrinks (p : ℕ × ℕ) : (twice p).1.size ≤ p.1.size-1 := by
  by_cases h : 0 < p.1
  · let r := p.2%p.1
    have lt : r < p.1 := Nat.mod_lt _ h
    have b : (twice p).1 ≤ p.1.div2 := by
      simp only [twice,euclid,h,↓reduceIte,Nat.div2_val]
      change (if 0 < r then (p.1%r,r) else (r,p.1)).1 ≤ _
      split
      · rename_i hr
        change p.1%r ≤ _
        have a := Nat.mod_lt p.1 hr
        have e : p.1%r ≤ p.1-r := by rw [Nat.mod_eq_sub_mod lt.le]; exact Nat.mod_le ..
        omega
      · dsimp only; omega
    exact (Nat.size_le_size b).trans (by
      have := half_size p.1 (Nat.size_pos.mpr h).ne'; omega)
  · simp [twice,euclid,show p.1 = 0 by omega]

theorem iterate_gcd (p : ℕ × ℕ) (n : ℕ) :
    let r := twice^[n] p
    nn.len r ≤ nn.len p ∧ r.1.size ≤ p.1.size-n ∧ r.1.gcd r.2 = p.1.gcd p.2 := by
  induction n with
  | zero => exact ⟨le_rfl,le_rfl,rfl⟩
  | succ n ih =>
    dsimp only at *
    rw [Function.iterate_succ_apply']
    let t := twice^[n] p
    refine ⟨(euclid_len (euclid t)).trans ((euclid_len t).trans ih.1),
      (shrinks t).trans ?_,(euclid_gcd (euclid t)).trans ((euclid_gcd t).trans ih.2.2)⟩
    have k : t.1.size ≤ p.1.size-n := ih.2.1
    omega

theorem gcd : Fast nn nat (fun p => p.1.gcd p.2) := by
  have init := (size.comp x).pair (identity nn) scan
  have run : Fast nn nn (fun p => twice^[p.1.size] p) := by
    have body : Fast nn nn twice := euclid_fast.comp euclid_fast
    refine Fast.iterate (w := nn) (v := nn) (N := fun p => p.1.size)
      (fun p i => twice^[i] p) ?_ body ?_ X ?_
    · simpa only [Function.iterate_zero, id_eq] using init
    · exact fun p i _ => (Function.iterate_succ_apply' twice i p).symm
    · intro p i _; rw [eval_X]; exact (iterate_gcd p i).1
  refine (y.comp run).congr ?_
  intro p
  obtain ⟨_,b,h⟩ := iterate_gcd p p.1.size
  rw [Nat.sub_self] at b
  rw [Nat.size_eq_zero.mp (Nat.eq_zero_of_le_zero b),Nat.gcd_zero_left] at h
  exact h

end ThreeBody.BlockLearn.Binary.Mag

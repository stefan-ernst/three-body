module
public import ThreeBody.BlockDigit

/-! TB-70. Carry and borrow propagation in the actual magnitude wire.
For subtraction keep both truncated differences of the high parts. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Mag
open Wire Polynomial Fast

def nn := nat.pair nat
theorem scan : Scan nn := Scan.nat.pair Scan.nat
theorem x : Fast nn nat Prod.fst := fst Scan.nat Scan.nat
theorem y : Fast nn nat Prod.snd := snd Scan.nat nat

theorem succ_size (n : ℕ) : (n+1).size ≤ n.size+1 := by
  apply Nat.size_le.mpr
  rw [pow_succ]
  have := Nat.lt_size_self n
  omega

theorem inc : Fast nat nat (fun n => n+1) := by
  have u := Fast.ite scan (odd.comp y) ((digit false).comp x) ((digit true).comp (half.comp y))
  refine recur Scan.nat size half (const Scan.nat nat 1) u
    (fun n h => ⟨half_le n,half_size n h⟩) ?_ ?_ (X+2) ?_
  · intro n h; rw [Nat.size_eq_zero.mp h]
  · intro n _
    dsimp only
    have e := Nat.bodd_add_div2 n
    cases h : n.bodd <;> simp [h] at e <;> simp [Nat.bit_val] <;> omega
  · intro n
    rw [nat_len,eval_add,eval_X,eval_ofNat,nat_len]
    have := succ_size n
    omega

theorem dec : Fast nat nat (fun n => n-1) := by
  have u := Fast.ite scan (odd.comp y) ((digit false).comp (half.comp y)) ((digit true).comp x)
  refine recur Scan.nat size half (const Scan.nat nat 0) u
    (fun n h => ⟨half_le n,half_size n h⟩) ?_ ?_ X ?_
  · intro n h; rw [Nat.size_eq_zero.mp h]
  · intro n hn
    dsimp only
    have e := Nat.bodd_add_div2 n
    have := mt Nat.size_eq_zero.mpr hn
    cases h : n.bodd <;> simp [h] at e <;> simp [Nat.bit_val] <;> omega
  · intro n
    rw [nat_len,eval_X,nat_len]
    have := Nat.size_le_size (Nat.sub_le n 1)
    omega

theorem binary {β : Type} {v : Wire β} {f : ℕ × ℕ → β} {g : ℕ → ℕ}
    {base : ℕ × ℕ → β} {up : β × ℕ × ℕ → β}
    (d : Fast nat nat g) (small : ∀ n, nat.len (g n) ≤ nat.len n)
    (b : Fast nn v base) (r : Fast (v.pair nn) v up)
    (zero : ∀ n, base (0,n) = f (0,n))
    (step : ∀ a b, a ≠ 0 → up (f (a.div2,g b),a,b) = f (a,b))
    (q : ℕ[X]) (bound : ∀ a b, v.len (f (a,b)) ≤ q.eval (nn.len (a,b))) :
    Fast nn v f := by
  refine recur scan (size.comp x) (half.parallel d Scan.nat) b r ?_ ?_ ?_ q
    (fun ⟨a,b⟩ => bound a b)
  · rintro ⟨a,b⟩ h
    refine ⟨?_,half_size a h⟩
    rw [nn,pair_len,pair_len]
    exact Nat.add_le_add (half_le a) (small b)
  · rintro ⟨a,b⟩ h
    rw [Nat.size_eq_zero.mp (show a.size = 0 from h)]
    exact zero b
  · rintro ⟨a,b⟩ h
    exact step a b (mt Nat.size_eq_zero.mpr h)

theorem add_size (a b : ℕ) : (a+b).size ≤ a.size+b.size+1 := by
  apply Nat.size_le.mpr
  rw [pow_succ]
  have h := (Nat.lt_size_self a).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right a.size b.size))
  have k := (Nat.lt_size_self b).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left b.size a.size))
  omega

theorem plus : Fast nn nat (fun p => p.1+p.2) := by
  have s := Scan.nat.pair scan
  have z := fst Scan.nat scan
  have args := snd Scan.nat nn
  have a := odd.comp (x.comp args)
  have b := odd.comp (y.comp args)
  have hi := Fast.ite s b ((digit false).comp (inc.comp z)) ((digit true).comp z)
  have lo := pack.comp (b.pair z s)
  refine binary half half_le y (Fast.ite s a hi lo) (by simp) ?_ (X+1) ?_
  · intro a b _
    dsimp only
    have i := Nat.bodd_add_div2 a
    have j := Nat.bodd_add_div2 b
    cases ha : a.bodd <;> cases hb : b.bodd <;>
      simp [ha,hb,Nat.bit_val] at i j ⊢ <;> omega
  · intro a b
    simp only [nn,eval_add,eval_X,eval_one,pair_len,nat_len]
    have := add_size a b
    omega

def borrow (a b : Bool) (p q : ℕ) : ℕ :=
  if a then
    if b then Nat.bit false p else if 0 < q then 0 else Nat.bit true p
  else if b then Nat.bit false p - 1 else Nat.bit false p

theorem borrow_eq (a b : ℕ) :
    borrow a.bodd b.bodd (a.div2-b.div2) (b.div2-a.div2) = a-b := by
  have i := Nat.bodd_add_div2 a
  have j := Nat.bodd_add_div2 b
  unfold borrow
  cases ha : a.bodd <;> cases hb : b.bodd <;>
    simp [ha,hb,Nat.bit_val] at i j ⊢ <;> (try split_ifs) <;> omega

theorem borrow_fast {α : Type} {w : Wire α} {a b : α → Bool} {p q : α → ℕ}
    (s : Scan w) (A : Fast w bit a) (B : Fast w bit b) (P : Fast w nat p) (Q : Fast w nat q) :
    Fast w nat (fun x => borrow (a x) (b x) (p x) (q x)) := by
  have d := (digit false).comp P
  have t := Fast.ite s (pos.comp Q) (const s nat 0) ((digit true).comp P)
  refine (Fast.ite s A (Fast.ite s B d t) (Fast.ite s B (dec.comp d) d)).congr ?_
  intro x; simp only [borrow,decide_eq_true_eq]

theorem differences : Fast nn nn (fun p => (p.1-p.2,p.2-p.1)) := by
  have s := scan.pair scan
  have args := snd scan nn
  have a := odd.comp (x.comp args)
  have b := odd.comp (y.comp args)
  have p := x.comp (fst scan scan)
  have q := y.comp (fst scan scan)
  have u := (borrow_fast s a b p q).pair (borrow_fast s b a q p) s
  refine binary half half_le ((const scan nat 0).pair y scan) u
    (by simp) (fun a b _ => Prod.ext (borrow_eq a b) (borrow_eq b a)) X ?_
  intro a b
  simp only [nn,eval_X,pair_len,nat_len]
  have := Nat.size_le_size (Nat.sub_le a b)
  have := Nat.size_le_size (Nat.sub_le b a)
  omega

theorem minus : Fast nn nat (fun p => p.1-p.2) := x.comp differences

theorem less : Fast nn bit (fun p => decide (p.1 < p.2)) :=
  (pos.comp (y.comp differences)).congr fun _ => by simp

theorem mul_size (a b : ℕ) : (a*b).size ≤ a.size+b.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self a) (Nat.lt_size_self b)

theorem times : Fast nn nat (fun p => p.1*p.2) := by
  have s := Scan.nat.pair scan
  have d := (digit false).comp (fst Scan.nat scan)
  have args := snd Scan.nat nn
  have u := Fast.ite s (odd.comp (x.comp args)) (plus.comp (d.pair (y.comp args) s)) d
  refine binary (identity nat) (fun _ => le_rfl) (const scan nat 0) u (by simp) ?_ X ?_
  · intro a b _
    dsimp only
    have e := congrArg (· * b) (Nat.bodd_add_div2 a)
    cases h : a.bodd <;> simp [h,add_mul,mul_assoc,Nat.bit_val] at e ⊢ <;> omega
  · intro a b
    simp only [nn,eval_X,pair_len,nat_len]
    have := mul_size a b
    omega

end ThreeBody.BlockLearn.Binary.Mag

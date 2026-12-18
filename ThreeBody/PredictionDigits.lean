module
public import ThreeBody.PredictionHit

/-! TB-73 / TB-70. Unary operations for explicit row indices and
dimensions, never for implicit time addresses. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Dictionary
open Wire Fast Polynomial

theorem twice : Scan Budget.two := Scan.unary.pair Scan.unary

theorem multiply : Fast Budget.two unary (fun p => p.1*p.2) := by
  have a := (identity unary).pair (const Scan.unary unary 0) Scan.unary
  have start := (fst Scan.unary Scan.unary).pair
    (a.comp (snd Scan.unary unary)) twice
  have h : Fast Budget.two Budget.two (fun p => (p.2,p.1*p.2)) := by
    refine iterate (N := Prod.fst) (fun p : ℕ × ℕ => fun i => (p.2,i*p.2))
      ?_ ((fst Scan.unary Scan.unary).pair Fast.add twice) ?_ (X+X*X) ?_
    · simpa only [zero_mul,Budget.two] using start
    · intro p i _; simp only [Nat.succ_mul]
    · intro p i hi
      simp only [Budget.two,pair_len,unary_len,eval_add,eval_mul,eval_X]
      have := Nat.mul_le_mul (show i ≤ p.1+1+(p.2+1) by omega)
        (show p.2 ≤ p.1+1+(p.2+1) by omega)
      omega
  exact (snd Scan.unary unary).comp h

def tick (p : ℕ × ℕ × ℕ) :=
  if p.2.2+1 = p.1 then (p.1,p.2.1+1,0) else (p.1,p.2.1,p.2.2+1)

theorem tick_eq (a b : ℕ) : tick (b,a/b,a%b) = (b,(a+1)/b,(a+1)%b) := by
  by_cases hb : 0 < b
  · have e := Nat.mod_add_div a b
    have r := Nat.mod_lt a hb
    simp only [tick]
    split
    · have h := (Nat.div_mod_unique (a := a+1) (d := a/b+1) (c := 0) hb).mpr
        (by rw [mul_add,mul_one]; constructor <;> omega)
      rw [h.1,h.2]
    · have h := (Nat.div_mod_unique (a := a+1) (d := a/b) (c := a%b+1) hb).mpr
        (by constructor <;> omega)
      rw [h.1,h.2]
  · simp [tick,show b = 0 by omega]

theorem divmod : Fast Budget.two Budget.two (fun p => (p.1/p.2,p.1%p.2)) := by
  have u := Scan.unary
  have s := u.pair twice
  have b := fst u twice
  have p := snd u Budget.two
  have q := (fst u u).comp p
  have r := succ.comp ((snd u unary).comp p)
  have test := unaryEq.comp (r.pair b s)
  have body : Fast (unary.pair Budget.two) (unary.pair Budget.two) tick := by
    refine (Fast.ite s test (b.pair ((succ.comp q).pair (const s unary 0) s) s)
      (b.pair (q.pair r s) s)).congr ?_
    intro x; simp only [tick,decide_eq_true_eq]
  have h : Fast Budget.two (unary.pair Budget.two) (fun x => (x.2,x.1/x.2,x.1%x.2)) := by
    refine iterate (N := Prod.fst) (fun x : ℕ × ℕ => fun i => (x.2,i/x.2,i%x.2))
      ?_ body (fun x i _ => tick_eq i x.2) (2*X) ?_
    · simp only [Nat.zero_div,Nat.zero_mod]
      exact (fst u u).pair ((snd u unary).pair (const twice Budget.two (0,0)) twice) twice
    · intro x i hi
      simp only [Budget.two,pair_len,unary_len,eval_mul,eval_ofNat,eval_X]
      have := Nat.div_le_self i x.2
      have := Nat.mod_le i x.2
      omega
  exact p.comp h

variable {α : Type} {w : Wire α} {m n : α → ℕ}

theorem plus (s : Scan w) (a : Fast w unary m) (b : Fast w unary n) :
    Fast w unary (fun x => m x + n x) := Fast.add.comp (b.pair a s)

theorem times (s : Scan w) (a : Fast w unary m) (b : Fast w unary n) :
    Fast w unary (fun x => m x * n x) := multiply.comp (a.pair b s)

theorem power (s : Scan w) (a : Fast w unary m) (k : ℕ) :
    Fast w unary (fun x => m x ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using const s unary 1
  | succ k ih => simpa only [pow_succ] using times s ih a

theorem digit (s : Scan w) (a : Fast w unary m) (b : Fast w unary n) (k : ℕ) :
    Fast w unary (fun x => m x / n x ^ k % n x) := by
  have q := (fst Scan.unary Scan.unary).comp (divmod.comp (a.pair (power s b k) s))
  exact (snd Scan.unary unary).comp (divmod.comp (q.pair b s))

end ThreeBody.BlockLearn.Binary.Dictionary

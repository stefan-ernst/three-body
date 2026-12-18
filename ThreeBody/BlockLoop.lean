module
public import ThreeBody.BlockFast

/-! TB-70. Bounded iteration. Intermediate values, not just the final
result, have to fit the polynomial supplied to `Fast.iterate`. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Fast
open Code Wire Polynomial

theorem rounds {a : Code} (words : ℕ → Tape) (m n : ℕ)
    (step : ∀ i < n, Acts a (words i) (words (i+1)) m) (s : Rest) (x t : Tape) :
    (loop .num a).Runs (s.bank (words 0 ++ x) (unary.put n ++ t))
      (s.bank (words n ++ x) t) (n*(1+m)+2) := by
  induction n generalizing words with
  | zero => rw [zero_mul,zero_add]; exact done _ (x' := t) rfl
  | succ n ih =>
    rw [show unary.put (n+1) = true::unary.put n by simp [unary,List.replicate_succ],
      Nat.succ_mul,add_comm (n*_),(add_assoc (1+m))]
    exact Code.next (x' := unary.put n ++ t) rfl
      (step 0 (by omega) s x _) (ih (fun i => words (i+1)) (fun i h => step _ (by omega)))

theorem runLoop {a : Code} (words : ℕ → Tape) (m n : ℕ)
    (step : ∀ i < n, Acts a (words i) (words (i+1)) m) :
    Acts (Sink.discard.counted a) (unary.put n ++ words 0) (words n)
      (1+(6*n+5)+(n*(1+m)+2)) := by
  intro s x t
  rw [List.append_assoc]
  have h := Sink.discard.headRun n s (words 0 ++ x) (false::t)
  rw [Sink.dropBits] at h
  have g := rounds words m n step s x t
  rw [show unary.put n ++ t = List.replicate n true ++ false::t by simp [unary]] at g
  exact ((write .num false (s.bank _ t)).seq h).seq g

variable {α β : Type} {w : Wire α} {v : Wire β} {N : α → ℕ} {f : β → β}

theorem iterate (state : α → ℕ → β)
    (init : Fast w (unary.pair v) (fun x => (N x,state x 0)))
    (body : Fast v v f) (step : ∀ x i, i < N x → f (state x i) = state x (i+1))
    (q : ℕ[X]) (size : ∀ x i, i ≤ N x → v.len (state x i) ≤ q.eval (w.len x)) :
    Fast w v (fun x => state x (N x)) := by
  obtain ⟨a,p,h⟩ := init
  obtain ⟨b,r,g⟩ := body
  refine ⟨a.seq (Sink.discard.counted b),p+(1+(6*p+5)+(p*(1+r.comp q)+2))+q,fun x => ?_⟩
  simp only [eval_add,eval_mul,eval_one,eval_ofNat,eval_comp]
  have le : N x ≤ p.eval (w.len x) := by
    have := (h x).1
    rw [pair_len,unary_len] at this
    dsimp only at this; omega
  let M := r.eval (q.eval (w.len x))
  have run (i) (hi : i < N x) :
      Acts b (v.put (state x i)) (v.put (state x (i+1))) M := by
    rw [← step x i hi]
    exact (g _).2.mono (Engine.monotone r (size x i hi.le))
  have c := runLoop (fun i => v.put (state x i)) M (N x) run
  refine ⟨(size x _ le_rfl).trans (Nat.le_add_left ..),((h x).2.seq c).mono ?_⟩
  have := Nat.mul_le_mul_right (1+M) le
  unfold M at *
  omega

theorem succ : Fast unary unary Nat.succ := by
  refine ⟨push .src true,X+1,fun x => ?_⟩
  rw [eval_add,eval_X,eval_one,unary_len,unary_len]
  refine ⟨le_rfl,fun s y t => ?_⟩
  rw [show unary.put x.succ = true::unary.put x by simp [unary,List.replicate_succ]]
  exact (write .src true _).mono (by omega)

theorem pred : Fast unary unary Nat.pred := by
  refine ⟨pop .src (fun b => if b then skip else push .src false),X+2,fun x => ?_⟩
  rw [eval_add,eval_X,eval_ofNat,unary_len,unary_len]
  refine ⟨by rw [Nat.pred_eq_sub_one]; omega,fun s y t => Runs.mono (n := 1+1) ?_ (by omega)⟩
  cases x with
  | zero => exact Code.read (b := false) (x' := y) rfl (write .src false _)
  | succ x =>
    rw [show unary.put (x+1) = true::unary.put x by simp [unary,List.replicate_succ]]
    exact Code.read (b := true) (x' := unary.put x ++ y) rfl (idle _)

theorem add : Fast (unary.pair unary) unary (fun x => x.2+x.1) := by
  refine iterate (N := Prod.fst) (fun x : ℕ × ℕ => fun i => x.2+i)
    (identity _) succ (by intros; rfl) X ?_
  intro x i h
  rw [eval_X,pair_len,unary_len,unary_len,unary_len]
  omega

theorem sub : Fast (unary.pair unary) unary (fun x => x.2-x.1) := by
  refine iterate (N := Prod.fst) (fun x : ℕ × ℕ => fun i => x.2-i)
    (identity _) pred (by intros; rw [Nat.pred_eq_sub_one]; omega) X ?_
  intro x i h
  rw [eval_X,pair_len,unary_len,unary_len,unary_len]
  omega

theorem positive : Fast unary bit (fun n => decide (0 < n)) := by
  obtain ⟨a,c,h⟩ := Scan.unary Sink.discard
  refine ⟨pop .src (fun b => if b then a.seq (push .src true) else push .src false),
    C c*X+2,fun x => ?_⟩
  rw [eval_add,eval_mul,eval_C,eval_X,eval_ofNat]
  refine ⟨show 1 ≤ _ by omega,fun s y t => ?_⟩
  cases x with
  | zero =>
    exact Runs.mono (n := 1+1) (Code.read (b := false) (x' := y) rfl (write .src false _))
      (by omega)
  | succ x =>
    rw [show unary.put (x+1) = true::unary.put x by simp [unary,List.replicate_succ]]
    apply Runs.mono (n := 1+(c*(unary.len x+1)+1))
    · exact Code.read (b := true) (x' := unary.put x ++ y) rfl
        (((Acts.drop (h x)) s y t).seq (write .src true _))
    · rw [unary_len,unary_len]; omega

end ThreeBody.BlockLearn.Binary.Fast

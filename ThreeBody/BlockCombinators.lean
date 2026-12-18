module
public import ThreeBody.BlockReadout

/-! TB-70. List operations used to assemble explicit tensor products
and to count distinct coefficient keys. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Fast
open Wire Polynomial
variable {α β γ : Type} {w : Wire α} {v : Wire β} {z : Wire γ}

theorem appendLen (w : Wire α) (a b : List α) :
    w.list.len (a++b)+1 = w.list.len a+w.list.len b := by
  simp only [list_len,List.length_append,List.map_append,List.sum_append]; omega

theorem joinList [Inhabited α] (s : Scan w) :
    Fast (w.list.pair w.list) w.list (fun p => p.1++p.2) := by
  refine onList s s.list s.list (identity _) (fun _ => le_rfl) (identity _)
    ((cons s).comp ((fst s s.list).left _)) (fun _ => rfl) (fun _ _ _ => rfl) X ?_
  intro l y; rw [pair_len,eval_X,← appendLen]; exact Nat.le_succ _

theorem flatten [Inhabited α] (s : Scan w) : Fast w.list.list w.list List.flatten := by
  have f : Fast (w.list.list.pair w.list) w.list (fun x => x.1.flatten ++ x.2) := by
    refine onList s.list s.list s.list (identity _) (fun _ => le_rfl) (identity _)
      ((joinList s).comp ((fst s.list s.list).left _)) (fun _ => rfl)
      (by intros; simp [List.append_assoc]) X ?_
    intro l y
    have h : w.list.len l.flatten ≤ w.list.list.len l := by
      induction l with
      | nil => exact le_rfl
      | cons a l ih =>
        rw [cons_len,List.flatten_cons]
        have := appendLen w a l.flatten; omega
    rw [pair_len,eval_X]; dsimp only
    have := appendLen w l.flatten y; omega
  exact (f.comp ((identity _).pair (const s.list.list _ []) s.list.list)).congr
    fun _ => List.append_nil _

theorem repeatList (s : Scan w) :
    Fast (unary.pair w) w.list (fun p => List.replicate p.1 p.2) := by
  refine (generate (Scan.unary.pair s) s (fst Scan.unary s)
    ((snd Scan.unary w).comp (snd Scan.unary (unary.pair w)))).congr ?_
  intro p; exact List.ofFn_const p.1 p.2

theorem zip [Inhabited α] [Inhabited β] (s : Scan w) (t : Scan v) :
    Fast (w.list.pair v.list) (w.pair v).list (fun p => p.1.zip p.2) := by
  have r := s.pair t
  have u := s.pair t.list
  have g := u.pair r.list
  have a := fst u r.list
  have b := snd u (w.pair v).list
  have l := (snd s v.list).comp a
  have c := (cons r).comp (((head t default).right s).left _)
  have up := Fast.ite g (positive.comp ((length t).comp l)) c b
  refine onList s t.list r.list (tail t) (tail_le _) (const t.list _ []) up
    (fun _ => rfl) ?_ X ?_
  · intro x l y; cases y <;> simp [List.zip]
  · intro l y; rw [eval_X,pair_len]; dsimp only
    induction l generalizing y with
    | nil => simp [list_len]
    | cons a l ih =>
      cases y with
      | nil => simp [list_len]
      | cons b y =>
        have := ih y
        rw [List.zip_cons_cons,cons_len,cons_len,cons_len,pair_len]; dsimp only; omega

theorem zipWith [Inhabited α] [Inhabited β] (s : Scan w) (t : Scan v) (r : Scan z)
    {f : α → β → γ} (h : Fast (w.pair v) z (fun p => f p.1 p.2)) :
    Fast (w.list.pair v.list) z.list (fun p => List.zipWith f p.1 p.2) := by
  refine ((mapList (s.pair t) r h).comp (zip s t)).congr ?_
  rintro ⟨l,y⟩; dsimp only
  induction l generalizing y with
  | nil => simp
  | cons a l ih => cases y <;> simp [ih]

def cross (f : α → β → γ) (x : List α) (y : List β) :=
  x.flatMap fun a => y.map (f a)

theorem crossWith [Inhabited α] [Inhabited β] [Inhabited γ]
    (s : Scan w) (t : Scan v) (r : Scan z) {f : α → β → γ}
    (h : Fast (w.pair v) z (fun p => f p.1 p.2)) :
    Fast (w.list.pair v.list) z.list (fun p => cross f p.1 p.2) := by
  have each := (mapWith t s r (h.comp (Pass.swap t s))).comp (Pass.swap s t.list)
  refine ((flatten r).comp (mapWith s t.list r.list each)).congr ?_
  intro p; rw [cross,List.flatMap_def]; rfl

theorem zipOfFn {n : ℕ} (f : α → β → γ) (x : Fin n → α) (y : Fin n → β) :
    List.zipWith f (List.ofFn x) (List.ofFn y) = List.ofFn (fun i => f (x i) (y i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.zipWith_cons_cons,ih,List.ofFn_succ]

theorem crossOfFn {m n : ℕ} (f : α → β → γ) (x : Fin m → α) (y : Fin n → β) :
    cross f (List.ofFn x) (List.ofFn y) = List.ofFn (fun i : Fin (m*n) =>
      f (x (finProdFinEquiv.symm i).1) (y (finProdFinEquiv.symm i).2)) := by
  rw [cross,List.flatMap_def,List.map_ofFn,List.ofFn_mul]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i; simp only [Function.comp_apply,List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  have e : finProdFinEquiv (i,j) = (⟨i.val*n+j.val,by
      have := Nat.mul_le_mul_right n i.isLt
      rw [Nat.succ_mul] at this; omega⟩ : Fin (m*n)) := by
    apply Fin.ext
    change j.val+n*i.val = i.val*n+j.val
    rw [add_comm,mul_comm]
  rw [← e,Equiv.symm_apply_apply]; rfl

end ThreeBody.BlockLearn.Binary.Fast

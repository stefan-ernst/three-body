module
public import ThreeBody.BlockSpine

/-! TB-70. Uniform list recursion with a context that may shrink at
each step. This includes mapping with shared parameters and zipping
two tables without assuming constant-time indexing. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Fast
open Wire Polynomial
variable {α β γ : Type} {w : Wire α} {v : Wire β} {z : Wire γ}
  [Inhabited α]

theorem onList (s : Scan w) (t : Scan v) (r : Scan z)
    {f : List α × β → γ} {next : β → β} {base : β → γ} {up : (α × β) × γ → γ}
    (move : Fast v v next) (small : ∀ y, v.len (next y) ≤ v.len y)
    (start : Fast v z base) (step : Fast ((w.pair v).pair z) z up)
    (empty : ∀ y, base y = f ([],y))
    (more : ∀ a l y, up ((a,y),f (l,next y)) = f (a::l,y))
    (q : ℕ[X]) (bound : ∀ l y, z.len (f (l,y)) ≤ q.eval ((w.list.pair v).len (l,y))) :
    Fast (w.list.pair v) z f := by
  have scan := s.list.pair t
  have first := (head s default).left v
  have b := step.comp ((first.comp (snd r (w.list.pair v))).pair
    (fst r scan) (r.pair scan))
  refine recur scan ((length s).comp (fst s.list t)) ((tail s).parallel move s.list)
    (start.comp (snd s.list v)) b ?_ ?_ ?_ q (fun ⟨l,y⟩ => bound l y)
  · rintro ⟨l,y⟩ h
    refine ⟨?_,?_⟩
    · rw [pair_len,pair_len]; exact Nat.add_le_add (tail_le w l) (small y)
    · change l.tail.length+1 = l.length
      change l.length ≠ 0 at h
      rw [List.length_tail]; omega
  · rintro ⟨l,y⟩ h
    rw [List.length_eq_zero_iff.mp (show l.length = 0 from h)]
    exact empty y
  · rintro ⟨_|⟨a,l⟩,y⟩ h
    · exact (h rfl).elim
    · exact more a l y

omit [Inhabited α] in
theorem output {f : α → β} (h : Fast w v f) :
    ∃ p : ℕ[X], ∀ x, v.len (f x) ≤ p.eval (w.len x) := by
  obtain ⟨_,p,g⟩ := h
  exact ⟨p,fun x => (g x).1⟩

theorem mapWith (s : Scan w) (t : Scan v) (r : Scan z) {f : α × β → γ}
    (h : Fast (w.pair v) z f) :
    Fast (w.list.pair v) z.list (fun p => p.1.map (fun a => f (a,p.2))) := by
  obtain ⟨p,k⟩ := output h
  refine onList s t r.list (identity v) (fun _ => le_rfl) (const t z.list [])
    ((cons r).comp (h.left z.list)) (fun _ => rfl) (fun _ _ _ => rfl)
    (X+1+X*p) ?_
  intro l y
  simp only [eval_add,eval_one,eval_mul,eval_X,pair_len]
  have le := (count_le w l).trans (Nat.le_add_right _ (v.len y))
  refine (bound_list z (k := p.eval (w.list.len l+v.len y)) ?_).trans ?_
  · intro u hu
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
    exact (k (a,y)).trans (Engine.monotone p (by
      rw [pair_len]; exact Nat.add_le_add (member w ha) le_rfl))
  · rw [List.length_map]
    exact Nat.add_le_add (Nat.succ_le_succ le) (Nat.mul_le_mul_right _ le)

theorem mapList (s : Scan w) (t : Scan v) {f : α → β} (h : Fast w v f) :
    Fast w.list v.list (List.map f) := by
  have body := h.comp (fst s Scan.bit)
  exact (mapWith s Scan.bit t body).comp
    ((identity w.list).pair (const s.list bit false) s.list)

theorem foldRight (s : Scan w) (t : Scan v) {f : α → β → β}
    (step : Fast (w.pair v) v (fun p => f p.1 p.2))
    (q : ℕ[X]) (bound : ∀ l y, v.len (List.foldr f y l) ≤ q.eval ((w.list.pair v).len (l,y))) :
    Fast (w.list.pair v) v (fun p => p.1.foldr f p.2) :=
  onList s t t (identity v) (fun _ => le_rfl) (identity v)
    (step.comp ((fst s t).left v)) (fun _ => rfl) (fun _ _ _ => rfl) q bound

end ThreeBody.BlockLearn.Binary.Fast

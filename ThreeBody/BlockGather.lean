module
public import ThreeBody.BlockPass

/-! TB-70. Parse a counted sequence with one shared parameter.
An accumulator of expanded records precedes the unread compact suffix. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary
open Wire Polynomial Code

theorem Fast.reverse {α : Type} [Inhabited α] {w : Wire α} (s : Scan w) :
    Fast w.list w.list List.reverse := by
  have t := Scan.unary.pair s.list
  have i := fst Scan.unary s.list
  have l := snd Scan.unary w.list
  have k := sub.comp ((succ.comp i).pair ((length s).comp l) t)
  refine (generate s.list s (length s) (fetch t s default k l)).congr ?_
  intro x
  apply List.ext_getElem (by simp)
  intro j h g
  rw [List.getElem_ofFn,List.getElem_reverse]
  dsimp only
  simp only [List.length_ofFn] at h
  rw [show x.length-(j+1) = x.length-1-j by omega,List.getElem?_eq_getElem (by omega)]
  rfl

namespace Pass
variable {ι κ α β : Type} {w : Wire α} {r : Wire β} {ctx : ι → α}
  {raw : ι → Tape} {out : ι → β}

theorem collectStep (s : Scan w) (t : Scan r)
    (h : Pass (fun i => w.put (ctx i) ++ raw i) (fun i => r.put (out i))) :
    Pass (fun p : List β × ι => (r.list.pair w).put (p.1,ctx p.2) ++ raw p.2)
      (fun p => (r.list.pair w).put (out p.2::p.1,ctx p.2)) := by
  have d := ((fast (Fast.dup s) ctx).tail raw).pull (Prod.snd (α := List β))
  have e := (h.under s ctx).pull (Prod.snd (α := List β))
  have f := ((d.seq (e.congr (by intro; simp only [Trial.put_pair,List.append_assoc])
    (fun _ => rfl))).under t.list Prod.fst)
  have st := t.list.pair (s.pair t)
  have b := Fast.snd t.list (w.pair r)
  have y := (Fast.snd s r).comp b
  have c := (Fast.fst s t).comp b
  have g := Fast.cons t |>.comp (y.pair (Fast.fst t.list (s.pair t)) st)
  refine (f.seq (fast (g.pair c st) (fun p : List β × ι => (p.1,ctx p.2,out p.2)))).congr
    ?_ (fun _ => rfl)
  intro i; simp only [Trial.put_pair,List.append_assoc]

theorem collectChain {n L B : ℕ} {a : Code} (p : ℕ[X])
    (step : ∀ (l : List β) i,
      Acts a ((r.list.pair w).put (l,ctx i) ++ raw i)
        ((r.list.pair w).put (out i::l,ctx i))
        (p.eval (((r.list.pair w).put (l,ctx i) ++ raw i).length)))
    (x : α) (l : List ι) (acc : List β)
    (same : ∀ i ∈ l, ctx i = x) (small : ∀ i ∈ l, r.len (out i) ≤ B)
    (len : w.len x + (l.flatMap raw).length ≤ L)
    (cap : r.list.len acc + l.length*(1+B) ≤ n) :
    Chain a (p.eval (n+L)) ((r.list.pair w).put (acc,x) ++ l.flatMap raw)
      ((r.list.pair w).put ((l.map out).reverse ++ acc,x)) l.length := by
  induction l generalizing acc with
  | nil => simp only [List.flatMap_nil,List.append_nil,List.map_nil,List.reverse_nil,
      List.nil_append,List.length_nil]; exact .nil _
  | cons i l ih =>
    simp only [List.flatMap_cons,List.length_append] at len
    rw [List.length_cons,Nat.succ_mul] at cap
    have b := small i (by simp)
    have g := step acc i
    rw [same i (by simp)] at g
    have le : ((r.list.pair w).put (acc,x) ++ raw i).length ≤ n+L := by
      rw [List.length_append,← Wire.len,pair_len]; dsimp only; omega
    rw [List.flatMap_cons,← List.append_assoc,List.length_cons,List.map_cons,
      List.reverse_cons,List.append_assoc _ [out i] acc,List.singleton_append]
    refine .cons ((g.mono (Engine.monotone p le)).tail _) (ih _
      (fun j hj => same j (by simp [hj])) (fun j hj => small j (by simp [hj])) (by omega) ?_)
    rw [cons_len]; omega

theorem gather [Inhabited β] (s : Scan w) (t : Scan r)
    (h : Pass (fun i => w.put (ctx i) ++ raw i) (fun i => r.put (out i)))
    (x : κ → α) (l : κ → List ι) (same : ∀ j i, i ∈ l j → ctx i = x j) :
    Pass (fun j => unary.put (l j).length ++ (w.put (x j) ++ (l j).flatMap raw))
      (fun j => r.list.put ((l j).map out)) := by
  obtain ⟨a,p,step⟩ := collectStep s t h
  obtain ⟨_,q,size⟩ := h
  let R := 1+X*(1+q)
  have pre := ((fast (Fast.const s r.list [] |>.pair (Fast.identity w) s) x).tail
    (fun j => (l j).flatMap raw)).under Scan.unary (fun j => (l j).length)
  have post := fast ((Fast.reverse t).comp (Fast.fst t.list s))
    (fun j => (((l j).map out).reverse,x j))
  refine pre.seq (Pass.seq ?_ (post.congr (fun _ => rfl)
    (fun j => congrArg r.list.put (List.reverse_reverse _))))
  refine ⟨Sink.discard.counted a,R+(1+(6*X+5)+(X*(1+p.comp (R+X))+2)),fun j => ?_⟩
  let L := (unary.put (l j).length ++ ((r.list.pair w).put ([],x j) ++
    (l j).flatMap raw)).length
  have eq : L = (l j).length+1+(1+w.len (x j)+((l j).flatMap raw).length) := by
    unfold L
    rw [List.length_append,List.length_append,← Wire.len,← Wire.len,unary_len,pair_len]; rfl
  have len : (l j).length ≤ L := by omega
  have small (i) (hi : i ∈ l j) : r.len (out i) ≤ q.eval L := by
    refine (size i).1.trans (Engine.monotone q ?_)
    dsimp only
    rw [same j i hi,List.length_append,← Wire.len]
    have u : (raw i).length ≤ ((l j).flatMap raw).length := by
      rw [List.length_flatMap]
      exact List.le_sum_of_mem (List.mem_map_of_mem hi (f := fun i => (raw i).length))
    omega
  have cap : 1+(l j).length*(1+q.eval L) ≤ R.eval L := by
    simp only [R,eval_add,eval_mul,eval_one,eval_X]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _
  have c := collectChain (n := R.eval L) (L := L) p (fun acc i => (step (acc,i)).2)
    (x j) (l j) [] (same j) small (by omega) cap
  rw [List.append_nil] at c
  change _ ≤ eval L _ ∧ Acts _ _ _ (eval L _)
  simp only [eval_add,eval_mul,eval_X,eval_comp,eval_one,eval_ofNat]
  constructor
  · rw [← Wire.len,pair_len]
    have k := bound_list r (l := ((l j).map out).reverse) (k := q.eval L) (by
      intro b hb
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hb)
      exact small i hi)
    rw [List.length_reverse,List.length_map] at k
    dsimp only
    rw [mul_add,mul_one] at cap
    omega
  · refine c.counted.mono ?_
    have := Nat.mul_le_mul_right (1+p.eval (R.eval L+L)) len
    omega

end Pass
end ThreeBody.BlockLearn.Binary

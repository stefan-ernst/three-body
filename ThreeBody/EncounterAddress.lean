module

public import ThreeBody.EncounterPrefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! TB-217. All assignments can be read in one word. The selected
occurrences have positive orientation and the product on entry is
the identity. Compute the index without inspecting a truth value. -/
@[expose] public noncomputable section
namespace ThreeBody.EncounterAddress
open EncounterWord EncounterPrefix

def slots : Formula → ℕ
  | .lit _ | .var _ => 1
  | .not x => slots x + 1
  | .and x y => 22 * slots x + 8 * slots y + 32
  | .or x y => 23 * slots x + 9 * slots y + 32
  | .all _ x => 30 * slots x + 32
  | .ex _ x => 32 * slots x + 32

private def size : Expr → ℕ
  | .id | .bit _ => 1
  | .seq x y => size x + size y
  | .inv x => size x

private theorem width (x : Expr) (b : Bool) : (bits x b).length = 64 * size x := by
  induction x generalizing b with
  | id => cases b <;> decide
  | bit c => cases b <;> cases c <;> decide
  | seq x y ih jk =>
    cases b <;> simp only [bits,List.length_append,ih,jk,size] <;> ring
  | inv x ih => exact ih _

private theorem andSize (x y : Expr) :
    size (conj x y) = 22 * size x + 8 * size y + 32 := by
  simp only [conj,copies,size]
  ring

private theorem count (σ : Env) (f : Formula) : size (compile σ f) = slots f := by
  induction f generalizing σ with
  | lit b => cases b <;> rfl
  | var i => simp only [compile,literal]; cases σ i <;> rfl
  | not x ih => simp only [compile,neg,size,ih,slots]; ring
  | and x y ih jk => simp only [compile,andSize,ih,jk,slots]
  | or x y ih jk => simp only [compile,disj,size,andSize,ih,jk,slots]; ring
  | all i x ih => simp only [compile,andSize,ih,slots]; ring
  | ex i x ih => simp only [compile,disj,size,andSize,ih,slots]; ring

def mask (x : Formula) := Formula.or (.lit false) (.and x (.lit false))

def tree (i : ℕ) : ℕ → Formula → Formula
  | 0, x => mask x
  | n+1, x => .ex i (tree (i+1) n x)

def fill (σ : Env) (i : ℕ) : List Bool → Env
  | [] => σ
  | b :: w => fill (Function.update σ i b) (i+1) w

def span (s : ℕ) : ℕ → ℕ
  | 0 => 23 + 9 * (22 * s + 8 + 32) + 32
  | n+1 => 32 * span s n + 32

-- Read right to left. The true child is visited first.
def offset (s : ℕ) : List Bool → ℕ
  | [] => 187 * s + 396
  | b :: w => (if b then 30 else 31) * span s w.length + 32 + offset s w

def index (f x : Formula) (w : List Bool) :=
  64 * (22 * slots f + 8 * span (slots x) w.length + 32 + offset (slots x) w)

theorem within (s : ℕ) (w : List Bool) : offset s w < span s w.length := by
  induction w with
  | nil => simp only [offset,List.length_nil,span]; omega
  | cons b w ih =>
    cases b <;> simp only [offset,List.length_cons,span,Bool.false_eq_true,↓reduceIte] <;> omega

/-- Opposite children are ordered whatever the two remaining assignments.
Prepending the same assignment bits adds the same offset. -/
theorem order (s : ℕ) (p u v : List Bool) (eq : u.length = v.length) :
    offset s (p ++ true :: u) < offset s (p ++ false :: v) := by
  induction p with
  | nil =>
    have h := within s u
    rw [eq] at h
    simp only [List.nil_append,offset,Bool.false_eq_true,↓reduceIte,eq]
    omega
  | cons b p ih =>
    simp only [List.cons_append,offset,List.length_append,List.length_cons,eq]
    exact Nat.add_lt_add_left ih _

private theorem shape (σ : Env) (i n : ℕ) (x : Formula) :
    truth σ (tree i n x) = false ∧ slots (tree i n x) = span (slots x) n := by
  induction n generalizing σ i with
  | zero => simp [tree,mask,truth,slots,span]
  | succ n ih =>
    simp [tree,truth,slots,span,(ih _ (i+1)).1,(ih σ (i+1)).2]

private def front (x y : Expr) := bits (.inv (conj x y)) false

private theorem reset {σ τ : Env} {f g : Formula}
    (hf : truth σ f = false) (hg : truth τ g = false) :
    run (front (compile σ f) (compile τ g)) = one := by
  have hx : value (compile σ f) = one := by
    simpa only [expanded,Bool.false_eq_true,↓reduceIte,hf,EncounterWord.code] using correct σ f
  have hy : value (compile τ g) = one := by
    simpa only [expanded,Bool.false_eq_true,↓reduceIte,hg,EncounterWord.code] using correct τ g
  simp only [front,expanded,Bool.false_eq_true,↓reduceIte,conj,value,copies,hx,hy]
  decide +kernel

private theorem locate (σ : Env) (i : ℕ) (x : Formula) (w : List Bool) :
    ∃ p t, bits (compile σ (tree i w.length x)) false =
      p ++ bits .id false ++ t ∧ p.length = 64 * offset (slots x) w ∧
      run p = entry (truth (fill σ i w) x) := by
  induction w generalizing σ i with
  | nil =>
    obtain ⟨⟨t,e⟩,r,_⟩ := inside σ (.lit false) x (.lit false) 0 rfl rfl
    refine ⟨_,t,e,?_,r⟩
    simp only [cut,nest,descent,lead,List.length_append,List.length_nil,width,
      size,andSize,compile,copies,count,offset,literal,↓reduceIte,Bool.false_eq_true]
    ring
  | cons b w ih =>
    let a := tree (i+1) w.length x
    let u := Function.update σ i false
    let v := Function.update σ i true
    let l := compile u a
    let r := compile v a
    have hu : truth u a = false := (shape u _ _ _).1
    have hv : truth v a = false := (shape v _ _ _).1
    have pref : run (front l r) = one := reset hu hv
    have widthA : slots a = span (slots x) w.length := (shape u _ _ _).2
    have len : (front l r).length = 64 * (30 * span (slots x) w.length + 32) := by
      simp only [front,l,r,width,size,andSize,count,widthA]
      ring
    change ∃ p t, (front l r ++ bits r false) ++ bits l false = p ++ bits .id false ++ t ∧
      p.length = 64 * offset (slots x) (b :: w) ∧ run p = entry (truth (fill σ i (b :: w)) x)
    cases b
    · obtain ⟨p,t,e,k,m⟩ := ih u (i+1)
      have right : run (bits r false) = one := by rw [show r = compile v a from rfl,correct,hv]; rfl
      have rl : (bits r false).length = 64 * span (slots x) w.length := by
        rw [width,count,widthA]
      change bits l false = _ at e
      refine ⟨front l r ++ bits r false ++ p,t,?_,?_,?_⟩
      · simp only [e,List.append_assoc]
      · simp only [List.length_append,len,rl,k,offset,Bool.false_eq_true,↓reduceIte]; ring
      · rw [concat,concat,pref,right,m]
        simp [fill,u,mul,one]
    · obtain ⟨p,t,e,k,m⟩ := ih v (i+1)
      change bits r false = _ at e
      refine ⟨front l r ++ p,t ++ bits l false,?_,?_,?_⟩
      · simp only [e,List.append_assoc]
      · simp only [List.length_append,len,k,offset,↓reduceIte]; ring
      · rw [concat,pref,m]
        simp [fill,v,mul,one]

/-- The same compiled word works for every address of the given length. -/
theorem read (σ : Env) (i : ℕ) (f x : Formula) (hf : truth σ f = false)
    (w : List Bool) :
    let a := bits (compile σ (.or f (tree i w.length x))) false
    (∃ t, a = a.take (index f x w) ++ bits .id false ++ t) ∧
    run (a.take (index f x w)) = entry (truth (fill σ i w) x) ∧ run a = one := by
  let g := tree i w.length x
  obtain ⟨hg,lg⟩ := shape σ i w.length x
  obtain ⟨p,t,e,k,m⟩ := locate σ i x w
  let l := compile σ f
  let r := compile σ g
  let a := bits (compile σ (.or f g)) false
  let z := front l r ++ p
  have split : a = z ++ (bits .id false ++ t ++ bits l false) := by
    change (front l r ++ bits r false) ++ bits l false = _
    change bits r false = _ at e
    simp only [z,e,List.append_assoc]
  have len : z.length = index f x w := by
    simp only [z,front,l,r,g,List.length_append,width,size,andSize,count,lg,k,index]
    ring
  have take : a.take (index f x w) = z := by rw [← len,split,List.take_left]
  refine ⟨⟨t ++ bits l false,?_⟩,?_,?_⟩
  · change a = a.take _ ++ _ ++ _
    rw [take]
    simpa only [List.append_assoc] using split
  · change run (a.take _) = _
    rw [take,show z = front l r ++ p from rfl,concat,reset hf hg,m]
    simp [mul,one]
  · rw [correct]
    simp [truth,hf,hg,EncounterWord.code]

/- The physical comparison uses the signed contrast at the cut,
normalized by the small rotation scale, not the norm of the matrix. -/
def signal (t : ℝ) (b : Bool) :=
  let q := axes t (entry b)
  1 + (q.1-q.2)/(t+1)

theorem gap {t : ℝ} (lo : 1 < t) (hi : t < 11/10) :
    9*(t+1)*(signal t false - signal t true) = 3-t ∧
    9/100 < signal t false - signal t true := by
  have pos : 0 < t+1 := by linarith
  have eq : 9*(t+1)*(signal t false - signal t true) = 3-t := by
    simp only [signal,axes,entry,Bool.false_eq_true,↓reduceIte]
    push_cast
    field_simp
    ring
  refine ⟨eq,?_⟩
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 9*(t+1))
  linarith

-- Scaling, integer rounding and the observer's own unit error
-- are separate. The score has the same orientation for both probes.
theorem decision (b : Bool) {t scale score y : ℝ} (lo : 1 < t) (hi : t < 11/10)
    (large : 1000 ≤ scale)
    (model : |score - scale*(signal t b - (signal t false + signal t true)/2)/2| ≤ scale/100)
    (obs : |y-score| ≤ 2) : (y < -1 ↔ b = true) ∧ (1 < y ↔ b = false) := by
  have sep := mul_lt_mul_of_pos_left (gap lo hi).2 (by linarith : 0 < scale)
  obtain ⟨a,c⟩ := abs_le.mp model
  obtain ⟨d,e⟩ := abs_le.mp obs
  cases b <;> simp only [Bool.false_eq_true,Bool.true_eq_false,iff_true,iff_false] <;>
    constructor <;> linarith

end ThreeBody.EncounterAddress

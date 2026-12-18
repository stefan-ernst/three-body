module
public import ThreeBody.BlockLineOps

/-! TB-70. Write compact words from expanded tables. A variable
table emits its entries without a count, a list retains the count. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary
open Wire Fast

def Emit {ι α : Type} {β : ι → Type} (w : Wire α) (v : ∀ i, Wire (β i))
    (f : ∀ i, β i → α) :=
  ∃ g, Fast w bit.list g ∧ ∀ i b, g (f i b) = (v i).put b

namespace Emit
variable {ι κ α γ : Type} {β η : ι → Type} {w : Wire α} {z : Wire γ}
  {v : ∀ i, Wire (β i)} {r : ∀ i, Wire (η i)}
  {f : ∀ i, β i → α} {g : ∀ i, η i → γ}

theorem raw {l : α → ℕ} (s : Scan w) (h : Fast w unary l) (e : ∀ x, l x = w.len x) :
    Fast w bit.list w.put := by
  refine (h.pair (identity w) s).recode ?_
  intro x; rw [bit_list,Trial.put_pair,e]; rfl

theorem header : Fast unary bit.list unary.put := raw Scan.unary succ (fun n => (unary_len n).symm)

theorem numeral : Fast nat bit.list nat.put := by
  have k := size.pair (succ.comp size) Scan.nat
  exact raw Scan.nat (Fast.add.comp k) fun x => (nat_len x).symm

theorem rational : Fast rat bit.list rat.put := by
  have z := (cons Scan.bit).comp
    (Signed.negative.pair (numeral.comp Signed.magnitude) Scan.int)
  exact ((joinList Scan.bit).comp ((z.comp Fraction.num).pair
    (numeral.comp Fraction.den) Scan.rat)).congr fun _ => rfl

theorem plain (h : Fast w bit.list w.put) :
    Emit (ι := ι) (β := fun _ => α) w (fun _ => w) (fun _ => id) := ⟨_,h,fun _ _ => rfl⟩

theorem pair (s : Scan w) (h : Emit w v f) (k : Emit z r g) :
    Emit (β := fun i => β i × η i) (w.pair z) (fun i => (v i).pair (r i))
      (fun i a => (f i a.1,g i a.2)) := by
  obtain ⟨_,a,b⟩ := h; obtain ⟨_,c,d⟩ := k
  refine ⟨_,(joinList Scan.bit).comp (a.parallel c s),?_⟩
  intro i p; simp only [b,d,Trial.put_pair]

theorem list [Inhabited α] (s : Scan w) (h : Emit w v f) :
    Emit (β := fun i => List (β i)) w.list (fun i => (v i).list)
      (fun i l => l.map (f i)) := by
  obtain ⟨_,a,b⟩ := h
  have body := (flatten Scan.bit).comp (mapList s Scan.bit.list a)
  refine ⟨_,(joinList Scan.bit).comp (((header.comp (length s)).pair body s.list)),?_⟩
  intro i l
  simp only [List.length_map,List.map_map,Function.comp_def,b,list_put,List.flatMap_def]

theorem tabEq {n : ℕ} (w : Wire α) (a : Fin n → α) :
    (List.ofFn (fun i => w.put (a i))).flatten = (w.table n).put a := by
  induction n with
  | zero => simp [Wire.table]
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons]
    exact congrArg (w.put (a 0) ++ ·) (ih (Fin.tail a))

theorem table [Inhabited α] (s : Scan w) (h : Emit w v f) (n : ι → ℕ) :
    Emit (β := fun i => Fin (n i) → β i) w.list (fun i => (v i).table (n i))
      (fun i a => List.ofFn fun j => f i (a j)) := by
  obtain ⟨_,a,b⟩ := h
  refine ⟨_,(flatten Scan.bit).comp (mapList s Scan.bit.list a),?_⟩
  intro i p
  simp only [List.map_ofFn,Function.comp_def,b,tabEq]

theorem fixed (s : Scan w) (h : Emit w v f) (n : ℕ) :
    Emit (β := fun i => Fin n → β i) (w.table n) (fun i => (v i).table n)
      (fun i a j => f i (a j)) := by
  induction n with
  | zero => exact ⟨_,const (s.table 0) bit.list [],fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨g,⟨a,p,t⟩,k⟩ := h.pair s ih
    exact ⟨fun x => g (x 0,Fin.tail x),⟨a,p,fun x => t (x 0,Fin.tail x)⟩,
      fun i x => k i (x 0,Fin.tail x)⟩

theorem indexed {n : ℕ} (s : Scan w) (h : Emit w v f) (e : κ ≃ Fin n) :
    Emit (β := fun i => κ → β i) (w.indexed e) (fun i => (v i).indexed e)
      (fun i a j => f i (a j)) := by
  obtain ⟨g,⟨a,p,t⟩,k⟩ := h.fixed s n
  exact ⟨fun x => g (x ∘ e.symm),⟨a,p,fun x => t (x ∘ e.symm)⟩,fun i x => k i (x ∘ e.symm)⟩

end Emit
end ThreeBody.BlockLearn.Binary

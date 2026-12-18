module
public import ThreeBody.BlockGather

/-! TB-70. Compile the shared dimensions of a dependent table into
explicit list headers. No access to an external shape description. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary
open Wire

def Reads {α : Type} {β : α → Type} {γ : Type}
    (w : Wire α) (u : ∀ a, Wire (β a)) (v : Wire γ) (f : ∀ a, β a → γ) :=
  Pass (fun p : Sigma β => w.put p.1 ++ (u p.1).put p.2)
    (fun p => v.put (f p.1 p.2))

namespace Reads
variable {α γ δ : Type} {β η : α → Type} {w : Wire α}
  {u : ∀ a, Wire (β a)} {v : Wire γ} {f : ∀ a, β a → γ}
  {r : ∀ a, Wire (η a)} {z : Wire δ} {g : ∀ a, η a → δ}

theorem useAt {ι : Type} (h : Reads w u v f) (a : ι → α) (b : ∀ i, β (a i)) :
    Pass (fun i => w.put (a i) ++ (u (a i)).put (b i)) (fun i => v.put (f (a i) (b i))) :=
  Pass.pull h (fun i => ⟨a i,b i⟩)

theorem plain (s : Scan w) (v : Wire γ) : Reads (β := fun _ => γ) w (fun _ => v)
    v (fun _ => id) :=
  Pass.ignore s (fun p : Sigma (fun _ : α => γ) => p.1) (fun p => v.put p.2)

theorem pair (s : Scan w) (t : Scan v) (h : Reads w u v f) (k : Reads w r z g) :
    Reads (β := fun a => β a × η a) w (fun a => (u a).pair (r a)) (v.pair z)
      (fun a p => (f a p.1,g a p.2)) := by
  let I := Σ a, β a × η a
  exact Pass.pair s t (h.useAt (fun p : I => p.1) (fun p => p.2.1))
    (k.useAt (fun p : I => p.1) (fun p => p.2.2))

theorem list [Inhabited γ] (s : Scan w) (t : Scan v) (h : Reads w u v f) :
    Reads (β := fun a => List (β a)) w (fun a => (u a).list) v.list
      (fun a l => l.map (f a)) := by
  let I := Σ a, List (β a)
  let items (p : I) := p.2.map (fun b => (⟨p.1,b⟩ : Sigma β))
  have same (p : I) (q : Sigma β) (e : q ∈ items p) : q.1 = p.1 := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp e; rfl
  have a := Pass.gather s t (h.useAt Sigma.fst Sigma.snd) (fun p : I => p.1) items same
  have b := (Pass.fast (Pass.swap s Scan.unary) (fun p : I => (p.1,p.2.length))).tail
    (fun p => p.2.flatMap (u p.1).put)
  refine (b.seq (a.congr ?_ ?_)).congr ?_ (fun _ => rfl)
  · intro p; simp only [items,List.length_map,List.flatMap_map,Trial.put_pair,
      Prod.swap,List.append_assoc]
  · intro p; simp only [items,List.map_map,Function.comp_def]
  · intro p; simp only [Trial.put_pair,List.append_assoc,list_put]

theorem table [Inhabited γ] (s : Scan w) (t : Scan v) (h : Reads w u v f)
    {n : α → ℕ} (count : Fast w unary n) :
    Reads (β := fun a => Fin (n a) → β a) w (fun a => (u a).table (n a)) v.list
      (fun a b => List.ofFn (fun i => f a (b i))) := by
  let I := Σ a, Fin (n a) → β a
  have a := (h.list s t).useAt (fun p : I => p.1) (fun p => List.ofFn p.2)
  have b := (Pass.fast ((Fast.identity w).pair count s) (fun p : I => p.1)).tail
    (fun p => ((u p.1).table (n p.1)).put p.2)
  have eq {m : ℕ} {θ : Type} (y : Wire θ) (l : Fin m → θ) :
      y.list.put (List.ofFn l) = unary.put m ++ (y.table m).put l := by
    rw [list_put,List.length_ofFn]
    congr 1
    induction m with
    | zero => simp [Wire.table]
    | succ m ih =>
      rw [List.ofFn_succ,List.flatMap_cons,ih,Wire.table]; rfl
  refine b.seq (a.congr ?_ ?_)
  · intro p; rw [eq,Trial.put_pair,List.append_assoc]
  · intro p; rw [List.map_ofFn]; rfl

theorem fixed (s : Scan w) (t : Scan v) (h : Reads w u v f) (n : ℕ) :
    Reads (β := fun a => Fin n → β a) w (fun a => (u a).table n) (v.table n)
      (fun a b i => f a (b i)) := by
  induction n with
  | zero =>
    exact Pass.ignore s (fun p : Σ a, Fin 0 → β a => p.1) (fun _ => [])
  | succ n ih =>
    let I := Σ a, Fin (n+1) → β a
    have a := (h.pair s t ih).useAt (fun p : I => p.1) (fun p => (p.2 0,Fin.tail p.2))
    exact a.congr (fun _ => rfl) (fun _ => rfl)

theorem indexed {θ : Type} {n : ℕ} (s : Scan w) (t : Scan v) (h : Reads w u v f)
    (e : θ ≃ Fin n) :
    Reads (β := fun a => θ → β a) w (fun a => (u a).indexed e) (v.indexed e)
      (fun a b i => f a (b i)) :=
  (h.fixed s t n).useAt (fun p : Σ a, θ → β a => p.1) (fun p => p.2 ∘ e.symm)

end Reads
end ThreeBody.BlockLearn.Binary

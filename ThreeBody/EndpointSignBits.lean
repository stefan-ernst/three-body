module

public import ThreeBody.EndpointLabelBits

/-! R20a §4. Count weak signs after compilation to the two-state
language. A stage retains the domain and all pairs of incident pieces.
The next domain has no copy of the preceding domain. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Storage
open BlockArc BlockCheck EndpointForms
open BlockLearn (Bits)

variable {ι : Type} {w D H K n h : ℕ}

abbrev Line (ι : Type) (w D H : ℕ) := Many w (Short (ι := ι) D H)

theorem line_mono {xs : List (MvPolynomial ι ℚ)} {v E : ℕ} (sz : Line ι w D H xs)
    (wide : w ≤ v) (deg : D ≤ E) (ht : H ≤ K) : Line ι v E K xs :=
  ⟨sz.1.trans wide,fun _ mem => (sz.2 _ mem).mono deg ht⟩

theorem append {xs ys : List (MvPolynomial ι ℚ)} {v : ℕ}
    (a : Line ι w D H xs) (b : Line ι v D H ys) : Line ι (w+v) D H (xs++ys) :=
  ⟨by rw [List.length_append]; exact Nat.add_le_add a.1 b.1,
    List.forall_mem_append.mpr ⟨a.2,b.2⟩⟩

theorem boxed {κ : Type} [Fintype κ] {r : ℚ} {f : κ → MvPolynomial ι ℚ}
    (hr : Bits h r) (hf : ∀ i, Short D K (f i)) :
    Line ι (Fintype.card κ * 2) D (h+K+1) (box r f) := by
  constructor
  · simp [box,List.length_flatMap,List.map_const',List.sum_replicate]
  · intro p hp
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hp
    simp at hi
    rcases hi with rfl | rfl
    · exact (Short.const hr).sub (hf i)
    · exact (Short.const hr).add (hf i)

def guardHeight (h : ℕ) := h+(0+h+1)+1

theorem tile {u : Tile} (sz : TileSize h u) :
    Line Physical 36 1 (guardHeight h) u.guard := by
  exact line_mono (boxed sz.radius (fun i => (Short.var i).sub (Short.const (sz.center i))))
    (by simp [Physical,Body]) le_rfl le_rfl

theorem singleton {x : Answer} (sz : ∀ i, Bits h (x i)) :
    Many 1 (Line Physical 36 1 (guardHeight h)) (seed x) := by
  let u : Tile := ⟨x,0,le_rfl⟩
  exact ⟨le_rfl,fun _ mem => (List.mem_singleton.mp mem).symm ▸
    tile (u := u) ⟨sz,Bits.zero _⟩⟩

theorem left {xs : Row} (a : Line Physical w D H xs) : Line Vars w D H (leftRow xs) := by
  refine ⟨by simpa [leftRow] using a.1,?_⟩
  intro p hp
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
  exact (a.2 v hv).renameTo (fun _ _ eq => Sum.inl.inj (Sum.inl.inj eq))

theorem mask {xs : Mask} (a : Many n (Line Physical w D H) xs) :
    FormSize n w D H (maskForm xs) := by
  refine ⟨by simpa [maskForm] using a.1,?_⟩
  intro p hp
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
  exact left (a.2 v hv)

structure PieceSize (D H K : ℕ) (p : Piece) : Prop where
  patch : Line Physical 36 D H p.patch
  center : ∀ i, Short D K (p.center i)

theorem band_size {r : ℚ} {p : Piece} (hr : Bits h r) (one : 1 ≤ D)
    (sz : PieceSize D H K p) (room : h+(0+K+1)+1 ≤ H) : Line Vars 36 D H (band r p) := by
  have diff (i : Physical) :=
    ((Short.var (Sum.inr (Sum.inl i) : Vars)).mono one le_rfl).sub
      ((sz.center i).renameTo (f := leftVar) (fun _ _ eq => Sum.inl.inj (Sum.inl.inj eq)))
  exact line_mono (boxed hr diff) (by simp [Physical,Body]) le_rfl room

theorem relation_size {xs : Mask} {ps : List Piece} {r : ℚ}
    (domains : Many n (Line Physical w D H) xs) (pieces : Many n (PieceSize D H K) ps)
    (hr : Bits h r) (one : 1 ≤ D) (room : h+(0+K+1)+1 ≤ H) :
    FormSize (n*n) (w+36+36) D H (relation xs ps r) := by
  constructor
  · simp only [relation,List.length_flatMap,List.length_map,List.map_const',
      List.sum_replicate,smul_eq_mul]
    exact Nat.mul_le_mul domains.1 pieces.1
  · intro row mem
    obtain ⟨a,ha,rest⟩ := List.mem_flatMap.mp mem
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp rest
    have sz := pieces.2 p hp
    exact append (append (left (domains.2 a ha)) (left sz.patch)) (band_size hr one sz room)

theorem readout_size {ps : List Piece} {x : Answer}
    (pieces : Many n (PieceSize D H K) ps) (input : ∀ i, Bits h (x i)) (i) :
    Bits (Short.evalCost 18 D K h) (readout ps x i) := by
  unfold EndpointForms.readout
  cases hp : ps.find? (incident x) with
  | none => exact Bits.zero _
  | some p =>
    simpa only [show Fintype.card Physical = 18 by simp [Physical,Body]] using!
      ((pieces.2 p (List.mem_of_find?_eq_some hp)).center i).evaluate input

end ThreeBody.EndpointDiscovery.Storage

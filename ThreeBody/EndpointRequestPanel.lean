module

public import ThreeBody.EndpointRequest

/-! TB-108. Bound all requests from one patch, including rejected
children. Recover the dual height from the exact table after each
prefix of the exchange loop; no correctness assumption on the prefix. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Request
open BlockArc BlockCheck EndpointForms Storage BlockLearn.Binary
open BlockLearn (Bits)

variable {b h L cap : ℕ} {u : Tile} {V : Source} {m : Monomials b} {solve : Solver}

def childHeight (h L : ℕ) := h+L+L*(h+L+2)

private structure Subbox (h L k : ℕ) (u : Tile) : Prop where
  radius : Bits (h+k) u.radius
  center : ∀ i, Bits (h+k*(h+L+2)) (u.center i)

private theorem smaller {k : ℕ} (a : Subbox h L k u) (hk : k ≤ L) (side) :
    Subbox h L (k+1) (u.child side) := by
  have half : Bits (h+k+1) (u.radius/2) := a.radius.div (by simpa using Bits.two 1)
  refine ⟨half.mono (by omega),fun i => ?_⟩
  have shift : Bits (h+k+1) (if side i then u.radius/2 else -(u.radius/2)) := by
    split
    · exact half
    · exact half.neg
  exact ((a.center i).add shift).mono (by rw [Nat.succ_mul]; omega)

private theorem sub_size {k : ℕ} (a : Subbox h L k u) (hk : k ≤ L) :
    TileSize (childHeight h L) u := by
  have le := Nat.mul_le_mul_right (h+L+2) hk
  exact ⟨fun i => (a.center i).mono (by unfold childHeight; omega),
    a.radius.mono (by unfold childHeight; omega)⟩

theorem bisect_eq {p q : Tile → Bool} (agree : ∀ v, TileSize (childHeight h L) v → p v = q v)
    (sz : TileSize h u) {n : ℕ} (le : n ≤ L) : Tile.bisect p n u = Tile.bisect q n u := by
  suffices go : ∀ k v, Subbox h L k v → k+n ≤ L → Tile.bisect p n v = Tile.bisect q n v from
    go 0 u ⟨sz.radius,by simpa using sz.center⟩ (by omega)
  clear le
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro k v sub room
    have child (w) (mem : w ∈ v.children) : Subbox h L (k+1) w := by
      obtain ⟨side,_,rfl⟩ := List.mem_map.mp mem
      exact smaller sub (by omega) side
    have eq : v.children.find? p = v.children.find? q :=
      List.find?_congr fun w mem => agree w (sub_size (child w mem) (by omega))
    rw [Tile.bisect,Tile.bisect,eq]
    cases e : v.children.find? q with
    | none => exact ih k v sub (by omega)
    | some w => exact ih (k+1) w (child w (List.mem_of_find?_eq_some e)) (by omega)

def panel (b a s h d : ℕ) :=
  listCost 36 (polyCost 1 (guardHeight (childHeight h (Features.levels b a s h d)))) +
  listCost (b+1) (polyCost d (2+weightHeight b a s h d))

def Fits (cap : ℕ) (V : Source) (b a s h d : ℕ) :=
  originWire.len (origin V) + panel b a s h d ≤ cap

variable {s a : ℕ}

private theorem ask (ok : Accurate solve cap) (room : Fits cap V b a s h m.D)
    {w} (line : Line Vars (b+1) m.D (2+weightHeight b a s h m.D) (strict w))
    (v : Tile) (sz : TileSize (childHeight h (Features.levels b a s h m.D)) v) :
    limited cap solve V w v = truth V w v := by
  apply agrees ok
  rw [wire,Wire.pair_len,Wire.pair_len]
  exact (Nat.add_le_add (le_refl _) (Nat.add_le_add
    ((left (tile sz)).len polyWire fun _ sign => poly_len sign)
    (line.len polyWire fun _ sign => poly_len sign))).trans room

theorem empty_eq (ok : Accurate solve cap) (room : Fits cap V b a s h m.D) (sz : TileSize h u) :
    limited cap solve V none u = truth V none u := by
  have four : Bits 2 4 := by simpa using (Bits.nat (h := 2) (j := 4) (by decide))
  apply ask (m := m) ok room
  · refine ⟨by simp [strict],fun p mem => ?_⟩
    rw [List.mem_singleton.mp mem]
    exact Short.const (four.mono (Nat.le_add_right ..))
  · exact sub_size (k := 0) ⟨sz.radius,by simpa using sz.center⟩ (Nat.zero_le _)

private theorem last_step (p : Patch b) (n : ℕ) (t : Samples b) :
    p.loop (n+1) t = p.loop 1 (p.loop n t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [Patch.loop,Patch.loop.eq_2 p t n]
    cases e : p.select t with
    | none => simp [Patch.loop,e]
    | some z =>
      simp only
      cases v : BlockLearn.pick (t.solve (p.row z)) with
      | none => simp [Patch.loop,e,v]
      | some i => exact ih _

theorem result_eq (ok : Accurate solve cap) (room : Fits cap V b a s h m.D)
    (sz : TileSize h u) (size : Bits h m.K) (box : ∀ x, u.contains x → ‖x‖ ≤ (m.K:ℝ)) :
    (m.features.patch (limited cap solve) V u s a).result =
      (m.features.patch truth V u s a).result := by
  let p := m.features.patch (limited cap solve) V u s a
  let q := m.features.patch truth V u s a
  suffices go : ∀ k, p.loop k p.startTable = q.loop k q.startTable from go _
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [last_step,last_step q,ih]
    let t := q.loop k q.startTable
    obtain ⟨valid,_,dual⟩ := table sz size box truth V s a k
    have line : Line Vars (b+1) m.D (2+weightHeight b a s h m.D)
        (strict (m.features.violations t)) := by
      apply Storage.left
      refine ⟨by simp,?_⟩
      intro f mem
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
      have bound : Short m.D (weightHeight b a s h m.D) (m.features.weights t i) :=
        Short.sum fun j => (feature size j).scale (dual j i)
      exact bound.mono le_rfl (Nat.le_add_left ..)
    have agree := ask (m := m) ok room line
    have big : m.features.J ≤ 2^m.D := by
      change (m.D:ℚ) ≤ _
      exact_mod_cast (Nat.lt_two_pow_self (n := m.D)).le
    have depth := Features.depth_bound ((le_abs_self _).trans sz.radius.mag) big s valid
    change m.features.depth u t s ≤ _ at depth
    have sel : p.select t = q.select t := by
      change m.features.select (limited cap solve) V u s t = m.features.select truth V u s t
      simp only [Features.select,bisect_eq agree sz depth,
        agree u (sub_size (k := 0) ⟨sz.radius,by simpa using sz.center⟩ (Nat.zero_le _))]
    change p.loop 1 t = q.loop 1 t
    rw [Patch.loop,Patch.loop.eq_2 q t 0,sel]
    rfl

end ThreeBody.EndpointDiscovery.Request

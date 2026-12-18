module
public import ThreeBody.BlockStart
public import Std.Data.HashMap.Lemmas
import Mathlib.Tactic.Ring

/-! TB-85. Early collection at address depth zero. Keep zero entries:
the verifier charges the syntactic support, not the polynomial support. -/
@[expose] public section
namespace ThreeBody.BlockCheck.Collect
open BlockTrain BlockArc BlockColumns

-- Most products are in the two time variables alone.
abbrev Errors := {x : Coord → ℕ // x ≠ 0}
abbrev Key := ℕ × ℕ × Option Errors
abbrev Terms := List (Key × ℚ)

instance : DecidableEq Errors := fun a b =>
  if h : a.val = b.val then isTrue (Subtype.ext h)
  else isFalse (fun e => h (congrArg Subtype.val e))

instance : Hashable Errors where
  hash x := Id.run do
    let mut h := 0
    for i in List.finRange 3 do
      h := mixHash h (hash (x.val (.inr i)))
      for j in List.finRange 3 do
        h := mixHash h (hash (x.val (.inl (.inl (i,j)))))
        h := mixHash h (hash (x.val (.inl (.inr (i,j)))))
    return h

def pack (e : Power) : Key :=
  (e.1,e.2.1,if h : e.2.2 = 0 then none else some ⟨_,h⟩)
def unpack (k : Key) : Power :=
  (k.1,k.2.1,k.2.2.elim 0 Subtype.val)

@[simp] theorem unpack_pack (e : Power) : unpack (pack e) = e := by
  rcases e with ⟨i,j,x⟩
  by_cases h : x = 0 <;> simp [pack,unpack,h]

@[simp] theorem pack_unpack (k : Key) : pack (unpack k) = k := by
  rcases k with ⟨i,j,_|⟨x,h⟩⟩
  · simp [pack,unpack]
  · simp [pack,unpack,h]

def plus (k l : Key) : Key :=
  match k.2.2,l.2.2 with
  | none,x | x,none => (k.1+l.1,k.2.1+l.2.1,x)
  | some x,some y => pack (k.1+l.1,k.2.1+l.2.1,x.val+y.val)

theorem plus_pack (e f : Power) : plus (pack e) (pack f) = pack (e+f) := by
  have h (k l : Key) : plus k l = pack (unpack k + unpack l) := by
    rcases k with ⟨a,b,_|⟨x,hx⟩⟩ <;> rcases l with ⟨c,d,_|⟨y,hy⟩⟩
    · rfl
    · simp [plus,pack,unpack,hy]
    · simp [plus,pack,unpack,hx]
    · rfl
  rw [h,unpack_pack,unpack_pack]

abbrev Table := Std.HashMap Key ℚ
def put (m : Table) (t : Key × ℚ) : Table :=
  m.insert t.1 (m[t.1]?.getD 0 + t.2)
def collect (p : Terms) : Terms := (p.foldl put ∅).toList
def score (p : Terms) (f : Key → ℚ) := (p.map fun t => t.2 * f t.1).sum
def support (p : Terms) := (p.map Prod.fst).toFinset

structure Same (p q : Terms) : Prop where
  keys : support p = support q
  sum : ∀ f, score p f = score q f

variable {p q s t : Terms}

theorem Same.refl (p : Terms) : Same p p := ⟨rfl,fun _ => rfl⟩
theorem Same.trans (a : Same p q) (b : Same q s) : Same p s :=
  ⟨a.keys.trans b.keys,fun f => (a.sum f).trans (b.sum f)⟩

@[simp] theorem score_append (p q : Terms) (f : Key → ℚ) :
    score (p ++ q) f = score p f + score q f := by simp [score]
@[simp] theorem support_append (p q : Terms) :
    support (p ++ q) = support p ∪ support q := by simp [support]

theorem Same.append (a : Same p q) (b : Same s t) : Same (p ++ s) (q ++ t) :=
  ⟨by rw [support_append,support_append,a.keys,b.keys],
    fun f => by rw [score_append,score_append,a.sum,b.sum]⟩

theorem distinct (m : Table) : (m.toList.map Prod.fst).Nodup := by
  rw [Std.HashMap.map_fst_toList_eq_keys]; exact Std.HashMap.nodup_keys

theorem single_score (p : Terms) (k : Key) (v : ℚ)
    (nd : (p.map Prod.fst).Nodup) (hv : (k,v) ∈ p) (f : Key → ℚ) :
    score p f = v * f k + score (p.filter (fun t => !(k == t.1))) f := by
  induction p with
  | nil => simp at hv
  | cons a p ih =>
    simp only [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp hv with rfl|h
    · have eq : p.filter (fun t => !(k == t.1)) = p := by
        apply List.filter_eq_self.mpr
        intro t ht
        have ne : k ≠ t.1 := fun e => nd.1 (List.mem_map.mpr ⟨t,ht,e.symm⟩)
        simp [ne]
      simp [score,eq]
    · have ne : k ≠ a.1 := fun e => nd.1 (List.mem_map.mpr ⟨(k,v),h,e⟩)
      have H := ih nd.2 h
      simp only [score] at H
      simp [score,ne,H,add_left_comm]

theorem put_same (m : Table) (x : Key × ℚ) :
    Same (put m x).toList (m.toList ++ [x]) := by
  rcases x with ⟨k,v⟩
  constructor
  · ext l
    simp [support,put,Std.HashMap.map_fst_toList_eq_keys,Std.HashMap.mem_insert]
    rw [eq_comm (a := k)]
  · intro f
    unfold put
    rw [score_append]
    simp only [score,List.map_singleton,List.sum_singleton]
    rw [(Std.HashMap.toList_insert_perm.map _).sum_eq]
    change (m[k]?.getD 0 + v) * f k +
      score (m.toList.filter (fun a => !(k == a.1))) f = score m.toList f + v * f k
    cases h : m[k]? with
    | none =>
      have eq : m.toList.filter (fun a => !(k == a.1)) = m.toList := by
        apply List.filter_eq_self.mpr
        rintro ⟨l,z⟩ hl
        have ne : k ≠ l := by
          rintro rfl
          rw [Std.HashMap.mem_toList_iff_getElem?_eq_some,h] at hl
          contradiction
        simp [ne]
      simp [eq,add_comm]
    | some z =>
      rw [single_score m.toList k z (distinct m)
        (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h) f]
      simp only [Option.getD_some]
      ring

theorem fold_same (p : Terms) (m : Table) :
    Same (p.foldl put m).toList (m.toList ++ p) := by
  induction p generalizing m with
  | nil => simp [Same.refl]
  | cons x p ih =>
    rw [List.foldl_cons]
    apply (ih _).trans
    simpa using (put_same m x).append (Same.refl p)

theorem collected (p : Terms) : Same (collect p) p := by
  simpa [collect] using fold_same p ∅

def product (x y : Key × ℚ) : Key × ℚ :=
  (plus x.1 y.1, if x.2 = 0 ∨ y.2 = 0 then 0 else x.2*y.2)

theorem product_eq (x y : Key × ℚ) :
    product x y = (plus x.1 y.1,x.2*y.2) := by
  unfold product; split
  · next h => rcases h with h|h <;> simp [h]
  · rfl

def cross (p q : Terms) := p.flatMap fun x => q.map (product x)
def mul (p q : Terms) : Terms :=
  (p.foldl (fun m x => q.foldl (fun a y => put a (product x y)) m) (∅ : Table)).toList

theorem mul_eq (p q : Terms) : mul p q = collect (cross p q) := by
  simp only [collect,cross,List.foldl_flatMap,List.foldl_map,mul]

theorem support_cross (p q : Terms) (k : Key) :
    k ∈ support (cross p q) ↔ ∃ x ∈ support p, ∃ y ∈ support q, plus x y = k := by
  simp only [support,cross,List.mem_toFinset,List.mem_map,List.mem_flatMap,product_eq]
  constructor
  · rintro ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩

theorem score_cross (p q : Terms) (f : Key → ℚ) :
    score (cross p q) f = score p (fun x => score q (fun y => f (plus x y))) := by
  induction p with
  | nil => simp [cross,score]
  | cons x p ih =>
    rw [cross,List.flatMap_cons,← cross,score_append,ih]
    simp [score,Function.comp_def,product_eq,mul_assoc,List.sum_map_mul_left]

theorem Same.cross (a : Same p q) (b : Same s t) :
    Same (Collect.cross p s) (Collect.cross q t) := by
  constructor
  · ext; simp only [support_cross,a.keys,b.keys]
  · intro f
    simp only [score_cross,a.sum,b.sum]

def raw (p : Poly 0) : Terms := p.map fun a => (pack a.1,a.2.read (word 0 0 0 0))

theorem raw_mul (p q : Poly 0) : raw (Poly.mul p q) = cross (raw p) (raw q) := by
  simp [raw,Poly.mul,cross,List.map_flatMap,List.flatMap_map,Function.comp_def,
    product_eq,plus_pack]

theorem raw_keys (p : Poly 0) : support (raw p) = (Poly.keys p).image pack := by
  ext k
  simp [support,raw,Poly.keys]

theorem pack_inj : Function.Injective pack :=
  Function.LeftInverse.injective unpack_pack

theorem raw_score (p : Poly 0) (e : Power) :
    score (raw p) (fun k => if pack e = k then 1 else 0) =
      (Poly.coeff e p).read (word 0 0 0 0) := by
  induction p with
  | nil => simp [score,raw,Poly.coeff]
  | cons a p ih =>
    simp only [score] at ih
    rw [raw,List.map_cons,← raw,score,List.map_cons,List.sum_cons,ih,Poly.coeff]
    by_cases h : e = a.1 <;> simp [pack_inj.eq_iff,h]

theorem lookup (p : Terms) (nd : (p.map Prod.fst).Nodup) {k : Key} {v : ℚ}
    (h : (k,v) ∈ p) :
    score p (fun l => if k = l then 1 else 0) = v := by
  rw [single_score p k v nd h]
  have z : ∀ x ∈ p.filter (fun a => !(k == a.1)), k ≠ x.1 := by simp
  rw [score,List.sum_eq_zero]
  · simp
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    simp [z t ht]

def inspect (p : Terms) (b : ℚ) : Bool :=
  let data := collect p
  let n : ℚ := data.length
  decide (0 ≤ b) && data.all (fun a => decide (n * |a.2| ≤ b))

set_option maxHeartbeats 800000 in
theorem same_test {p : Terms} {q : Poly 0} (h : Same p (raw q)) (b : ℚ) :
    inspect p b = true ↔ Poly.test order q b = true := by
  have hh := (collected p).trans h
  have nd : ((collect p).map Prod.fst).Nodup := distinct _
  have size : (collect p).length = (Poly.keys q).card := by
    have r := congrArg Finset.card (hh.keys.trans (raw_keys q))
    simpa [support,List.toFinset_card_of_nodup nd,Finset.card_image_of_injective _ pack_inj]
      using r
  have each (e : Power) (v : ℚ) (hv : (pack e,v) ∈ collect p) :
      v = (Poly.coeff e q).read (word 0 0 0 0) := by
    rw [← lookup _ nd hv,hh.sum,raw_score]
  have mem (e : Power) : (∃ v, (pack e,v) ∈ collect p) ↔ e ∈ Poly.keys q := by
    have r : pack e ∈ support (collect p) ↔ e ∈ Poly.keys q := by
      rw [hh.keys,raw_keys,Finset.mem_image]
      simp [pack_inj.eq_iff]
    simpa [support] using r
  have energy (a : Net 0) :
      (order.times a).energy = (a.read (word 0 0 0 0))^2 := by
    rw [Net.energy_eq,Fintype.sum_unique,Net.read_times,order,read_empty,
      ite_eq_left rfl,one_mul]
    exact congrArg (fun w => a.read w ^ 2) (Subsingleton.elim _ _)
  simp only [inspect,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,size,
    Poly.test,energy]
  refine and_congr_right fun hb => ?_
  have eq (z : ℚ) : ((Poly.keys q).card : ℚ)^2 * z^2 ≤ b^2 ↔
      ((Poly.keys q).card : ℚ) * |z| ≤ b := by
    rw [← mul_pow,← sq_abs,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),
      sq_le_sq₀ (by positivity) hb]
  simp only [eq]
  constructor
  · intro ok e he
    obtain ⟨v,hv⟩ := (mem e).mpr he
    rw [← each e v hv]
    exact ok (pack e,v) hv
  · rintro ok ⟨k,v⟩ hv
    rw [← pack_unpack k] at hv ⊢
    let e := unpack k
    rw [show (pack e,v).2 = v from rfl,each e v hv]
    exact ok e ((mem e).mp ⟨v,hv⟩)

end ThreeBody.BlockCheck.Collect

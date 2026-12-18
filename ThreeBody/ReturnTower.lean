module

public import ThreeBody.ReturnString

/-! TB-58. Ordered products in two adjacent copies of a return.
The lists are in multiplication order, so the last time comes first. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnTower
open List

variable {R : Type*} [NormedRing R] [NormOneClass R]

def Runs (M : ℝ) (l : List R) : Prop :=
  ∀ u, u <:+: l → ‖u.prod‖ ≤ M

structure Child (B : ℝ) (l : List R) : Prop where
  inside : Runs (B^2) l
  front : ∀ u, u <+: l → ‖u.prod‖ ≤ B
  back : ∀ u, u <:+ l → ‖u.prod‖ ≤ B

variable {B C : ℝ} {l : List (List R)}

omit [NormOneClass R] in
private theorem front_cut (parts : ∀ a ∈ l, Child B a) (one : ‖(1:R)‖ ≤ B)
    {u : List R} (h : u <+: l.flatten) :
    ∃ (m : List (List R)) (z : List R), m <+: l ∧ u = m.flatten ++ z ∧ ‖z.prod‖ ≤ B := by
  induction l generalizing u with
  | nil =>
    have e := prefix_nil.mp h
    exact ⟨[],[],prefix_refl _,e,one⟩
  | cons a l ih =>
    obtain ⟨v,hv⟩ := h
    rw [flatten_cons] at hv
    rcases append_eq_append_iff.mp hv with ⟨w,ha,_⟩ | ⟨w,rfl,hw⟩
    · exact ⟨[],u,nil_prefix,rfl,(parts a (by simp)).front _ ⟨w,ha.symm⟩⟩
    · obtain ⟨m,z,hm,rfl,hz⟩ := ih (fun x hx => parts x (by simp [hx])) ⟨v,hw.symm⟩
      exact ⟨a::m,z,cons_prefix_cons.mpr ⟨rfl,hm⟩,by simp,hz⟩

omit [NormOneClass R] in
private theorem back_cut (parts : ∀ a ∈ l, Child B a) (one : ‖(1:R)‖ ≤ B)
    {u : List R} (h : u <:+ l.flatten) :
    ∃ (m : List (List R)) (z : List R), m <:+ l ∧ u = z ++ m.flatten ∧ ‖z.prod‖ ≤ B := by
  induction l generalizing u with
  | nil =>
    have e := suffix_nil.mp h
    exact ⟨[],[],suffix_refl _,e,one⟩
  | cons a l ih =>
    obtain ⟨v,hv⟩ := h
    rw [flatten_cons] at hv
    rcases append_eq_append_iff.mp hv with ⟨w,ha,rfl⟩ | ⟨w,_,hw⟩
    · exact ⟨l,w,suffix_cons a l,rfl,(parts a (by simp)).back _ ⟨v,ha.symm⟩⟩
    · obtain ⟨m,z,hm,rfl,hz⟩ := ih (fun x hx => parts x (by simp [hx])) ⟨w,hw.symm⟩
      exact ⟨m,z,hm.trans (suffix_cons _ _),rfl,hz⟩

/-- A segment either stays in one child or pays for two partial
children and one contiguous interval of whole children. The test
never needs a longer interval of children than the segment itself. -/
theorem cut (hb : 1 ≤ B) (hc : 1 ≤ C) (parts : ∀ a ∈ l, Child B a)
    {u : List R} (h : u <:+: l.flatten)
    (test : ∀ m, m <:+: l → m.flatten.length ≤ u.length → ‖m.flatten.prod‖ ≤ C) :
    ‖u.prod‖ ≤ B^2*C := by
  have one : ‖(1:R)‖ ≤ B := by simpa
  induction l with
  | nil =>
    have e := infix_nil.mp h
    rw [e,prod_nil,norm_one]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb) hc
  | cons a l ih =>
    have tail : ∀ x ∈ l, Child B x := fun x hx => parts x (by simp [hx])
    have sub := (suffix_cons a l).isInfix
    rw [flatten_cons] at h
    rcases infix_append_iff.mp h with hu | hu | ⟨x,y,rfl,hx,hy⟩
    · exact ((parts a (by simp)).inside _ hu).trans
        (le_mul_of_one_le_right (sq_nonneg _) hc)
    · exact ih tail hu (fun m hm => test m (hm.trans sub))
    · obtain ⟨m,z,hm,rfl,hz⟩ := front_cut tail one hy
      have mid := test m (hm.isInfix.trans sub) (by simp; omega)
      rw [← append_assoc,prod_append,prod_append]
      exact (ReturnString.join ((parts a (by simp)).back _ hx) mid hz).1

/-- Only one endpoint can be partial at a boundary. -/
theorem assemble (hb : 1 ≤ B) (hc : 1 ≤ C) (parts : ∀ a ∈ l, Child B a)
    (test : ∀ m, m <:+: l → ‖m.flatten.prod‖ ≤ C) :
    Child (C*B) l.flatten := by
  have one : ‖(1:R)‖ ≤ B := by simpa
  constructor
  · intro u hu
    refine (cut hb hc parts hu (fun m hm _ => test m hm)).trans ?_
    rw [mul_pow, mul_comm (C^2)]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  · intro u hu
    obtain ⟨m,z,hm,rfl,hz⟩ := front_cut parts one hu
    rw [prod_append]
    exact (norm_mul_le ..).trans (mul_le_mul (test m hm.isInfix) hz (norm_nonneg _)
      (zero_le_one.trans hc))
  · intro u hu
    obtain ⟨m,z,hm,rfl,hz⟩ := back_cut parts one hu
    rw [prod_append,mul_comm C]
    exact (norm_mul_le ..).trans (mul_le_mul hz (test m hm.isInfix) (norm_nonneg _)
      (zero_le_one.trans hb))

section Words
variable {E : Type*} (A : ℝ → E) (β : ℝ)

def word (x : ℝ) (n : ℕ) : List E :=
  (range n).reverse.map (fun k : ℕ => A (x+k*β))

def tiles (x : ℝ) : List ℕ → List (List E)
  | [] => []
  | a::t => word A β (x+t.sum*β) a :: tiles x t

@[simp] theorem length_word (x : ℝ) (n : ℕ) : (word A β x n).length = n := by
  simp [word]

theorem word_add (x : ℝ) (m n : ℕ) :
    word A β x (m+n) = word A β (x+m*β) n ++ word A β x m := by
  simp only [word,range_add,reverse_append,← map_reverse,map_append,map_map]
  congr 2
  funext k
  simp [add_mul,add_assoc]

theorem periodic (h : Function.Periodic A 1) (x : ℝ) (n : ℕ) (z : ℤ) :
    word A β (x-z) n = word A β x n := by
  unfold word
  apply map_congr_left
  intro k _
  rw [sub_add_eq_add_sub]
  simpa using h.sub_zsmul_eq (x := x+k*β) z

theorem word_inside (x : ℝ) {n m k : ℕ} (h : k+n ≤ m) :
    word A β (x+k*β) n <:+: word A β x m := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [word_add,word_add A β x k n]
  exact infix_append_left.trans infix_append_right

@[simp] theorem flatten_tiles (x : ℝ) (a : List ℕ) :
    (tiles A β x a).flatten = word A β x a.sum := by
  induction a with
  | nil => simp [tiles,word]
  | cons n a ih =>
    rw [tiles,flatten_cons,ih,sum_cons,add_comm n,word_add]

theorem tiles_append (x : ℝ) (a b : List ℕ) :
    tiles A β x (a++b) = tiles A β (x+b.sum*β) a ++ tiles A β x b := by
  induction a with
  | nil => simp [tiles]
  | cons n a ih =>
    rw [cons_append,tiles,ih,tiles,cons_append,sum_append,Nat.cast_add]
    rw [show x+(↑a.sum+↑b.sum)*β = x+b.sum*β+a.sum*β by ring]

@[simp] theorem lengths (x : ℝ) (a : List ℕ) :
    (tiles A β x a).map length = a := by
  induction a <;> simp_all [tiles]

@[simp] theorem count (x : ℝ) (a : List ℕ) : (tiles A β x a).length = a.length := by
  simpa only [length_map] using congrArg length (lengths A β x a)

theorem segment (x : ℝ) {a : List ℕ} {m : List (List E)} (h : m <:+: tiles A β x a) :
    ∃ b c d : List ℕ, a = b ++ c ++ d ∧ m = tiles A β (x+d.sum*β) c := by
  obtain ⟨u,v,eq⟩ := h
  have t := congrArg (map length) eq
  rw [lengths,map_append,map_append] at t
  refine ⟨_,_,_,t.symm,?_⟩
  rw [← t,tiles_append,tiles_append] at eq
  exact append_inj_right (append_inj_left eq (by simp)) (by simp)

/-- Every interval of length at most q occurs in the double tower.
The base is close to zero even if the next digit is arbitrarily large. -/
theorem covered (per : Function.Periodic A 1) (q : ℕ) (p r s : ℤ)
    (hq : 0 < q) (bez : p*r - q*s = 1) (drift : |(q:ℝ)*β-p| ≤ 1/q)
    (y : ℝ) {n : ℕ} (hn : n ≤ q) :
    ∃ x : ℝ, |x| ≤ 2/(q:ℝ) ∧ word A β y n <:+: word A β x (q+q) := by
  obtain ⟨k,z,hk,hkq,hx⟩ := ReturnString.cover p q r s (by omega) bez β y (by simpa using drift)
  refine ⟨y-k*β-z,by simpa using hx,?_⟩
  have h := word_inside A β (y-k*β-z) (n := n) (k := k.toNat) (m := q+q) (by omega)
  have cast : (k.toNat : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk
  rw [show y-k*β-z+k.toNat*β = y-z by rw [cast]; ring,
    periodic A β per] at h
  exact h

end Words

variable {A : ℝ → R} {β : ℝ} {q : ℕ} {S F ε : ℝ} {nodes : Finset ℝ}

/-- A sampling estimate for translated words. The budget W is
universally quantified, not supplied as a stability promise. -/
def Sampling (A : ℝ → R) (β : ℝ) (q : ℕ) (nodes : Finset ℝ) (r S F ε : ℝ) : Prop :=
  ∀ (n : ℕ), n ≤ q → ∀ (y W : ℝ), 1 ≤ W →
    (∀ x, ‖(word A β (x+y) n).prod‖ ≤ W) →
    (∀ x ∈ nodes, ‖(word A β (x+y) n).prod‖ ≤ S) →
    ∀ x, |x| ≤ r → ‖(word A β (x+y) n).prod‖ ≤ F + ε*W

omit [NormOneClass R] in
private theorem sampled {r W x : ℝ} {a : List ℕ} (hx : |x| ≤ r)
    (sample : Sampling A β q nodes r S F ε)
    (checks : ∀ t ∈ nodes, Runs S ((tiles A β t a).map prod))
    (hw : 1 ≤ W)
    (global : ∀ y n, n ≤ q → ‖(word A β y n).prod‖ ≤ W)
    {m : List (List R)} (hm : m <:+: tiles A β x a) (hn : m.flatten.length ≤ q) :
    ‖m.flatten.prod‖ ≤ F + ε*W := by
  obtain ⟨b,c,d,rfl,rfl⟩ := segment A β x hm
  rw [flatten_tiles,length_word] at hn
  rw [flatten_tiles]
  refine sample c.sum hn (d.sum*β) W hw (fun y => global _ _ hn) (fun t ht => ?_) x hx
  have sub : tiles A β (t+d.sum*β) c <:+: tiles A β t (b++c++d) := by
    rw [tiles_append,tiles_append]
    exact infix_append_right.trans infix_append_left
  rw [← flatten_tiles A β (t+d.sum*β) c,prod_flatten]
  exact checks t ht _ (sub.map prod)

private theorem finite_bound {J : ℝ} (hj : 1 ≤ J) (ha : ∀ x, ‖A x‖ ≤ J)
    (x : ℝ) (n : ℕ) : ‖(word A β x n).prod‖ ≤ J^n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [word_add A β x n 1,prod_append,pow_succ']
    exact (norm_mul_le ..).trans (mul_le_mul (by simpa [word] using ha (x+n*β))
      ih (norm_nonneg _) (zero_le_one.trans hj))

/-- One level of the double tower. Only the complete children at
the nodes are tested. The conclusion controls *all* phases, even
for a digit of unbounded size. The edge loss is linear in B. -/
theorem level (per : Function.Periodic A 1) {J r : ℝ} (hj : 1 ≤ J) (ha : ∀ x, ‖A x‖ ≤ J)
    (a : List ℕ) (len : a.sum = q) (hq : 0 < q) (p u v : ℤ) (bez : p*u - q*v = 1)
    (drift : |(q:ℝ)*β-p| ≤ 1/q) (radius : 2/(q:ℝ) ≤ r)
    (hb : 1 ≤ B) (hf : 1 ≤ F) (he : 0 ≤ ε) (small : 2*B^2*ε ≤ 1)
    (parts : ∀ x, |x| ≤ r → ∀ y ∈ tiles A β x (a++a), Child B y)
    (sample : Sampling A β q nodes r S F ε)
    (checks : ∀ t ∈ nodes, Runs S ((tiles A β t (a++a)).map prod)) :
    (∀ y n, n ≤ q → ‖(word A β y n).prod‖ ≤ 2*B^2*F) ∧
    ∀ x, |x| ≤ r → Child (2*F*B) (word A β x q) := by
  let vals := {w : ℝ | ∃ y n, n ≤ q ∧ w = ‖(word A β y n).prod‖}
  let W := sSup vals
  have bounded : BddAbove vals := by
    refine ⟨J^q,?_⟩
    rintro _ ⟨y,n,hn,rfl⟩
    exact (finite_bound hj ha y n).trans (pow_le_pow_right₀ hj hn)
  have upper (y n) (hn : n ≤ q) : ‖(word A β y n).prod‖ ≤ W :=
    le_csSup bounded ⟨y,n,hn,rfl⟩
  have one : 1 ≤ W := by simpa [word] using upper 0 0 (Nat.zero_le q)
  have hw : 0 ≤ W := zero_le_one.trans one
  have run := fun x hx {m : List (List R)} => sampled (x := x) (m := m) hx sample checks one upper
  have whole : W ≤ B^2*(F+ε*W) := by
    refine csSup_le (show vals.Nonempty from ⟨_,0,q,le_rfl,rfl⟩) ?_
    rintro _ ⟨y,n,hn,rfl⟩
    obtain ⟨x,hx,part⟩ := covered A β per q p u v hq bez drift y hn
    have hx' := hx.trans radius
    have h : word A β y n <:+: (tiles A β x (a++a)).flatten := by
      simpa only [flatten_tiles,sum_append,len] using part
    refine cut hb (by nlinarith : 1 ≤ F+ε*W) (parts x hx') h ?_
    intro m hm lt
    rw [length_word] at lt
    exact run x hx' hm (lt.trans hn)
  obtain ⟨mid,global,_⟩ := ReturnString.absorb hw hf he le_rfl
    (whole.trans (le_max_right _ _)) small
  refine ⟨fun y n hn => (upper y n hn).trans global,fun x hx => ?_⟩
  have sub : tiles A β x a <:+: tiles A β x (a++a) := by
    rw [tiles_append]
    exact infix_append_right
  rw [← len,← flatten_tiles]
  refine assemble hb (by linarith : 1 ≤ 2*F) (fun y hy => parts x hx y (sub.subset hy)) ?_
  intro m hm
  have le := hm.flatten.length_le
  rw [flatten_tiles,length_word,len] at le
  exact (run x hx (hm.trans sub) le).trans mid

end ThreeBody.ReturnTower

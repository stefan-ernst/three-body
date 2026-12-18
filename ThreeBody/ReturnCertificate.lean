module

public import ThreeBody.ReturnTower

/-! TB-58. Recursive soundness of a return certificate. All estimates
are for ordered products, including runs crossing a tower boundary. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnTower
open List

variable {R : Type*} [NormedRing R] [NormOneClass R]
variable {B M ε : ℝ} {l v : List R}

omit [NormOneClass R] in
theorem Runs.perturb (h : Runs M l) (hm : 1 ≤ M) (he : 0 ≤ ε)
    (close : Forall₂ (fun a b => ‖a-b‖ ≤ ε) l v) (small : 2*l.length*M*ε ≤ 1) :
    Runs (2*M) v ∧ ‖l.prod - v.prod‖ ≤ 2*l.length*M^2*ε := by
  obtain ⟨len,step⟩ := forall₂_iff_zip.mp close
  have fst := map_fst_zip len.le
  have snd := map_snd_zip len.ge
  have size : (l.zip v).length = l.length := by simp [len]
  have transfer := ReturnString.transfer (l.zip v) hm he
    (fun u hu => h _ (fst ▸ hu.map Prod.fst)) (fun ⟨_,_⟩ hx => step hx) (by rwa [size])
  constructor
  · intro u hu
    rw [← snd] at hu
    obtain ⟨w,hw,rfl⟩ := infix_map_iff.mp hu
    exact (transfer _ hw).1
  · simpa only [fst,snd,size] using (transfer _ (infix_refl _)).2

/-- An exact moving frame. No inverse of a step is used. -/
inductive Frames (B : ℝ) : R → R → List R → List R → Prop
  | nil (p : R) (small : ‖p‖ ≤ B) (undo : ∃ q, p*q = 1 ∧ ‖q‖ ≤ B) :
      Frames B p p [] []
  | cons {p s t a d l v} (small : ‖p‖ ≤ B) (undo : ∃ q, p*q = 1 ∧ ‖q‖ ≤ B)
      (step : a*s = p*d) (tail : Frames B s t l v) :
      Frames B p t (a::l) (d::v)

omit [NormOneClass R] in
theorem Frames.reduce {p t : R} (f : Frames B p t l v) (stable : Runs M v) :
    (∀ u, u <+: l → ∃ d s, d <+: v ∧ u.prod*s = p*d.prod ∧ ∃ q, s*q = 1 ∧ ‖q‖ ≤ B) ∧
    Runs (B^2*M) l := by
  induction f with
  | nil p hp inv =>
    have aux : ∀ u : List R, u <+: [] →
        ∃ d s, d <+: ([] : List R) ∧ u.prod*s = p*d.prod ∧ ∃ q, s*q = 1 ∧ ‖q‖ ≤ B := by
      intro u hu
      exact ⟨[],p,nil_prefix,by simp [prefix_nil.mp hu],inv⟩
    refine ⟨aux,fun u hu => ?_⟩
    obtain ⟨q,hq,b⟩ := inv
    have h := (ReturnString.join hp (stable [] nil_infix) b).1
    simpa [infix_nil.mp hu,hq] using h
  | @cons p s t a d l v hp inv step tail ih =>
    obtain ⟨pref,runs⟩ := ih (fun u hu => stable u (hu.trans (suffix_cons _ _).isInfix))
    have aux : ∀ u : List R, u <+: a::l →
        ∃ e z, e <+: d::v ∧ u.prod*z = p*e.prod ∧ ∃ q, z*q = 1 ∧ ‖q‖ ≤ B := by
      intro u hu
      rcases prefix_cons_iff.mp hu with rfl | ⟨w,rfl,hw⟩
      · exact ⟨[],p,nil_prefix,by simp,inv⟩
      obtain ⟨e,z,he,eq,back⟩ := pref w hw
      exact ⟨d::e,z,cons_prefix_cons.mpr ⟨rfl,he⟩,by
        rw [prod_cons,prod_cons,mul_assoc,eq,← mul_assoc,step,mul_assoc],back⟩
    refine ⟨aux,fun u hu => ?_⟩
    rcases infix_cons_iff.mp hu with h | h
    · obtain ⟨e,z,he,eq,q,hq,hb⟩ := aux u h
      have bound := (ReturnString.join hp (stable _ he.isInfix) hb).1
      rwa [← eq,mul_assoc,hq,mul_one] at bound
    · exact runs u h

/-- Semantic rules for matrix string checks. A frame may change at
every step; a rounded or block approximation must pay for perturbation.
The join rule checks whole pieces separately from their boundaries. -/
inductive Check : ℝ → List R → Prop
  | contract {l : List R} (h : ∀ a ∈ l, ‖a‖ ≤ 1) : Check 1 l
  | single {a : R} {M : ℝ} (hm : 1 ≤ M) (h : ‖a‖ ≤ M) : Check M [a]
  | frame {p t : R} {B M l v} (f : Frames B p t l v) (inner : Check M v) :
      Check (B^2*M) l
  | round {l v : List R} {ε M : ℝ} (hm : 1 ≤ M) (he : 0 ≤ ε)
      (close : Forall₂ (fun a b => ‖a-b‖ ≤ ε) l v) (small : 2*l.length*M*ε ≤ 1)
      (inner : Check M l) : Check (2*M) v
  | join {l : List (List R)} {B M : ℝ} (hb : 1 ≤ B) (hm : 1 ≤ M)
      (inside : ∀ a ∈ l, Check B a) (whole : Check M (l.map prod)) :
      Check (B^2*M) l.flatten
  | weaken {l : List R} {B M} (h : Check B l) (le : B ≤ M) : Check M l

theorem Check.sound (h : Check M l) : Runs M l := by
  induction h with
  | contract h =>
    intro u hu
    have small := fun a ha => h a (hu.subset ha)
    clear hu
    induction u with
    | nil => simp
    | cons a u ih =>
      rw [prod_cons]
      apply (norm_mul_le ..).trans
      simpa using mul_le_mul (small a (by simp)) (ih (fun x hx => small x (by simp [hx])))
        (norm_nonneg _) zero_le_one
  | single hm h =>
    intro u hu
    rcases infix_cons_iff.mp hu with hu | hu
    · rcases prefix_cons_iff.mp hu with rfl | ⟨t,rfl,ht⟩
      · simpa using hm
      · simpa [prefix_nil.mp ht]
    · simpa [infix_nil.mp hu] using hm
  | frame f _ ih => exact (f.reduce ih).2
  | round hm he close small _ ih => exact (ih.perturb hm he close small).1
  | join hb hm _ _ ih whole =>
    intro u hu
    refine cut hb hm (fun a ha => ?_) hu (fun m h _ => ?_)
    · have run := ih a ha
      exact ⟨fun x hx => (run x hx).trans (by nlinarith),
        fun x hx => run x hx.isInfix,fun x hx => run x hx.isInfix⟩
    · rw [prod_flatten]
      exact whole _ (h.map prod)
  | weaken _ le ih => exact fun u hu => (ih u hu).trans le

variable {A : ℝ → R} {β : ℝ}

omit [NormOneClass R] in
theorem repeat_children (per : Function.Periodic A 1) {q d : ℕ} {p : ℤ}
    {x r : ℝ} (room : |x| + d*|(q:ℝ)*β-p| ≤ r)
    (child : ∀ y, |y| ≤ r → Child B (word A β y q)) :
    ∀ z ∈ tiles A β x (replicate d q), Child B z := by
  induction d with
  | zero => simp [tiles]
  | succ d ih =>
    have drift : |x| + d*|(q:ℝ)*β-p| ≤ r := by
      push_cast at room
      linarith [abs_nonneg ((q:ℝ)*β-p)]
    rw [replicate_succ,tiles]
    refine forall_mem_cons.mpr ⟨?_,ih drift⟩
    rw [sum_replicate,smul_eq_mul,← periodic A β per _ _ (d*p)]
    apply child
    rw [show x+↑(d*q)*β-↑((d:ℤ)*p) = x + d*((q:ℝ)*β-p) by push_cast; ring]
    refine (abs_add_le ..).trans ?_
    rwa [abs_mul,abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d)]

omit [NormOneClass R] in
private theorem digit_children (per : Function.Periodic A 1) {b c d : ℕ} {p : ℤ}
    {x r : ℝ} (room : |x| + d*|(b:ℝ)*β-p| ≤ r)
    (major : ∀ y, |y| ≤ r → Child B (word A β y b))
    (minor : ∀ y, |y| ≤ r → Child B (word A β y c)) :
    ∀ z ∈ tiles A β x (c::replicate d b), Child B z := by
  rw [tiles]
  refine forall_mem_cons.mpr ⟨?_,repeat_children per room major⟩
  rw [sum_replicate,smul_eq_mul,← periodic A β per _ _ (d*p)]
  apply minor
  rw [show x+↑(d*b)*β-↑((d:ℤ)*p) = x + d*((b:ℝ)*β-p) by push_cast; ring]
  refine (abs_add_le ..).trans ?_
  rwa [abs_mul,abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d)]

omit [NormedRing R] [NormOneClass R] in
theorem tiles_periodic (per : Function.Periodic A 1) (x : ℝ) (z : ℤ) (a : List ℕ) :
    tiles A β (x-z) a = tiles A β x a := by
  induction a with
  | nil => rfl
  | cons n a ih => rw [tiles,tiles,ih,sub_add_eq_add_sub,periodic A β per]

/-- A digit d specifies d copies of b followed in time by one copy
of c. The zero-length child handles the first continued-fraction step. -/
def digit (b c d : ℕ) := c :: replicate d b

theorem digit_sum (b c d : ℕ) : (digit b c d).sum = d*b+c := by
  simp [digit,add_comm]

/-- The inductive certificate has no product bound for the exact
parent as a field. Coordinates are lifted, with the integer drift
removed separately at every depth. -/
inductive Box (A : ℝ → R) (β : ℝ) : ℕ → ℝ → ℝ → Prop
  | empty {r B} (hb : 1 ≤ B) : Box A β 0 r B
  | unit {r B} (hb : 1 ≤ B) (size : ∀ x, ‖A x‖ ≤ B) : Box A β 1 r B
  | weaken {n r B s C} (h : Box A β n r B) (radius : s ≤ r) (larger : B ≤ C) :
      Box A β n s C
  | step {q b c d : ℕ} {p u v z : ℤ} {r t B S F ε : ℝ} {nodes : Finset ℝ}
      (len : d*b+c = q) (pos : 0 < q) (bez : p*u - q*v = 1)
      (drift : |(q:ℝ)*β-p| ≤ 1/q) (radius : 2/(q:ℝ) ≤ r)
      (room : r + |(q:ℝ)*β-p| + d*|(b:ℝ)*β-z| ≤ t)
      (major : Box A β b t B) (minor : Box A β c t B)
      (hf : 1 ≤ F) (he : 0 ≤ ε) (small : 2*B^2*ε ≤ 1)
      (sample : Sampling A β q nodes r S F ε)
      (checks : ∀ x ∈ nodes, Check S ((tiles A β x (digit b c d ++ digit b c d)).map prod)) :
      Box A β q r (2*F*B)

theorem Box.sound {n : ℕ} {r J : ℝ} (h : Box A β n r B)
    (per : Function.Periodic A 1) (hj : 1 ≤ J) (ha : ∀ x, ‖A x‖ ≤ J) :
    1 ≤ B ∧ ∀ x, |x| ≤ r → Child B (word A β x n) := by
  induction h with
  | empty hb =>
    refine ⟨hb,fun x _ => ?_⟩
    simp only [word,range_zero,reverse_nil,map_nil]
    exact ⟨fun u hu => by simpa [infix_nil.mp hu] using one_le_pow₀ hb (n := 2),
      fun u hu => by simpa [prefix_nil.mp hu] using hb,
      fun u hu => by simpa [suffix_nil.mp hu] using hb⟩
  | @unit _ B hb size =>
    refine ⟨hb,fun x _ => ?_⟩
    have h : Runs B (word A β x 1) := by
      simpa [word] using (Check.single hb (size x)).sound
    exact ⟨fun u hu => (h u hu).trans (by nlinarith),
      fun u hu => h u hu.isInfix,fun u hu => h u hu.isInfix⟩
  | weaken _ radius larger ih =>
    refine ⟨ih.1.trans larger,fun x hx => ?_⟩
    have z := ih.2 x (hx.trans radius)
    exact ⟨fun u hu => (z.inside u hu).trans (pow_le_pow_left₀ (zero_le_one.trans ih.1) larger 2),
      fun u hu => (z.front u hu).trans larger,fun u hu => (z.back u hu).trans larger⟩
  | @step q b c d p u v z r t B S F ε nodes len pos bez drift radius room _ _ hf he small sample checks maj min =>
    have sum := (digit_sum b c d).trans len
    refine ⟨one_le_mul_of_one_le_of_one_le (by linarith) maj.1,
      (level per hj ha _ sum pos p u v bez drift radius maj.1 hf he small ?_ sample
        (fun x hx => (checks x hx).sound)).2⟩
    intro x hx
    rw [tiles_append,sum,← tiles_periodic per _ p]
    refine forall_mem_append.mpr ⟨?_,?_⟩
    · refine digit_children (d := d) (p := z) per ?_ maj.2 min.2
      rw [add_sub_assoc]
      linarith [abs_add_le x ((q:ℝ)*β-p)]
    · refine digit_children (d := d) (p := z) per ?_ maj.2 min.2
      linarith [abs_nonneg ((q:ℝ)*β-p)]

/-- Round the horizon up to a whole number of towers. The last
partial tower is covered even if the date lies exactly at a seam. -/
theorem Box.finish_runs {n q d : ℕ} {r J : ℝ} (h : Box A β q r B)
    (per : Function.Periodic A 1) (hj : 1 ≤ J) (ha : ∀ x, ‖A x‖ ≤ J)
    (p : ℤ) (room : d*|(q:ℝ)*β-p| ≤ r) (enough : n ≤ d*q)
    (hm : 1 ≤ M) (check : Runs M ((tiles A β 0 (replicate d q)).map prod)) :
    Runs (B^2*M) (word A β 0 n) := by
  obtain ⟨hb,major⟩ := h.sound per hj ha
  have parts := repeat_children (x := 0) (d := d) (p := p) per (by simpa using room) major
  have sub : word A β 0 n <:+: (tiles A β 0 (replicate d q)).flatten := by
    simpa [sum_replicate] using word_inside A β 0 (k := 0) (n := n) (m := d*q) (by omega)
  intro u hu
  refine cut hb hm parts (hu.trans sub) ?_
  intro m h _
  rw [prod_flatten]
  exact check _ (h.map prod)

theorem Box.finish {n q d : ℕ} {r J : ℝ} (h : Box A β q r B)
    (per : Function.Periodic A 1) (hj : 1 ≤ J) (ha : ∀ x, ‖A x‖ ≤ J)
    (p : ℤ) (room : d*|(q:ℝ)*β-p| ≤ r) (enough : n ≤ d*q)
    (hm : 1 ≤ M) (check : Check M ((tiles A β 0 (replicate d q)).map prod)) :
    Runs (B^2*M) (word A β 0 n) :=
  h.finish_runs per hj ha p room enough hm check.sound

end ThreeBody.ReturnTower

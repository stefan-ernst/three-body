module
public import ThreeBody.BlockTraverse

/-! TB-70. A variable-width rational matrix-vector product. Every
entry is explicit. Zero extension defines the program also on ragged
tables, so the cost proof needs no side condition on dimensions. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Dense
open Wire Fast Polynomial

abbrev Vec := List ℚ
abbrev Mat := List Vec
def vec := rat.list
def mat := vec.list
theorem vs : Scan vec := Scan.rat.list
theorem ms : Scan mat := vs.list

def dot : Vec → Vec → ℚ
  | [],_ => 0
  | a::l,y => a*y.headD 0 + dot l y.tail

def applyMat (A : Mat) (y : Vec) := A.map (fun x => dot x y)

variable {d e h k : ℕ}

theorem clearList {α : Type} (w : Wire α) (values : α → Vec)
    (one : ∀ a, ∃ d, 0 < d ∧ d ≤ 2^w.len a ∧ ∀ x ∈ values a, Grid d (w.len a) x)
    (l : List α) :
    ∃ d, 0 < d ∧ d ≤ 2^w.list.len l ∧ ∀ a ∈ l, ∀ x ∈ values a, Grid d (w.list.len l) x := by
  induction l with
  | nil => exact ⟨1,by decide,Nat.one_le_two_pow,by simp⟩
  | cons a l ih =>
    obtain ⟨d,dpos,dl,da⟩ := one a
    obtain ⟨e,epos,el,es⟩ := ih
    rw [cons_len]
    refine ⟨d*e,Nat.mul_pos dpos epos,?_,?_⟩
    · refine (Nat.mul_le_mul dl el).trans ?_
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    · intro b hb x hx
      rcases List.mem_cons.mp hb with rfl|hb
      · exact (da _ hx).weaken (dvd_mul_right ..) (by omega)
      · exact (es b hb _ hx).weaken (dvd_mul_left ..) (by omega)

theorem clearVec (l : Vec) :
    ∃ d, 0 < d ∧ d ≤ 2^vec.len l ∧ ∀ x ∈ l, Grid d (vec.len l) x := by
  have a (x : ℚ) : ∃ d, 0 < d ∧ d ≤ 2^rat.len x ∧ ∀ y ∈ [x], Grid d (rat.len x) y := by
    have h := Fraction.height x
    exact ⟨x.den,x.den_pos,h.den,fun y hy => (List.mem_singleton.mp hy).symm ▸
      (show Grid x.den (rat.len x) x from ⟨dvd_rfl,h.mag⟩)⟩
  obtain ⟨d,h,k,g⟩ := clearList rat (fun x => [x]) a l
  exact ⟨d,h,k,fun x hx => g x hx x (by simp)⟩

theorem dot_grid {x y : Vec} (a : ∀ u ∈ x, Grid d h u) (b : ∀ v ∈ y, Grid e k v) :
    Grid (d*e) (x.length+(h+k)) (dot x y) := by
  induction x generalizing y with
  | nil => exact Grid.zero ..
  | cons u x ih =>
    have hv : Grid e k (y.headD 0) := by
      cases y with
      | nil => exact Grid.zero ..
      | cons v y => exact b v (by simp)
    have m := ((a u (by simp)).mul hv).weaken dvd_rfl (Nat.le_add_left _ x.length)
    have n := ih (fun z hz => a z (by simp [hz])) (y := y.tail)
      (fun z hz => b z (List.mem_of_mem_tail hz))
    rw [dot,List.length_cons,show x.length+1+(h+k) = x.length+(h+k)+1 by omega]
    refine ⟨(Rat.add_den_dvd_lcm ..).trans (Nat.lcm_dvd m.den n.den),?_⟩
    rw [pow_succ,mul_two]
    exact (abs_add_le ..).trans (add_le_add m.mag n.mag)

theorem dot_fast : Fast (vec.pair vec) rat (fun p => dot p.1 p.2) := by
  have mul := Fraction.times.comp ((head Scan.rat 0).right Scan.rat)
  have step := Fraction.plus.comp (mul.left rat)
  refine onList Scan.rat vs Scan.rat (tail Scan.rat) (tail_le rat)
    (const vs rat 0) step (fun _ => rfl) (fun _ _ _ => rfl) (12*X+7) ?_
  intro x y
  obtain ⟨d,hd,dl,a⟩ := clearVec x
  obtain ⟨e,he,el,b⟩ := clearVec y
  have le := Nat.mul_le_mul dl el
  rw [← pow_add] at le
  have bd := rat_bound ((dot_grid a b).bits (Nat.mul_pos hd he) le)
  have hx : x.length ≤ vec.len x := count_le rat x
  change rat.len (dot x y) ≤ eval ((vec.pair vec).len (x,y)) _
  simp only [pair_len,eval_add,eval_mul,eval_X,eval_ofNat]; omega

theorem apply_fast : Fast (mat.pair vec) vec (fun p => applyMat p.1 p.2) :=
  mapWith vs vs Scan.rat dot_fast

theorem dot_ofFn {n : ℕ} (x y : Fin n → ℚ) :
    dot (List.ofFn x) (List.ofFn y) = ∑ i, x i*y i := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,dot,List.headD_cons,List.tail_cons,Fin.sum_univ_succ,ih]

end ThreeBody.BlockLearn.Binary.Dense

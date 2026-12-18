module

public import ThreeBody.BoxBuild
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-67. The launch transform on actual columns, including repeated
keys, paired time powers, and the finite seam tests. -/
@[expose] public section
namespace ThreeBody.BoxCheck.Build
open BlockLearn BlockTrain BlockColumns BlockArc BoxInterpolation
variable {n L : ℕ}

theorem distinct (L d : ℕ) : (points L d).Nodup := by
  induction d with
  | zero => simp [points]
  | succ d ih =>
    rw [points]
    refine List.nodup_flatMap.mpr ⟨fun i _ => ih.map ?_,List.nodup_range.imp ?_⟩
    · intro p q eq
      funext j
      simpa using congrFun eq j.succ
    · intro a b ne x h₁ h₂
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp h₁
      obtain ⟨q,_,eq⟩ := List.mem_map.mp h₂
      exact ne (by simpa using congrFun eq.symm 0)

theorem points_mem (L d : ℕ) (k : Fin d → ℕ) :
    k ∈ points L d ↔ ∀ j, k j ≤ L := by
  induction d with
  | zero =>
    have : k = Fin.elim0 := Subsingleton.elim ..
    simp [points,this]
  | succ d ih =>
    simp only [points,List.mem_flatMap,List.mem_range,List.mem_map,ih]
    constructor
    · rintro ⟨i,hi,p,hp,rfl⟩
      intro j
      cases j using Fin.cases with
      | zero => simpa using Nat.le_of_lt_succ hi
      | succ j => simpa using hp j
    · intro h
      exact ⟨k 0,Nat.lt_succ_of_le (h _),Fin.tail k,fun j => h j.succ,Fin.cons_self_tail k⟩

theorem grid_eq (L : ℕ) : (points L 12).toFinset = grid L := by
  ext k
  simp [points_mem,grid,Fintype.mem_piFinset]

private theorem read_scale (a : ℚ) (c : Column n) (w : Word n) :
    (Flat.scale a c).net.read w = a * c.net.read (Flat.dropThird w) := by
  erw [Flat.scale,Flat.mul,Flat.pack_eq,Net.read_times,Flat.const,Flat.pack_eq,Net.read_single]

theorem pair_boundary (a : ℚ) (p : Pair n) (e : Power) (w : Word n) (old : Bool) :
    Flat.coeffAt e w (Poly.boundary (pair (scaledPair a p)) old) =
      a * Flat.coeffAt e w (Poly.boundary (pair p) old) := by
  induction p with
  | nil => simp [scaledPair,pair,Poly.boundary,Flat.coeffAt,Poly.coeff]
  | cons t p ih =>
    simp only [scaledPair,pair,Poly.boundary,List.map_cons] at *
    rw [Flat.cons,ih,Flat.cons,Net.read_times,Net.read_times,Net.read_map,Net.read_map,
      Net.read_map,Net.read_map,read_scale,mul_add]
    congr 1
    split
    · rw [mul_left_comm]
      rfl
    · simp

private theorem scaled_seam (a : ℚ) {p : Pair n} (h : Flat.Seam (pair p)) :
    joins (pair (scaledPair a p)) = true := by
  apply BlockCheck.Match.tested
  apply Flat.Seam.matching
  intro i hi j hj e
  rw [pair_boundary,pair_boundary,h i hi j hj e]

private theorem seam (s : Setup) (q : BlockCheck.Query) (l b : Coord) :
    Flat.Seam (pair ((s.arrays q).K l b)) := by
  let u := s.batch q
  have inv := Flat.joined_inverse (BlockLearn.launch q s.D)
    (z := u.states) (U := u.tangents) (fun _ => Flat.joined _) (fun _ _ => Flat.joined _)
  unfold Setup.arrays Flat.kernel
  generalize List.finRange 21 = xs
  induction xs with
  | nil => exact Flat.seam_nil
  | cons k xs ih => exact Flat.seam_append (Flat.seam_outer _ (inv _ _)) ih

theorem joined_combine (s : Setup) (f : Key → BlockCheck.Query) (L : ℕ) :
    let c := combine L (fun i => s.arrays (f i))
    (∀ l, joined (lines (c.Y l)) = true) ∧
    (∀ l b, joined (pairs (c.K l b)) = true) := by
  have Y (i : Key) (a : ℚ) (l : Coord) :
      joins (line (Flat.factor a ((s.arrays (f i)).Y l))) = true := by
    apply BlockCheck.Match.tested
    apply Flat.line_match
    intro j hj
    rw [Flat.eval_factor,Flat.eval_factor]
    exact congrArg (a * ·) (Flat.joined _ j hj)
  simp only [combine,lines,pairs,joined,List.all_map,List.all_eq_true,Function.comp_apply]
  constructor
  · intro l t ht
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp ht
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
    exact Y i _ l
  · intro l b t ht
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp ht
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
    exact scaled_seam _ (seam s (f i) l b)

private theorem line_scale (a : ℚ) (p : Line n) (e : Power) (w : Word n) :
    Flat.coeffAt e w (line (Flat.factor a p)) = a * Flat.coeffAt e w (line p) := by
  induction p with
  | nil => simp [Flat.factor,Flat.times,Flat.fixed,line,Flat.coeffAt,Poly.coeff]
  | cons t p ih =>
    simp only [Flat.factor,Flat.times,Flat.fixed,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,line,List.map_cons,zero_add] at *
    rw [Flat.cons,ih,Flat.cons,Net.read_map,Net.read_map,mul_add]
    congr 1
    split
    · exact read_scale a t.2 _
    · simp

private theorem pair_scale (a : ℚ) (p : Pair n) (e : Power) (w : Word n) :
    Flat.coeffAt e w (pair (scaledPair a p)) = a * Flat.coeffAt e w (pair p) := by
  induction p with
  | nil => simp [scaledPair,pair,Flat.coeffAt,Poly.coeff]
  | cons t p ih =>
    simp only [scaledPair,pair,List.map_cons] at *
    rw [Flat.cons,ih,Flat.cons,Net.read_map,Net.read_map,mul_add]
    congr 1
    split
    · exact read_scale a t.2.2 _
    · simp

noncomputable def coef (e : Power) (w : Word n) (p : Poly n) : ℝ := Flat.coeffAt e w p

private theorem collected (e : Power) (w : Word n) (k : Key) (p : Family n) :
    coef e w (collect k p) =
      (p.map fun a => if k = a.1 then coef e w a.2 else 0).sum := by
  induction p with
  | nil => simp [collect,coef,Flat.coeffAt,Poly.coeff]
  | cons t p ih =>
    rw [List.map_cons,List.sum_cons,collect]
    split
    · rw [← ih,coef,Flat.append,Rat.cast_add]; rfl
    · rw [zero_add,ih]

private theorem transform_eq (e : Power) (w : Word n) (k : Key) (hk : k ∈ grid L)
    (f : Key → Arrays n) (project : Arrays n → Poly n) (scale : ℚ → Arrays n → Poly n)
    (mul : ∀ a p, Flat.coeffAt e w (scale a p) = a * Flat.coeffAt e w (project p)) :
    let g := points L 12
    let nodes := g.map fun i => (i,f i)
    let terms := nodes.flatMap fun a => g.map fun k => (k,factor L a.1 k,a.2)
    coef e w (collect k (terms.map fun t => (t.1,scale t.2.1 t.2.2))) =
      transform L (fun i => coef e w (project (f i))) k := by
  intro g nodes terms
  rw [collected,transform,← grid_eq,List.sum_toFinset _ (distinct L 12)]
  have one (i : Key) :
      (g.map fun h => if k = h then coef e w (scale (factor L i h) (f i)) else 0).sum =
        coef e w (project (f i)) * ∏ j, row L (i j) (k j) := by
    rw [← List.sum_toFinset _ (distinct L 12),grid_eq,Finset.sum_ite_eq,ite_eq_left hk,
      coef,mul,Rat.cast_mul,mul_comm,factor,Rat.cast_prod]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun j _ => entry_eq _ _ _
      (Nat.le_of_lt_succ (Finset.mem_range.mp (Fintype.mem_piFinset.mp hk j))))
  let chunk (a : Key × Arrays n) := g.map fun h => (h,factor L a.1 h,a.2)
  change (((((points L 12).map fun i => (i,f i)).flatMap chunk).map
    fun t => (t.1,scale t.2.1 t.2.2)).map _).sum = _
  generalize points L 12 = ys
  induction ys with
  | nil => simp
  | cons i ys ih =>
    rw [List.map_cons,List.flatMap_cons,List.map_append,List.map_append,List.sum_append,
      ih,List.map_cons,List.sum_cons]
    simp only [chunk,List.map_map,Function.comp_def,one]

theorem coefficients (e : Power) (w : Word n) (k : Key) (hk : k ∈ grid L)
    (f : Key → Arrays n) (l b : Coord) :
    let c := combine L f
    coef e w (collect k (lines (c.Y l))) =
      transform L (fun i => coef e w (line ((f i).Y l))) k ∧
    coef e w (collect k (lines (c.A l b))) =
      transform L (fun i => coef e w (line ((f i).A l b))) k ∧
    coef e w (collect k (pairs (c.K l b))) =
      transform L (fun i => coef e w (pair ((f i).K l b))) k := by
  simp only [combine,lines,pairs,List.map_map,Function.comp_def]
  exact ⟨transform_eq e w k hk f (fun p => line (p.Y l))
      (fun a p => line (Flat.factor a (p.Y l))) (fun a p => line_scale ..),
    transform_eq e w k hk f (fun p => line (p.A l b))
      (fun a p => line (Flat.factor a (p.A l b))) (fun a p => line_scale ..),
    transform_eq e w k hk f (fun p => pair (p.K l b))
      (fun a p => pair (scaledPair a (p.K l b))) (fun a p => pair_scale ..)⟩

open Finset in
/-- Sufficient error per node relative to a launch Taylor rectangle.
The allowance includes both the omitted tail and learner error. -/
theorem budget (pos : 0 < L) (a f : Key → ℝ)
    (h : ∀ i ∈ grid L, |f i - samples L a i| ≤ 1/2^(120*L)) :
    ∑ k ∈ grid L, |transform L f k - a k| ≤ 1/2^(48*L) := by
  apply (stability pos a f h).trans_eq
  rw [show 120*L = 72*L+48*L by omega,pow_add,← mul_div_assoc,
    mul_div_mul_left _ _ (by positivity : (2:ℝ)^(72*L) ≠ 0)]

/-- Charge the square root of the word count. The cruder `4^n`
estimate from the one-launch test would lose the oracle slack. -/
def Paid (p : Family n) (k : Key) (b : ℚ) : Prop :=
  let P := collect k p
  ∀ i < 2^n, ∀ j ≤ i, ∀ l < 2^n, ∀ e ∈ Poly.keys P,
    Real.sqrt (8^n) * (Poly.keys P).card * |coef e (word n i j l) P| ≤
      (b:ℝ) / (keys p).card

theorem paid_test {p : Family n} {k : Key} {b : ℚ} (hb : 0 ≤ b) (h : Paid p k b) :
    Poly.test BlockColumns.order (collect k p) (b / (keys p).card) = true := by
  apply BlockCheck.Small.tested
  refine ⟨by positivity,?_⟩
  intro i hi j hj l hl e he
  have le := pow_le_pow_left₀ (by positivity) (h i hi j hj l hl e he) 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),sq_abs] at le
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact le

theorem paid_bound {p : Family n} {b : ℚ} (hb : 0 ≤ b)
    (h : ∀ k ∈ keys p, Paid p k b) : bounded p b = true :=
  decide_eq_true ⟨hb,fun k hk => paid_test hb (h k hk)⟩

theorem paid_oscillation {p : Family n} (h : ∀ k ∈ keys p, k ≠ 0 → Paid p k 1) :
    oscillation p = true :=
  decide_eq_true fun k hk ne => paid_test zero_le_one (h k hk ne)

end ThreeBody.BoxCheck.Build

module
public import WindowBoxes
public import WindowLocal.BlockCheck
import Mathlib.Tactic.FinCases

/-! TB-77. Two accepted TB-69 certificates, one physical launch and
one radius. The escaping label is first in this ordering. -/
@[expose] public section
namespace ThreeBody.Window
open Set Foundation Local Local.BlockArc Local.BlockCheck

structure Launch where
  m : Body → ℚ
  x : Points
  v : Points
  R : ℚ

structure Probe where
  T : ℚ
  p : ℕ
  c : Candidate

def query (a : Launch) (s : Probe) : Query := ⟨a.m,a.x,a.v,s.T,s.p⟩
def positions (s : Probe) (z : Answer) : Ball.Box :=
  fun i k => ⟨z (.inl (i,k)),1/2^s.p⟩
def velocities (s : Probe) (z : Answer) : Ball.Box :=
  fun i k => ⟨z (.inr (i,k)),1/2^s.p⟩

def check (a : Launch) (l u : Probe) : Bool :=
  decide (0 < a.R ∧ 0 < l.T ∧ l.T ≤ u.T ∧ u.T ≤ 2*l.T) &&
  Ball.inside (fun i k => Ball.fixed (a.x i k)) a.R &&
  match BlockCheck.check (query a l) l.c, BlockCheck.check (query a u) u.c with
  | some b, some c => Ball.inside (positions l b) a.R &&
      Ball.outside a.m (positions u c) (velocities u c) a.R
  | _, _ => false

noncomputable section
variable {a : Launch} {l u s : Probe} {x v : ThreeBody.Path 3} {b : Answer}

def initial (a : Launch) : Spatial.Input :=
  ⟨fun i => a.m i,fun i k => a.x i k,fun i k => a.v i k⟩

theorem read (h : BlockCheck.check (query a s) s.c = some b) :
    ∃ x v, Spatial.Clip.Arc (initial a) x v s.T ∧
      Ball.Contains (positions s b) (pack (x s.T)) ∧
      Ball.Contains (velocities s b) (pack (v s.T)) := by
  obtain ⟨x,v,arc,_,err⟩ := BlockCheck.sound _ _ h
  let d := fun i => physical (x s.T) (v s.T) i - (b i:ℝ)
  have bound (i : Physical) : |d i| ≤ ((1/2^s.p:ℚ):ℝ) := by
    push_cast
    apply le_trans _ err
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact Finset.single_le_sum (f := fun j => (d j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact ⟨x,v,arc,⟨fun k => bound (.inl (0,k)),fun k => bound (.inl (1,k)),
    fun k => bound (.inl (2,k))⟩,fun k => bound (.inr (0,k)),fun k => bound (.inr (1,k)),
    fun k => bound (.inr (2,k))⟩

def Future (a : Launch) (x v : ThreeBody.Path 3) :=
  Solves (initial a).m (Ici 0) x v ∧ x 0 = (initial a).p ∧ v 0 = (initial a).v

theorem Future.arc (f : Future a x v) {T : ℝ} (h : 0 ≤ T) :
    Spatial.Clip.Arc (initial a) x v T := by
  have sub : uIcc 0 T ⊆ Ici 0 := by rw [uIcc_of_le h]; exact Icc_subset_Ici_self
  exact ⟨⟨f.1.positive,fun _ ht => f.1.apart _ (sub ht),
    fun _ ht => f.1.velocity _ (sub ht),fun _ ht => f.1.gravity _ (sub ht)⟩,f.2.1,f.2.2⟩

theorem Future.unique (f : Future a x v) {y w : ThreeBody.Path 3} {T : ℝ}
    (g : Spatial.Clip.Arc (initial a) y w T) (ht : 0 ≤ T) :
    x T = y T ∧ v T = w T :=
  (f.arc ht).unique g right_mem_uIcc

/-- Last means greatest among *all* nonnegative visits, even when
there were earlier excursions. The upper bound is strict. -/
theorem sound (ok : check a l u = true) :
    0 < (l.T:ℝ) ∧ (u.T:ℝ) ≤ 2*l.T ∧ size (pack (initial a).p) < a.R ∧
    ∃ (hm : ∀ i, 0 < (a.m i:ℝ)) (x v : ThreeBody.Path 3),
      Future a x v ∧
      Escape (Ball.law a.m hm) (fun t => pack (x t)) (fun t => pack (v t)) a.R u.T ∧
      ∃ τ ∈ Ico (l.T:ℝ) (u.T:ℝ), IsGreatest (visits (fun t => pack (x t)) a.R) τ := by
  unfold check at ok
  obtain ⟨⟨dates,start⟩,checks⟩ := (Bool.and_eq_true_iff.mp ok).imp_left Bool.and_eq_true_iff.mp
  obtain ⟨hr,hl,lu,width⟩ := of_decide_eq_true dates
  have r : 0 < (a.R:ℝ) := by exact_mod_cast hr
  have L : 0 < (l.T:ℝ) := by exact_mod_cast hl
  have le : (l.T:ℝ) ≤ u.T := by exact_mod_cast lu
  have U := L.le.trans le
  refine ⟨L,by exact_mod_cast width,Ball.inside_sound r ?_ start,?_⟩
  · exact ⟨fun k => Ball.exactBall (a.x 0 k),fun k => Ball.exactBall (a.x 1 k),
      fun k => Ball.exactBall (a.x 2 k)⟩
  split at checks
  next b c hb hc =>
    obtain ⟨low,high⟩ := Bool.and_eq_true_iff.mp checks
    obtain ⟨y,w,short,box,_⟩ := read hb
    obtain ⟨x,v,long,p,z⟩ := read hc
    have mem : (l.T:ℝ) ∈ uIcc 0 (u.T:ℝ) := by rw [uIcc_of_le U]; exact ⟨L.le,le⟩
    rw [(short.unique (long.restrict mem) right_mem_uIcc).1] at box
    have hm : ∀ i, 0 < (a.m i:ℝ) := long.sol.positive
    let M := Ball.law a.m hm
    have mass : weights M = (initial a).m := by
      funext i
      fin_cases i <;> simp [weights,M,Ball.law,initial]
    have sol := long.sol
    rw [uIcc_of_le U,← mass] at sol
    obtain ⟨test,out⟩ := Ball.outside_sound hm r p z high
    obtain ⟨Y,W,old,ordinary,tail⟩ :=
      restart ((solves_iff M _ _ _).mp sol) test out
    refine ⟨hm,fun t => unpack (Y t),fun t => unpack (W t),?_,?_,?_⟩
    · refine ⟨?_,?_,?_⟩
      · rw [← mass,solves_iff]
        simp only [pack_unpack]
        exact ordinary
      · simp only [(old 0 U).1,unpack_pack,long.pos]
      · simp only [(old 0 U).2,unpack_pack,long.speed]
    · simpa only [pack_unpack] using tail
    · simp only [pack_unpack]
      apply last L le _ _ (fun _ h => tail.away h)
      · rw [(old _ le).1]; exact (Ball.inside_sound r box low).le
      · exact fun t ht => (ordinary t ht.1).2.1.continuousAt.continuousWithinAt
  contradiction

end
end ThreeBody.Window

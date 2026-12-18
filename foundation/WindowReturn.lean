module
public import EscapeWindow
public import WindowLocal.BlockReplay

/-! One collected residual, three physical dates. The early diameter
excursion is provably temporary, even though body zero finally escapes. -/
@[expose] public section
namespace ThreeBody.Window
open Set Foundation Local Local.BlockCheck Local.BlockColumns
open Space Space.Burrau Space.Tidal Space.Tidal.Detection

def temporary (a : Launch) (p : Ball.Box) : Bool :=
  let Y := Ball.observe a.m p
  let x := p 0 - p 2
  Ball.below (Ball.fixed a.R ^ 2) (Ball.dot x x) &&
  Ball.below (Ball.dot Y Y) (Ball.fixed (a.m 1 + a.m 2) ^ 2 * Ball.fixed a.R ^ 2)

theorem temporary_sound {a : Launch} {p : Ball.Box} {P : Triple3}
    (hm : ∀ i, 0 < (a.m i : ℝ)) (r : 0 < (a.R : ℝ)) (hp : Ball.Contains p P)
    (ok : temporary a p = true) :
    (a.R : ℝ) < size P ∧ outerRadius (Ball.law a.m hm) P < a.R := by
  let M := Ball.law a.m hm
  obtain ⟨far,near⟩ := Bool.and_eq_true_iff.mp ok
  have x := hp.1.sub hp.2.2
  have d := ((Ball.exactBall a.R).pow 2).lt (x.dot x) far
  rw [real_inner_self_eq_norm_sq] at d
  refine ⟨((sq_lt_sq₀ r.le (norm_nonneg _)).mp d).trans_le
    ((le_max_left ..).trans (le_max_right ..)),?_⟩
  have k : (Ball.fixed (a.m 1 + a.m 2)).Has (M.m₂ + M.m₃) := by
    simpa only [M,Ball.law,Rat.cast_add] using Ball.exactBall (a.m 1 + a.m 2)
  have y : Ball.Covers (Ball.observe a.m p) (observer M P) :=
    ((hp.1.sub hp.2.1).scale k).sub ((hp.2.2.sub hp.2.1).scale (Ball.exactBall _))
  have h := (y.dot y).lt ((k.pow 2).mul ((Ball.exactBall a.R).pow 2)) near
  rw [outer_square] at h
  exact (sq_lt_sq₀ (norm_nonneg _) r.le).mp
    ((mul_lt_mul_iff_right₀ (pow_pos (add_pos M.h₂ M.h₃) 2)).mp h)

def signs (a : Launch) (e l u : Probe) (b c d : Answer) : Bool :=
  decide (0 < a.R ∧ 0 < e.T ∧ e.T < l.T ∧ l.T < u.T ∧ u.T ≤ 2*l.T) &&
  Ball.inside (fun i k => Ball.fixed (a.x i k)) a.R &&
  temporary a (positions e b) && Ball.inside (positions l c) a.R &&
  Ball.outside a.m (positions u d) (velocities u d) a.R

noncomputable def Result (a : Launch) (E L U : ℚ) : Prop :=
  0 < (E : ℝ) ∧ (E : ℝ) < L ∧ (U : ℝ) ≤ 2*L ∧ size (pack (initial a).p) < a.R ∧
  ∃ (hm : ∀ i, 0 < (a.m i : ℝ)) (x v : ThreeBody.Path 3),
    Future a x v ∧ (a.R : ℝ) < size (pack (x E)) ∧
    outerRadius (Ball.law a.m hm) (pack (x E)) < a.R ∧
    size (pack (x L)) < a.R ∧
    Escape (Ball.law a.m hm) (fun t => pack (x t)) (fun t => pack (v t)) a.R U ∧
    ∃ τ ∈ Ico (L : ℝ) (U : ℝ), IsGreatest (visits (fun t => pack (x t)) a.R) τ

theorem signs_sound {a : Launch} {e l u : Probe} {b c d : Answer}
    (he : BlockCheck.check (query a e) e.c = some b)
    (hl : BlockCheck.check (query a l) l.c = some c)
    (hu : BlockCheck.check (query a u) u.c = some d)
    (ok : signs a e l u b c d = true) : Result a e.T l.T u.T := by
  simp only [signs,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨hr,ep,el,lu,width⟩,start⟩,out⟩,low⟩,high⟩ := ok
  have lp := ep.trans el
  have win : check a l u = true := by
    simp only [check,hl,hu,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨hr,lp,lu.le,width⟩,start⟩,low,high⟩
  obtain ⟨L,w,h₀,hm,x,v,f,tail,last⟩ := sound win
  obtain ⟨y,z,first,early,_⟩ := read he
  obtain ⟨s,t,second,late,_⟩ := read hl
  have E : 0 < (e.T : ℝ) := by exact_mod_cast ep
  have R : 0 < (a.R : ℝ) := by exact_mod_cast hr
  rw [← (f.unique first E.le).1] at early
  rw [← (f.unique second L.le).1] at late
  obtain ⟨a₁,a₂⟩ := temporary_sound hm R early out
  exact ⟨E,by exact_mod_cast el,w,h₀,hm,x,v,f,a₁,a₂,Ball.inside_sound R late low,tail,last⟩

variable (a : Launch) (E L U : ℚ) (p : ℕ) (z : Arrays 0) (d : ℕ)
  (r δ M ε B : ℚ) (answer : Answer)

def verify : Bool :=
  let base : Candidate := ⟨0,d,z,r,δ,M,ε,B,answer⟩
  let u : Probe := ⟨U,p,base⟩
  let q := query a u
  let earlier := fun t => {q with T := t}
  let probe := fun t => Probe.mk t p (retarget base (earlier t) δ)
  match Collect.replay z q d r δ M ε B answer,
      reuse q base (earlier E) δ, reuse q base (earlier L) δ with
  | some finish, some early, some late => signs a (probe E) (probe L) u early late finish
  | _, _, _ => false

theorem verify_sound (ok : verify a E L U p z d r δ M ε B answer = true) :
    Result a E L U := by
  unfold verify at ok
  dsimp only at ok
  split at ok
  next finish early late hu he hl =>
    rw [Collect.replay_eq] at hu
    let base : Candidate := ⟨0,d,z,r,δ,M,ε,B,answer⟩
    let probe := fun t => Probe.mk t p (retarget base ⟨a.m,a.x,a.v,t,p⟩ δ)
    exact signs_sound (a := a) (e := probe E) (l := probe L) (u := ⟨U,p,base⟩)
      (b := early) (c := late) (d := finish) (reuse_checked hu he) (reuse_checked hu hl) hu ok
  contradiction

end ThreeBody.Window

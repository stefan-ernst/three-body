module

public import ThreeBody.EndpointForms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-108. R20a §4: build the sign record downwards, check upwards.
The two local algorithms are parameters. Neither takes the hidden
carriers, the true endpoint maps or the gain as an argument. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery
open BlockArc BlockCheck PredictionTarget EndpointDomain EndpointForms Set
open EndpointRelation (start)

structure Trial where
  m : ℕ
  R : ℚ
  order : ℕ
  radius : ℕ → ℚ
  fit : ℕ → Mask → List Piece
  enclose : ℕ → Mask → List Piece → ℚ → Mask

namespace Trial
variable (t : Trial) (q : Query)

def r (j : ℕ) : ℝ := t.radius j
def h := q.T / 2^t.m

def lower (j : ℕ) (D : Mask) :=
  t.enclose j D (t.fit j D) (2*t.radius j)

def down (root : Mask) : ℕ → Mask
  | 0 => root
  | n+1 => t.lower (t.m-(n+1)) (down root n)

def atLevel (root : Mask) (j : ℕ) := t.down root (t.m-j)

theorem first (root : Mask) : t.atLevel root t.m = root := by
  simp [atLevel,down]

theorem next (root : Mask) {j : ℕ} (hj : j < t.m) :
    t.atLevel root j = t.lower j (t.atLevel root (j+1)) := by
  unfold atLevel
  rw [show t.m-j = t.m-(j+1)+1 by omega,down,show t.m-(t.m-(j+1)+1) = j by omega]

def stage (j : ℕ) (D : Mask) := (maskForm D,relation D (t.fit j D) (t.radius j))

def build (root : Mask) : Data :=
  ⟨t.R,t.order,List.ofFn fun j : Fin (t.m+1) => t.stage j (t.atLevel root j),
    readout (t.fit t.m root) (launch q)⟩

theorem depth (root : Mask) : top (t.build q root) = t.m := by simp [top,build]

theorem entry (root : Mask) {j : ℕ} (hj : j ≤ t.m) :
    (t.build q root).stages[j]?.getD ([],[]) = t.stage j (t.atLevel root j) := by
  simp only [build,List.getElem?_ofFn,dite_eq_left (Nat.lt_succ_of_le hj),Option.getD_some]

theorem domain_iff (root : Mask) {j : ℕ} (hj : j ≤ t.m) (x : Z) :
    domain (t.build q root) j x ↔ valid x ∧ view x ∈ region (t.atLevel root j) := by
  rw [domain,t.entry q root hj,stage,mask_iff]

theorem link_iff (root : Mask) {j : ℕ} (hj : j ≤ t.m) (hr : 0 ≤ t.r j) (x y : Z) :
    link (t.build q root) j x y ↔ valid y ∧ view x ∈ region (t.atLevel root j) ∧
      ∃ u ∈ centers (t.fit j (t.atLevel root j)) (view x), dist (view y) u ≤ t.r j := by
  rw [link,t.entry q root hj,stage,relation_iff _ _ hr]
  rfl

end Trial

abbrev Maps := ℕ → State → State
abbrev Carriers := ℕ → Set State

def temporary (D : Mask) (ps : List Piece) (s : ℚ) : Set State :=
  region D ∪ {y | ∃ x ∈ region D, ∃ u ∈ centers ps x, dist y u ≤ (s : ℝ)}

def outer (t : Trial) (C : Carriers) (A : Maps) (j : ℕ) : Set State :=
  C (j+1) ∪ {y | ∃ x ∈ C (j+1), dist y (A j x) ≤ 3*t.r j}

/-- Only the local conclusions of R20a §3. These do not assert anything
about the recursively generated masks or about passing the verifier. -/
def Fits (t : Trial) (C : Carriers) (A : Maps) : Prop :=
  ∀ j ≤ t.m, ∀ D : Mask, (region D ⊆ C j ∨ (j < t.m ∧ region D ⊆ C (j+1))) →
    ∀ x ∈ region D, (centers (t.fit j D) x).Nonempty ∧
      ∀ u ∈ centers (t.fit j D) x, dist u (A j x) ≤ t.r 0 / 8

def Encloses (t : Trial) (C : Carriers) (A : Maps) : Prop :=
  ∀ j < t.m, ∀ D ps, temporary D ps (2*t.radius j) ⊆ outer t C A j →
    temporary D ps (2*t.radius j) ⊆ region (t.enclose j D ps (2*t.radius j)) ∧
    region (t.enclose j D ps (2*t.radius j)) ⊆ C j

/-- Only near-pair gain between a possible second start and the exact
middle is needed. The wider neighbourhoods in §2 support the local fits. -/
structure Margins (q : Query) (t : Trial) (C : Carriers) (A : Maps) (L : ℝ) : Prop where
  mass : ∀ i, 0 < q.m i
  apart : ∀ i j, i ≠ j → 0 < q.square i j
  small : BlockLearn.Cell.Safe q.m (t.h q) t.R
  room : ∀ x : Z, valid x → view x ∈ C 0 → ‖x‖ + 1 ≤ (t.R:ℝ)
  cell : ∀ x : Z, valid x → view x ∈ C 0 →
    dist (A 0 (view x)) (view (realStep q.m (t.h q) x)) ≤ t.r 0 / 8
  flow : ∀ j < t.m, ∀ x ∈ C (j+1), A (j+1) x = A j (A j x)
  one : 1 ≤ L
  gain : ∀ j < t.m, ∀ x ∈ C (j+1), ∀ y ∈ C j, dist y (A j x) ≤ 4*t.r t.m →
    dist (A j y) (A j (A j x)) ≤ L * dist y (A j x)
  pos : 0 ≤ t.r 0
  scale : ∀ j < t.m, 8*L*t.r j ≤ t.r (j+1)
  tail : (t.R:ℝ) * (1/2^t.order) ≤ t.r 0 / 8
  final : t.r t.m ≤ 1/(100*2^q.p)

variable {q : Query} {t : Trial} {C : Carriers} {A : Maps} {L : ℝ} {root : Mask}

namespace Margins
variable (g : Margins q t C A L)
include g

theorem radii {j : ℕ} (hj : j ≤ t.m) : t.r 0 ≤ t.r j ∧ t.r j ≤ t.r t.m := by
  have grow (i : ℕ) (hi : i < t.m) (hp : 0 ≤ t.r i) : t.r i ≤ t.r (i+1) :=
    le_trans (by linarith [mul_le_mul_of_nonneg_right g.one hp]) (g.scale i hi)
  have lo (i : ℕ) (hi : i ≤ t.m) : t.r 0 ≤ t.r i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have h := ih (by omega)
      exact h.trans (grow i hi (g.pos.trans h))
  refine ⟨lo j hj,?_⟩
  induction hj using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ j hj ih => exact (grow j hj (g.pos.trans (lo j hj.le))).trans ih

theorem lower (fit : Fits t C A) (enc : Encloses t C A)
    {j : ℕ} (hj : j < t.m) {D : Mask} (hd : region D ⊆ C (j+1)) :
    temporary D (t.fit j D) (2*t.radius j) ⊆ region (t.lower j D) ∧
    region (t.lower j D) ⊆ C j := by
  apply enc j hj
  rintro y (hy | ⟨x,hx,u,hu,dy⟩)
  · exact Or.inl (hd hy)
  refine Or.inr ⟨x,hd hx,?_⟩
  have err := (fit j hj.le D (.inr ⟨hj,hd⟩) x hx).2 u hu
  have d : dist y u ≤ 2*t.r j := by simpa [Trial.r] using dy
  linarith [dist_triangle y u (A j x),g.pos,(g.radii hj.le).1]

theorem inside (fit : Fits t C A) (enc : Encloses t C A)
    (seeded : region root ⊆ C t.m) {j : ℕ} (hj : j ≤ t.m) :
    region (t.atLevel root j) ⊆ C j := by
  induction hj using Nat.decreasingInduction with
  | self => rwa [t.first]
  | of_succ j hj ih =>
    rw [t.next root hj]
    exact (g.lower fit enc hj ih).2

theorem accept (fit : Fits t C A) (enc : Encloses t C A)
    (seeded : region root ⊆ C t.m) (initial : view (start q) ∈ region root) :
    Pass q (t.build q root) := by
  have safe := fun {j} (hj : j ≤ t.m) => g.inside fit enc seeded hj
  have pos {j} (hj : j ≤ t.m) := g.pos.trans (g.radii hj).1
  have cover {j} (hj : j ≤ t.m) (x) (hx : x ∈ region (t.atLevel root j)) :=
    fit j hj _ (.inl (safe hj)) x hx
  have down {j} (hj : j < t.m) :
      temporary (t.atLevel root (j+1)) (t.fit j (t.atLevel root (j+1))) (2*t.radius j) ⊆
        region (t.atLevel root j) := by
    rw [t.next root hj]
    exact (g.lower fit enc hj (safe hj)).1
  have near {j} (hj : j ≤ t.m) {x y} (h : link (t.build q root) j x y) :
      dist (view y) (A j (view x)) ≤ 2*t.r j := by
    obtain ⟨_,hx,u,hu,dy⟩ := (t.link_iff q root hj (pos hj) x y).mp h
    linarith [dist_triangle (view y) u (A j (view x)),(cover hj _ hx).2 u hu,
      (g.radii hj).1,g.pos]
  have hstep : step q (t.build q root) = t.h q := by rw [step,t.depth,Trial.h]
  have room {x} (hx : domain (t.build q root) 0 x) : ‖x‖ + 1 ≤ (t.R:ℝ) := by
    obtain ⟨v,h⟩ := (t.domain_iff q root (Nat.zero_le _) x).mp hx
    exact g.room x v (safe (Nat.zero_le _) h)
  refine { mass := g.mass, apart := g.apart, launch := ?_, small := ?_,
           room := fun _ hx => room hx, nest := ?_, middle := ?_, double := ?_,
           last := ?_, base := ?_ }
  · rw [t.depth,t.domain_iff q root le_rfl,t.first]
    refine ⟨⟨?_,rfl⟩,initial⟩
    intro i j hij
    change 0 < separation (q.input.p i) (q.input.p j)
    rw [square_eq]
    exact Real.sqrt_pos.mpr (by exact_mod_cast g.apart i j hij)
  · rw [hstep]
    exact g.small
  · rw [t.depth]
    intro j hj x hx
    rw [t.domain_iff q root hj] at hx
    exact (t.domain_iff q root hj.le x).mpr ⟨hx.1,down hj (Or.inl hx.2)⟩
  · rw [t.depth]
    intro j hj x y hx hxy
    have a := ((t.domain_iff q root hj x).mp hx).2
    obtain ⟨vy,b,u,hu,dy⟩ := (t.link_iff q root hj.le (pos hj.le) x y).mp hxy
    obtain ⟨⟨v,hv⟩,err⟩ := fit j hj.le _ (.inr ⟨hj,safe hj⟩) _ a
    refine (t.domain_iff q root hj.le y).mpr ⟨vy,down hj (Or.inr ⟨_,a,v,hv,?_⟩)⟩
    have d := pilot (x := view x) (A := A j) (P := fun _ => v) (Q := fun _ => u)
      (pos hj.le) ((err v hv).trans (by linarith [(g.radii hj.le).1]))
      (((cover hj.le _ b).2 u hu).trans (by linarith [(g.radii hj.le).1])) dy
    simpa [Trial.r] using d
  · rw [t.depth]
    intro j hj x y z hx hxy hyz
    have a := ((t.domain_iff q root hj x).mp hx).2
    obtain ⟨vz,b,_⟩ := (t.link_iff q root hj.le (pos hj.le) y z).mp hyz
    obtain ⟨⟨u,hu⟩,err⟩ := cover hj _ a
    refine (t.link_iff q root hj (pos hj) x z).mpr ⟨vz,a,u,hu,?_⟩
    have left := near hj.le hxy
    have gain := g.gain j hj _ (safe hj a) _ (safe hj.le b)
      (by linarith [(g.radii hj.le).2,pos hj.le])
    apply compose (P := fun _ => u) (pos hj.le) g.one left (near hj.le hyz) gain (g.scale j hj)
    rw [← g.flow j hj _ (safe hj a)]
    exact (err u hu).trans (by linarith [(g.radii hj).1])
  · rw [t.depth]
    intro y hy i
    rw [t.link_iff q root le_rfl (pos le_rfl),t.first] at hy
    obtain ⟨_,_,u,hu,dy⟩ := hy
    obtain ⟨nonempty,err⟩ := fit t.m le_rfl root (.inl seeded) _ initial
    have read := readout_mem (t.fit t.m root) (launch q) (by rwa [launch_eq])
    rw [launch_eq] at read
    let v := EndpointForms.cast (t.build q root).answer
    have dv : dist v (A t.m (view (start q))) ≤ t.r 0 / 8 := err _ read
    have bd : dist (view y) v ≤ 1/(10*2^q.p) := by
      have ratio : (1:ℝ)/(10*2^q.p) = 10*(1/(100*2^q.p)) := by ring
      rw [ratio]
      linarith [dist_triangle (view y) u v,dist_triangle_right u v (A t.m (view (start q))),
        err u hu,g.final,(g.radii le_rfl).1,g.pos]
    exact (Real.dist_eq _ _ ▸ dist_le_pi_dist (view y) v i : |view y i - v i| ≤ _).trans bd
  · intro x y hx vy dy
    have hr := room hx
    obtain ⟨vx,a⟩ := (t.domain_iff q root (Nat.zero_le _) x).mp hx
    obtain ⟨⟨u,hu⟩,err⟩ := cover (Nat.zero_le _) _ a
    refine (t.link_iff q root (Nat.zero_le _) g.pos x y).mpr ⟨vy,a,u,hu,?_⟩
    have tail := (g.small.expansion (step_arc g.small hr)).tail
    let z := view (realStep q.m (t.h q) x)
    have bound : dist (view y) z ≤ t.r 0 / 4 := by
      unfold z
      apply (dist_pi_le_iff (by linarith [g.pos] : 0 ≤ t.r 0 / 4)).mpr
      intro i
      let w := jet q (t.build q root) x (.inl i)
      have a₁ : |w - view y i| ≤ t.r 0 / 8 := (dy (.inl i)).trans g.tail
      have a₂ : |w - view (realStep q.m (t.h q) x) i| ≤ t.r 0 / 8 := by
        apply le_trans _ g.tail
        simp only [w,jet,hstep,view,show (t.build q root).order = t.order from rfl]
        simpa only [← BlockLearn.Cell.coeff_poly,BlockLearn.ulp] using tail (.inl i) t.order
      rw [Real.dist_eq]
      linarith [abs_sub_le (view y i) w (view (realStep q.m (t.h q) x) i),abs_sub_comm w (view y i)]
    have drift : dist (A 0 (view x)) z ≤ t.r 0 / 8 := g.cell x vx (safe (Nat.zero_le _) a)
    linarith [dist_triangle_right (view y) u z,dist_triangle u (A 0 (view x)) z,err u hu,g.pos]

theorem singleton (fit : Fits t C A) (enc : Encloses t C A)
    (initial : view (start q) ∈ C t.m) : Pass q (t.build q (seed (launch q))) := by
  apply g.accept fit enc
  · intro x hx
    rwa [(seed_iff _ _).mp hx,launch_eq]
  · exact (seed_iff ..).mpr (launch_eq q).symm

end Margins
end ThreeBody.EndpointDiscovery

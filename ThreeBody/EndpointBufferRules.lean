module

public import ThreeBody.EndpointRobustSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-121. Simultaneous metric margins. Domain centers are existential;
link centers must work for *all* nearby old starts and ends. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Buffer
open BlockArc BlockCheck BlockLearn EndpointDomain
open EndpointRelation (start)

abbrev Domains := ℕ → Z → Prop
abbrev Links := ℕ → Z → Z → Prop

def readout (q : Query) (z : Answer) (y : Z) :=
  ∀ i, |y (.inl i) - (z i:ℝ)| ≤ 1/(10*2^q.p)

def near (A : Z → Prop) (e : ℝ) (x : Z) := ∃ a, A a ∧ dist x a ≤ e
def pair (B : Z → Z → Prop) (e : ℝ) (x y : Z) :=
  ∃ a b, B a b ∧ dist x a ≤ e ∧ dist y b ≤ e

theorem size_dist (x y : Z) : ‖x‖ ≤ dist x y + ‖y‖ := by
  rw [dist_eq_norm]
  exact norm_le_norm_sub_add x y

structure Chain (q : Query) (z : Answer) (m : ℕ) (D : Domains) (S : Links) : Prop where
  launch : D m (start q)
  nest : ∀ j < m, ∀ x, D (j+1) x → D j x
  middle : ∀ j < m, ∀ x y, D (j+1) x → S j x y → D j y
  join : ∀ j < m, ∀ x y w, D (j+1) x → S j x y → S j y w → S (j+1) x w
  last : ∀ y, S m (start q) y → readout q z y

def cell (q : Query) (m r t : ℕ) (x y : Z) :=
  ∀ i, |(∑ l ∈ Finset.range (t+1), MvPolynomial.eval x
    (Cell.poly q.m (q.T/2^m) l i)) - y i| ≤ (2:ℝ)^r * ulp t

/-- Section 14 with the allowed predicates fixed to the closed metric
neighborhoods (with a witnessing center) of the targets. -/
structure Joint (q : Query) (z : Answer) (m r t : ℕ) (e : ℝ)
    (A : Domains) (B : Links) : Prop where
  safe : Cell.Safe q.m (q.T/2^m) (2^r)
  boxD : ∀ j x, A j x → ‖x‖ ≤ 2^r
  boxS : ∀ j x y, B j x y → ‖x‖ ≤ 2^r ∧ ‖y‖ ≤ 2^r
  launch : A m (start q)
  room : ∀ x, valid x → near (A 0) e x → ‖x‖+1 ≤ 2^r
  nest : ∀ j < m, ∀ x, valid x → near (A (j+1)) e x → A j x
  middle : ∀ j < m, ∀ x y, valid x → valid y → near (A (j+1)) e x →
    pair (B j) e x y → A j y
  join : ∀ j < m, ∀ x y w, valid x → valid y → valid w → near (A (j+1)) e x →
    pair (B j) e x y → pair (B j) e y w → B (j+1) x w
  base : ∀ x y, valid x → near (A 0) e x → valid y → cell q m r t x y → B 0 x y
  last : ∀ y, valid y → pair (B m) e (start q) y → readout q z y

variable {q : Query} {z : Answer} {m r t : ℕ} {D : Domains} {S : Links}

theorem Chain.down (c : Chain q z m D S) {j : ℕ} (hj : j ≤ m) {x : Z} (hx : D j x) :
    D 0 x := by
  induction j with
  | zero => exact hx
  | succ j ih => exact ih (by omega) (c.nest j hj x hx)

def inside (D : Domains) (m : ℕ) (w : ℕ → ℝ) : Domains :=
  fun j x => j ≤ m ∧ near (D j) (w j) x

def across (D : Domains) (S : Links) (r : ℕ) (w : ℕ → ℝ) : Links :=
  fun j x y => ‖x‖ ≤ 2^r ∧ ‖y‖ + w j ≤ 2^r ∧
    ∀ u v, D j u → dist x u ≤ w j → valid v → dist y v ≤ w j → S j u v

theorem thicken (c : Chain q z m D S)
    (safe : Cell.Safe q.m (q.T/2^m) (2^r))
    (room : ∀ x, D 0 x → ‖x‖+2 ≤ 2^r)
    (w : ℕ → ℝ) (e : ℝ) (pos : ∀ j, 0 ≤ w j) (ep : 0 ≤ e)
    (small : ∀ j, w j + e ≤ 1) (drop : ∀ j ≤ m, w (j+1) + 2*e ≤ w j)
    (floor : e ≤ w m)
    (base : ∀ x y u v, D 0 u → dist x u ≤ w 0 + e → cell q m r t x y →
      valid v → dist y v ≤ w 0 → S 0 u v)
    (bound : ∀ x y u, D 0 u → dist x u ≤ w 0 + e → cell q m r t x y →
      ‖y‖ + w 0 ≤ 2^r) :
    Joint q z m r t e (inside D m w) (across D S r w) := by
  have size (j x) (hj : j ≤ m) (hx : near (D j) (w j + e) x) : ‖x‖+1 ≤ 2^r := by
    obtain ⟨a,ha,d⟩ := hx
    linarith [size_dist x a, room a (c.down hj ha), small j]
  have widen (j x) (hx : near (inside D m w j) e x) : near (D j) (w j + e) x := by
    obtain ⟨a,⟨_,u,hu,d⟩,b⟩ := hx
    exact ⟨u,hu,by linarith [dist_triangle x a u]⟩
  have lower (j) (hj : j < m) (x) (hx : near (inside D m w (j+1)) e x) :
      near (D (j+1)) (w j) x := by
    obtain ⟨u,hu,d⟩ := widen _ _ hx
    exact ⟨u,hu,by linarith [drop j hj.le]⟩
  have usePair (j) (hj : j ≤ m) (x y u v) (h : pair (across D S r w j) e x y)
      (hu : D j u) (dx : dist x u ≤ w (j+1)) (hv : valid v) (dy : dist y v ≤ w (j+1)) :
      S j u v := by
    obtain ⟨a,b,⟨_,_,use⟩,da,db⟩ := h
    apply use _ _ hu _ hv
    · linarith [dist_triangle b y v,dist_comm y b,drop j hj]
    · linarith [dist_triangle a x u,dist_comm x a,drop j hj]
  refine ⟨safe,?_,?_,⟨le_rfl,_,c.launch,by simpa using pos m⟩,?_,?_,?_,?_,?_,?_⟩
  · rintro j x ⟨hj,a,ha,d⟩
    linarith [size j x hj ⟨a,ha,by linarith⟩]
  · rintro j x y ⟨b,d,_⟩
    exact ⟨b,by linarith [pos j]⟩
  · exact fun x _ hx => size 0 x (Nat.zero_le _) (widen _ _ hx)
  · intro j hj x _ hx
    obtain ⟨u,hu,d⟩ := lower j hj x hx
    exact ⟨hj.le,u,c.nest j hj u hu,d⟩
  · intro j hj x y _ vy hx h
    obtain ⟨a,⟨_,u,hu,d⟩,da⟩ := hx
    obtain ⟨b,f,⟨_,_,use⟩,db,df⟩ := h
    -- The domain center and the link center each cost one e.
    have dx : dist b u ≤ w j := by
      linarith [dist_triangle b x u,dist_triangle x a u,dist_comm x b,drop j hj.le]
    have dy : dist f y ≤ w j := by linarith [dist_comm y f,drop j hj.le,pos (j+1)]
    have old := use _ _ (c.nest j hj _ hu) dx vy dy
    exact ⟨hj.le,y,c.middle j hj u y hu old,by simpa using pos j⟩
  · intro j hj x y v _ vy _ hx h g
    refine ⟨by linarith [size _ _ hj (widen _ _ hx)],?_,?_⟩
    · obtain ⟨a,b,⟨_,endb,_⟩,_,db⟩ := g
      linarith [size_dist v b,drop j hj.le]
    intro u f hu dx vf df
    have left := usePair j hj.le x y u y h (c.nest j hj _ hu) dx vy (by simpa using pos (j+1))
    exact c.join j hj u y f hu left (usePair j hj.le y v y f g
      (c.middle j hj u y hu left) (by simpa using pos (j+1)) vf df)
  · intro x y _ hx _ test
    have a := widen 0 x hx
    obtain ⟨u,hu,d⟩ := a
    exact ⟨by linarith [size _ _ (Nat.zero_le m) ⟨u,hu,d⟩],bound x y u hu d test,
      fun b v hb db vv dv => base _ _ _ _ hb (by linarith) test vv dv⟩
  · rintro y vy ⟨a,b,⟨_,_,use⟩,da,db⟩
    exact c.last _ (use _ _ c.launch (by linarith [dist_comm a (start q)]) vy
      (by linarith [dist_comm b y]))

end ThreeBody.EndpointDiscovery.Buffer

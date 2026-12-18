module

public import ThreeBody.EndpointTicket
public import ThreeBody.EndpointWitness
public import ThreeBody.EndpointForms
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-113. Compile the two-sided local witness to rational signs.
The same finite ticket works for all sufficiently small signed dates. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointCompile
open BlockArc BlockCheck EndpointTicket EndpointWitness EndpointReadout
open Metric Set MvPolynomial

def chart (q : Query) : ChartData
  | .inl (.inl (i,k)) => .rat (q.x i k)
  | .inl (.inr (i,k)) => .add (.rat (q.v i k))
      (if (i,k) = (0,0) then .add .s (.mul .s .t) else .t)
  | .inr e => .inv (.root (.rat (q.square (left e) (right e))))

variable {q : Query}

theorem chart_eq (apart : ∀ i j, i ≠ j → 0 < q.square i j) :
    (∀ u i, (chart q i).safe u) ∧ extend (chart q) = surface (EndpointRelation.start q) ∧
    start (chart q) = change (EndpointRelation.start q) := by
  have gap (e : Body) : 0 < (q.square (left e) (right e):ℝ) := by
    exact_mod_cast apart (left e) (right e) (by fin_cases e <;> decide)
  have root (e : Body) :
      Complex.sqrt (q.square (left e) (right e):ℂ) =
        ↑(separation (q.input.p (left e)) (q.input.p (right e))) := by
    rw [square_eq,Real.sqrt_eq_rpow,Complex.ofReal_cpow (gap e).le]
    simp [Complex.sqrt]
  have eq : extend (chart q) = surface (EndpointRelation.start q) := by
    funext u i
    rcases i with (⟨i,k⟩|⟨i,k⟩)|e
    · simp [extend,chart,Expr.val,surface,change,EndpointRelation.start,graph,physical,Query.input]
    · by_cases h : (i,k) = ((0,0) : Body × Body)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        simp [extend,chart,Expr.val,surface,change,EndpointRelation.start,graph,physical,Query.input]
      · simp [extend,chart,Expr.val,surface,change,EndpointRelation.start,graph,physical,Query.input,h]
    · simp [extend,chart,Expr.val,surface,change,EndpointRelation.start,graph,root]
  refine ⟨?_,eq,?_⟩
  · rintro u ((⟨i,k⟩|⟨i,k⟩)|e)
    · trivial
    · simp only [chart,Expr.safe]; split <;> simp [Expr.safe]
    · have ne := (Real.sqrt_pos.mpr (gap e)).ne'
      simp [chart,Expr.safe,Expr.val,root,square_eq,ne,gap e]
  · funext s t i
    simp [start,eq,EndpointWitness.real]

def band (w : ℚ) : EndpointRelation.Form :=
  [EndpointForms.box w fun i : Coord => X (Sum.inl i) - X (Sum.inr i)]

theorem band_iff (w : ℚ) (hw : 0 ≤ (w:ℝ)) (x y : Z) :
    EndpointRelation.holds (band w) x y ↔ dist x y ≤ (w:ℝ) := by
  simp only [EndpointRelation.holds,band,List.mem_singleton,exists_eq_left,
    EndpointForms.box_iff,dist_pi_le_iff hw,map_sub,map_X,eval_X,Real.dist_eq]
  rfl

def pack (n o : ℕ) (R r d ε η : ℚ) : Data :=
  let M := 81+4*R
  let b := 1/(18*M)
  { n := n
    layers := fun j => ⟨band (3*((n:ℚ)-j.val)+2),band (3*((n:ℚ)-j.val)+1),
      band (2^j.val*η),b^j.val,M*b^j.val⟩
    R := R, order := o, L := 3, h := b^(n+1)
    num := X, den := 1, law := 0, K := 0
    r := r, d := d, noise := ε, answer := 1 }

variable {n o : ℕ} {R r d ε η : ℚ}

theorem compile {z : Z} {m : Body → ℚ} {T : ℚ} {p : ℕ}
    {large : 81 ≤ 81 + 4*(R:ℝ)} (he : 0 < (η:ℝ))
    (ok : Check (trial (scales n _ large) z η R o) m T (change z) (surface z)
      velocity r d ε 1 p) :
    let c := pack n o R r d ε η
    ∃ b : Budget c, Tests (record c z b) m T (change z) (surface z)
      velocity c.r c.d c.noise c.answer p := by
  let c := pack n o R r d ε η
  let s := scales n _ large
  let a := trial s z η R o
  have rad (j) (hj : j ≤ n) : radius c j = s.r j := by
    simp [radius,layer,c,pack,min_eq_left hj,s,scales]
  have bd (j) (hj : j ≤ n) : bound c j = s.B j := by
    simp [bound,layer,c,pack,min_eq_left hj,s,scales]
  have l : (c.L:ℝ) = s.L := by simp [c,pack,s,scales]
  have h : (c.h:ℝ) = s.h := by simp [c,pack,s,scales]
  have budget : Budget c := by
    refine ⟨l.symm ▸ s.pos,?_,?_,?_,?_⟩
    · intro j hj; rw [rad j hj,bd j hj,h]; exact s.probe j hj
    · intro j hj; rw [rad j hj.le,bd j hj.le,rad _ hj]; exact s.left j hj
    · intro j hj; rw [rad j hj.le,bd j hj.le,rad _ hj,l]; exact s.right j hj
    · intro j hj; rw [l,rad _ hj,bd _ hj]; exact s.next j hj
  let t := record c z budget
  have outer (j) (hj : j ≤ n) : t.outer j = a.outer j := by
    ext x
    have w : 0 ≤ ((3*((n:ℚ)-j)+2 : ℚ):ℝ) := by
      push_cast; linarith [Nat.cast_le (α := ℝ) |>.mpr hj]
    simp only [t,record,c,pack,layer,min_eq_left hj,Set.mem_ofPred_eq,band_iff _ w,a,trial,mem_closedBall]
    push_cast; rfl
  have inner (j) (hj : j ≤ n) : t.inner j = a.inner j := by
    ext x
    have w : 0 ≤ ((3*((n:ℚ)-j)+1 : ℚ):ℝ) := by
      push_cast; linarith [Nat.cast_le (α := ℝ) |>.mpr hj]
    simp only [t,record,c,pack,layer,min_eq_left hj,Set.mem_ofPred_eq,band_iff _ w,a,trial,mem_closedBall]
    push_cast; rfl
  have link (j) (hj : j ≤ n) : t.link j = a.link j := by
    funext x y
    have w : 0 ≤ ((2^j*η : ℚ):ℝ) := by push_cast; positivity
    simp [t,record,c,pack,layer,min_eq_left hj,band_iff _ w,a,trial]
  have num : t.num = a.num := by funext i; simp [t,record,c,pack,a,trial]
  have den : t.den = a.den := by simp [t,record,c,pack,a,trial]
  have law : t.law = a.law := by simp [t,record,c,pack,a,trial]
  have cor : t.correct = a.correct := by unfold EndpointFlight.Record.correct; rw [num,den]
  have ext : t.extend = a.extend := by unfold EndpointFlight.Record.extend; rw [num,den]
  have jet : t.jet m T = a.jet m T := by unfold EndpointFlight.Record.jet; rw [cor]; rfl
  have lh : t.scales.h = a.scales.h := h
  have ll : t.scales.L = a.scales.L := l
  have r0 : t.scales.r 0 = a.scales.r 0 := rad _ (Nat.zero_le _)
  have rn : t.scales.r n = a.scales.r n := rad _ le_rfl
  have g := ok.flight.gates
  have gates : EndpointDisk.Gates n t.scales t.outer t.inner t.link := by
    constructor
    · intro j hj; rw [inner j hj,outer j hj]; exact g.inside j hj
    · intro j hj; rw [outer _ hj,inner j hj.le]; exact g.nest j hj
    · intro j hj; rw [outer _ hj,inner j hj.le,link j hj.le]; exact g.mid j hj
    · intro j hj; rw [outer _ hj,link j hj.le,link _ hj]; exact g.join j hj
    · intro j hj; rw [inner j hj,outer j hj,lh]; exact g.room j hj
    · intro j hj; rw [inner j hj,link j hj,lh,ll]; exact g.pairs j hj
  have pass : EndpointFlight.Pass t m T := by
    refine ⟨ok.flight.mass,ok.flight.safe,gates,?_,?_,?_,?_,?_⟩
    · change 4*(R:ℝ) ≤ bound c 0
      rw [bd _ (Nat.zero_le _)]; exact ok.flight.cap
    · rw [outer _ (Nat.zero_le _),r0,den,ext]; exact ok.flight.room
    · rw [outer _ (Nat.zero_le _),jet,link _ (Nat.zero_le _)]; exact ok.flight.base
    · rw [outer _ (Nat.zero_le _),law,cor]; exact ok.flight.fixed
    · have eq : t.K = a.K := by simp [t,record,c,pack,a,trial]
      rw [law,eq]; exact ok.flight.preserve
  refine ⟨budget,pass,ok.pos,ok.small,ok.short,?_,ok.real,?_,?_,?_⟩
  · change MapsTo (surface z) (closedBall 0 (4*(d:ℝ)))
      (closedBall (Chart.embed (change z 0 0)) (t.scales.r n))
    rw [rn]; exact ok.room
  · intro u v hu hv
    change change z u v ∈ t.outer n ∧ _ ∧ eval (change z u v) t.law = 0
    rw [outer _ le_rfl,law]; exact ok.patch u v hu hv
  · intro x y w u
    have eq := link n le_rfl
    exact fun hx hy hw hu => ok.samples x y w u (eq ▸ hx) (eq ▸ hy) (eq ▸ hw) (eq ▸ hu)
  · change (ε:ℝ) + variation (bound c n) d r ≤ 1/2^p
    rw [bd _ le_rfl]; exact ok.cost

theorem local_ticket (q : Query) (mass : ∀ i, 0 < q.m i)
    (apart : ∀ i j, i ≠ j → 0 < q.square i j) (n : ℕ) :
    ∃ (c : Data) (δ : ℝ), c.n = n ∧ c.answer = 1 ∧ 0 < δ ∧
      ∀ T : ℚ, |(T:ℝ)| < δ → Pass c {q with T := T} (chart q) velocity := by
  have v : EndpointDomain.valid (EndpointRelation.start q) := by
    refine ⟨fun i j ne => ?_,rfl⟩
    change 0 < separation (q.input.p i) (q.input.p j)
    rw [square_eq]; exact Real.sqrt_pos.mpr (by exact_mod_cast apart i j ne)
  obtain ⟨R,r,d,ε,η,o,large,δ,he,hδ,works⟩ := local_check mass v q.p n
  obtain ⟨safe,ext,init⟩ := chart_eq apart
  refine ⟨pack n o R r d ε η,δ,rfl,rfl,hδ,fun T ht => ?_⟩
  obtain ⟨b,tests⟩ := compile he (works T ht)
  rw [← ext,← init] at tests
  exact ⟨b,by rw [init,zero]; rfl,fun z _ => safe z,tests⟩

/-- No certificate, analytic estimate or ordinary solution in the
premises. The velocity chart has first component `v₀₀+s+s*t`; the
other components receive `t`. Its mixed derivative starts at one. -/
theorem certified_family (q : Query) (mass : ∀ i, 0 < q.m i)
    (apart : ∀ i j, i ≠ j → 0 < q.square i j) (n : ℕ) :
    ∃ (c : Data) (δ : ℝ), c.n = n ∧ c.answer = 1 ∧ 0 < (c.r:ℝ) ∧ 0 < δ ∧
      ∀ T : ℚ, |(T:ℝ)| < δ → Pass c {q with T := T} (chart q) velocity ∧
      ∃ g : ℝ → ℝ → ℝ,
        (∀ s t, |s| ≤ (c.r:ℝ) → |t| ≤ (c.r:ℝ)^2 →
          ∃ x v, Spatial.Clip.Arc
              (EndpointFlight.input q.m (change (EndpointRelation.start q) s t)) x v T ∧
            (∀ y u, Spatial.Clip.Arc
              (EndpointFlight.input q.m (change (EndpointRelation.start q) s t)) y u T →
              ∀ τ ∈ uIcc 0 (T:ℝ), x τ = y τ ∧ v τ = u τ) ∧
            g s t = v T 0 0) ∧
        Smooth g c.r ∧ |1 - EndpointReadout.mixed g| ≤ 1/2^q.p := by
  obtain ⟨c,δ,depth,answer,hδ,pass⟩ := local_ticket q mass apart n
  have hr := (pass 0 (by simpa)).tests.pos
  refine ⟨c,δ,depth,answer,hr,hδ,fun T ht => ⟨pass T ht,?_⟩⟩
  obtain ⟨_,_,le,g,sol,diff,err⟩ := EndpointTicket.sound (pass T ht)
  rw [(chart_eq apart).2.2] at sol
  rw [answer,Rat.cast_one] at err
  exact ⟨g,sol,fun s t hs ht => diff s t (hs.trans_le le) (ht.trans_le le),err⟩

end ThreeBody.EndpointCompile

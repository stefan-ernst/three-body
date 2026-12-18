module

public import ThreeBody.EndpointReserve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-116. A complete signed four-value program. The center scan
precedes all nearby calls; it computes the admissible probe size. -/
@[expose] public section
namespace ThreeBody.EndpointStencil
open BlockArc BlockCheck EndpointPlane EndpointReadout Metric Set
open EndpointSquare (Plan)
open Chart (embed)

def disk (a : Plan) (D : ℚ) := width D * a.reserve / (16*D)
def half (p : ℕ) : ℚ := 1/(2*2^p)
def length (a : Plan) (D : ℚ) (p : ℕ) := (disk a D)^3 * half p

variable {q : Query} {a : Plan} {D : ℚ} {u v : Axes}

theorem scales (ok : a.Test q) (fits : Fits q u v D) (p : ℕ) :
    let d := disk a D
    let r := length a D p
    0 < r ∧ r ≤ d ∧ d ≤ 1 ∧ 4*d < width D ∧
      2*D/width D*(4*d) ≤ a.reserve := by
  have hp : 0 < D := zero_lt_one.trans_le fits.1
  have hR : 1 ≤ a.R := by rw [Plan.R]; linarith [ok.2.2.1]
  have he : 0 < a.reserve := by exact_mod_cast Plan.reserve_pos ok
  have cap : a.reserve ≤ 1 := by
    unfold Plan.reserve
    rw [div_le_one (by positivity)]
    linarith [one_le_pow₀ (show (1:ℚ) ≤ 8*a.R by linarith) (n := a.N)]
  have hw : 0 < width D := by unfold width; positivity
  have sm : width D < 1 := by exact_mod_cast fits.width_lt
  have hd : 0 < disk a D := by unfold disk; positivity
  have near : 4 * disk a D < width D := by
    unfold disk
    field_simp
    linarith [fits.1]
  have le : disk a D ≤ 1 := by linarith
  have h : half p ≤ 1 := by
    unfold half; rw [div_le_one (by positivity)]
    linarith [one_le_pow₀ (show (1:ℚ) ≤ 2 by decide) (n := p)]
  refine ⟨by unfold length half; positivity,?_,le,near,?_⟩
  · exact (mul_le_of_le_one_right (by positivity) h).trans
      (pow_le_of_le_one hd.le le (by decide : 3 ≠ 0))
  · unfold disk; field_simp; norm_num

def Fine (r : ℚ) (p b : ℕ) := 4*(1/(2:ℚ)^b) ≤ r^3 * half p

instance (r : ℚ) (p b : ℕ) : Decidable (Fine r p b) := by unfold Fine; infer_instance

theorem enough {r : ℚ} (hr : 0 < r) (p : ℕ) : ∃ b, Fine r p b := by
  have h : 0 < r^3 * half p := by unfold half; positivity
  obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt (4/(r^3 * half p)) (by norm_num : (1:ℚ) < 2)
  exact ⟨b,by
    unfold Fine
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),mul_comm]
    exact ((div_lt_iff₀ h).mp hb).le⟩

/-- For a fixed center plan the radius scales as `2⁻ᵖ`, hence the
area costs three bits per extra output bit. This bounds the actual
precision requested of the value searches, not their work. -/
theorem sample_bits (ok : a.Test q) (fits : Fits q u v D) (p : ℕ) :
    Nat.find (enough (scales ok fits p).1 p) ≤
      Nat.find (enough (scales ok fits 0).1 0) + 4*p := by
  let b := Nat.find (enough (scales ok fits 0).1 0)
  have h : 4*(1/(2:ℚ)^b) ≤ (length a D 0)^3 * half 0 :=
    Nat.find_spec (enough (scales ok fits 0).1 0)
  apply Nat.find_min'
  change 4*(1/(2:ℚ)^(b+4*p)) ≤ (length a D p)^3 * half p
  have eq : half p = half 0 / 2^p := by rw [half,half,pow_zero,mul_one,div_div]
  have len : length a D p = length a D 0 / 2^p := by
    rw [length,length,eq,mul_div_assoc]
  rw [pow_add,mul_comm 4 p,pow_mul,len,eq,div_pow,div_mul_div_comm,
    ← pow_succ,← div_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (by positivity)

def diff (r : ℚ) (x y z w : Answer) : Answer :=
  fun i => ((x i-y i)-(z i-w i))/r^3

def four (q : Query) (u v : Axes) (r : ℚ) (b : ℕ) : Option Answer := do
  let x ← EndpointSquare.run (probe q u v r (r^2) b)
  let y ← EndpointSquare.run (probe q u v r 0 b)
  let z ← EndpointSquare.run (probe q u v 0 (r^2) b)
  let w ← EndpointSquare.run (probe q u v 0 0 b)
  return diff r x y z w

def after (q : Query) (u v : Axes) (p : ℕ) (a : {a : Plan // a.Test q}) : Option Answer :=
  let h := large a.property.2.1 u v
  let D : ℚ := Nat.find h
  let r := length a.val D p
  let b := Nat.find (enough (scales a.property (Nat.find_spec h) p).1 p)
  four q u v r b

def run (q : Query) (u v : Axes) : Option Answer :=
  let c := {q with p := 0}
  (EndpointSquare.scan c 0).bind (after c u v q.p)

noncomputable section

def value (a : Plan) (q : Query) (u v : Axes) (i : Physical) (z : Plane) :=
  a.imageAt q a.N (lift q u v z) (.inl i)

def Patch (q : Query) (u v : Axes) (g : Physical → ℝ → ℝ → ℝ) (d : ℝ) :=
  ∀ s t, |s| ≤ d → |t| ≤ d →
    ∃ x w, Spatial.Clip.Arc (EndpointPlane.launch q u v s t) x w q.T ∧
      ∀ i, g i s t = physical (x q.T) (w q.T) i

theorem patch (ok : a.Test q) (fits : Fits q u v D) :
    let d := (disk a D:ℝ)
    let f := value a q u v
    Patch q u v (fun i => read (f i)) d ∧
    ∀ i, AnalyticOnNhd ℂ (f i) (closedBall 0 (4*d)) ∧
      ∀ z ∈ closedBall (0 : Plane) (4*d), ‖f i z - f i 0‖ ≤ 1 := by
  let d : ℝ := disk a D
  have sc := scales ok fits 0
  have hd : 0 < d := by unfold d; exact_mod_cast sc.1.trans_le sc.2.1
  have hw : 4*d < (width D:ℝ) := by unfold d; exact_mod_cast sc.2.2.2.1
  have cost : 2*(D:ℝ)/(width D:ℝ)*(4*d) ≤ (a.reserve:ℝ) := by
    simpa using (Rat.cast_le (K := ℝ)).mpr sc.2.2.2.2
  let K := lift q u v
  have zero : K 0 = embed (EndpointRelation.start q) := by
    have z : point 0 0 = 0 := by simp [point]
    have e := (fits.real (s := 0) (t := 0) (by rw [z,norm_zero]; linarith)).2
    simpa only [K,z,launch_zero,EndpointRelation.start] using e
  have near (z : Plane) (hz : ‖z‖ ≤ 4*d) :
      dist (K z) (embed (EndpointRelation.start q)) ≤ (a.reserve:ℝ) := by
    rw [← zero]
    have h := schwarz (f := K) (x := 0) (R := width D) (y := z)
      (fun w e => (fits.hol (mem_ball_zero_iff.mp e).le).1.differentiableAt.differentiableWithinAt)
      (fun w e => (fits.hol (mem_ball_zero_iff.mp e).le).2)
      (by rw [dist_zero_right]; exact hz.trans_lt hw)
    rw [dist_zero_right] at h
    have dp := fits.pos
    have wp : 0 < (width D:ℝ) := by linarith
    exact h.trans ((mul_le_mul_of_nonneg_left hz (by positivity)).trans cost)
  constructor
  · intro s t hs ht
    have small : ‖point s t‖ ≤ 4*d := by
      simp only [point,Prod.norm_def,Complex.norm_real,Real.norm_eq_abs,max_le_iff]
      constructor <;> linarith
    obtain ⟨good,real⟩ := fits.real (small.trans hw.le)
    have e := near _ small
    unfold K at e
    rw [real] at e
    obtain ⟨x,w,arc,last⟩ := Plan.endpoint ok good e
    refine ⟨x,w,arc,fun i => ?_⟩
    change (a.imageAt q a.N (lift q u v (point s t)) (.inl i)).re = _
    rw [real,last,Chart.embed_apply,Complex.ofReal_re]
    rfl
  intro i
  constructor
  · intro z hz
    have h := mem_closedBall_zero_iff.mp hz
    exact analyticAt_pi_iff.mp ((Plan.analytic ok (near z h)).comp
      (fits.hol (h.trans hw.le)).1) (.inl i)
  · intro z hz
    have b := Plan.near ok (near z (mem_closedBall_zero_iff.mp hz)) a.N le_rfl
    have e : a.imageAt q a.N (K 0) = embed (a.center q a.N) := by
      rw [zero,Plan.imageAt,PredictionTarget.iterate_real]; rfl
    rw [← e,dist_eq_norm] at b
    exact (norm_le_pi_norm (a.imageAt q a.N (K z) - a.imageAt q a.N (K 0)) (.inl i)).trans
      (b.trans (by norm_num))

private theorem sample {d : ℝ} {g : Physical → ℝ → ℝ → ℝ} (h : Patch q u v g d)
    (b : ℕ) (s t : ℚ) (hs : |(s:ℝ)| ≤ d) (ht : |(t:ℝ)| ≤ d) :
    ∃ z, EndpointSquare.run (probe q u v s t b) = some z ∧
      ∀ i, |(z i:ℝ) - g i s t| ≤ 1/2^b := by
  obtain ⟨x,w,arc,eq⟩ := h s t hs ht
  rw [← probe_eq q u v s t b] at arc
  obtain ⟨z,out⟩ := EndpointSquare.complete (probe q u v s t b) ⟨x,w,arc⟩
  obtain ⟨y,l,f,_,bd⟩ := EndpointSquare.sound out
  obtain ⟨ex,ev⟩ := arc.unique f right_mem_uIcc
  refine ⟨z,out,fun i => ?_⟩
  rw [eq,ex,ev,abs_sub_comm,← Real.sqrt_sq_eq_abs]
  exact (Real.sqrt_le_sqrt (Finset.single_le_sum
    (f := fun j => (physical (y q.T) (l q.T) j - (z j:ℝ))^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))).trans bd

theorem readout (ok : a.Test q) (fits : Fits q u v D) {p b : ℕ}
    (fine : Fine (length a D p) p b) :
    ∃ z, four q u v (length a D p) b = some z ∧
      ∀ i, Smooth (read (value a q u v i)) (disk a D) ∧
        |(z i:ℝ) - EndpointReadout.mixed (read (value a q u v i))| ≤ 1/2^p := by
  let r := length a D p
  let d : ℝ := disk a D
  obtain ⟨pos,short,unit,_⟩ := scales ok fits p
  have hr : 0 < (r:ℝ) := by unfold r; exact_mod_cast pos
  have le : (r:ℝ) ≤ d := by unfold r d; exact_mod_cast short
  have small : (r:ℝ) ≤ 1 := by unfold r; exact_mod_cast short.trans unit
  have hd := hr.trans_le le
  have h0 : |((0:ℚ):ℝ)| ≤ d := by simpa using hd.le
  have h1 : |(r:ℝ)| ≤ d := by rwa [abs_of_pos hr]
  have h2 : |((r^2:ℚ):ℝ)| ≤ d := by rw [Rat.cast_pow,abs_of_nonneg (sq_nonneg _)]; nlinarith
  obtain ⟨h,hol⟩ := patch ok fits
  obtain ⟨x,hx,ex⟩ := sample h b r (r^2) h1 h2
  obtain ⟨y,hy,ey⟩ := sample h b r 0 h1 h0
  obtain ⟨z,hz,ez⟩ := sample h b 0 (r^2) h0 h2
  obtain ⟨w,hw,ew⟩ := sample h b 0 0 h0 h0
  refine ⟨diff r x y z w,?_,fun i => ?_⟩
  · change four q u v r b = _
    simp [four,hx,hy,hz,hw]
  have noise : 4*(1/(2:ℝ)^b) ≤ (r:ℝ)^3 * (half p:ℝ) := by
    simpa using (Rat.cast_le (K := ℝ)).mpr (show 4*(1/(2:ℚ)^b) ≤ r^3*half p from fine)
  have corners : |(r:ℝ)^3 * (diff r x y z w i:ℝ) - delta (read (value a q u v i)) r| ≤
      (r:ℝ)^3 * (half p:ℝ) := by
    have X := abs_le.mp (ex i)
    have Y := abs_le.mp (ey i)
    have Z := abs_le.mp (ez i)
    have W := abs_le.mp (ew i)
    simp only [Rat.cast_pow,Rat.cast_zero] at X Y Z W
    rw [diff,Rat.cast_div,Rat.cast_pow,mul_div_cancel₀ _ (by positivity)]
    simp only [Rat.cast_sub,delta,abs_le]
    constructor <;> linarith
  obtain ⟨s,e⟩ := estimate hd hr small le (hol i).1 (hol i).2 corners
  refine ⟨s,e.trans ?_⟩
  have size : (r:ℝ) = d^3 * (half p:ℝ) := by simp [r,length,d]
  have cost : variation 1 d r = (half p:ℝ) := by
    rw [variation,size]; field_simp
  change (half p:ℝ) + variation 1 d r ≤ _
  rw [cost]; unfold half; push_cast; exact le_of_eq (by ring)

theorem representation (q : Query) (u v : Axes) (ord : (q.T:ℝ) ∈ Spatial.Clip.domain q.input) :
    ∃ (d : ℝ) (g : Physical → ℝ → ℝ → ℝ), 0 < d ∧ Patch q u v g d ∧
      (∀ i, Smooth (g i) d) ∧
      ∀ p, ∃ z, run {q with p := p} u v = some z ∧
        ∀ i, |(z i:ℝ) - EndpointReadout.mixed (g i)| ≤ 1/2^p := by
  let c := {q with p := 0}
  obtain ⟨z,ret⟩ := EndpointSquare.complete c ord
  obtain ⟨a,found,_⟩ := Option.map_eq_some_iff.mp ret
  let h := large a.property.2.1 u v
  let D : ℚ := Nat.find h
  have fits : Fits c u v D := Nat.find_spec h
  let g := fun i => read (value a.val c u v i)
  have all (p : ℕ) : ∃ z, run {q with p := p} u v = some z ∧
      ∀ i, Smooth (g i) (disk a.val D) ∧
        |(z i:ℝ) - EndpointReadout.mixed (g i)| ≤ 1/2^p := by
    change ∃ z, (EndpointSquare.scan c 0).bind (after c u v p) = some z ∧ _
    rw [found,Option.bind_some]
    exact readout a.property fits (Nat.find_spec (enough (scales a.property fits p).1 p))
  have sc := scales a.property fits 0
  obtain ⟨_,_,smooth⟩ := all 0
  refine ⟨disk a.val D,g,?_,(patch a.property fits).1,fun i => (smooth i).1,fun p => ?_⟩
  · exact_mod_cast sc.1.trans_le sc.2.1
  obtain ⟨w,hw,err⟩ := all p
  exact ⟨w,hw,fun i => (err i).2⟩

theorem exact_domain (q : Query) (u v : Axes) :
    (∃ z, run q u v = some z) ↔ (q.T:ℝ) ∈ Spatial.Clip.domain q.input := by
  constructor
  · rintro ⟨z,ok⟩
    obtain ⟨a,_,_⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨x,w,arc,_⟩ := Plan.sound a.property
    exact ⟨x,w,arc⟩
  · intro ord
    obtain ⟨_,_,_,_,_,all⟩ := representation q u v ord
    obtain ⟨z,hz,_⟩ := all q.p
    exact ⟨z,hz⟩

/-- A return at any precision identifies a single physical map and
its actual derivatives. The same map works at all higher precisions. -/
theorem sound {z : Answer} (ok : run q u v = some z) :
    ∃ (d : ℝ) (g : Physical → ℝ → ℝ → ℝ), 0 < d ∧ Patch q u v g d ∧
      (∀ i, Smooth (g i) d) ∧
      (∀ i, |(z i:ℝ) - EndpointReadout.mixed (g i)| ≤ 1/2^q.p) ∧
      ∃ y : ℕ → Answer, (∀ p, run {q with p := p} u v = some (y p)) ∧
        ∀ i, Filter.Tendsto (fun p => (y p i:ℝ)) Filter.atTop
          (nhds (EndpointReadout.mixed (g i))) := by
  obtain ⟨d,g,hd,h,s,all⟩ := representation q u v ((exact_domain ..).mp ⟨z,ok⟩)
  choose y hy err using all
  have eq : z = y q.p := Option.some.inj (ok.symm.trans (hy q.p))
  refine ⟨d,g,hd,h,s,by rw [eq]; exact err q.p,y,hy,fun i => ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg) (fun p => show dist (y p i:ℝ) _ ≤ 1/2^p by
    rw [Real.dist_eq]; exact err p i)
  simpa only [one_div_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)

end
end ThreeBody.EndpointStencil

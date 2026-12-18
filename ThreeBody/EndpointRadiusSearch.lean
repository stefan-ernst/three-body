module

public import ThreeBody.EndpointDictionaryCost
public import ThreeBody.EndpointRobustSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A failed complete trial at a safe radius gives a strict lower
cut on *every* compatible short witness radius. This does not assume
monotonicity of passing records in their radius. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Patterns
open BlockArc BlockCheck Storage Signs EndpointDomain PredictionTarget
open Request (Solver)
open BlockLearn (Bits ulp ulp_pos)
open BlockLearn.Cell (Safe)

variable {q : Query} {d : Data} {b m fuel : ℕ} {ps : Row} {o : Solver}

theorem enlarge (ok : Pass q d) (order : d.order ≤ b) {R : ℚ}
    (lo : d.R ≤ R) (hi : R ≤ 2^b) (safe : Safe q.m (step q d) R) :
    Pass q {d with R := R, order := 2*b+1} := by
  have le : (d.R:ℝ) ≤ R := by exact_mod_cast lo
  have space (x) (hx : domain d 0 x) := (ok.room x hx).trans le
  refine ⟨⟨ok.mass,ok.apart,ok.launch,safe,space,ok.nest,ok.middle,ok.double,ok.last⟩,?_⟩
  intro x y hx vy dy
  have bound : (R:ℝ) * ulp (2*b+1) ≤ (d.R:ℝ) * ulp b / 2 := by
    calc
      _ ≤ (2:ℝ)^b * ulp (2*b+1) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (ulp_pos _).le
      _ = ulp b / 2 := by
        rw [ulp,ulp,two_mul,pow_succ,pow_add]
        field_simp
      _ ≤ _ := by gcongr; exact le_mul_of_one_le_left (ulp_pos _).le ok.small.1
  apply (ok.raise order).robust.ball x y hx vy
  refine (dist_pi_le_iff (by
    change 0 ≤ 3*((d.R:ℝ)*ulp b)/4
    have hr := zero_le_one.trans ok.small.1
    have h := ulp_pos b
    positivity)).mpr fun i => ?_
  rw [Real.dist_eq]
  let j := jet q {d with R := R, order := 2*b+1} x i
  have err := safe.quarter (step_arc safe (space x hx)) i (2*b+1)
  change |j - realStep q.m (step q d) x i| ≤ _ at err
  have near : |j - y i| ≤ (R:ℝ) * ulp (2*b+1) := dy i
  change |realStep q.m (step q d) x i - y i| ≤ 3*((d.R:ℝ)*ulp b)/4
  apply (abs_sub_le _ j _).trans
  rw [abs_sub_comm _ j]
  linarith only [near,err,bound,abs_nonneg (j - y i)]

def plan (m b : ℕ) (ps : Row) (R : ℚ) : Plan := ⟨m,R,2*b+1,ps⟩

def upper (q : Query) (m b : ℕ) (ps : Row) (R : ℚ) : Bool :=
  decide (2^b < R) || (decide (R ≥ 1) && !(gate q ((plan m b ps R).data [] 0)))

def lower (q : Query) (m b : ℕ) (ps : Row) (fuel : ℕ) (o : Solver) (R : ℚ) : Bool :=
  !upper q m b ps R && (solve (plan m b ps R) q b fuel o).isNone

def radius (q : Query) (m b : ℕ) (ps : Row) (fuel : ℕ) (o : Solver) :=
  Rounding.recover (lower q m b ps fuel o) (upper q m b ps) b

def search (q : Query) (m b : ℕ) (ps : Row) (fuel : ℕ) (o : Solver) :=
  solve (plan m b ps (radius q m b ps fuel o)) q b fuel o

def covered (ps : Row) (d : Data) :=
  ∀ t ∈ d.stages, ∀ r ∈ t.1 ++ t.2, ∀ p ∈ r, p ∈ ps

theorem covered.field_uses (h : covered ps d) (k : Key) : Uses ps (field d k) := by
  intro r hr
  unfold field at hr
  cases eq : d.stages[k.1]? with
  | none => simp [eq] at hr
  | some t =>
    apply h _ (List.mem_of_getElem? eq)
    simp only [eq,Option.getD_some] at hr
    split at hr
    · exact List.mem_append_right _ hr
    · exact List.mem_append_left _ hr

theorem radius_bits (q m b ps fuel o) : Bits (3*b+2) (radius q m b ps fuel o) := by
  apply pick_bits
  simp

theorem search_fields (ok : Answers o) (pass : Pass q d) (depth : top d = m)
    (cover : covered ps d) (ord : d.order ≤ b) (hr : Bits b d.R)
    (ans : ∀ i, Bits b (d.answer i))
    (enough : 2*(m+1)*(realized ps).card < fuel) :
    ∃ e, search q m b ps fuel o = some e ∧ Pass q e := by
  have stepEq (R) : step q ((plan m b ps R).data [] 0) = step q d := by
    rw [step,step,Patterns.depth,depth]; rfl
  have high (R) (h : upper q m b ps R = true) : d.R < R := by
    simp only [upper,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h
    rcases h with big | h
    · exact ((le_abs_self _).trans hr.mag).trans_lt big
    by_contra! le
    have one : (1:ℝ) ≤ R := by exact_mod_cast h.1
    have small : Safe q.m (step q d) R := by
      refine ⟨one,?_⟩
      have nn : 0 ≤ BlockLearn.Cell.scale q.m := by
        unfold BlockLearn.Cell.scale
        exact Finset.sum_nonneg fun _ _ => Chart.mass_nonneg _
      apply le_trans _ pass.small.2
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans one)
        (by exact_mod_cast le) _) (by positivity)
    have yes : gate q ((plan m b ps R).data [] 0) = true := by
      apply (gate_iff ..).mpr
      rw [stepEq]
      exact ⟨pass.mass,pass.apart,small⟩
    simp [yes] at h
  have works (R) (le : d.R ≤ R) (cap : R ≤ 2^b) (safe : upper q m b ps R = false) :
      ∃ e, solve (plan m b ps R) q b fuel o = some e := by
    have lo : 1 ≤ R := (show 1 ≤ d.R by exact_mod_cast pass.small.1).trans le
    have yes : gate q ((plan m b ps R).data [] 0) = true := by simpa [upper,lo,cap] using safe
    have small := ((gate_iff ..).mp yes).2.2
    rw [stepEq] at small
    have raised := enlarge pass ord le cap small
    have fit : Fits (plan m b ps R) {d with R := R, order := 2*b+1} :=
      ⟨depth,rfl,rfl,fun k _ => cover.field_uses k⟩
    obtain ⟨hit,_⟩ := success (c := plan m b ps R) (fuel := fuel) (b := b)
      ok enough fit raised ans
    exact ⟨_,hit⟩
  have low (R) (h : lower q m b ps fuel o R = true) : R < d.R := by
    simp only [lower,Bool.and_eq_true,Bool.not_eq_true'] at h
    have cap : R ≤ 2^b := by
      by_contra! big
      simp [upper,big] at h
    by_contra! le
    obtain ⟨e,hit⟩ := works R le cap h.1
    simp [hit] at h
  obtain ⟨nonempty,sel⟩ := Rounding.recover_ok hr low high
  change lower q m b ps fuel o (radius q m b ps fuel o) = false at nonempty
  change upper q m b ps (radius q m b ps fuel o) = false at sel
  simp [lower,sel] at nonempty
  obtain ⟨e,hit⟩ := Option.isSome_iff_exists.mp nonempty
  exact ⟨e,hit,(sound ok hit).2.1⟩

theorem search_success (ok : Answers o) (pass : Pass q d) (depth : top d = m)
    (cover : covered ps d) (len : recordWire.len d ≤ b)
    (enough : 2*(m+1)*(realized ps).card < fuel) :
    ∃ e, search q m b ps fuel o = some e ∧ Pass q e := by
  simp only [recordWire,BlockLearn.Binary.Wire.via_len,BlockLearn.Binary.Wire.pair_len,
    BlockLearn.Binary.Wire.unary_len] at len
  exact search_fields ok pass depth cover (by omega)
    ((BlockLearn.Binary.Fraction.height _).mono (by omega))
    (fun i => (BlockLearn.Binary.Fraction.height _).mono
      ((indexed _ physical d.answer i).trans (by omega))) enough

end ThreeBody.EndpointDiscovery.Patterns

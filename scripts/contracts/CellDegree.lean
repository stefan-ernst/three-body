import ClosedCells

noncomputable section
namespace Review.Degree
open ThreeBody PredictionTarget Filter Set

-- Raw heliocentric position and velocity in that order.
def expand (x : Fin 12 → ℝ) (s : ℝ) (i : Fin 12) :=
  if i.val < 6 then s^2*x i else x i/s

def centered (μ : ℚ) (x : Fin 12 → ℝ) (b : Fin 2) : State :=
  let r := fun (i : Fin 2) (k : Fin 3) =>
    x (finProdFinEquiv (finProdFinEquiv (b,i),k))
  let sun := fun k => -(μ:ℝ)*(r 0 k+r 1 k)/(1+2*μ)
  ![sun,r 0+sun,r 1+sun]

def obstruction (μ : ℚ) (y : Fin 12 → ℚ) (B : ℕ) (j k : Fin 3) (ε r c : ℝ) :=
  ∃ (x : Fin 12 → ℝ) (q v : ℝ → History),
    (∀ s ∈ Icc 1 (1+r/2^B),
      (∀ i, expand x s i ∈ Ioo (y i:ℝ) ((y i:ℝ)+1/2^B)) ∧
      newton ![1,(μ:ℝ),(μ:ℝ)] univ (q s) (v s) ∧
      q s 0 = centered μ (expand x s) 0 ∧ v s 0 = centered μ (expand x s) 1) ∧
    ∀ (T : ℝ) (P : MvPolynomial (Fin 12) ℝ),
      (∀ s ∈ Icc 1 (1+r/2^B), |MvPolynomial.eval (expand x s) P - q s T j k| ≤ ε) →
        c * (|T| / 2^B) ≤ (P.totalDegree:ℝ)+1

theorem lower {μ : ℚ} {y : Launch} {B j k ε r c}
    (h : CellDegree.Hard μ j k ε r c B (embed y)) : obstruction μ y B j k ε r c := by
  obtain ⟨x,q,v,paths,degree⟩ := h
  have eq (s : ℝ) (hs : 1 ≤ s) : expand x s = CellDegree.scale x s := by
    have pos := zero_lt_one.trans_le hs
    have ix : ∀ i : Fin 12, (index.symm i).1.1 = 0 ↔ i.val < 6 := by decide
    funext i
    simp only [expand,CellDegree.scale,CellDegree.weight,ix]
    split
    · field_simp
    · simp
  refine ⟨x,q,v,?_,fun T P fit => degree T P (fun s hs => by rw [← eq s hs.1]; exact fit s hs)⟩
  intro s hs
  obtain ⟨inside,sol,start,speed⟩ := paths s hs
  have mass : (fun l => (masses μ l:ℝ)) = ![1,(μ:ℝ),(μ:ℝ)] := by
    funext l; fin_cases l <;> simp [masses]
  rw [eq s hs.1]
  rw [mass] at sol
  exact ⟨inside,(equations ..).mp sol,start,speed⟩

-- One index set, horizon and mass. Check the binary point machine,
-- the full real cell up to the horizon and the all-time interior arc.
theorem checked :
    ∃ (μ : ℚ), 0 < μ ∧ ∃ (a : Fin 12 → ℤ) (b : ℕ) (j k : Fin 3) (η ε r c M δ : ℝ),
      0 < η ∧ 0 < ε ∧ 0 < r ∧ 0 < c ∧ 0 < M ∧ 0 < δ ∧
      ∃ (e : BlockLearn.Binary.Engine) (Q : Polynomial ℕ), ∀ᶠ B : ℕ in atTop,
      ∃ G : Finset (Fin 12 → Fin (2^B)), η * ((2:ℝ)^B)^12 ≤ G.card ∧
      ∀ i ∈ G, let y := fun l => (a l:ℚ) + (i l).val / (2:ℚ)^B;
        obstruction μ y B j k ε r c ∧
        (∀ p : ℕ, let q : BoxCheck.Cell := ⟨μ,y,B,p⟩;
          (∃ u < (((B+p+16)^2)^4+((B+p+16)^2)^9+1)^16, BoxCheck.Build.Common q b u) ∧
          ∀ z : Fin 12 → ℝ, ‖z‖ ≤ 1 → ∃ x v,
            Closed.path q ((2:ℚ)^(B-b) : ℚ) M δ z x v) ∧
        let H : ℝ := ((2:ℚ)^(B-b) : ℚ);
        ∃ x v, newton ![1,(μ:ℝ),(μ:ℝ)] (Icc (-H) H) x v ∧
          x 0 = (fun l t => (Inverse.center μ y 0 l t:ℝ)) ∧
          v 0 = (fun l t => (Inverse.center μ y 1 l t:ℝ)) ∧
          ∀ T : ℚ, |T| ≤ 2^(B-b) → ∀ p : ℕ,
            Inverse.charged e (Inverse.input μ y T p)
              (Q.eval (B+(T.num.natAbs.size+T.den.size+1)+p+1)) (x T) (v T) p := by
  obtain ⟨μ,hm,a,b,j,k,η,ε,r,c,_,_,hη,he,hr,hc,_,_,A,Q,ev⟩ := inverse_degree
  have pos : 0 < BoxCheck.Build.cap b := by unfold BoxCheck.Build.cap; positivity
  refine ⟨μ,hm,a,b,j,k,η,ε,r,c,_,_,hη,he,hr,hc,pos,one_div_pos.mpr pos,A.engine,Q,?_⟩
  filter_upwards [ev,eventually_ge_atTop b] with B good big
  obtain ⟨G,size,all⟩ := good
  refine ⟨G,size,?_⟩
  intro i hi y
  obtain ⟨prepared,⟨x,v,s,x0,v0,_,dates⟩,hard⟩ := all i hi
  refine ⟨lower (y := y) hard,?_,?_⟩
  · intro p q
    refine ⟨BoxCheck.Build.schedule (q := q) prepared big,?_⟩
    intro z hz
    obtain ⟨u,w,sol,hu,hw,stay⟩ := BoxCheck.Build.ordinary (q := q) hm prepared z hz
    exact ⟨u,w,Closed.physical (q := q) (z := z) sol hu hw stay⟩
  have mass : (query μ (point a B i) 0 0).input.m = ![1,(μ:ℝ),(μ:ℝ)] := by
    funext l; fin_cases l <;> simp [query,BlockCheck.Query.input,masses]
  unfold query at mass
  rw [mass] at s
  intro H
  refine ⟨x,v,(equations ..).mp s,x0,v0,?_⟩
  intro T ht p
  obtain ⟨_,run,err⟩ := dates T ht p
  exact Inverse.charge run ((readout ..).mp err)

end Review.Degree

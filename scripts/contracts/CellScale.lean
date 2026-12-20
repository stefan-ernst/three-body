import Newton
import ThreeBody.CellScalePhysical

/- TB-153. No atlas, tracking, polynomial promise or tube assumptions.
Check the true orbit and the independent 21-variable restarts separately. -/
noncomputable section
namespace Review.CellScale
open ThreeBody PredictionTarget Filter Metric Set

abbrev RelativeState := Fin 2 → Fin 2 → Fin 3 → ℝ
abbrev Index := ((Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3)) ⊕ Fin 3
abbrev RealState := Index → ℝ
abbrev ComplexState := Index → ℂ

def xyz (μ : ℚ) (y : RelativeState) (b : Fin 2) : State :=
  let sun := fun j => -(μ:ℝ)*(y b 0 j + y b 1 j)/(1+2*μ)
  ![sun,y b 0+sun,y b 1+sun]

def pack (x v : State) : RealState
  | .inl (.inl (i,j)) => x i j
  | .inl (.inr (i,j)) => v i j
  | .inr e => (Review.distance (x (if e = 1 then 1 else 0)) (x (if e = 0 then 1 else 2)))⁻¹

def force (μ : ℚ) (z : RealState) : RealState :=
  let x := fun i j => z (.inl (.inl (i,j)))
  let v := fun i j => z (.inl (.inr (i,j)))
  let edge := fun i j : Fin 3 => if i ≠ 2 ∧ j ≠ 2 then (0 : Fin 3)
    else if i ≠ 0 ∧ j ≠ 0 then 1 else 2
  fun
  | .inl (.inl (i,k)) => v i k
  | .inl (.inr (i,k)) => ∑ j, if i = j then 0 else
      (![1,μ,μ] j : ℚ) * (x j k-x i k) * z (.inr (edge i j))^3
  | .inr e =>
      let a : Fin 3 := if e = 1 then 1 else 0
      let b : Fin 3 := if e = 0 then 1 else 2
      (-z (.inr e)^3) * ∑ j, (x b j-x a j)*(v b j-v a j)

theorem graph_eq (x v : State) : pack x v = BlockArc.graph x v := by
  funext i
  rcases i with ((⟨i,j⟩|⟨i,j⟩)|e) <;> rfl

theorem force_eq (μ : ℚ) (z : RealState) :
    force μ z = BlockArc.field (fun i => (masses μ i:ℝ)) z := by
  funext i
  rcases i with ((⟨i,j⟩|⟨i,j⟩)|e) <;> rfl

def scaled (k : ℕ) (x : RealState) : RealState := fun i => x i / 2^k
def point (k : ℕ) (x : RealState) : ComplexState := fun i => ↑(scaled k x i)

def conclusion (μ h : ℚ) (y : RelativeState) (k m n : ℕ) (q : Polynomial ℕ) :=
  ∃ (x v : History) (flow : ℕ → RealState → RealState) (F : ℕ → ComplexState → ComplexState),
    let z := fun i : ℕ => pack (x (i*(h:ℝ))) (v (i*(h:ℝ)))
    newton ![1,(μ:ℝ),(μ:ℝ)] {t | t/(h:ℝ) ∈ Icc (0:ℝ) (2^n)} x v ∧
    z 0 = pack (xyz μ y 0) (xyz μ y 1) ∧
    (∀ i j, i+j ≤ 2^n → flow j (z i) = z (i+j)) ∧
    (∀ i ≤ 2^n, ∀ j ≤ 2^n,
      let U := closedBall (point k (z i)) (1/2^(2*n+m))
      AnalyticOnNhd ℂ (F j) U ∧ (∀ u ∈ U, ‖F j u‖ ≤ 2^k) ∧
      ∀ a, F j (point k a) = fun l => ↑(flow j a l)) ∧
    (∀ i ≤ 2^n, ∀ a, ‖a-z i‖ ≤ 1/2^((n+1)^2) →
      ∃ u : ℝ → RealState, u 0 = a ∧ (∀ j : ℕ, j ≤ 2^n → u j = flow j a) ∧
        ∀ t ∈ Icc (0:ℝ) (2^n), HasDerivAt u ((h:ℝ) • force μ (u t)) t) ∧
    (∀ u : ℕ, (n+1)^2 ≤ 2*u →
      let J := ((2:ℝ)^k+1)*2^(2*(3*n+2*m+4))
      ∀ i ≤ 2^n, ∀ j ≤ 2^n, ∀ a b, ‖a-z i‖ ≤ (J+1)*(1/2^(4*u)) →
        ‖b-z i‖ ≤ (J+1)*(1/2^(4*u)) → ‖a‖ ≤ 2^k ∧
          ‖flow j a-flow j b‖ ≤ J*‖a-b‖) ∧
    ∀ s ≥ (n+1)^2, ∀ j ≤ 2^n, ∃ p : Index → MvPolynomial Index ℝ,
      (∀ l, (p l).totalDegree ≤ q.eval (n+s) ∧
        ∀ e, |(p l).coeff e| ≤ 2^q.eval (n+s)) ∧
      ∀ i, i+j ≤ 2^n → ∀ a, ‖a-z i‖ ≤ 1/2^s →
        ‖(fun l => MvPolynomial.eval (scaled k a) (p l)) - flow j a‖ ≤ 1/2^(4*s)

theorem signed (μ : ℚ) (hm : 0 < μ) (K : (Fin 5 → ℝ) → RelativeState) (w : Fin 5 → ℝ)
    (motion : ∀ θ, newton ![1,(μ:ℝ),(μ:ℝ)] univ
      (fun t => xyz μ (K (θ+t • w)) 0) (fun t => xyz μ (K (θ+t • w)) 1))
    (hol : ∀ t, AnalyticAt ℝ K t) (rank : ∀ t, Function.Injective (fderiv ℝ K t))
    (period : ∀ t (j : Fin 5 → ℤ), K (t+fun i => (j i:ℝ)) = K t)
    (fibers : ∀ t u, K t = K u → ∃ j : Fin 5 → ℤ, u = t+fun i => (j i:ℝ))
    (nr : ∀ j : Fin 5 → ℤ, j ≠ 0 → ∑ i, (j i:ℝ)*w i ≠ 0)
    (spin : let x := xyz μ (K 0) 0; let v := xyz μ (K 0) 1
            0 < ∑ i, ![1,(μ:ℝ),(μ:ℝ)] i * (x i 0*v i 1-x i 1*v i 0)) :
    ∃ k : ℕ, ∀ d₀ : ℕ, ∃ d ≥ d₀, ∃ m ≥ max d k, ∃ q : Polynomial ℕ,
      q.natDegree ≤ 2 ∧ ∀ C : ℝ, ∃ b₀ : ℕ, ∀ᶠ B : ℕ in atTop,
      ∀ t y, ‖y-K t‖ ≤ C/2^B →
      (∀ i j, i ≠ j → 0 < Review.distance (xyz μ y 0 i) (xyz μ y 0 j)) →
      ∀ σ : ℚ, |σ| = 1 → conclusion μ (σ/2^d) y k m (d+(B-b₀)) q := by
  have mass : (fun i => (masses μ i:ℝ)) = ![1,(μ:ℝ),(μ:ℝ)] := by
    funext i; fin_cases i <;> simp [masses]
  have turn : Turns μ K w := by
    intro θ
    rw [mass]
    exact (equations ..).mpr (motion θ)
  have axial : 0 < moment (masses μ) (reference μ (K 0)) 2 := by
    unfold moment
    rw [mass]
    exact spin
  obtain ⟨k,all⟩ := PredictionTarget.CellScale.inverseMesh hm turn hol rank period fibers nr axial
  refine ⟨k,fun d₀ => ?_⟩
  obtain ⟨d,hd,m,hm',q,dq,h⟩ := all d₀
  refine ⟨d,hd,m,hm',q,dq,fun C => ?_⟩
  obtain ⟨b₀,ev⟩ := h C
  refine ⟨b₀,ev.mono fun B hb t y near reg σ unit => ?_⟩
  let n := d+(B-b₀)
  let step := σ/2^d
  have a := hb t y near σ unit
  obtain ⟨x,v,sol,mesh⟩ := a.orbit (turn 0).positive
    (div_ne_zero (by intro e; simp [e] at unit) (by positivity)) reg
  rw [mass] at sol
  refine ⟨x,v,samples (masses μ) step,longMap (masses μ) step k,?_⟩
  intro z
  have eq (i) (hi : i ≤ 2^n) : z i = samples (masses μ) step i (reference μ y) :=
    (graph_eq ..).trans (mesh i hi)
  refine ⟨(equations ..).mp sol,(eq 0 (Nat.zero_le _)).trans (graph_eq _ _).symm,?_,?_,?_,?_,?_⟩
  · intro i j hi
    rw [eq i ((Nat.le_add_right i j).trans hi),eq _ hi]
    exact a.1.along i j hi
  · intro i hi j hj
    rw [eq i hi]
    obtain ⟨hol,bd⟩ := a.2.1 i hi j hj
    exact ⟨hol,bd,fun _ => longMap_real _⟩
  · intro i hi b close
    rw [eq i hi] at close
    obtain ⟨u,e,du⟩ := a.1.solve i hi b close
    exact ⟨u,by simpa [samples] using e 0 (Nat.zero_le _),e,fun t ht => by
      rw [force_eq]; exact du t ht⟩
  · intro u hu J i hi j hj b c
    rw [eq i hi]
    exact a.2.2.1 u hu i hi j hj b c
  · intro s hs j hj
    obtain ⟨p,cost,fit⟩ := a.2.2.2 s hs j hj
    refine ⟨p,fun l => ⟨(cost l).1,(cost l).2⟩,?_⟩
    intro i hi b
    rw [eq i ((Nat.le_add_right i j).trans hi)]
    exact fit i hi b

end Review.CellScale

import VerifiedGrid

noncomputable section
namespace Review.Closed
open ThreeBody PredictionTarget BoxCheck BoxCheck.Build Set Filter

-- Fix the normalized radius, ambient derivative, training times and
-- mesh relation independently of the definitions of Prepared and Disk.
theorem disk {q : BoxCheck.Cell} {b j : ℕ} (h : Common q b j) :
    let c := (BlockLearn.Search.decode j).1
    let U := Metric.closedBall (Chart.embed (embed q.corner)) ((2:ℝ)^129/2^q.B)
    c.n = c.depth + (q.B-b) ∧ c.depth ≤ b ∧ c.box ≤ b ∧
    (∃ g : CLaunch → Chart.CZ, AnalyticOnNhd ℂ g U ∧
      (∀ y ∈ Metric.closedBall (embed q.corner) ((2:ℝ)^129/2^q.B),
        g (Chart.embed y) = inputPoint c.box (reference q.μ (flatten.symm y))) ∧
      ∀ rev : Bool, ∀ i ≤ 2^c.n, ∀ t : ℂ, ‖t‖ ≤ 2 →
        let F := localMap (masses q.μ) ((if rev then -1 else 1)/2^c.depth) c.box i t
        AnalyticOnNhd ℂ (F ∘ g) U ∧ AnalyticOnNhd ℂ (fderiv ℂ F ∘ g) U ∧
        ∀ y ∈ U, ‖F (g y)‖ ≤ 2*(2^c.box+1) ∧
          ‖fderiv ℂ F (g y)‖ ≤ 2^b*((2:ℝ)^c.n)^2) ∧
    ∀ rev i, i ∈ BoxInterpolation.grid ((q.B+q.p+16)^2) →
      Trained c (nodeQuery q rev ((q.B+q.p+16)^2) i) ((q.B+q.p+16)^2) := by
  unfold Build.Common at h
  cases e : BlockLearn.Search.decode j with
  | mk c s =>
    rw [e] at h
    obtain ⟨_,n,d,k,g,_,all⟩ := h
    exact ⟨n,d,k,g,fun rev i hi => (all rev i hi).2⟩

def center (μ : ℚ) (y : Launch) (B : ℕ) (z : Fin 12 → ℝ) (b : Fin 2) :=
  let r := fun (i : Fin 2) (k : Fin 3) =>
    let j := finProdFinEquiv (finProdFinEquiv (b,i),k)
    (y j:ℝ) + 1/2^B*z j
  let s := fun k => -(μ:ℝ) * (r 0 k + r 1 k) / (1 + 2*μ)
  ![s,r 0+s,r 1+s]

def path (q : BoxCheck.Cell) (H M δ : ℝ) (z : Fin 12 → ℝ) (x v : History) :=
  newton ![1,(q.μ:ℝ),(q.μ:ℝ)] (Icc (-H) H) x v ∧
  x 0 = center q.μ q.corner q.B z 0 ∧ v 0 = center q.μ q.corner q.B z 1 ∧
  ∀ t ∈ Icc (-H) H, (∀ i k, |x t i k| ≤ M ∧ |v t i k| ≤ M) ∧
    ∀ i j, i ≠ j → δ ≤ distance (x t i) (x t j)

theorem physical {q : BoxCheck.Cell} {z H M δ} {x v : History}
    (s : Solves (input q z).m (Icc (-H) H) x v)
    (hx : x 0 = (input q z).p) (hv : v 0 = (input q z).v)
    (stay : ∀ t ∈ Icc (-H) H, ‖BlockArc.physical (x t) (v t)‖ ≤ M ∧
      ∀ i j, i ≠ j → δ ≤ separation (x t i) (x t j)) : path q H M δ z x v := by
  have mass : (input q z).m = ![1,(q.μ:ℝ),(q.μ:ℝ)] := by
    funext i; fin_cases i <;> simp [input,masses]
  rw [mass] at s
  refine ⟨(equations ..).mp s,hx,hv,fun t ht => ⟨?_,(stay t ht).2⟩⟩
  intro i k
  have bd (l) := (norm_le_pi_norm (BlockArc.physical (x t) (v t)) l).trans (stay t ht).1
  simp only [Real.norm_eq_abs] at bd
  exact ⟨bd (.inl (i,k)),bd (.inr (i,k))⟩

-- No machine or collected coefficient assumptions. The address is
-- the full grid index, and all signs and precisions share its cell.
theorem trained :
    ∃ (μ : ℚ), 0 < μ ∧ ∃ (a : Fin 12 → ℤ) (b : ℕ) (η M δ : ℝ),
      0 < η ∧ 0 < M ∧ 0 < δ ∧ ∀ᶠ B : ℕ in atTop,
      ∃ G : Finset (Fin 12 → Fin (2^B)), η * ((2:ℝ)^B)^12 ≤ G.card ∧
      ∀ i ∈ G, ∀ p : ℕ,
        let q : BoxCheck.Cell := ⟨μ,fun k => a k + (i k).val / (2:ℚ)^B,B,p⟩
        (∃ j < (((B+p+16)^2)^4+((B+p+16)^2)^9+1)^16, Common q b j) ∧
        ∀ z : Fin 12 → ℝ, ‖z‖ ≤ 1 → ∃ x v,
          path q ((2:ℚ)^(B-b) : ℚ) M δ z x v := by
  obtain ⟨μ,hm,a,b,η,hη,ev⟩ := inverse_cells
  have pos : 0 < cap b := by unfold cap; positivity
  refine ⟨μ,hm,a,b,η,cap b,1/cap b,hη,pos,by positivity,?_⟩
  filter_upwards [ev,eventually_ge_atTop b] with B good big
  obtain ⟨G,size,get⟩ := good
  refine ⟨G,size,?_⟩
  intro i hi p q
  refine ⟨schedule (q := q) (get i hi) big,?_⟩
  intro z hz
  obtain ⟨x,v,s,hx,hv,stay⟩ := Build.ordinary (q := q) hm (get i hi) z hz
  exact ⟨x,v,physical (q := q) (z := z) s hx hv stay⟩

theorem joint (x v : State) (c : BoxCheck.Certificate) (z : Param) (t : ℝ) (p : ℕ)
    (h : BlockArc.distance x v (answer c z t) ≤ 1/2^p) :
    Real.sqrt ((∑ l, ∑ k, (x l k - answer c z t (.inl (l,k)))^2) +
               (∑ l, ∑ k, (v l k - answer c z t (.inr (l,k)))^2)) ≤ 1/2^p := by
  rw [BlockArc.distance,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  exact h

-- Independent joint norm and actual time and storage charges.
theorem checked (analytic : Transfer) (A : Bodies) :
    ∃ (μ : ℚ), 0 < μ ∧ ∃ (a : Fin 12 → ℤ) (b : ℕ) (η M δ : ℝ),
      0 < η ∧ 0 < M ∧ 0 < δ ∧ ∃ P D : Polynomial ℕ, ∀ᶠ B : ℕ in atTop,
      ∃ G : Finset (Fin 12 → Fin (2^B)), η * ((2:ℝ)^B)^12 ≤ G.card ∧
      ∀ i ∈ G, ∀ p : ℕ,
        let q : BoxCheck.Cell := ⟨μ,fun k => a k + (i k).val / (2:ℚ)^B,B,p⟩
        let H : ℚ := 2^(B-b)
        ∃ j < (((B+p+16)^2)^4+((B+p+16)^2)^9+1)^16,
          let c := trial q j
          construct q b = some c ∧ (∀ u < j, checkAt q (trial q u) H = false) ∧
          checkAt q c H = true ∧
          (∃ t, Nonempty (Turing.TM2OutputsInTime A.train.machine (request.put (q,b))
            (some (record.put c)) t) ∧ t + (request.put (q,b)).length +
            (∑ u ∈ Finset.range (j+1), record.len (trial q u)) ≤ P.eval (B+p+1)) ∧
          (∀ z T, let u := (record.pair address).put (c,z,T)
                  let v := result.put (BoxCheck.readout c z T)
                  (∀ l, (BoxCheck.readout c z T l:ℝ) = answer c (embed z) T l) ∧
                  ∃ t, Nonempty (Turing.TM2OutputsInTime A.reader.machine u (some v) t) ∧
                    t+v.length+u.length ≤ D.eval (B+p+1+address.len (z,T))) ∧
          ∀ z : Fin 12 → ℝ, ‖z‖ ≤ 1 → ∃ x v, path q H M δ z x v ∧
            ∀ t ∈ Icc (-(H:ℝ)) H,
              Real.sqrt ((∑ l, ∑ k, (x t l k - answer c z t (.inl (l,k)))^2) +
                         (∑ l, ∑ k, (v t l k - answer c z t (.inr (l,k)))^2)) ≤ 1/2^p := by
  obtain ⟨μ,hm,a,b,η,hη,ev⟩ := inverse_cells
  obtain ⟨P,D,run⟩ := Build.certified A analytic μ hm a b
  have pos : 0 < cap b := by unfold cap; positivity
  refine ⟨μ,hm,a,b,η,cap b,1/cap b,hη,pos,by positivity,P,D,?_⟩
  filter_upwards [ev,run] with B good paid
  obtain ⟨G,size,get⟩ := good
  refine ⟨G,size,?_⟩
  intro i hi p
  rw [show (fun k => (a k:ℚ) + (i k).val / (2:ℚ)^B) = point a B i from rfl]
  intro q H
  obtain ⟨j,hj,out,skip,ok,⟨train,read⟩,motion⟩ := paid i (get i hi) p
  refine ⟨j,hj,?_⟩
  intro c
  refine ⟨out,skip,ok,?_,?_,?_⟩
  · simpa only [c,q] using train
  · intro z T u v
    refine ⟨readout_eq c z T,?_⟩
    simpa only [u,v,c,q] using read z T
  intro z hz
  obtain ⟨x,v,s,hx,hv,stay⟩ := motion z hz
  refine ⟨x,v,physical (q := q) (z := z) s hx hv
    (fun t ht => ⟨(stay t ht).1,(stay t ht).2.1⟩),?_⟩
  intro t ht
  exact joint (x t) (v t) c z t p (stay t ht).2.2

end Review.Closed

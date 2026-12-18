module
public import ThreeBody.BlockUnpack

/-! TB-70. Discharge sampling and rounded readout on the original
binary prefixes. The network checker can reuse the expanded tables. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Trial
open Wire BlockCheck Polynomial

theorem compact_eq (x : Data) :
    Dense.compact x.2 (build x) = query.put x.2 ++ prefixBits x := by
  simp only [Dense.compact,prefixBits,columns,build,Setup.candidate,finish,draft]

theorem total_size : ∃ p : ℕ[X], ∀ x : Data,
    (query.put x.2 ++ candidate.put (build x)).length ≤ p.eval (data.len x) := by
  obtain ⟨p,h⟩ := size
  refine ⟨X+p,fun x => ?_⟩
  rw [List.length_append,eval_add,eval_X]
  exact Nat.add_le_add (by rw [data,pair_len]; exact Nat.le_add_left ..) (h x)

theorem samples : Samples := by
  obtain ⟨a,p,t⟩ := Dense.readSamples.pull (fun x : Data => (x.2,build x))
  obtain ⟨q,h⟩ := total_size
  refine ⟨a,p.comp q,fun x => ?_⟩
  rw [eval_comp,← compact_eq]
  refine (t x).2.mono (Engine.monotone p (le_trans ?_ (h x)))
  dsimp only
  rw [compact_eq,fact_tail,List.length_append,List.length_append,List.length_append]
  omega

theorem roundedReadout : Readout := readout samples

def expanded := Dense.frame.pair info
def unpack (x : Data) := (Dense.unpack x.2 (build x),(facts x).2.1)
theorem frameScan : Scan Dense.frame :=
  Scan.query.pair (Snapshot.two.pair Dense.tablesScan)
theorem expandedScan : Scan expanded := frameScan.pair Report.infoScan

theorem expand : Pass (fun x => query.put x.2 ++ candidate.put (build x))
    (fun x => expanded.put (unpack x)) := by
  have h := (Dense.parse.pull (fun x : Data => (x.2,build x))).tail
    (fun x => info.put (facts x).2.1)
  refine h.congr ?_ ?_
  · intro x; rw [compact_eq,fact_tail,List.append_assoc]
  · intro x; rw [expanded,put_pair,unpack]

/-- Only the array predicate. No need to restore the compact certificate
or to pay for a second parsing pass in the verifier. -/
def Tests := Pass (fun x => expanded.put (unpack x)) (fun x => bit.put (facts x).2.2)

theorem observations : Fast expanded (snapshot.pair info)
    (fun p => (Dense.sample (p.1.1,p.1.2.1,p.1.2.2.1),p.2)) :=
  ((Dense.sample_fast.comp Dense.extract).left info).congr fun _ => rfl

theorem verifier (v : Tests) : Verifier := by
  have scan := Snapshot.scan.pair Report.infoScan
  have a := Pass.fast (observations.pair (Fast.identity expanded) expandedScan) unpack
  have b := v.under scan (fun x => (snap x,(facts x).2.1))
  have reportPass : Pass (fun x => expanded.put (unpack x)) (fun x => report.put (facts x)) := by
    refine a.seq (b.congr ?_ ?_)
    · intro x
      rw [put_pair (snapshot.pair info),put_pair snapshot]
      have eq : Dense.sample ((unpack x).1.1,(unpack x).1.2.1,(unpack x).1.2.2.1) =
          snap x := Dense.sample_eq x.2 (build x)
      dsimp only
      rw [eq,put_pair snapshot]; rfl
    · intro x; rw [put_pair,report,put_pair,put_pair info,List.append_assoc]; rfl
  obtain ⟨a,p,t⟩ := (expand.seq reportPass).finish Report.gates
  obtain ⟨q,h⟩ := total_size
  refine ⟨a,p.comp q,fun x => ?_⟩
  rw [eval_comp,← Report.agrees]
  exact (t x).2.mono (Engine.monotone p (h x))

theorem remaining (c : Columns) (v : Tests) : ∃ (e : Engine) (p : ℕ[X]), e.Trial p :=
  assemble c roundedReadout (verifier v)

end ThreeBody.BlockLearn.Binary.Trial

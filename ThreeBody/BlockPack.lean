module
public import ThreeBody.BlockDyadic
public import ThreeBody.BlockTrial

/-! TB-70. Costed assembly in the actual dependent candidate format.
No scanner for an unknown-width output is assumed. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Trial
open Wire Code Polynomial BlockCheck

def Writes (out : Data → Tape) :=
  ∃ (a : Code) (p : ℕ[X]), ∀ x, Acts a (data.put x) (out x) (p.eval (data.len x))

theorem scan : Scan data := (Budget.setup_scan.pair Scan.unary).pair Scan.query

theorem writes {α : Type} {w : Wire α} {f : Data → α} (h : Fast data w f) :
    Writes (fun x => w.put (f x)) := by
  obtain ⟨a,p,k⟩ := h
  exact ⟨a,p,fun x => (k x).2⟩

/-- Produce the right part under a saved copy of the input, then
replace that copy by the left part, with the right part as suffix. -/
theorem Writes.append {u v : Data → Tape} (h : Writes u) (g : Writes v) :
    Writes (fun x => u x ++ v x) := by
  obtain ⟨a,p,f⟩ := h
  obtain ⟨b,q,k⟩ := g
  obtain ⟨d,r,j⟩ := Fast.dup scan
  obtain ⟨c,l,t⟩ := scan Sink.save
  refine ⟨(d.seq (((push .tmp false).seq c).seq (b.seq Sink.restore))).seq a,
    r+(1+C l*(X+1)+(q+(3*X+2)))+p,fun x => ?_⟩
  simp only [eval_add,eval_mul,eval_one,eval_ofNat,eval_C,eval_X]
  have e := (j x).2
  rw [put_pair] at e
  exact (e.seq (Acts.under (t x) (k x))).seq ((f x).tail (v x))

theorem Writes.thenRun {u v : Data → Tape} (h : Writes u) {a : Code} {p : ℕ[X]}
    (g : ∀ x, Acts a (u x) (v x) (p.eval (data.len x))) : Writes v := by
  obtain ⟨b,q,k⟩ := h
  exact ⟨b.seq a,q+p,fun x => by rw [eval_add]; exact (k x).seq (g x)⟩

theorem parameters : Fast data (Budget.setup.pair unary) Prod.fst :=
  Fast.fst (Budget.setup_scan.pair Scan.unary) Scan.query

theorem header : Fast data Budget.two (fun x => (x.1.1.n,x.1.1.depth)) := by
  have two := Scan.unary.pair Scan.unary
  have four := two.pair two
  have first := Fast.fst Scan.unary Scan.unary
  have a := first.comp (Fast.fst two two)
  have b := first.comp (Fast.snd two Budget.two)
  have both := (a.pair b four).comp (Fast.fst four four)
  have fields : Fast Budget.setup Budget.two (fun c => (c.n,c.depth)) := by
    obtain ⟨m,p,h⟩ := both
    exact ⟨m,p,fun c => h (((c.n,c.u),(c.depth,c.box)),((c.d,c.A),(c.l,c.B)))⟩
  exact fields.comp ((Fast.fst Budget.setup_scan Scan.unary).comp parameters)

theorem scalar_fields : Fast data Budget.scalars (fun x => Budget.values x.1.2) :=
  Budget.emit.comp ((Fast.snd Budget.setup_scan unary).comp parameters)

def columns (x : Data) := (arrays x.1.1.n).put (x.1.1.arrays x.2)
def answer (x : Data) := (rat.indexed physicalIndex).put (build x).answer
def prefixBits (x : Data) := Budget.two.put (x.1.1.n,x.1.1.depth) ++ columns x

theorem via_put {α β : Type} (w : Wire α) (f : β → α) (g : α → β) (e : ∀ b, g (f b) = b)
    (b : β) : (w.via f g e).put b = w.put (f b) := rfl

theorem dep_put {α : Type} {β : α → Type} (w : Wire α) (v : ∀ i, Wire (β i)) (x : Sigma β) :
    (w.dependent v).put x = w.put x.1 ++ (v x.1).put x.2 := rfl

theorem split_candidate (a : Candidate) : candidate.put a =
    (Budget.two.put (a.n,a.d) ++ (arrays a.n).put a.cores) ++
      (Budget.scalars.put (a.r,a.δ,a.M,a.ε,a.B) ++ (rat.indexed physicalIndex).put a.answer) := by
  have reassoc (n d c r δ m e b y : Tape) :
      n++(d++(c++(r++(δ++(m++(e++(b++y))))))) =
        ((n++d)++c)++((r++(δ++(m++(e++b))))++y) := by simp only [List.append_assoc]
  simp only [candidate,via_put,dep_put,put_pair,Budget.two,Budget.scalars]
  exact reassoc (unary.put a.n) (unary.put a.d) ((arrays a.n).put a.cores)
    (rat.put a.r) (rat.put a.δ) (rat.put a.M) (rat.put a.ε) (rat.put a.B)
    ((rat.indexed physicalIndex).put a.answer)

theorem split (x : Data) : candidate.put (build x) =
    prefixBits x ++ (Budget.scalars.put (Budget.values x.1.2) ++ answer x) := by
  rw [split_candidate]
  simp only [build,Setup.candidate,finish,draft,prefixBits,columns,Budget.values,answer]

def Columns := Writes columns
def Readout := ∃ (a : Code) (p : ℕ[X]), ∀ x,
  Acts a (query.put x.2 ++ prefixBits x) (answer x) (p.eval (data.len x))

theorem constructor (h : Columns) (g : Readout) : Constructor := by
  have hd : Writes prefixBits := (writes header).append h
  have input := writes (Fast.snd (Budget.setup_scan.pair Scan.unary) query)
  obtain ⟨a,p,t⟩ := g
  have ans : Writes answer := (input.append hd).thenRun (p := p) t
  obtain ⟨b,q,r⟩ := hd.append ((writes scalar_fields).append ans)
  exact ⟨b,q,fun x => by rw [split]; exact r x⟩

theorem assemble (h : Columns) (g : Readout) (v : Verifier) :
    ∃ (e : Engine) (p : ℕ[X]), e.Trial p := link (constructor h g) v

end ThreeBody.BlockLearn.Binary.Trial

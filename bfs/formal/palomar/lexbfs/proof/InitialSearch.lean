module
public import InitialState

@[expose] public section

/-! Static stored search starts with the actually seeded initial state,
selects and advances the root, then runs the same stored continuation used
by dynamic updates. The vertex-list length traversal is charged explicitly. -/
namespace DynamicLexBFS.InitialSearch
open History Completion CertificateHeap IndexedCost
variable {α : Type} [DecidableEq α]

theorem initial_first (r : α) (V : List α) :
    ∃ rest, fringe (Size.initial r V) = [r] :: rest := by
  unfold Size.initial
  split <;> simp [fringe]

theorem start_peek (r : α) (V : List α) (hr : r ∈ V) (hn : V.Nodup) :
    ∃ source, IndexedFront.peek (InitialState.start r V).base.partition = (some (source,r),4) := by
  obtain ⟨cells,order,shape,hm,_,_,hQ⟩ := (InitialState.create_correct_cost r V hr hn).1
  obtain ⟨rest,hfirst⟩ := initial_first r V
  rw [hfirst] at hQ
  cases order with
  | nil => simp at hQ
  | cons c cs =>
    have hc : cells c = [r] := (List.cons.inj hQ).1
    exact ⟨c,IndexedFront.peek_front _ cells c cs r [] hm.partition hc⟩

def search (succ pred : α → List α) (r : α) (V : List α) : LeafCompletion.Result α :=
  let created := InitialState.create r V
  let state := StoredUpdate.start created (fun _ => none) 0
  let front := IndexedFront.peek state.base.partition
  match front.1 with
  | none => ⟨[],state,created.charge+front.2+3⟩
  | some (source,v) =>
    let advanced := LeafMachine.advance succ state source v 1
    let fuel := V.length
    let finished := LeafCompletion.finish succ pred r fuel 2 advanced.1
    ⟨v :: finished.suffix,finished.state,
      created.charge+front.2+advanced.2+finished.charge+fuel+3⟩

theorem search_correct_cost (E : α → α → Bool) (succ pred : α → List α) (r : α) (V : List α)
    (hsucc : ∀ v w, w ∈ succ v ↔ E v w = true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ E p v = true) (hclosed : Closed E V)
    (hr : r ∈ V) (hn : V.Nodup) :
    let out := search succ pred r V
    RootedOrder E r V out.suffix ∧
    Terminal E r out.suffix (run E 1 out.suffix (Size.initial r V)) ∧
    LeafMachine.Model out.state out.suffix (run E 1 out.suffix (Size.initial r V)) ∧
    (∃ cells order shape, CertificateMachine.Model out.state.base cells order shape ∧
      Equiv (interpret cells shape) (run E 1 out.suffix (Size.initial r V)) ∧
      CertificateLeafMap.Rep out.state.done shape ∧
      (CertificateFootprint.allocated out.state.base.certificate).length ≤
        2*(V.length+Size.arcs E V)+3) ∧
    out.charge ≤ 50*mass (fun v => (succ v).length) V +
      2*mass (fun v => (pred v).length) V+61*V.length+75 := by
  obtain ⟨source,hpeek⟩ := start_peek r V hr hn
  have hp : (IndexedFront.peek (InitialState.start r V).base.partition).1 = some (source,r) := by
    rw [hpeek]
  have ha := LeafMachine.advance_correct_cost E succ (InitialState.start r V) [] (Size.initial r V)
    source r 1 (InitialState.start_model r V hr hn) hp (hsucc r) (hsn r)
  have hv : Execution.Valid E r [] 1 [r] (Size.initial r V) :=
    ⟨initial_front r V,Or.inl rfl,True.intro⟩
  have hc := LeafFinish.complete_prefix_correct_cost E succ pred r V [r] (step E r 1 (Size.initial r V))
    (LeafMachine.advance succ (InitialState.start r V) source r 1).1
    hsucc hsn hpred hclosed hr hn (by simp) hv (Equiv.refl _) (by simpa using ha.1)
  have hout : search succ pred r V =
      let advanced := LeafMachine.advance succ (InitialState.start r V) source r 1
      let finished := LeafCompletion.finish succ pred r V.length 2 advanced.1
      ⟨r :: finished.suffix,finished.state,
        (InitialState.create r V).charge+4+advanced.2+finished.charge+V.length+3⟩ := by
    have hp' : IndexedFront.peek
        (StoredUpdate.start (InitialState.create r V) (fun _ => none) 0).base.partition =
        (some (source,r),4) := hpeek
    simp only [search,hp',InitialState.start]
  dsimp only at hc
  simp only [List.length_singleton,Nat.reduceAdd] at hc
  simp only [hout,run,List.singleton_append] at *
  refine ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,?_⟩
  have hinit := (InitialState.create_correct_cost r V hr hn).2
  have hs : (succ r).length + mass (fun v => (succ v).length) (remaining V [r]) ≤
      mass (fun v => (succ v).length) V := by
    have hf : remaining V [r] = V.filter (fun w => w != r) := by
      apply List.filter_congr
      intro w _
      by_cases hw : w = r <;> simp [hw]
    rw [hf]
    exact remove_mass (fun v => (succ v).length) V r hr
  have hi := filter_mass_le (fun v => (pred v).length) (fun v => !([r].contains v)) V
  have hl : (remaining V [r]).length ≤ V.length := List.length_filter_le _ _
  have htail := hc.2.2.2.2
  have hadv := ha.2.2
  change mass (fun v => (pred v).length) (remaining V [r]) ≤
    mass (fun v => (pred v).length) V at hi
  omega

end DynamicLexBFS.InitialSearch

module
public import PaperStoredSearchMean
public import PaperRecordingWordSeed

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D3 initializer: derive the root step, continuation readiness and its
degree budget from the input graph/universe. These are conclusions about
the automatic initializer, not caller-supplied prefix or traversal data. -/
namespace DynamicLexBFS.PaperInitialSearchFacts
open History Completion CertificateHeap IndexedCost

def volume (graph : PaperGraphIndex.State Nat) (V : List Nat) : Nat :=
  PaperLexCore.initialWork (PaperFirstHitPass.neighbors graph.outgoing) (PaperFirstHitPass.neighbors graph.incoming) V

theorem positive (graph : PaperGraphIndex.State Nat) (V : List Nat) : 1≤volume graph V := by
  unfold volume PaperLexCore.initialWork
  omega

theorem count_bound (graph : PaperGraphIndex.State Nat) (V : List Nat) : V.length+1≤volume graph V := by
  unfold volume PaperLexCore.initialWork
  omega

theorem root_degree (graph : PaperGraphIndex.State Nat) (r : Nat) (V : List Nat) (hr : r∈V) :
    (PaperFirstHitPass.neighbors graph.outgoing r).length+1≤volume graph V := by
  have member := member_mass (fun v => (PaperFirstHitPass.neighbors graph.outgoing v).length) V r hr
  unfold volume PaperLexCore.initialWork
  omega

theorem neighbor_labels (bits : Nat) (E : Nat → Nat → Bool) (graph : PaperGraphIndex.State Nat) (V : List Nat)
    (hg : PaperGraphIndex.Model E graph) (support : PaperGraphSupport.Support E V)
    (labels : ∀ v,v∈V → PaperMemberWordModel.Vertex bits v) :
    ∀ p v,v∈PaperFirstHitPass.neighbors graph.outgoing p → PaperMemberWordModel.Vertex bits v := by
  have inputs := PaperGraphRead.row_inputs graph E hg
  intro p v member
  exact labels v (support p v ((inputs.1 p v).mp member)).2

theorem seed_done (r : Nat) (V : List Nat) : (InitialState.start r V).done=(fun _ => none) := by
  have source := congrArg Prod.snd (PaperRecordingSeed.create_refines r V).1
  have empty : (PaperRecordingSeed.create r V).value.2=(fun _ => none) := by
    simp only [PaperRecordingSeed.create,PaperRecordingSeed.view]
    split <;> rfl
  exact source.symm.trans empty

theorem seed_visited (r : Nat) (V : List Nat) :
    (InitialState.start r V).visited=(fun v => ((InitialState.start r V).done v).isSome) := by
  rw [seed_done]
  funext v
  simp only [InitialState.start,StoredUpdate.start,PrefixVisited.prefixFlag]
  rfl

theorem seed_counters (r : Nat) (V : List Nat) :
    (InitialState.start r V).base.certificate.next≤4 ∧ (InitialState.start r V).base.nextSlot≤3 := by
  have base := congrArg Prod.fst (PaperRecordingSeed.create_refines r V).1
  change (PaperRecordingSeed.create r V).value.1=(InitialState.start r V).base at base
  have counters := PaperRecordingWordSeed.create_counters r V
  rw [base] at counters
  exact counters

theorem root_ready (E : Nat → Nat → Bool) (r : Nat) (V : List Nat) (graph : PaperGraphIndex.State Nat)
    (hg : PaperGraphIndex.Model E graph) (hr : r∈V) (hn : V.Nodup) (source : Nat)
    (peek : (IndexedFront.peek (InitialState.start r V).base.partition).1=some (source,r)) :
    let next := (LeafMachine.advance (PaperFirstHitPass.neighbors graph.outgoing) (InitialState.start r V) source r 1).1
    Ready E r V [r] (History.step E r 1 (Size.initial r V)) ∧
      LeafMachine.Model next [r] (History.step E r 1 (Size.initial r V)) := by
  have inputs := PaperGraphRead.row_inputs graph E hg
  have advanced := LeafMachine.advance_correct_cost E (PaperFirstHitPass.neighbors graph.outgoing)
    (InitialState.start r V) [] (Size.initial r V) source r 1 (InitialState.start_model r V hr hn) peek (inputs.1 r) (inputs.2.1 r)
  have valid : Execution.Valid E r [] 1 [r] (Size.initial r V) := ⟨initial_front r V,Or.inl rfl,True.intro⟩
  have ready := ready_prefix E r V [r] hr hn (by simp) valid
  exact ⟨ready,by simpa only [List.nil_append] using advanced.1⟩

theorem tail_bound (E : Nat → Nat → Bool) (r : Nat) (V : List Nat) (graph : PaperGraphIndex.State Nat)
    (hg : PaperGraphIndex.Model E graph) (hr : r∈V) (hn : V.Nodup) (source : Nat)
    (peek : (IndexedFront.peek (InitialState.start r V).base.partition).1=some (source,r)) :
    PaperStoredSearchWork.work (PaperFirstHitPass.neighbors graph.outgoing) (PaperFirstHitPass.neighbors graph.incoming) r V.length 2
      (LeafMachine.advance (PaperFirstHitPass.neighbors graph.outgoing) (InitialState.start r V) source r 1).1≤volume graph V := by
  have inputs := PaperGraphRead.row_inputs graph E hg
  have ready := root_ready E r V graph hg hr hn source peek
  have bound := PaperStoredSearchWork.bound E (PaperFirstHitPass.neighbors graph.outgoing) (PaperFirstHitPass.neighbors graph.incoming)
    r V [r] V.length 2 (History.step E r 1 (Size.initial r V))
    (LeafMachine.advance (PaperFirstHitPass.neighbors graph.outgoing) (InitialState.start r V) source r 1).1
    inputs.1 inputs.2.1 inputs.2.2 ready.1 ready.2
  rw [PaperStoredSearchWork.mass_formula] at bound
  have out := filter_mass_le (fun v => (PaperFirstHitPass.neighbors graph.outgoing v).length) (fun v => !([r].contains v)) V
  have inc := filter_mass_le (fun v => (PaperFirstHitPass.neighbors graph.incoming v).length) (fun v => !([r].contains v)) V
  have count := List.length_filter_le (fun v => !([r].contains v)) V
  change mass (fun v => (PaperFirstHitPass.neighbors graph.outgoing v).length) (remaining V [r])≤_ at out
  change mass (fun v => (PaperFirstHitPass.neighbors graph.incoming v).length) (remaining V [r])≤_ at inc
  change (remaining V [r]).length≤V.length at count
  unfold volume PaperLexCore.initialWork
  omega

theorem output (graph : PaperGraphIndex.State Nat) (r : Nat) (V : List Nat) (source : Nat)
    (peek : IndexedFront.peek (InitialState.start r V).base.partition=(some (source,r),4)) :
    let succ := PaperFirstHitPass.neighbors graph.outgoing
    let pred := PaperFirstHitPass.neighbors graph.incoming
    let next := (LeafMachine.advance succ (InitialState.start r V) source r 1).1
    let final := LeafCompletion.finish succ pred r V.length 2 next
    (InitialSearch.search succ pred r V).suffix=r::final.suffix ∧
      (InitialSearch.search succ pred r V).state=final.state := by
  have found : IndexedFront.peek (StoredUpdate.start (InitialState.create r V) (fun _ => none) 0).base.partition=
      (some (source,r),4) := peek
  simp only [InitialSearch.search,found,InitialState.start]
  exact ⟨True.intro,True.intro⟩

theorem semantic (E : Nat → Nat → Bool) (r : Nat) (V : List Nat) (graph : PaperGraphIndex.State Nat)
    (hg : PaperGraphIndex.Model E graph) (support : PaperGraphSupport.Support E V) (hr : r∈V) (hn : V.Nodup) :
    let out := InitialSearch.search (PaperFirstHitPass.neighbors graph.outgoing) (PaperFirstHitPass.neighbors graph.incoming) r V
    RootedOrder E r V out.suffix ∧ Terminal E r out.suffix (History.run E 1 out.suffix (Size.initial r V)) ∧
      LeafMachine.Model out.state out.suffix (History.run E 1 out.suffix (Size.initial r V)) := by
  have inputs := PaperGraphRead.row_inputs graph E hg
  have checked := InitialSearch.search_correct_cost E (PaperFirstHitPass.neighbors graph.outgoing)
    (PaperFirstHitPass.neighbors graph.incoming) r V inputs.1 inputs.2.1 inputs.2.2
    (PaperGraphSupport.support_closed E V support) hr hn
  exact ⟨checked.1,checked.2.1,checked.2.2.1⟩

end DynamicLexBFS.PaperInitialSearchFacts

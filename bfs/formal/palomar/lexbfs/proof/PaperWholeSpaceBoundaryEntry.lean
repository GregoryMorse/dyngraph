module
public import PaperWholeSpaceBoundaryCorrect
public import PaperWholeSpaceBoundaryResume

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1500000

/-! LEX:thm:correct and S04.space. The continuation starts from the actual
corrected certificate, including the released partition and reseeded order. -/
namespace DynamicLexBFS.PaperWholeSpaceBoundaryProgram
open History Completion CertificateHeap PaperBankProgram PaperHashBuckets
open PaperWholeSpaceStoredStep PaperWholeSpaceStoredFinish PaperWholeSpaceDoneInventory

theorem corrected_entry (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
    (V pre suffix : List Nat) (position : PositionStore.Store Nat) (history : Tree Nat)
    (hr : r∈V) (hn : V.Nodup) (ho : RootedOrder E r V (pre++pivot::suffix))
    (hp : PrefixVisited.Positions position (pre++pivot::suffix))
    (out : CutPartition.Output Nat) (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (cr dr : List Entry) (modeled : CorrectedInventory bits V cr dr out cells order shape)
    (hh : interpret cells shape=history)
    (he : Equiv (interpret cells shape) (History.run (Dynamic.update ins E pivot y) 1 (pre++[pivot]) (Size.initial r V)))
    (rows : order.map cells=fringe (interpret cells shape))
    (records : Records) (graph : PaperGraphIndex.State Nat)
    (outgoing : PaperRowWordModel.Rep bits (records .outgoing) graph.outgoing)
    (incoming : PaperRowWordModel.Rep bits (records .incoming) graph.incoming) :
    let kept := pre++[pivot]
    let start := StoredUpdate.start out position (pre.length+1)
    let banks := PaperStoredResumeMean.install records cr dr
    Ready (Dynamic.update ins E pivot y) r V kept history ∧ LeafMachine.Model start kept history ∧
      StoredRep bits banks start graph order ∧ History.vertices history ⊆ V ∧
      CertificateInventory bits V banks start ∧ OnlyDone bits (banks .done) := by
  let kept := pre++[pivot]
  let start := StoredUpdate.start out position (pre.length+1)
  let banks := PaperStoredResumeMean.install records cr dr
  let amended := Dynamic.update ins E pivot y
  have seen := IndexedUpdate.prefix_index_seen position pre pivot suffix hp ho.2.1
  have logical := StoredUpdate.start_model out position (pre.length+1) cells order shape kept history
    modeled.state modeled.leaves hh rows seen
  have distinct : pivot∉pre := by
    intro hv
    exact (List.nodup_append.mp ho.2.1).2.2 pivot hv pivot List.mem_cons_self rfl
  have validOld : Execution.Valid E r [] 1 (kept++suffix) (Size.initial r V) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using ho.2.2.2
  have prefixValid := ((Completion.valid_append E r [] kept suffix 1 (Size.initial r V)).mp validOld).1
  have valid := Execution.valid_through_tail ins E r pivot y pre [] 1 (Size.initial r V) distinct (by simp) prefixValid
  have equivalent : Equiv history (History.run amended 1 kept (Size.initial r V)) := hh ▸ he
  have ready := Completion.ready_equiv amended r V kept history _
    (Completion.ready_prefix amended r V kept hr hn (by simp [kept]) valid) equivalent
  have visited := PaperDoneVisited.recorded_visited amended r V kept cells shape out.done start.visited
    hr hn valid he modeled.leaves seen
  have word : PaperStoredSearchRead.Post bits banks start graph :=
    ⟨modeled.word,modeled.closed,modeled.doneWord,modeled.doneClosed,visited,outgoing,incoming⟩
  have registered : History.vertices history ⊆ V := hh ▸ modeled.registered
  exact ⟨ready,logical,⟨word,modeled.state.partition.outer,modeled.owned,modeled.legal⟩,
    registered,⟨modeled.canonical,modeled.counted⟩,modeled.only⟩

end DynamicLexBFS.PaperWholeSpaceBoundaryProgram

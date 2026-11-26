module
public import PaperStoredSearchMean

@[expose] public section

set_option maxRecDepth 2048

/-! Counter margins and semantic search entry for the actual corrected
certificate. These instantiate existing source results, rather than assume
future counters, visited membership, source readiness or an emitted suffix. -/
namespace DynamicLexBFS.PaperStoredResumeSource
open History Completion CertificateHeap PaperBankProgram

theorem surgery_counters (state : CollapseView.State Nat) (target : Nat) (ins : Bool) (pivot y time : Nat)
    (event : MemberLists.CellEvent Nat) :
    (BoundaryLocal.surgery state target ins pivot y time event).state.nextNode≤state.nextNode+2 ∧
    (BoundaryLocal.surgery state target ins pivot y time event).state.nextSlot≤state.nextSlot+2 := by
  cases edited : (BoundaryLists.edit ins y event).1 with
  | unsplit C =>
    simp only [BoundaryLocal.surgery,edited,CollapseView.collapse]
    constructor <;> omega
  | split H M =>
    let cleared := (CollapseView.collapse state target).1
    have fork := PaperMachineWord.fork_counter (CollapseView.certificate cleared) target (.hit pivot) time
      (.cell cleared.nextSlot) (.cell state.nextSlot)
    rw [(PaperRecordingStep.fork_refines (CollapseView.certificate cleared) target (.hit pivot) time
      (.cell cleared.nextSlot) (.cell state.nextSlot)).1] at fork
    change (CertificateRecord.fork (CollapseView.certificate cleared) target (.hit pivot) time
      (.cell cleared.nextSlot) (.cell state.nextSlot)).1.next≤state.nextNode+2 at fork
    simp only [BoundaryLocal.surgery,edited,BoundaryFork.fork]
    exact ⟨fork,by change state.nextSlot+1+1≤state.nextSlot+2;omega⟩

theorem assemble_counters (state : CollapseView.State Nat) (rows : List (Nat × List Nat))
    (ins : Bool) (pivot y time : Nat) :
    (BoundaryAssemble.assemble state rows ins pivot y time).state.nextNode≤state.nextNode+2 ∧
    (BoundaryAssemble.assemble state rows ins pivot y time).state.nextSlot≤state.nextSlot+2 := by
  cases found : (BoundaryLocate.locate state rows pivot y time).1 with
  | none => simp only [BoundaryAssemble.assemble,found];constructor <;> omega
  | some pair =>
    rcases pair with ⟨target,event⟩
    simpa only [BoundaryAssemble.assemble,found] using surgery_counters state target ins pivot y time event

theorem correct_counters (state : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat)
    (T : Nat) (supported : StoredExecutable.Supported state) (input : List Nat)
    (ins : Bool) (pivot y : Nat) (old : Tree Nat) (cells : Nat → List Nat) (shape : Shape Nat)
    (cut : CutPending.Result old T input (StoredExecutable.prepare state done T supported input) cells shape) :
    (StoredExecutable.correct state done T supported input ins pivot y).state.certificate.next≤state.certificate.next+2 ∧
    (StoredExecutable.correct state done T supported input ins pivot y).state.nextSlot≤state.nextSlot+input.length+2 := by
  let pending := StoredExecutable.prepare state done T supported input
  let changed := BoundaryAssemble.assemble pending.view pending.rows ins pivot y T
  have count : pending.rows.length≤input.length := by
    have h := BoundaryProgram.rows_count (CutContext.liveCells cells shape)
      (fun row hrow => (CutContext.live_cell_contents cells shape row hrow).2)
    rw [←cut.rows,cut.members] at h
    exact h
  have prepared := PaperBoundaryCorrectMean.prepare_counters state done T supported input
  have edited := assemble_counters pending.view pending.rows ins pivot y T
  have node : changed.state.nextNode≤pending.view.nextNode+2 := edited.1
  have slot : changed.state.nextSlot≤pending.view.nextSlot+2 := edited.2
  change changed.state.nextNode≤state.certificate.next+2 ∧ changed.state.nextSlot≤state.nextSlot+input.length+2
  have beforeNode : pending.view.nextNode=state.certificate.next := prepared.1
  have beforeSlot : pending.view.nextSlot=state.nextSlot+pending.rows.length := prepared.2
  omega

theorem start_entry (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat) (V pre suffix input : List Nat)
    (state : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat)
    (supported : StoredExecutable.Supported state) (position : PositionStore.Store Nat)
    (oldCells : Nat → List Nat) (oldShape : Shape Nat)
    (hr : r∈V) (hn : V.Nodup) (ho : RootedOrder E r V (pre++pivot::suffix))
    (hp : PrefixVisited.Positions position (pre++pivot::suffix))
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (hm : CertificateMachine.Model (StoredExecutable.correct state done (pre.length+1) supported input ins pivot y).state cells order shape)
    (hd : CertificateLeafMap.Rep (StoredExecutable.correct state done (pre.length+1) supported input ins pivot y).done shape)
    (hh : interpret cells shape=Dynamic.amend ins pivot y (pre.length+1) (History.cut (pre.length+1) (interpret oldCells oldShape)))
    (he : Equiv (interpret cells shape) (History.run (Dynamic.update ins E pivot y) 1 (pre++[pivot]) (Size.initial r V)))
    (hrows : order.map cells=fringe (interpret cells shape)) :
    let corrected := StoredExecutable.correct state done (pre.length+1) supported input ins pivot y
    let start := StoredUpdate.start corrected position (pre.length+1)
    let history := Dynamic.amend ins pivot y (pre.length+1) (History.cut (pre.length+1) (interpret oldCells oldShape))
    LeafMachine.Model start (pre++[pivot]) history ∧
    Ready (Dynamic.update ins E pivot y) r V (pre++[pivot]) history ∧
    start.visited=(fun v => (start.done v).isSome) := by
  let kept := pre++[pivot]
  let corrected := StoredExecutable.correct state done (pre.length+1) supported input ins pivot y
  let start := StoredUpdate.start corrected position (pre.length+1)
  let history := Dynamic.amend ins pivot y (pre.length+1) (History.cut (pre.length+1) (interpret oldCells oldShape))
  have seen := IndexedUpdate.prefix_index_seen position pre pivot suffix hp ho.2.1
  have model := StoredUpdate.start_model corrected position (pre.length+1) cells order shape kept history hm hd hh hrows seen
  have distinct : pivot∉pre := by
    intro hv
    exact (List.nodup_append.mp ho.2.1).2.2 pivot hv pivot List.mem_cons_self rfl
  have validOld : Execution.Valid E r [] 1 (kept++suffix) (Size.initial r V) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using ho.2.2.2
  have prefixValid := ((Completion.valid_append E r [] kept suffix 1 (Size.initial r V)).mp validOld).1
  have valid := Execution.valid_through_tail ins E r pivot y pre [] 1 (Size.initial r V) distinct (by simp) prefixValid
  have equivalent : Equiv history (History.run (Dynamic.update ins E pivot y) 1 kept (Size.initial r V)) := by
    have adjusted := he
    rw [hh] at adjusted
    exact adjusted
  have ready := Completion.ready_equiv _ r V kept history _ (Completion.ready_prefix _ r V kept hr hn (by simp [kept]) valid) equivalent
  refine ⟨model,ready,?_⟩
  exact PaperDoneVisited.recorded_visited (Dynamic.update ins E pivot y) r V kept cells shape corrected.done start.visited
    hr hn valid he hd seen

end DynamicLexBFS.PaperStoredResumeSource

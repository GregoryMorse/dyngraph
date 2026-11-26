module

public import LNF.Reducible.SourceUfRejectGuardBinding

public section

/-! Actual prepared dry-run writes cannot mutate existing graph rows: body/work
    are freshly allocated; find compresses attribute objects only. Original
    graph dictionaries and ALL referenced native rows survive actual DFS/dry
    execution. No desired AFTER reads, memory or graph frame is assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem assign_set {before after : OwnedHeap} {item address : Nat} {name : String}
    {value : Value} {values : List Value} (typed : before.heap address = some (.set values))
    (run : ownedTreeAttributeAssign before item name value = some after) : after.heap address = before.heap address := by
  have actual := ownedTreeAttributeAssign_heapRun run
  cases targetTyped : before.heap item <;> simp [treeAttributeAssign,targetTyped] at actual
  rename_i object
  cases object <;> simp at actual
  have separate : address ≠ item := by
    intro same; rw [same,targetTyped] at typed; cases typed
  exact treeAttributeAssign_other targetTyped (ownedTreeAttributeAssign_heapRun run) separate

private theorem compression_set {before after : OwnedHeap} {root item address : Nat} {values : List Value}
    (typed : before.heap address = some (.set values))
    (run : SourceOfflineDsuCompressionRun root item before after) :
    after.heap address = before.heap address ∧ after.owners = before.owners := by
  induction run with
  | done => exact ⟨rfl,rfl⟩
  | next read guard assignmentRead write tail ih =>
    have first := assign_set typed write
    have next := ih (first.trans typed)
    exact ⟨next.1.trans first,next.2.trans (ownedTreeAttributeAssign_owners write)⟩

private theorem find_set {before after : OwnedHeap} {self address : Nat} {key value : Int} {values : List Value}
    (typed : before.heap address = some (.set values))
    (run : SourceOfflineDsuFindRun self key before value after) :
    after.heap address = before.heap address ∧ after.owners address = before.owners address := by
  cases run with
  | find lookup internal valueRead =>
    cases internal with
    | find walk compression =>
      have result := compression_set typed compression
      exact ⟨result.1,congrFun result.2 address⟩

private theorem allocation_set {before after : OwnedHeap} {address allocated : Nat} {values : List Value}
    {role : StorageRole} {object : Object}
    (typed : before.heap address = some (.set values))
    (run : allocateOwned before allocated role object = some after) :
    after.heap address = before.heap address ∧ after.owners address = before.owners address := by
  have different : address ≠ allocated := by
    intro same
    rw [same,allocateOwned_fresh run] at typed
    cases typed
  have owners := (allocateOwned_result run).2
  exact ⟨allocateOwned_existingObjects run _ _ typed,by simp [owners,different]⟩

private theorem pop_set {before after : OwnedHeap} {work address : Nat} {v : Int}
    (different : address ≠ work) (run : SourceLnfSetPopRun work before v after) :
    after.heap address = before.heap address ∧ after.owners address = before.owners address := by
  cases run with
  | pop remove => exact ⟨sourceNativeGraphSetRun_addressFrame different remove,rfl⟩

private theorem scan_set {layout : UfDryRunLayout} {work address : Nat} {rv : Int} {nodes : List Int} {before after : OwnedHeap}
    (different : address ≠ work) (run : SourceUfDryPredScanRun layout work rv nodes before after) :
    after.heap address = before.heap address ∧ after.owners address = before.owners address := by
  induction run with
  | done => exact ⟨rfl,rfl⟩
  | self same tail ih => exact ih
  | back differentNode tree intervals guard tail ih => exact ih
  | add differentNode tree intervals guard call tail ih =>
    exact ⟨ih.1.trans (sourceNativeGraphSetRun_addressFrame different call),ih.2⟩

private theorem loop_set {layout : UfDryRunLayout} {head : Int} {body work address : Nat}
    {before after : OwnedHeap} {result : UfDryRunOutcome} {values : List Value}
    (typed : before.heap address = some (.set values)) (notBody : address ≠ body) (notWork : address ≠ work)
    (run : SourceUfDryLoopRun layout head body work before after result) :
    after.heap address = before.heap address ∧ after.owners address = before.owners address := by
  induction run with
  | done => exact ⟨rfl,rfl⟩
  | skip length positive pop lpRead find guard tail ih =>
    have popped := pop_set notWork pop
    have found := find_set (popped.1.trans typed) find
    have final := ih (found.1.trans (popped.1.trans typed))
    exact ⟨final.1.trans (found.1.trans popped.1),final.2.trans (found.2.trans popped.2)⟩
  | foreign length positive pop lpRead find guard foreign =>
    have popped := pop_set notWork pop
    have found := find_set (popped.1.trans typed) find
    exact ⟨found.1.trans popped.1,found.2.trans popped.2⟩
  | escape length positive pop lpRead find guard foreign intervals ancestor =>
    have popped := pop_set notWork pop
    have found := find_set (popped.1.trans typed) find
    exact ⟨found.1.trans popped.1,found.2.trans popped.2⟩
  | advance length positive pop lpRead find guard foreign intervals ancestor add predRead rowRead enumerate scan tail ih =>
    have popped := pop_set notWork pop
    have found := find_set (popped.1.trans typed) find
    have added := sourceNativeGraphSetRun_addressFrame notBody add
    have scanned := scan_set notWork scan
    have entry := scanned.1.trans (added.trans (found.1.trans popped.1))
    have final := ih (entry.trans typed)
    exact ⟨final.1.trans entry,final.2.trans (scanned.2.trans (found.2.trans popped.2))⟩

theorem sourceUfDryRunExtend_setFrame {layout : UfDryRunLayout} {head : Int} {seeds body address : Nat}
    {before after : OwnedHeap} {result : UfDryRunOutcome} {values : List Value}
    (typed : before.heap address = some (.set values))
    (run : SourceUfDryRunExtendRun layout head seeds before after result body) :
    after.heap address = before.heap address ∧ after.owners address = before.owners address := by
  cases run with
  | @run _ work allocated copied _ _ bodySet workSet loop =>
    have first := allocation_set typed bodySet
    have notBody : address ≠ body := by
      intro same
      rw [same,allocateOwned_fresh bodySet] at typed
      cases typed
    cases workSet with
    | copy read unique enumeration allocate =>
      have current := first.1.trans typed
      have second := allocation_set current allocate
      have notWork : address ≠ work := by
        intro same
        rw [same,allocateOwned_fresh allocate] at current
        cases current
      have last := loop_set (second.1.trans current) notBody notWork loop
      exact ⟨last.1.trans (second.1.trans first.1),last.2.trans (second.2.trans first.2)⟩

private theorem dry_registry {before after : OwnedHeap} {graph : Nat} {layout : UfDryRunLayout}
    {head : Int} {seeds body : Nat} {result : UfDryRunOutcome}
    (registry : GraphCellRegistry before graph)
    (run : SourceUfDryRunExtendRun layout head seeds before after result body) :
    GraphCellRegistry after graph ∧ after.heap graph = before.heap graph := by
  obtain ⟨entries,order,typed⟩ := registry.typed
  have dict := sourceUfDryRunExtend_dictionaryFrame typed run
  refine ⟨⟨dict.2.trans registry.owned,⟨entries,order,dict.1.trans typed⟩,?_⟩,dict.1⟩
  intro key value read
  have old : readSubscript before.heap (.reference graph) (.integer key) = some value := by
    simpa only [readSubscript,dict.1] using read
  obtain ⟨cell,values,reference,owned,setTyped⟩ := registry.cells key value old
  have row := sourceUfDryRunExtend_setFrame setTyped run
  exact ⟨cell,values,reference,row.2.trans owned,row.1.trans setTyped⟩

/-- Protect both dictionaries and every original referenced row through the
    ACTUAL insertion DFS and dry call, including non-endpoint graph rows. -/
theorem sourceUfReject_graphRows_afterDry
    {inserted probed after : OwnedHeap} {tree children intervals reverse succ pred : Nat} {x y head : Int}
    {layout : UfDryRunLayout} {seeds body : Nat} {result : UfDryRunOutcome}
    (storage : CallerGraphStorage inserted tree children intervals reverse succ pred)
    (dfs : SourceCallerInsertionDfsRun tree children intervals reverse succ x y inserted probed)
    (dry : SourceUfDryRunExtendRun layout head seeds probed after result body) :
    GraphCellRegistry after succ ∧ GraphCellRegistry after pred ∧
    after.heap succ = inserted.heap succ ∧ after.heap pred = inserted.heap pred ∧
    ∀ dictionary, (dictionary = succ ∨ dictionary = pred) → ∀ key cell,
      readSubscript inserted.heap (.reference dictionary) (.integer key) = some (.reference cell) →
      readSubscript after.heap (.reference dictionary) (.integer key) = some (.reference cell) ∧
      after.heap cell = inserted.heap cell ∧ after.owners cell = inserted.owners cell := by
  have dfsResult := sourceCallerInsertionDfsRun_result storage dfs
  have graphFrame := dfsResult.2.2.1
  have succDry := dry_registry dfsResult.1.successors dry
  have predDry := dry_registry dfsResult.1.predecessors dry
  have succDfs := graphFrame _ _ storage.successors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])
  have predDfs := graphFrame _ _ storage.predecessors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])
  have succFrame := succDry.2.trans succDfs.1
  have predFrame := predDry.2.trans predDfs.1
  refine ⟨succDry.1,predDry.1,succFrame,predFrame,?_⟩
  intro dictionary selected key cell read
  have registry : GraphCellRegistry inserted dictionary := by
    rcases selected with rfl | rfl
    · exact storage.successors
    · exact storage.predecessors
  have dictFrame : after.heap dictionary = inserted.heap dictionary := by
    rcases selected with rfl | rfl
    · exact succFrame
    · exact predFrame
  obtain ⟨actual,values,reference,owned,typed⟩ := registry.cells key (.reference cell) read
  have same : cell = actual := by injection reference
  subst actual
  have first := graphFrame _ _ owned (by simp [GraphPayloadRegion,graphSuccessorRole])
  have second := sourceUfDryRunExtend_setFrame (first.1.trans typed) dry
  exact ⟨by simpa only [readSubscript,dictFrame] using read,
    second.1.trans first.1,second.2.trans first.2⟩

/-- Derive insertion-phase graph storage from original storage and actual caller runs. -/
theorem sourceUfReject_insertedStorage {before captured registered inserted : OwnedHeap}
    {self successors predecessors token : Nat} {targets : UfInsertionTargets}
    {saved : UfInsertionSaved} {links : List UfSavedLink} {x y : Int}
    {parentRole typeRole : StorageRole} {attrs : String → Option Value} {order : List String}
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse successors)
    (predRegistry : GraphCellRegistry before predecessors)
    (parentOwned : before.owners targets.parents = some parentRole)
    (typeOwned : before.owners targets.types = some typeRole)
    (selfOwned : before.owners self = some (.privateStorage token))
    (parentAllowed : MaintainedAuxiliaryRole parentRole) (typeAllowed : MaintainedAuxiliaryRole typeRole)
    (parentExcluded : ¬ SnapshotPayloadRegion parentRole) (typeExcluded : ¬ SnapshotPayloadRegion typeRole)
    (selfExcluded : ¬ SnapshotPayloadRegion (.privateStorage token))
    (notGraph : token ≠ 5) (notSet : token ≠ 6)
    (lpTyped : before.heap targets.lp = some (.attributes attrs order)) (different : targets.lp ≠ self)
    (forestOwned : before.owners targets.forest = some (.privateStorage 72))
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (registration : SourceUfCallerRegistrationRun self successors predecessors targets x y captured registered)
    (edge : SourceCallerEdgeRun .add successors predecessors x y registered inserted)
 :
    CallerGraphStorage inserted targets.tree targets.children targets.intervals targets.reverse successors predecessors := by
  have history := sourceUfInsertionCapture_history storage capture
  have current := maintainedHistory_projection storage history
  have owners := maintainedHistory_oldOwners storage history
  have predStorage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse predecessors :=
    ⟨storage.core,predRegistry⟩
  have currentPred := (maintainedHistory_projection predStorage (sourceUfInsertionCapture_history predStorage capture)).graph
  have frame := sourceUfInsertionCapture_existingFrame capture
  have reg : MaintainedBackendStorage registered targets.tree targets.children targets.intervals targets.reverse successors ∧
      GraphCellRegistry registered predecessors ∧
      (∀ address role, captured.owners address = some role → registered.owners address = some role) := by
    cases registration with
    | register loop =>
      have actual := sourceUfRegisterNodesRun_frames current currentPred (owners _ _ parentOwned) (owners _ _ typeOwned)
        (owners _ _ selfOwned) parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet
        ((frame _ _ lpTyped).trans lpTyped) different (sourceUfInsertionCapture_forestRead lpTyped capture)
        (owners _ _ forestOwned) loop
      exact ⟨actual.1,actual.2.1,actual.2.2.2.1⟩
  have registeredStorage : CallerGraphStorage registered targets.tree targets.children targets.intervals targets.reverse successors predecessors :=
    ⟨reg.1.core,reg.1.graph,reg.2.1⟩
  have insertedStorage := sourceCallerEdgeRun_storage registeredStorage edge
  exact insertedStorage

end LNF.Reducible.DfsD3

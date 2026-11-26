module

public import LNF.Reducible.SourceUfDfsLinkFrame
import LNF.Reducible.SourceDfsCallerReadFrames
public import LNF.Reducible.SourceUfCallerRegistration

public section

/-! Actual prepared UF caller prefix: capture, selected complete registration,
    paired candidate edge insertion and actual incremental DFS. Current native
    storage and every saved input are derived, not AFTER frame premises.
    The existing DFS adapter retains its explicit BEFORE Jungle/graph/read domain. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem capture_dfsTupleOwner {before after : OwnedHeap}
    {self graph : Nat} {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse graph)
    (run : SourceUfInsertionCaptureRun self targets saved before links after) : after.owners saved.dfsTuple = some (.privateStorage 32) := by
  cases run with
  | capture treeRead intRead revRead dfs childRead childCopy intCopy lpRead forestRead forestCopy lpAgain forestAgain linkCopy parentsRead parentsCopy typesRead typesCopy countsRead countsCopy workRead sizeRead returnTuple =>
    rename_i d c i f l p t n
    have hDfs := sourceDfsSnapshot_history storage dfs
    have sDfs := maintainedHistory_projection storage hDfs
    have hChild := snapshotShallow_history (tree := targets.tree) (children := targets.children)
      (intervals := targets.intervals) (reverse := targets.reverse) (graph := graph) childCopy
    have hInt := snapshotShallow_history (tree := targets.tree) (children := targets.children)
      (intervals := targets.intervals) (reverse := targets.reverse) (graph := graph) intCopy
    have hForest := snapshotShallow_history (tree := targets.tree) (children := targets.children)
      (intervals := targets.intervals) (reverse := targets.reverse) (graph := graph) forestCopy
    have hLinks := sourceUfLinksCapture_history (tree := targets.tree) (children := targets.children)
      (intervals := targets.intervals) (reverse := targets.reverse) (graph := graph) linkCopy
    have hParents := snapshotShallow_history (tree := targets.tree) (children := targets.children)
      (intervals := targets.intervals) (reverse := targets.reverse) (graph := graph) parentsCopy
    have hTypes := snapshotShallow_history (tree := targets.tree) (children := targets.children)
      (intervals := targets.intervals) (reverse := targets.reverse) (graph := graph) typesCopy
    have hCounts := snapshotList_history (tree := targets.tree) (children := targets.children)
      (intervals := targets.intervals) (reverse := targets.reverse) (graph := graph) countsCopy
    have hReturn : MaintainedBackendHistory targets.tree targets.children targets.intervals targets.reverse graph _ _ :=
      .allocate returnTuple (.done _)
    have sChild := maintainedHistory_projection sDfs hChild
    have sInt := maintainedHistory_projection sChild hInt
    have sForest := maintainedHistory_projection sInt hForest
    have sLinks := maintainedHistory_projection sForest hLinks
    have sParents := maintainedHistory_projection sLinks hParents
    have sTypes := maintainedHistory_projection sParents hTypes
    have sCounts := maintainedHistory_projection sTypes hCounts
    have lateTypes := maintainedBackendHistory_trans hCounts hReturn
    have lateParents := maintainedBackendHistory_trans hTypes lateTypes
    have lateLinks := maintainedBackendHistory_trans hParents lateParents
    have lateForest := maintainedBackendHistory_trans hLinks lateLinks
    have linkOwners := sourceUfLinksCapture_savedOwners sForest linkCopy
    have late := maintainedBackendHistory_trans hChild
      (maintainedBackendHistory_trans hInt (maintainedBackendHistory_trans hForest lateForest))
    have tupleOwned : d.owners saved.dfsTuple = some (.privateStorage 32) := by
      cases dfs with
      | snapshot childField child parentField parent rootField roots level clock rev tuple =>
        exact (allocateOwned_new_role tuple).1
    exact maintainedHistory_oldOwners sDfs late _ _ tupleOwned

theorem sourceUfCaller_registrationDfsProbeSavedMemory {before captured registered inserted after : OwnedHeap}
    {self successors predecessors token : Nat} {targets : UfInsertionTargets}
    {saved : UfInsertionSaved} {links : List UfSavedLink} {data : UfInsertionPayload} {x y : Int}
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
    (reads : UfInsertionPayloadReads before.heap targets data)
    (items : ∀ key item, data.forest key = some (.reference item) → ∃ object, before.heap item = some object)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (registration : SourceUfCallerRegistrationRun self successors predecessors targets x y captured registered)
    (edge : SourceCallerEdgeRun .add successors predecessors x y registered inserted)
    (dfs : SourceCallerInsertionDfsRun targets.tree targets.children targets.intervals targets.reverse successors x y inserted after) :
    UfInsertionSavedMemory after saved ∧ UfInsertionOuterSavedMemory after saved links ∧
    UfInsertionPayloadContents after.heap saved data ∧
    after.owners saved.dfsTuple = some (.privateStorage 32) ∧
    after.heap saved.tuple = some (.array (ufInsertionTupleValues targets saved)) ∧
    after.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))) ∧
    UfSavedLinksContents after.heap links ∧
    CallerGraphStorage after targets.tree targets.children targets.intervals targets.reverse successors predecessors := by
  have registeredData := sourceUfCaller_registrationProbeSavedMemory storage predRegistry parentOwned typeOwned selfOwned
    parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different
    forestOwned reads items capture registration
  have history := sourceUfInsertionCapture_history storage capture
  have current := maintainedHistory_projection storage history
  have owners := maintainedHistory_oldOwners storage history
  have predStorage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse predecessors :=
    ⟨storage.core,predRegistry⟩
  have currentPred := (maintainedHistory_projection predStorage (sourceUfInsertionCapture_history predStorage capture)).graph
  have frame := sourceUfInsertionCapture_existingFrame capture
  have outer := sourceUfInsertionCapture_outerSavedMemory storage capture
  have tupleOwner := capture_dfsTupleOwner storage capture
  have loopOwners : ∀ address role, captured.owners address = some role → registered.owners address = some role := by
    cases registration with
    | register loop =>
      exact (sourceUfRegisterNodesRun_frames current currentPred (owners _ _ parentOwned) (owners _ _ typeOwned)
        (owners _ _ selfOwned) parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet
        ((frame _ _ lpTyped).trans lpTyped) different (sourceUfInsertionCapture_forestRead lpTyped capture)
        (owners _ _ forestOwned) loop).2.2.2.1
  have registeredStorage : CallerGraphStorage registered targets.tree targets.children targets.intervals targets.reverse successors predecessors :=
    ⟨registeredData.2.2.2.2.2.1.core,registeredData.2.2.2.2.2.1.graph,registeredData.2.2.2.2.2.2⟩
  have insertedStorage := sourceCallerEdgeRun_storage registeredStorage edge
  have dfsResult := sourceCallerInsertionDfsRun_result insertedStorage dfs
  have payload := snapshotPayloadFrame_trans (sourceCallerEdgeRun_snapshotFrame registeredStorage edge) dfsResult.2.1
  have linkFrame := sourceCallerInsertionDfsRun_ufLinkFrame insertedStorage dfs
  have nonSet := sourceCallerEdgeRun_nonSetFrame edge
  have edgeOwners : inserted.owners = registered.owners := by cases edge; rfl
  have arrays : ∀ address token values, registered.heap address = some (.array values) →
      registered.owners address = some (.privateStorage token) → token ∈ [90,91,92] →
      after.heap address = registered.heap address ∧ after.owners address = registered.owners address := by
    intro address token values typed owned member
    have first := nonSet _ _ typed trivial
    have currentOwned : inserted.owners address = some (.privateStorage token) := by rw [edgeOwners]; exact owned
    have next := linkFrame _ _ currentOwned member
    exact ⟨next.1.trans first,next.2.trans (congrFun edgeOwners address)⟩
  have memory := registeredData.1
  have contents := registeredData.2.1
  have native : UfInsertionPayloadContents after.heap saved data :=
    ⟨snapshotContents_payloadFrame memory.dfs contents.dfs payload,
      (payload _ _ (loopOwners _ _ tupleOwner) (by simp [SnapshotPayloadRegion])).1.trans contents.dfsTuple,
      (payload _ _ memory.childRowsOwned (by simp [SnapshotPayloadRegion])).1.trans contents.children,
      (payload _ _ memory.intervalRowsOwned (by simp [SnapshotPayloadRegion])).1.trans contents.intervals,
      (payload _ _ (loopOwners _ _ outer.forest) (by simp [SnapshotPayloadRegion])).1.trans contents.forest,
      (payload _ _ (loopOwners _ _ outer.parents) (by simp [SnapshotPayloadRegion])).1.trans contents.parents,
      (payload _ _ (loopOwners _ _ outer.types) (by simp [SnapshotPayloadRegion])).1.trans contents.types,
      (payload _ _ (loopOwners _ _ outer.counts) (by simp [SnapshotPayloadRegion])).1.trans contents.counts⟩
  have tuple := arrays _ 92 _ registeredData.2.2.1 (loopOwners _ _ outer.tuple) (by simp)
  have list := arrays _ 90 _ registeredData.2.2.2.1 (loopOwners _ _ outer.linksOwned) (by simp)
  have rows := fun link member => arrays _ 91 _ (registeredData.2.2.2.2.1 link member) (loopOwners _ _ (outer.rows link member)) (by simp)
  have finalOuter : UfInsertionOuterSavedMemory after saved links :=
    ⟨(payload _ _ (loopOwners _ _ outer.forest) (by simp [SnapshotPayloadRegion])).2.trans (loopOwners _ _ outer.forest),
      list.2.trans (loopOwners _ _ outer.linksOwned),
      (fun link member => (rows link member).2.trans (loopOwners _ _ (outer.rows link member))),
      (payload _ _ (loopOwners _ _ outer.parents) (by simp [SnapshotPayloadRegion])).2.trans (loopOwners _ _ outer.parents),
      (payload _ _ (loopOwners _ _ outer.types) (by simp [SnapshotPayloadRegion])).2.trans (loopOwners _ _ outer.types),
      (payload _ _ (loopOwners _ _ outer.counts) (by simp [SnapshotPayloadRegion])).2.trans (loopOwners _ _ outer.counts),
      tuple.2.trans (loopOwners _ _ outer.tuple)⟩
  exact ⟨ufInsertionSavedMemory_payloadFrame memory payload,finalOuter,native,
    (payload _ _ (loopOwners _ _ tupleOwner) (by simp [SnapshotPayloadRegion])).2.trans (loopOwners _ _ tupleOwner),
    tuple.1.trans registeredData.2.2.1,list.1.trans registeredData.2.2.2.1,
    (fun link member => (rows link member).1.trans (registeredData.2.2.2.2.1 link member)),dfsResult.1⟩

end LNF.Reducible.DfsD3

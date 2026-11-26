import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible');s=(f/'SourceUfCallerRegistration.lean').read_text()
a=s.index('private theorem capture_dfsTupleOwner');b=s.index('\ndef sourceUfNewlyAdded',a)
helper=s[a:b]
a=s.index('theorem sourceUfCaller_registrationProbeSavedMemory');b=s.index(' :\n    UfInsertionSavedMemory after saved',a)
sig=s[a:b].replace('sourceUfCaller_registrationProbeSavedMemory','sourceUfCaller_registrationDfsProbeSavedMemory').replace('{before captured after : OwnedHeap}','{before captured registered inserted after : OwnedHeap}').replace('x y captured after','x y captured registered')
header='''import LNF.Reducible.SourceUfDfsLinkFrame
import LNF.Reducible.SourceDfsCallerReadFrames

/-! Actual prepared UF caller prefix: capture, selected complete registration,
    paired candidate edge insertion and actual incremental DFS. Current native
    storage and every saved input are derived, not AFTER frame premises.
    The existing DFS adapter retains its explicit BEFORE Jungle/graph/read domain. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''
tail='''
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
'''
(f/'SourceUfRegistrationDfsProbe.lean').write_text(header+helper+'\n'+sig+tail)

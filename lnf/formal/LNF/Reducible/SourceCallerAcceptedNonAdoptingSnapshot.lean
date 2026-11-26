module

public import LNF.Reducible.SourceCallerMixedOuterJungle
import LNF.Reducible.SourceCallerInsertionRegistryFrame
import LNF.Reducible.SourceCallerFixedVertexEntry
import LNF.Reducible.SourceCallerNonTreeDeletionSnapshot
import LNF.Reducible.SourceCallerRootSnapshotReads

public section

/-! Actual accepted non-adopting caller preservation. The guard is the actual
final native parent read, not an unchanged-state certificate. Native constructor
and graph assumptions are BEFORE; SourceOuterMemory is derived internally. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

theorem sourceTreeParentRead_ownedTreeFrame {before after : OwnedHeap}
    {tree children intervals reverse : Nat} (storage : BackendStorageCore before tree children intervals reverse)
    (frame : OwnedTreeFrame before after) (key : Value) :
    sourceTreeParentRead after.heap (.reference tree) key =
      sourceTreeParentRead before.heap (.reference tree) key := by
  have attributes := ownedTreeFrame_attribute frame storage.fields.owned
  cases field : readAttribute before.heap (.reference tree) "pred" with
  | none => simp [sourceTreeParentRead,attributes,field]
  | some value =>
    obtain ⟨address,equal,owned⟩ := storage.fields.fields "pred" .parentDictionary rfl value field
    subst value
    have same := (frame address .parentDictionary owned rfl).1
    cases key <;> simp [sourceTreeParentRead,attributes,field,readSubscript,same]

theorem sourceCallerInsertionDfsRun_nonAdopting_existingObjects
    {before after : OwnedHeap} {tree children intervals reverse graph pred : Nat} {source target : Int}
    (storage : CallerGraphStorage before tree children intervals reverse graph pred)
    (run : SourceCallerInsertionDfsRun tree children intervals reverse graph source target before after)
    (nonAdoption : sourceTreeParentRead after.heap (.reference tree) (.integer target) ≠ some (.integer source)) :
    ExistingObjectFrame before.heap after.heap := by
  cases run with
  | @execute V instanceV J x y layout successors env hierarchy clock produced treeAddress childAddress intervalAddress reverseAddress graphAddress sourceLabel targetLabel graphReads reads parents pre post actual =>
    have shaped : CallerGraphStorage before layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph pred := by
      simpa only [treeAddress,childAddress,intervalAddress,reverseAddress,graphAddress] using storage
    have memory := jointBackendStorage_outerMemory
      (maintainedStorage_currentJoint (callerGraphStorage_successors shaped) rfl graphReads) reads
    exact sourceInsertionLiteral_nonAdopting_frame memory parents pre post actual
      (by simpa only [treeAddress,sourceLabel,targetLabel] using nonAdoption)

theorem sourceRedSeqInsertionProbeRun_nonAdopting_snapshotReads
    {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture}
    {source target : Int} {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload} {accepted : Bool}
    (memory : SourceJointCallerMemory before layout)
    (reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data)
    (run : SourceRedSeqInsertionProbeRun layout capture source target snapshot before after accepted)
    (nonAdoption : sourceTreeParentRead after.heap (.reference layout.dfs.tree) (.integer target) ≠ some (.integer source)) :
    DfsSnapshotReads after.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data ∧
      ExistingObjectFrame before.heap after.heap := by
  cases run with
  | probe save dfsOperands dfs lnfOperands callback =>
    have captured := sourceJointCallerMemory_snapshot memory save
    have dfser := sourceJointCallerMemory_insertionDfs captured dfs
    have callbackFrame := (sourceLnfInsertionCallbackRun_probe dfser.storage dfser.lnf callback rfl).2.1
    have outside := (sourceLnfInsertionCallbackRun_result dfser.storage dfser.lnf callback).2.2
    have parentFrame := sourceTreeParentRead_ownedTreeFrame dfser.storage.core
      (sourceLnfOutsideFrame_ownedTree outside) (.integer target)
    have native := sourceCallerInsertionDfsRun_nonAdopting_existingObjects captured.storage dfs
      (by simpa only [parentFrame] using nonAdoption)
    have all := existingObjects_trans (sourceDfsSnapshot_existingFrame save)
      (existingObjects_trans native callbackFrame)
    exact ⟨dfsSnapshotReads_existingObjects reads all,all⟩

theorem sourceRedSeqInsertionRun_acceptedNonAdopting_snapshotReads
    {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture}
    {source target : Int} {data : DfsSnapshotPayload}
    (memory : SourceJointCallerMemory before layout)
    (sourcePresent : readSubscript before.heap (.reference layout.successors) (.integer source) ≠ none)
    (targetPresent : readSubscript before.heap (.reference layout.successors) (.integer target) ≠ none)
    (reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data)
    (run : SourceRedSeqInsertionRun layout capture source target before after (.returned true))
    (nonAdoption : sourceTreeParentRead after.heap (.reference layout.dfs.tree) (.integer target) ≠ some (.integer source)) :
    DfsSnapshotReads after.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data := by
  cases run with
  | accepted register insert savedReads probe applyOperands apply =>
    have registered := sourceCallerInsertionRegisterLoop_existingKeys memory
      (by intro node member; simp only [List.mem_cons,List.not_mem_nil,or_false] at member
          rcases member with same | same
          · subst node; exact sourcePresent
          · subst node; exact targetPresent) register
    subst registered
    have inserted := sourceJointCallerMemory_edge memory insert
    have insertedReads := sourceCallerEdgeRun_dfsReads reads insert
    have probed := (sourceRedSeqInsertionProbeRun_result inserted savedReads probe).1
    have outside := (sourceLnfInsertionCallbackRun_result probed.storage probed.lnf apply).2.2
    have treeFrame := sourceLnfOutsideFrame_ownedTree outside
    have parentFrame := sourceTreeParentRead_ownedTreeFrame probed.storage.core treeFrame (.integer target)
    have probeReads := (sourceRedSeqInsertionProbeRun_nonAdopting_snapshotReads inserted insertedReads probe
      (by simpa only [parentFrame] using nonAdoption)).1
    exact dfsSnapshotReads_treeClockFrames probed.storage.core probeReads treeFrame
      (sourceLnfOutsideFrame_clockPayload outside)

end LNF.Reducible.DfsD3

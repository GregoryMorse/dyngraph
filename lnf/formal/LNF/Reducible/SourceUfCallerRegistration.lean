module

public import LNF.Reducible.SourceUfRegistrationDomain

public section

/-! Prepared add_edge selects original missing endpoints, deduplicates in source
    order, and executes complete add_node for each. Capture and every head
    derive the next native domain; saved contents are conclusions. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem capture_graphRegistry {before captured : OwnedHeap}
    {self successors predecessors : Nat} {targets : UfInsertionTargets}
    {saved : UfInsertionSaved} {links : List UfSavedLink}
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse successors)
    (registry : GraphCellRegistry before predecessors)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured) :
    GraphCellRegistry captured predecessors := by
  have frame := sourceUfInsertionCapture_existingFrame capture
  have history := sourceUfInsertionCapture_history storage capture
  have owners := maintainedHistory_oldOwners storage history
  obtain ⟨entries,order,typed⟩ := registry.typed
  have dictFrame := frame _ _ typed
  refine ⟨owners _ _ registry.owned,⟨entries,order,dictFrame.trans typed⟩,?_⟩
  intro key value read
  have old : readSubscript before.heap (.reference predecessors) (.integer key) = some value := by
    simpa only [readSubscript,dictFrame] using read
  obtain ⟨address,values,reference,owned,setTyped⟩ := registry.cells key value old
  exact ⟨address,values,reference,owners _ _ owned,(frame _ _ setTyped).trans setTyped⟩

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

@[expose] def sourceUfNewlyAdded (heap : Heap) (successors : Nat) (x y : Int) : List Int :=
  (if readSubscript heap (.reference successors) (.integer x) = none then [x] else []) ++
  (if y ≠ x ∧ readSubscript heap (.reference successors) (.integer y) = none then [y] else [])

theorem sourceUfNewlyAdded_membership (heap : Heap) (successors : Nat) (x y key : Int) :
    key ∈ sourceUfNewlyAdded heap successors x y ↔
      (key = x ∨ key = y) ∧ readSubscript heap (.reference successors) (.integer key) = none := by
  by_cases same : y = x
  · subst y
    by_cases keyEq : key = x <;>
      by_cases absent : readSubscript heap (.reference successors) (.integer x) = none <;>
      simp_all [sourceUfNewlyAdded]
  · by_cases keyX : key = x <;> by_cases keyY : key = y <;>
      by_cases first : readSubscript heap (.reference successors) (.integer x) = none <;>
      by_cases second : readSubscript heap (.reference successors) (.integer y) = none <;>
      simp_all [sourceUfNewlyAdded]

theorem sourceUfNewlyAdded_noDuplicates (heap : Heap) (successors : Nat) (x y : Int) :
    (sourceUfNewlyAdded heap successors x y).Nodup := by
  by_cases same : y = x
  · subst y
    by_cases first : readSubscript heap (.reference successors) (.integer x) = none <;>
      simp [sourceUfNewlyAdded,first]
  · by_cases first : readSubscript heap (.reference successors) (.integer x) = none <;>
      by_cases second : readSubscript heap (.reference successors) (.integer y) = none <;>
      simp [sourceUfNewlyAdded,same,first,second,Ne.symm same]

inductive SourceUfRegisterNodesRun (self successors predecessors : Nat) (targets : UfInsertionTargets) :
    List Int → OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceUfRegisterNodesRun self successors predecessors targets [] state state
  | next {node : Int} {nodes : List Int} {before middle after : OwnedHeap}
      (head : SourceUfAddNodeRun self successors predecessors targets.tree targets.children targets.intervals targets.reverse
        targets.parents targets.types targets.lp node before middle)
      (tail : SourceUfRegisterNodesRun self successors predecessors targets nodes middle after) :
      SourceUfRegisterNodesRun self successors predecessors targets (node::nodes) before after

inductive SourceUfCallerRegistrationRun (self successors predecessors : Nat) (targets : UfInsertionTargets)
    (x y : Int) (before : OwnedHeap) : OwnedHeap → Prop where
  | register {after : OwnedHeap}
      (loop : SourceUfRegisterNodesRun self successors predecessors targets
        (sourceUfNewlyAdded before.heap successors x y) before after) :
      SourceUfCallerRegistrationRun self successors predecessors targets x y before after

theorem sourceUfRegisterNodesRun_frames {before after : OwnedHeap}
    {self successors predecessors token : Nat} {targets : UfInsertionTargets} {nodes : List Int}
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
    (forestRead : sourceOfflineDsuForest before.heap targets.lp = some targets.forest)
    (forestOwned : before.owners targets.forest = some (.privateStorage 72))
    (run : SourceUfRegisterNodesRun self successors predecessors targets nodes before after) :
    MaintainedBackendStorage after targets.tree targets.children targets.intervals targets.reverse successors ∧
    GraphCellRegistry after predecessors ∧ after.heap targets.lp = before.heap targets.lp ∧
    (∀ address role, before.owners address = some role → after.owners address = some role) ∧
    SnapshotPayloadFrame before after ∧
    (∀ address token values, before.heap address = some (.array values) →
      before.owners address = some (.privateStorage token) → token ≠ 72 → after.heap address = before.heap address) ∧
    (∀ saved, UfInsertionSavedMemory before saved → UfInsertionSavedMemory after saved) := by
  induction run with
  | done =>
    exact ⟨storage,predRegistry,rfl,(fun _ _ h => h),(fun _ _ _ _ => ⟨rfl,rfl⟩),
      (fun _ _ _ _ _ _ => rfl),(fun _ h => h)⟩
  | @next node nodes before middle after head tail ih =>
    have domain := sourceUfAddNode_registrationMemory storage predRegistry parentOwned typeOwned selfOwned
      parentAllowed typeAllowed notGraph notSet lpTyped different forestRead forestOwned head
    have currentForest : sourceOfflineDsuForest middle.heap targets.lp = some targets.forest := by
      simpa only [sourceOfflineDsuForest,readAttribute,domain.2.2.1] using forestRead
    have rest := ih domain.1 domain.2.1
      (domain.2.2.2 _ _ parentOwned) (domain.2.2.2 _ _ typeOwned) (domain.2.2.2 _ _ selfOwned)
      (domain.2.2.1.trans lpTyped) currentForest (domain.2.2.2 _ _ forestOwned)
    have first := sourceUfAddNode_payloadFrame storage predRegistry parentOwned typeOwned selfOwned
      parentExcluded typeExcluded selfExcluded lpTyped forestRead forestOwned head
    refine ⟨rest.1,rest.2.1,rest.2.2.1.trans domain.2.2.1,
      (fun address role owned => rest.2.2.2.1 _ _ (domain.2.2.2 address role owned)),
      snapshotPayloadFrame_trans first rest.2.2.2.2.1,?_,?_⟩
    · intro address token values typed owned notForest
      have frame := sourceUfAddNode_privateArrayFrame storage predRegistry parentOwned typeOwned selfOwned
        parentExcluded typeExcluded selfExcluded lpTyped forestRead forestOwned typed owned notForest head
      exact (rest.2.2.2.2.2.1 address token values (frame.trans typed) (domain.2.2.2 _ _ owned) notForest).trans frame
    · intro saved memory
      exact rest.2.2.2.2.2.2 saved (sourceUfAddNode_savedMemoryFrame storage predRegistry parentOwned typeOwned selfOwned
        parentExcluded typeExcluded selfExcluded lpTyped forestRead forestOwned memory head)


theorem sourceUfCaller_registrationProbeSavedMemory {before captured after : OwnedHeap}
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
    (registration : SourceUfCallerRegistrationRun self successors predecessors targets x y captured after) :
    UfInsertionSavedMemory after saved ∧ UfInsertionPayloadContents after.heap saved data ∧
    after.heap saved.tuple = some (.array (ufInsertionTupleValues targets saved)) ∧
    after.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))) ∧
    UfSavedLinksContents after.heap links ∧
    MaintainedBackendStorage after targets.tree targets.children targets.intervals targets.reverse successors ∧
    GraphCellRegistry after predecessors := by
  have history := sourceUfInsertionCapture_history storage capture
  have current := maintainedHistory_projection storage history
  have owners := maintainedHistory_oldOwners storage history
  have frame := sourceUfInsertionCapture_existingFrame capture
  have pred := capture_graphRegistry storage predRegistry capture
  have memory := sourceUfInsertionCapture_savedMemory storage capture
  have outer := sourceUfInsertionCapture_outerSavedMemory storage capture
  have contents := sourceUfInsertionCapture_savedValues reads capture
  have tupleOwned := capture_dfsTupleOwner storage capture
  have tuple := sourceUfInsertionCapture_tuple capture
  have linkData := sourceUfInsertionCapture_links reads.forest items capture
  cases registration with
  | register loop =>
    have result := sourceUfRegisterNodesRun_frames current pred (owners _ _ parentOwned) (owners _ _ typeOwned)
      (owners _ _ selfOwned) parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet
      ((frame _ _ lpTyped).trans lpTyped) different (sourceUfInsertionCapture_forestRead lpTyped capture)
      (owners _ _ forestOwned) loop
    have payload := result.2.2.2.2.1
    have arrays := result.2.2.2.2.2.1
    have native : UfInsertionPayloadContents after.heap saved data :=
      ⟨snapshotContents_payloadFrame memory.dfs contents.dfs payload,
        (payload _ _ tupleOwned (by simp [SnapshotPayloadRegion])).1.trans contents.dfsTuple,
        (payload _ _ memory.childRowsOwned (by simp [SnapshotPayloadRegion])).1.trans contents.children,
        (payload _ _ memory.intervalRowsOwned (by simp [SnapshotPayloadRegion])).1.trans contents.intervals,
        (payload _ _ outer.forest (by simp [SnapshotPayloadRegion])).1.trans contents.forest,
        (payload _ _ outer.parents (by simp [SnapshotPayloadRegion])).1.trans contents.parents,
        (payload _ _ outer.types (by simp [SnapshotPayloadRegion])).1.trans contents.types,
        (payload _ _ outer.counts (by simp [SnapshotPayloadRegion])).1.trans contents.counts⟩
    exact ⟨result.2.2.2.2.2.2 saved memory,native,
      (arrays _ 92 _ tuple outer.tuple (by decide)).trans tuple,
      (arrays _ 90 _ linkData.2.1 outer.linksOwned (by decide)).trans linkData.2.1,
      (fun link member => (arrays _ 91 _ (linkData.2.2.1 link member) (outer.rows link member) (by decide)).trans (linkData.2.2.1 link member)),
      result.1,result.2.1⟩

end LNF.Reducible.DfsD3

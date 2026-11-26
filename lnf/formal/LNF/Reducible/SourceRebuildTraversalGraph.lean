module

public import LNF.Reducible.SourceRebuildDescentGraph
import LNF.Reducible.SourceRebuildSemanticNext

public section

/-! Whole finite native traversal preserves the semantic input graph.
    Visited ownership follows actual fresh allocation/history, not AFTER facts. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem maintainedHistory_existingOwner {before after : OwnedHeap}
    {tree children intervals reverse graph address : Nat} {role : StorageRole}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners address = some role)
    (run : MaintainedBackendHistory tree children intervals reverse graph before after) :
    after.owners address = some role := by
  induction run with
  | done => exact owned
  | allocate head tail ih =>
    exact ih (maintainedStorage_allocate storage head) ((allocateOwned_old_frame storage.core.live owned head).2.trans owned)
  | childStore head tail ih =>
    have current := maintainedStorage_childStore storage head
    cases head with
    | store allocate assign => exact ih current ((allocateOwned_old_frame storage.core.live owned allocate).2.trans owned)
  | intervalStore head tail ih =>
    have current := maintainedStorage_intervalStore storage head
    cases head with
    | store allocate assign => exact ih current ((allocateOwned_old_frame storage.core.live owned allocate).2.trans owned)
  | graphStore head tail ih =>
    have current := maintainedStorage_graphStore storage head
    cases head with
    | store allocate assign => exact ih current ((allocateOwned_old_frame storage.core.live owned allocate).2.trans owned)
  | array head tail ih => exact ih (maintainedStorage_array storage head) owned
  | set head tail ih => exact ih (maintainedStorage_set storage head) owned
  | graphDelete head tail ih => exact ih (maintainedStorage_graphDelete storage head) owned
  | childDelete head tail ih => exact ih (maintainedStorage_childDelete storage head) owned
  | intervalDelete head tail ih => exact ih (maintainedStorage_intervalDelete storage head) owned
  | otherWrite typed owner allowed head tail ih => exact ih (maintainedStorage_otherWrite storage typed owner allowed head) owned
  | otherDelete typed owner allowed head tail ih => exact ih (maintainedStorage_otherDelete storage typed owner allowed head) owned

theorem sourceRebuildEnterClock_semanticGraphReads {N : Type u} {before after : OwnedHeap}
    {layout : GraphSourceLayout N} {root : N} {successors : N → List N}
    {tree children intervals reverse visited : Nat} {node time : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse layout.dictionary)
    (reads : GraphInputReads before.heap layout root successors)
    (owned : before.owners visited = some privateVisitedRole)
    (run : SourceRebuildEnterClockRun intervals reverse visited node time before after) :
    GraphInputReads after.heap layout root successors := by
  cases run with
  | @enter visitedHeap afterHeap intervalled cell visit interval reverseWrite =>
    have visits := rebuildVisitedInsert_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := layout.dictionary) visit
    have visitedStorage := maintainedHistory_projection storage visits
    have visitedReads := graphPayloadFrame_semanticGraphReads storage.graph reads (graphVisitedInsert_frame owned visit)
    obtain ⟨clock⟩ := visitedStorage.core.clock
    have intervalOwner : before.owners intervals = some .intervalDictionary := by
      have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
      simpa [same] using clock.intervalOwned
    have frame := graphOwnedArrayStore_frame visitedStorage.core.live intervalOwner (by simp [GraphPayloadRegion]) interval
    have intervalReads := graphPayloadFrame_semanticGraphReads visitedStorage.graph visitedReads frame
    have intervalStorage := maintainedStorage_intervalStore visitedStorage interval
    exact graphPayloadFrame_semanticGraphReads intervalStorage.graph intervalReads (sourceReverseWrite_graphFrame intervalStorage reverseWrite)

theorem sourceRebuildExitClock_semanticGraphReads {N : Type u} {before after : OwnedHeap}
    {layout : GraphSourceLayout N} {root : N} {successors : N → List N}
    {tree children intervals reverse : Nat} {node time : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse layout.dictionary)
    (reads : GraphInputReads before.heap layout root successors)
    (run : SourceRebuildExitClockRun intervals reverse node time before after) :
    GraphInputReads after.heap layout root successors := by
  cases run with
  | exit lookup slot reverseWrite =>
    have mutation := arraySet_mutation slot
    have current := maintainedStorage_array storage mutation
    exact graphPayloadFrame_semanticGraphReads current.graph (arrayMutation_semanticGraphReads reads mutation)
      (sourceReverseWrite_graphFrame current reverseWrite)

theorem sourceRebuildPre_semanticGraphReads {N : Type u} {before after : OwnedHeap}
    {layout : GraphSourceLayout N} {root : N} {successors : N → List N}
    {allsources : Nat} {order : Option Nat} {node : Int} {cursor : Value}
    (live : StorageLive before) (registry : GraphCellRegistry before layout.dictionary)
    (reads : GraphInputReads before.heap layout root successors)
    (run : SourceRebuildPreRun layout.dictionary allsources order node before cursor after) :
    GraphInputReads after.heap layout root successors := by
  cases run with
  | native mode source allocate => exact graphPayloadFrame_semanticGraphReads registry reads (graphPayloadFrame_allocate live allocate)
  | sorted mode source keyReads enumeration allocate => exact graphPayloadFrame_semanticGraphReads registry reads (graphPayloadFrame_allocate live allocate)

theorem sourceRebuildPrepare_semanticGraphReads {N : Type u} {before after : OwnedHeap}
    {layout : GraphSourceLayout N} {root : N} {successors : N → List N}
    {tree children intervals reverse allsources visited : Nat} {order : Option Nat}
    {node time nextTime : Int} {pre cursor : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse layout.dictionary)
    (reads : GraphInputReads before.heap layout root successors)
    (owned : before.owners visited = some privateVisitedRole)
    (run : SourceRebuildPrepareRun intervals reverse layout.dictionary allsources visited order node time pre
      before cursor nextTime after) : GraphInputReads after.heap layout root successors := by
  cases run with
  | fresh pending clock iterator =>
    have entered := maintainedHistory_projection storage (sourceRebuildEnterClock_history storage clock)
    exact sourceRebuildPre_semanticGraphReads entered.core.live entered.graph
      (sourceRebuildEnterClock_semanticGraphReads storage reads owned clock) iterator
  | resume => exact reads

theorem sourceRebuildScan_semanticGraphReads {N : Type u} {before after : OwnedHeap}
    {layout : GraphSourceLayout N} {root : N} {successors : N → List N}
    {tree children intervals reverse stack visited : Nat} {node time finalTime : Int}
    {cursor : Value} {index : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse layout.dictionary)
    (reads : GraphInputReads before.heap layout root successors)
    (run : SourceRebuildScanRun tree children intervals reverse layout.dictionary stack visited none
      node time cursor index before finalTime after) : GraphInputReads after.heap layout root successors := by
  induction run with
  | skip next guard tail ih =>
    have current := maintainedHistory_projection storage (sourceRebuildNext_history next)
    exact ih current (sourceRebuildNativeNext_semanticGraphReads reads next)
  | child next guard descend =>
    have current := maintainedHistory_projection storage (sourceRebuildNext_history next)
    exact sourceRebuildDescend_semanticGraphReads current (sourceRebuildNativeNext_semanticGraphReads reads next) descend
  | exhausted next clock =>
    have current := maintainedHistory_projection storage (sourceRebuildNext_history next)
    exact sourceRebuildExitClock_semanticGraphReads current (sourceRebuildNativeNext_semanticGraphReads reads next) clock

theorem sourceRebuildWhile_semanticGraphReads {N : Type u} {before after : OwnedHeap}
    {layout : GraphSourceLayout N} {root : N} {successors : N → List N}
    {tree children intervals reverse allsources stack visited : Nat} {time finalTime : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse layout.dictionary)
    (reads : GraphInputReads before.heap layout root successors)
    (owned : before.owners visited = some privateVisitedRole)
    (run : SourceRebuildWhileRun tree children intervals reverse layout.dictionary allsources stack visited none
      time before finalTime after) : GraphInputReads after.heap layout root successors := by
  induction run with
  | done => exact reads
  | step length notEmpty pop nodeRead preRead prepare scan tail ih =>
    have mutation := rebuildArrayPop_mutation pop
    have popped := maintainedStorage_array storage mutation
    have prepared := maintainedHistory_projection popped (sourceRebuildPrepare_history popped prepare)
    have preparedReads := sourceRebuildPrepare_semanticGraphReads popped (arrayMutation_semanticGraphReads reads mutation) owned prepare
    have preparedOwner := maintainedHistory_existingOwner popped owned (sourceRebuildPrepare_history popped prepare)
    have scanHistory := sourceRebuildScan_history prepared scan
    exact ih (maintainedHistory_projection prepared scanHistory)
      (sourceRebuildScan_semanticGraphReads prepared preparedReads scan)
      (maintainedHistory_existingOwner prepared preparedOwner scanHistory)

end LNF.Reducible.DfsD3

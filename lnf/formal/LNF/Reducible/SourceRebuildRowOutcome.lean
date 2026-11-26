module

public import LNF.Reducible.SourceCallerWholeRebuildGraph
import LNF.Reducible.SourceRebuildExhaustionCoverage
import LNF.Reducible.SourceRebuildSemanticNext
import LNF.Reducible.SourceRebuildSemanticSources

public section

/-! Actual native scan branch outcomes and visitation retained by the tail.
    These are finite dependencies of row coverage, not a global coverage oracle. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceRebuildScan_timeCases {before after : OwnedHeap}
    {tree children intervals reverse graph stack visited : Nat} {order : Option Nat}
    {node time finalTime : Int} {pre : Value} {index : Nat}
    (run : SourceRebuildScanRun tree children intervals reverse graph stack visited order
      node time pre index before finalTime after) : finalTime = time ∨ finalTime = time + 1 := by
  induction run with
  | skip next guard tail ih => exact ih
  | child => exact Or.inl rfl
  | exhausted => exact Or.inr rfl

theorem sourceRebuildScan_nativeZeroRowOutcome {V : Type u}
    {layout : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {tree children intervals reverse stack visited address : Nat} {node : V}
    {time finalTime : Int} {localIndex : Nat} {before after : OwnedHeap} {visitedValues : List Value}
    (reads : GraphInputReads before.heap layout none successors)
    (typed : before.heap address = some (.array [.reference (layout.cell (some node)),.integer 0]))
    (visitedTyped : before.heap visited = some (.set visitedValues))
    (run : SourceRebuildScanRun tree children intervals reverse layout.dictionary stack visited none
      (layout.label (some node)) time (.reference address) localIndex before finalTime after) :
    (finalTime = time + 1 ∧ after.heap visited = before.heap visited ∧
      ∀ child ∈ successors (some node), nativeIntSetContains after.heap (.reference visited) (layout.label child) = some true) ∨
    (finalTime = time ∧ ∃ child : V, ∃ descentBefore : OwnedHeap,
      some child ∈ successors (some node) ∧
      nativeIntSetContains descentBefore.heap (.reference visited) (layout.label (some child)) = some false ∧
      SourceRebuildDescendRun tree children stack (layout.label (some node)) (layout.label (some child))
        (.reference address) descentBefore after) := by
  rcases sourceRebuildScan_timeCases run with same | exited
  · rcases sourceRebuildScan_nativeSemanticChild reads typed run with impossible | child
    · omega
    · exact Or.inr ⟨same,child⟩
  · rcases sourceRebuildScan_nativeZeroWholeRow reads typed visitedTyped run with impossible | complete
    · omega
    · exact Or.inl ⟨exited,complete⟩

theorem sourceRebuildPreScan_nativeRowOutcome_tailVisited {V : Type u}
    {layout : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {tree children intervals reverse allsources stack visited : Nat} {node : V}
    {time scanTime finalTime : Int} {localIndex : Nat} {before prepared scanned after : OwnedHeap}
    {pre : Value} {visitedValues : List Value}
    (reads : GraphInputReads before.heap layout none successors) (virtualLabel : layout.label none = 0)
    (visitedTyped : before.heap visited = some (.set visitedValues))
    (iterator : SourceRebuildPreRun layout.dictionary allsources none (layout.label (some node)) before pre prepared)
    (scan : SourceRebuildScanRun tree children intervals reverse layout.dictionary stack visited none
      (layout.label (some node)) time pre localIndex prepared scanTime scanned)
    (tail : SourceRebuildWhileRun tree children intervals reverse layout.dictionary allsources stack visited none
      scanTime scanned finalTime after) :
    (scanTime = time + 1 ∧ ∀ child ∈ successors (some node),
      nativeIntSetContains after.heap (.reference visited) (layout.label child) = some true) ∨
    (scanTime = time ∧ ∃ child : V, ∃ descentBefore : OwnedHeap,
      some child ∈ successors (some node) ∧
      nativeIntSetContains descentBefore.heap (.reference visited) (layout.label (some child)) = some false ∧
      SourceRebuildDescendRun tree children stack (layout.label (some node)) (layout.label (some child))
        pre descentBefore scanned) := by
  have frame : prepared.heap visited = before.heap visited := by
    cases iterator with
    | native mode source allocate => exact allocateOwned_existingObjects allocate _ _ visitedTyped
    | sorted mode => cases mode
  obtain ⟨address,preEqual,typed,preparedReads⟩ := sourceRebuildPreRun_nativeSemanticCursor reads virtualLabel iterator
  subst pre
  rcases sourceRebuildScan_nativeZeroRowOutcome preparedReads typed (frame.trans visitedTyped) scan with exited | child
  · obtain ⟨current,currentTyped,subset⟩ := sourceRebuildWhile_visitedMonotone
      (exited.2.1.trans (frame.trans visitedTyped)) tail
    refine Or.inl ⟨exited.1,?_⟩
    intro child member
    have oldMember : .integer (layout.label child) ∈ visitedValues := by
      simpa [nativeIntSetContains,exited.2.1,frame,visitedTyped] using exited.2.2 child member
    simpa [nativeIntSetContains,currentTyped] using subset _ oldMember
  · exact Or.inr child

theorem sourceRebuildPrepare_freshTailVisited {before prepared scanned after : OwnedHeap}
    {tree children intervals reverse graph allsources stack visited : Nat} {order : Option Nat}
    {node time preparedTime scanTime finalTime : Int} {pre : Value} {index : Nat} {previous : List Value}
    (typed : before.heap visited = some (.set previous))
    (prepare : SourceRebuildPrepareRun intervals reverse graph allsources visited order node time .none
      before pre preparedTime prepared)
    (scan : SourceRebuildScanRun tree children intervals reverse graph stack visited order
      node preparedTime pre index prepared scanTime scanned)
    (tail : SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited order
      scanTime scanned finalTime after) :
    nativeIntSetContains after.heap (.reference visited) node = some true ∧
      ∀ candidate ∈ previous, ∃ current, after.heap visited = some (.set current) ∧ candidate ∈ current := by
  obtain ⟨middle,middleTyped,membership,clock⟩ := sourceRebuildPrepare_visitedMembership typed prepare
  have frame := sourceRebuildScan_visitedFrame scan visited middle middleTyped
  obtain ⟨current,currentTyped,subset⟩ := sourceRebuildWhile_visitedMonotone (frame.trans middleTyped) tail
  have inserted : .integer node ∈ middle := (membership _).mpr (Or.inr ⟨rfl,rfl⟩)
  refine ⟨?_,?_⟩
  · simpa [nativeIntSetContains,currentTyped] using subset _ inserted
  · intro candidate member
    exact ⟨current,currentTyped,subset candidate ((membership candidate).mpr (Or.inl member))⟩

end LNF.Reducible.DfsD3

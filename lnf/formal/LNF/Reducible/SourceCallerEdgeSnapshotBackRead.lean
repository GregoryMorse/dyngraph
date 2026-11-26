module

public import LNF.Reducible.SourceDfsCallerReadFrames

public section

/-! Read the actual rollback payload on the pre-add heap. Native graph
methods change sets only, in both directions; no saved-payload oracle. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem nativeGraphSet_beforeNonSetFrame {method : NativeGraphSetMethod} {heap after : Heap}
    {receiver : Value} {value : Int} (run : SourceNativeGraphSetRun method heap receiver value after) :
    NonSetHeapFrame after heap := by
  rcases sourceNativeGraphSetRun_primitive run with same | mutation
  · rw [same]
    exact fun _ _ _ _ => rfl
  · cases mutation with
    | @change cell previous current actual =>
      intro address object typed nonSet
      have different : address ≠ cell := by
        intro same
        subst address
        rw [replaceObject_at] at typed
        have setObject : object = .set current := (Option.some.inj typed).symm
        rw [setObject] at nonSet
        exact nonSet
      exact (replaceObject_other _ _ _ _ different).symm

theorem sourceCallerEdgeRun_beforeDfsReads {before after : OwnedHeap} {method : NativeGraphSetMethod}
    {succ pred tree children intervals reverse : Nat} {x y : Int} {data : DfsSnapshotPayload}
    (reads : DfsSnapshotReads after.heap tree children intervals reverse data)
    (run : SourceCallerEdgeRun method succ pred x y before after) :
    DfsSnapshotReads before.heap tree children intervals reverse data := by
  apply dfsSnapshotReads_nonSetFrame reads
  cases run with
  | edit successorRead successorCall predecessorRead predecessorCall =>
    have first := nativeGraphSet_beforeNonSetFrame successorCall
    have second := nativeGraphSet_beforeNonSetFrame predecessorCall
    intro address object typed nonSet
    exact (first _ _ ((second _ _ typed nonSet).trans typed) nonSet).trans (second _ _ typed nonSet)

end LNF.Reducible.DfsD3

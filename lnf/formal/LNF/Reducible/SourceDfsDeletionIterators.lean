module

public import LNF.Reducible.SourceDfsDeletionClocks

public section

/-! Actual child_iter / child_candidates branches and native cursor erasure.
    Reverse candidates test CURRENT key/value/pre, then re-read yielded value.
    Logical cursor data, not physical iterator/layout/exception equivalence. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def deletionTreeChildReceiver (heap : Heap) (tree : Nat) (node : Int) : Option Value := do
  let dictionary ← readAttribute heap (.reference tree) "succ"
  readSubscript heap dictionary (.integer node)

@[expose] def deletionIteratorSource (candidates : Bool) (heap : Heap) (tree graph reverse vc : Nat) (node : Int) :
    Option (Value × Bool) := do
  if candidates then
    let root ← deletionRootInt heap tree
    if node = root then return (.reference reverse, true)
    else
      let receiver ← readSubscript heap (.reference graph) (.integer node)
      return (receiver, false)
  else
    let member ← nativeIntSetContains heap (.reference vc) node
    let root ← deletionRootInt heap tree
    if member && node != root then
      let receiver ← readSubscript heap (.reference graph) (.integer node)
      return (receiver, false)
    else if node = root then
      let receiver ← readAttribute heap (.reference tree) "root_succ"
      return (receiver, false)
    else
      let receiver ← deletionTreeChildReceiver heap tree node
      return (receiver, false)

inductive SourceDeletionIteratorCreateRun (candidates : Bool) (tree graph reverse vc : Nat) (node : Int)
    (before : OwnedHeap) : Value → OwnedHeap → Prop where
  | native {receiver : Value} {values : List Value} {cursor : Nat} {after : OwnedHeap}
      (source : deletionIteratorSource candidates before.heap tree graph reverse vc node = some (receiver, false))
      (typed : sourceRebuildIterable before.heap receiver = some values)
      (allocate : allocateOwned before cursor (.privateStorage 21) (.array [receiver, .integer 0, .boolean false]) = some after) :
      SourceDeletionIteratorCreateRun candidates tree graph reverse vc node before (.reference cursor) after
  | reverseKeys {entries : Int → Option Value} {order : List Int} {cursor : Nat} {after : OwnedHeap}
      (source : deletionIteratorSource candidates before.heap tree graph reverse vc node = some (.reference reverse, true))
      (typed : before.heap reverse = some (.dictionary entries order))
      (allocate : allocateOwned before cursor (.privateStorage 21)
        (.array [.reference reverse, .integer 0, .boolean true]) = some after) :
      SourceDeletionIteratorCreateRun candidates tree graph reverse vc node before (.reference cursor) after

theorem sourceDeletionIteratorCreate_history {before after : OwnedHeap}
    {tree children intervals reverse graph vc : Nat} {node : Int} {candidates : Bool} {cursor : Value}
    (run : SourceDeletionIteratorCreateRun candidates tree graph reverse vc node before cursor after) :
    MaintainedBackendHistory tree children intervals reverse graph before after := by
  cases run with
  | native source typed allocate => exact .allocate allocate (.done _)
  | reverseKeys source typed allocate => exact .allocate allocate (.done _)

@[expose] def deletionReverseScan (heap : Heap) (intervals reverse : Nat) : List Int → Nat → Option (Option Int × Nat)
  | [], index => some (none, index)
  | key :: rest, index => do
    let .integer node ← readSubscript heap (.reference reverse) (.integer key) | none
    let pre ← deletionSlotInt heap intervals node 0
    if key = pre then
      let .integer yielded ← readSubscript heap (.reference reverse) (.integer key) | none
      return (some yielded, index + 1)
    else deletionReverseScan heap intervals reverse rest (index + 1)

inductive SourceDeletionNextRun (intervals reverse : Nat) (cursor : Value) (heap : Heap) : Option Int → Heap → Prop where
  | native {next : Option Int} {after : Heap}
      (mode : readSubscript heap cursor (.integer 2) = some (.boolean false))
      (nextRead : SourceRebuildNextRun none cursor 0 heap next after) :
      SourceDeletionNextRun intervals reverse cursor heap next after
  | reverseKeys {index : Int} {entries : Int → Option Value} {order : List Int} {next : Option Int} {nextIndex : Nat} {after : Heap}
      (mode : readSubscript heap cursor (.integer 2) = some (.boolean true))
      (source : readSubscript heap cursor (.integer 0) = some (.reference reverse))
      (indexRead : readSubscript heap cursor (.integer 1) = some (.integer index))
      (nonnegative : 0 ≤ index) (typed : heap reverse = some (.dictionary entries order))
      (scan : deletionReverseScan heap intervals reverse (order.drop index.toNat) index.toNat = some (next, nextIndex))
      (advance : arraySet heap cursor 1 (.integer nextIndex) = some after) :
      SourceDeletionNextRun intervals reverse cursor heap next after

theorem sourceDeletionNext_history {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph : Nat} {cursor : Value} {next : Option Int}
    (run : SourceDeletionNextRun intervals reverse cursor before.heap next after) :
    MaintainedBackendHistory tree children intervals reverse graph before ⟨after, before.owners⟩ := by
  cases run with
  | native mode nextRead => exact sourceRebuildNext_history nextRead
  | reverseKeys mode source indexRead nonnegative typed scan advance => exact .array (arraySet_mutation advance) (.done _)

end LNF.Reducible.DfsD3

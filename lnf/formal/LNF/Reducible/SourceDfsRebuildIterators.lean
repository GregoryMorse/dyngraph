module

public import LNF.Reducible.SourceDfsRebuildPrimitives

public section

/-! Native container iterator cursor versus reusable sorted list. Native
    cursors use a logical two-slot private array erasure, not CPython layout.
    Sorting is readonly key evaluation plus permutation overapproximation;
    stable/physical order is not asserted or needed for storage provenance. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def sourceRebuildIterable (heap : Heap) (receiver : Value) : Option (List Value) :=
  match receiver with
  | .reference address =>
    match heap address with
    | some (.array values) | some (.set values) => some values
    | _ => none
  | _ => none

inductive SourceRebuildSuccessorsRun (graph allsources : Nat) (node : Int) (heap : Heap) : Value → List Value → Prop where
  | root {values : List Value} (root : node = 0)
      (read : sourceRebuildIterable heap (.reference allsources) = some values) :
      SourceRebuildSuccessorsRun graph allsources node heap (.reference allsources) values
  | graphNode {receiver : Value} {values : List Value} (notRoot : node ≠ 0)
      (lookup : readSubscript heap (.reference graph) (.integer node) = some receiver)
      (read : sourceRebuildIterable heap receiver = some values) :
      SourceRebuildSuccessorsRun graph allsources node heap receiver values

@[expose] def sourceRebuildSortKeys (heap : Heap) (order : Nat) : List Value → Option (List Int)
  | [] => some []
  | .integer node :: rest => do
    let cell ← readSubscript heap (.reference order) (.integer node)
    let .integer key ← readSubscript heap cell (.integer 0) | none
    let keys ← sourceRebuildSortKeys heap order rest
    return key :: keys
  | _ => none

inductive SourceRebuildPreRun (graph allsources : Nat) (order : Option Nat) (node : Int)
    (before : OwnedHeap) : Value → OwnedHeap → Prop where
  | native {after : OwnedHeap} {address : Nat} {receiver : Value} {values : List Value}
      (mode : order = none)
      (source : SourceRebuildSuccessorsRun graph allsources node before.heap receiver values)
      (allocate : allocateOwned before address (.privateStorage 11) (.array [receiver, .integer 0]) = some after) :
      SourceRebuildPreRun graph allsources order node before (.reference address) after
  | sorted {after : OwnedHeap} {address ordering : Nat} {receiver : Value} {values next : List Value} {keys : List Int}
      (mode : order = some ordering)
      (source : SourceRebuildSuccessorsRun graph allsources node before.heap receiver values)
      (keyReads : sourceRebuildSortKeys before.heap ordering values = some keys)
      (enumeration : next.Perm values)
      (allocate : allocateOwned before address (.privateStorage 10) (.array next) = some after) :
      SourceRebuildPreRun graph allsources order node before (.reference address) after

theorem sourceRebuildPre_history {before after : OwnedHeap} {tree children intervals reverse graph allsources : Nat}
    {order : Option Nat} {node : Int} {pre : Value}
    (run : SourceRebuildPreRun graph allsources order node before pre after) :
    MaintainedBackendHistory tree children intervals reverse graph before after := by
  cases run with
  | native mode source allocate => exact .allocate allocate (.done _)
  | sorted mode source keyReads enumeration allocate => exact .allocate allocate (.done _)

inductive SourceRebuildNextRun (order : Option Nat) (pre : Value) (localIndex : Nat) (heap : Heap) : Option Int → Heap → Prop where
  | nativeYield {source : Value} {index node : Int} {values : List Value} {after : Heap}
      (mode : order = none)
      (sourceRead : readSubscript heap pre (.integer 0) = some source)
      (indexRead : readSubscript heap pre (.integer 1) = some (.integer index))
      (nonnegative : 0 ≤ index) (valuesRead : sourceRebuildIterable heap source = some values)
      (yieldRead : values[index.toNat]? = some (.integer node))
      (advance : arraySet heap pre 1 (.integer (index + 1)) = some after) :
      SourceRebuildNextRun order pre localIndex heap (some node) after
  | nativeDone {source : Value} {index : Int} {values : List Value}
      (mode : order = none)
      (sourceRead : readSubscript heap pre (.integer 0) = some source)
      (indexRead : readSubscript heap pre (.integer 1) = some (.integer index))
      (nonnegative : 0 ≤ index) (valuesRead : sourceRebuildIterable heap source = some values)
      (exhausted : values.length ≤ index.toNat) :
      SourceRebuildNextRun order pre localIndex heap none heap
  | sortedYield {ordering : Nat} {node : Int}
      (mode : order = some ordering)
      (yieldRead : readSubscript heap pre (.integer localIndex) = some (.integer node)) :
      SourceRebuildNextRun order pre localIndex heap (some node) heap
  | sortedDone {ordering address : Nat} {values : List Value}
      (mode : order = some ordering) (receiver : pre = .reference address)
      (typed : heap address = some (.array values)) (exhausted : values.length ≤ localIndex) :
      SourceRebuildNextRun order pre localIndex heap none heap

theorem sourceRebuildNext_history {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph : Nat} {order : Option Nat} {pre : Value} {index : Nat} {next : Option Int}
    (run : SourceRebuildNextRun order pre index before.heap next after) :
    MaintainedBackendHistory tree children intervals reverse graph before ⟨after, before.owners⟩ := by
  cases run with
  | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
    exact .array (arraySet_mutation advance) (.done _)
  | nativeDone => exact .done _
  | sortedYield => exact .done _
  | sortedDone => exact .done _

end LNF.Reducible.DfsD3

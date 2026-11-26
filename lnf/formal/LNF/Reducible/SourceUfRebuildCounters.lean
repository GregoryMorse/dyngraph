module

public import LNF.Reducible.SourceUfRebuildSweepResult

public section

/-! Finite native integer Counter/get/list and size-expression semantics for
    the actual rebuild suffix. Physical library implementation is separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def sourceUfDictionaryInts (heap : Heap) (address : Nat) : Option (List Int) := do
  let some (.dictionary entries order) := heap address | none
  order.mapM fun key => do
    let .integer value ← entries key | none
    pure value

@[expose] def sourceUfCounterEntries (values : List Int) (key : Int) : Option Value :=
  if key ∈ values then some (.integer (Int.ofNat (values.count key))) else none

@[expose] def sourceUfCounterGet0 (heap : Heap) (address : Nat) (key : Int) : Option Int := do
  let some (.dictionary entries _) := heap address | none
  let .integer value := (entries key).getD (.integer 0) | none
  pure value

@[expose] def sourceUfRebuildSize (heap : Heap) (self : Nat) : Option Int := do
  let .reference graph ← readAttribute heap (.reference self) "succ" | none
  let some (.dictionary entries order) := heap graph | none
  let sizes ← order.mapM fun key => do
    let .reference row ← entries key | none
    deletionSetLength heap row
  pure (max 1 (Int.ofNat (order.length + sizes.sum)))

inductive SourceUfRebuildCounterSuffixRun (self counter counts : Nat) (before : OwnedHeap) : OwnedHeap → Prop where
  | suffix {types : Nat} {values : List Int} {a b c size rebuilds : Int}
      {counted listed countsBound workBound sizeBound after : OwnedHeap}
      (typeRead : readAttribute before.heap (.reference self) "looptype" = some (.reference types))
      (valuesRead : sourceUfDictionaryInts before.heap types = some values)
      (counterCall : allocateOwned before counter (.privateStorage 77)
        (.dictionary (sourceUfCounterEntries values) values.eraseDups) = some counted)
      (selfGet : sourceUfCounterGet0 counted.heap counter 3 = some a)
      (redGet : sourceUfCounterGet0 counted.heap counter 1 = some b)
      (irrGet : sourceUfCounterGet0 counted.heap counter 2 = some c)
      (listCall : allocateOwned counted counts (.privateStorage 78)
        (.array [.integer a,.integer b,.integer c]) = some listed)
      (countsWrite : ownedTreeAttributeAssign listed self "loopcounts" (.reference counts) = some countsBound)
      (workWrite : ownedTreeAttributeAssign countsBound self "work" (.integer 0) = some workBound)
      (sizeRead : sourceUfRebuildSize workBound.heap self = some size)
      (sizeWrite : ownedTreeAttributeAssign workBound self "last_size" (.integer size) = some sizeBound)
      (rebuildsRead : readAttribute sizeBound.heap (.reference self) "rebuilds" = some (.integer rebuilds))
      (rebuildsWrite : ownedTreeAttributeAssign sizeBound self "rebuilds" (.integer (rebuilds+1)) = some after) :
      SourceUfRebuildCounterSuffixRun self counter counts before after

private theorem suffix_allocations {origin before counted listed : OwnedHeap}
    {counter counts : Nat} {values : List Int} {a b c : Int}
    (memory : SourceOfflinePrivateMemory origin before)
    (counterCall : allocateOwned before counter (.privateStorage 77)
      (.dictionary (sourceUfCounterEntries values) values.eraseDups) = some counted)
    (listCall : allocateOwned counted counts (.privateStorage 78)
      (.array [.integer a,.integer b,.integer c]) = some listed) :
    SourceOfflinePrivateMemory origin listed := by
  have closed : sourceOfflineObjectClosed origin.heap
      (.dictionary (sourceUfCounterEntries values) values.eraseDups) := by
    intro key value read
    by_cases member : key ∈ values
    · simp only [sourceUfCounterEntries,if_pos member,Option.some.injEq] at read
      subst value
      trivial
    · simp [sourceUfCounterEntries,member] at read
  have first := sourceOfflinePrivateMemory_allocate memory closed counterCall
  exact (sourceOfflinePrivateMemory_allocate
    (object := .array [.integer a,.integer b,.integer c]) first.1 trivial listCall).1

private theorem assign_roleFrame {before after : OwnedHeap} {self token : Nat}
    {name : String} {value : Value}
    (owned : before.owners self = some (.privateStorage token))
    (run : ownedTreeAttributeAssign before self name value = some after) :
    RoleHeapFrame before.owners before.heap after.heap (.privateStorage token) := by
  have actual := ownedTreeAttributeAssign_heapRun run
  cases typed : before.heap self <;> simp [treeAttributeAssign,typed] at actual
  rename_i object
  cases object <;> simp at actual
  rw [← actual]
  exact replaceOwned_roleFrame _ owned

private theorem assign_core {before after : OwnedHeap}
    {self token tree children intervals reverse : Nat} {name : String} {value : Value}
    (core : BackendStorageCore before tree children intervals reverse)
    (owned : before.owners self = some (.privateStorage token))
    (run : ownedTreeAttributeAssign before self name value = some after) :
    BackendStorageCore after tree children intervals reverse := by
  have frame := assign_roleFrame owned run
  have owners := ownedTreeAttributeAssign_owners run
  obtain ⟨clock⟩ := core.clock
  have result : BackendStorageCore ⟨after.heap,before.owners⟩ tree children intervals reverse :=
    ⟨by simpa only [StorageLive,owners] using ownedTreeAttributeAssign_live core.live run,
      treeFieldRegistry_heapFrame core.fields (frame tree .treeAttributes core.fields.owned (by simp)),
      childRegistry_afterRole core.children frame (by simp) (by intro node; simp),
      ⟨timestampStorage_afterRoleFrame clock frame (by simp)⟩⟩
  simpa only [← owners] using result

private theorem assign_set {before after : OwnedHeap} {self address : Nat} {name : String}
    {value : Value} {values : List Value}
    (typed : before.heap address = some (.set values))
    (run : ownedTreeAttributeAssign before self name value = some after) :
    after.heap address = before.heap address := by
  have actual := ownedTreeAttributeAssign_heapRun run
  cases targetTyped : before.heap self <;> simp [treeAttributeAssign,targetTyped] at actual
  rename_i object
  cases object <;> simp at actual
  have separate : address ≠ self := by
    intro same; rw [same,targetTyped] at typed; cases typed
  exact treeAttributeAssign_other targetTyped (ownedTreeAttributeAssign_heapRun run) separate

private theorem assign_graph {before after : OwnedHeap} {self graph : Nat}
    {name : String} {value : Value}
    (registry : GraphCellRegistry before graph)
    (run : ownedTreeAttributeAssign before self name value = some after) :
    GraphCellRegistry after graph := by
  have owners := ownedTreeAttributeAssign_owners run
  obtain ⟨entries,order,typed⟩ := registry.typed
  have frame := ufAttributeAssign_dictionaryFrame typed run
  refine ⟨by simpa only [owners] using registry.owned,⟨entries,order,frame.trans typed⟩,?_⟩
  intro key value read
  have beforeRead : readSubscript before.heap (.reference graph) (.integer key) = some value := by
    simpa only [readSubscript,frame] using read
  obtain ⟨cell,values,reference,owned,setRead⟩ := registry.cells key value beforeRead
  exact ⟨cell,values,reference,by simpa only [owners] using owned,(assign_set setRead run).trans setRead⟩

private theorem assign_storage {before after : OwnedHeap}
    {self token tree children intervals reverse graph : Nat} {name : String} {value : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners self = some (.privateStorage token))
    (run : ownedTreeAttributeAssign before self name value = some after) :
    MaintainedBackendStorage after tree children intervals reverse graph :=
  ⟨assign_core storage.core owned run,assign_graph storage.graph run⟩

private theorem assign_caller {before after : OwnedHeap}
    {self token tree children intervals reverse succ pred : Nat} {name : String} {value : Value}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (owned : before.owners self = some (.privateStorage token))
    (run : ownedTreeAttributeAssign before self name value = some after) :
    CallerGraphStorage after tree children intervals reverse succ pred ∧
      after.owners self = some (.privateStorage token) :=
  ⟨⟨assign_core storage.core owned run,assign_graph storage.successors run,
    assign_graph storage.predecessors run⟩,by simpa only [ownedTreeAttributeAssign_owners run] using owned⟩

theorem sourceUfRebuild_counterSuffixStorage {before after : OwnedHeap}
    {self counter counts token tree children intervals reverse succ pred : Nat}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (owned : before.owners self = some (.privateStorage token))
    (run : SourceUfRebuildCounterSuffixRun self counter counts before after) :
    CallerGraphStorage after tree children intervals reverse succ pred ∧
      after.owners self = some (.privateStorage token) := by
  cases run with
  | suffix typeRead valuesRead counterCall selfGet redGet irrGet listCall countsWrite workWrite sizeRead sizeWrite rebuildsRead rebuildsWrite =>
    have memory := suffix_allocations (sourceOfflinePrivateMemory_start storage.core.live) counterCall listCall
    have first := assign_caller (sourceLnfPrivateMemory_callerStorage storage memory)
      (memory.owners _ _ owned) countsWrite
    have second := assign_caller first.1 first.2 workWrite
    have third := assign_caller second.1 second.2 sizeWrite
    exact assign_caller third.1 third.2 rebuildsWrite

theorem sourceUfRebuild_counterSuffixFieldFrame {before after : OwnedHeap}
    {self counter counts : Nat} {name : String}
    (live : StorageLive before)
    (nonCounts : name ≠ "loopcounts") (nonWork : name ≠ "work")
    (nonSize : name ≠ "last_size") (nonRebuilds : name ≠ "rebuilds")
    (run : SourceUfRebuildCounterSuffixRun self counter counts before after) :
    readAttribute after.heap (.reference self) name = readAttribute before.heap (.reference self) name := by
  cases run with
  | suffix typeRead valuesRead counterCall selfGet redGet irrGet listCall countsWrite workWrite sizeRead sizeWrite rebuildsRead rebuildsWrite =>
    have memory := suffix_allocations (sourceOfflinePrivateMemory_start live) counterCall listCall
    obtain ⟨attrs,order,typed⟩ := ufReadAttribute_beforeType typeRead
    have frame := memory.objects _ _ typed
    have reads : readAttribute _ (.reference self) name = readAttribute before.heap (.reference self) name :=
      existingObjects_attribute memory.objects typed name
    exact (ufAttributeAssign_namedFieldFrame nonRebuilds rebuildsWrite).trans
      ((ufAttributeAssign_namedFieldFrame nonSize sizeWrite).trans
        ((ufAttributeAssign_namedFieldFrame nonWork workWrite).trans
          ((ufAttributeAssign_namedFieldFrame nonCounts countsWrite).trans reads)))

end LNF.Reducible.DfsD3

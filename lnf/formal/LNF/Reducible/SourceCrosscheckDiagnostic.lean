module

public import LNF.Reducible.SourceCrosscheckDeletionReplay

@[expose] public section

/-! Actual diagnostic {x: sorted(y) for x,y in succ.items()} builds only
    fresh arrays/dict. Reuses the existing logical sorted-call erasure (any
    permutation), so native sort correspondence/order is NOT claimed. This
    finite frame is independent of the diagnostic's ordering and value-error
    object/traceback/interpreter representation, which remain explicit gaps. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceCrosscheckSortedRowRun (receiver : Value) (before : OwnedHeap) : Nat → OwnedHeap → Prop where
  | sorted {values ordered : List Int} {array : Nat} {after : OwnedHeap}
      (read : deletionSetInts before.heap receiver = some values) (unique : values.Nodup)
      (permutation : ordered.Perm values)
      (allocate : allocateOwned before array (.privateStorage 77) (.array (ordered.map Value.integer)) = some after) :
      SourceCrosscheckSortedRowRun receiver before array after

theorem sourceCrosscheckSortedRowRun_memory {origin before after : OwnedHeap} {receiver : Value} {array : Nat}
    (memory : SourceOfflinePrivateMemory origin before) (run : SourceCrosscheckSortedRowRun receiver before array after) :
    SourceOfflinePrivateMemory origin after ∧ origin.heap array = none := by
  cases run with
  | sorted read unique permutation allocate => exact sourceOfflinePrivateMemory_allocate (object := .array _) memory trivial allocate

inductive SourceCrosscheckDiagnosticRowsRun (succ diagnostic : Nat) : List Int → OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceCrosscheckDiagnosticRowsRun succ diagnostic [] state state
  | next {node : Int} {rest : List Int} {row : Value} {array : Nat} {before sorted after : OwnedHeap} {written : Heap}
      (rowRead : readSubscript before.heap (.reference succ) (.integer node) = some row)
      (sort : SourceCrosscheckSortedRowRun row before array sorted)
      (write : dictionaryWrite sorted.heap (.reference diagnostic) node (.reference array) = some written)
      (tail : SourceCrosscheckDiagnosticRowsRun succ diagnostic rest ⟨written, sorted.owners⟩ after) :
      SourceCrosscheckDiagnosticRowsRun succ diagnostic (node :: rest) before after

theorem sourceCrosscheckDiagnosticRowsRun_memory {origin before after : OwnedHeap} {succ diagnostic : Nat} {nodes : List Int}
    (memory : SourceOfflinePrivateMemory origin before) (fresh : origin.heap diagnostic = none)
    (run : SourceCrosscheckDiagnosticRowsRun succ diagnostic nodes before after) : SourceOfflinePrivateMemory origin after := by
  induction run with
  | done => exact memory
  | next rowRead sort write tail ih =>
    have first := sourceCrosscheckSortedRowRun_memory memory sort
    exact ih (sourceOfflinePrivateMemory_dictionaryWrite first.1 fresh write first.2)

inductive SourceCrosscheckDiagnosticRun (succ : Nat) (before : OwnedHeap) : Nat → OwnedHeap → Prop where
  | diagnostic {keys : List Int} {dictionary : Nat} {allocated after : OwnedHeap}
      (keysRead : sourceOfflineDictKeys before.heap succ = some keys)
      (allocate : allocateOwned before dictionary (.privateStorage 76) (.dictionary (fun _ => none) []) = some allocated)
      (rows : SourceCrosscheckDiagnosticRowsRun succ dictionary keys allocated after) : SourceCrosscheckDiagnosticRun succ before dictionary after

theorem sourceCrosscheckDiagnosticRun_memory {before after : OwnedHeap} {succ diagnostic : Nat}
    (live : StorageLive before) (run : SourceCrosscheckDiagnosticRun succ before diagnostic after) : SourceOfflinePrivateMemory before after := by
  cases run with
  | diagnostic keysRead allocate rows =>
    have first := sourceOfflinePrivateMemory_allocate (sourceOfflinePrivateMemory_start live)
      (by intro _ _ read; cases read) allocate
    exact sourceCrosscheckDiagnosticRowsRun_memory first.1 first.2 rows

inductive SourceCrosscheckOutcome where
  | returnedNone
  | falsePositive (source target : Int) (diagnostic : Nat)
  deriving DecidableEq

inductive SourceCrosscheckVerdictRun (succ : Nat) (source target : Int) : Bool → OwnedHeap → OwnedHeap → SourceCrosscheckOutcome → Prop where
  | returned (state : OwnedHeap) : SourceCrosscheckVerdictRun succ source target false state state .returnedNone
  | raised {before after : OwnedHeap} {diagnostic : Nat}
      (message : SourceCrosscheckDiagnosticRun succ before diagnostic after) :
      SourceCrosscheckVerdictRun succ source target true before after (.falsePositive source target diagnostic)

theorem sourceCrosscheckVerdictRun_memory {before after : OwnedHeap} {succ : Nat} {source target : Int}
    {verdict : Bool} {outcome : SourceCrosscheckOutcome} (live : StorageLive before)
    (run : SourceCrosscheckVerdictRun succ source target verdict before after outcome) : SourceOfflinePrivateMemory before after := by
  cases run with
  | returned => exact sourceOfflinePrivateMemory_start live
  | raised message => exact sourceCrosscheckDiagnosticRun_memory live message

theorem sourceCrosscheckVerdictRun_normal_iff {before after : OwnedHeap} {succ : Nat} {source target : Int}
    {verdict : Bool} {outcome : SourceCrosscheckOutcome}
    (run : SourceCrosscheckVerdictRun succ source target verdict before after outcome) : outcome = .returnedNone ↔ verdict = false := by
  cases run <;> simp

theorem sourceCrosscheckVerdictRun_error {before after : OwnedHeap} {succ : Nat} {source target : Int} {diagnostic : Nat} {verdict : Bool}
    (run : SourceCrosscheckVerdictRun succ source target verdict before after (.falsePositive source target diagnostic)) : verdict = true := by
  cases run
  rfl

theorem sourceCrosscheckVerdictRun_callerStorage {before after : OwnedHeap} {tree children intervals reverse succ pred : Nat}
    {source target : Int} {verdict : Bool} {outcome : SourceCrosscheckOutcome}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (run : SourceCrosscheckVerdictRun succ source target verdict before after outcome) : CallerGraphStorage after tree children intervals reverse succ pred := by
  have memory := sourceCrosscheckVerdictRun_memory storage.core.live run
  have graphFrame : GraphPayloadFrame before after := by
    intro address role owned member
    obtain ⟨object, typed⟩ := storage.core.live address role owned
    exact ⟨memory.objects _ _ typed, (memory.owners _ _ owned).trans owned.symm⟩
  obtain ⟨clock⟩ := storage.core.clock
  exact ⟨⟨memory.live, sourceLnfTreeFields_afterFrame storage.core.fields memory.objects memory.owners,
    sourceLnfChildren_afterFrame storage.core.children memory.objects memory.owners,
    ⟨sourceLnfClock_afterFrame clock memory.objects memory.owners⟩⟩,
    graphPayloadFrame_registry storage.successors graphFrame, graphPayloadFrame_registry storage.predecessors graphFrame⟩

end LNF.Reducible.DfsD3

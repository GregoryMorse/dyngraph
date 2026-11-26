module

public import LNF.Reducible.SourceDfsSnapshotNodeCleanup

public section

/-! Literal succ[n]=set(); pred[n]=set() and del succ[n]; del pred[n]
    graph fragments, with missing-key and isolation guards. These are source
    components, not a claim that interposed DFS/LNF/UF callbacks are erased. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceCallerGraphCreateRun (succ pred : Nat) (node : Int) (before : OwnedHeap) : OwnedHeap → Prop where
  | create {middle after : OwnedHeap} {succCell predCell : Nat}
      (successor : SourceGraphCellStoreRun succ node succCell [] before middle)
      (predecessor : SourceGraphCellStoreRun pred node predCell [] middle after) :
      SourceCallerGraphCreateRun succ pred node before after

inductive SourceCallerGraphEnsureRun (succ pred : Nat) (node : Int) (before : OwnedHeap) : OwnedHeap → Prop where
  | present (guard : sourceGraphKeyContains before.heap succ node = some true) :
      SourceCallerGraphEnsureRun succ pred node before before
  | absent {after : OwnedHeap} (guard : sourceGraphKeyContains before.heap succ node = some false)
      (create : SourceCallerGraphCreateRun succ pred node before after) :
      SourceCallerGraphEnsureRun succ pred node before after

theorem sourceCallerGraphCreate_storage {before after : OwnedHeap} {tree children intervals reverse succ pred : Nat} {node : Int}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (run : SourceCallerGraphCreateRun succ pred node before after) : CallerGraphStorage after tree children intervals reverse succ pred := by
  cases run with
  | create successor predecessor =>
    have current := callerGraphStorage_mutation storage (Or.inl rfl) (.freshEmpty successor)
    exact callerGraphStorage_mutation current (Or.inr rfl) (.freshEmpty predecessor)

theorem sourceCallerGraphCreate_snapshotFrame {before after : OwnedHeap} {tree children intervals reverse succ pred : Nat} {node : Int}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (run : SourceCallerGraphCreateRun succ pred node before after) : SnapshotPayloadFrame before after := by
  cases run with
  | create successor predecessor =>
    have first := sourceGraphCellStore_snapshotFrame storage.core.live storage.successors successor
    have current := callerGraphStorage_mutation storage (Or.inl rfl) (.freshEmpty successor)
    exact snapshotPayloadFrame_trans first (sourceGraphCellStore_snapshotFrame current.core.live current.predecessors predecessor)

theorem sourceCallerGraphEnsure_protect {before after : OwnedHeap} {tree children intervals reverse succ pred : Nat} {node : Int}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (run : SourceCallerGraphEnsureRun succ pred node before after) :
    CallerGraphStorage after tree children intervals reverse succ pred ∧ SnapshotPayloadFrame before after := by
  cases run with
  | present => exact ⟨storage, fun _ _ _ _ => ⟨rfl, rfl⟩⟩
  | absent guard create => exact ⟨sourceCallerGraphCreate_storage storage create, sourceCallerGraphCreate_snapshotFrame storage create⟩

def sourceGraphCellEmpty (heap : Heap) (dictionary : Nat) (node : Int) : Option Bool := do
  let receiver ← readSubscript heap (.reference dictionary) (.integer node)
  match receiver with
  | .reference address =>
    match heap address with
    | some (.set entries) => some entries.isEmpty
    | _ => none
  | _ => none

def sourceCallerGraphIsolated (heap : Heap) (succ pred : Nat) (node : Int) : Option Bool := do
  let incoming ← sourceGraphCellEmpty heap pred node
  if !incoming then return false
  sourceGraphCellEmpty heap succ node

theorem sourceCallerGraphIsolated_empty {heap : Heap} {succ pred succCell predCell : Nat} {node : Int}
    (successorRead : readSubscript heap (.reference succ) (.integer node) = some (.reference succCell))
    (predecessorRead : readSubscript heap (.reference pred) (.integer node) = some (.reference predCell))
    (successorEmpty : heap succCell = some (.set [])) (predecessorEmpty : heap predCell = some (.set [])) :
    sourceCallerGraphIsolated heap succ pred node = some true := by
  simp [sourceCallerGraphIsolated, sourceGraphCellEmpty, successorRead, predecessorRead, successorEmpty, predecessorEmpty]

inductive SourceCallerGraphDeleteRun (succ pred : Nat) (node : Int) (before : OwnedHeap) : OwnedHeap → Prop where
  | delete {middle after : Heap}
      (successor : dictionaryDelete before.heap (.reference succ) node = some middle)
      (predecessor : dictionaryDelete middle (.reference pred) node = some after) :
      SourceCallerGraphDeleteRun succ pred node before ⟨after, before.owners⟩

inductive SourceCallerGraphCleanupRun (root : Int) (succ pred : Nat) (node : Int) (before : OwnedHeap) : OwnedHeap → Prop where
  | root (same : node = root) : SourceCallerGraphCleanupRun root succ pred node before before
  | absent (different : node ≠ root) (guard : sourceGraphKeyContains before.heap succ node = some false) :
      SourceCallerGraphCleanupRun root succ pred node before before
  | connected (different : node ≠ root) (guard : sourceGraphKeyContains before.heap succ node = some true)
      (isolated : sourceCallerGraphIsolated before.heap succ pred node = some false) :
      SourceCallerGraphCleanupRun root succ pred node before before
  | isolated {after : OwnedHeap} (different : node ≠ root)
      (guard : sourceGraphKeyContains before.heap succ node = some true)
      (isolated : sourceCallerGraphIsolated before.heap succ pred node = some true)
      (delete : SourceCallerGraphDeleteRun succ pred node before after) :
      SourceCallerGraphCleanupRun root succ pred node before after

theorem sourceCallerGraphDelete_protect {before after : OwnedHeap} {tree children intervals reverse succ pred : Nat} {node : Int}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (run : SourceCallerGraphDeleteRun succ pred node before after) :
    CallerGraphStorage after tree children intervals reverse succ pred ∧ SnapshotPayloadFrame before after := by
  cases run with
  | @delete middle afterHeap successor predecessor =>
    have firstRun : SourceGraphMutationRun succ before _ := .deleteKey successor
    have first := sourceGraphMutation_snapshotFrame storage.core.live storage.successors firstRun
    have current := callerGraphStorage_mutation storage (Or.inl rfl) firstRun
    have secondRun : SourceGraphMutationRun pred ⟨middle, before.owners⟩ ⟨afterHeap, before.owners⟩ := .deleteKey predecessor
    exact ⟨callerGraphStorage_mutation current (Or.inr rfl) secondRun,
      snapshotPayloadFrame_trans first (sourceGraphMutation_snapshotFrame current.core.live current.predecessors secondRun)⟩

theorem sourceCallerGraphCleanup_protect {before after : OwnedHeap} {tree children intervals reverse succ pred : Nat} {root node : Int}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (run : SourceCallerGraphCleanupRun root succ pred node before after) :
    CallerGraphStorage after tree children intervals reverse succ pred ∧ SnapshotPayloadFrame before after := by
  cases run with
  | root => exact ⟨storage, fun _ _ _ _ => ⟨rfl, rfl⟩⟩
  | absent => exact ⟨storage, fun _ _ _ _ => ⟨rfl, rfl⟩⟩
  | connected => exact ⟨storage, fun _ _ _ _ => ⟨rfl, rfl⟩⟩
  | isolated different guard isolated delete => exact sourceCallerGraphDelete_protect storage delete

theorem sourceCallerGraphCleanup_snapshotContents {before after : OwnedHeap} {tree children intervals reverse succ pred : Nat} {root node : Int}
    {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (saved : SnapshotSavedMemory before snapshot) (contents : DfsSnapshotContents before.heap snapshot data)
    (run : SourceCallerGraphCleanupRun root succ pred node before after) :
    DfsSnapshotContents after.heap snapshot data ∧ SnapshotSavedMemory after snapshot := by
  have frame := (sourceCallerGraphCleanup_protect storage run).2
  exact ⟨snapshotContents_payloadFrame saved contents frame, snapshotSavedMemory_payloadFrame saved frame⟩

theorem sourceGraphCellStore_otherDictionaryFrame {before after : OwnedHeap} {dictionary target cell : Nat}
    {key : Int} {values : List Value} {entries : Int → Option Value} {order : List Int}
    (typed : before.heap dictionary = some (.dictionary entries order)) (different : dictionary ≠ target)
    (run : SourceGraphCellStoreRun target key cell values before after) : after.heap dictionary = before.heap dictionary := by
  cases run with
  | store allocate assign =>
    exact (dictionaryWrite_addressFrame assign different).trans (allocateOwned_existingObjects allocate _ _ typed)

theorem sourceGraphCellStore_dictionaryData {before after : OwnedHeap} {dictionary cell : Nat} {key : Int}
    {values : List Value} {entries : Int → Option Value} {order : List Int}
    (typed : before.heap dictionary = some (.dictionary entries order))
    (run : SourceGraphCellStoreRun dictionary key cell values before after) :
    after.heap dictionary = some (.dictionary (fun current => if current = key then some (.reference cell) else entries current)
      (if entries key = none then order ++ [key] else order)) ∧
      after.heap cell = some (.set values) ∧ after.owners cell = some graphSuccessorRole := by
  cases run with
  | store allocate assign =>
    have current := (allocateOwned_existingObjects allocate _ _ typed).trans typed
    have fresh := (allocateOwned_new_role allocate).2
    have different : cell ≠ dictionary := by
      intro same
      rw [same, current] at fresh
      cases fresh
    exact ⟨dictionaryWrite_dictionary _ _ _ _ _ _ _ current assign,
      (dictionaryWrite_addressFrame assign different).trans fresh, (allocateOwned_new_role allocate).1⟩

theorem sourceCallerGraphCreate_dictionaryData {before after : OwnedHeap} {succ pred : Nat} {node : Int}
    {successors predecessors : Int → Option Value} {succOrder predOrder : List Int}
    (successorTyped : before.heap succ = some (.dictionary successors succOrder))
    (predecessorTyped : before.heap pred = some (.dictionary predecessors predOrder)) (different : succ ≠ pred)
    (run : SourceCallerGraphCreateRun succ pred node before after) :
    ∃ succCell predCell,
      after.heap succ = some (.dictionary (fun current => if current = node then some (.reference succCell) else successors current)
        (if successors node = none then succOrder ++ [node] else succOrder)) ∧
      after.heap pred = some (.dictionary (fun current => if current = node then some (.reference predCell) else predecessors current)
        (if predecessors node = none then predOrder ++ [node] else predOrder)) ∧
      after.heap succCell = some (.set []) ∧ after.heap predCell = some (.set []) := by
  cases run with
  | @create middle after succCell predCell successor predecessor =>
    have first := sourceGraphCellStore_dictionaryData successorTyped successor
    have predFrame := sourceGraphCellStore_otherDictionaryFrame predecessorTyped (Ne.symm different) successor
    have second := sourceGraphCellStore_dictionaryData (predFrame.trans predecessorTyped) predecessor
    have succFrame := sourceGraphCellStore_otherDictionaryFrame first.1 different predecessor
    have cellFrame : after.heap succCell = middle.heap succCell := by
      cases predecessor with
      | store allocate assign =>
        have predCurrent := (allocateOwned_existingObjects allocate _ _ (predFrame.trans predecessorTyped)).trans (predFrame.trans predecessorTyped)
        have separate : succCell ≠ pred := by
          intro same
          rw [same, predFrame.trans predecessorTyped] at first
          cases first.2.1
        exact (dictionaryWrite_addressFrame assign separate).trans (allocateOwned_existingObjects allocate _ _ first.2.1)
    exact ⟨succCell, predCell, succFrame.trans first.1, second.1, cellFrame.trans first.2.1, second.2.1⟩

theorem sourceCallerGraphDelete_dictionaryData {before after : OwnedHeap} {succ pred : Nat} {node : Int}
    {successors predecessors : Int → Option Value} {succOrder predOrder : List Int}
    (successorTyped : before.heap succ = some (.dictionary successors succOrder))
    (predecessorTyped : before.heap pred = some (.dictionary predecessors predOrder)) (different : succ ≠ pred)
    (run : SourceCallerGraphDeleteRun succ pred node before after) :
    after.heap succ = some (.dictionary (fun current => if current = node then none else successors current) (succOrder.erase node)) ∧
      after.heap pred = some (.dictionary (fun current => if current = node then none else predecessors current) (predOrder.erase node)) := by
  cases run with
  | @delete middle afterHeap successor predecessor =>
    have firstResult := dictionaryDelete_result successorTyped successor
    have first : middle succ = some (.dictionary (fun current => if current = node then none else successors current) (succOrder.erase node)) := by
      rw [firstResult]
      exact replaceObject_at _ _ _
    have predFrame : middle pred = before.heap pred := by
      rw [firstResult]
      exact replaceObject_other _ _ _ _ (Ne.symm different)
    have secondResult := dictionaryDelete_result (predFrame.trans predecessorTyped) predecessor
    have succFrame : afterHeap succ = middle succ := by
      rw [secondResult]
      exact replaceObject_other _ _ _ _ different
    exact ⟨succFrame.trans first, by rw [secondResult]; exact replaceObject_at _ _ _⟩

theorem callerFreshKey_appendErase {order : List Int} {node : Int} (fresh : node ∉ order) :
    (order ++ [node]).erase node = order := by
  induction order with
  | nil => simp
  | cons first rest ih =>
    have different : first ≠ node := by intro same; apply fresh; simp [same]
    have absent : node ∉ rest := by intro member; exact fresh (List.mem_cons_of_mem _ member)
    simpa [List.erase, different, Ne.symm different] using congrArg (List.cons first) (ih absent)

theorem sourceCallerGraphCreateDelete_originalDictionaries {before created after : OwnedHeap} {succ pred : Nat} {node : Int}
    {successors predecessors : Int → Option Value} {succOrder predOrder : List Int}
    (successorTyped : before.heap succ = some (.dictionary successors succOrder))
    (predecessorTyped : before.heap pred = some (.dictionary predecessors predOrder)) (different : succ ≠ pred)
    (successorAbsent : successors node = none) (predecessorAbsent : predecessors node = none)
    (successorKeyFresh : node ∉ succOrder) (predecessorKeyFresh : node ∉ predOrder)
    (create : SourceCallerGraphCreateRun succ pred node before created)
    (delete : SourceCallerGraphDeleteRun succ pred node created after) :
    after.heap succ = before.heap succ ∧ after.heap pred = before.heap pred := by
  obtain ⟨succCell, predCell, currentSucc, currentPred, succEmpty, predEmpty⟩ :=
    sourceCallerGraphCreate_dictionaryData successorTyped predecessorTyped different create
  have restored := sourceCallerGraphDelete_dictionaryData currentSucc currentPred different delete
  have succEntries : (fun current => if current = node then none else
      (if current = node then some (.reference succCell) else successors current)) = successors := by
    funext current
    by_cases same : current = node <;> simp [same, successorAbsent]
  have predEntries : (fun current => if current = node then none else
      (if current = node then some (.reference predCell) else predecessors current)) = predecessors := by
    funext current
    by_cases same : current = node <;> simp [same, predecessorAbsent]
  simpa [successorAbsent, predecessorAbsent, succEntries, predEntries,
    callerFreshKey_appendErase successorKeyFresh, callerFreshKey_appendErase predecessorKeyFresh,
    successorTyped, predecessorTyped] using restored

end LNF.Reducible.DfsD3

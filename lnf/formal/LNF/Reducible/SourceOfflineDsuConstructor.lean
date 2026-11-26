module

public import LNF.Reducible.SourceOfflinePrivateMemory

public section

/-! The actual DisjointSet(pred.keys()) constructor and item initialization.
    The finite normal logical instance domain has ordinary attributes and
    integer-key dicts; no supplied private region or after certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def sourceOfflineDsuForest (heap : Heap) (self : Nat) : Option Nat := do
  let .reference forest ← readAttribute heap (.reference self) "djs_forest" | none
  pure forest

@[expose] def sourceOfflineDsuLookup (heap : Heap) (self : Nat) (key : Int) : Option Nat := do
  let forest ← sourceOfflineDsuForest heap self
  let some (.dictionary entries _) := heap forest | none
  let .reference item ← entries key | none
  pure item

theorem sourceOfflineDsuForest_fresh {origin state : OwnedHeap} {self forest : Nat}
    (memory : SourceOfflinePrivateMemory origin state) (selfFresh : origin.heap self = none)
    (read : sourceOfflineDsuForest state.heap self = some forest) : origin.heap forest = none := by
  cases field : readAttribute state.heap (.reference self) "djs_forest" <;> simp [sourceOfflineDsuForest, field] at read
  rename_i value
  cases value <;> simp at read
  cases read
  exact sourceOfflinePrivateMemory_attributeRead memory selfFresh field

theorem sourceOfflineDsuLookup_fresh {origin state : OwnedHeap} {self item : Nat} {key : Int}
    (memory : SourceOfflinePrivateMemory origin state) (selfFresh : origin.heap self = none)
    (read : sourceOfflineDsuLookup state.heap self key = some item) : origin.heap item = none := by
  cases forestRead : sourceOfflineDsuForest state.heap self <;> simp [sourceOfflineDsuLookup, forestRead] at read
  rename_i forest
  cases typed : state.heap forest <;> simp [typed] at read
  rename_i object
  cases object <;> simp at read
  rename_i entries order
  cases entry : entries key <;> simp [entry] at read
  rename_i value
  cases value <;> simp at read
  cases read
  exact memory.closed _ _ (sourceOfflineDsuForest_fresh memory selfFresh forestRead) typed key _ entry

inductive SourceOfflineDsuItemRun (key : Int) (item : Nat) (before : OwnedHeap) : OwnedHeap → Prop where
  | item {allocated valued parented after : OwnedHeap}
      (allocate : allocateOwned before item (.privateStorage 73) (.attributes (fun _ => none) []) = some allocated)
      (value : ownedTreeAttributeAssign allocated item "value" (.integer key) = some valued)
      (parent : ownedTreeAttributeAssign valued item "parent" (.reference item) = some parented)
      (rank : ownedTreeAttributeAssign parented item "rank" (.integer 0) = some after) :
      SourceOfflineDsuItemRun key item before after

theorem sourceOfflineDsuItemRun_memory {origin before after : OwnedHeap} {key : Int} {item : Nat}
    (memory : SourceOfflinePrivateMemory origin before) (run : SourceOfflineDsuItemRun key item before after) :
    SourceOfflinePrivateMemory origin after ∧ origin.heap item = none := by
  cases run with
  | item allocate value parent rank =>
    have first := sourceOfflinePrivateMemory_allocate memory (by intro _ _ read; cases read) allocate
    have second := sourceOfflinePrivateMemory_assign first.1 first.2 value trivial
    have third := sourceOfflinePrivateMemory_assign second first.2 parent first.2
    exact ⟨sourceOfflinePrivateMemory_assign third first.2 rank trivial, first.2⟩

inductive SourceOfflineDsuInitItemsRun (self : Nat) : List Int → OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceOfflineDsuInitItemsRun self [] state state
  | next {key : Int} {rest : List Int} {item forest : Nat} {before made after : OwnedHeap} {written : Heap}
      (makeItem : SourceOfflineDsuItemRun key item before made)
      (forestRead : sourceOfflineDsuForest made.heap self = some forest)
      (write : dictionaryWrite made.heap (.reference forest) key (.reference item) = some written)
      (tail : SourceOfflineDsuInitItemsRun self rest ⟨written, made.owners⟩ after) :
      SourceOfflineDsuInitItemsRun self (key :: rest) before after

theorem sourceOfflineDsuInitItemsRun_memory {origin before after : OwnedHeap} {self : Nat} {keys : List Int}
    (memory : SourceOfflinePrivateMemory origin before) (selfFresh : origin.heap self = none)
    (run : SourceOfflineDsuInitItemsRun self keys before after) : SourceOfflinePrivateMemory origin after := by
  induction run with
  | done => exact memory
  | next item forest write tail ih =>
    have first := sourceOfflineDsuItemRun_memory memory item
    have second := sourceOfflinePrivateMemory_dictionaryWrite first.1
      (sourceOfflineDsuForest_fresh first.1 selfFresh forest) write first.2
    exact ih second

inductive SourceOfflineDsuConstructorRun (self forest : Nat) (keys : List Int) (before : OwnedHeap) : OwnedHeap → Prop where
  | create {allocated empty assigned after : OwnedHeap}
      (allocateSelf : allocateOwned before self (.privateStorage 71) (.attributes (fun _ => none) []) = some allocated)
      (dictionary : allocateOwned allocated forest (.privateStorage 72) (.dictionary (fun _ => none) []) = some empty)
      (assign : ownedTreeAttributeAssign empty self "djs_forest" (.reference forest) = some assigned)
      (items : SourceOfflineDsuInitItemsRun self keys assigned after) : SourceOfflineDsuConstructorRun self forest keys before after

theorem sourceOfflineDsuConstructorRun_memory {origin before after : OwnedHeap} {self forest : Nat} {keys : List Int}
    (memory : SourceOfflinePrivateMemory origin before)
    (run : SourceOfflineDsuConstructorRun self forest keys before after) :
    SourceOfflinePrivateMemory origin after ∧ origin.heap self = none := by
  cases run with
  | create self dictionary assign items =>
    have first := sourceOfflinePrivateMemory_allocate memory (by intro _ _ read; cases read) self
    have second := sourceOfflinePrivateMemory_allocate first.1 (by intro _ _ read; cases read) dictionary
    have third := sourceOfflinePrivateMemory_assign second.1 first.2 assign second.2
    exact ⟨sourceOfflineDsuInitItemsRun_memory third first.2 items, first.2⟩

end LNF.Reducible.DfsD3

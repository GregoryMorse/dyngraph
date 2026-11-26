module

public import LNF.Reducible.SourceUfRebuildSweepInputs

public section

/-! Literal constant comprehensions and zero overrides at UF sweep entry.
    Each row is built by actual ordered dictionary writes. No AFTER contents
    or graph-domain equality is supplied by a caller. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive UfConstantRowsRun (target : Nat) (value : Value) : List Int → OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : UfConstantRowsRun target value [] state state
  | step {key : Int} {keys : List Int} {before after : OwnedHeap} {middle : Heap}
      (write : dictionaryWrite before.heap (.reference target) key value = some middle)
      (tail : UfConstantRowsRun target value keys ⟨middle,before.owners⟩ after) :
      UfConstantRowsRun target value (key :: keys) before after

private theorem rows_data {before after : OwnedHeap} {target : Nat} {value : Value}
    {keys order : List Int} {entries : Int → Option Value}
    (typed : before.heap target = some (.dictionary entries order))
    (run : UfConstantRowsRun target value keys before after) :
    ∃ finalOrder, after.heap target = some (.dictionary
      (fun key => if key ∈ keys then some value else entries key) finalOrder) := by
  induction run generalizing entries order with
  | done => exact ⟨order,by simpa using typed⟩
  | @step key keys before after middle write tail ih =>
    have next := dictionaryWrite_dictionary _ _ _ _ _ _ _ typed write
    obtain ⟨finalOrder,result⟩ := ih next
    have equal : (fun current => if current ∈ keys then some value else
        if current = key then some value else entries current) =
        (fun current => if current ∈ key :: keys then some value else entries current) := by
      funext current
      by_cases member : current ∈ keys <;> by_cases same : current = key <;> simp [member,same]
    exact ⟨finalOrder,by simpa only [equal] using result⟩

private theorem rows_history {before after : OwnedHeap} {target : Nat} {value : Value}
    {keys order : List Int} {entries : Int → Option Value} {role : StorageRole}
    {tree children intervals reverse graph : Nat}
    (typed : before.heap target = some (.dictionary entries order))
    (owned : before.owners target = some role) (allowed : MaintainedAuxiliaryRole role)
    (run : UfConstantRowsRun target value keys before after) :
    MaintainedBackendHistory tree children intervals reverse graph before after := by
  induction run generalizing entries order with
  | done => exact .done _
  | step write tail ih =>
    exact .otherWrite typed owned allowed write
      (ih (dictionaryWrite_dictionary _ _ _ _ _ _ _ typed write) owned)

private theorem rows_frame {before after : OwnedHeap} {target address : Nat} {value : Value}
    {keys : List Int} (different : address ≠ target)
    (run : UfConstantRowsRun target value keys before after) :
    after.heap address = before.heap address := by
  induction run with
  | done => rfl
  | step write tail ih => exact ih.trans (dictionaryWrite_addressFrame write different)

inductive SourceUfConstantDictionaryRun (source target token : Nat) (value : Value)
    (before : OwnedHeap) : OwnedHeap → Prop where
  | build {entries : Int → Option Value} {keys : List Int} {allocated after : OwnedHeap}
      (read : before.heap source = some (.dictionary entries keys))
      (allocate : allocateOwned before target (.privateStorage token) (.dictionary (fun _ => none) []) = some allocated)
      (rows : UfConstantRowsRun target value keys allocated after) :
      SourceUfConstantDictionaryRun source target token value before after

private theorem constant_history {before after : OwnedHeap} {source target token : Nat} {value : Value}
    {tree children intervals reverse graph : Nat}
    (allowed : MaintainedAuxiliaryRole (.privateStorage token))
    (run : SourceUfConstantDictionaryRun source target token value before after) :
    MaintainedBackendHistory tree children intervals reverse graph before after := by
  cases run with
  | build read allocate rows =>
    exact .allocate allocate (rows_history (allocateOwned_new_role allocate).2
      (allocateOwned_new_role allocate).1 allowed rows)

private theorem constant_frame {before after : OwnedHeap} {source target token address : Nat}
    {value : Value} {role : StorageRole}
    (live : StorageLive before) (owned : before.owners address = some role)
    (run : SourceUfConstantDictionaryRun source target token value before after) :
    after.heap address = before.heap address := by
  cases run with
  | build read allocate rows =>
    have different : address ≠ target := by
      intro same
      obtain ⟨object,typed⟩ := live address role owned
      rw [same,allocateOwned_fresh allocate] at typed
      cases typed
    exact (rows_frame different rows).trans (allocateOwned_old_frame live owned allocate).1

private theorem constant_data {before after : OwnedHeap} {source target token : Nat}
    {value : Value} {entries : Int → Option Value} {keys : List Int}
    (typed : before.heap source = some (.dictionary entries keys))
    (run : SourceUfConstantDictionaryRun source target token value before after) :
    ∃ order, after.heap target = some (.dictionary
      (fun key => if key ∈ keys then some value else none) order) := by
  cases run with
  | build read allocate rows =>
    have same := Object.dictionary.inj (Option.some.inj (read.symm.trans typed))
    obtain ⟨rfl,rfl⟩ := same
    exact rows_data (allocateOwned_new_role allocate).2 rows

private theorem rows_owners {before after : OwnedHeap} {target : Nat} {value : Value}
    {keys : List Int} (run : UfConstantRowsRun target value keys before after) :
    after.owners = before.owners := by
  induction run with
  | done => rfl
  | step write tail ih => exact ih

private theorem constant_owned {before after : OwnedHeap} {source target token : Nat}
    {value : Value} (run : SourceUfConstantDictionaryRun source target token value before after) :
    after.owners target = some (.privateStorage token) := by
  cases run with
  | build read allocate rows =>
    rw [rows_owners rows]
    exact (allocateOwned_new_role allocate).1

inductive SourceUfSweepParentTypeSeedRun (pred parents types : Nat)
    (before : OwnedHeap) : OwnedHeap → Prop where
  | seed {parentState typeState : OwnedHeap} {parentZero after : Heap}
      (parent : SourceUfConstantDictionaryRun pred parents 0 (Value.integer 0) before parentState)
      (type : SourceUfConstantDictionaryRun pred types 0 (Value.integer 0) parentState typeState)
      (parentWrite : dictionaryWrite typeState.heap (.reference parents) 0 (Value.integer 0) = some parentZero)
      (typeWrite : dictionaryWrite parentZero (.reference types) 0 (Value.integer 0) = some after) :
      SourceUfSweepParentTypeSeedRun pred parents types before ⟨after,typeState.owners⟩

theorem sourceUfSweep_parentTypeSeed {before after : OwnedHeap}
    {tree children intervals reverse graph pred parents types : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (registry : GraphCellRegistry before pred)
    (run : SourceUfSweepParentTypeSeedRun pred parents types before after) :
    MaintainedBackendStorage after tree children intervals reverse graph ∧
    GraphCellRegistry after pred ∧
    ∃ entries keys parentOrder typeOrder,
      before.heap pred = some (.dictionary entries keys) ∧
      after.heap parents = some (.dictionary
        (fun key => if key = 0 ∨ key ∈ keys then some (Value.integer 0) else none) parentOrder) ∧
      after.heap types = some (.dictionary
        (fun key => if key = 0 ∨ key ∈ keys then some (Value.integer 0) else none) typeOrder) := by
  cases run with
  | seed parent type parentWrite typeWrite =>
    have allowed : MaintainedAuxiliaryRole (.privateStorage 0) := .auxiliary (by decide) (by decide)
    have parentHistory := constant_history (tree := tree) (children := children) (intervals := intervals)
      (reverse := reverse) (graph := graph) allowed parent
    have parentStorage := maintainedHistory_projection storage parentHistory
    have predFrame := constant_frame storage.core.live registry.owned parent
    obtain ⟨entries,keys,predTyped⟩ := registry.typed
    have parentPredTyped := predFrame.trans predTyped
    obtain ⟨parentOrder,parentTyped⟩ := constant_data predTyped parent
    have typeHistory := constant_history (tree := tree) (children := children) (intervals := intervals)
      (reverse := reverse) (graph := graph) allowed type
    have typeStorage := maintainedHistory_projection parentStorage typeHistory
    have actualParentOwned := constant_owned parent
    have parentFrame := constant_frame parentStorage.core.live actualParentOwned type
    have currentParentTyped := parentFrame.trans parentTyped
    obtain ⟨typeOrder,typeTyped⟩ := constant_data parentPredTyped type
    have typeOwned := constant_owned type
    have currentParentOwned := maintainedHistory_oldOwners parentStorage typeHistory _ _ actualParentOwned
    have different : types ≠ parents := by
      cases type with
      | build read allocate rows =>
        intro same
        obtain ⟨object,typed⟩ := parentStorage.core.live _ _ actualParentOwned
        rw [← same,allocateOwned_fresh allocate] at typed
        cases typed
    have first := dictionaryWrite_dictionary _ _ _ _ _ _ _ currentParentTyped parentWrite
    have currentType := (dictionaryWrite_addressFrame parentWrite different).trans typeTyped
    have second := dictionaryWrite_dictionary _ _ _ _ _ _ _ currentType typeWrite
    have finalParent := (dictionaryWrite_addressFrame typeWrite (Ne.symm different)).trans first
    have fullHistory : MaintainedBackendHistory tree children intervals reverse graph _ _ :=
      MaintainedBackendHistory.otherWrite currentParentTyped currentParentOwned allowed parentWrite
      (.otherWrite currentType typeOwned allowed typeWrite (.done _))
    refine ⟨maintainedHistory_projection typeStorage fullHistory,
      maintainedHistory_otherGraphRegistry typeStorage
        (maintainedHistory_otherGraphRegistry parentStorage
          (maintainedHistory_otherGraphRegistry storage registry parentHistory) typeHistory) fullHistory,
      entries,keys,
      (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then parentOrder ++ [0] else parentOrder),
      (if (if 0 ∈ keys then some (Value.integer 0) else none) = none then typeOrder ++ [0] else typeOrder),
      predTyped,?_,?_⟩
    · have equal : (fun key => if key = 0 then some (Value.integer 0) else
          if key ∈ keys then some (Value.integer 0) else none) =
          (fun key => if key = 0 ∨ key ∈ keys then some (Value.integer 0) else none) := by
        funext key
        by_cases zero : key = 0 <;> by_cases member : key ∈ keys <;> simp [zero,member]
      simpa only [equal] using finalParent
    · have equal : (fun key => if key = 0 then some (Value.integer 0) else
          if key ∈ keys then some (Value.integer 0) else none) =
          (fun key => if key = 0 ∨ key ∈ keys then some (Value.integer 0) else none) := by
        funext key
        by_cases zero : key = 0 <;> by_cases member : key ∈ keys <;> simp [zero,member]
      simpa only [equal] using second

end LNF.Reducible.DfsD3

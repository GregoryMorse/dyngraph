module

public import LNF.Reducible.SourceCallerSeedEdges

public section

/-! Actual dictionary enumeration coverage, required by do_dfs allsources.
    Typed dictionaries alone do not imply their key arrays enumerate entries. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

@[expose] def SourceDictionaryKeyOrder (state : OwnedHeap) (dictionary : Nat) : Prop :=
  ∃ entries order, state.heap dictionary = some (.dictionary entries order) ∧
    ∀ key, key ∈ order ↔ entries key ≠ none

private theorem dictionaryWrite_keyOrder {before after : Heap} {dictionary : Nat}
    {entries : Int → Option Value} {order : List Int} {node : Int} {value : Value}
    (typed : before dictionary = some (.dictionary entries order))
    (keys : ∀ key, key ∈ order ↔ entries key ≠ none)
    (run : dictionaryWrite before (.reference dictionary) node value = some after) :
    ∃ next nextOrder, after dictionary = some (.dictionary next nextOrder) ∧
      ∀ key, key ∈ nextOrder ↔ next key ≠ none := by
  refine ⟨_,_,dictionaryWrite_dictionary before after dictionary entries order node value typed run,?_⟩
  intro key
  by_cases fresh : entries node = none
  · by_cases same : key = node
    · subst key; simp [fresh]
    · simp [fresh,same,keys key]
  · by_cases same : key = node
    · subst key; simp [fresh,(keys node).mpr fresh]
    · simp [fresh,same,keys key]

private theorem graphCellStore_keyOrder {before after : OwnedHeap} {dictionary cell : Nat}
    {node : Int} {values : List Value}
    (order : SourceDictionaryKeyOrder before dictionary)
    (run : SourceGraphCellStoreRun dictionary node cell values before after) :
    SourceDictionaryKeyOrder after dictionary := by
  obtain ⟨entries,keys,typed,coverage⟩ := order
  cases run with
  | store allocate assign =>
    have frame := allocateOwned_existingObjects allocate _ _ typed
    exact dictionaryWrite_keyOrder (frame.trans typed) coverage assign

theorem sourceCallerInsertionRegisterRun_keyOrder {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {node : Int}
    (memory : SourceJointCallerMemory before layout) (different : layout.successors ≠ layout.predecessors)
    (order : SourceDictionaryKeyOrder before layout.successors)
    (run : SourceCallerInsertionRegisterRun layout node before after) :
    SourceDictionaryKeyOrder after layout.successors := by
  obtain ⟨first,prepared,successor,predecessor,succ,pred,preparedMemory,tail⟩ :=
    sourceCallerInsertionRegisterRun_graphTail memory run
  obtain ⟨entries,keys,typed,coverage⟩ := graphCellStore_keyOrder order succ
  have predFrame := sourceGraphCellStore_otherObject typed different pred
  have tailFrame := (tail _ _ preparedMemory.storage.successors.owned
    (by simp [GraphPayloadRegion,graphDictionaryRole])).1
  exact ⟨entries,keys,tailFrame.trans (predFrame.trans typed),coverage⟩

theorem sourceCallerInsertionRegisterLoop_keyOrder {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {nodes : List Int}
    (memory : SourceJointCallerMemory before layout) (different : layout.successors ≠ layout.predecessors)
    (order : SourceDictionaryKeyOrder before layout.successors)
    (run : SourceCallerInsertionRegisterLoop layout nodes before after) :
    SourceDictionaryKeyOrder after layout.successors := by
  induction run with
  | done => exact order
  | present guard tail ih => exact ih memory order
  | fresh guard head tail ih =>
    exact ih (sourceCallerInsertionRegisterRun_memory memory head)
      (sourceCallerInsertionRegisterRun_keyOrder memory different order head)

theorem sourceCallerSeedEdges_keyOrder {V : Type u}
    {label : Option V → Int} {layout : SourceRedSeqStateLayout}
    {edges : List (V × V)} {before after : OwnedHeap}
    (order : SourceDictionaryKeyOrder before layout.successors)
    (run : SourceCallerSeedEdges label layout edges before after) :
    SourceDictionaryKeyOrder after layout.successors := by
  induction run with
  | done => exact order
  | add head tail ih =>
    obtain ⟨entries,keys,typed,coverage⟩ := order
    exact ih ⟨entries,keys,(sourceCallerEdgeRun_dictionaryFrame typed head).trans typed,coverage⟩

private theorem seedEdges_dictionaryFrame {V : Type u}
    {label : Option V → Int} {layout : SourceRedSeqStateLayout}
    {edges : List (V × V)} {before after : OwnedHeap} {dictionary : Nat}
    {entries : Int → Option Value} {keys : List Int}
    (typed : before.heap dictionary = some (.dictionary entries keys))
    (run : SourceCallerSeedEdges label layout edges before after) :
    after.heap dictionary = before.heap dictionary := by
  induction run with
  | done => rfl
  | add head tail ih =>
    have frame := sourceCallerEdgeRun_dictionaryFrame typed head
    exact (ih (frame.trans typed)).trans frame

theorem sourceRedSeqStateRegistration_seedKeyOrder {V : Type u}
    {origin initialized registered after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {nodes : List Int} {edges : List (V × V)} {label : Option V → Int}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout 1 origin initialized)
    (registration : SourceCallerInsertionRegisterLoop layout nodes initialized registered)
    (seed : SourceCallerSeedEdges label layout edges registered after) :
    ∃ entries keys, after.heap layout.successors = some (.dictionary entries keys) ∧
      (∀ key, key ∈ keys ↔ entries key ≠ none) ∧
      (∀ key, key ∈ keys ↔ key ∈ nodes ∨ key = 1) := by
  have initial := sourceRedSeqStateRun_memory live init
  have order : SourceDictionaryKeyOrder initialized layout.successors := by
    refine ⟨_,[1],initial.successors.dictionaryTyped,?_⟩
    intro key
    by_cases same : key = 1 <;> simp [sourceCallerRootGraphEntries,same]
  have registeredOrder := sourceCallerInsertionRegisterLoop_keyOrder (sourceRedSeqStateMemory_current initial)
    (Ne.symm (sourceRedSeqStateRun_graphNonalias live init).2.2.2) order registration
  obtain ⟨entries,keys,typed,coverage⟩ := sourceCallerSeedEdges_keyOrder registeredOrder seed
  obtain ⟨beforeEntries,beforeKeys,beforeTyped,_⟩ := registeredOrder
  have frame := seedEdges_dictionaryFrame beforeTyped seed
  refine ⟨entries,keys,typed,coverage,?_⟩
  intro key
  have present : sourceGraphKeyContains after.heap layout.successors key = some true ↔ entries key ≠ none := by
    cases entry : entries key <;> simp [sourceGraphKeyContains,typed,entry]
  have unchanged : sourceGraphKeyContains after.heap layout.successors key =
      sourceGraphKeyContains registered.heap layout.successors key := by simp only [sourceGraphKeyContains,frame]
  exact (coverage key).trans (present.symm.trans (by
    rw [unchanged]; exact sourceRedSeqStateRegistration_graphKeys live init registration key))

theorem sourceRebuildSetup_allsourcesKeyCoverage {before after : OwnedHeap}
    {sources graph allsources stack visited : Nat}
    (live : StorageLive before) (order : SourceDictionaryKeyOrder before graph)
    (run : SourceRebuildSetupRun sources graph allsources stack visited before after) :
    ∃ sourceValues combined : List Value,
      before.heap sources = some (.array sourceValues) ∧
      after.heap allsources = some (.array combined) ∧
      ∀ key, .integer key ∈ combined ↔ .integer key ∈ sourceValues ∨
        sourceGraphKeyContains before.heap graph key = some true := by
  cases run with
  | @setup filtered combined tupled stacked after filterCell tuple sourceValues data orderKeys sourceRead graphRead filterList concatenate initialTuple initialStack initialVisited =>
    obtain ⟨entries,keys,typed,coverage⟩ := order
    obtain ⟨rfl,rfl⟩ := Object.dictionary.inj (Option.some.inj (typed.symm.trans graphRead))
    have live1 := allocateOwned_live live filterList
    have live2 := allocateOwned_live live1 concatenate
    have created := allocateOwned_new_role concatenate
    have first := allocateOwned_old_frame live2 created.1 initialTuple
    have live3 := allocateOwned_live live2 initialTuple
    have second := allocateOwned_old_frame live3 (first.2.trans created.1) initialStack
    have live4 := allocateOwned_live live3 initialStack
    have third := allocateOwned_old_frame live4 (second.2.trans (first.2.trans created.1)) initialVisited
    refine ⟨_,_,sourceRead,third.1.trans (second.1.trans (first.1.trans created.2)),?_⟩
    intro key
    by_cases member : Value.integer key ∈ sourceValues
    · simp [List.mem_append,member]
    · cases entry : entries key <;>
        simp [List.mem_append,List.mem_map,List.mem_filter,member,coverage key,
          sourceGraphKeyContains,graphRead,entry]

end LNF.Reducible.DfsD3

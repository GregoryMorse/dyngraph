module

import LNF.Reducible.SourceCallerConstructorRowDomains
public import LNF.Reducible.SourceCallerOuterRegistration

public section

/-! Native row coverage through the actual endpoint registration branches.
Before coverage is an induction invariant; fresh graph, DFS and LNF effects
are composed in source order. No after-state or SourceOuterMemory premise. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem graphStore_rowFrame {before after : OwnedHeap}
    {dictionary row cell : Nat} {node : Int} {values : List Value}
    {role : StorageRole} {entries : Int → Option Value} {order : List Int}
    (registry : GraphCellRegistry before dictionary)
    (typed : before.heap row = some (.dictionary entries order))
    (owned : before.owners row = some role) (different : role ≠ graphDictionaryRole)
    (run : SourceGraphCellStoreRun dictionary node cell values before after) :
    after.heap row = before.heap row := by
  have separate : row ≠ dictionary := by
    intro same
    have roles := owned.symm.trans (same ▸ registry.owned)
    exact different (Option.some.inj roles)
  exact sourceGraphCellStore_otherDictionaryFrame typed separate run

private theorem graphStore_rows {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {dictionary cell : Nat} {node : Int}
    (memory : SourceJointCallerMemory before layout)
    (registry : GraphCellRegistry before dictionary)
    (run : SourceGraphCellStoreRun dictionary node cell [] before after) :
    after.heap layout.dfs.successors = before.heap layout.dfs.successors ∧
    after.heap layout.intervals = before.heap layout.intervals := by
  obtain ⟨address,entries,order,reference,typed,owned⟩ := memory.storage.core.children.dictionary
  have childAddress := Value.reference.inj reference
  have child := graphStore_rowFrame registry (by simpa only [childAddress] using typed)
    (childRegistry_dictionaryOwned memory.storage.core.children) (by decide) run
  obtain ⟨clock⟩ := memory.storage.core.clock
  have intervalTyped : before.heap layout.intervals = some (.dictionary clock.intervalEntries clock.intervalOrder) := by
    simpa only [Value.reference.inj clock.intervalReference] using clock.intervalHeap
  have intervalOwned : before.owners layout.intervals = some .intervalDictionary := by
    simpa only [Value.reference.inj clock.intervalReference] using clock.intervalOwned
  have interval := graphStore_rowFrame registry intervalTyped intervalOwned (by decide) run
  exact ⟨child,interval⟩

theorem sourceCallerInsertionRegisterRun_rowKeyDomain {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {node : Int}
    (memory : SourceJointCallerMemory before layout)
    (run : SourceCallerInsertionRegisterRun layout node before after) :
    ∀ key : Int,
      (readSubscript after.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = node ∨ readSubscript before.heap (.reference layout.dfs.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = node ∨ readSubscript before.heap (.reference layout.intervals) (.integer key) ≠ none) := by
  cases run with
  | @register succState predState dfsState after succCell predCell childCell intervalCell succ pred operands dfs lnf =>
    have firstMemory := sourceJointCallerMemory_graphMutation memory (Or.inl rfl) (.freshEmpty succ)
    have secondMemory := sourceJointCallerMemory_graphMutation firstMemory (Or.inr rfl) (.freshEmpty pred)
    have thirdMemory := sourceJointCallerMemory_dfsAddNode secondMemory dfs
    have first := graphStore_rows memory memory.storage.successors succ
    have second := graphStore_rows firstMemory firstMemory.storage.predecessors pred
    have domain := sourceCallerAddNodeDfs_rowKeyDomain secondMemory.storage.core dfs
    have tail := (sourceLnfMaintainedWriteHistory_result thirdMemory.storage thirdMemory.lnf
      (sourceLnfAddNodeRun_history thirdMemory.lnf lnf)).2.2
    have childTail := (tail _ _ (childRegistry_dictionaryOwned thirdMemory.storage.core.children)
      (by simp [SourceLnfOutsideRegion])).1
    obtain ⟨clock⟩ := thirdMemory.storage.core.clock
    have intervalOwned : dfsState.owners layout.intervals = some StorageRole.intervalDictionary := by
      simpa only [Value.reference.inj clock.intervalReference] using clock.intervalOwned
    have intervalTail := (tail _ _ intervalOwned (by simp [SourceLnfOutsideRegion])).1
    intro key
    simpa only [readSubscript,childTail,intervalTail,second.1,second.2,first.1,first.2] using domain key

theorem sourceCallerInsertionRegisterRun_keyCoverage {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {node : Int}
    (memory : SourceJointCallerMemory before layout)
    (different : layout.successors ≠ layout.predecessors)
    (coverage : ∀ key : Int,
      (readSubscript before.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript before.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none ↔
        readSubscript before.heap (.reference layout.predecessors) (.integer key) ≠ none))
    (run : SourceCallerInsertionRegisterRun layout node before after) :
    ∀ key : Int,
      (readSubscript after.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none ↔
        readSubscript after.heap (.reference layout.predecessors) (.integer key) ≠ none) := by
  intro key
  have rows := sourceCallerInsertionRegisterRun_rowKeyDomain memory run key
  by_cases same : key = node
  · subst key
    obtain ⟨successor,predecessor,succ,pred,_⟩ := sourceCallerInsertionRegisterRun_freshSets memory different run
    have child := rows.1.mpr (Or.inl rfl)
    have interval := rows.2.mpr (Or.inl rfl)
    simp [succ,pred,child,interval]
  · obtain ⟨succ,pred⟩ := sourceCallerInsertionRegisterRun_otherKeys memory different same run
    simp only [same,false_or] at rows
    simpa only [succ,pred] using
      And.intro (rows.1.trans (coverage key).1)
        (And.intro (rows.2.trans (coverage key).2.1) (coverage key).2.2)

theorem sourceCallerInsertionRegisterLoop_keyCoverage {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {nodes : List Int}
    (memory : SourceJointCallerMemory before layout)
    (different : layout.successors ≠ layout.predecessors)
    (coverage : ∀ key : Int,
      (readSubscript before.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript before.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none ↔
        readSubscript before.heap (.reference layout.predecessors) (.integer key) ≠ none))
    (run : SourceCallerInsertionRegisterLoop layout nodes before after) :
    ∀ key : Int,
      (readSubscript after.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none ↔
        readSubscript after.heap (.reference layout.predecessors) (.integer key) ≠ none) := by
  induction run with
  | done => exact coverage
  | present guard tail ih => exact ih memory coverage
  | fresh guard head tail ih =>
    exact ih (sourceCallerInsertionRegisterRun_memory memory head)
      (sourceCallerInsertionRegisterRun_keyCoverage memory different coverage head)

theorem sourceRedSeqStateRegistration_keyCoverage {before initialized after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {root : Int} {nodes : List Int}
    (live : StorageLive before) (different : layout.successors ≠ layout.predecessors)
    (init : SourceRedSeqStateRun layout root before initialized)
    (registration : SourceCallerInsertionRegisterLoop layout nodes initialized after) :
    ∀ key : Int,
      (readSubscript after.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none ↔
        readSubscript after.heap (.reference layout.predecessors) (.integer key) ≠ none) := by
  exact sourceCallerInsertionRegisterLoop_keyCoverage
    (sourceRedSeqStateMemory_current (sourceRedSeqStateRun_memory live init)) different
    (sourceRedSeqStateRun_keyCoverage live init) registration

end LNF.Reducible.DfsD3

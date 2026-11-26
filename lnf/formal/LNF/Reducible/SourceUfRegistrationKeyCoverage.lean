module

public import LNF.Reducible.SourceUfRegistrationGraphKeys

public section

/-! Complete UF registration transports actual graph/DFS key-domain agreement.
    DFS keys include virtual vertex0 in addition to graph keys.
    BEFORE coverage is an invariant to be established by constructor/caller
    history; no AFTER coverage or frame is supplied. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfAddNode_keyCoverage {before after : OwnedHeap}
    {self successors predecessors tree children intervals reverse parents types lp forest : Nat}
    {node : Int} {parentRole typeRole : StorageRole}
    {lpEntries : String → Option Value} {lpOrder : List String}
    (storage : MaintainedBackendStorage before tree children intervals reverse successors)
    (predRegistry : GraphCellRegistry before predecessors)
    (parentOwned : before.owners parents = some parentRole)
    (typeOwned : before.owners types = some typeRole)
    (different : successors ≠ predecessors)
    (parentGraph : graphDictionaryRole ≠ parentRole)
    (typeGraph : graphDictionaryRole ≠ typeRole)
    (parentChild : .childDictionary ≠ parentRole) (parentInterval : .intervalDictionary ≠ parentRole)
    (typeChild : .childDictionary ≠ typeRole) (typeInterval : .intervalDictionary ≠ typeRole)
    (lpTyped : before.heap lp = some (.attributes lpEntries lpOrder))
    (forestRead : sourceOfflineDsuForest before.heap lp = some forest)
    (forestOwned : before.owners forest = some (.privateStorage 72))
    (coverage : ∀ key : Int,
      (readSubscript before.heap (.reference children) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (.reference successors) (.integer key) ≠ none) ∧
      (readSubscript before.heap (.reference intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (.reference successors) (.integer key) ≠ none) ∧
      (readSubscript before.heap (.reference successors) (.integer key) ≠ none ↔
        readSubscript before.heap (.reference predecessors) (.integer key) ≠ none))
    (run : SourceUfAddNodeRun self successors predecessors tree children intervals reverse parents types lp node before after) :
    ∀ key : Int,
      (readSubscript after.heap (.reference children) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference successors) (.integer key) ≠ none ↔
        readSubscript after.heap (.reference predecessors) (.integer key) ≠ none) := by
  obtain ⟨succCell, predCell, graphKeys⟩ := sourceUfAddNode_graphKeyTransition storage predRegistry
    parentOwned typeOwned different parentGraph typeGraph lpTyped forestRead forestOwned run
  obtain ⟨childCell, intervalCell, dfsKeys⟩ := sourceUfAddNode_dfsRowKeyTransition storage predRegistry
    parentOwned typeOwned parentChild parentInterval typeChild typeInterval lpTyped forestRead forestOwned run
  intro key
  have graph := graphKeys key
  have dfs := dfsKeys key
  rw [graph.1, graph.2, dfs.1, dfs.2]
  by_cases same : key = node
  · simp [same]
  · simpa only [same, ite_false] using coverage key

end LNF.Reducible.DfsD3

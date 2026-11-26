module

public import LNF.Reducible.SourceCallerRestoreParentNil

public section

/-! Root nil output from SAME literal insertion suffix. Current hierarchy is
    derived through source startup/body, never supplied as an AFTER premise.
    Ordinary BEFORE Jungle/child/clock normal domain remains explicit. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem graphHierarchy_rootNilRead {state : OwnedHeap} {layout : ChildLayout N} {parents : Nat} {root : N} {tree : HybridTree N}
    (memory : GraphHierarchy state layout parents root tree) :
    sourceTreeParentRead state.heap (.reference layout.tree) (.integer (layout.label root)) = some .none := by
  simp [sourceTreeParentRead,memory.hierarchy.parentField,memory.hierarchy.parentReads root,memory.rootNil,sourceNodeValue]

variable {V : Type u}

theorem sourceInsertionLiteral_rootNil [DecidableEq V] {J : Jungle V} {x y : V}
    {layout : SourceLoopLayout (Option V)} {successors : Option V → List (Option V)}
    {before : OwnedHeap} {env : Environment} {tree : HybridTree (Option V)} {clock : HybridClock (Option V)} {after : SourceTreeEnvironment (Option V)}
    (memory : SourceOuterMemory layout none (some x) (some y) successors before env tree clock)
    (parents : tree.parent = jungleSourceParent J) (pre : clock.pre = J.pre) (post : clock.post = J.post)
    (run : SourceInsertionLiteralRun layout none (some x) (some y) before env tree after) :
    after.tree.parent none = none ∧
    sourceTreeParentRead after.storage.heap (.reference layout.children.tree) (.integer (layout.children.label none)) = some .none ∧
    readAttribute after.storage.heap (.reference layout.children.tree) "virtual_root" = some (.integer (layout.children.label none)) := by
  cases run with
  | returned visit guard =>
    have current := (sourceVisitedStart_projection memory visit).1
    exact ⟨current.hierarchy.rootNil,graphHierarchy_rootNilRead current.hierarchy,current.rootRead⟩
  | active startup call =>
    obtain ⟨startNode,callee,different,parent,initialFalse,forward,notOld⟩ := sourceOuterStart_jungle_projection memory parents pre post startup
    obtain ⟨state,slots,storage,current,empty,targetFrame⟩ := sourceLiteralHybridCall_projection callee different parent initialFalse call
    exact ⟨current.hierarchy.rootNil,by simpa [storage] using graphHierarchy_rootNilRead current.hierarchy,
      by simpa [storage] using current.rootRead⟩

theorem sourceCallerInsertionDfsRun_rootNil {before after : OwnedHeap} {tree children intervals reverse graph pred : Nat} {source target : Int}
    (storage : CallerGraphStorage before tree children intervals reverse graph pred)
    (run : SourceCallerInsertionDfsRun tree children intervals reverse graph source target before after) :
    ∃ root : Int, readAttribute after.heap (.reference tree) "virtual_root" = some (.integer root) ∧
      sourceTreeParentRead after.heap (.reference tree) (.integer root) = some .none := by
  cases run with
  | @execute V instanceV J x y layout successors env hierarchy clock produced treeAddress childAddress intervalAddress reverseAddress graphAddress sourceLabel targetLabel graphReads reads parents pre post actual =>
    have shaped : CallerGraphStorage before layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph pred := by
      simpa only [treeAddress,childAddress,intervalAddress,reverseAddress,graphAddress] using storage
    have initial := callerGraphStorage_successors shaped
    have memory := jointBackendStorage_outerMemory (maintainedStorage_currentJoint initial rfl graphReads) reads
    have result := sourceInsertionLiteral_rootNil memory parents pre post actual
    exact ⟨layout.children.label none,by simpa [treeAddress] using result.2.2,by simpa [treeAddress] using result.2.1⟩

end LNF.Reducible.DfsD3

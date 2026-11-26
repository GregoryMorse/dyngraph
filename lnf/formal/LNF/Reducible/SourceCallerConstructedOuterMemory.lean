module

public import LNF.Reducible.SourceCallerConstructedOuterHeap
public import LNF.Reducible.SourceCallerOuterEnvironment

public section

/-! Actual constructed tuple operands and literal parameter bindings discharge
    the full read/ownership interface. No AFTER read or SourceOuterMemory input.
    This proves the constructed finite rebuild entry, not whole legal history
    or semantic Jungle/clock correspondence or physical Python execution. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceRedSeqRegistration_constructedOuterMemory {V : Type u}
    {origin initialized registered seeded sourced after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {treeLayout : TreeConstructorLayout}
    {nodes : List V} {edges : List (V × V)} {label : Option V → Int} {root : V}
    {sources allsources stack visited intervals reverse : Nat}
    (source target : V) (live : StorageLive origin) (rootLabel : label (some root) = 1)
    (virtualLabel : label none = 0) (injective : Function.Injective label)
    (covered : ∀ node : V, node ∈ nodes ∨ node = root)
    (init : SourceRedSeqStateRun layout 1 origin initialized)
    (registration : SourceCallerInsertionRegisterLoop layout (nodes.map (fun node => label (some node))) initialized registered)
    (seed : SourceCallerSeedEdges label layout edges registered seeded)
    (sourceArgument : allocateOwned seeded sources (.privateStorage 7) (.array [.integer 1]) = some sourced)
    (run : SourceWholeRebuildRun treeLayout sources layout.successors allsources stack visited intervals reverse none sourced after) :
    ∃ outer : SourceLoopLayout (Option V), ∃ tree : HybridTree (Option V),
    ∃ clock : HybridClock (Option V), ∃ successors : Option V → List (Option V),
    ∃ tuple : Nat, ∃ env : Environment,
      outer.children.label = label ∧ outer.children.tree = treeLayout.tree ∧
      outer.children.dictionary = treeLayout.successors ∧ outer.graph = layout.successors ∧
      outer.intervals = intervals ∧ outer.reverse = reverse ∧
      sourceCallerDfsOperands after.heap tuple = some (treeLayout.tree,intervals,reverse) ∧
      sourceDfsOuterCallEnvironment after.heap tuple layout.successors
        (label (some source)) (label (some target)) = some env ∧
      SourceOuterMemory outer none (some source) (some target) successors after env tree clock ∧
      (∀ a b : V, some b ∈ successors (some a) ↔ (a,b) ∈ edges) := by
  obtain ⟨outer,tree,clock,successors,labelSame,treeSame,childrenSame,graphSame,intervalSame,reverseSame,
    afterLive,hierarchy,events,graphMemory,rootRead,nilOnlyRoot,members⟩ :=
    sourceRedSeqRegistration_constructedOuterHeapReads live rootLabel virtualLabel injective covered
      init registration seed sourceArgument run
  obtain ⟨tuple,owned,operands⟩ := sourceWholeRebuild_returnOperands run
  have matching : sourceCallerDfsOperands after.heap tuple = some (outer.children.tree,outer.intervals,outer.reverse) := by
    simpa only [treeSame,intervalSame,reverseSame] using operands
  have produced : ∃ env, sourceDfsOuterCallEnvironment after.heap tuple outer.graph
      (outer.children.label (some source)) (outer.children.label (some target)) = some env := by
    simp [sourceDfsOuterCallEnvironment,matching]
  obtain ⟨env,environment⟩ := produced
  have bindings := sourceDfsOuterCallEnvironment_bindings matching environment
  refine ⟨outer,tree,clock,successors,tuple,env,labelSame,treeSame,childrenSame,graphSame,intervalSame,reverseSame,
    operands,?_,?_,members⟩
  · simpa only [graphSame,labelSame] using environment
  · exact ⟨afterLive,hierarchy,events,graphMemory,rootRead,
      fun node parent => (nilOnlyRoot node).mp parent,bindings⟩

end LNF.Reducible.DfsD3

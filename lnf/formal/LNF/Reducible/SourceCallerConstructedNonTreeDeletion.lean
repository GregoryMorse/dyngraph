module

public import LNF.Reducible.SourceCallerConstructedOuterMemory
import LNF.Reducible.SourceDeletionNativeNonTreeFrame

public section

/-! Constructed caller deletion binds pred literally and excludes its arbitrary
    suffix from the current decoded parent inequality. The resulting memory and
    every existing field/read are outputs. Whole legal history/Jungle laws open. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceRedSeqRegistration_constructedNonTreeGuardFrame {V : Type u}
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
      (∀ predecessor : Nat,
        ∀ suffix : OwnedHeap → Environment → SourceTreeEnvironment (Option V) → Prop,
        ∀ produced : SourceTreeEnvironment (Option V),
        tree.parent (some target) ≠ some (some source) →
        SourceDeletionLiteralRun outer suffix after (bindEnvironment env "pred" (.reference predecessor)) tree produced →
        SourceOuterMemory outer none (some source) (some target) successors produced.storage produced.env tree clock ∧
        produced.tree = tree ∧ ExistingObjectFrame after.heap produced.storage.heap ∧
        (∀ name ∈ treeFields, readAttribute produced.storage.heap (.reference treeLayout.tree) name =
          readAttribute after.heap (.reference treeLayout.tree) name) ∧
        (∀ address object, after.heap address = some object → ∀ key,
          readSubscript produced.storage.heap (.reference address) key = readSubscript after.heap (.reference address) key)) := by
  obtain ⟨outer,tree,clock,successors,tuple,env,labelSame,treeSame,childrenSame,graphSame,intervalSame,reverseSame,
    operands,environment,memory,members⟩ :=
    sourceRedSeqRegistration_constructedOuterMemory source target live rootLabel virtualLabel injective covered
      init registration seed sourceArgument run
  refine ⟨outer,tree,clock,successors,tuple,env,labelSame,treeSame,childrenSame,graphSame,intervalSame,reverseSame,
    operands,environment,?_⟩
  intro predecessor suffix produced nonTree actual
  have deletionMemory := sourceOuter_afterLocal memory "pred" (.reference predecessor) (by decide)
  have result := sourceDeletionLiteral_nativeNonTree_outerMemory deletionMemory nonTree actual
  have fields := sourceDeletionLiteral_nativeNonTree_allFields deletionMemory nonTree actual
  exact ⟨result.1,result.2.1,fields.1,by simpa only [treeSame] using fields.2.1,fields.2.2⟩

end LNF.Reducible.DfsD3

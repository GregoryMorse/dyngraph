module

public import LNF.Reducible.SourceDfsGuardJunglePreservation
import LNF.Reducible.SourceCallerConstructedOuterJungle
public import LNF.Reducible.SourceCallerDfsTuple
public import LNF.Reducible.SourceCallerInsertionNodes
public import LNF.Reducible.SourceCallerOuterEnvironment
public import LNF.Reducible.SourceCallerSeedEdges

public section

/-! Constructed actual native caller D3: both guards preserve the same Jungle,
    native tree and every existing heap field. Legal-history closure is separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceRedSeqRegistration_constructedD3JungleGuards {V : Type u} [DecidableEq V]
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
    ∃ tuple : Nat, ∃ env : Environment, ∃ jungle : LNF.Jungle V,
      outer.children.label = label ∧ outer.children.tree = treeLayout.tree ∧
      outer.children.dictionary = treeLayout.successors ∧ outer.graph = layout.successors ∧
      outer.intervals = intervals ∧ outer.reverse = reverse ∧
      sourceCallerDfsOperands after.heap tuple = some (treeLayout.tree,intervals,reverse) ∧
      sourceDfsOuterCallEnvironment after.heap tuple layout.successors
        (label (some source)) (label (some target)) = some env ∧
      SourceOuterMemory outer none (some source) (some target) successors after env tree clock ∧
      (∀ a b : V, some b ∈ successors (some a) ↔ (a,b) ∈ edges) ∧
      tree.parent = jungleSourceParent jungle ∧ clock.pre = jungle.pre ∧ clock.post = jungle.post ∧
      (∀ produced : SourceTreeEnvironment (Option V),
        SourceInsertionLiteralRun outer none (some source) (some target) after env tree produced →
        sourceTreeParentRead produced.storage.heap (.reference outer.children.tree)
          (.integer (label (some target))) ≠ some (.integer (label (some source))) →
        SourceOuterMemory outer none (some source) (some target) successors produced.storage produced.env produced.tree clock ∧
        produced.tree = tree ∧ produced.tree.parent = jungleSourceParent jungle ∧
        ExistingObjectFrame after.heap produced.storage.heap ∧
        (∀ name ∈ treeFields, readAttribute produced.storage.heap (.reference outer.children.tree) name =
          readAttribute after.heap (.reference outer.children.tree) name) ∧
        (∀ address object, after.heap address = some object → ∀ key,
          readSubscript produced.storage.heap (.reference address) key = readSubscript after.heap (.reference address) key)) ∧
      (∀ predecessor : Nat,
        ∀ suffix : OwnedHeap → Environment → SourceTreeEnvironment (Option V) → Prop,
        ∀ produced : SourceTreeEnvironment (Option V),
        jungle.parent target ≠ some source →
        SourceDeletionLiteralRun outer suffix after (bindEnvironment env "pred" (.reference predecessor)) tree produced →
        SourceOuterMemory outer none (some source) (some target) successors produced.storage produced.env produced.tree clock ∧
        produced.tree = tree ∧ produced.tree.parent = jungleSourceParent jungle ∧
        ExistingObjectFrame after.heap produced.storage.heap ∧
        (∀ name ∈ treeFields, readAttribute produced.storage.heap (.reference outer.children.tree) name =
          readAttribute after.heap (.reference outer.children.tree) name) ∧
        (∀ address object, after.heap address = some object → ∀ key,
          readSubscript produced.storage.heap (.reference address) key = readSubscript after.heap (.reference address) key)) := by
  obtain ⟨outer,tree,clock,successors,tuple,env,jungle,labelSame,treeSame,childrenSame,graphSame,intervalSame,reverseSame,
    operands,environment,memory,members,parents,pre,post⟩ :=
    sourceRedSeqRegistration_constructedOuterJungle source target live rootLabel virtualLabel injective covered
      init registration seed sourceArgument run
  refine ⟨outer,tree,clock,successors,tuple,env,jungle,labelSame,treeSame,childrenSame,graphSame,intervalSame,reverseSame,
    operands,environment,memory,members,parents,pre,post,?_,?_⟩
  · intro produced actual nonAdoption
    exact sourceInsertionLiteral_nonAdopting_jungleMemory memory parents pre post actual
      (by simpa only [labelSame] using nonAdoption)
  · intro predecessor suffix produced nonTree actual
    have current := sourceOuter_afterLocal memory "pred" (.reference predecessor) (by decide)
    exact sourceDeletionLiteral_nonTree_jungleMemory current parents nonTree actual

end LNF.Reducible.DfsD3

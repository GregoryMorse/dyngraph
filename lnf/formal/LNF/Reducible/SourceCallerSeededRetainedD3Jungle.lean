module

public import LNF.Reducible.SourceCallerRetainedD3JungleGuards
import LNF.Reducible.SourceCallerSeedOuterJungle

public section

/-! Constructor/registration/seed binding for the general D3 history theorem.
Initial native reads, level absence and final caller operands are source-derived.
No AFTER read, SourceOuterMemory or valid seeded Configuration premise. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRedSeqStateRegistration_d3Calls_currentJungleGuards {V : Type} [DecidableEq V]
    {origin initialized registered seeded after : OwnedHeap} {caller : SourceRedSeqStateLayout}
    {nodes : List Int} {edges final : List (V × V)} {root : V}
    (live : StorageLive origin) (init : SourceRedSeqStateRun caller 1 origin initialized)
    (registration : SourceCallerInsertionRegisterLoop caller nodes initialized registered)
    (label : Option V → Int) (injective : Function.Injective label)
    (virtualLabel : label none = 0) (rootLabel : label (some root) = 1)
    (covered : ∀ node : V, label (some node) ∈ nodes ∨ label (some node) = 1)
    (scope : ∀ key, key ∈ nodes → ∃ node : V, label (some node) = key)
    (seed : SourceCallerSeedEdges label caller edges registered seeded)
    (calls : SourceRetainedD3Calls label caller root registrationSourceParent edges seeded final after)
    (source target : V) (window stack visited startupTime windowLow windowHigh : Nat) :
    ∃ layout : SourceLoopLayout (Option V), ∃ tree : HybridTree (Option V),
    ∃ clock : HybridClock (Option V), ∃ env successors,
      layout.children.label = label ∧ layout.children.tree = caller.dfs.tree ∧
      layout.children.dictionary = caller.dfs.successors ∧
      layout.intervals = caller.intervals ∧ layout.reverse = caller.reverse ∧
      layout.graph = caller.successors ∧ layout.window = window ∧
      layout.stack = stack ∧ layout.visited = visited ∧
      tree.parent = registrationSourceParent ∧
      clock.time = startupTime ∧ clock.windowLow = windowLow ∧ clock.windowHigh = windowHigh ∧
      SourceJointCallerMemory after caller ∧
      GraphInputReads after.heap (loopGraphLayout layout) none successors ∧
      (∀ a b : V, some b ∈ successors (some a) ↔ (a,b) ∈ final) ∧
      sourceDfsOuterCallEnvironment after.heap caller.dfsTuple caller.successors
        (label (some source)) (label (some target)) = some env ∧
      SourceOuterReads layout none (some source) (some target) after.heap env tree clock ∧
      SourceOuterMemory layout none (some source) (some target) successors after env tree clock ∧
      ∃ jungle : LNF.Jungle V, tree.parent = jungleSourceParent jungle ∧
        clock.pre = jungle.pre ∧ clock.post = jungle.post ∧
        SourceD3JungleGuards layout source target successors after env tree clock jungle := by
  obtain ⟨graph,successors,data,vertices,oldChildCell,oldIntervalCell,children,pre,post,reverse,
    labelSame,address,graphReads,matching,memory,domain,reads,invariant,exactScope,
    consistent,unique,shape,oldParentReads,oldLevel,values,clockShape,intervalRows,reverseRows,
    childRows,childUnique,childConsistent,oldRows⟩ :=
    sourceRedSeqStateRegistration_seedClockReads live init registration label injective virtualLabel rootLabel covered scope seed
  obtain ⟨layout,tree,clock,env,oldSuccessors,labelAddress,treeAddress,childAddress,intAddress,revAddress,
    graphAddress,windowAddress,stackAddress,visitedAddress,parentSame,timeSame,lowSame,highSame,
    oldMemory,oldGraph,oldMatching,oldCall,oldReads,oldOuter,jungle,parents,pre,post⟩ :=
    sourceRedSeqStateRegistration_seedOuterJungle live init registration label injective virtualLabel rootLabel
      covered scope seed (some source) (some target) window stack visited startupTime windowLow windowHigh
  have different := Ne.symm (sourceRedSeqStateRun_graphNonalias live init).2.2.2
  have actual : SourceRetainedD3Calls layout.children.label caller root tree.parent edges seeded final after := by
    simpa only [labelAddress,parentSame] using calls
  have result := sourceRetainedD3Calls_currentOuterReads oldMemory different domain treeAddress childAddress
    intAddress revAddress graphAddress oldGraph oldReads reads
    (fun _ => (sourceRedSeqStateRegistration_levelTyped live init registration seed).1)
    (by simpa only [labelAddress] using rootLabel) oldMatching actual
  obtain ⟨childCell,intervalCell,current,currentGraph,currentMatching,currentReads,currentOuter⟩ := result.2.2.2.2
  obtain ⟨guardChildCell,guardIntervalCell,guardGraph,guardGraphReads,guardMatching,guardOuter,guards⟩ :=
    sourceRetainedD3Calls_currentJungleGuards oldMemory different domain treeAddress childAddress
      intAddress revAddress graphAddress oldGraph oldReads reads
      (fun _ => (sourceRedSeqStateRegistration_levelTyped live init registration seed).1)
      (by simpa only [labelAddress] using rootLabel) oldMatching actual parents pre post
  have currentOperands := sourceCallerDfsTupleMemory_operands result.1.dfsTuple
  have oldOperands := sourceCallerDfsTupleMemory_operands oldMemory.dfsTuple
  have call : sourceDfsOuterCallEnvironment after.heap caller.dfsTuple caller.successors
      (label (some source)) (label (some target)) = some env := by
    simpa only [sourceDfsOuterCallEnvironment,currentOperands,oldOperands] using oldCall
  refine ⟨relocatedOuterLayout layout guardChildCell guardIntervalCell,tree,clock,env,guardGraph,
    labelAddress,treeAddress,childAddress,intAddress,revAddress,graphAddress,windowAddress,stackAddress,
    visitedAddress,parentSame,timeSame,lowSame,highSame,result.1,guardGraphReads,guardMatching,call,?_,guardOuter,jungle,parents,pre,post,guards⟩
  exact ⟨guardOuter.hierarchy.hierarchy.children.fieldRead,guardOuter.hierarchy.hierarchy.children.cellRead,
    guardOuter.hierarchy.hierarchy.children.arrays,guardOuter.hierarchy.hierarchy.parentField,
    guardOuter.hierarchy.hierarchy.parentReads,guardOuter.hierarchy.parentTyped,guardOuter.hierarchy.consistent,
    guardOuter.hierarchy.unique,guardOuter.hierarchy.rootNil,guardOuter.hierarchy.levelTyped,
    guardOuter.events.cellRead,guardOuter.events.cells,guardOuter.events.reverseTyped,guardOuter.events.reverseRead,
    guardOuter.rootRead,guardOuter.nilOnlyRoot,guardOuter.bindings⟩

end LNF.Reducible.DfsD3

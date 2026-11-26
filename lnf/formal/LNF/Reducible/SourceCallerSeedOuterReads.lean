module

public import LNF.Reducible.SourceCallerSeedClockReads
public import LNF.Reducible.SourceCallerOuterEnvironment
import LNF.Reducible.SourceDfsJointOuter
import LNF.Reducible.SourceCallerConstructorAttributes
import LNF.Reducible.SourceCallerTreeAttributeFrames

public section

/-! All17 current-read clauses from actual construction, guarded registration,
and paired seed graph stages on one heap and literal caller tuple/environment.
The registered star is not asserted to be a valid DFS jungle for seed edges.
Startup control numbers are arbitrary parameters: these reads observe only the
pre/post/reverse clock fields; actual startup computes controls separately. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceRedSeqStateRegistration_seedOuterReads {V : Type u}
    {origin initialized registered after : OwnedHeap} {caller : SourceRedSeqStateLayout}
    {nodes : List Int} {edges : List (V × V)} {root : V}
    (live : StorageLive origin) (init : SourceRedSeqStateRun caller 1 origin initialized)
    (registration : SourceCallerInsertionRegisterLoop caller nodes initialized registered)
    (label : Option V → Int) (injective : Function.Injective label)
    (virtualLabel : label none = 0) (rootLabel : label (some root) = 1)
    (covered : ∀ node : V, label (some node) ∈ nodes ∨ label (some node) = 1)
    (scope : ∀ key, key ∈ nodes → ∃ node : V, label (some node) = key)
    (seed : SourceCallerSeedEdges label caller edges registered after)
    (source target : Option V) (window stack visited startupTime windowLow windowHigh : Nat) :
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
      (∀ a b : V, some b ∈ successors (some a) ↔ (a,b) ∈ edges) ∧
      sourceDfsOuterCallEnvironment after.heap caller.dfsTuple caller.successors
        (label source) (label target) = some env ∧
      SourceOuterReads layout none source target after.heap env tree clock := by
  obtain ⟨graph,successors,data,vertices,childCell,intervalCell,children,pre,post,reverse,
    labelSame,address,graphReads,matching,memory,domain,reads,invariant,exactScope,
    consistent,unique,shape,parentReads,level,values,clockShape,intervalRows,reverseRows,
    childRows,childUnique,childConsistent,rows⟩ :=
    sourceRedSeqStateRegistration_seedClockReads live init registration label injective virtualLabel rootLabel covered scope seed
  obtain ⟨parents,parentOrder,parentField,parentTyped,parentValues,rootNil,nilOnlyRoot⟩ := parentReads
  let layout : SourceLoopLayout (Option V) :=
    ⟨⟨label,injective,caller.dfs.tree,caller.dfs.successors,childCell⟩,
      parents,caller.intervals,caller.reverse,intervalCell,window,caller.successors,graph.cell,stack,visited⟩
  let tree : HybridTree (Option V) := ⟨registrationSourceParent,children⟩
  let clock : HybridClock (Option V) := ⟨pre,post,reverse,startupTime,windowLow,windowHigh⟩
  let env := bindEnvironment (bindEnvironment (bindEnvironment (bindEnvironment
    (bindEnvironment (bindEnvironment (fun _ => none) "succ" (.reference caller.successors))
    "dfs_tree" (.reference caller.dfs.tree)) "dfs_int" (.reference caller.intervals))
    "dfs_revint" (.reference caller.reverse)) "x" (.integer (label source))) "y" (.integer (label target))
  have operands := sourceCallerDfsTupleMemory_operands memory.dfsTuple
  have call : sourceDfsOuterCallEnvironment after.heap caller.dfsTuple caller.successors
      (label source) (label target) = some env := by
    simp [sourceDfsOuterCallEnvironment,operands,env]
  have bindings : SourceOuterBindings env layout source target :=
    sourceDfsOuterCallEnvironment_bindings operands call
  have graphSame : loopGraphLayout layout = graph := by
    cases graph
    cases labelSame
    cases address
    rfl
  obtain ⟨order,typed⟩ := sourceRedSeqStateRun_attributes live init
  have initialMemory := sourceRedSeqStateMemory_current (sourceRedSeqStateRun_memory live init)
  have registrationFrame := sourceCallerInsertionRegisterLoop_attributeFrame initialMemory registration
  have registeredTyped := registrationFrame.trans typed
  have seedFrame := sourceCallerSeedEdges_attributeObject registeredTyped seed
  have finalTyped := seedFrame.trans registeredTyped
  have childField : readAttribute after.heap (.reference caller.dfs.tree) "succ" = some (.reference caller.dfs.successors) := by
    simp [readAttribute,finalTyped,constructorAttributes,attributePut]
  have rootRead : readAttribute after.heap (.reference caller.dfs.tree) "virtual_root" = some (.integer 0) := by
    simp [readAttribute,finalTyped,constructorAttributes,attributePut]
  refine ⟨layout,tree,clock,env,successors,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    memory,?_,matching,call,?_⟩
  · simpa only [graphSame] using graphReads
  · constructor
    · exact childField
    · intro node
      obtain ⟨childValues,intervalValues,childData,intervalData,childRef,childHeap,intervalRef,intervalHeap⟩ := rows node
      exact childRef
    · intro node
      obtain ⟨childValues,intervalValues,childData,intervalData,childRef,childHeap,intervalRef,intervalHeap⟩ := rows node
      have same := Option.some.inj (childData.symm.trans (childRows node))
      simpa [layout,tree,encodedChildren,same] using childHeap
    · exact parentField
    · exact parentValues
    · exact ⟨data.parents,parentOrder,parentTyped⟩
    · intro first second member
      exact childConsistent first second member
    · exact childUnique
    · exact rootNil
    · exact level
    · intro node
      obtain ⟨childValues,intervalValues,childData,intervalData,childRef,childHeap,intervalRef,intervalHeap⟩ := rows node
      exact intervalRef
    · intro node
      obtain ⟨childValues,intervalValues,childData,intervalData,childRef,childHeap,intervalRef,intervalHeap⟩ := rows node
      have same := Option.some.inj (intervalData.symm.trans (intervalRows node))
      simpa [layout,clock,same] using intervalHeap
    · exact ⟨data.reverse,data.reverseOrder,reads.reverseData⟩
    · intro stamp
      simpa [layout,clock,readSubscript,reads.reverseData] using reverseRows stamp
    · simpa only [layout,virtualLabel] using rootRead
    · exact nilOnlyRoot
    · exact bindings

theorem sourceRedSeqStateRegistration_seedOuterMemory {V : Type u}
    {origin initialized registered after : OwnedHeap} {caller : SourceRedSeqStateLayout}
    {nodes : List Int} {edges : List (V × V)} {root : V}
    (live : StorageLive origin) (init : SourceRedSeqStateRun caller 1 origin initialized)
    (registration : SourceCallerInsertionRegisterLoop caller nodes initialized registered)
    (label : Option V → Int) (injective : Function.Injective label)
    (virtualLabel : label none = 0) (rootLabel : label (some root) = 1)
    (covered : ∀ node : V, label (some node) ∈ nodes ∨ label (some node) = 1)
    (scope : ∀ key, key ∈ nodes → ∃ node : V, label (some node) = key)
    (seed : SourceCallerSeedEdges label caller edges registered after)
    (source target : Option V) (window stack visited startupTime windowLow windowHigh : Nat) :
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
      (∀ a b : V, some b ∈ successors (some a) ↔ (a,b) ∈ edges) ∧
      sourceDfsOuterCallEnvironment after.heap caller.dfsTuple caller.successors
        (label source) (label target) = some env ∧
      SourceOuterReads layout none source target after.heap env tree clock ∧
      SourceOuterMemory layout none source target successors after env tree clock := by
  obtain ⟨layout,tree,clock,env,successors,labelSame,treeAddress,childAddress,intAddress,revAddress,
    graphAddress,windowAddress,stackAddress,visitedAddress,parentSame,timeSame,lowSame,highSame,
    memory,graphReads,matching,call,reads⟩ :=
    sourceRedSeqStateRegistration_seedOuterReads live init registration label injective virtualLabel rootLabel
      covered scope seed source target window stack visited startupTime windowLow windowHigh
  have shaped : CallerGraphStorage after layout.children.tree layout.children.dictionary layout.intervals
      layout.reverse layout.graph caller.predecessors := by
    simpa only [treeAddress,childAddress,intAddress,revAddress,graphAddress] using memory.storage
  have outer := jointBackendStorage_outerMemory
    (maintainedStorage_currentJoint (callerGraphStorage_successors shaped) rfl graphReads) reads
  exact ⟨layout,tree,clock,env,successors,labelSame,treeAddress,childAddress,intAddress,revAddress,
    graphAddress,windowAddress,stackAddress,visitedAddress,parentSame,timeSame,lowSame,highSame,
    memory,graphReads,matching,call,reads,outer⟩

end LNF.Reducible.DfsD3

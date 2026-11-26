module

import LNF.Reducible.SourceCallerSeedClockReads
public import LNF.Reducible.SourceCallerRetainedMixedHistory
import LNF.Reducible.SourceCallerCompleteAttributeFrames
import LNF.Reducible.SourceCallerOuterEnvironment
import LNF.Reducible.SourceDfsJointOuter

public section

/-! All17 current observations after actual mixed rejected insertion and
retained non-tree deletion histories with changing semantic edge lists. Current native row references are reconstructed from the preserved
payload; neither row-address identity nor an AFTER interface is assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceRedSeqStateRegistration_mixedCalls_currentOuterReads {V : Type} [DecidableEq V]
    {origin initialized registered seeded after : OwnedHeap} {caller : SourceRedSeqStateLayout}
    {nodes : List Int} {edges final : List (V × V)} {root : V}
    (live : StorageLive origin) (init : SourceRedSeqStateRun caller 1 origin initialized)
    (registration : SourceCallerInsertionRegisterLoop caller nodes initialized registered)
    (label : Option V → Int) (injective : Function.Injective label)
    (virtualLabel : label none = 0) (rootLabel : label (some root) = 1)
    (covered : ∀ node : V, label (some node) ∈ nodes ∨ label (some node) = 1)
    (scope : ∀ key, key ∈ nodes → ∃ node : V, label (some node) = key)
    (seed : SourceCallerSeedEdges label caller edges registered seeded)
    (calls : SourceRetainedMixedCalls label caller root registrationSourceParent edges seeded final after)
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
      (∀ a b : V, some b ∈ successors (some a) ↔ (a,b) ∈ final) ∧
      sourceDfsOuterCallEnvironment after.heap caller.dfsTuple caller.successors
        (label source) (label target) = some env ∧
      SourceOuterReads layout none source target after.heap env tree clock := by
  obtain ⟨graph,successors,data,vertices,oldChildCell,oldIntervalCell,children,pre,post,reverse,
    labelSame,address,graphReads,matching,memory,domain,reads,invariant,exactScope,
    consistent,unique,shape,oldParentReads,oldLevel,values,clockShape,intervalRows,reverseRows,
    childRows,childUnique,childConsistent,oldRows⟩ :=
    sourceRedSeqStateRegistration_seedClockReads live init registration label injective virtualLabel rootLabel covered scope seed
  have different := Ne.symm (sourceRedSeqStateRun_graphNonalias live init).2.2.2
  obtain ⟨order,typed⟩ := sourceRedSeqStateRun_attributes live init
  have initialMemory := sourceRedSeqStateMemory_current (sourceRedSeqStateRun_memory live init)
  have registrationFrame := sourceCallerInsertionRegisterLoop_attributeFrame initialMemory registration
  have registeredTyped := registrationFrame.trans typed
  have seedFrame := sourceCallerSeedEdges_attributeObject registeredTyped seed
  have seededTyped := seedFrame.trans registeredTyped
  have field : readAttribute seeded.heap (.reference caller.dfs.tree) "succ" = some (.reference caller.dfs.successors) := by
    simp [readAttribute,seededTyped,constructorAttributes,attributePut]
  have hierarchyValues : SnapshotHierarchyValues data graph.label
      (⟨registrationSourceParent,children⟩ : HybridTree (Option V)) := by
    constructor
    · simpa only [labelSame] using childRows
    · intro node
      obtain ⟨parent,parentOrder,parentField,parentTyped,parentValues,rootNil,nilOnlyRoot⟩ := oldParentReads
      simpa only [readSubscript,parentTyped,labelSame] using parentValues node
  have actual : SourceRetainedMixedCalls graph.label caller root registrationSourceParent edges seeded final after := by
    simpa only [labelSame] using calls
  obtain ⟨currentMemory,currentDomain,frame,currentSnapshot,current,currentReads,currentMembers⟩ :=
    sourceRetainedMixedCalls_snapshotGraphReads memory different domain address graphReads field reads hierarchyValues
      (by simpa only [labelSame] using rootLabel) matching actual
  have coverage : ∀ node : Option V, label node = 0 ∨ label node ∈ vertices := by
    intro node
    cases node with
    | none => exact Or.inl virtualLabel
    | some node => exact Or.inr ((exactScope _).mpr ⟨node,rfl⟩)
  obtain ⟨childCell,intervalCell,rows⟩ := dfsRegistrationSnapshot_semanticRows currentSnapshot invariant coverage
  have parentReads := dfsRegistrationSnapshot_semanticParentReads currentSnapshot invariant shape injective virtualLabel
    (fun node => (exactScope _).mpr ⟨node,rfl⟩)
  obtain ⟨parents,parentOrder,parentField,parentTyped,parentValues,rootNil,nilOnlyRoot⟩ := parentReads
  have noLevel := (sourceRedSeqStateRegistration_levelTyped live init registration seed).1
  have level : LevelDictionaryTyped after.heap (.reference caller.dfs.tree) := by
    intro receiver field
    have same : readAttribute after.heap (.reference caller.dfs.tree) "level" = none := by
      simpa only [readAttribute,frame] using noLevel
    rw [same] at field
    cases field
  let layout : SourceLoopLayout (Option V) :=
    ⟨⟨label,injective,caller.dfs.tree,caller.dfs.successors,childCell⟩,
      parents,caller.intervals,caller.reverse,intervalCell,window,caller.successors,graph.cell,stack,visited⟩
  let tree : HybridTree (Option V) := ⟨registrationSourceParent,children⟩
  let clock : HybridClock (Option V) := ⟨pre,post,reverse,startupTime,windowLow,windowHigh⟩
  let env := bindEnvironment (bindEnvironment (bindEnvironment (bindEnvironment
    (bindEnvironment (bindEnvironment (fun _ => none) "succ" (.reference caller.successors))
    "dfs_tree" (.reference caller.dfs.tree)) "dfs_int" (.reference caller.intervals))
    "dfs_revint" (.reference caller.reverse)) "x" (.integer (label source))) "y" (.integer (label target))
  have operands := sourceCallerDfsTupleMemory_operands currentMemory.dfsTuple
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
  have finalTyped := frame.trans seededTyped
  have childField : readAttribute after.heap (.reference caller.dfs.tree) "succ" = some (.reference caller.dfs.successors) := by
    simp [readAttribute,finalTyped,constructorAttributes,attributePut]
  have rootRead : readAttribute after.heap (.reference caller.dfs.tree) "virtual_root" = some (.integer 0) := by
    simp [readAttribute,finalTyped,constructorAttributes,attributePut]
  refine ⟨layout,tree,clock,env,current,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    currentMemory,?_,currentMembers,call,?_⟩
  · simpa only [graphSame] using currentReads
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
    · exact ⟨data.reverse,data.reverseOrder,currentSnapshot.reverseData⟩
    · intro stamp
      simpa [layout,clock,readSubscript,currentSnapshot.reverseData] using reverseRows stamp
    · simpa only [layout,virtualLabel] using rootRead
    · exact nilOnlyRoot
    · exact bindings

theorem sourceRedSeqStateRegistration_mixedCalls_currentOuterMemory {V : Type} [DecidableEq V]
    {origin initialized registered seeded after : OwnedHeap} {caller : SourceRedSeqStateLayout}
    {nodes : List Int} {edges final : List (V × V)} {root : V}
    (live : StorageLive origin) (init : SourceRedSeqStateRun caller 1 origin initialized)
    (registration : SourceCallerInsertionRegisterLoop caller nodes initialized registered)
    (label : Option V → Int) (injective : Function.Injective label)
    (virtualLabel : label none = 0) (rootLabel : label (some root) = 1)
    (covered : ∀ node : V, label (some node) ∈ nodes ∨ label (some node) = 1)
    (scope : ∀ key, key ∈ nodes → ∃ node : V, label (some node) = key)
    (seed : SourceCallerSeedEdges label caller edges registered seeded)
    (calls : SourceRetainedMixedCalls label caller root registrationSourceParent edges seeded final after)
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
      (∀ a b : V, some b ∈ successors (some a) ↔ (a,b) ∈ final) ∧
      sourceDfsOuterCallEnvironment after.heap caller.dfsTuple caller.successors
        (label source) (label target) = some env ∧
      SourceOuterReads layout none source target after.heap env tree clock ∧
      SourceOuterMemory layout none source target successors after env tree clock := by
  obtain ⟨layout,tree,clock,env,successors,labelSame,treeAddress,childAddress,intAddress,revAddress,
    graphAddress,windowAddress,stackAddress,visitedAddress,parentSame,timeSame,lowSame,highSame,
    memory,graphReads,matching,call,reads⟩ :=
    sourceRedSeqStateRegistration_mixedCalls_currentOuterReads live init registration label injective virtualLabel rootLabel
      covered scope seed calls source target window stack visited startupTime windowLow windowHigh
  have shaped : CallerGraphStorage after layout.children.tree layout.children.dictionary layout.intervals
      layout.reverse layout.graph caller.predecessors := by
    simpa only [treeAddress,childAddress,intAddress,revAddress,graphAddress] using memory.storage
  have outer := jointBackendStorage_outerMemory
    (maintainedStorage_currentJoint (callerGraphStorage_successors shaped) rfl graphReads) reads
  exact ⟨layout,tree,clock,env,successors,labelSame,treeAddress,childAddress,intAddress,revAddress,
    graphAddress,windowAddress,stackAddress,visitedAddress,parentSame,timeSame,lowSame,highSame,
    memory,graphReads,matching,call,reads,outer⟩

end LNF.Reducible.DfsD3

module

import LNF.Reducible.SourceRegistrationJungle
public import LNF.Reducible.SourceCallerRejectedOuterReads

public section

/-! Live caller Jungle correspondence, derived from constructor/registration and
actual native rows after actual chronological retained-endpoint rejected calls. Native row addresses
may change. No seeded-graph Configuration validity is asserted. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceRedSeqStateRegistration_rejectedCalls_currentOuterJungle {V : Type u}
    {origin initialized registered seeded after : OwnedHeap} {caller : SourceRedSeqStateLayout}
    {nodes : List Int} {edges : List (V × V)} {root : V}
    (live : StorageLive origin) (init : SourceRedSeqStateRun caller 1 origin initialized)
    (registration : SourceCallerInsertionRegisterLoop caller nodes initialized registered)
    (label : Option V → Int) (injective : Function.Injective label)
    (virtualLabel : label none = 0) (rootLabel : label (some root) = 1)
    (covered : ∀ node : V, label (some node) ∈ nodes ∨ label (some node) = 1)
    (scope : ∀ key, key ∈ nodes → ∃ node : V, label (some node) = key)
    (seed : SourceCallerSeedEdges label caller edges registered seeded)
    (calls : SourceRetainedRejectedCalls label caller root edges seeded after)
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
      SourceOuterMemory layout none source target successors after env tree clock ∧
      ∃ jungle : Jungle V, tree.parent = jungleSourceParent jungle ∧
        clock.pre = jungle.pre ∧ clock.post = jungle.post := by
  obtain ⟨data,vertices,jungle,reverse,payload,invariant,registeredMemory,exactScope,parent,intervalRows,reverseRows,parentRows⟩ :=
    sourceRedSeqStateRegistration_jungle live init registration label injective virtualLabel rootLabel covered scope
  have seededReads := sourceCallerSeedEdges_snapshotReads payload seed
  obtain ⟨graph,oldSuccessors,labelAddress,graphAddress,oldGraphReads,matching,seedMemory,domain⟩ :=
    sourceRedSeqStateRegistration_seedGraphInputReads live init registration label injective covered seed
  have different := Ne.symm (sourceRedSeqStateRun_graphNonalias live init).2.2.2
  have actual : SourceRetainedRejectedCalls graph.label caller root edges seeded after := by
    simpa only [labelAddress] using calls
  obtain ⟨currentMemory,currentDomain,current,currentGraph,currentMatching,currentPayload⟩ :=
    sourceRetainedRejectedCalls_snapshotReads seedMemory different domain graphAddress oldGraphReads seededReads
      (by simpa only [labelAddress] using rootLabel) matching actual
  obtain ⟨layout,tree,clock,env,successors,labelSame,treeAddress,childAddress,intAddress,revAddress,
    graphAddress,windowAddress,stackAddress,visitedAddress,parentSame,timeSame,lowSame,highSame,
    memory,graphReads,matching,call,reads,outer⟩ :=
    sourceRedSeqStateRegistration_rejectedCalls_currentOuterMemory live init registration label injective virtualLabel rootLabel
      covered scope seed calls source target window stack visited startupTime windowLow windowHigh
  have clockRows : ∀ node, data.intervals (label node) =
      some [.integer (clock.pre node),.integer (clock.post node)] := by
    intro node
    have entry : snapshotStoredEntries after.heap caller.intervals (label node) =
        some (.reference (layout.intervalCell node)) := by
      simpa only [readSubscript,intAddress,labelSame,currentPayload.intervalData.typed] using reads.intervalCells node
    obtain ⟨cell,values,reference,typed,dataRead⟩ := currentPayload.intervalData.cells _ _ entry
    have cellEq := Value.reference.inj reference
    rw [← cellEq] at typed
    have valuesEq := Object.array.inj (Option.some.inj (typed.symm.trans (reads.intervalValues node)))
    simpa only [valuesEq] using dataRead
  have clocks : clock.pre = jungle.pre ∧ clock.post = jungle.post := by
    constructor
    · funext node
      have same := Option.some.inj ((clockRows node).symm.trans (intervalRows node))
      exact Int.ofNat.inj (Value.integer.inj (List.cons.inj same).1)
    · funext node
      have same := Option.some.inj ((clockRows node).symm.trans (intervalRows node))
      exact Int.ofNat.inj (Value.integer.inj (List.cons.inj (List.cons.inj same).2).1)
  have parents : tree.parent = jungleSourceParent jungle := by
    rw [parentSame]
    funext node
    cases node <;> simp [registrationSourceParent,jungleSourceParent,parent]
  exact ⟨layout,tree,clock,env,successors,labelSame,treeAddress,childAddress,intAddress,revAddress,
    graphAddress,windowAddress,stackAddress,visitedAddress,parentSame,timeSame,lowSame,highSame,
    memory,graphReads,matching,call,reads,outer,jungle,parents,clocks⟩

end LNF.Reducible.DfsD3

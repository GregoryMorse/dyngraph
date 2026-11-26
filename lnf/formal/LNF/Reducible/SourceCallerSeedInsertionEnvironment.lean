module

import LNF.Reducible.SourceCallerSeedNonAdoptingFields
public import LNF.Reducible.SourceCallerSeedRemovalEnvironment
import LNF.Reducible.SourceCallerEdgeOuterMemory

public section

/-! Actual paired-add, snapshot and literal insertion chronology on the same
live caller tuple. The native non-adoption guard derives all-field preservation. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceRedSeqStateRegistration_seedInsertion_callerEnvironment {V : Type u} [DecidableEq V]
    {origin initialized registered after : OwnedHeap} {caller : SourceRedSeqStateLayout}
    {nodes : List Int} {edges : List (V × V)} {root : V}
    (live : StorageLive origin) (init : SourceRedSeqStateRun caller 1 origin initialized)
    (registration : SourceCallerInsertionRegisterLoop caller nodes initialized registered)
    (label : Option V → Int) (injective : Function.Injective label)
    (virtualLabel : label none = 0) (rootLabel : label (some root) = 1)
    (covered : ∀ node : V, label (some node) ∈ nodes ∨ label (some node) = 1)
    (scope : ∀ key, key ∈ nodes → ∃ node : V, label (some node) = key)
    (seed : SourceCallerSeedEdges label caller edges registered after)
    (source target : V) (window stack visited startupTime windowLow windowHigh : Nat) :
    ∃ layout : SourceLoopLayout (Option V), ∃ tree : HybridTree (Option V),
    ∃ clock : HybridClock (Option V), ∃ env, ∃ jungle : Jungle V,
      layout.children.label = label ∧ layout.children.tree = caller.dfs.tree ∧
      layout.children.dictionary = caller.dfs.successors ∧
      layout.intervals = caller.intervals ∧ layout.reverse = caller.reverse ∧
      layout.graph = caller.successors ∧
      tree.parent = jungleSourceParent jungle ∧ clock.pre = jungle.pre ∧ clock.post = jungle.post ∧
      ∀ inserted, SourceCallerEdgeRun .add caller.successors caller.predecessors
          (label (some source)) (label (some target)) after inserted →
        ∃ current,
          SourceJointCallerMemory inserted caller ∧
          sourceDfsOuterCallEnvironment inserted.heap caller.dfsTuple caller.successors
            (label (some source)) (label (some target)) = some env ∧
          SourceOuterMemory layout none (some source) (some target) current inserted env tree clock ∧
          (∀ a b : V, some b ∈ current (some a) ↔
            (a = source ∧ b = target) ∨ (a,b) ∈ edges) ∧
          ∀ snapshot tuple captured,
            SourceDfsSnapshotRun caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse
              inserted snapshot tuple captured →
            SourceJointCallerMemory captured caller ∧
            sourceDfsOuterCallEnvironment captured.heap caller.dfsTuple caller.successors
              (label (some source)) (label (some target)) = some env ∧
            SourceOuterMemory layout none (some source) (some target) current captured env tree clock ∧
            ∀ produced : SourceTreeEnvironment (Option V),
              SourceInsertionLiteralRun layout none (some source) (some target) captured env tree produced →
              sourceTreeParentRead produced.storage.heap (.reference caller.dfs.tree)
                (.integer (label (some target))) ≠ some (.integer (label (some source))) →
              ExistingObjectFrame inserted.heap produced.storage.heap ∧
              (∀ name ∈ treeFields, readAttribute produced.storage.heap (.reference caller.dfs.tree) name =
                readAttribute inserted.heap (.reference caller.dfs.tree) name) ∧
              (∀ address object, inserted.heap address = some object → ∀ key,
                readSubscript produced.storage.heap (.reference address) key =
                  readSubscript inserted.heap (.reference address) key) := by
  obtain ⟨layout,tree,clock,env,successors,labelSame,treeAddress,childAddress,intAddress,revAddress,
    graphAddress,windowAddress,stackAddress,visitedAddress,parentSame,timeSame,lowSame,highSame,
    memory,graphReads,matching,call,reads,outer,jungle,parents,pre,post⟩ :=
    sourceRedSeqStateRegistration_seedOuterJungle live init registration label injective virtualLabel rootLabel
      covered scope seed (some source) (some target) window stack visited startupTime windowLow windowHigh
  obtain ⟨graph,seedGraph,graphLabel,graphDictionary,seedReads,seedMatching,seedMemory,domain⟩ :=
    sourceRedSeqStateRegistration_seedGraphInputReads live init registration label injective covered seed
  refine ⟨layout,tree,clock,env,jungle,labelSame,treeAddress,childAddress,intAddress,revAddress,
    graphAddress,parents,pre,post,?_⟩
  intro inserted insert
  have actual : SourceCallerEdgeRun .add caller.successors caller.predecessors
      (layout.children.label (some source)) (layout.children.label (some target)) after inserted := by
    simpa only [labelSame] using insert
  obtain ⟨current,currentOuter,currentStorage,currentMembers⟩ :=
    sourceCallerEdgeRun_outerMemory memory domain treeAddress.symm childAddress.symm intAddress.symm
      revAddress.symm graphAddress.symm outer actual
  have currentCall := sourceCallerEdgeRun_outerCallEnvironment memory call insert
  refine ⟨current,currentCall.1,currentCall.2,currentOuter,?_,?_⟩
  · intro a b
    simpa [matching] using currentMembers a b
  · intro snapshot tuple captured save
    have actualSave : SourceDfsSnapshotRun layout.children.tree layout.children.dictionary
        layout.intervals layout.reverse inserted snapshot tuple captured := by
      simpa only [treeAddress,childAddress,intAddress,revAddress] using save
    have capturedMemory := sourceJointCallerMemory_snapshot currentCall.1 save
    have capturedCall : sourceDfsOuterCallEnvironment captured.heap caller.dfsTuple caller.successors
        (label (some source)) (label (some target)) = some env := by
      have previous := currentCall.2
      simp only [sourceDfsOuterCallEnvironment,sourceCallerDfsTupleMemory_operands currentCall.1.dfsTuple] at previous
      simpa only [sourceDfsOuterCallEnvironment,sourceCallerDfsTupleMemory_operands capturedMemory.dfsTuple] using previous
    have capturedOuter := sourceDfsSnapshot_outerMemory (callerGraphStorage_successors currentStorage) currentOuter actualSave
    refine ⟨capturedMemory,capturedCall,capturedOuter,?_⟩
    intro produced run nonAdoption
    have native : sourceTreeParentRead produced.storage.heap (.reference layout.children.tree)
        (.integer (layout.children.label (some target))) ≠
        some (.integer (layout.children.label (some source))) := by
      simpa only [treeAddress,labelSame] using nonAdoption
    have literal := sourceInsertionLiteral_nonAdopting_allFields capturedOuter parents pre post run native
    have frame := existingObjects_trans (sourceDfsSnapshot_existingFrame save) literal.1
    obtain ⟨object,typed⟩ := currentCall.1.storage.core.live caller.dfs.tree .treeAttributes currentCall.1.storage.core.fields.owned
    exact ⟨frame,fun name member => existingObjects_attribute frame typed name,
      fun address object typed key => existingObjects_subscript frame typed key⟩

end LNF.Reducible.DfsD3

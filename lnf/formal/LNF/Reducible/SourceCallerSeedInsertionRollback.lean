module

public import LNF.Reducible.SourceCallerSeedInsertionEnvironment
import LNF.Reducible.SourceCallerRollbackRowDomains
import LNF.Reducible.SourceInsertionCallerGraphRecovery

public section

/-! Constructed native six-field rejection rollback, before endpoint cleanup.
Graph cancellation derives native absence from the original semantic edge set. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceCallerGraphInputReads_absentEdge {V : Type u}
    {state : OwnedHeap} {caller : SourceRedSeqStateLayout}
    {graph : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)} {source target : V}
    (memory : SourceJointCallerMemory state caller) (domain : SourceCallerGraphDomain state caller)
    (address : graph.dictionary = caller.successors)
    (reads : GraphInputReads state.heap graph none successors)
    (absent : some target ∉ successors (some source)) :
    ∃ successor predecessor,
      readSubscript state.heap (.reference caller.successors) (.integer (graph.label (some source))) = some (.reference successor) ∧
      readSubscript state.heap (.reference caller.predecessors) (.integer (graph.label (some target))) = some (.reference predecessor) ∧
      nativeIntSetContains state.heap (.reference successor) (graph.label (some target)) = some false ∧
      nativeIntSetContains state.heap (.reference predecessor) (graph.label (some source)) = some false := by
  have sourceRead : readSubscript state.heap (.reference caller.successors) (.integer (graph.label (some source))) =
      some (.reference (graph.cell (some source))) := by
    simpa only [address] using reads.cellRead (some source) (by simp)
  have targetRead : readSubscript state.heap (.reference caller.successors) (.integer (graph.label (some target))) =
      some (.reference (graph.cell (some target))) := by
    simpa only [address] using reads.cellRead (some target) (by simp)
  have present := (domain.paired (graph.label (some target))).symm.trans
    (sourceGraphKeyContains_reference memory.storage.successors.typed targetRead)
  obtain ⟨predecessor,predRead⟩ := graphCellRegistry_keyReference memory.storage.predecessors present
  have encodedAbsent : .integer (graph.label (some target)) ∉ encodeNodes graph.label (successors (some source)) := by
    intro member
    exact absent ((encodeNodes_member graph.label graph.injective (some target) (successors (some source))).mp member)
  have succAbsent : nativeIntSetContains state.heap (.reference (graph.cell (some source))) (graph.label (some target)) = some false := by
    simp [nativeIntSetContains,reads.sets (some source) (by simp),encodedAbsent]
  have predNonmember : ¬ nativeSetMembers state.heap predecessor (graph.label (some source)) := by
    intro member
    have reciprocal := (domain.reciprocal sourceRead predRead).mpr member
    simp [nativeSetMembers,succAbsent] at reciprocal
  obtain ⟨values,owned,typed⟩ := graphCellRegistry_referenceData memory.storage.predecessors predRead
  have predAbsent : nativeIntSetContains state.heap (.reference predecessor) (graph.label (some source)) = some false := by
    have missing : .integer (graph.label (some source)) ∉ values := by
      intro member
      apply predNonmember
      simp [nativeSetMembers,nativeIntSetContains,typed,member]
    simp [nativeIntSetContains,typed,missing]
  exact ⟨graph.cell (some source),predecessor,sourceRead,predRead,succAbsent,predAbsent⟩

theorem sourceRedSeqStateRegistration_seedInsertion_rollbackData {V : Type u} [DecidableEq V]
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
    ∃ data vertices,
      DfsRegistrationSnapshotInvariant data vertices ∧
      (∀ key, key ∈ vertices ↔ ∃ node : V, label (some node) = key) ∧
      DfsSnapshotReads after.heap caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse data ∧
      ∀ inserted capture withdrawn,
        SourceCallerEdgeRun .add caller.successors caller.predecessors
          (label (some source)) (label (some target)) after inserted →
        SourceRedSeqInsertionRollbackRun caller capture (label (some source)) (label (some target)) data inserted withdrawn →
        SourceJointCallerMemory withdrawn caller ∧
        DfsSnapshotReads withdrawn.heap caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse data ∧
        withdrawn.heap caller.dfs.tree = after.heap caller.dfs.tree ∧
        SourceLnfStateFrame after withdrawn caller.lnf ∧
        withdrawn.heap caller.successors = after.heap caller.successors ∧
        withdrawn.heap caller.predecessors = after.heap caller.predecessors ∧
        ((source,target) ∉ edges → ∀ address, after.owners address = some graphSuccessorRole →
          nativeSetMembers withdrawn.heap address = nativeSetMembers after.heap address) ∧
        (∀ key : Int,
          (readSubscript withdrawn.heap (.reference caller.dfs.successors) (.integer key) ≠ none ↔ key = 0 ∨ key ∈ vertices) ∧
          (readSubscript withdrawn.heap (.reference caller.intervals) (.integer key) ≠ none ↔ key = 0 ∨ key ∈ vertices)) ∧
        (∀ key : Int, key = 0 ∨ key ∈ vertices →
          (∃ cell values, readSubscript withdrawn.heap (.reference caller.dfs.successors) (.integer key) = some (.reference cell) ∧
            withdrawn.heap cell = some (.array values) ∧ data.children key = some values) ∧
          (∃ cell values, readSubscript withdrawn.heap (.reference caller.intervals) (.integer key) = some (.reference cell) ∧
            withdrawn.heap cell = some (.array values) ∧ data.intervals key = some values)) := by
  obtain ⟨graph,successors,data,vertices,childCell,intervalCell,graphLabel,graphAddress,graphReads,
    matching,memory,domain,reads,invariant,exactScope,rows⟩ :=
    sourceRedSeqStateRegistration_seedSnapshotGraphInputReads live init registration label injective
      virtualLabel rootLabel covered scope seed
  refine ⟨data,vertices,invariant,exactScope,reads,?_⟩
  intro inserted capture withdrawn insert rollback
  have insertedMemory := sourceJointCallerMemory_edge memory insert
  have insertedReads := sourceCallerEdgeRun_dfsReads reads insert
  have result := sourceRedSeqInsertionRollbackRun_beforeEdgeData memory reads insert rollback
  have domains := sourceRedSeqInsertionRollbackRun_rowDomains insertedMemory rollback
  have refs := sourceRedSeqInsertionRollbackRun_rowReferences insertedMemory rollback
  have childDomain : ∀ key, readSubscript inserted.heap (.reference caller.dfs.successors) (.integer key) ≠ none ↔ key = 0 ∨ key ∈ vertices := by
    intro key
    have domainEq : readSubscript inserted.heap (.reference caller.dfs.successors) (.integer key) ≠ none ↔ data.children key ≠ none := by
      simpa only [readSubscript,insertedReads.childrenData.typed] using not_congr (insertedReads.childrenData.absent key)
    exact domainEq.trans (invariant.childDomain key)
  have intervalDomain : ∀ key, readSubscript inserted.heap (.reference caller.intervals) (.integer key) ≠ none ↔ key = 0 ∨ key ∈ vertices := by
    intro key
    have domainEq : readSubscript inserted.heap (.reference caller.intervals) (.integer key) ≠ none ↔ data.intervals key ≠ none := by
      simpa only [readSubscript,insertedReads.intervalData.typed] using not_congr (insertedReads.intervalData.absent key)
    exact domainEq.trans (invariant.intervalDomain key)
  refine ⟨result.1,result.2.1,result.2.2.1,result.2.2.2.1,result.2.2.2.2.1,result.2.2.2.2.2,?_,?_,?_⟩
  · intro absent
    have missing : some target ∉ successors (some source) := by
      intro member; exact absent ((matching source target).mp member)
    obtain ⟨successor,predecessor,succRead,predRead,succAbsent,predAbsent⟩ :=
      sourceCallerGraphInputReads_absentEdge memory domain graphAddress graphReads missing
    have succRead' : readSubscript after.heap (.reference caller.successors) (.integer (label (some source))) = some (.reference successor) := by
      simpa only [graphLabel] using succRead
    have predRead' : readSubscript after.heap (.reference caller.predecessors) (.integer (label (some target))) = some (.reference predecessor) := by
      simpa only [graphLabel] using predRead
    have succAbsent' : nativeIntSetContains after.heap (.reference successor) (label (some target)) = some false := by
      simpa only [graphLabel] using succAbsent
    have predAbsent' : nativeIntSetContains after.heap (.reference predecessor) (label (some source)) = some false := by
      simpa only [graphLabel] using predAbsent
    exact sourceRedSeqInsertionRollbackRun_graphMembership memory succRead' predRead' succAbsent' predAbsent' insert rollback
  · intro key
    exact ⟨(domains key).1.trans (childDomain key),(domains key).2.trans (intervalDomain key)⟩
  · intro key member
    exact ⟨(refs key).1 ((childDomain key).mpr member),(refs key).2 ((intervalDomain key).mpr member)⟩

end LNF.Reducible.DfsD3

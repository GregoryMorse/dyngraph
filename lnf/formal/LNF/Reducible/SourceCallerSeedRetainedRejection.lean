module

public import LNF.Reducible.SourceCallerSeedInsertionRollback
import LNF.Reducible.SourceCallerRetainedRejection
import LNF.Reducible.SourceCallerRetainedNonTreeFields

public section

/-! Actual full returned-false caller, including endpoint registration/cleanup,
with native payload equality and constructed exact row domains. BEFORE semantic
incidence retains fixed vertices; no desired AFTER read or frame is a premise. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceRedSeqStateRegistration_rejectedInsertion_retainedCleanup_snapshotReads {V : Type u}
    {origin initialized registered after : OwnedHeap} {caller : SourceRedSeqStateLayout}
    {nodes : List Int} {edges : List (V × V)} {root : V}
    (live : StorageLive origin) (init : SourceRedSeqStateRun caller 1 origin initialized)
    (registration : SourceCallerInsertionRegisterLoop caller nodes initialized registered)
    (label : Option V → Int) (injective : Function.Injective label)
    (virtualLabel : label none = 0) (rootLabel : label (some root) = 1)
    (covered : ∀ node : V, label (some node) ∈ nodes ∨ label (some node) = 1)
    (scope : ∀ key, key ∈ nodes → ∃ node : V, label (some node) = key)
    (seed : SourceCallerSeedEdges label caller edges registered after)
    (source target : V)
    (absent : (source,target) ∉ edges)
    (retained : ∀ node ∈ [source,target], node = root ∨ ∃ a b : V,
      (a = node ∨ b = node) ∧ (a,b) ∈ edges) :
    ∃ original vertices,
      DfsRegistrationSnapshotInvariant original vertices ∧
      (∀ key, key ∈ vertices ↔ ∃ node : V, label (some node) = key) ∧
      DfsSnapshotReads after.heap caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse original ∧
      ∀ capture produced,
        SourceRedSeqInsertionRun caller capture (label (some source)) (label (some target))
          after produced (.returned false) →
        ∃ saved,
          SourceJointCallerMemory produced caller ∧
          DfsSnapshotReads after.heap caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse saved ∧
          DfsSnapshotReads produced.heap caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse saved ∧
          saved.children = original.children ∧ saved.intervals = original.intervals ∧
          produced.heap caller.dfs.tree = after.heap caller.dfs.tree ∧
          SourceLnfStateFrame after produced caller.lnf ∧
          produced.heap caller.successors = after.heap caller.successors ∧
          produced.heap caller.predecessors = after.heap caller.predecessors ∧
          (∀ address, after.owners address = some graphSuccessorRole →
            nativeSetMembers produced.heap address = nativeSetMembers after.heap address) ∧
          (∀ key : Int,
            (readSubscript produced.heap (.reference caller.dfs.successors) (.integer key) ≠ none ↔ key = 0 ∨ key ∈ vertices) ∧
            (readSubscript produced.heap (.reference caller.intervals) (.integer key) ≠ none ↔ key = 0 ∨ key ∈ vertices)) ∧
          (∀ key : Int, key = 0 ∨ key ∈ vertices →
            (∃ cell values, readSubscript produced.heap (.reference caller.dfs.successors) (.integer key) = some (.reference cell) ∧
              produced.heap cell = some (.array values) ∧ original.children key = some values) ∧
            (∃ cell values, readSubscript produced.heap (.reference caller.intervals) (.integer key) = some (.reference cell) ∧
              produced.heap cell = some (.array values) ∧ original.intervals key = some values)) := by
  obtain ⟨graph,successors,original,vertices,childCell,intervalCell,graphLabel,graphAddress,graphReads,
    matching,memory,domain,reads,invariant,exactScope,rows⟩ :=
    sourceRedSeqStateRegistration_seedSnapshotGraphInputReads live init registration label injective
      virtualLabel rootLabel covered scope seed
  have missing : some target ∉ successors (some source) := by
    intro member; exact absent ((matching source target).mp member)
  obtain ⟨successor,predecessor,succRead,predRead,succAbsent,predAbsent⟩ :=
    sourceCallerGraphInputReads_absentEdge memory domain graphAddress graphReads missing
  have incidence : SurvivingSemanticIncidence successors root source target := by
    intro node member
    rcases retained node member with atRoot | ⟨a,b,incident,edge⟩
    · exact Or.inl atRoot
    · have survives : a ≠ source ∨ b ≠ target := by
        by_cases first : a = source
        · exact Or.inr (by intro second; subst a; subst b; exact absent edge)
        · exact Or.inl first
      exact Or.inr ⟨a,b,incident,survives,(matching a b).mpr edge⟩
  have nativeIncidence := sourceCallerGraphInputReads_survivingIncidence memory domain graphAddress graphReads incidence
  have currentRetained : ∀ node ∈ [label (some source),label (some target)], node = 1 ∨ ∃ dictionary cell neighbor,
      (dictionary = caller.successors ∨ dictionary = caller.predecessors) ∧
      readSubscript after.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
      nativeSetMembers after.heap cell neighbor := by
    intro node member
    have member' : node ∈ [graph.label (some source),graph.label (some target)] := by simpa only [graphLabel] using member
    rcases nativeIncidence node member' with atRoot | ⟨dictionary,cell,neighbor,selected,read,incident⟩
    · exact Or.inl (by simpa only [graphLabel,rootLabel] using atRoot)
    · exact Or.inr ⟨dictionary,cell,neighbor,selected.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1),read,incident⟩
  have present : ∀ node ∈ [label (some source),label (some target)],
      sourceGraphKeyContains after.heap caller.successors node = some true := by
    intro node member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · have read := graphReads.cellRead (some source) (by simp)
      have read' : readSubscript after.heap (.reference caller.successors) (.integer (label (some source))) = some (.reference (graph.cell (some source))) := by simpa only [graphAddress,graphLabel] using read
      exact sourceGraphKeyContains_reference memory.storage.successors.typed read'
    · have read := graphReads.cellRead (some target) (by simp)
      have read' : readSubscript after.heap (.reference caller.successors) (.integer (label (some target))) = some (.reference (graph.cell (some target))) := by simpa only [graphAddress,graphLabel] using read
      exact sourceGraphKeyContains_reference memory.storage.successors.typed read'
  refine ⟨original,vertices,invariant,exactScope,reads,?_⟩
  intro capture produced run
  have sr : readSubscript after.heap (.reference caller.successors) (.integer (label (some source))) = some (.reference successor) := by simpa only [graphLabel] using succRead
  have pr : readSubscript after.heap (.reference caller.predecessors) (.integer (label (some target))) = some (.reference predecessor) := by simpa only [graphLabel] using predRead
  have sa : nativeIntSetContains after.heap (.reference successor) (label (some target)) = some false := by simpa only [graphLabel] using succAbsent
  have pa : nativeIntSetContains after.heap (.reference predecessor) (label (some source)) = some false := by simpa only [graphLabel] using predAbsent
  obtain ⟨saved,currentMemory,beforeReads,afterReads,treeSame,lnfFrame,succSame,predSame,members⟩ :=
    sourceRedSeqInsertionRun_retainedRejectedOriginalData memory present currentRetained sr pr sa pa run rfl
  have childSame := snapshotDictionaryLists_data_unique beforeReads.childrenData reads.childrenData
  have intervalSame := snapshotDictionaryLists_data_unique beforeReads.intervalData reads.intervalData
  refine ⟨saved,currentMemory,beforeReads,afterReads,childSame,intervalSame,treeSame,lnfFrame,succSame,predSame,members,?_,?_⟩
  · intro key
    have childDomain : readSubscript produced.heap (.reference caller.dfs.successors) (.integer key) ≠ none ↔ saved.children key ≠ none := by
      simpa only [readSubscript,afterReads.childrenData.typed] using not_congr (afterReads.childrenData.absent key)
    have intervalDomain : readSubscript produced.heap (.reference caller.intervals) (.integer key) ≠ none ↔ saved.intervals key ≠ none := by
      simpa only [readSubscript,afterReads.intervalData.typed] using not_congr (afterReads.intervalData.absent key)
    exact ⟨childDomain.trans (by simpa only [childSame] using invariant.childDomain key),
      intervalDomain.trans (by simpa only [intervalSame] using invariant.intervalDomain key)⟩
  · intro key member
    have childPresent := (invariant.childDomain key).mpr member
    have intervalPresent := (invariant.intervalDomain key).mpr member
    cases childRow : original.children key with
    | none => exact False.elim (childPresent childRow)
    | some values =>
      cases intervalRow : original.intervals key with
      | none => exact False.elim (intervalPresent intervalRow)
      | some intervals =>
        have childRow' : saved.children key = some values := by simpa only [childSame] using childRow
        have intervalRow' : saved.intervals key = some intervals := by simpa only [intervalSame] using intervalRow
        obtain ⟨cell,reference,typed⟩ := snapshotDictionaryLists_dataRead afterReads.childrenData childRow'
        obtain ⟨other,otherReference,otherTyped⟩ := snapshotDictionaryLists_dataRead afterReads.intervalData intervalRow'
        exact ⟨⟨cell,values,reference,typed,rfl⟩,⟨other,intervals,otherReference,otherTyped,rfl⟩⟩

end LNF.Reducible.DfsD3

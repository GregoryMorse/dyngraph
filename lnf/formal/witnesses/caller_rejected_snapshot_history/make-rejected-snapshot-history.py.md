import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
old=(f/'SourceCallerRejectedGraphHistory.lean').read_text()
a=old.index('theorem sourceCallerGraphInputReads_retainedRejected');b=old.index('\ninductive SourceRetainedRejectedCalls',a)
step=old[a:b]
step=step.replace('sourceCallerGraphInputReads_retainedRejected','sourceCallerGraphInputReads_retainedRejected_snapshotReads')
step=step.replace('    {root source target : V}', '    {data : DfsSnapshotPayload}\n    {root source target : V}')
step=step.replace('    (rootLabel :', '    (snapshotReads : DfsSnapshotReads before.heap caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse data)\n    (rootLabel :')
step=step.replace('(∀ a b : V, some b ∈ current (some a) ↔ some b ∈ successors (some a)) := by', '(∀ a b : V, some b ∈ current (some a) ↔ some b ∈ successors (some a)) ∧\n      DfsSnapshotReads after.heap caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse data := by')
step=step.replace('members,data,beforeReads,afterReads','members,saved,beforeReads,afterReads')
step=step.replace('  exact ⟨result.1,result.2.1,current,currentReads,fun a b => members (some a) (by simp) (some b)⟩', '''  have same := dfsSnapshotReads_payload_unique beforeReads snapshotReads
  have recovered : DfsSnapshotReads after.heap caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse data := by
    simpa only [same] using afterReads
  exact ⟨result.1,result.2.1,current,currentReads,(fun a b => members (some a) (by simp) (some b)),recovered⟩''')
a=old.index('theorem sourceRetainedRejectedCalls_semanticGraphInputReads');b=old.index('\ntheorem sourceRedSeqStateRegistration_rejectedCalls',a)
history=old[a:b].replace('sourceRetainedRejectedCalls_semanticGraphInputReads','sourceRetainedRejectedCalls_snapshotReads')
history=history.replace('    {root : V}', '    {data : DfsSnapshotPayload}\n    {root : V}')
history=history.replace('    (rootLabel :', '    (snapshotReads : DfsSnapshotReads before.heap caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse data)\n    (rootLabel :')
history=history.replace('(∀ a b : V, some b ∈ current (some a) ↔ (a,b) ∈ edges) := by', '(∀ a b : V, some b ∈ current (some a) ↔ (a,b) ∈ edges) ∧\n      DfsSnapshotReads after.heap caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse data := by')
history=history.replace('⟨memory,domain,successors,reads,matching⟩','⟨memory,domain,successors,reads,matching,snapshotReads⟩')
history=history.replace('current,currentReads,members⟩','current,currentReads,members,currentSnapshot⟩')
history=history.replace('sourceCallerGraphInputReads_retainedRejected memory different domain address reads rootLabel', 'sourceCallerGraphInputReads_retainedRejected_snapshotReads memory different domain address reads snapshotReads rootLabel')
history=history.replace('exact ih currentMemory currentDomain currentReads (fun a b => (members a b).trans (matching a b))', 'exact ih currentMemory currentDomain currentReads currentSnapshot (fun a b => (members a b).trans (matching a b))')
ctor='''theorem sourceRedSeqStateRegistration_rejectedCalls_snapshot_rowDomains {V : Type u}
    {origin initialized registered seeded after : OwnedHeap} {caller : SourceRedSeqStateLayout}
    {nodes : List Int} {edges : List (V × V)} {root : V}
    (live : StorageLive origin) (init : SourceRedSeqStateRun caller 1 origin initialized)
    (registration : SourceCallerInsertionRegisterLoop caller nodes initialized registered)
    (label : Option V → Int) (injective : Function.Injective label)
    (virtualLabel : label none = 0) (rootLabel : label (some root) = 1)
    (covered : ∀ node : V, label (some node) ∈ nodes ∨ label (some node) = 1)
    (scope : ∀ key, key ∈ nodes → ∃ node : V, label (some node) = key)
    (seed : SourceCallerSeedEdges label caller edges registered seeded)
    (calls : SourceRetainedRejectedCalls label caller root edges seeded after) :
    ∃ graph : GraphSourceLayout (Option V), ∃ current data vertices,
      graph.label = label ∧ graph.dictionary = caller.successors ∧
      DfsRegistrationSnapshotInvariant data vertices ∧
      (∀ key, key ∈ vertices ↔ ∃ node : V, label (some node) = key) ∧
      SourceJointCallerMemory after caller ∧ SourceCallerGraphDomain after caller ∧
      GraphInputReads after.heap graph none current ∧
      (∀ a b : V, some b ∈ current (some a) ↔ (a,b) ∈ edges) ∧
      DfsSnapshotReads seeded.heap caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse data ∧
      DfsSnapshotReads after.heap caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse data ∧
      (∀ key : Int,
        (readSubscript after.heap (.reference caller.dfs.successors) (.integer key) ≠ none ↔ key = 0 ∨ key ∈ vertices) ∧
        (readSubscript after.heap (.reference caller.intervals) (.integer key) ≠ none ↔ key = 0 ∨ key ∈ vertices)) ∧
      (∀ key : Int, key = 0 ∨ key ∈ vertices →
        (∃ cell values, readSubscript after.heap (.reference caller.dfs.successors) (.integer key) = some (.reference cell) ∧
          after.heap cell = some (.array values) ∧ data.children key = some values) ∧
        (∃ cell values, readSubscript after.heap (.reference caller.intervals) (.integer key) = some (.reference cell) ∧
          after.heap cell = some (.array values) ∧ data.intervals key = some values)) := by
  obtain ⟨graph,successors,data,vertices,childCell,intervalCell,labelSame,address,reads,matching,
    memory,domain,snapshotReads,invariant,exactScope,rows⟩ :=
    sourceRedSeqStateRegistration_seedSnapshotGraphInputReads live init registration label injective
      virtualLabel rootLabel covered scope seed
  have different := Ne.symm (sourceRedSeqStateRun_graphNonalias live init).2.2.2
  have actual : SourceRetainedRejectedCalls graph.label caller root edges seeded after := by
    simpa only [labelSame] using calls
  obtain ⟨currentMemory,currentDomain,current,currentReads,members,currentSnapshot⟩ :=
    sourceRetainedRejectedCalls_snapshotReads memory different domain address reads snapshotReads
      (by simpa only [labelSame] using rootLabel) matching actual
  refine ⟨graph,current,data,vertices,labelSame,address,invariant,exactScope,currentMemory,currentDomain,
    currentReads,members,snapshotReads,currentSnapshot,?_,?_⟩
  · intro key
    have childDomain : readSubscript after.heap (.reference caller.dfs.successors) (.integer key) ≠ none ↔ data.children key ≠ none := by
      simpa only [readSubscript,currentSnapshot.childrenData.typed] using not_congr (currentSnapshot.childrenData.absent key)
    have intervalDomain : readSubscript after.heap (.reference caller.intervals) (.integer key) ≠ none ↔ data.intervals key ≠ none := by
      simpa only [readSubscript,currentSnapshot.intervalData.typed] using not_congr (currentSnapshot.intervalData.absent key)
    exact ⟨childDomain.trans (invariant.childDomain key),intervalDomain.trans (invariant.intervalDomain key)⟩
  · intro key member
    have childPresent := (invariant.childDomain key).mpr member
    have intervalPresent := (invariant.intervalDomain key).mpr member
    cases childRow : data.children key with
    | none => exact False.elim (childPresent childRow)
    | some values =>
      cases intervalRow : data.intervals key with
      | none => exact False.elim (intervalPresent intervalRow)
      | some intervals =>
        obtain ⟨cell,reference,typed⟩ := snapshotDictionaryLists_dataRead currentSnapshot.childrenData childRow
        obtain ⟨other,otherReference,otherTyped⟩ := snapshotDictionaryLists_dataRead currentSnapshot.intervalData intervalRow
        exact ⟨⟨cell,values,reference,typed,rfl⟩,⟨other,intervals,otherReference,otherTyped,rfl⟩⟩
'''
text='''import LNF.Reducible.SourceDfsSnapshotUnique
import LNF.Reducible.SourceCallerRejectedGraphHistory

/-! The identical native constructor payload survives actual chronological
rejected calls, including all row contents/orders, optional level and reverse. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

'''+step+'\n'+history+'\n'+ctor+'\nend LNF.Reducible.DfsD3\n'
(f/'SourceCallerRejectedSnapshotHistory.lean').write_text(text)

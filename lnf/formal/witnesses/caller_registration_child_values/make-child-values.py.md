import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('lnf/formal/LNF/Reducible')
s=(p/'SourceCallerRegistrationParentRoot.lean').read_text()
s=s[s.index('theorem sourceCallerInitDfsRootRun_parentRootShape'):s.index('end LNF.Reducible.DfsD3')]
for old,new in [('sourceCallerInitDfsRootRun_parentRootShape','sourceCallerInitDfsRootRun_childValues'),('sourceCallerInsertionRegisterRun_parentRootShape','sourceCallerInsertionRegisterRun_childValues'),('sourceCallerInsertionRegisterLoop_parentRootShape','sourceCallerInsertionRegisterLoop_childValues'),('sourceRedSeqStateRun_parentRootShape','sourceRedSeqStateRun_childValues'),('sourceRedSeqStateRegistration_parentRootReads','sourceRedSeqStateRegistration_childValues'),('sourceCallerAddNodeDfs_registrationParentRootShape','sourceCallerAddNodeDfs_registrationChildValues')]:s=s.replace(old,new)
s=s.replace('SnapshotParentRootShape data := by','SnapshotParentRootShape data ∧ SnapshotChildValues data [root] := by',1)
# Constructor root and final constructor use different vertex binders.
s=s.replace('SnapshotParentRootShape updated := by','SnapshotParentRootShape updated ∧ SnapshotChildValues updated (node :: vertices) := by',1)
s=s.replace('SnapshotParentRootShape updated := by','SnapshotParentRootShape updated ∧ SnapshotChildValues updated final := by',1)
s=s.replace('SnapshotParentRootShape data := by','SnapshotParentRootShape data ∧ SnapshotChildValues data [root] := by',1)
s=s.replace('SnapshotParentRootShape data := by','SnapshotParentRootShape data ∧ SnapshotChildValues data vertices := by',1)
s=s.replace('    (shape : SnapshotParentRootShape data)','    (shape : SnapshotParentRootShape data)\n    (values : SnapshotChildValues data vertices)')
s=s.replace('initialDfsSnapshot_parentRootShape nonzero','initialDfsSnapshot_parentRootShape initialDfsSnapshot_childValues nonzero')
s=s.replace('nextConsistent, nextUnique, nextShape⟩','nextConsistent, nextUnique, nextShape, nextValues⟩')
s=s.replace('lastConsistent, lastUnique, lastShape⟩','lastConsistent, lastUnique, lastShape, lastValues⟩')
s=s.replace('consistent, unique, shape⟩','consistent, unique, shape, values⟩')
s=s.replace('nextConsistent,nextUnique,nextShape⟩','nextConsistent,nextUnique,nextShape,nextValues⟩')
s=s.replace('consistent,unique,shape⟩','consistent,unique,shape,values⟩')
s=s.replace('invariant consistent unique shape nonzero','invariant consistent unique shape values nonzero')
s=s.replace('invariant consistent unique shape coverage','invariant consistent unique shape values coverage')
s=s.replace('invariant consistent unique shape nodeNonzero','invariant consistent unique shape values nodeNonzero')
s=s.replace('nextInvariant nextConsistent nextUnique nextShape nextCoverage','nextInvariant nextConsistent nextUnique nextShape nextValues nextCoverage')
header='''import LNF.Reducible.SourceCallerSeedParentRootReads

/-! Actual registration produces only integer labels of registered real vertices
in native child rows. Ordered decoding is a separate immediate composition. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

def SnapshotChildValues (data : DfsSnapshotPayload) (vertices : List Int) : Prop :=
  ∀ source row, data.children source = some row →
    ∀ value, value ∈ row → ∃ target, target ∈ vertices ∧ value = .integer target

theorem snapshotDictionaryLists_data_unique {heap : Heap} {address : Nat}
    {first second : Int → Option (List Value)} {firstOrder secondOrder : List Int}
    (left : SnapshotDictionaryLists heap address first firstOrder)
    (right : SnapshotDictionaryLists heap address second secondOrder) : first = second := by
  funext key
  cases read : snapshotStoredEntries heap address key with
  | none => exact ((left.absent key).mp read).trans ((right.absent key).mp read).symm
  | some value =>
    obtain ⟨cell,values,reference,typed,row⟩ := left.cells key value read
    obtain ⟨other,otherValues,otherReference,otherTyped,otherRow⟩ := right.cells key value read
    have same : cell = other := Value.reference.inj (reference.symm.trans otherReference)
    subst other
    have equal := Option.some.inj (typed.symm.trans otherTyped)
    cases equal
    exact row.trans otherRow.symm

theorem initialDfsSnapshot_childValues : SnapshotChildValues initialDfsSnapshotPayload [] := by
  intro source row read value member
  by_cases zero : source = 0
  · have empty : row = [] := by simpa [initialDfsSnapshotPayload,zero] using read.symm
    subst row
    cases member
  · simp [initialDfsSnapshotPayload,zero] at read

theorem snapshotChildValues_registered {data : DfsSnapshotPayload} {vertices : List Int}
    {node ending : Int} {rootValues : List Value}
    (values : SnapshotChildValues data vertices) (rootData : data.children 0 = some rootValues) :
    SnapshotChildValues (registeredDfsSnapshotPayload data node 0 1 ending rootValues) (node :: vertices) := by
  intro source row read value member
  by_cases zero : source = 0
  · have same : row = rootValues ++ [.integer node] := by
      simpa [registeredDfsSnapshotPayload,snapshotListDataSet,zero] using read.symm
    rw [same] at member
    rcases List.mem_append.mp member with old | added
    · obtain ⟨target,present,encoded⟩ := values 0 rootValues rootData value old
      exact ⟨target,by simp [present],encoded⟩
    · exact ⟨node,by simp,by simpa using added⟩
  · by_cases atNode : source = node
    · have empty : row = [] := by
        simpa [registeredDfsSnapshotPayload,snapshotListDataSet,zero,atNode] using read.symm
      subst row
      cases member
    · have oldRead : data.children source = some row := by
        simpa [registeredDfsSnapshotPayload,snapshotListDataSet,zero,atNode] using read
      obtain ⟨target,present,encoded⟩ := values source row oldRead value member
      exact ⟨target,by simp [present],encoded⟩

theorem sourceCallerAddNodeDfs_registrationChildValues {before after : OwnedHeap}
    {tree children intervals reverse childCell intervalCell : Nat}
    {node : Int} {vertices : List Int} {data : DfsSnapshotPayload}
    (storage : BackendStorageCore before tree children intervals reverse)
    (reads : DfsSnapshotReads before.heap tree children intervals reverse data)
    (invariant : DfsRegistrationSnapshotInvariant data vertices)
    (consistent : SnapshotChildParentConsistency data.children data.parents)
    (unique : SnapshotUniqueChildLists data.children) (shape : SnapshotParentRootShape data)
    (values : SnapshotChildValues data vertices)
    (nonzero : node ≠ 0) (fresh : node ∉ vertices)
    (rootRead : readAttribute before.heap (.reference tree) "virtual_root" = some (.integer 0))
    (run : SourceAddNodeDfsRun tree children intervals reverse node childCell intervalCell before after) :
    ∃ updated, DfsSnapshotReads after.heap tree children intervals reverse updated ∧
      DfsRegistrationSnapshotInvariant updated (node :: vertices) ∧
      SnapshotChildParentConsistency updated.children updated.parents ∧
      SnapshotUniqueChildLists updated.children ∧ SnapshotParentRootShape updated ∧
      SnapshotChildValues updated (node :: vertices) := by
  obtain ⟨updated,nextReads,nextInvariant,nextConsistent,nextUnique,nextShape⟩ :=
    sourceCallerAddNodeDfs_registrationParentRootShape storage reads invariant consistent unique shape nonzero fresh rootRead run
  have childAbsent : data.children node = none := by
    by_cases absent : data.children node = none
    · exact absent
    · exact False.elim (((invariant.childDomain node).mp absent).elim nonzero fresh)
  have parentAbsent : data.parents node = none := by
    by_cases absent : data.parents node = none
    · exact absent
    · exact False.elim (((invariant.parentDomain node).mp absent).elim nonzero fresh)
  obtain ⟨rootValues,ending,childRoot,intervalRoot,reverseEnd,reverseAbove⟩ := invariant.frontier
  obtain ⟨parents,parentRead,parentTyped⟩ := reads.parentsData
  obtain ⟨roots,rootsRead,rootsTyped⟩ := reads.rootsData
  have result := sourceCallerAddNodeDfs_treeData storage reads.treeTyped rootRead parentRead rootsRead
    parentTyped rootsTyped reads.childrenData childAbsent parentAbsent childRoot run
  have entries := snapshotDictionaryLists_data_unique nextReads.childrenData result.1
  have nextValues := snapshotChildValues_registered (ending := ending) (node := node) values childRoot
  refine ⟨updated,nextReads,nextInvariant,nextConsistent,nextUnique,nextShape,?_⟩
  intro source row read value member
  have actual : (registeredDfsSnapshotPayload data node 0 1 ending rootValues).children source = some row := by
    simpa only [registeredDfsSnapshotPayload,entries] using read
  exact nextValues source row actual value member

'''
(p/'SourceCallerRegistrationChildValues.lean').write_text(header+s+'\nend LNF.Reducible.DfsD3\n')

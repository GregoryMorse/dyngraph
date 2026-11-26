import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('lnf/formal/LNF/Reducible')
s=(p/'SourceCallerRegistrationConsistency.lean').read_text()
a=s.index('theorem sourceCallerInitDfsRootRun_snapshotConsistency')
s=s[a:s.index('end LNF.Reducible.DfsD3')]
for old,new in [('sourceCallerInitDfsRootRun_snapshotConsistency','sourceCallerInitDfsRootRun_parentRootShape'),('sourceCallerInsertionRegisterRun_snapshotConsistency','sourceCallerInsertionRegisterRun_parentRootShape'),('sourceCallerInsertionRegisterLoop_snapshotConsistency','sourceCallerInsertionRegisterLoop_parentRootShape'),('sourceRedSeqStateRun_registrationSnapshotConsistency','sourceRedSeqStateRun_parentRootShape'),('sourceRedSeqStateRegistration_snapshotConsistency','sourceRedSeqStateRegistration_parentRootReads')]:s=s.replace(old,new)
s=s.replace('sourceCallerAddNodeDfs_registrationSnapshotConsistency','sourceCallerAddNodeDfs_registrationParentRootShape')
# Append shape to every result and input tuple in the copied compositions.
s=s.replace('SnapshotUniqueChildLists data.children := by','SnapshotUniqueChildLists data.children ∧ SnapshotParentRootShape data := by')
s=s.replace('SnapshotUniqueChildLists updated.children := by','SnapshotUniqueChildLists updated.children ∧ SnapshotParentRootShape updated := by')
s=s.replace('    (unique : SnapshotUniqueChildLists data.children)','    (unique : SnapshotUniqueChildLists data.children)\n    (shape : SnapshotParentRootShape data)')
s=s.replace('initialDfsSnapshot_snapshotConsistency.2 nonzero','initialDfsSnapshot_snapshotConsistency.2 initialDfsSnapshot_parentRootShape nonzero')
s=s.replace('nextConsistent, nextUnique⟩','nextConsistent, nextUnique, nextShape⟩').replace('lastConsistent, lastUnique⟩','lastConsistent, lastUnique, lastShape⟩')
s=s.replace('consistent, unique⟩','consistent, unique, shape⟩')
s=s.replace('nextConsistent,nextUnique⟩','nextConsistent,nextUnique,nextShape⟩').replace('consistent,unique⟩','consistent,unique,shape⟩')
s=s.replace('invariant consistent unique nonzero','invariant consistent unique shape nonzero')
s=s.replace('invariant consistent unique coverage','invariant consistent unique shape coverage')
s=s.replace('invariant consistent unique nodeNonzero','invariant consistent unique shape nodeNonzero')
s=s.replace('nextInvariant nextConsistent nextUnique nextCoverage','nextInvariant nextConsistent nextUnique nextShape nextCoverage')
header='''import LNF.Reducible.SourceCallerSeedSnapshotConsistency
import LNF.Reducible.SourceCallerNodeParentNil

/-! Exact native parent values from actual construction and guarded registration.
No AFTER reads or parent correctness certificate is an input to the constructor. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

def SnapshotParentRootShape (data : DfsSnapshotPayload) : Prop :=
  data.parents 0 = some .none ∧
    ∀ key, key ≠ 0 → data.parents key ≠ none → data.parents key = some (.integer 0)

theorem initialDfsSnapshot_parentRootShape : SnapshotParentRootShape initialDfsSnapshotPayload := by
  refine ⟨by simp [initialDfsSnapshotPayload], ?_⟩
  intro key nonzero present
  exact False.elim (present (by simp [initialDfsSnapshotPayload,nonzero]))

theorem dfsSnapshotReads_parentEntries {heap : Heap} {tree children intervals reverse address : Nat}
    {data : DfsSnapshotPayload} {entries : Int → Option Value} {order : List Int}
    (reads : DfsSnapshotReads heap tree children intervals reverse data)
    (field : readAttribute heap (.reference tree) "pred" = some (.reference address))
    (typed : heap address = some (.dictionary entries order)) : data.parents = entries := by
  obtain ⟨actual,actualField,actualTyped⟩ := reads.parentsData
  have same : actual = address := Value.reference.inj (Option.some.inj (actualField.symm.trans field))
  subst actual
  have equal := Option.some.inj (actualTyped.symm.trans typed)
  cases equal
  rfl

theorem sourceCallerAddNodeDfs_registrationParentRootShape {before after : OwnedHeap}
    {tree children intervals reverse childCell intervalCell : Nat}
    {node : Int} {vertices : List Int} {data : DfsSnapshotPayload}
    (storage : BackendStorageCore before tree children intervals reverse)
    (reads : DfsSnapshotReads before.heap tree children intervals reverse data)
    (invariant : DfsRegistrationSnapshotInvariant data vertices)
    (consistent : SnapshotChildParentConsistency data.children data.parents)
    (unique : SnapshotUniqueChildLists data.children) (shape : SnapshotParentRootShape data)
    (nonzero : node ≠ 0) (fresh : node ∉ vertices)
    (rootRead : readAttribute before.heap (.reference tree) "virtual_root" = some (.integer 0))
    (run : SourceAddNodeDfsRun tree children intervals reverse node childCell intervalCell before after) :
    ∃ updated, DfsSnapshotReads after.heap tree children intervals reverse updated ∧
      DfsRegistrationSnapshotInvariant updated (node :: vertices) ∧
      SnapshotChildParentConsistency updated.children updated.parents ∧
      SnapshotUniqueChildLists updated.children ∧ SnapshotParentRootShape updated := by
  obtain ⟨updated,nextReads,nextInvariant,nextConsistent,nextUnique⟩ :=
    sourceCallerAddNodeDfs_registrationSnapshotConsistency storage reads invariant consistent unique nonzero fresh rootRead run
  obtain ⟨address,field,typed⟩ := reads.parentsData
  have result := sourceCallerAddNodeDfs_parentObject storage rootRead field typed run
  obtain ⟨attributes,order,treeTyped⟩ := reads.treeTyped
  have treeFrame := sourceCallerAddNodeDfs_attributeFrame treeTyped run
  have nextField : readAttribute after.heap (.reference tree) "pred" = some (.reference address) := by
    simpa only [readAttribute,treeFrame] using field
  have entries := dfsSnapshotReads_parentEntries nextReads nextField result
  refine ⟨updated,nextReads,nextInvariant,nextConsistent,nextUnique,?_,?_⟩
  · simpa only [entries,Ne.symm nonzero,ite_false] using shape.1
  · intro key keyNonzero present
    rw [entries]
    by_cases same : key = node
    · simp [same]
    · have oldPresent : data.parents key ≠ none := by simpa only [entries,same,ite_false] using present
      simpa only [same,ite_false] using shape.2 key keyNonzero oldPresent

'''
(p/'SourceCallerRegistrationParentRoot.lean').write_text(header+s+'\nend LNF.Reducible.DfsD3\n')

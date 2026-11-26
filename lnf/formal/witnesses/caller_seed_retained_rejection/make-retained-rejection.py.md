import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
old=(f/'SourceInsertionExistingRollback.lean').read_text()
a=old.index('theorem sourceRedSeqInsertionRun_existingRejectedOriginalData')
b=old.index('\ntheorem sourceJointCallerConstructor',a)
t=old[a:b].replace('sourceRedSeqInsertionRun_existingRejectedOriginalData','sourceRedSeqInsertionRun_retainedRejectedOriginalData')
t=t.replace('    (incoming : ∀ node, node ∈ [source,target] → node = 1 ∨ ∃ cell witness,\n      readSubscript before.heap (.reference layout.predecessors) (.integer node) = some (.reference cell) ∧\n      nativeIntSetContains before.heap (.reference cell) witness = some true)', '''    (retained : ∀ node ∈ [source,target], node = 1 ∨ ∃ dictionary cell neighbor,
      (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
      readSubscript before.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
      nativeSetMembers before.heap cell neighbor)''')
a=t.index('  have guards :');b=t.index('  subst after',a)
t=t[:a]+'''  have currentRetained : ∀ node ∈ [source,target], node = 1 ∨ ∃ dictionary cell neighbor,
      (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
      readSubscript withdrawn.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
      nativeSetMembers withdrawn.heap cell neighbor := by
    intro node member
    rcases retained node member with root | ⟨dictionary,cell,neighbor,selected,read,incident⟩
    · exact Or.inl root
    · have owner := sourceCallerGraphReference_owned memory selected read
      have dictionarySame : withdrawn.heap dictionary = before.heap dictionary := by
        rcases selected with rfl | rfl
        · exact restored.2.2.2.2.1
        · exact restored.2.2.2.2.2
      have currentMember : nativeSetMembers withdrawn.heap cell neighbor := by
        rw [members cell owner]
        exact incident
      exact Or.inr ⟨dictionary,cell,neighbor,selected,
        by simpa only [readSubscript,dictionarySame] using read,currentMember⟩
  have noCleanup := sourceCallerDeletionCleanupLoop_nonisolated restored.1 currentRetained
    (sourceCallerInsertionCleanupLoop_asRootDeletion cleanup)
'''+t[b:]
head='''import LNF.Reducible.SourceInsertionExistingRollback
import LNF.Reducible.SourceCallerFixedVertexEntry

/-! Complete rejected caller on existing fixed vertices retained by root or
BEFORE incidence, in either graph direction. Actual cleanup is derived skipped. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceCallerInsertionCleanupLoop_asRootDeletion {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {nodes : List Int}
    (run : SourceCallerInsertionCleanupLoop layout nodes before after) :
    SourceCallerDeletionCleanupLoop layout 1 nodes before after := by
  induction run with
  | done state => exact .done state
  | skip guard tail ih => exact .skip guard ih
  | remove guard head tail ih => exact .remove guard head ih

'''
(f/'SourceCallerRetainedRejection.lean').write_text(head+t+'\nend LNF.Reducible.DfsD3\n')

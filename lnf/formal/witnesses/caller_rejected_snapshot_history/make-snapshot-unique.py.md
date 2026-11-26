import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('lnf/formal/LNF/Reducible/SourceDfsSnapshotUnique.lean')
p.write_text('''import LNF.Reducible.SourceCallerRegistrationChildValues

/-! Snapshot payload equality follows from deterministic native reads of the
same heap and addresses, including optional depth and all dictionary orders. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem snapshotLevelReads_unique {heap : Heap} {tree : Nat}
    {first second : Option ((Int → Option Value) × List Int)}
    (left : SnapshotLevelReads heap tree first) (right : SnapshotLevelReads heap tree second) : first = second := by
  cases first with
  | none =>
    cases second with
    | none => rfl
    | some payload =>
      obtain ⟨entries,order⟩ := payload
      have contradiction := left.symm.trans right.1
      cases contradiction
  | some payload =>
    obtain ⟨entries,order⟩ := payload
    cases second with
    | none =>
      have contradiction := left.1.symm.trans right
      cases contradiction
    | some other =>
      obtain ⟨otherEntries,otherOrder⟩ := other
      obtain ⟨flag,address,read,typed⟩ := left
      obtain ⟨otherFlag,otherAddress,otherRead,otherTyped⟩ := right
      have same : address = otherAddress := Value.reference.inj (Option.some.inj (read.symm.trans otherRead))
      subst otherAddress
      have equal := Object.dictionary.inj (Option.some.inj (typed.symm.trans otherTyped))
      rcases equal with ⟨rfl,rfl⟩
      rfl

theorem dfsSnapshotReads_payload_unique {heap : Heap} {tree children intervals reverse : Nat}
    {first second : DfsSnapshotPayload}
    (left : DfsSnapshotReads heap tree children intervals reverse first)
    (right : DfsSnapshotReads heap tree children intervals reverse second) : first = second := by
  have childSame := snapshotDictionaryLists_data_unique left.childrenData right.childrenData
  have childOrderSame := (Object.dictionary.inj (Option.some.inj (left.childrenData.typed.symm.trans right.childrenData.typed))).2
  have intervalSame := snapshotDictionaryLists_data_unique left.intervalData right.intervalData
  have intervalOrderSame := (Object.dictionary.inj (Option.some.inj (left.intervalData.typed.symm.trans right.intervalData.typed))).2
  have parentSame : first.parents = second.parents ∧ first.parentOrder = second.parentOrder := by
    obtain ⟨address,read,typed⟩ := left.parentsData
    obtain ⟨other,otherRead,otherTyped⟩ := right.parentsData
    have same : address = other := Value.reference.inj (Option.some.inj (read.symm.trans otherRead))
    subst other
    exact Object.dictionary.inj (Option.some.inj (typed.symm.trans otherTyped))
  have rootSame : first.roots = second.roots := by
    obtain ⟨address,read,typed⟩ := left.rootsData
    obtain ⟨other,otherRead,otherTyped⟩ := right.rootsData
    have same : address = other := Value.reference.inj (Option.some.inj (read.symm.trans otherRead))
    subst other
    exact Object.array.inj (Option.some.inj (typed.symm.trans otherTyped))
  have levelSame := snapshotLevelReads_unique left.levelData right.levelData
  have reverseSame := Object.dictionary.inj (Option.some.inj (left.reverseData.symm.trans right.reverseData))
  cases first
  cases second
  simp_all

end LNF.Reducible.DfsD3
''')

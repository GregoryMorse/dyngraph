module

public import LNF.Reducible.SourceUfForestInputs

public section

/-! Field observations retained by literal UF parent/rank writes. These
    statements derive read frames even if an item aliases the observer. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem ufAttributeAssign_namedFieldFrame {before after : OwnedHeap} {item address : Nat}
    {written observed : String} {value : Value} (different : observed ≠ written)
    (run : ownedTreeAttributeAssign before item written value = some after) :
    readAttribute after.heap (.reference address) observed = readAttribute before.heap (.reference address) observed := by
  by_cases same : address = item
  · subst address
    rw [ufAttributeAssign_read run observed]
    simp only [different,if_false]
  · simp only [readAttribute,ufAttributeAssign_other same run]

theorem sourceUfCompression_namedFieldFrame {before after : OwnedHeap} {root item address : Nat} {name : String}
    (nonParent : name ≠ "parent") (run : SourceOfflineDsuCompressionRun root item before after) :
    readAttribute after.heap (.reference address) name = readAttribute before.heap (.reference address) name := by
  induction run with
  | done => rfl
  | next read guard assignmentRead write tail ih => exact ih.trans (ufAttributeAssign_namedFieldFrame nonParent write)

theorem sourceUfFindInternal_namedFieldFrame {before after : OwnedHeap} {item root address : Nat} {name : String}
    (nonParent : name ≠ "parent") (run : SourceOfflineDsuFindInternalRun item before root after) :
    readAttribute after.heap (.reference address) name = readAttribute before.heap (.reference address) name := by
  cases run with
  | find walk compression => exact sourceUfCompression_namedFieldFrame nonParent compression

theorem sourceUfFind_namedFieldFrame {before after : OwnedHeap} {self address : Nat} {key value : Int} {name : String}
    (nonParent : name ≠ "parent") (run : SourceOfflineDsuFindRun self key before value after) :
    readAttribute after.heap (.reference address) name = readAttribute before.heap (.reference address) name := by
  cases run with
  | find lookup internal valueRead => exact sourceUfFindInternal_namedFieldFrame nonParent internal

theorem sourceUfOrderedLink_namedFieldFrame {before after : OwnedHeap} {root1 root2 address : Nat} {name : String}
    (nonParent : name ≠ "parent") (nonRank : name ≠ "rank")
    (run : SourceOfflineDsuOrderedLinkRun root1 root2 before after) :
    readAttribute after.heap (.reference address) name = readAttribute before.heap (.reference address) name := by
  cases run with
  | same => rfl
  | different guard parent rank1Read rank2Read ranks => exact ufAttributeAssign_namedFieldFrame nonParent parent
  | equal guard parent rank1Read rank2Read ranks increment =>
    exact (ufAttributeAssign_namedFieldFrame nonRank increment).trans (ufAttributeAssign_namedFieldFrame nonParent parent)

theorem sourceUfOrderedUnion_namedFieldFrame {before after : OwnedHeap} {self address : Nat} {key1 key2 : Int} {name : String}
    (nonParent : name ≠ "parent") (nonRank : name ≠ "rank")
    (run : SourceOfflineDsuOrderedUnionRun self key1 key2 before after) :
    readAttribute after.heap (.reference address) name = readAttribute before.heap (.reference address) name := by
  cases run with
  | union lookup1 lookup2 find1 find2 link =>
    exact (sourceUfOrderedLink_namedFieldFrame nonParent nonRank link).trans
      ((sourceUfFindInternal_namedFieldFrame nonParent find2).trans (sourceUfFindInternal_namedFieldFrame nonParent find1))

theorem sourceUfOperations_namedFieldFrame {before after : OwnedHeap} {address : Nat} {name : String}
    (nonParent : name ≠ "parent") (nonRank : name ≠ "rank")
    (run : SourceUfOperationsRun before after) :
    readAttribute after.heap (.reference address) name = readAttribute before.heap (.reference address) name := by
  induction run with
  | done => rfl
  | find head tail ih => exact ih.trans (sourceUfFind_namedFieldFrame nonParent head)
  | union head tail ih => exact ih.trans (sourceUfOrderedUnion_namedFieldFrame nonParent nonRank head)

theorem sourceUfPrefix_namedFieldFrame {before after : OwnedHeap} {self tuple address : Nat} {name : String}
    (nonTree : name ≠ "dfs_tree") (nonIntervals : name ≠ "dfs_int") (nonReverse : name ≠ "dfs_revint")
    (run : SourceUfInsertionRestorePrefixRun self tuple before after) :
    readAttribute after.heap (.reference address) name = readAttribute before.heap (.reference address) name := by
  cases run with
  | restore outerUnpack treeLocal intervalLocal reverseLocal snapshotLocal innerUnpack treeWrite intervalWrite reverseWrite =>
    exact (ufAttributeAssign_namedFieldFrame nonReverse reverseWrite).trans
      ((ufAttributeAssign_namedFieldFrame nonIntervals intervalWrite).trans (ufAttributeAssign_namedFieldFrame nonTree treeWrite))

end LNF.Reducible.DfsD3

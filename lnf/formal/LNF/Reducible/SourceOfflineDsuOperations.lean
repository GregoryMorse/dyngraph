module

public import LNF.Reducible.SourceOfflineDsuConstructor

public section

/-! Actual nonrecursive two-loop path compression and ordered=True union.
    Writes follow the very pointers read from the current private forest.
    Identity comparison is address comparison for ordinary DS item instances.
    This proves frames, not union-find correctness or termination/existence. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def sourceOfflineDsuParent (heap : Heap) (item : Nat) : Option Nat := do
  let .reference parent ← readAttribute heap (.reference item) "parent" | none
  pure parent

@[expose] def sourceOfflineDsuRank (heap : Heap) (item : Nat) : Option Int := do
  let .integer rank ← readAttribute heap (.reference item) "rank" | none
  pure rank

theorem sourceOfflineDsuParent_fresh {origin state : OwnedHeap} {item parent : Nat}
    (memory : SourceOfflinePrivateMemory origin state) (fresh : origin.heap item = none)
    (read : sourceOfflineDsuParent state.heap item = some parent) : origin.heap parent = none := by
  cases field : readAttribute state.heap (.reference item) "parent" <;> simp [sourceOfflineDsuParent, field] at read
  rename_i value
  cases value <;> simp at read
  cases read
  exact sourceOfflinePrivateMemory_attributeRead memory fresh field

inductive SourceOfflineDsuRootWalk (heap : Heap) : Nat → Nat → Prop where
  | done {root : Nat} (guard : sourceOfflineDsuParent heap root = some root) : SourceOfflineDsuRootWalk heap root root
  | next {item parent root : Nat} (read : sourceOfflineDsuParent heap item = some parent)
      (guard : parent ≠ item) (assignmentRead : sourceOfflineDsuParent heap item = some parent)
      (tail : SourceOfflineDsuRootWalk heap parent root) : SourceOfflineDsuRootWalk heap item root

theorem sourceOfflineDsuRootWalk_fresh {origin state : OwnedHeap} {item root : Nat}
    (memory : SourceOfflinePrivateMemory origin state) (fresh : origin.heap item = none)
    (run : SourceOfflineDsuRootWalk state.heap item root) : origin.heap root = none := by
  induction run with
  | done => exact fresh
  | next read guard assignmentRead tail ih => exact ih (sourceOfflineDsuParent_fresh memory fresh read)

inductive SourceOfflineDsuCompressionRun (root : Nat) : Nat → OwnedHeap → OwnedHeap → Prop where
  | done {item : Nat} (state : OwnedHeap) (guard : sourceOfflineDsuParent state.heap item = some root) :
      SourceOfflineDsuCompressionRun root item state state
  | next {item parent : Nat} {before middle after : OwnedHeap}
      (read : sourceOfflineDsuParent before.heap item = some parent) (guard : parent ≠ root)
      (assignmentRead : sourceOfflineDsuParent before.heap item = some parent)
      (write : ownedTreeAttributeAssign before item "parent" (.reference root) = some middle)
      (tail : SourceOfflineDsuCompressionRun root parent middle after) : SourceOfflineDsuCompressionRun root item before after

theorem sourceOfflineDsuCompressionRun_memory {origin before after : OwnedHeap} {item root : Nat}
    (memory : SourceOfflinePrivateMemory origin before) (fresh : origin.heap item = none)
    (rootFresh : origin.heap root = none) (run : SourceOfflineDsuCompressionRun root item before after) :
    SourceOfflinePrivateMemory origin after := by
  induction run with
  | done => exact memory
  | next read guard assignmentRead write tail ih =>
    have parentFresh := sourceOfflineDsuParent_fresh memory fresh read
    exact ih (sourceOfflinePrivateMemory_assign memory fresh write rootFresh) parentFresh

inductive SourceOfflineDsuFindInternalRun (item : Nat) (before : OwnedHeap) : Nat → OwnedHeap → Prop where
  | find {root : Nat} {after : OwnedHeap}
      (walk : SourceOfflineDsuRootWalk before.heap item root)
      (compression : SourceOfflineDsuCompressionRun root item before after) : SourceOfflineDsuFindInternalRun item before root after

theorem sourceOfflineDsuFindInternalRun_memory {origin before after : OwnedHeap} {item root : Nat}
    (memory : SourceOfflinePrivateMemory origin before) (fresh : origin.heap item = none)
    (run : SourceOfflineDsuFindInternalRun item before root after) :
    SourceOfflinePrivateMemory origin after ∧ origin.heap root = none := by
  cases run with
  | find walk compression =>
    have rootFresh := sourceOfflineDsuRootWalk_fresh memory fresh walk
    exact ⟨sourceOfflineDsuCompressionRun_memory memory fresh rootFresh compression, rootFresh⟩

inductive SourceOfflineDsuFindRun (self : Nat) (key : Int) (before : OwnedHeap) : Int → OwnedHeap → Prop where
  | find {item root : Nat} {value : Int} {after : OwnedHeap}
      (lookup : sourceOfflineDsuLookup before.heap self key = some item)
      (internal : SourceOfflineDsuFindInternalRun item before root after)
      (valueRead : readAttribute after.heap (.reference root) "value" = some (.integer value)) :
      SourceOfflineDsuFindRun self key before value after

theorem sourceOfflineDsuFindRun_memory {origin before after : OwnedHeap} {self : Nat} {key value : Int}
    (memory : SourceOfflinePrivateMemory origin before) (selfFresh : origin.heap self = none)
    (run : SourceOfflineDsuFindRun self key before value after) : SourceOfflinePrivateMemory origin after := by
  cases run with
  | find lookup internal valueRead =>
    exact (sourceOfflineDsuFindInternalRun_memory memory (sourceOfflineDsuLookup_fresh memory selfFresh lookup) internal).1

inductive SourceOfflineDsuOrderedLinkRun (root1 root2 : Nat) (before : OwnedHeap) : OwnedHeap → Prop where
  | same (guard : root1 = root2) : SourceOfflineDsuOrderedLinkRun root1 root2 before before
  | different {middle : OwnedHeap} {rank1 rank2 : Int}
      (guard : root1 ≠ root2)
      (parent : ownedTreeAttributeAssign before root2 "parent" (.reference root1) = some middle)
      (rank1Read : sourceOfflineDsuRank middle.heap root1 = some rank1)
      (rank2Read : sourceOfflineDsuRank middle.heap root2 = some rank2) (ranks : rank1 ≠ rank2) :
      SourceOfflineDsuOrderedLinkRun root1 root2 before middle
  | equal {middle after : OwnedHeap} {rank1 rank2 : Int}
      (guard : root1 ≠ root2)
      (parent : ownedTreeAttributeAssign before root2 "parent" (.reference root1) = some middle)
      (rank1Read : sourceOfflineDsuRank middle.heap root1 = some rank1)
      (rank2Read : sourceOfflineDsuRank middle.heap root2 = some rank2) (ranks : rank1 = rank2)
      (increment : ownedTreeAttributeAssign middle root1 "rank" (.integer (rank1 + 1)) = some after) :
      SourceOfflineDsuOrderedLinkRun root1 root2 before after

theorem sourceOfflineDsuOrderedLinkRun_memory {origin before after : OwnedHeap} {root1 root2 : Nat}
    (memory : SourceOfflinePrivateMemory origin before) (fresh1 : origin.heap root1 = none)
    (fresh2 : origin.heap root2 = none) (run : SourceOfflineDsuOrderedLinkRun root1 root2 before after) :
    SourceOfflinePrivateMemory origin after := by
  cases run with
  | same => exact memory
  | different guard parent rank1Read rank2Read ranks => exact sourceOfflinePrivateMemory_assign memory fresh2 parent fresh1
  | equal guard parent rank1Read rank2Read ranks increment =>
    exact sourceOfflinePrivateMemory_assign (sourceOfflinePrivateMemory_assign memory fresh2 parent fresh1) fresh1 increment trivial

inductive SourceOfflineDsuOrderedUnionRun (self : Nat) (key1 key2 : Int) (before : OwnedHeap) : OwnedHeap → Prop where
  | union {item1 item2 root1 root2 : Nat} {first second after : OwnedHeap}
      (lookup1 : sourceOfflineDsuLookup before.heap self key1 = some item1)
      (lookup2 : sourceOfflineDsuLookup before.heap self key2 = some item2)
      (find1 : SourceOfflineDsuFindInternalRun item1 before root1 first)
      (find2 : SourceOfflineDsuFindInternalRun item2 first root2 second)
      (link : SourceOfflineDsuOrderedLinkRun root1 root2 second after) : SourceOfflineDsuOrderedUnionRun self key1 key2 before after

theorem sourceOfflineDsuOrderedUnionRun_memory {origin before after : OwnedHeap} {self : Nat} {key1 key2 : Int}
    (memory : SourceOfflinePrivateMemory origin before) (selfFresh : origin.heap self = none)
    (run : SourceOfflineDsuOrderedUnionRun self key1 key2 before after) : SourceOfflinePrivateMemory origin after := by
  cases run with
  | union lookup1 lookup2 find1 find2 link =>
    have first := sourceOfflineDsuFindInternalRun_memory memory (sourceOfflineDsuLookup_fresh memory selfFresh lookup1) find1
    have second := sourceOfflineDsuFindInternalRun_memory first.1 (sourceOfflineDsuLookup_fresh memory selfFresh lookup2) find2
    exact sourceOfflineDsuOrderedLinkRun_memory second.1 first.2 second.2 link

end LNF.Reducible.DfsD3

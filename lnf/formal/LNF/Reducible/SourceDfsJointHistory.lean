module

public import LNF.Reducible.SourceDfsJointRestore

public section

/-! Finite interleaving on the SAME heap, seeded by the actual empty constructor
    and clock dictionaries. Parent/level/reverse dictionary replacement permits
    any normal produced contents; this is registry provenance, not a claim that
    a restore or a backend update computes a correct Jungle. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

@[expose] def timestampStorage_afterRoleFrame {owners : StorageOwners} {heap after : Heap} {intervals reverse : Value}
    {role : StorageRole} (storage : TimestampStorage owners heap intervals reverse)
    (frame : RoleHeapFrame owners heap after role) (different : .intervalDictionary ≠ role) :
    TimestampStorage owners after intervals reverse where
  intervalAddress := storage.intervalAddress
  intervalReference := storage.intervalReference
  intervalOwned := storage.intervalOwned
  intervalEntries := storage.intervalEntries
  intervalOrder := storage.intervalOrder
  intervalHeap := (frame storage.intervalAddress .intervalDictionary storage.intervalOwned different).trans storage.intervalHeap
  reverseAddress := storage.reverseAddress
  reverseReference := storage.reverseReference
  reverseOwned := storage.reverseOwned
  cellsOwned := by
    intro node value read
    have same := frame storage.intervalAddress .intervalDictionary storage.intervalOwned different
    have beforeRead : readSubscript heap intervals (.integer node) = some value := by
      simpa only [storage.intervalReference, readSubscript, same] using read
    exact storage.cellsOwned node value beforeRead

inductive AuxiliaryDictionaryRole : StorageRole → Prop where
  | parent : AuxiliaryDictionaryRole .parentDictionary
  | level : AuxiliaryDictionaryRole .levelDictionary
  | reverse : AuxiliaryDictionaryRole .reverseDictionary

inductive OwnedAuxiliaryDictionaryRun (before : OwnedHeap) : OwnedHeap → Prop where
  | change {address : Nat} {role : StorageRole} {entries next : Int → Option Value} {order nextOrder : List Int}
      (typed : before.heap address = some (.dictionary entries order))
      (owned : before.owners address = some role) (allowed : AuxiliaryDictionaryRole role) :
      OwnedAuxiliaryDictionaryRun before
        ⟨replaceObject before.heap address (.dictionary next nextOrder), before.owners⟩

theorem jointBackendStorage_auxiliaryDictionary {before after : OwnedHeap} {tree children intervals reverse : Nat}
    {graphLayout : GraphSourceLayout N} {root : N} {successors : N → List N}
    (storage : JointBackendStorage before tree children intervals reverse graphLayout root successors)
    (run : OwnedAuxiliaryDictionaryRun before after) :
    JointBackendStorage after tree children intervals reverse graphLayout root successors := by
  cases run with
  | @change address role entries next order nextOrder typed owned allowed =>
    have frame := replaceOwned_roleFrame (heap := before.heap) (.dictionary next nextOrder) owned
    have childDifferent : .childDictionary ≠ role := by cases allowed <;> simp
    have listDifferent : ∀ key, .childList key ≠ role := by intro key; cases allowed <;> simp
    have intervalDifferent : .intervalDictionary ≠ role := by cases allowed <;> simp
    have graphDifferent : graphDictionaryRole ≠ role := by cases allowed <;> simp [graphDictionaryRole]
    have setDifferent : graphSuccessorRole ≠ role := by cases allowed <;> simp [graphSuccessorRole]
    obtain ⟨clock⟩ := storage.clock
    obtain ⟨fields, live⟩ := treeFieldRegistry_dictionary storage.fields (.change typed)
    exact ⟨live storage.live, fields, childRegistry_afterRole storage.children frame childDifferent listDifferent,
      ⟨timestampStorage_afterRoleFrame clock frame intervalDifferent⟩,
      graphSource_afterRoleFrame storage.graph frame graphDifferent setDifferent⟩

theorem ownedArrayCopyStore_fresh {before after : OwnedHeap} {source dictionary : Value} {key : Int}
    {address sourceAddress : Nat} {role : StorageRole}
    (reference : source = .reference sourceAddress)
    (run : OwnedArrayCopyStoreRun before source dictionary key address role after) : sourceAddress ≠ address := by
  cases run with
  | copy actual read allocate assign =>
    have same := Value.reference.inj (reference.symm.trans actual)
    intro equal
    have fresh := allocateOwned_fresh allocate
    rw [← equal, same, read] at fresh
    cases fresh

inductive JointBackendHistory (tree children intervals reverse : Nat) : OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : JointBackendHistory tree children intervals reverse state state
  | allocate {before middle after : OwnedHeap} {address : Nat} {role : StorageRole} {object : Object}
      (head : allocateOwned before address role object = some middle)
      (tail : JointBackendHistory tree children intervals reverse middle after) :
      JointBackendHistory tree children intervals reverse before after
  | childStore {before middle after : OwnedHeap} {node : Int} {address : Nat} {values : List Value}
      (head : OwnedArrayStoreRun before (.reference children) node address (.childList node) values middle)
      (tail : JointBackendHistory tree children intervals reverse middle after) :
      JointBackendHistory tree children intervals reverse before after
  | intervalStore {before middle after : OwnedHeap} {node : Int} {address : Nat} {values : List Value}
      (head : OwnedArrayStoreRun before (.reference intervals) node address (.intervalList node) values middle)
      (tail : JointBackendHistory tree children intervals reverse middle after) :
      JointBackendHistory tree children intervals reverse before after
  | childCopy {before middle after : OwnedHeap} {source : Value} {node : Int} {address : Nat}
      (head : OwnedArrayCopyStoreRun before source (.reference children) node address (.childList node) middle)
      (tail : JointBackendHistory tree children intervals reverse middle after) :
      JointBackendHistory tree children intervals reverse before after
  | intervalCopy {before middle after : OwnedHeap} {source : Value} {node : Int} {address : Nat}
      (head : OwnedArrayCopyStoreRun before source (.reference intervals) node address (.intervalList node) middle)
      (tail : JointBackendHistory tree children intervals reverse middle after) :
      JointBackendHistory tree children intervals reverse before after
  | array {before after : OwnedHeap} {middle : Heap} (head : ArrayMutation before.heap middle)
      (tail : JointBackendHistory tree children intervals reverse ⟨middle, before.owners⟩ after) :
      JointBackendHistory tree children intervals reverse before after
  | childClear {before after : OwnedHeap} {middle : Heap}
      (head : dictionaryClear before.heap (.reference children) = some middle)
      (tail : JointBackendHistory tree children intervals reverse ⟨middle, before.owners⟩ after) :
      JointBackendHistory tree children intervals reverse before after
  | intervalClear {before after : OwnedHeap} {middle : Heap}
      (head : dictionaryClear before.heap (.reference intervals) = some middle)
      (tail : JointBackendHistory tree children intervals reverse ⟨middle, before.owners⟩ after) :
      JointBackendHistory tree children intervals reverse before after
  | auxiliaryDictionary {before middle after : OwnedHeap}
      (head : OwnedAuxiliaryDictionaryRun before middle)
      (tail : JointBackendHistory tree children intervals reverse middle after) :
      JointBackendHistory tree children intervals reverse before after

theorem jointBackendHistory_projection {before after : OwnedHeap} {tree children intervals reverse : Nat}
    {graphLayout : GraphSourceLayout N} {root : N} {successors : N → List N}
    (storage : JointBackendStorage before tree children intervals reverse graphLayout root successors)
    (run : JointBackendHistory tree children intervals reverse before after) :
    JointBackendStorage after tree children intervals reverse graphLayout root successors := by
  induction run with
  | done => exact storage
  | allocate head tail ih => exact ih (jointBackendStorage_allocate storage head)
  | childStore head tail ih => exact ih (jointBackendStorage_childStore storage head)
  | intervalStore head tail ih => exact ih (jointBackendStorage_intervalStore storage head)
  | childCopy head tail ih => exact ih (jointBackendStorage_childCopy storage head)
  | intervalCopy head tail ih => exact ih (jointBackendStorage_intervalCopy storage head)
  | array head tail ih => exact ih (jointBackendStorage_array storage head)
  | childClear head tail ih => exact ih (jointBackendStorage_childClear storage head)
  | intervalClear head tail ih => exact ih (jointBackendStorage_intervalClear storage head)
  | auxiliaryDictionary head tail ih => exact ih (jointBackendStorage_auxiliaryDictionary storage head)

theorem sourceBackendHistory_projection {heap : Heap} {graphLayout : GraphSourceLayout N} {root : N}
    {successors : N → List N} {constructed after : OwnedHeap} {layout : TreeConstructorLayout} {rootLabel : Int}
    {check depth : Bool} {intervals reverse : Nat}
    (reads : GraphInputReads heap graphLayout root successors)
    (seed : SourceBackendSeedRun layout rootLabel check depth intervals reverse
      (taggedGraphInput heap graphLayout root) constructed)
    (history : JointBackendHistory layout.tree layout.successors intervals reverse constructed after) :
    JointBackendStorage after layout.tree layout.successors intervals reverse graphLayout root successors :=
  jointBackendHistory_projection (sourceBackendSeed_projection reads seed) history

end LNF.Reducible.DfsD3

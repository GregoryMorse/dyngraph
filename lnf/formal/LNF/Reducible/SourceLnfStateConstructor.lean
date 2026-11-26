module

public import LNF.Reducible.SourceLnfStateMemory

public section

/-! Literal init_lnf and init_with_root_lnf/add_node_lnf. Every field and
    return tuple is ACTUALLY allocated, with existing logical caller-payload
    roles 30..34. Tuple slots supply both root-add receivers. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

def sourceLnfInitialZero : Int → Option Value := fun key => if key = 0 then some (.integer 0) else none

inductive SourceLnfInitRun (layout : SourceLnfStateLayout) (before : OwnedHeap) : OwnedHeap → Prop where
  | initializeRun {counted headed typed entered after : OwnedHeap}
      (counts : allocateOwned before layout.counts (.privateStorage 30) (.array [.integer 0,.integer 0,.integer 0]) = some counted)
      (headers : allocateOwned counted layout.headers (.privateStorage 31) (.dictionary sourceLnfInitialZero [0]) = some headed)
      (types : allocateOwned headed layout.types (.privateStorage 32) (.dictionary sourceLnfInitialZero [0]) = some typed)
      (entries : allocateOwned typed layout.entries (.privateStorage 33) (.dictionary (fun _ => none) []) = some entered)
      (tuple : allocateOwned entered layout.tuple (.privateStorage 34) (.array (sourceLnfStateTuple layout)) = some after) : SourceLnfInitRun layout before after

def SourceLnfAllocatedCell (state : OwnedHeap) (address token : Nat) (object : Object) : Prop :=
  state.owners address = some (.privateStorage token) ∧ state.heap address = some object

theorem sourceLnfAllocatedCell_allocate {before after : OwnedHeap} {address token newAddress : Nat} {object newObject : Object} {role : StorageRole}
    (live : StorageLive before) (cell : SourceLnfAllocatedCell before address token object)
    (run : allocateOwned before newAddress role newObject = some after) : SourceLnfAllocatedCell after address token object := by
  have frame := allocateOwned_old_frame live cell.1 run
  exact ⟨frame.2.trans cell.1, frame.1.trans cell.2⟩

theorem sourceLnfInitRun_fields {before after : OwnedHeap} {layout : SourceLnfStateLayout}
    (live : StorageLive before) (run : SourceLnfInitRun layout before after) :
    SourceLnfAllocatedCell after layout.counts 30 (.array [.integer 0,.integer 0,.integer 0]) ∧
    SourceLnfAllocatedCell after layout.headers 31 (.dictionary sourceLnfInitialZero [0]) ∧
    SourceLnfAllocatedCell after layout.types 32 (.dictionary sourceLnfInitialZero [0]) ∧
    SourceLnfAllocatedCell after layout.entries 33 (.dictionary (fun _ => none) []) ∧
    SourceLnfAllocatedCell after layout.tuple 34 (.array (sourceLnfStateTuple layout)) := by
  cases run with
  | initializeRun counts headers types entries tuple =>
    have l1 := allocateOwned_live live counts
    have l2 := allocateOwned_live l1 headers
    have l3 := allocateOwned_live l2 types
    have l4 := allocateOwned_live l3 entries
    have c1 := sourceLnfAllocatedCell_allocate l1 (allocateOwned_new_role counts) headers
    have c2 := sourceLnfAllocatedCell_allocate l2 c1 types
    have c3 := sourceLnfAllocatedCell_allocate l3 c2 entries
    have c4 := sourceLnfAllocatedCell_allocate l4 c3 tuple
    have h1 := sourceLnfAllocatedCell_allocate l2 (allocateOwned_new_role headers) types
    have h2 := sourceLnfAllocatedCell_allocate l3 h1 entries
    have h3 := sourceLnfAllocatedCell_allocate l4 h2 tuple
    have t1 := sourceLnfAllocatedCell_allocate l3 (allocateOwned_new_role types) entries
    have t2 := sourceLnfAllocatedCell_allocate l4 t1 tuple
    exact ⟨c4,h3,t2,sourceLnfAllocatedCell_allocate l4 (allocateOwned_new_role entries) tuple,allocateOwned_new_role tuple⟩

theorem sourceLnfInitRun_memory {before after : OwnedHeap} {layout : SourceLnfStateLayout}
    (live : StorageLive before) (run : SourceLnfInitRun layout before after) : SourceLnfStateMemory after layout := by
  obtain ⟨counts,headers,types,entries,tuple⟩ := sourceLnfInitRun_fields live run
  exact ⟨counts.1,headers.1,types.1,entries.1,tuple.1,⟨_,counts.2⟩,⟨_,[0],headers.2⟩,
    ⟨_,[0],types.2⟩,⟨_,[],entries.2⟩,tuple.2⟩

theorem sourceLnfInitRun_privateMemory {origin before after : OwnedHeap} {layout : SourceLnfStateLayout}
    (memory : SourceOfflinePrivateMemory origin before) (run : SourceLnfInitRun layout before after) :
    SourceOfflinePrivateMemory origin after ∧ ∀ address token, (address,token) ∈ sourceLnfStateCells layout → origin.heap address = none := by
  cases run with
  | initializeRun counts headers types entries tuple =>
    have first := sourceOfflinePrivateMemory_allocate (object := .array _) memory trivial counts
    have second := sourceOfflinePrivateMemory_allocate first.1 (by
      intro key value read
      by_cases zero : key = 0
      · have equal : .integer 0 = value := by simpa [sourceLnfInitialZero,zero] using read
        rw [← equal]; trivial
      · simp [sourceLnfInitialZero,zero] at read) headers
    have third := sourceOfflinePrivateMemory_allocate second.1 (by
      intro key value read
      by_cases zero : key = 0
      · have equal : .integer 0 = value := by simpa [sourceLnfInitialZero,zero] using read
        rw [← equal]; trivial
      · simp [sourceLnfInitialZero,zero] at read) types
    have fourth := sourceOfflinePrivateMemory_allocate third.1 (by intro _ _ read; cases read) entries
    have fifth := sourceOfflinePrivateMemory_allocate (object := .array _) fourth.1 trivial tuple
    refine ⟨fifth.1,?_⟩
    intro address token member
    simp [sourceLnfStateCells] at member
    rcases member with equal | equal | equal | equal | equal
    · rcases equal with ⟨rfl,rfl⟩; exact first.2
    · rcases equal with ⟨rfl,rfl⟩; exact second.2
    · rcases equal with ⟨rfl,rfl⟩; exact third.2
    · rcases equal with ⟨rfl,rfl⟩; exact fourth.2
    · rcases equal with ⟨rfl,rfl⟩; exact fifth.2

inductive SourceLnfAddNodeRun (tuple : Nat) (node : Int) (before : OwnedHeap) : OwnedHeap → Prop where
  | add {headers types : Value} {headed after : Heap}
      (headersRead : readSubscript before.heap (.reference tuple) (.integer 1) = some headers)
      (typesRead : readSubscript before.heap (.reference tuple) (.integer 2) = some types)
      (headerWrite : dictionaryWrite before.heap headers node (.integer 0) = some headed)
      (typeWrite : dictionaryWrite headed types node (.integer 0) = some after) : SourceLnfAddNodeRun tuple node before ⟨after,before.owners⟩

theorem sourceLnfAddNodeRun_memory {before after : OwnedHeap} {layout : SourceLnfStateLayout} {node : Int}
    (memory : SourceLnfStateMemory before layout) (run : SourceLnfAddNodeRun layout.tuple node before after) : SourceLnfStateMemory after layout := by
  cases run with
  | @add headers types headed after headersRead typesRead headerWrite typeWrite =>
    have current : SourceLnfStateMemory ⟨headed,before.owners⟩ layout := sourceLnfStateMemory_dictionaryWrite memory headerWrite
    exact sourceLnfStateMemory_dictionaryWrite (before := ⟨headed,before.owners⟩) current typeWrite

theorem sourceLnfAddNodeRun_rootValues {before after : OwnedHeap} {layout : SourceLnfStateLayout} {node : Int}
    (memory : SourceLnfStateMemory before layout) (run : SourceLnfAddNodeRun layout.tuple node before after) :
    readSubscript after.heap (.reference layout.headers) (.integer node) = some (.integer 0) ∧
    readSubscript after.heap (.reference layout.types) (.integer node) = some (.integer 0) := by
  cases run with
  | @add headers types headed after headersRead typesRead headerWrite typeWrite =>
    have headerOperand : headers = .reference layout.headers := Option.some.inj (headersRead.symm.trans (sourceLnfStateMemory_tupleReads memory).2.1)
    have typeOperand : types = .reference layout.types := Option.some.inj (typesRead.symm.trans (sourceLnfStateMemory_tupleReads memory).2.2.1)
    subst headers
    subst types
    have different := sourceLnfStateMemory_nonalias memory (first := layout.headers) (second := layout.types)
      (firstToken := 31) (secondToken := 32) (by simp [sourceLnfStateCells]) (by simp [sourceLnfStateCells]) (by decide)
    have frame := dictionaryWrite_addressFrame typeWrite different
    exact ⟨by simpa only [readSubscript,frame] using dictionaryWrite_read headerWrite,dictionaryWrite_read typeWrite⟩

theorem sourceLnfAddNodeRun_privateMemory {origin before after : OwnedHeap} {layout : SourceLnfStateLayout} {node : Int}
    (privateMemory : SourceOfflinePrivateMemory origin before) (memory : SourceLnfStateMemory before layout)
    (fresh : ∀ address token, (address,token) ∈ sourceLnfStateCells layout → origin.heap address = none)
    (run : SourceLnfAddNodeRun layout.tuple node before after) : SourceOfflinePrivateMemory origin after := by
  cases run with
  | @add headers types headed after headersRead typesRead headerWrite typeWrite =>
    have headerOperand : headers = .reference layout.headers := Option.some.inj (headersRead.symm.trans (sourceLnfStateMemory_tupleReads memory).2.1)
    have typeOperand : types = .reference layout.types := Option.some.inj (typesRead.symm.trans (sourceLnfStateMemory_tupleReads memory).2.2.1)
    subst headers
    subst types
    have first := sourceOfflinePrivateMemory_dictionaryWrite privateMemory (fresh layout.headers 31 (by simp [sourceLnfStateCells])) headerWrite trivial
    exact sourceOfflinePrivateMemory_dictionaryWrite (before := ⟨headed,before.owners⟩) first (fresh layout.types 32 (by simp [sourceLnfStateCells])) typeWrite trivial

inductive SourceLnfInitRootRun (layout : SourceLnfStateLayout) (root : Int) (before : OwnedHeap) : OwnedHeap → Prop where
  | initializeRun {initialized after : OwnedHeap} (init : SourceLnfInitRun layout before initialized)
      (addRoot : SourceLnfAddNodeRun layout.tuple root initialized after) : SourceLnfInitRootRun layout root before after

theorem sourceLnfInitRootRun_memory {before after : OwnedHeap} {layout : SourceLnfStateLayout} {root : Int}
    (live : StorageLive before) (run : SourceLnfInitRootRun layout root before after) : SourceLnfStateMemory after layout := by
  cases run with
  | initializeRun init addRoot => exact sourceLnfAddNodeRun_memory (sourceLnfInitRun_memory live init) addRoot

theorem sourceLnfInitRootRun_privateMemory {before after : OwnedHeap} {layout : SourceLnfStateLayout} {root : Int}
    (live : StorageLive before) (run : SourceLnfInitRootRun layout root before after) : SourceOfflinePrivateMemory before after := by
  cases run with
  | initializeRun init addRoot =>
    have first := sourceLnfInitRun_privateMemory (sourceOfflinePrivateMemory_start live) init
    exact sourceLnfAddNodeRun_privateMemory first.1 (sourceLnfInitRun_memory live init) first.2 addRoot

theorem sourceLnfInitRootRun_fresh {before after : OwnedHeap} {layout : SourceLnfStateLayout} {root : Int}
    (live : StorageLive before) (run : SourceLnfInitRootRun layout root before after) :
    ∀ address token, (address,token) ∈ sourceLnfStateCells layout → before.heap address = none := by
  cases run with
  | initializeRun init addRoot => exact (sourceLnfInitRun_privateMemory (sourceOfflinePrivateMemory_start live) init).2

theorem sourceLnfInitRootRun_beforeNonalias {before after : OwnedHeap} {layout : SourceLnfStateLayout} {root : Int}
    {address token original : Nat} {object : Object} (live : StorageLive before)
    (run : SourceLnfInitRootRun layout root before after) (cell : (address,token) ∈ sourceLnfStateCells layout)
    (read : before.heap original = some object) : address ≠ original := by
  intro same
  have fresh := sourceLnfInitRootRun_fresh live run address token cell
  rw [same,read] at fresh
  cases fresh

inductive SourceLnfNodeRegistrationHistoryRun (tuple : Nat) : OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceLnfNodeRegistrationHistoryRun tuple state state
  | register {before middle after : OwnedHeap} {node : Int}
      (head : SourceLnfAddNodeRun tuple node before middle)
      (tail : SourceLnfNodeRegistrationHistoryRun tuple middle after) : SourceLnfNodeRegistrationHistoryRun tuple before after

theorem sourceLnfNodeRegistrationHistoryRun_memory {before after : OwnedHeap} {layout : SourceLnfStateLayout}
    (memory : SourceLnfStateMemory before layout) (run : SourceLnfNodeRegistrationHistoryRun layout.tuple before after) : SourceLnfStateMemory after layout := by
  induction run with
  | done => exact memory
  | register head tail ih => exact ih (sourceLnfAddNodeRun_memory memory head)

theorem sourceLnfInitRootRegistration_currentMemory {before initialized current : OwnedHeap} {layout : SourceLnfStateLayout} {root : Int}
    (live : StorageLive before) (init : SourceLnfInitRootRun layout root before initialized)
    (registrations : SourceLnfNodeRegistrationHistoryRun layout.tuple initialized current) : SourceLnfStateMemory current layout :=
  sourceLnfNodeRegistrationHistoryRun_memory (sourceLnfInitRootRun_memory live init) registrations

end LNF.Reducible.DfsD3

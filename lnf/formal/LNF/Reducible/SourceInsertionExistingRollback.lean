module

public import LNF.Reducible.SourceInsertionCallerGraphRecovery

public section

/-! Exact existing-endpoint normal rejection, derived from ordinary BEFORE
    key presence, absent edge and nonempty incoming sets (or literal root1).
    Actual recovered graph membership forces cleanup guards to skip; no AFTER
    unchanged-state/guard/frame certificate or probe/apply equality is supplied.
    New-endpoint inverse and the complete reachable caller domain remain open. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceCallerInsertionRegisterLoop_present {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {nodes : List Int}
    (present : ∀ node, node ∈ nodes → sourceGraphKeyContains before.heap layout.successors node = some true)
    (run : SourceCallerInsertionRegisterLoop layout nodes before after) : after = before := by
  induction run with
  | done => rfl
  | present guard tail ih =>
    exact ih (fun node member => present node (List.mem_cons_of_mem _ member))
  | fresh guard head tail ih =>
    have contradiction := present _ List.mem_cons_self
    rw [guard] at contradiction
    cases contradiction

theorem nativeIntSetContains_nonempty {heap : Heap} {cell : Nat} {witness : Int}
    (member : nativeIntSetContains heap (.reference cell) witness = some true) :
    ∃ length, deletionSetLength heap cell = some length ∧ length ≠ 0 := by
  cases typed : heap cell with
  | none => simp [nativeIntSetContains,typed] at member
  | some object =>
    cases object <;> try simp [nativeIntSetContains,typed] at member
    rename_i values
    have nonzero : values.length ≠ 0 := by
      intro zero
      cases values with
      | nil => simp at member
      | cons first rest => simp at zero
    exact ⟨values.length,by simp [deletionSetLength,typed],nonzero⟩

theorem sourceCallerInsertionCleanupGuard_root {heap : Heap} {succ pred : Nat} :
    sourceCallerInsertionCleanupGuard heap succ pred 1 = some false := by
  simp [sourceCallerInsertionCleanupGuard]

theorem sourceCallerInsertionCleanupGuard_incoming {heap : Heap} {succ pred cell : Nat} {node witness : Int}
    (present : sourceGraphKeyContains heap succ node = some true)
    (read : readSubscript heap (.reference pred) (.integer node) = some (.reference cell))
    (member : nativeIntSetContains heap (.reference cell) witness = some true) :
    sourceCallerInsertionCleanupGuard heap succ pred node = some false := by
  by_cases root : node = 1
  · subst node
    exact sourceCallerInsertionCleanupGuard_root
  · obtain ⟨length,lengthRead,nonzero⟩ := nativeIntSetContains_nonempty member
    simp [sourceCallerInsertionCleanupGuard,root,present,read,lengthRead,nonzero]

theorem sourceCallerInsertionCleanupLoop_skipped {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {nodes : List Int}
    (skipped : ∀ node, node ∈ nodes → sourceCallerInsertionCleanupGuard before.heap layout.successors layout.predecessors node = some false)
    (run : SourceCallerInsertionCleanupLoop layout nodes before after) : after = before := by
  induction run with
  | done => rfl
  | skip guard tail ih =>
    exact ih (fun node member => skipped node (List.mem_cons_of_mem _ member))
  | remove guard head tail ih =>
    have contradiction := skipped _ List.mem_cons_self
    rw [guard] at contradiction
    cases contradiction

theorem sourceRedSeqInsertionRun_existingRejectedOriginalData {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {source target : Int} {outcome : SourceRedSeqInsertionOutcome} {successor predecessor : Nat}
    (memory : SourceJointCallerMemory before layout)
    (present : ∀ node, node ∈ [source,target] → sourceGraphKeyContains before.heap layout.successors node = some true)
    (incoming : ∀ node, node ∈ [source,target] → node = 1 ∨ ∃ cell witness,
      readSubscript before.heap (.reference layout.predecessors) (.integer node) = some (.reference cell) ∧
      nativeIntSetContains before.heap (.reference cell) witness = some true)
    (successorRead : readSubscript before.heap (.reference layout.successors) (.integer source) = some (.reference successor))
    (predecessorRead : readSubscript before.heap (.reference layout.predecessors) (.integer target) = some (.reference predecessor))
    (successorAbsent : nativeIntSetContains before.heap (.reference successor) target = some false)
    (predecessorAbsent : nativeIntSetContains before.heap (.reference predecessor) source = some false)
    (run : SourceRedSeqInsertionRun layout capture source target before after outcome) (rejected : outcome = .returned false) :
    ∃ data, SourceJointCallerMemory after layout ∧
      DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data ∧
      DfsSnapshotReads after.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data ∧
      after.heap layout.dfs.tree = before.heap layout.dfs.tree ∧ SourceLnfStateFrame before after layout.lnf ∧
      after.heap layout.successors = before.heap layout.successors ∧ after.heap layout.predecessors = before.heap layout.predecessors ∧
      (∀ address, before.owners address = some graphSuccessorRole →
        nativeSetMembers after.heap address = nativeSetMembers before.heap address) := by
  obtain ⟨registered,inserted,withdrawn,data,register,insert,rollback,cleanup⟩ := sourceRedSeqInsertionRun_rejectedTrace run rejected
  have noRegister := sourceCallerInsertionRegisterLoop_present present register
  subst registered
  have reads := sourceCallerEdgeRun_beforeDfsReads (sourceRedSeqInsertionRollbackRun_beforeReads rollback) insert
  have restored := sourceRedSeqInsertionRollbackRun_beforeEdgeData memory reads insert rollback
  have members := sourceRedSeqInsertionRollbackRun_graphMembership memory successorRead predecessorRead successorAbsent predecessorAbsent insert rollback
  have guards : ∀ node, node ∈ [source,target] → sourceCallerInsertionCleanupGuard withdrawn.heap layout.successors layout.predecessors node = some false := by
    intro node nodeMember
    rcases incoming node nodeMember with root | nonempty
    · subst node
      exact sourceCallerInsertionCleanupGuard_root
    · obtain ⟨cell,witness,oldRead,oldMember⟩ := nonempty
      obtain ⟨actual,contents,reference,owned,typed⟩ := memory.storage.predecessors.cells _ _ oldRead
      have same : cell = actual := Value.reference.inj reference
      rw [← same] at owned
      have currentPresent : sourceGraphKeyContains withdrawn.heap layout.successors node = some true := by
        simpa only [sourceGraphKeyContains,restored.2.2.2.2.1] using present node nodeMember
      have currentRead : readSubscript withdrawn.heap (.reference layout.predecessors) (.integer node) = some (.reference cell) := by
        simpa only [readSubscript,restored.2.2.2.2.2] using oldRead
      have currentMember : nativeIntSetContains withdrawn.heap (.reference cell) witness = some true := by
        have has : nativeSetMembers before.heap cell witness := oldMember
        have unchanged := members cell owned
        rw [← unchanged] at has
        exact has
      exact sourceCallerInsertionCleanupGuard_incoming currentPresent currentRead currentMember
  have noCleanup := sourceCallerInsertionCleanupLoop_skipped guards cleanup
  subst after
  exact ⟨data,restored.1,reads,restored.2.1,restored.2.2.1,restored.2.2.2.1,
    restored.2.2.2.2.1,restored.2.2.2.2.2,members⟩

theorem sourceJointCallerConstructor_existingRejectedOriginalData {origin initialized before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {root source target : Int} {capture : SourceLnfClosureCapture} {outcome : SourceRedSeqInsertionOutcome} {successor predecessor : Nat}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout root origin initialized)
    (updates : SourceJointCallerWholeInsertionHistory layout initialized before)
    (present : ∀ node, node ∈ [source,target] → sourceGraphKeyContains before.heap layout.successors node = some true)
    (incoming : ∀ node, node ∈ [source,target] → node = 1 ∨ ∃ cell witness,
      readSubscript before.heap (.reference layout.predecessors) (.integer node) = some (.reference cell) ∧
      nativeIntSetContains before.heap (.reference cell) witness = some true)
    (successorRead : readSubscript before.heap (.reference layout.successors) (.integer source) = some (.reference successor))
    (predecessorRead : readSubscript before.heap (.reference layout.predecessors) (.integer target) = some (.reference predecessor))
    (successorAbsent : nativeIntSetContains before.heap (.reference successor) target = some false)
    (predecessorAbsent : nativeIntSetContains before.heap (.reference predecessor) source = some false)
    (run : SourceRedSeqInsertionRun layout capture source target before after outcome) (rejected : outcome = .returned false) :
    ∃ data, SourceJointCallerMemory after layout ∧
      DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data ∧
      DfsSnapshotReads after.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data ∧
      after.heap layout.dfs.tree = before.heap layout.dfs.tree ∧ SourceLnfStateFrame before after layout.lnf ∧
      after.heap layout.successors = before.heap layout.successors ∧ after.heap layout.predecessors = before.heap layout.predecessors ∧
      (∀ address, before.owners address = some graphSuccessorRole →
        nativeSetMembers after.heap address = nativeSetMembers before.heap address) :=
  sourceRedSeqInsertionRun_existingRejectedOriginalData
    (sourceJointCallerConstructorWholeInsertion_current live init updates) present incoming
    successorRead predecessorRead successorAbsent predecessorAbsent run rejected

end LNF.Reducible.DfsD3

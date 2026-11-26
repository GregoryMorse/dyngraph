module

public import LNF.Reducible.SourceRedSeqDeletionBinder

public section

/-! Deletion cleanup uses actual root parameter, current guard and identical
    paired dictionary/DFS/LNF body. Reuse source body, derive empty rows and
    closed graph domain from current reads; no selected-empty certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def sourceCallerDeletionCleanupGuard (heap : Heap) (succ pred : Nat) (root node : Int) : Option Bool := do
  if node = root then return false
  let present ← sourceGraphKeyContains heap succ node
  if !present then return false
  let .reference predCell ← readSubscript heap (.reference pred) (.integer node) | none
  let predLength ← deletionSetLength heap predCell
  if predLength ≠ 0 then return false
  let .reference succCell ← readSubscript heap (.reference succ) (.integer node) | none
  let succLength ← deletionSetLength heap succCell
  return succLength = 0

theorem sourceCallerDeletionCleanupGuard_root (heap : Heap) (succ pred : Nat) (root : Int) :
    sourceCallerDeletionCleanupGuard heap succ pred root root = some false := by
  simp [sourceCallerDeletionCleanupGuard]

inductive SourceCallerDeletionCleanupLoop (layout : SourceRedSeqStateLayout) (root : Int) : List Int → OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceCallerDeletionCleanupLoop layout root [] state state
  | skip {node : Int} {rest : List Int} {before after : OwnedHeap}
      (guard : sourceCallerDeletionCleanupGuard before.heap layout.successors layout.predecessors root node = some false)
      (tail : SourceCallerDeletionCleanupLoop layout root rest before after) : SourceCallerDeletionCleanupLoop layout root (node :: rest) before after
  | remove {node : Int} {rest : List Int} {before middle after : OwnedHeap}
      (guard : sourceCallerDeletionCleanupGuard before.heap layout.successors layout.predecessors root node = some true)
      (head : SourceCallerInsertionCleanupRun layout node before middle)
      (tail : SourceCallerDeletionCleanupLoop layout root rest middle after) : SourceCallerDeletionCleanupLoop layout root (node :: rest) before after

theorem sourceCallerDeletionCleanupLoop_memory {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {nodes : List Int} {root : Int}
    (memory : SourceJointCallerMemory before layout) (run : SourceCallerDeletionCleanupLoop layout root nodes before after) : SourceJointCallerMemory after layout := by
  induction run with
  | done => exact memory
  | skip guard tail ih => exact ih memory
  | remove guard head tail ih => exact ih (sourceCallerInsertionCleanupRun_memory memory head)

theorem sourceCallerDeletionCleanupGuard_emptyRows {state : OwnedHeap} {layout : SourceRedSeqStateLayout} {root node : Int}
    (memory : SourceJointCallerMemory state layout)
    (guard : sourceCallerDeletionCleanupGuard state.heap layout.successors layout.predecessors root node = some true) :
    ∃ successor predecessor,
      readSubscript state.heap (.reference layout.successors) (.integer node) = some (.reference successor) ∧
      readSubscript state.heap (.reference layout.predecessors) (.integer node) = some (.reference predecessor) ∧
      state.heap successor = some (.set []) ∧ state.heap predecessor = some (.set []) := by
  have notRoot : node ≠ root := by
    intro same
    subst node
    rw [sourceCallerDeletionCleanupGuard_root] at guard
    cases guard
  obtain ⟨succEntries,succOrder,succTyped⟩ := memory.storage.successors.typed
  obtain ⟨predEntries,predOrder,predTyped⟩ := memory.storage.predecessors.typed
  cases succEntry : succEntries node with
  | none => simp [sourceCallerDeletionCleanupGuard,notRoot,sourceGraphKeyContains,succTyped,succEntry] at guard
  | some succValue =>
    have succRead : readSubscript state.heap (.reference layout.successors) (.integer node) = some succValue := by
      simp [readSubscript,succTyped,succEntry]
    obtain ⟨successor,succValues,succReference,succOwned,succSet⟩ := memory.storage.successors.cells node succValue succRead
    rw [succReference] at succRead succEntry
    cases predEntry : predEntries node with
    | none => simp [sourceCallerDeletionCleanupGuard,notRoot,sourceGraphKeyContains,succTyped,succEntry,readSubscript,predTyped,predEntry] at guard
    | some predValue =>
      have predRead : readSubscript state.heap (.reference layout.predecessors) (.integer node) = some predValue := by
        simp [readSubscript,predTyped,predEntry]
      obtain ⟨predecessor,predValues,predReference,predOwned,predSet⟩ := memory.storage.predecessors.cells node predValue predRead
      rw [predReference] at predRead predEntry
      have predZero : predValues.length = 0 := by
        by_cases zero : predValues.length = 0
        · exact zero
        · simp [sourceCallerDeletionCleanupGuard,notRoot,sourceGraphKeyContains,succTyped,succEntry,readSubscript,predTyped,predEntry,deletionSetLength,predSet,zero] at guard
      have succZero : succValues.length = 0 := by
        simpa [sourceCallerDeletionCleanupGuard,notRoot,sourceGraphKeyContains,succTyped,succEntry,readSubscript,predTyped,predEntry,deletionSetLength,predSet,succSet,predZero] using guard
      have succNil : succValues = [] := by
        cases succValues with
        | nil => rfl
        | cons first rest => simp at succZero
      have predNil : predValues = [] := by
        cases predValues with
        | nil => rfl
        | cons first rest => simp at predZero
      exact ⟨successor,predecessor,succRead,predRead,by simpa [succNil] using succSet,by simpa [predNil] using predSet⟩

theorem sourceCallerDeletionCleanupRun_graphDomain {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {root node : Int}
    (memory : SourceJointCallerMemory before layout) (different : layout.successors ≠ layout.predecessors)
    (domain : SourceCallerGraphDomain before layout)
    (guard : sourceCallerDeletionCleanupGuard before.heap layout.successors layout.predecessors root node = some true)
    (run : SourceCallerInsertionCleanupRun layout node before after) : SourceCallerGraphDomain after layout := by
  obtain ⟨successor,predecessor,succRead,predRead,succEmpty,predEmpty⟩ := sourceCallerDeletionCleanupGuard_emptyRows memory guard
  have noNode : ∀ dictionary, dictionary = layout.successors ∨ dictionary = layout.predecessors → ∀ key cell,
      readSubscript before.heap (.reference dictionary) (.integer key) = some (.reference cell) → ¬ nativeSetMembers before.heap cell node := by
    intro dictionary selected key cell read member
    rcases selected with same | same
    · subst dictionary
      have impossible := (domain.reciprocal read predRead).mp member
      simp [nativeSetMembers,nativeIntSetContains,predEmpty] at impossible
    · subst dictionary
      have impossible := (domain.reciprocal succRead read).mpr member
      simp [nativeSetMembers,nativeIntSetContains,succEmpty] at impossible
  obtain ⟨succEntries,succOrder,succTyped⟩ := memory.storage.successors.typed
  obtain ⟨predEntries,predOrder,predTyped⟩ := memory.storage.predecessors.typed
  have objects := sourceCallerInsertionCleanupRun_graphObjects memory different succTyped predTyped run
  have oldSets := sourceCallerInsertionCleanupRun_oldSets memory run
  have others : ∀ dictionary, dictionary = layout.successors ∨ dictionary = layout.predecessors → ∀ key, key ≠ node →
      readSubscript after.heap (.reference dictionary) (.integer key) = readSubscript before.heap (.reference dictionary) (.integer key) := by
    intro dictionary selected key notNode
    have queries := sourceCallerInsertionCleanupRun_otherKeys memory different notNode run
    rcases selected with same | same
    · simpa [same] using queries.1
    · simpa [same] using queries.2
  have oldReads : ∀ dictionary, dictionary = layout.successors ∨ dictionary = layout.predecessors → ∀ key cell,
      readSubscript after.heap (.reference dictionary) (.integer key) = some (.reference cell) →
      key ≠ node ∧ readSubscript before.heap (.reference dictionary) (.integer key) = some (.reference cell) := by
    intro dictionary selected key cell read
    have notNode : key ≠ node := by
      intro same
      subst key
      rcases selected with same | same
      · subst dictionary; simp [readSubscript,objects.1] at read
      · subst dictionary; simp [readSubscript,objects.2] at read
    exact ⟨notNode,(others dictionary selected key notNode).symm.trans read⟩
  have sets : ∀ dictionary, dictionary = layout.successors ∨ dictionary = layout.predecessors → ∀ key cell,
      readSubscript before.heap (.reference dictionary) (.integer key) = some (.reference cell) → after.heap cell = before.heap cell := by
    intro dictionary selected key cell read
    exact (oldSets _ _ (sourceCallerGraphReference_owned memory selected read) rfl).1
  refine ⟨sourceCallerInsertionCleanupRun_pairedKeys memory different domain.paired run,
    sourceCallerInsertionCleanupRun_graphRowsUnique memory different domain.unique run,?_,?_,?_⟩
  · intro dictionary selected key cell read
    have oldRead := (oldReads dictionary selected key cell read).2
    obtain ⟨values,unique,typed⟩ := domain.rows dictionary selected key cell oldRead
    exact ⟨values,unique,(sets dictionary selected key cell oldRead).trans typed⟩
  · intro dictionary selected key cell candidate read member
    have oldRead := (oldReads dictionary selected key cell read).2
    have oldMember : nativeSetMembers before.heap cell candidate := by
      simpa only [nativeSetMembers,nativeIntSetContains,sets dictionary selected key cell oldRead] using member
    have notNode : candidate ≠ node := by
      intro same
      subst candidate
      exact noNode dictionary selected key cell oldRead oldMember
    obtain ⟨target,targetRead⟩ := domain.closed dictionary selected key cell candidate oldRead oldMember
    exact ⟨target,(others layout.successors (Or.inl rfl) candidate notNode).trans targetRead⟩
  · intro source target sc pc sourceRead targetRead
    have oldSucc := (oldReads layout.successors (Or.inl rfl) source sc sourceRead).2
    have oldPred := (oldReads layout.predecessors (Or.inr rfl) target pc targetRead).2
    simpa only [nativeSetMembers,nativeIntSetContains,sets _ (Or.inl rfl) _ _ oldSucc,sets _ (Or.inr rfl) _ _ oldPred] using domain.reciprocal oldSucc oldPred

theorem sourceCallerDeletionCleanupLoop_graphDomain {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {root : Int} {nodes : List Int}
    (memory : SourceJointCallerMemory before layout) (different : layout.successors ≠ layout.predecessors)
    (domain : SourceCallerGraphDomain before layout)
    (run : SourceCallerDeletionCleanupLoop layout root nodes before after) : SourceCallerGraphDomain after layout := by
  induction run with
  | done => exact domain
  | skip guard tail ih => exact ih memory domain
  | remove guard head tail ih =>
    exact ih (sourceCallerInsertionCleanupRun_memory memory head)
      (sourceCallerDeletionCleanupRun_graphDomain memory different domain guard head)

end LNF.Reducible.DfsD3

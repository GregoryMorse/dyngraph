module

public import LNF.Reducible.SourceCallerGraphDomainEdge

public section

/-! CURRENT fresh guard and old closed keys forbid all old links to a new
    endpoint. Actual empty row allocation preserves the full paired domain. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceCallerInsertionRegisterRun_graphDomain {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {node : Int}
    (memory : SourceJointCallerMemory before layout) (different : layout.successors ≠ layout.predecessors)
    (domain : SourceCallerGraphDomain before layout)
    (guard : sourceGraphKeyContains before.heap layout.successors node = some false)
    (run : SourceCallerInsertionRegisterRun layout node before after) : SourceCallerGraphDomain after layout := by
  have current := sourceCallerInsertionRegisterRun_memory memory run
  obtain ⟨successor,predecessor,succRead,predRead,succEmpty,predEmpty,succOwned,predOwned⟩ := sourceCallerInsertionRegisterRun_freshSets memory different run
  have oldSets := sourceCallerInsertionRegisterRun_oldSets memory run
  have others : ∀ dictionary, dictionary = layout.successors ∨ dictionary = layout.predecessors → ∀ key, key ≠ node →
      readSubscript after.heap (.reference dictionary) (.integer key) = readSubscript before.heap (.reference dictionary) (.integer key) := by
    intro dictionary selected key notNode
    have queries := sourceCallerInsertionRegisterRun_otherKeys memory different notNode run
    rcases selected with same | same
    · simpa [same] using queries.1
    · simpa [same] using queries.2
  have sets : ∀ dictionary, dictionary = layout.successors ∨ dictionary = layout.predecessors → ∀ key cell,
      readSubscript before.heap (.reference dictionary) (.integer key) = some (.reference cell) → after.heap cell = before.heap cell := by
    intro dictionary selected key cell read
    exact (oldSets _ _ (sourceCallerGraphReference_owned memory selected read) rfl).1
  have noOldNode : ∀ dictionary, dictionary = layout.successors ∨ dictionary = layout.predecessors → ∀ key cell,
      readSubscript before.heap (.reference dictionary) (.integer key) = some (.reference cell) → ¬ nativeSetMembers before.heap cell node := by
    intro dictionary selected key cell read member
    obtain ⟨target,targetRead⟩ := domain.closed dictionary selected key cell node read member
    have present := sourceGraphKeyContains_reference memory.storage.successors.typed targetRead
    rw [guard] at present
    cases present
  have emptyNode : ∀ dictionary, dictionary = layout.successors ∨ dictionary = layout.predecessors → ∀ cell,
      readSubscript after.heap (.reference dictionary) (.integer node) = some (.reference cell) → after.heap cell = some (.set []) := by
    intro dictionary selected cell read
    rcases selected with same | same
    · subst dictionary
      have equal : cell = successor := Value.reference.inj (Option.some.inj (read.symm.trans succRead))
      simpa [equal] using succEmpty
    · subst dictionary
      have equal : cell = predecessor := Value.reference.inj (Option.some.inj (read.symm.trans predRead))
      simpa [equal] using predEmpty
  have noNewMember : ∀ dictionary, dictionary = layout.successors ∨ dictionary = layout.predecessors → ∀ cell candidate,
      readSubscript after.heap (.reference dictionary) (.integer node) = some (.reference cell) → ¬ nativeSetMembers after.heap cell candidate := by
    intro dictionary selected cell candidate read
    simp [nativeSetMembers,nativeIntSetContains,emptyNode dictionary selected cell read]
  have noOtherNode : ∀ dictionary, dictionary = layout.successors ∨ dictionary = layout.predecessors → ∀ key cell, key ≠ node →
      readSubscript after.heap (.reference dictionary) (.integer key) = some (.reference cell) → ¬ nativeSetMembers after.heap cell node := by
    intro dictionary selected key cell notNode read member
    have oldRead := (others dictionary selected key notNode).symm.trans read
    exact noOldNode dictionary selected key cell oldRead (by simpa only [nativeSetMembers,nativeIntSetContains,sets dictionary selected key cell oldRead] using member)
  refine ⟨sourceCallerInsertionRegisterRun_pairedKeys memory different domain.paired run,
    sourceCallerInsertionRegisterRun_graphRowsUnique memory different domain.unique run,?_,?_,?_⟩
  · intro dictionary selected key cell read
    by_cases atNode : key = node
    · subst key
      exact ⟨[],by simp,by simpa using emptyNode dictionary selected cell read⟩
    · have oldRead := (others dictionary selected key atNode).symm.trans read
      obtain ⟨values,unique,typed⟩ := domain.rows dictionary selected key cell oldRead
      exact ⟨values,unique,(sets dictionary selected key cell oldRead).trans typed⟩
  · intro dictionary selected key cell candidate read member
    by_cases atNode : key = node
    · subst key; exact (noNewMember dictionary selected cell candidate read member).elim
    · have oldRead := (others dictionary selected key atNode).symm.trans read
      have oldMember : nativeSetMembers before.heap cell candidate := by
        simpa only [nativeSetMembers,nativeIntSetContains,sets dictionary selected key cell oldRead] using member
      have notNode : candidate ≠ node := by
        intro same
        subst candidate
        exact noOldNode dictionary selected key cell oldRead oldMember
      obtain ⟨target,targetRead⟩ := domain.closed dictionary selected key cell candidate oldRead oldMember
      exact ⟨target,(others layout.successors (Or.inl rfl) candidate notNode).trans targetRead⟩
  · intro source target sc pc sourceRead targetRead
    by_cases atSource : source = node
    · subst source
      have left := noNewMember layout.successors (Or.inl rfl) sc target sourceRead
      have right : ¬ nativeSetMembers after.heap pc node := by
        by_cases atTarget : target = node
        · subst target; exact noNewMember layout.predecessors (Or.inr rfl) pc node targetRead
        · exact noOtherNode layout.predecessors (Or.inr rfl) target pc atTarget targetRead
      exact ⟨fun member => (left member).elim,fun member => (right member).elim⟩
    · by_cases atTarget : target = node
      · subst target
        have left := noOtherNode layout.successors (Or.inl rfl) source sc atSource sourceRead
        have right := noNewMember layout.predecessors (Or.inr rfl) pc source targetRead
        exact ⟨fun member => (left member).elim,fun member => (right member).elim⟩
      · have oldSucc := (others layout.successors (Or.inl rfl) source atSource).symm.trans sourceRead
        have oldPred := (others layout.predecessors (Or.inr rfl) target atTarget).symm.trans targetRead
        simpa only [nativeSetMembers,nativeIntSetContains,sets _ (Or.inl rfl) _ _ oldSucc,sets _ (Or.inr rfl) _ _ oldPred] using domain.reciprocal oldSucc oldPred

theorem sourceCallerInsertionRegisterLoop_graphDomain {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {nodes : List Int}
    (memory : SourceJointCallerMemory before layout) (different : layout.successors ≠ layout.predecessors)
    (domain : SourceCallerGraphDomain before layout)
    (run : SourceCallerInsertionRegisterLoop layout nodes before after) : SourceCallerGraphDomain after layout := by
  induction run with
  | done => exact domain
  | present guard tail ih => exact ih memory domain
  | fresh guard head tail ih =>
    exact ih (sourceCallerInsertionRegisterRun_memory memory head)
      (sourceCallerInsertionRegisterRun_graphDomain memory different domain guard head)

end LNF.Reducible.DfsD3

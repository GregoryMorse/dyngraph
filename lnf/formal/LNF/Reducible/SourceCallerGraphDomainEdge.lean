module

public import LNF.Reducible.SourceCallerGraphDomain

public section

/-! Actual paired native edits on unique receivers preserve reciprocal and
    closed integer graph rows. No current or final graph relation is guessed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceCallerEdgeRun_rowMembership {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {method : NativeGraphSetMethod} {source target : Int}
    (memory : SourceJointCallerMemory before layout) (unique : SourceCallerGraphRowsUnique before layout)
    (run : SourceCallerEdgeRun method layout.successors layout.predecessors source target before after) :
    (∀ key cell candidate, readSubscript before.heap (.reference layout.successors) (.integer key) = some (.reference cell) →
      (nativeSetMembers after.heap cell candidate ↔ if method = .add then (key = source ∧ candidate = target) ∨ nativeSetMembers before.heap cell candidate
        else (key ≠ source ∨ candidate ≠ target) ∧ nativeSetMembers before.heap cell candidate)) ∧
    (∀ key cell candidate, readSubscript before.heap (.reference layout.predecessors) (.integer key) = some (.reference cell) →
      (nativeSetMembers after.heap cell candidate ↔ if method = .add then (key = target ∧ candidate = source) ∨ nativeSetMembers before.heap cell candidate
        else (key ≠ target ∨ candidate ≠ source) ∧ nativeSetMembers before.heap cell candidate)) := by
  obtain ⟨successor,predecessor,middle,succRead,predRead,succOwned,predOwned,firstCall,secondCall⟩ := sourceCallerEdgeRun_currentReceivers memory.storage run
  have different : successor ≠ predecessor := by
    intro same
    exact unique.separated succRead (by simpa [same] using predRead)
  have members := sourceCallerEdgeRun_membership memory.storage succRead predRead run
  constructor
  · intro key cell candidate read
    by_cases atSource : key = source
    · subst key
      have same : cell = successor := Value.reference.inj (Option.some.inj (read.symm.trans succRead))
      simp [members,nativeGraphSetUpdate,same,different]
    · have notSucc : cell ≠ successor := by
        intro same
        exact atSource (unique.successors (by simpa [same] using read) succRead)
      have notPred : cell ≠ predecessor := by
        intro same
        exact unique.separated (by simpa [same] using read) predRead
      simp [members,nativeGraphSetUpdate,notSucc,notPred,atSource]
  · intro key cell candidate read
    by_cases atTarget : key = target
    · subst key
      have same : cell = predecessor := Value.reference.inj (Option.some.inj (read.symm.trans predRead))
      simp [members,nativeGraphSetUpdate,same,Ne.symm different]
    · have notPred : cell ≠ predecessor := by
        intro same
        exact atTarget (unique.predecessors (by simpa [same] using read) predRead)
      have notSucc : cell ≠ successor := by
        intro same
        exact unique.separated succRead (by simpa [same] using read)
      simp [members,nativeGraphSetUpdate,notSucc,notPred,atTarget]

theorem sourceCallerEdgeRun_graphDomain {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {method : NativeGraphSetMethod} {source target : Int}
    (memory : SourceJointCallerMemory before layout) (domain : SourceCallerGraphDomain before layout)
    (run : SourceCallerEdgeRun method layout.successors layout.predecessors source target before after) :
    SourceCallerGraphDomain after layout := by
  obtain ⟨succEntries,succOrder,succTyped⟩ := memory.storage.successors.typed
  obtain ⟨predEntries,predOrder,predTyped⟩ := memory.storage.predecessors.typed
  have succFrame := sourceCallerEdgeRun_dictionaryFrame succTyped run
  have predFrame := sourceCallerEdgeRun_dictionaryFrame predTyped run
  have dictionaryFrame : ∀ dictionary, dictionary = layout.successors ∨ dictionary = layout.predecessors → after.heap dictionary = before.heap dictionary := by
    intro dictionary selected
    rcases selected with same | same
    · simpa [same] using succFrame
    · simpa [same] using predFrame
  have lift : ∀ candidate, (∃ cell, readSubscript before.heap (.reference layout.successors) (.integer candidate) = some (.reference cell)) →
      ∃ cell, readSubscript after.heap (.reference layout.successors) (.integer candidate) = some (.reference cell) := by
    intro candidate existing
    obtain ⟨cell,read⟩ := existing
    exact ⟨cell,by simpa only [readSubscript,succFrame] using read⟩
  obtain ⟨successor,predecessor,middle,sourceRead,targetRead,rest⟩ := sourceCallerEdgeRun_currentReceivers memory.storage run
  have targetSucc := graphCellRegistry_keyReference memory.storage.successors
    ((domain.paired target).trans (sourceGraphKeyContains_reference memory.storage.predecessors.typed targetRead))
  have laws := sourceCallerEdgeRun_rowMembership memory domain.unique run
  refine ⟨sourceCallerEdgeRun_pairedKeys memory domain.paired run,sourceCallerEdgeRun_graphRowsUnique memory domain.unique run,?_,?_,?_⟩
  · intro dictionary selected key cell read
    have oldRead : readSubscript before.heap (.reference dictionary) (.integer key) = some (.reference cell) := by
      simpa only [readSubscript,dictionaryFrame dictionary selected] using read
    obtain ⟨values,unique,typed⟩ := domain.rows dictionary selected key cell oldRead
    exact sourceCallerEdgeRun_intUnique typed unique run
  · intro dictionary selected key cell candidate read member
    rcases selected with same | same
    · subst dictionary
      have oldRead : readSubscript before.heap (.reference layout.successors) (.integer key) = some (.reference cell) := by
        simpa only [readSubscript,succFrame] using read
      have alternatives := (laws.1 key cell candidate oldRead).mp member
      by_cases adding : method = .add
      · rw [ite_eq_left adding] at alternatives
        rcases alternatives with point | oldMember
        · rcases point with ⟨atSource,atTarget⟩
          subst candidate
          exact lift target targetSucc
        · exact lift candidate (domain.closed _ (Or.inl rfl) key cell candidate oldRead oldMember)
      · rw [ite_eq_right adding] at alternatives
        exact lift candidate (domain.closed _ (Or.inl rfl) key cell candidate oldRead alternatives.2)
    · subst dictionary
      have oldRead : readSubscript before.heap (.reference layout.predecessors) (.integer key) = some (.reference cell) := by
        simpa only [readSubscript,predFrame] using read
      have alternatives := (laws.2 key cell candidate oldRead).mp member
      by_cases adding : method = .add
      · rw [ite_eq_left adding] at alternatives
        rcases alternatives with point | oldMember
        · rcases point with ⟨atTarget,atSource⟩
          subst candidate
          exact lift source ⟨successor,sourceRead⟩
        · exact lift candidate (domain.closed _ (Or.inr rfl) key cell candidate oldRead oldMember)
      · rw [ite_eq_right adding] at alternatives
        exact lift candidate (domain.closed _ (Or.inr rfl) key cell candidate oldRead alternatives.2)
  · intro a b successor predecessor succRead predRead
    have oldSucc : readSubscript before.heap (.reference layout.successors) (.integer a) = some (.reference successor) := by
      simpa only [readSubscript,succFrame] using succRead
    have oldPred : readSubscript before.heap (.reference layout.predecessors) (.integer b) = some (.reference predecessor) := by
      simpa only [readSubscript,predFrame] using predRead
    rw [laws.1 a successor b oldSucc,laws.2 b predecessor a oldPred,domain.reciprocal oldSucc oldPred]
    by_cases adding : method = .add <;> simp [adding,and_comm,or_comm]

end LNF.Reducible.DfsD3

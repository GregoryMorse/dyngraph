module

public import LNF.Reducible.SourceCallerPairedKeyHistory

public section

/-! Unique mutable graph rows within each dictionary and across dictionaries.
    Fresh-row and other-key facts below come from actual source operations. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

structure SourceCallerGraphRowsUnique (state : OwnedHeap) (layout : SourceRedSeqStateLayout) : Prop where
  successors : ∀ {first second : Int} {cell : Nat},
    readSubscript state.heap (.reference layout.successors) (.integer first) = some (.reference cell) →
    readSubscript state.heap (.reference layout.successors) (.integer second) = some (.reference cell) → first = second
  predecessors : ∀ {first second : Int} {cell : Nat},
    readSubscript state.heap (.reference layout.predecessors) (.integer first) = some (.reference cell) →
    readSubscript state.heap (.reference layout.predecessors) (.integer second) = some (.reference cell) → first = second
  separated : ∀ {first second : Int} {cell : Nat},
    readSubscript state.heap (.reference layout.successors) (.integer first) = some (.reference cell) →
    readSubscript state.heap (.reference layout.predecessors) (.integer second) = some (.reference cell) → False

theorem sourceCallerInsertionRegisterRun_freshRows {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {node : Int}
    (memory : SourceJointCallerMemory before layout) (different : layout.successors ≠ layout.predecessors)
    (run : SourceCallerInsertionRegisterRun layout node before after) :
    ∃ successor predecessor,
      readSubscript after.heap (.reference layout.successors) (.integer node) = some (.reference successor) ∧
      readSubscript after.heap (.reference layout.predecessors) (.integer node) = some (.reference predecessor) ∧
      successor ≠ predecessor ∧
      (∀ dictionary, dictionary = layout.successors ∨ dictionary = layout.predecessors → ∀ key,
        readSubscript before.heap (.reference dictionary) (.integer key) ≠ some (.reference successor)) ∧
      (∀ dictionary, dictionary = layout.successors ∨ dictionary = layout.predecessors → ∀ key,
        readSubscript before.heap (.reference dictionary) (.integer key) ≠ some (.reference predecessor)) := by
  obtain ⟨first,prepared,successor,predecessor,succ,pred,preparedMemory,tail⟩ := sourceCallerInsertionRegisterRun_graphTail memory run
  have succData := sourceGraphCellStore_setData succ
  have predData := sourceGraphCellStore_setData pred
  have firstMemory := sourceJointCallerMemory_graphMutation memory (Or.inl rfl) (.freshEmpty succ)
  obtain ⟨entries,order,typed⟩ := firstMemory.storage.successors.typed
  have dictionarySame := sourceGraphCellStore_otherObject typed different pred
  have succRead : readSubscript prepared.heap (.reference layout.successors) (.integer node) = some (.reference successor) := by
    simpa only [readSubscript,dictionarySame] using succData.1
  have succDictionary := (tail _ _ preparedMemory.storage.successors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
  have predDictionary := (tail _ _ preparedMemory.storage.predecessors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
  have succFresh : before.heap successor = none := by
    cases succ with | store allocate assign => exact allocateOwned_fresh allocate
  have predFresh : first.heap predecessor = none := by
    cases pred with | store allocate assign => exact allocateOwned_fresh allocate
  have oldSets := sourceGraphCellStore_oldSets memory.storage.core.live memory.storage.successors.owned succ
  have oldCell : ∀ dictionary, dictionary = layout.successors ∨ dictionary = layout.predecessors → ∀ key cell,
      readSubscript before.heap (.reference dictionary) (.integer key) = some (.reference cell) →
      ∃ values, before.owners cell = some graphSuccessorRole ∧ before.heap cell = some (.set values) := by
    intro dictionary selected key cell read
    have registry : GraphCellRegistry before dictionary := by
      rcases selected with same | same
      · simpa [same] using memory.storage.successors
      · simpa [same] using memory.storage.predecessors
    obtain ⟨address,values,reference,owned,setTyped⟩ := registry.cells key _ read
    have same : cell = address := Value.reference.inj reference
    exact ⟨values,by simpa [same] using owned,by simpa [same] using setTyped⟩
  refine ⟨successor,predecessor,?_,?_,?_,?_,?_⟩
  · simpa only [readSubscript,succDictionary] using succRead
  · simpa only [readSubscript,predDictionary] using predData.1
  · intro same
    rw [same,predFresh] at succData
    cases succData.2.1
  · intro dictionary selected key read
    obtain ⟨values,owned,setTyped⟩ := oldCell dictionary selected key successor read
    rw [succFresh] at setTyped
    cases setTyped
  · intro dictionary selected key read
    obtain ⟨values,owned,setTyped⟩ := oldCell dictionary selected key predecessor read
    have current := (oldSets predecessor graphSuccessorRole owned rfl).1.trans setTyped
    rw [predFresh] at current
    cases current

theorem sourceCallerGraphRowsUnique_extend {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {node : Int}
    {successor predecessor : Nat} (unique : SourceCallerGraphRowsUnique before layout)
    (succRead : readSubscript after.heap (.reference layout.successors) (.integer node) = some (.reference successor))
    (predRead : readSubscript after.heap (.reference layout.predecessors) (.integer node) = some (.reference predecessor))
    (different : successor ≠ predecessor)
    (succNew : ∀ dictionary, dictionary = layout.successors ∨ dictionary = layout.predecessors → ∀ key,
      readSubscript before.heap (.reference dictionary) (.integer key) ≠ some (.reference successor))
    (predNew : ∀ dictionary, dictionary = layout.successors ∨ dictionary = layout.predecessors → ∀ key,
      readSubscript before.heap (.reference dictionary) (.integer key) ≠ some (.reference predecessor))
    (others : ∀ key, key ≠ node →
      readSubscript after.heap (.reference layout.successors) (.integer key) = readSubscript before.heap (.reference layout.successors) (.integer key) ∧
      readSubscript after.heap (.reference layout.predecessors) (.integer key) = readSubscript before.heap (.reference layout.predecessors) (.integer key)) :
    SourceCallerGraphRowsUnique after layout := by
  constructor
  · intro first second cell firstRead secondRead
    by_cases atFirst : first = node
    · subst first
      by_cases atSecond : second = node
      · exact atSecond.symm
      · have same : cell = successor := Value.reference.inj (Option.some.inj (firstRead.symm.trans succRead))
        exact (succNew layout.successors (Or.inl rfl) second (by simpa [same] using (others second atSecond).1.symm.trans secondRead)).elim
    · by_cases atSecond : second = node
      · subst second
        have same : cell = successor := Value.reference.inj (Option.some.inj (secondRead.symm.trans succRead))
        exact (succNew layout.successors (Or.inl rfl) first (by simpa [same] using (others first atFirst).1.symm.trans firstRead)).elim
      · exact unique.successors ((others first atFirst).1.symm.trans firstRead) ((others second atSecond).1.symm.trans secondRead)
  · intro first second cell firstRead secondRead
    by_cases atFirst : first = node
    · subst first
      by_cases atSecond : second = node
      · exact atSecond.symm
      · have same : cell = predecessor := Value.reference.inj (Option.some.inj (firstRead.symm.trans predRead))
        exact (predNew layout.predecessors (Or.inr rfl) second (by simpa [same] using (others second atSecond).2.symm.trans secondRead)).elim
    · by_cases atSecond : second = node
      · subst second
        have same : cell = predecessor := Value.reference.inj (Option.some.inj (secondRead.symm.trans predRead))
        exact (predNew layout.predecessors (Or.inr rfl) first (by simpa [same] using (others first atFirst).2.symm.trans firstRead)).elim
      · exact unique.predecessors ((others first atFirst).2.symm.trans firstRead) ((others second atSecond).2.symm.trans secondRead)
  · intro first second cell firstRead secondRead
    by_cases atFirst : first = node
    · subst first
      have sameSucc : cell = successor := Value.reference.inj (Option.some.inj (firstRead.symm.trans succRead))
      by_cases atSecond : second = node
      · subst second
        have samePred : cell = predecessor := Value.reference.inj (Option.some.inj (secondRead.symm.trans predRead))
        exact different (sameSucc.symm.trans samePred)
      · exact succNew layout.predecessors (Or.inr rfl) second (by simpa [sameSucc] using (others second atSecond).2.symm.trans secondRead)
    · by_cases atSecond : second = node
      · subst second
        have same : cell = predecessor := Value.reference.inj (Option.some.inj (secondRead.symm.trans predRead))
        exact predNew layout.successors (Or.inl rfl) first (by simpa [same] using (others first atFirst).1.symm.trans firstRead)
      · exact unique.separated ((others first atFirst).1.symm.trans firstRead) ((others second atSecond).2.symm.trans secondRead)

end LNF.Reducible.DfsD3

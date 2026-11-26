module

public import LNF.Reducible.SourceCallerGraphRowHistory

public section

/-! Ordinary paired graph domain over ALL integer rows: canonical integer
    sets, keys closed under membership and reciprocal successor/predecessor
    edges. Metadata is separate; actual callers must derive this domain. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

structure SourceCallerGraphDomain (state : OwnedHeap) (layout : SourceRedSeqStateLayout) : Prop where
  paired : SourceCallerPairedKeys state layout
  unique : SourceCallerGraphRowsUnique state layout
  rows : ∀ dictionary, dictionary = layout.successors ∨ dictionary = layout.predecessors → ∀ key cell,
    readSubscript state.heap (.reference dictionary) (.integer key) = some (.reference cell) →
    ∃ values : List Int, values.Nodup ∧ state.heap cell = some (.set (values.map Value.integer))
  closed : ∀ dictionary, dictionary = layout.successors ∨ dictionary = layout.predecessors → ∀ key cell candidate,
    readSubscript state.heap (.reference dictionary) (.integer key) = some (.reference cell) →
    nativeSetMembers state.heap cell candidate →
    ∃ target, readSubscript state.heap (.reference layout.successors) (.integer candidate) = some (.reference target)
  reciprocal : ∀ {source target : Int} {successor predecessor : Nat},
    readSubscript state.heap (.reference layout.successors) (.integer source) = some (.reference successor) →
    readSubscript state.heap (.reference layout.predecessors) (.integer target) = some (.reference predecessor) →
    (nativeSetMembers state.heap successor target ↔ nativeSetMembers state.heap predecessor source)

theorem graphCellRegistry_referenceData {state : OwnedHeap} {dictionary cell : Nat} {key : Int}
    (registry : GraphCellRegistry state dictionary)
    (read : readSubscript state.heap (.reference dictionary) (.integer key) = some (.reference cell)) :
    ∃ values, state.owners cell = some graphSuccessorRole ∧ state.heap cell = some (.set values) := by
  obtain ⟨address,values,reference,owned,typed⟩ := registry.cells key _ read
  have same : cell = address := Value.reference.inj reference
  exact ⟨values,by simpa [same] using owned,by simpa [same] using typed⟩

theorem graphCellRegistry_keyReference {state : OwnedHeap} {dictionary : Nat} {key : Int}
    (registry : GraphCellRegistry state dictionary) (present : sourceGraphKeyContains state.heap dictionary key = some true) :
    ∃ cell, readSubscript state.heap (.reference dictionary) (.integer key) = some (.reference cell) := by
  obtain ⟨entries,order,typed⟩ := registry.typed
  cases entry : entries key with
  | none => simp [sourceGraphKeyContains,typed,entry] at present
  | some value =>
    have read : readSubscript state.heap (.reference dictionary) (.integer key) = some value := by simp [readSubscript,typed,entry]
    obtain ⟨cell,values,reference,owned,setTyped⟩ := registry.cells key value read
    exact ⟨cell,by simpa [reference] using read⟩

theorem sourceGraphKeyContains_false_read {heap : Heap} {dictionary : Nat} {key : Int}
    (typed : ∃ entries order, heap dictionary = some (.dictionary entries order))
    (absent : sourceGraphKeyContains heap dictionary key = some false) :
    readSubscript heap (.reference dictionary) (.integer key) = none := by
  obtain ⟨entries,order,actual⟩ := typed
  cases entry : entries key with
  | none => simp [readSubscript,actual,entry]
  | some value => simp [sourceGraphKeyContains,actual,entry] at absent

theorem sourceCallerGraphReference_owned {state : OwnedHeap} {layout : SourceRedSeqStateLayout} {dictionary cell : Nat} {key : Int}
    (memory : SourceJointCallerMemory state layout) (selected : dictionary = layout.successors ∨ dictionary = layout.predecessors)
    (read : readSubscript state.heap (.reference dictionary) (.integer key) = some (.reference cell)) :
    state.owners cell = some graphSuccessorRole := by
  rcases selected with same | same
  · subst dictionary; exact (graphCellRegistry_referenceData memory.storage.successors read).choose_spec.1
  · subst dictionary; exact (graphCellRegistry_referenceData memory.storage.predecessors read).choose_spec.1

theorem sourceNativeGraphSetRun_intUnique {heap after : Heap} {address : Nat} {values : List Int}
    {method : NativeGraphSetMethod} {receiver : Value} {value : Int}
    (typed : heap address = some (.set (values.map Value.integer))) (unique : values.Nodup)
    (run : SourceNativeGraphSetRun method heap receiver value after) :
    ∃ next : List Int, next.Nodup ∧ after address = some (.set (next.map Value.integer)) := by
  obtain ⟨actual,previous,current,reference,oldTyped,nextTyped,oldUnique,nextUnique,members⟩ := sourceNativeGraphSetRun_membership run
  by_cases same : address = actual
  · subst actual; exact ⟨current,nextUnique,nextTyped⟩
  · rw [reference] at run
    exact ⟨values,unique,(sourceNativeGraphSetRun_addressFrame same run).trans typed⟩

theorem sourceCallerEdgeRun_intUnique {before after : OwnedHeap} {address : Nat} {values : List Int}
    {method : NativeGraphSetMethod} {succ pred : Nat} {source target : Int}
    (typed : before.heap address = some (.set (values.map Value.integer))) (unique : values.Nodup)
    (run : SourceCallerEdgeRun method succ pred source target before after) :
    ∃ next : List Int, next.Nodup ∧ after.heap address = some (.set (next.map Value.integer)) := by
  cases run with
  | edit successorRead successorCall predecessorRead predecessorCall =>
    obtain ⟨middleValues,middleUnique,middleTyped⟩ := sourceNativeGraphSetRun_intUnique typed unique successorCall
    exact sourceNativeGraphSetRun_intUnique middleTyped middleUnique predecessorCall

theorem graphPayloadFrame_callerGraphDomain {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    (memory : SourceJointCallerMemory before layout) (domain : SourceCallerGraphDomain before layout)
    (frame : GraphPayloadFrame before after) : SourceCallerGraphDomain after layout := by
  have succFrame := (frame _ _ memory.storage.successors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
  have predFrame := (frame _ _ memory.storage.predecessors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
  have dictionaryFrame : ∀ dictionary, dictionary = layout.successors ∨ dictionary = layout.predecessors → after.heap dictionary = before.heap dictionary := by
    intro dictionary selected
    rcases selected with same | same
    · simpa [same] using succFrame
    · simpa [same] using predFrame
  have setFrame : ∀ dictionary, dictionary = layout.successors ∨ dictionary = layout.predecessors → ∀ key cell,
      readSubscript before.heap (.reference dictionary) (.integer key) = some (.reference cell) → after.heap cell = before.heap cell := by
    intro dictionary selected key cell read
    exact (frame _ _ (sourceCallerGraphReference_owned memory selected read) (by simp [GraphPayloadRegion,graphSuccessorRole])).1
  refine ⟨graphPayloadFrame_callerPairedKeys memory domain.paired frame,graphPayloadFrame_callerGraphRowsUnique memory domain.unique frame,?_,?_,?_⟩
  · intro dictionary selected key cell read
    have oldRead : readSubscript before.heap (.reference dictionary) (.integer key) = some (.reference cell) := by
      simpa only [readSubscript,dictionaryFrame dictionary selected] using read
    obtain ⟨values,unique,typed⟩ := domain.rows dictionary selected key cell oldRead
    exact ⟨values,unique,(setFrame dictionary selected key cell oldRead).trans typed⟩
  · intro dictionary selected key cell candidate read member
    have oldRead : readSubscript before.heap (.reference dictionary) (.integer key) = some (.reference cell) := by
      simpa only [readSubscript,dictionaryFrame dictionary selected] using read
    have oldMember : nativeSetMembers before.heap cell candidate := by
      simpa only [nativeSetMembers,nativeIntSetContains,setFrame dictionary selected key cell oldRead] using member
    obtain ⟨target,targetRead⟩ := domain.closed dictionary selected key cell candidate oldRead oldMember
    exact ⟨target,by simpa only [readSubscript,succFrame] using targetRead⟩
  · intro source target successor predecessor succRead predRead
    have oldSucc : readSubscript before.heap (.reference layout.successors) (.integer source) = some (.reference successor) := by
      simpa only [readSubscript,succFrame] using succRead
    have oldPred : readSubscript before.heap (.reference layout.predecessors) (.integer target) = some (.reference predecessor) := by
      simpa only [readSubscript,predFrame] using predRead
    simpa only [nativeSetMembers,nativeIntSetContains,setFrame _ (Or.inl rfl) _ _ oldSucc,setFrame _ (Or.inr rfl) _ _ oldPred] using domain.reciprocal oldSucc oldPred

end LNF.Reducible.DfsD3

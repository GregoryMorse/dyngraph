module

public import LNF.Reducible.SourceUfSweepDisjointSetSeed

public section

/-! Initial DSU rows follow the actual constructor loop. Repeated input keys
    are allowed; the last allocated item for a key is its final forest entry. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def UfInitialItemReads (heap : Heap) (key : Int) (item : Nat) : Prop :=
  readAttribute heap (.reference item) "value" = some (.integer key) ∧
  readAttribute heap (.reference item) "parent" = some (.reference item) ∧
  readAttribute heap (.reference item) "rank" = some (.integer 0)

private theorem item_reads {before after : OwnedHeap} {key : Int} {item : Nat}
    (run : SourceOfflineDsuItemRun key item before after) : UfInitialItemReads after.heap key item := by
  cases run with
  | item allocate value parent rank =>
    simp only [UfInitialItemReads,ufAttributeAssign_read rank,ufAttributeAssign_read parent,
      ufAttributeAssign_read value]
    simp

private theorem item_frame {before after : Heap} {key : Int} {item : Nat}
    (frame : ExistingObjectFrame before after) (reads : UfInitialItemReads before key item) :
    UfInitialItemReads after key item := by
  obtain ⟨entries,order,typed⟩ := ufReadAttribute_beforeType reads.1
  simpa only [UfInitialItemReads,existingObjects_attribute frame typed] using reads

private theorem item_write {before after : Heap} {key index : Int} {item : Nat}
    {receiver value : Value} (write : dictionaryWrite before receiver index value = some after)
    (reads : UfInitialItemReads before key item) : UfInitialItemReads after key item := by
  simpa only [UfInitialItemReads,dictionaryWrite_attribute_read _ _ _ _ _ _ _ write] using reads

private theorem init_rows {before after : OwnedHeap} {self : Nat} {keys : List Int}
    (run : SourceOfflineDsuInitItemsRun self keys before after) :
    ∀ {forest : Nat} {entries : Int → Option Value} {order : List Int},
    readAttribute before.heap (.reference self) "djs_forest" = some (.reference forest) →
    before.heap forest = some (.dictionary entries order) →
    (∀ key value, entries key = some value →
      ∃ item, value = .reference item ∧ UfInitialItemReads before.heap key item) →
    ∃ finalEntries finalOrder, after.heap forest = some (.dictionary finalEntries finalOrder) ∧
      (∀ key, finalEntries key = none ↔ key ∉ keys ∧ entries key = none) ∧
      (∀ key value, finalEntries key = some value →
        ∃ item, value = .reference item ∧ UfInitialItemReads after.heap key item) := by
  induction run with
  | done =>
    intro forest entries order field typed valid
    exact ⟨entries,order,typed,by simp,valid⟩
  | @next key rest item forestAddress before made after written makeItem forestRead write tail ih =>
    intro forest entries order field typed valid
    have frame := sourceOfflineDsuItemRun_existingFrame makeItem
    obtain ⟨selfEntries,selfOrder,selfTyped⟩ := ufReadAttribute_beforeType field
    have fieldMade := (existingObjects_attribute frame selfTyped "djs_forest").trans field
    have forestEqual : forestAddress = forest := by
      simpa [sourceOfflineDsuForest,fieldMade] using forestRead.symm
    subst forestAddress
    have madeTyped := (frame _ _ typed).trans typed
    have writtenTyped := dictionaryWrite_dictionary _ _ _ _ _ _ _ madeTyped write
    have nextField := (dictionaryWrite_attribute_read _ _ _ _ _ _ _ write).trans fieldMade
    have nextValid : ∀ index value,
        (if index = key then some (.reference item) else entries index) = some value →
        ∃ target, value = .reference target ∧ UfInitialItemReads written index target := by
      intro index value read
      by_cases same : index = key
      · subst index
        have equal : value = .reference item := by simpa using read.symm
        subst value
        exact ⟨item,rfl,item_write write (item_reads makeItem)⟩
      · obtain ⟨target,equal,reads⟩ := valid index value (by simpa [same] using read)
        exact ⟨target,equal,item_write write (item_frame frame reads)⟩
    obtain ⟨finalEntries,finalOrder,finalTyped,absent,finalValid⟩ :=
      ih nextField writtenTyped nextValid
    refine ⟨finalEntries,finalOrder,finalTyped,?_,finalValid⟩
    intro index
    rw [absent]
    by_cases same : index = key <;> simp [same,List.mem_cons]

private theorem constructor_rows {before after : OwnedHeap} {self forest : Nat} {keys : List Int}
    (run : SourceOfflineDsuConstructorRun self forest keys before after) :
    ∃ entries order, after.heap forest = some (.dictionary entries order) ∧
      (∀ key, entries key = none ↔ key ∉ keys) ∧
      (∀ key value, entries key = some value →
        ∃ item, value = .reference item ∧ UfInitialItemReads after.heap key item) := by
  cases run with
  | @create allocated empty assigned after allocate dictionary assign items =>
    have emptyTyped := (allocateOwned_new_role dictionary).2
    have assignedTyped := (ufAttributeAssign_dictionaryFrame emptyTyped assign).trans emptyTyped
    have field : readAttribute assigned.heap (.reference self) "djs_forest" = some (.reference forest) := by
      rw [ufAttributeAssign_read assign "djs_forest"]
      rfl
    obtain ⟨entries,order,typed,absent,valid⟩ :=
      init_rows items field assignedTyped (by intro key value read; cases read)
    exact ⟨entries,order,typed,by simpa using absent,valid⟩

theorem sourceUfSweep_disjointSetRows {before after : OwnedHeap} {pred self forest : Nat}
    (run : SourceUfSweepDsuCallRun pred self forest before after) :
    ∃ predEntries keys entries order,
      before.heap pred = some (.dictionary predEntries keys) ∧
      after.heap forest = some (.dictionary entries order) ∧
      (∀ key, entries key = none ↔ key ∉ keys) ∧
      (∀ key value, entries key = some value →
        ∃ item, value = .reference item ∧ UfInitialItemReads after.heap key item) := by
  cases run with
  | call keysRead constructor =>
    obtain ⟨entries,order,typed,absent,valid⟩ := constructor_rows constructor
    exact ⟨_,_,entries,order,keysRead,typed,absent,valid⟩

end LNF.Reducible.DfsD3

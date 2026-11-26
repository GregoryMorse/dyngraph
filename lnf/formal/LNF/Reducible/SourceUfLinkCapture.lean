module

public import LNF.Reducible.SourceOfflineDsuOperations
import LNF.Reducible.SourceDfsSnapshotRun

public section

/-! Necessary source dependency of prepared UF rejection rollback: literal
    forest.values() capture of (item,item.parent,item.rank). Native dictionary
    order is ordinary BEFORE data. Each tuple/list write is derived; no saved
    result or AFTER frame is an input. No physical interpreter/cost theorem. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

structure UfSavedLink where
  key : Int -- ghost iteration key; absent from the source tuple
  row : Nat
  item : Nat
  parent : Nat
  rank : Int

@[expose] def ufSavedLinkValues (link : UfSavedLink) : List Value :=
  [.reference link.item, .reference link.parent, .integer link.rank]

@[expose] def UfSavedLinksContents (heap : Heap) (links : List UfSavedLink) : Prop :=
  ∀ link, link ∈ links → heap link.row = some (.array (ufSavedLinkValues link))

@[expose] def UfCapturedLinksReads (heap : Heap) (links : List UfSavedLink) : Prop :=
  ∀ link, link ∈ links → sourceOfflineDsuParent heap link.item = some link.parent ∧
    sourceOfflineDsuRank heap link.item = some link.rank

theorem ufDsuParent_existingFrame {before after : Heap} {item parent : Nat}
    (frame : ExistingObjectFrame before after)
    (read : sourceOfflineDsuParent before item = some parent) :
    sourceOfflineDsuParent after item = some parent := by
  cases typed : before item <;> simp [sourceOfflineDsuParent, readAttribute, typed] at read
  rename_i object
  cases object <;> simp at read
  simpa [sourceOfflineDsuParent, readAttribute, (frame _ _ typed).trans typed] using read

theorem ufDsuRank_existingFrame {before after : Heap} {item : Nat} {rank : Int}
    (frame : ExistingObjectFrame before after)
    (read : sourceOfflineDsuRank before item = some rank) :
    sourceOfflineDsuRank after item = some rank := by
  cases typed : before item <;> simp [sourceOfflineDsuRank, readAttribute, typed] at read
  rename_i object
  cases object <;> simp at read
  simpa [sourceOfflineDsuRank, readAttribute, (frame _ _ typed).trans typed] using read

theorem ufAttribute_allocateArray {before after : OwnedHeap} {address : Nat} {values : List Value} {role : StorageRole}
    (run : allocateOwned before address role (.array values) = some after) :
    ∀ receiver name, readAttribute after.heap receiver name = readAttribute before.heap receiver name := by
  obtain ⟨heap,owners⟩ := allocateOwned_result run
  have fresh := allocateOwned_fresh run
  intro receiver name
  cases receiver <;> simp only [readAttribute]
  rename_i current
  by_cases same : current = address
  · subst current; simp [heap,replaceObject,fresh]
  · simp [heap,replaceObject,same]

theorem ufArrayAppend_other {heap after : Heap} {list address : Nat} {value : Value}
    (different : address ≠ list)
    (run : arrayAppend heap (.reference list) value = some after) : after address = heap address := by
  cases typed : heap list <;> simp [arrayAppend,typed] at run
  rename_i object
  cases object <;> simp at run
  rw [← run]
  exact replaceObject_other _ _ _ _ different

inductive SourceUfLinkCaptureLoop (forest list : Nat) :
    List Int → OwnedHeap → List UfSavedLink → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceUfLinkCaptureLoop forest list [] state [] state
  | next {key : Int} {keys : List Int} {link : UfSavedLink} {links : List UfSavedLink}
      {before allocated after : OwnedHeap} {appended : Heap}
      (keyEqual : link.key = key)
      (item : readSubscript before.heap (.reference forest) (.integer key) = some (.reference link.item))
      (parent : sourceOfflineDsuParent before.heap link.item = some link.parent)
      (rank : sourceOfflineDsuRank before.heap link.item = some link.rank)
      (tuple : allocateOwned before link.row (.privateStorage 91) (.array (ufSavedLinkValues link)) = some allocated)
      (append : arrayAppend allocated.heap (.reference list) (.reference link.row) = some appended)
      (tail : SourceUfLinkCaptureLoop forest list keys ⟨appended,allocated.owners⟩ links after) :
      SourceUfLinkCaptureLoop forest list (key::keys) before (link::links) after

-- The loop's accumulator is new; every other existing object is framed.
theorem sourceUfLinkCaptureLoop_objectFrame {before after : OwnedHeap} {forest list : Nat}
    {keys : List Int} {links : List UfSavedLink} {address : Nat} {object : Object}
    (typed : before.heap address = some object) (different : address ≠ list)
    (run : SourceUfLinkCaptureLoop forest list keys before links after) :
    after.heap address = before.heap address := by
  induction run with
  | done => rfl
  | next keyEqual item parent rank tuple append tail ih =>
    have first := allocateOwned_existingObjects tuple _ _ typed
    have second := ufArrayAppend_other different append
    exact (ih (second.trans (first.trans typed))).trans (second.trans first)

theorem sourceUfLinkCaptureLoop_attributes {before after : OwnedHeap} {forest list item : Nat}
    {keys : List Int} {links : List UfSavedLink} {entries : String → Option Value} {order : List String}
    (typed : before.heap item = some (.attributes entries order))
    (run : SourceUfLinkCaptureLoop forest list keys before links after) :
    after.heap item = before.heap item := by
  induction run with
  | done => rfl
  | next keyEqual read parent rank tuple append tail ih =>
    have first := allocateOwned_existingObjects tuple _ _ typed
    have second := arrayMutation_attributes _ _ (arrayAppend_mutation _ _ _ _ append) _ _ _ (first.trans typed)
    exact (ih (second.trans (first.trans typed))).trans (second.trans first)

theorem sourceUfLinkCaptureLoop_attributeReads {before after : OwnedHeap} {forest list : Nat}
    {keys : List Int} {links : List UfSavedLink}
    (run : SourceUfLinkCaptureLoop forest list keys before links after) :
    ∀ receiver name, readAttribute after.heap receiver name = readAttribute before.heap receiver name := by
  induction run with
  | done => intro _ _; rfl
  | next keyEqual item parent rank tuple append tail ih =>
    intro receiver name
    exact (ih receiver name).trans ((arrayMutation_attribute_read _ _
      (arrayAppend_mutation _ _ _ _ append) receiver name).trans (ufAttribute_allocateArray tuple receiver name))

theorem sourceUfLinkCaptureLoop_capturedReads {before after : OwnedHeap} {forest list : Nat}
    {keys : List Int} {links : List UfSavedLink}
    (run : SourceUfLinkCaptureLoop forest list keys before links after) :
    UfCapturedLinksReads before.heap links := by
  induction run with
  | done => intro link member; cases member
  | @next key keys captured links before allocated after appended keyEqual item parent rank tuple append tail ih =>
    intro link member
    rcases List.mem_cons.mp member with same | member
    · subst link; exact ⟨parent,rank⟩
    · have reads := ih link member
      have frame : ∀ receiver name, readAttribute appended receiver name = readAttribute before.heap receiver name := by
        intro receiver name
        exact (arrayMutation_attribute_read _ _ (arrayAppend_mutation _ _ _ _ append) receiver name).trans
          (ufAttribute_allocateArray tuple receiver name)
      exact ⟨by simpa only [sourceOfflineDsuParent,frame] using reads.1,
        by simpa only [sourceOfflineDsuRank,frame] using reads.2⟩

theorem sourceUfLinkCaptureLoop_keys {before after : OwnedHeap} {forest list : Nat}
    {keys : List Int} {links : List UfSavedLink}
    (run : SourceUfLinkCaptureLoop forest list keys before links after) : links.map UfSavedLink.key = keys := by
  induction run with
  | done => rfl
  | next keyEqual item parent rank tuple append tail ih => simp [keyEqual,ih]

theorem sourceUfLinkCaptureLoop_contents {before after : OwnedHeap} {forest list : Nat}
    {keys : List Int} {links : List UfSavedLink} {values : List Value}
    (typed : before.heap list = some (.array values))
    (run : SourceUfLinkCaptureLoop forest list keys before links after) :
    after.heap list = some (.array (values ++ links.map (fun link => .reference link.row))) ∧
      UfSavedLinksContents after.heap links := by
  induction run generalizing values with
  | done => exact ⟨by simpa using typed,by intro link member; cases member⟩
  | @next key keys link links before allocated after appended keyEqual item parent rank tuple append tail ih =>
    have current := (allocateOwned_existingObjects tuple _ _ typed).trans typed
    have appendedResult := arrayAppend_result current append
    have currentList : appended list = some (.array (values ++ [.reference link.row])) := by
      rw [appendedResult]; exact replaceObject_at _ _ _
    have rest := ih currentList
    have different : link.row ≠ list := by
      intro same; rw [← same,allocateOwned_fresh tuple] at typed; cases typed
    have rowNow : appended link.row = some (.array (ufSavedLinkValues link)) :=
      (ufArrayAppend_other different append).trans (allocateOwned_new_role tuple).2
    have rowFinal := (sourceUfLinkCaptureLoop_objectFrame rowNow different tail).trans rowNow
    refine ⟨?_,?_⟩
    · simpa [List.append_assoc] using rest.1
    · intro value member
      rcases List.mem_cons.mp member with same | member
      · subst value; exact rowFinal
      · exact rest.2 value member

inductive SourceUfLinksCaptureRun (forest list : Nat) (before : OwnedHeap) : List UfSavedLink → OwnedHeap → Prop where
  | capture {entries : Int → Option Value} {order : List Int} {allocated after : OwnedHeap} {links : List UfSavedLink}
      (values : before.heap forest = some (.dictionary entries order))
      (listAllocation : allocateOwned before list (.privateStorage 90) (.array []) = some allocated)
      (loop : SourceUfLinkCaptureLoop forest list order allocated links after) :
      SourceUfLinksCaptureRun forest list before links after

theorem sourceUfLinksCapture_existingFrame {before after : OwnedHeap} {forest list : Nat} {links : List UfSavedLink}
    (run : SourceUfLinksCaptureRun forest list before links after) : ExistingObjectFrame before.heap after.heap := by
  cases run with
  | capture values listAllocation loop =>
    intro address object typed
    have different : address ≠ list := by intro same; rw [same,allocateOwned_fresh listAllocation] at typed; cases typed
    have first := allocateOwned_existingObjects listAllocation _ _ typed
    exact (sourceUfLinkCaptureLoop_objectFrame (first.trans typed) different loop).trans first

theorem sourceUfLinksCapture_contents {before after : OwnedHeap} {forest list : Nat} {links : List UfSavedLink}
    (run : SourceUfLinksCaptureRun forest list before links after) :
    after.heap list = some (.array (links.map (fun link => .reference link.row))) ∧ UfSavedLinksContents after.heap links := by
  cases run with
  | capture values listAllocation loop =>
    simpa using sourceUfLinkCaptureLoop_contents (allocateOwned_new_role listAllocation).2 loop

theorem sourceUfLinksCapture_reads {before after : OwnedHeap} {forest list : Nat} {links : List UfSavedLink}
    (run : SourceUfLinksCaptureRun forest list before links after) : UfCapturedLinksReads before.heap links := by
  cases run with
  | capture values listAllocation loop =>
    have reads := sourceUfLinkCaptureLoop_capturedReads loop
    intro link member
    have current := reads link member
    have frame := ufAttribute_allocateArray listAllocation
    exact ⟨by simpa only [sourceOfflineDsuParent,frame] using current.1,
      by simpa only [sourceOfflineDsuRank,frame] using current.2⟩

theorem sourceUfLinksCapture_keys {before after : OwnedHeap} {forest list : Nat} {links : List UfSavedLink}
    {entries : Int → Option Value} {order : List Int}
    (typed : before.heap forest = some (.dictionary entries order))
    (run : SourceUfLinksCaptureRun forest list before links after) : links.map UfSavedLink.key = order := by
  cases run with
  | capture values listAllocation loop =>
    have equal := Object.dictionary.inj (Option.some.inj (values.symm.trans typed))
    simpa [equal.2] using sourceUfLinkCaptureLoop_keys loop


@[expose] def UfCapturedForestRefs (heap : Heap) (forest : Nat) (links : List UfSavedLink) : Prop :=
  ∀ link, link ∈ links → readSubscript heap (.reference forest) (.integer link.key) = some (.reference link.item)

theorem sourceUfLinkCaptureLoop_dictionaryFrame {before after : OwnedHeap} {forest list address : Nat}
    {keys : List Int} {links : List UfSavedLink} {entries : Int → Option Value} {order : List Int}
    (typed : before.heap address = some (.dictionary entries order))
    (run : SourceUfLinkCaptureLoop forest list keys before links after) : after.heap address = before.heap address := by
  induction run with
  | done => rfl
  | next keyEqual item parent rank tuple append tail ih =>
    have first := allocateOwned_existingObjects tuple _ _ typed
    have second := arrayMutation_dictionary _ _ (arrayAppend_mutation _ _ _ _ append) _ _ _ (first.trans typed)
    exact (ih (second.trans (first.trans typed))).trans (second.trans first)

theorem sourceUfLinkCaptureLoop_forestRefs {before after : OwnedHeap} {forest list : Nat}
    {keys : List Int} {links : List UfSavedLink} {entries : Int → Option Value} {order : List Int}
    (typed : before.heap forest = some (.dictionary entries order))
    (run : SourceUfLinkCaptureLoop forest list keys before links after) : UfCapturedForestRefs before.heap forest links := by
  induction run with
  | done => intro link member; cases member
  | @next key keys first links before allocated after appended keyEqual item parent rank tuple append tail ih =>
    have one := allocateOwned_existingObjects tuple _ _ typed
    have two := arrayMutation_dictionary _ _ (arrayAppend_mutation _ _ _ _ append) _ _ _ (one.trans typed)
    have nextTyped := two.trans (one.trans typed)
    have rest := ih nextTyped
    intro link member
    rcases List.mem_cons.mp member with same | member
    · subst link; simpa [keyEqual] using item
    · simpa only [readSubscript,nextTyped,typed] using rest link member

theorem sourceUfLinksCapture_forestRefs {before after : OwnedHeap} {forest list : Nat} {links : List UfSavedLink}
    (run : SourceUfLinksCaptureRun forest list before links after) : UfCapturedForestRefs before.heap forest links := by
  cases run with
  | capture values listAllocation loop =>
    have current := (allocateOwned_existingObjects listAllocation _ _ values).trans values
    have refs := sourceUfLinkCaptureLoop_forestRefs current loop
    intro link member
    simpa only [readSubscript,current,values] using refs link member

theorem sourceUfLinksCapture_coversForest {before after : OwnedHeap} {forest list : Nat} {links : List UfSavedLink}
    {entries : Int → Option Value} {order : List Int} {key : Int} {item : Nat}
    (typed : before.heap forest = some (.dictionary entries order))
    (complete : ∀ key, entries key ≠ none → key ∈ order)
    (entry : entries key = some (.reference item))
    (run : SourceUfLinksCaptureRun forest list before links after) :
    ∃ link, link ∈ links ∧ link.key = key ∧ link.item = item := by
  have member : key ∈ order := complete key (by rw [entry]; intro h; cases h)
  rw [← sourceUfLinksCapture_keys typed run] at member
  obtain ⟨link,inList,equal⟩ := List.mem_map.mp member
  have read := sourceUfLinksCapture_forestRefs run link inList
  have itemEqual : link.item = item := by
    have values : some (Value.reference link.item) = some (Value.reference item) :=
      read.symm.trans (by simp [readSubscript,typed,equal,entry])
    exact Value.reference.inj (Option.some.inj values)
  exact ⟨link,inList,equal,itemEqual⟩

end LNF.Reducible.DfsD3

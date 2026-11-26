module

public import LNF.Reducible.SourceDeletionSelectorControlLabels

public section

/-! Optional semantic frame controls originate in actual six-field objects.
    Same-frame writes and source-produced object frames transport these reads. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

@[expose] def FrameControlReads (label : N → Int) (heap : Heap) (frame : Nat) : Prop :=
  ∀ name, name = "trigger" ∨ name = "r" →
    ∃ node : Option N, stringKeyRead heap (.reference frame) name = some (sourceNodeValue label node)

theorem frameControlReads_objectFrame {label : N → Int} {before after : Heap} {frame : Nat}
    (memory : FrameControlReads label before frame) (effect : after frame = before frame) : FrameControlReads label after frame := by
  intro name member
  obtain ⟨node,read⟩ := memory name member
  exact ⟨node,by simpa only [stringKeyRead,effect] using read⟩

theorem frameControlReads_stringWrite {label : N → Int} {before after : Heap} {frame : Nat} {key : String} {value : Value}
    (memory : FrameControlReads label before frame)
    (assigned : key = "trigger" ∨ key = "r" → ∃ node : Option N, value = sourceNodeValue label node)
    (run : stringKeyWrite before (.reference frame) key value = some after) : FrameControlReads label after frame := by
  obtain ⟨entries,order,typed⟩ := stringKeyWrite_beforeType run
  intro name member
  rw [stringKeyWrite_at typed run name]
  by_cases same : name = key
  · obtain ⟨node,labelled⟩ := assigned (by simpa only [← same] using member)
    exact ⟨node,by simp [same,labelled]⟩
  · obtain ⟨node,read⟩ := memory name member
    exact ⟨node,by simpa [same,stringKeyRead,typed] using read⟩

theorem frameControlReads_optional {label : N → Int} {heap : Heap} {frame : Nat} {name : String} {raw : Option Int}
    (memory : FrameControlReads label heap frame) (member : name = "trigger" ∨ name = "r")
    (read : deletionFrameOptional heap frame name = some raw) : ∃ node : Option N, raw = node.map label := by
  obtain ⟨node,labelled⟩ := memory name member
  refine ⟨node,?_⟩
  cases node <;> simpa [deletionFrameOptional,labelled,deletionOptionalInt,sourceNodeValue] using read.symm

theorem sourceDeletionInitialStack_controlReads {before after : OwnedHeap} {frame stack : Nat} {label : N → Int}
    {node : Int} {trigger root : Option N}
    (run : SourceDeletionInitialStackRun node (trigger.map label) (root.map label) before frame stack after) :
    FrameControlReads label after.heap frame := by
  cases run with
  | start allocateFrame allocateStack =>
    have typed := (allocateOwned_new_role allocateFrame).2
    have frame := allocateOwned_existingObjects allocateStack _ _ typed
    intro name member
    rcases member with rfl | rfl
    · refine ⟨trigger,?_⟩
      cases trigger <;> simp [stringKeyRead,frame,typed,deletionFrameObject,deletionOptionalValue,sourceNodeValue]
    · refine ⟨root,?_⟩
      cases root <;> simp [stringKeyRead,frame,typed,deletionFrameObject,deletionOptionalValue,sourceNodeValue]

theorem frameControlReads_typed {label : N → Int} {heap : Heap} {frame : Nat}
    (memory : FrameControlReads label heap frame) : ∃ entries order, heap frame = some (.attributes entries order) := by
  obtain ⟨node,read⟩ := memory "trigger" (Or.inl rfl)
  cases typed : heap frame <;> simp [stringKeyRead,typed] at read
  rename_i object
  cases object <;> try simp at read
  exact ⟨_,_,rfl⟩

theorem sourceDeletionPush_controlReads {before after : OwnedHeap} {frame stack : Nat} {label : N → Int}
    {node : Int} {trigger root : Option N}
    (run : SourceDeletionPushRun stack node (trigger.map label) (root.map label) before frame after) :
    FrameControlReads label after.heap frame := by
  cases run with
  | push allocate append =>
    have typed := (allocateOwned_new_role allocate).2
    have frame := arrayMutation_attributes _ _ (arrayAppend_mutation _ _ _ _ append) _ _ _ typed
    intro name member
    rcases member with rfl | rfl
    · refine ⟨trigger,?_⟩
      cases trigger <;> simp [stringKeyRead,frame,typed,deletionFrameObject,deletionOptionalValue,sourceNodeValue]
    · refine ⟨root,?_⟩
      cases root <;> simp [stringKeyRead,frame,typed,deletionFrameObject,deletionOptionalValue,sourceNodeValue]

end LNF.Reducible.DfsD3

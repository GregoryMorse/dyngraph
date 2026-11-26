module
public import SelfcorePhysicalReverseNodeTagPort

@[expose] public section

/-! Whole source reverse codes with unrestricted actual row tags. Histograms
are recovered uniquely, while every guarded matrix and complete retained-row
continuation is preserved by both recursive inverse maps. -/
namespace ReducibleFlow.Formal
open Classical

noncomputable def SelfcorePhysicalTaggedReverseCode : (frames : List (List Nat × Nat)) →
    (D : Type) → FiniteListing D → (D → Fin frames.length) → Type
  | [],_D,_rows,_assignment => Unit
  | entry::rest,D,rows,assignment =>
    (tag : Fin (entry.1.headD 0) → Fin (rest.length+1)) ×
      (_matrix : {_matrix : ExitLiftEdges (Fin entry.2) (Sum D (Fin (entry.1.headD 0)))
        (fun a => ¬ (Sum.elim assignment tag a).val<rest.length) //
        standaloneValidHeaderSelfcoreReverseGuard rest
          (selectionSize (sumListing rows (finListing (entry.1.headD 0))).elements
            (fun a => (Sum.elim assignment tag a).val<rest.length))=true}) ×
      SelfcorePhysicalTaggedReverseCode rest _
        (selfcorePhysicalReverseRetainedRows (sumListing rows (finListing (entry.1.headD 0))) rest.length
          (Sum.elim assignment tag))
        (selfcorePhysicalReverseRetainedAssignment rest.length (Sum.elim assignment tag))
termination_by structural frames => frames

noncomputable def selfcorePhysicalWHOLETaggedReverseCodeLabels :
    (frames : List (List Nat × Nat)) → (D : Type) → (rows : FiniteListing D) →
    (assignment : D → Fin frames.length) →
    LabelIso (SelfcorePhysicalReverseCode frames D rows assignment)
      (SelfcorePhysicalTaggedReverseCode frames D rows assignment)
  | [],_D,_rows,_assignment => ⟨id,id,fun _ => rfl,fun _ => rfl⟩
  | entry::rest,D,rows,assignment => by
    let normalized := selfcorePhysicalReverseNodeTagLabels entry rest D rows assignment
    let tailLabels := fun tag : Fin (entry.1.headD 0) → Fin (rest.length+1) =>
      selfcorePhysicalWHOLETaggedReverseCodeLabels rest _
        (selfcorePhysicalReverseRetainedRows (sumListing rows (finListing (entry.1.headD 0))) rest.length (Sum.elim assignment tag))
        (selfcorePhysicalReverseRetainedAssignment rest.length (Sum.elim assignment tag))
    let lifted : LabelIso (SelfcorePhysicalReverseTagNode entry rest D rows assignment)
        (SelfcorePhysicalTaggedReverseCode (entry::rest) D rows assignment) := {
      forward := fun code => ⟨code.fst,⟨code.snd.fst,(tailLabels code.fst).forward code.snd.snd⟩⟩
      backward := fun code => ⟨code.fst,⟨code.snd.fst,(tailLabels code.fst).backward code.snd.snd⟩⟩
      left_inverse := by
        rintro ⟨tag,⟨matrix,tail⟩⟩
        exact congrArg (fun continuation => (⟨tag,⟨matrix,continuation⟩⟩ : SelfcorePhysicalReverseTagNode entry rest D rows assignment))
          ((tailLabels tag).left_inverse tail)
      right_inverse := by
        rintro ⟨tag,⟨matrix,tail⟩⟩
        exact congrArg (fun continuation => (⟨tag,⟨matrix,continuation⟩⟩ : SelfcorePhysicalTaggedReverseCode (entry::rest) D rows assignment))
          ((tailLabels tag).right_inverse tail) }
    exact {
      forward := fun code => lifted.forward (normalized.forward code)
      backward := fun code => normalized.backward (lifted.backward code)
      left_inverse := fun code => by rw [lifted.left_inverse]; exact normalized.left_inverse code
      right_inverse := fun code => by rw [normalized.right_inverse]; exact lifted.right_inverse code }
termination_by structural frames => frames

theorem selfcore_physical_WHOLE_source_tagged_codes_ALL_first_tags_and_matrix_exact
    (entry : List Nat × Nat) (rest : List (List Nat × Nat)) (D : Type)
    (rows : FiniteListing D) (assignment : D → Fin (rest.length+1))
    (code : SelfcorePhysicalReverseCode (entry::rest) D rows assignment) :
  let tagged := (selfcorePhysicalWHOLETaggedReverseCodeLabels (entry::rest) D rows assignment).forward code
  tagged.fst=code.snd.fst.val.fst.val ∧ tagged.snd.fst.val=code.snd.fst.val.snd := ⟨rfl,rfl⟩

end ReducibleFlow.Formal


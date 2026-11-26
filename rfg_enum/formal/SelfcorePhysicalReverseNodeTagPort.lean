module
public import SelfcorePhysicalHistogramAssignmentLabels

@[expose] public section

/-! The ACTUAL source reverse node loses only redundant histogram storage.
Every guard, matrix cell, retained row and complete continuation is preserved
by both explicit maps. -/
namespace ReducibleFlow.Formal
open Classical

noncomputable def SelfcorePhysicalReverseTagNode
    (entry : List Nat × Nat) (rest : List (List Nat × Nat)) (D : Type)
    (rows : FiniteListing D) (assignment : D → Fin (rest.length+1)) : Type :=
  (tag : Fin (entry.1.headD 0) → Fin (rest.length+1)) ×
    (_matrix : {_matrix : ExitLiftEdges (Fin entry.2) (Sum D (Fin (entry.1.headD 0)))
      (fun a => ¬ (Sum.elim assignment tag a).val<rest.length) //
      standaloneValidHeaderSelfcoreReverseGuard rest
        (selectionSize (sumListing rows (finListing (entry.1.headD 0))).elements
          (fun a => (Sum.elim assignment tag a).val<rest.length))=true}) ×
    SelfcorePhysicalReverseCode rest _
      (selfcorePhysicalReverseRetainedRows (sumListing rows (finListing (entry.1.headD 0))) rest.length
        (Sum.elim assignment tag))
      (selfcorePhysicalReverseRetainedAssignment rest.length (Sum.elim assignment tag))

noncomputable def selfcorePhysicalReverseNodeTagLabels
    (entry : List Nat × Nat) (rest : List (List Nat × Nat)) (D : Type)
    (rows : FiniteListing D) (assignment : D → Fin (rest.length+1)) :
    LabelIso (SelfcorePhysicalReverseCode (entry::rest) D rows assignment)
      (SelfcorePhysicalReverseTagNode entry rest D rows assignment) := by
  let payload := fun tag : Fin (entry.1.headD 0) → Fin (rest.length+1) =>
    (_matrix : {_matrix : ExitLiftEdges (Fin entry.2) (Sum D (Fin (entry.1.headD 0)))
      (fun a => ¬ (Sum.elim assignment tag a).val<rest.length) //
      standaloneValidHeaderSelfcoreReverseGuard rest
        (selectionSize (sumListing rows (finListing (entry.1.headD 0))).elements
          (fun a => (Sum.elim assignment tag a).val<rest.length))=true}) ×
    SelfcorePhysicalReverseCode rest _
      (selfcorePhysicalReverseRetainedRows (sumListing rows (finListing (entry.1.headD 0))) rest.length
        (Sum.elim assignment tag))
      (selfcorePhysicalReverseRetainedAssignment rest.length (Sum.elim assignment tag))
  let associated : LabelIso (SelfcorePhysicalReverseCode (entry::rest) D rows assignment)
      ((choice : (histogram : SelfcorePhysicalSourceHistogram (entry.1.headD 0) (rest.length+1)) ×
        ColorPopulationAssignment (finListing (entry.1.headD 0))
          (selfcorePhysicalHistogramReference (entry.1.headD 0) (rest.length+1) (by omega) histogram)) ×
        payload choice.snd.val) := {
    forward := fun code => ⟨⟨code.fst,code.snd.fst.val.fst⟩,
      ⟨⟨code.snd.fst.val.snd,code.snd.fst.property⟩,code.snd.snd⟩⟩
    backward := fun choice => ⟨choice.fst.fst,
      ⟨⟨⟨choice.fst.snd,choice.snd.fst.val⟩,choice.snd.fst.property⟩,choice.snd.snd⟩⟩
    left_inverse := by rintro ⟨histogram,⟨⟨⟨tag,matrix⟩,guard⟩,tail⟩⟩; rfl
    right_inverse := by rintro ⟨⟨histogram,tag⟩,⟨⟨matrix,guard⟩,tail⟩⟩; rfl }
  let normalized := selfcorePhysicalHistogramAssignmentPayloadLabels (entry.1.headD 0) (rest.length+1) (by omega) payload
  exact {
    forward := fun code => normalized.forward (associated.forward code)
    backward := fun code => associated.backward (normalized.backward code)
    left_inverse := fun code => by rw [normalized.left_inverse,associated.left_inverse]
    right_inverse := fun code => by rw [associated.right_inverse]; exact normalized.right_inverse code }

theorem selfcore_physical_reverse_ACTUAL_node_ALL_tags_matrix_continuation_exact
    (entry : List Nat × Nat) (rest : List (List Nat × Nat)) (D : Type)
    (rows : FiniteListing D) (assignment : D → Fin (rest.length+1))
    (code : SelfcorePhysicalReverseCode (entry::rest) D rows assignment) :
  let extracted := (selfcorePhysicalReverseNodeTagLabels entry rest D rows assignment).forward code
  extracted.fst=code.snd.fst.val.fst.val ∧ extracted.snd.fst.val=code.snd.fst.val.snd ∧
    extracted.snd.snd=code.snd.snd := ⟨rfl,rfl,rfl⟩

end ReducibleFlow.Formal


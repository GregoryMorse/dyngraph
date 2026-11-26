module
public import SelfcorePhysicalRetainedRowLabels

@[expose] public section

/-! Entire tagged source continuations transport across arbitrary physical
row labels with matching assignments. Every current tag, guarded matrix and
retained-row continuation is preserved by BOTH recursive inverse maps. -/
namespace ReducibleFlow.Formal
open Classical

public def extendRows {S R : Type} (labels : LabelIso S R) (q : Nat) :
    LabelIso (Sum S (Fin q)) (Sum R (Fin q)) where
  forward := fun a => match a with | .inl a => .inl (labels.forward a) | .inr a => .inr a
  backward := fun a => match a with | .inl a => .inl (labels.backward a) | .inr a => .inr a
  left_inverse := by intro a; cases a <;> simp only [labels.left_inverse]
  right_inverse := by intro a; cases a <;> simp only [labels.right_inverse]

noncomputable def selfcorePhysicalWHOLETaggedCodeRowRelabel :
    (frames : List (List Nat × Nat)) → (S R : Type) →
    (source : FiniteListing S) → (target : FiniteListing R) → (labels : LabelIso S R) →
    (first : S → Fin frames.length) → (second : R → Fin frames.length) →
    (∀ a,second (labels.forward a)=first a) →
    LabelIso (SelfcorePhysicalTaggedReverseCode frames S source first)
      (SelfcorePhysicalTaggedReverseCode frames R target second)
  | [],_S,_R,_source,_target,_labels,_first,_second,_same => ⟨id,id,fun _ => rfl,fun _ => rfl⟩
  | entry::rest,S,R,source,target,labels,first,second,same => by
    let merged := extendRows labels (entry.1.headD 0)
    let tagsSame := fun (tag : Fin (entry.1.headD 0) → Fin (rest.length+1)) =>
      (show ∀ a,Sum.elim second tag (merged.forward a)=Sum.elim first tag a from by
        intro a
        cases a with
        | inl a => exact same a
        | inr a => rfl)
    let sourceRows := sumListing source (finListing (entry.1.headD 0))
    let targetRows := sumListing target (finListing (entry.1.headD 0))
    let matrices := fun tag : Fin (entry.1.headD 0) → Fin (rest.length+1) =>
      selfcoreExitMatrixRowRelabel (T := Fin entry.2) merged
        (fun a => ¬ (Sum.elim first tag a).val<rest.length)
        (fun a => ¬ (Sum.elim second tag a).val<rest.length)
        (fun a => by rw [tagsSame tag a])
    let qualified := fun tag : Fin (entry.1.headD 0) → Fin (rest.length+1) =>
      markedSubtypeLabels (matrices tag)
        (fun _ => standaloneValidHeaderSelfcoreReverseGuard rest
          (selectionSize sourceRows.elements (fun a => (Sum.elim first tag a).val<rest.length))=true)
        (fun _ => standaloneValidHeaderSelfcoreReverseGuard rest
          (selectionSize targetRows.elements (fun a => (Sum.elim second tag a).val<rest.length))=true)
        (fun _ => by
          have counts := selection_size_marked_relabel sourceRows targetRows merged
            (fun a => (Sum.elim first tag a).val<rest.length)
            (fun a => (Sum.elim second tag a).val<rest.length)
            (fun a => by rw [tagsSame tag a])
          rw [counts])
    let retained := fun tag : Fin (entry.1.headD 0) → Fin (rest.length+1) =>
      selfcorePhysicalRetainedRowLabels merged rest.length (Sum.elim first tag) (Sum.elim second tag) (tagsSame tag)
    let tailLabels := fun tag : Fin (entry.1.headD 0) → Fin (rest.length+1) =>
      selfcorePhysicalWHOLETaggedCodeRowRelabel rest _ _
        (selfcorePhysicalReverseRetainedRows sourceRows rest.length (Sum.elim first tag))
        (selfcorePhysicalReverseRetainedRows targetRows rest.length (Sum.elim second tag))
        (retained tag)
        (selfcorePhysicalReverseRetainedAssignment rest.length (Sum.elim first tag))
        (selfcorePhysicalReverseRetainedAssignment rest.length (Sum.elim second tag))
        (selfcore_physical_retained_ALL_reduced_assignments_exact merged rest.length (Sum.elim first tag) (Sum.elim second tag) (tagsSame tag))
    exact {
      forward := fun code => ⟨code.fst,⟨(qualified code.fst).forward code.snd.fst,(tailLabels code.fst).forward code.snd.snd⟩⟩
      backward := fun code => ⟨code.fst,⟨(qualified code.fst).backward code.snd.fst,(tailLabels code.fst).backward code.snd.snd⟩⟩
      left_inverse := by
        rintro ⟨tag,⟨matrix,continuation⟩⟩
        exact (congrArg (fun m => (⟨tag,⟨m,(tailLabels tag).backward ((tailLabels tag).forward continuation)⟩⟩ : SelfcorePhysicalTaggedReverseCode (entry::rest) S source first))
          ((qualified tag).left_inverse matrix)).trans
          (congrArg (fun c => (⟨tag,⟨matrix,c⟩⟩ : SelfcorePhysicalTaggedReverseCode (entry::rest) S source first))
            ((tailLabels tag).left_inverse continuation))
      right_inverse := by
        rintro ⟨tag,⟨matrix,continuation⟩⟩
        exact (congrArg (fun m => (⟨tag,⟨m,(tailLabels tag).forward ((tailLabels tag).backward continuation)⟩⟩ : SelfcorePhysicalTaggedReverseCode (entry::rest) R target second))
          ((qualified tag).right_inverse matrix)).trans
          (congrArg (fun c => (⟨tag,⟨matrix,c⟩⟩ : SelfcorePhysicalTaggedReverseCode (entry::rest) R target second))
            ((tailLabels tag).right_inverse continuation)) }
termination_by structural frames => frames

end ReducibleFlow.Formal


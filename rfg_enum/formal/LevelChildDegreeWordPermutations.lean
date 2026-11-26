module
public import LevelCanonicalChildWordStrata

@[expose] public section

/-! Equal COMPLETE child-word histograms give actual child permutations,
assembled from proved equal-size tag fibers, including empty fibers. -/
namespace ReducibleFlow.Formal

noncomputable def levelChildDegreeWordFiberLabels {parentSize chi : Nat}
    (first second : LevelChildDegreeWord parentSize chi)
    (same : ∀ tag, levelChildDegreeWordHistogram first tag = levelChildDegreeWordHistogram second tag)
    (tag : LevelBoundedDegreeShot parentSize) : LabelIso (TagFiber first tag) (TagFiber second tag) :=
  equalSizeLabelIso (tagFiberListing (finListing chi) first tag) (tagFiberListing (finListing chi) second tag)
    ((level_child_degree_word_tag_fiber_size first tag).trans
      ((same tag).trans (level_child_degree_word_tag_fiber_size second tag).symm))

noncomputable def levelChildDegreeWordLabels {parentSize chi : Nat}
    (first second : LevelChildDegreeWord parentSize chi)
    (same : ∀ tag, levelChildDegreeWordHistogram first tag = levelChildDegreeWordHistogram second tag) :
    LabelIso (Fin chi) (Fin chi) :=
  (tagFiberCoordinates first).trans
    ((fiberwiseLabelIso (levelChildDegreeWordFiberLabels first second same)).trans (tagFiberCoordinates second).symm)

theorem level_child_degree_word_labels_forward {parentSize chi : Nat}
    (first second : LevelChildDegreeWord parentSize chi)
    (same : ∀ tag, levelChildDegreeWordHistogram first tag = levelChildDegreeWordHistogram second tag) (child : Fin chi) :
    second ((levelChildDegreeWordLabels first second same).forward child) = first child :=
  ((levelChildDegreeWordFiberLabels first second same (first child)).forward ⟨child, rfl⟩).property

theorem level_child_degree_word_labels_backward {parentSize chi : Nat}
    (first second : LevelChildDegreeWord parentSize chi)
    (same : ∀ tag, levelChildDegreeWordHistogram first tag = levelChildDegreeWordHistogram second tag) (child : Fin chi) :
    first ((levelChildDegreeWordLabels first second same).backward child) = second child := by
  have transported := level_child_degree_word_labels_forward first second same
    ((levelChildDegreeWordLabels first second same).backward child)
  rw [(levelChildDegreeWordLabels first second same).right_inverse] at transported
  exact transported.symm

def levelCanonicalChildColorLabels (parentSize mu chi : Nat) (parentReturn : Bool) (labels : LabelIso (Fin chi) (Fin chi)) :
    (color : LevelNumericInputColor) → LabelIso
      (Fin (levelNumericInputPopulation parentSize mu chi parentReturn color))
      (Fin (levelNumericInputPopulation parentSize mu chi parentReturn color))
  | .inl _ => ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  | .inr none => ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  | .inr (some false) => ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  | .inr (some true) => labels

def levelCanonicalChildPermutation (parentSize mu chi : Nat) (parentReturn : Bool) (labels : LabelIso (Fin chi) (Fin chi)) :
    LabelIso (LevelNumericInputVertex parentSize mu chi parentReturn) (LevelNumericInputVertex parentSize mu chi parentReturn) :=
  fiberwiseLabelIso (levelCanonicalChildColorLabels parentSize mu chi parentReturn labels)

theorem level_canonical_child_permutation_child (parentSize mu chi : Nat) (parentReturn : Bool)
    (labels : LabelIso (Fin chi) (Fin chi)) (child : Fin chi) :
    (levelCanonicalChildPermutation parentSize mu chi parentReturn labels).forward
      (levelNumericChildVertex parentSize mu chi parentReturn child) =
        levelNumericChildVertex parentSize mu chi parentReturn (labels.forward child) := rfl

theorem level_canonical_child_permutation_entry (parentSize mu chi : Nat) (parentReturn : Bool)
    (labels : LabelIso (Fin chi) (Fin chi)) :
    (levelCanonicalChildPermutation parentSize mu chi parentReturn labels).forward
      (levelNumericInputEntry parentSize mu chi parentReturn) = levelNumericInputEntry parentSize mu chi parentReturn := rfl

theorem level_canonical_child_permutation_seeds (parentSize mu chi : Nat) (parentReturn : Bool)
    (labels : LabelIso (Fin chi) (Fin chi)) (vertex : LevelNumericInputVertex parentSize mu chi parentReturn) :
    (LevelNumericInputMark ((levelCanonicalChildPermutation parentSize mu chi parentReturn labels).forward vertex) ∨
      LevelNumericInputChild ((levelCanonicalChildPermutation parentSize mu chi parentReturn labels).forward vertex)) ↔
        LevelNumericInputMark vertex ∨ LevelNumericInputChild vertex := Iff.rfl

theorem level_canonical_child_permutation_return (parentSize mu chi : Nat) (parentReturn : Bool)
    (labels : LabelIso (Fin chi) (Fin chi)) :
    (levelNumericInputReturn parentSize mu chi parentReturn).map
      (levelCanonicalChildPermutation parentSize mu chi parentReturn labels).forward =
        levelNumericInputReturn parentSize mu chi parentReturn := by
  cases parentReturn <;> rfl

end ReducibleFlow.Formal


module
public import ElectionAcyclicInventoryCounting
public import PartitionBlockOrbitInventories

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {B : Type w}

def disjointSumSourceMarks (left : Setoid A) (right : Setoid B) (rightMarks : Quotient right → Prop) :
    Quotient (disjointSumSetPartition left right) → Prop :=
  fun block => markedRemainderLayerSources rightMarks (disjointSumQuotientDecode left right block)

theorem disjoint_sum_source_marks_left (left : Setoid A) (right : Setoid B)
    (rightMarks : Quotient right → Prop) (a : A) :
    disjointSumSourceMarks left right rightMarks (Quotient.mk _ (Sum.inl a)) := True.intro

theorem disjoint_sum_source_marks_right (left : Setoid A) (right : Setoid B)
    (rightMarks : Quotient right → Prop) (b : B) :
    disjointSumSourceMarks left right rightMarks (Quotient.mk _ (Sum.inr b)) ↔
      rightMarks (Quotient.mk right b) := Iff.rfl

theorem disjoint_sum_source_header_factor (leftVertices : FiniteListing A) (rightVertices : FiniteListing B)
    (left : Setoid A) (right : Setoid B) (rightMarks : Quotient right → Prop) :
    coloredPartitionHeaderNumber (sumListing leftVertices rightVertices)
      (disjointSumSetPartition left right) (disjointSumSourceMarks left right rightMarks) =
        coloredPartitionHeaderNumber rightVertices right rightMarks *
          2 ^ (leftVertices.elements.length * coloredPartitionUnmarkedCount rightVertices right rightMarks) := by
  let total := sumListing leftVertices rightVertices
  let tails : LabelIso (Sum A B) (Sum A B) := ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  let heads := (disjointSumQuotientLabels left right).symm
  have owners (tail : Sum A B) :
      heads.forward (Quotient.mk (disjointSumSetPartition left right) tail) =
        Sum.map (Quotient.mk left) (Quotient.mk right) (tails.forward tail) := by
    cases tail <;> rfl
  have moved := marked_source_header_graph_count_relabel total total
    (quotientListing total (disjointSumSetPartition left right))
    (sumListing (quotientListing leftVertices left) (quotientListing rightVertices right)) tails heads
    (Quotient.mk (disjointSumSetPartition left right)) (Sum.map (Quotient.mk left) (Quotient.mk right)) owners
    (disjointSumSourceMarks left right rightMarks) (markedRemainderLayerSources rightMarks) (fun _ => Iff.rfl)
  exact moved.trans (marked_remainder_source_layer_count leftVertices rightVertices
    (quotientListing leftVertices left) (quotientListing rightVertices right)
    (Quotient.mk left) (Quotient.mk right) rightMarks)

end ReducibleFlow.Formal


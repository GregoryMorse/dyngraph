module
public import SelfcoreCountedPrimitiveQuotientRecovery

@[expose] public section

namespace ReducibleFlow.Formal

def selfcoreRecoveredQuotientLabels {V W Q P : Type} {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) (first : V → Q) (second : W → P)
    (firstEntry : Q → V) (secondEntry : P → W)
    (firstIn : ∀ q,first (firstEntry q)=q) (secondIn : ∀ p,second (secondEntry p)=p)
    (same : ∀ a b,first a=first b ↔ second (iso.forward a)=second (iso.forward b)) : LabelIso Q P where
  forward := fun q => second (iso.forward (firstEntry q))
  backward := fun p => first (iso.backward (secondEntry p))
  left_inverse := by
    intro q
    have recovered := (same (iso.backward (secondEntry (second (iso.forward (firstEntry q))))) (firstEntry q)).mpr
      (by rw [iso.right_inverse,secondIn])
    exact recovered.trans (firstIn q)
  right_inverse := by
    intro p
    have recovered := (same (firstEntry (first (iso.backward (secondEntry p)))) (iso.backward (secondEntry p))).mp
      (firstIn _)
    exact recovered.trans (by rw [iso.right_inverse,secondIn])

theorem selfcore_recovered_quotient_ALL_physical_labels {V W Q P : Type} {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) (first : V → Q) (second : W → P)
    (firstEntry : Q → V) (secondEntry : P → W)
    (firstIn : ∀ q,first (firstEntry q)=q) (secondIn : ∀ p,second (secondEntry p)=p)
    (same : ∀ a b,first a=first b ↔ second (iso.forward a)=second (iso.forward b)) (a : V) :
    (selfcoreRecoveredQuotientLabels iso first second firstEntry secondEntry firstIn secondIn same).forward (first a)=
      second (iso.forward a) :=
  (same (firstEntry (first a)) a).mp (firstIn _)

section
variable {Q P C D : Type} (h child : Q) (h2 child2 : P)
  (targets : FiniteListing Q) (targets2 : FiniteListing P)
  (body : FiniteListing C) (body2 : FiniteListing D) (point : C) (point2 : D)
  (primitive : FlatMarkedWholeValidGraph Q h child) (primitive2 : FlatMarkedWholeValidGraph P h2 child2)
  (returned : SelfcoreTowerReturnGraph C point) (returned2 : SelfcoreTowerReturnGraph D point2)
  (different : child≠h) (different2 : child2≠h2)
  (matrix : ExitLiftEdges (Fin (selectionSize targets.elements (fun a => primitive.val.val child a)))
    {a : C // returned.graph.val (some a) none} (fun _ => True))
  (matrix2 : ExitLiftEdges (Fin (selectionSize targets2.elements (fun a => primitive2.val.val child2 a)))
    {a : D // returned2.graph.val (some a) none} (fun _ => True))
  (iso : GraphIso (selfcoreIndependentCountedAGraph h child targets body point primitive returned different matrix).val
    (selfcoreIndependentCountedAGraph h2 child2 targets2 body2 point2 primitive2 returned2 different2 matrix2).val)
  (roots : iso.forward (selfcoreNativeOneChildEntry child point h)=selfcoreNativeOneChildEntry child2 point2 h2)

include roots in
theorem selfcore_counted_A_cross_frame_ALL_label_fibers_exact
    (a b : SelfcoreNativeOneChildCarrier Q child C) :
    selfcoreNativeOneChildLabel child a=selfcoreNativeOneChildLabel child b ↔
      selfcoreNativeOneChildLabel child2 (iso.forward a)=selfcoreNativeOneChildLabel child2 (iso.forward b) := by
  have first := selfcore_counted_A_actual_native_ALL_canonical_component_labels h child targets body point primitive returned different matrix a b
  have second := selfcore_counted_A_actual_native_ALL_canonical_component_labels h2 child2 targets2 body2 point2 primitive2 returned2 different2 matrix2 (iso.forward a) (iso.forward b)
  have moved := iso_scc_iff (iso.deleted (selfcoreNativeOneChildEntry child point h)) (a := a) (b := b)
  change SameSCC (deleteVertex _ _) a b ↔ SameSCC (deleteVertex _ (iso.forward _)) (iso.forward a) (iso.forward b) at moved
  rw [roots] at moved
  exact first.symm.trans (component_eq_iff.trans (moved.trans (component_eq_iff.symm.trans second)))

include roots in
noncomputable def selfcoreCountedACrossFrameQuotientLabels : LabelIso Q P :=
  selfcoreRecoveredQuotientLabels iso (selfcoreNativeOneChildLabel child) (selfcoreNativeOneChildLabel child2)
    (selfcoreNativeOneChildEntry child point) (selfcoreNativeOneChildEntry child2 point2)
    (selfcore_native_one_child_ALL_entries_exact child point) (selfcore_native_one_child_ALL_entries_exact child2 point2)
    (selfcore_counted_A_cross_frame_ALL_label_fibers_exact h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots)

include roots in
theorem selfcore_counted_A_cross_frame_ALL_physical_quotient_coordinates
    (a : SelfcoreNativeOneChildCarrier Q child C) :
    (selfcoreCountedACrossFrameQuotientLabels h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots).forward
      (selfcoreNativeOneChildLabel child a)=selfcoreNativeOneChildLabel child2 (iso.forward a) :=
  selfcore_recovered_quotient_ALL_physical_labels iso _ _ _ _ _ _ _ a

include roots in
noncomputable def selfcoreCountedACrossFramePrimitiveGraphIso : GraphIso primitive.val.val primitive2.val.val := by
  let labels := selfcoreCountedACrossFrameQuotientLabels h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots
  have coords := selfcore_counted_A_cross_frame_ALL_physical_quotient_coordinates h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots
  have first := selfcore_counted_A_actual_native_quotient_ENTIRE_source_primitive h child targets body point primitive returned different matrix
  have second := selfcore_counted_A_actual_native_quotient_ENTIRE_source_primitive h2 child2 targets2 body2 point2 primitive2 returned2 different2 matrix2
  refine ⟨labels.forward,labels.backward,labels.left_inverse,labels.right_inverse,?_⟩
  intro q p
  rw [← first,← second]
  constructor
  · rintro ⟨neq,a,b,source,target,edge⟩
    refine ⟨fun same => neq (label_iso_injective labels same),iso.forward a,iso.forward b,?_,?_,(iso.edge_iff a b).mp edge⟩
    · exact (coords a).symm.trans (congrArg labels.forward source)
    · exact (coords b).symm.trans (congrArg labels.forward target)
  · rintro ⟨neq,a,b,source,target,edge⟩
    refine ⟨fun same => neq (congrArg labels.forward same),iso.backward a,iso.backward b,?_,?_,?_⟩
    · apply label_iso_injective labels
      exact (coords (iso.backward a)).trans ((congrArg (selfcoreNativeOneChildLabel child2) (iso.right_inverse a)).trans source)
    · apply label_iso_injective labels
      exact (coords (iso.backward b)).trans ((congrArg (selfcoreNativeOneChildLabel child2) (iso.right_inverse b)).trans target)
    · exact (iso.edge_iff (iso.backward a) (iso.backward b)).mpr (by simpa only [iso.right_inverse] using edge)

include roots in
theorem selfcore_counted_A_cross_frame_actual_primitive_header_coordinate :
    (selfcoreCountedACrossFramePrimitiveGraphIso h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots).forward h=h2 := by
  change selfcoreNativeOneChildLabel child2 (iso.forward (selfcoreNativeOneChildEntry child point h))=h2
  rw [roots,selfcore_native_one_child_ALL_entries_exact]

include roots in
theorem selfcore_counted_A_cross_frame_actual_primitive_child_coordinate
    (mark : C) (mark2 : D) (marked : iso.forward (.inr mark)=.inr mark2) :
    (selfcoreCountedACrossFramePrimitiveGraphIso h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots).forward child=child2 := by
  have coords := selfcore_counted_A_cross_frame_ALL_physical_quotient_coordinates h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots (.inr mark)
  rw [marked] at coords
  exact coords

include roots in
theorem selfcore_counted_A_cross_frame_WHOLE_child_support_exact
    (mark : C) (mark2 : D) (marked : iso.forward (.inr mark)=.inr mark2)
    (a : SelfcoreNativeOneChildCarrier Q child C) :
    selfcoreNativeOneChildLabel child a=child ↔ selfcoreNativeOneChildLabel child2 (iso.forward a)=child2 := by
  let labels := selfcoreCountedACrossFrameQuotientLabels h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots
  have childRole : labels.forward child=child2 :=
    selfcore_counted_A_cross_frame_actual_primitive_child_coordinate h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked
  have coords := selfcore_counted_A_cross_frame_ALL_physical_quotient_coordinates h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots a
  constructor
  · intro same
    exact coords.symm.trans ((congrArg labels.forward same).trans childRole)
  · intro same
    apply label_iso_injective labels
    exact coords.trans (same.trans childRole.symm)

include roots in
theorem selfcore_counted_A_cross_frame_WHOLE_primitive_arity_and_parent_degree
    (mark : C) (mark2 : D) (marked : iso.forward (.inr mark)=.inr mark2) :
    targets.elements.length=targets2.elements.length ∧
    selectionSize targets.elements (fun a => primitive.val.val child a)=
      selectionSize targets2.elements (fun a => primitive2.val.val child2 a) := by
  let labels := selfcoreCountedACrossFrameQuotientLabels h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots
  let graph := selfcoreCountedACrossFramePrimitiveGraphIso h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots
  have childRole : graph.forward child=child2 :=
    selfcore_counted_A_cross_frame_actual_primitive_child_coordinate h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked
  constructor
  · exact bijection_listing_length targets targets2 labels.forward labels.backward labels.left_inverse labels.right_inverse
  · apply selection_size_marked_relabel targets targets2 labels
    intro a
    exact (childRole ▸ graph.edge_iff child a).symm

end
end ReducibleFlow.Formal


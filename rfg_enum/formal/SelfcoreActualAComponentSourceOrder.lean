module
public import SelfcoreCanonicalMPrimitiveRecovery

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

section
variable {Q C : Type} (h child : Q) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
  (primitive : FlatMarkedWholeValidGraph Q h child) (returned : SelfcoreTowerReturnGraph C point)
  (different : child≠h)
  (matrix : ExitLiftEdges (Fin (selectionSize targets.elements (fun q => primitive.val.val child q)))
    {a : C // returned.graph.val (some a) none} (fun _ => True))

noncomputable def selfcoreActualAComponentSourceLabels :
    LabelIso (Component (deleteVertex
      (selfcoreIndependentCountedAGraph h child targets body point primitive returned different matrix).val
      (selfcoreNativeOneChildEntry child point h))) Q :=
  selfcoreSourceComponentLabels _ (selfcoreNativeOneChildLabel child) (selfcoreNativeOneChildEntry child point)
    (selfcore_native_one_child_ALL_entries_exact child point)
    (selfcore_counted_A_actual_native_ALL_canonical_component_labels h child targets body point primitive returned different matrix)

 theorem selfcore_actual_A_component_ALL_physical_source_coordinates
    (a : SelfcoreNativeOneChildCarrier Q child C) :
    (selfcoreActualAComponentSourceLabels h child targets body point primitive returned different matrix).forward
      (componentOf (deleteVertex
        (selfcoreIndependentCountedAGraph h child targets body point primitive returned different matrix).val
        (selfcoreNativeOneChildEntry child point h)) a)=selfcoreNativeOneChildLabel child a := rfl

 theorem selfcore_actual_A_component_ENTIRE_quotient_source_word :
    (quotientListing (sumListing (subtypeListing targets (fun q => q≠child)) body)
      (sccSetoid (deleteVertex
        (selfcoreIndependentCountedAGraph h child targets body point primitive returned different matrix).val
        (selfcoreNativeOneChildEntry child point h)))).elements.map
      (selfcoreActualAComponentSourceLabels h child targets body point primitive returned different matrix).forward=
    uniqueList ((sumListing (subtypeListing targets (fun q => q≠child)) body).elements.map
      (selfcoreNativeOneChildLabel child)) := by
  change (uniqueList ((sumListing (subtypeListing targets (fun q => q≠child)) body).elements.map (componentOf _))).map _=_
  rw [selfcore_ordered_uniqueList_map _ (label_iso_injective
    (selfcoreActualAComponentSourceLabels h child targets body point primitive returned different matrix))]
  simp only [List.map_map,Function.comp_def,selfcore_actual_A_component_ALL_physical_source_coordinates]

 theorem selfcore_actual_A_component_ENTIRE_ordinary_source_order
    (ordinary : Q → Prop) (childRemoved : ¬ ordinary child) :
    ((quotientListing (sumListing (subtypeListing targets (fun q => q≠child)) body)
      (sccSetoid (deleteVertex
        (selfcoreIndependentCountedAGraph h child targets body point primitive returned different matrix).val
        (selfcoreNativeOneChildEntry child point h)))).elements.map
      (selfcoreActualAComponentSourceLabels h child targets body point primitive returned different matrix).forward).filter
        (fun q => decide (ordinary q))=targets.elements.filter (fun q => decide (ordinary q)) := by
  rw [selfcore_actual_A_component_ENTIRE_quotient_source_word,
    ← selfcore_ordered_uniqueList_filter_source_word,
    selfcore_native_one_child_ENTIRE_ordinary_source_word targets body child ordinary childRemoved]
  exact uniqueList_eq_of_nodup (List.Pairwise.filter _ targets.nodup)

 theorem selfcore_actual_A_component_ALL_original_primitive_edges
    (a b : Component (deleteVertex
      (selfcoreIndependentCountedAGraph h child targets body point primitive returned different matrix).val
      (selfcoreNativeOneChildEntry child point h))) :
    quotientRelation
      (selfcoreIndependentCountedAGraph h child targets body point primitive returned different matrix).val
      (componentOf (deleteVertex
        (selfcoreIndependentCountedAGraph h child targets body point primitive returned different matrix).val
        (selfcoreNativeOneChildEntry child point h))) a b ↔
    primitive.val.val
      ((selfcoreActualAComponentSourceLabels h child targets body point primitive returned different matrix).forward a)
      ((selfcoreActualAComponentSourceLabels h child targets body point primitive returned different matrix).forward b) := by
  have moved := selfcore_quotient_ALL_label_iso_edges
    (selfcoreIndependentCountedAGraph h child targets body point primitive returned different matrix).val
    (componentOf (deleteVertex
      (selfcoreIndependentCountedAGraph h child targets body point primitive returned different matrix).val
      (selfcoreNativeOneChildEntry child point h)))
    (selfcoreActualAComponentSourceLabels h child targets body point primitive returned different matrix) a b
  change _ ↔ quotientRelation _ (selfcoreNativeOneChildLabel child) _ _ at moved
  have recovered := congrArg (fun E => E
    ((selfcoreActualAComponentSourceLabels h child targets body point primitive returned different matrix).forward a)
    ((selfcoreActualAComponentSourceLabels h child targets body point primitive returned different matrix).forward b))
    (selfcore_counted_A_actual_native_quotient_ENTIRE_source_primitive h child targets body point primitive returned different matrix)
  exact moved.trans (Iff.of_eq recovered)

 theorem selfcore_actual_A_component_ALL_entry_roles (q : Q) :
    (selfcoreActualAComponentSourceLabels h child targets body point primitive returned different matrix).forward
      (componentOf (deleteVertex
        (selfcoreIndependentCountedAGraph h child targets body point primitive returned different matrix).val
        (selfcoreNativeOneChildEntry child point h)) (selfcoreNativeOneChildEntry child point q))=q :=
  selfcore_native_one_child_ALL_entries_exact child point q

end
end ReducibleFlow.Formal


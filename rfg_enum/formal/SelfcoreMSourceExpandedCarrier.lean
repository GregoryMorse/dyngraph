module
public import SelfcoreMSourceIncidenceLabels

@[expose] public section

/-! Complete physical expanded-carrier coordinates for source-pinned M.
The inserted child body is unchanged; singleton cells follow the quotient
labels. The fresh-return graph transport preserves every physical edge.
Identification with the separately assembled pinned constructor remains open. -/
namespace ReducibleFlow.Formal
open Classical
section
variable {Q C : Type} (vertices : FiniteListing Q) (h child r : Q)
  (childDifferent : child≠h) (returnDifferent : h≠r) (returnNotChild : r≠child)
  (point : C)

public noncomputable abbrev sourceSize :=
  (subtypeListing vertices (fun a => a≠h ∧ a≠child ∧ a≠r)).elements.length+3
public noncomputable abbrev quotientLabels :=
  selfcoreMSourcePinnedFinLabels vertices h child r childDifferent returnDifferent returnNotChild

noncomputable def selfcoreMSourceExpandedCarrierLabels :
    LabelIso (SelfcoreNativeOneChildCarrier Q child C)
      (SelfcoreNativeOneChildCarrier (Fin (sourceSize vertices h child r)) ⟨1,by (try dsimp only [sourceSize]); omega⟩ C) := by
  let labels := quotientLabels vertices h child r childDifferent returnDifferent returnNotChild
  have roles := selfcore_M_source_pinned_Fin_ALL_role_coordinates vertices h child r childDifferent returnDifferent returnNotChild
  let singleton := markedSubtypeLabels labels (fun a => a≠child) (fun a => a≠⟨1,by (try dsimp only [sourceSize]); omega⟩) (by
    intro a
    rw [← roles.2.1]
    exact ⟨fun different same => different (congrArg labels.forward same),
      fun different same => different (label_iso_injective labels same)⟩)
  exact {
    forward := fun a => match a with | .inl a => .inl (singleton.forward a) | .inr a => .inr a
    backward := fun a => match a with | .inl a => .inl (singleton.backward a) | .inr a => .inr a
    left_inverse := by intro a; cases a with
      | inl a => exact congrArg Sum.inl (singleton.left_inverse a)
      | inr a => rfl
    right_inverse := by intro a; cases a with
      | inl a => exact congrArg Sum.inl (singleton.right_inverse a)
      | inr a => rfl }

theorem selfcore_M_source_expanded_carrier_ALL_entries (q : Q) :
    (selfcoreMSourceExpandedCarrierLabels (C := C) vertices h child r childDifferent returnDifferent returnNotChild).forward
      (selfcoreNativeOneChildEntry child point q)=
    selfcoreNativeOneChildEntry (⟨1,by (try dsimp only [sourceSize]); omega⟩ : Fin (sourceSize vertices h child r)) point
      ((quotientLabels vertices h child r childDifferent returnDifferent returnNotChild).forward q) := by
  let labels := quotientLabels vertices h child r childDifferent returnDifferent returnNotChild
  have roles := selfcore_M_source_pinned_Fin_ALL_role_coordinates vertices h child r childDifferent returnDifferent returnNotChild
  by_cases same : q=child
  · subst q
    rw [roles.2.1]
    simp only [selfcoreNativeOneChildEntry]
    rfl
  · have different : labels.forward q≠(⟨1,by (try dsimp only [sourceSize]); omega⟩ : Fin (sourceSize vertices h child r)) := by
      rw [← roles.2.1]
      exact fun equal => same (label_iso_injective labels equal)
    dsimp only [labels] at different
    simp only [selfcoreNativeOneChildEntry,dite_eq_right same,dite_eq_right different]
    rfl

theorem selfcore_M_source_expanded_carrier_ALL_child_vertices (a : C) :
    (selfcoreMSourceExpandedCarrierLabels (C := C) vertices h child r childDifferent returnDifferent returnNotChild).forward (.inr a)=.inr a := rfl

noncomputable def selfcoreMSourceExpandedBodyLabels :
    LabelIso {a : SelfcoreNativeOneChildCarrier Q child C // a≠selfcoreNativeOneChildEntry child point r}
      {a : SelfcoreNativeOneChildCarrier (Fin (sourceSize vertices h child r)) ⟨1,by (try dsimp only [sourceSize]); omega⟩ C //
        a≠selfcoreNativeOneChildEntry (⟨1,by (try dsimp only [sourceSize]); omega⟩ : Fin (sourceSize vertices h child r)) point ⟨2,by (try dsimp only [sourceSize]); omega⟩} := by
  let labels := selfcoreMSourceExpandedCarrierLabels (C := C) vertices h child r childDifferent returnDifferent returnNotChild
  have returned := selfcore_M_source_expanded_carrier_ALL_entries vertices h child r childDifferent returnDifferent returnNotChild point r
  have roles := selfcore_M_source_pinned_Fin_ALL_role_coordinates vertices h child r childDifferent returnDifferent returnNotChild
  rw [roles.2.2] at returned
  refine markedSubtypeLabels labels _ _ ?_
  intro a
  rw [← returned]
  exact ⟨fun different same => different (congrArg labels.forward same),
    fun different same => different (label_iso_injective labels same)⟩

noncomputable def selfcoreMSourceExpandedReturnLabels :
    LabelIso (Option {a : SelfcoreNativeOneChildCarrier Q child C // a≠selfcoreNativeOneChildEntry child point r})
      (Option {a : SelfcoreNativeOneChildCarrier (Fin (sourceSize vertices h child r)) ⟨1,by (try dsimp only [sourceSize]); omega⟩ C //
        a≠selfcoreNativeOneChildEntry (⟨1,by (try dsimp only [sourceSize]); omega⟩ : Fin (sourceSize vertices h child r)) point ⟨2,by (try dsimp only [sourceSize]); omega⟩}) := by
  let labels := selfcoreMSourceExpandedBodyLabels vertices h child r childDifferent returnDifferent returnNotChild point
  exact {
    forward := Option.map labels.forward
    backward := Option.map labels.backward
    left_inverse := by intro a; cases a <;> simp only [Option.map_none,Option.map_some,labels.left_inverse]
    right_inverse := by intro a; cases a <;> simp only [Option.map_none,Option.map_some,labels.right_inverse] }

noncomputable def selfcoreMSourceExpandedReturnRelation
    (E : Option {a : SelfcoreNativeOneChildCarrier Q child C // a≠selfcoreNativeOneChildEntry child point r} →
      Option {a : SelfcoreNativeOneChildCarrier Q child C // a≠selfcoreNativeOneChildEntry child point r} → Prop) :=
  let labels := selfcoreMSourceExpandedReturnLabels vertices h child r childDifferent returnDifferent returnNotChild point
  fun a b => E (labels.backward a) (labels.backward b)

noncomputable def selfcoreMSourceExpandedReturnGraphIso
    (E : Option {a : SelfcoreNativeOneChildCarrier Q child C // a≠selfcoreNativeOneChildEntry child point r} →
      Option {a : SelfcoreNativeOneChildCarrier Q child C // a≠selfcoreNativeOneChildEntry child point r} → Prop) :
    GraphIso E (selfcoreMSourceExpandedReturnRelation vertices h child r childDifferent returnDifferent returnNotChild point E) := by
  let labels := selfcoreMSourceExpandedReturnLabels vertices h child r childDifferent returnDifferent returnNotChild point
  exact {
    forward := labels.forward
    backward := labels.backward
    left_inverse := labels.left_inverse
    right_inverse := labels.right_inverse
    edge_iff := by intro a b; change E a b ↔ E (labels.backward (labels.forward a)) (labels.backward (labels.forward b)); rw [labels.left_inverse,labels.left_inverse] }

theorem selfcore_M_source_expanded_return_ALL_physical_edges
    (E : Option {a : SelfcoreNativeOneChildCarrier Q child C // a≠selfcoreNativeOneChildEntry child point r} →
      Option {a : SelfcoreNativeOneChildCarrier Q child C // a≠selfcoreNativeOneChildEntry child point r} → Prop) (a b) :
    selfcoreMSourceExpandedReturnRelation vertices h child r childDifferent returnDifferent returnNotChild point E
      ((selfcoreMSourceExpandedReturnLabels vertices h child r childDifferent returnDifferent returnNotChild point).forward a)
      ((selfcoreMSourceExpandedReturnLabels vertices h child r childDifferent returnDifferent returnNotChild point).forward b) ↔ E a b :=
  ((selfcoreMSourceExpandedReturnGraphIso vertices h child r childDifferent returnDifferent returnNotChild point E).edge_iff a b).symm

theorem selfcore_M_source_expanded_return_fresh_coordinate :
    (selfcoreMSourceExpandedReturnLabels vertices h child r childDifferent returnDifferent returnNotChild point).forward none=none := rfl

end
section
variable {Q C : Type} (h child r : Q) (childDifferent : child≠h) (returnDifferent : h≠r)
    (returnNotChild : r≠child) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeIsGraph Q h child r) (returned : SelfcoreTowerReturnGraph C point)
    (d : Nat) (assignment : {a : C // returned.graph.val (some a) none} → Fin (d+1))
    (previous : List (List Nat × Nat))
    (accepted : standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1,
        bitValue (levelActualReturnShot primitive.val.val.val (some r) child)],
        (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2)::previous)
      (selectionSize (subtypeListing body (fun a => returned.graph.val (some a) none)).elements
        (fun a => (assignment a).val<d))=true)

    (matrix : ExitLiftEdges (Fin (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2)
      {a : C // returned.graph.val (some a) none} (fun a => ¬ (assignment a).val<d))

/-- The actual counted return-step graph, with all original physical coordinates
transported. Equality with the newly assembled pinned step is a separate gate. -/
noncomputable def selfcoreMSourceActualReturnStepGraphIso :=
  selfcoreMSourceExpandedReturnGraphIso targets h child r childDifferent returnDifferent returnNotChild point
    (selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild
      targets body point primitive returned d assignment previous accepted matrix).graph.val

theorem selfcore_M_source_actual_return_step_ALL_physical_edges (a b) :
    (selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild
      targets body point primitive returned d assignment previous accepted matrix).graph.val a b ↔
    selfcoreMSourceExpandedReturnRelation targets h child r childDifferent returnDifferent returnNotChild point
      (selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild
        targets body point primitive returned d assignment previous accepted matrix).graph.val
      ((selfcoreMSourceActualReturnStepGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).forward a)
      ((selfcoreMSourceActualReturnStepGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).forward b) :=
  (selfcoreMSourceActualReturnStepGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).edge_iff a b

theorem selfcore_M_source_actual_return_step_fresh_coordinate :
    (selfcoreMSourceActualReturnStepGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).forward none=none := rfl

end
end ReducibleFlow.Formal


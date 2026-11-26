module
public import SelfcoreActualMarkedMRoleRecovery
public import SelfcoreWholeChainFinalACanonicalHierarchyRecovery

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

theorem selfcore_A_pin_ENTIRE_role_HEq {Q : Type} (vertices : FiniteListing Q)
    (h₁ h₂ c₁ c₂ : Q) (headers : h₁=h₂) (children : c₁=c₂)
    (first : c₁≠h₁) (second : c₂≠h₂) :
    HEq (selfcoreASourcePinnedFinLabels vertices h₁ c₁ first)
      (selfcoreASourcePinnedFinLabels vertices h₂ c₂ second) := by
  cases headers
  cases children
  rfl

section
variable (n : Nat) {C : Type} (body : FiniteListing C) (point : C)
  (primitive : FlatMarkedWholeValidGraph (Fin (n+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
  (returned : SelfcoreTowerReturnGraph C point)
  (matrix : ExitLiftEdges (Fin (selectionSize (finListing (n+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
    {a : C // returned.graph.val (some a) none} (fun _ => True))
variable (mark : C)


theorem selfcore_actual_marked_A_header_source_coordinate :
    (selfcoreActualAComponentSourceLabels (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).forward (markedLevelLabel (selfcoreCountedAOriginalMarkedState (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix mark) (selfcoreCountedAOriginalMarkedState (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix mark).header)=⟨0,by omega⟩ :=
  selfcore_actual_A_component_ALL_entry_roles (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩
    (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix ⟨0,by omega⟩

theorem selfcore_actual_marked_A_ALL_body_source_coordinates (a : C) :
    (selfcoreActualAComponentSourceLabels (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).forward (markedLevelLabel (selfcoreCountedAOriginalMarkedState (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix mark) (Sum.inr a))=⟨1,by omega⟩ := rfl

theorem selfcore_actual_marked_A_ENTIRE_source_roles :
    markedLevelLabel (selfcoreCountedAOriginalMarkedState (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix mark) (selfcoreCountedAOriginalMarkedState (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix mark).header=(selfcoreActualAComponentSourceLabels (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).backward ⟨0,by omega⟩ ∧
    markedLevelLabel (selfcoreCountedAOriginalMarkedState (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix mark) (Sum.inr mark)=(selfcoreActualAComponentSourceLabels (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).backward ⟨1,by omega⟩ := by
  exact ⟨selfcore_component_source_ALL_backward_roles _ _ _
    (selfcore_actual_marked_A_header_source_coordinate n body point primitive returned matrix mark),
    selfcore_component_source_ALL_backward_roles _ _ _
    (selfcore_actual_marked_A_ALL_body_source_coordinates n body point primitive returned matrix mark mark)⟩

theorem selfcore_actual_marked_A_child_different :
    markedLevelLabel (selfcoreCountedAOriginalMarkedState (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix mark) (Sum.inr mark)≠markedLevelLabel (selfcoreCountedAOriginalMarkedState (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix mark) (selfcoreCountedAOriginalMarkedState (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix mark).header := by
  intro same
  have values := congrArg (fun a => ((selfcoreActualAComponentSourceLabels (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).forward a).val) same
  rw [selfcore_actual_marked_A_ALL_body_source_coordinates,selfcore_actual_marked_A_header_source_coordinate] at values
  change 1=0 at values
  omega

noncomputable def selfcoreActualMarkedASourcePin :=
  selfcoreASourcePinnedFinLabels (markedLevelVertices (selfcoreCountedAOriginalMarkedState (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix mark))
    (markedLevelLabel (selfcoreCountedAOriginalMarkedState (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix mark) (selfcoreCountedAOriginalMarkedState (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix mark).header) (markedLevelLabel (selfcoreCountedAOriginalMarkedState (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix mark) (Sum.inr mark))
    (selfcore_actual_marked_A_child_different n body point primitive returned matrix mark)

theorem selfcore_actual_marked_A_ENTIRE_original_source_pin :
    HEq (selfcoreActualMarkedASourcePin n body point primitive returned matrix mark)
      (selfcoreActualCanonicalAPin n body point primitive returned matrix) := by
  have roles := selfcore_actual_marked_A_ENTIRE_source_roles n body point primitive returned matrix mark
  exact selfcore_A_pin_ENTIRE_role_HEq (markedLevelVertices (selfcoreCountedAOriginalMarkedState (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix mark)) _ _ _ _ roles.1 roles.2
    (selfcore_actual_marked_A_child_different n body point primitive returned matrix mark)
    (selfcore_actual_A_source_roles_different n body point primitive returned matrix)

theorem selfcore_actual_marked_A_ENTIRE_body_component (a : C) :
    markedLevelLabel (selfcoreCountedAOriginalMarkedState (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix mark) (Sum.inr a)=markedLevelLabel (selfcoreCountedAOriginalMarkedState (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix mark) (Sum.inr mark) := by
  apply label_iso_injective (selfcoreActualAComponentSourceLabels (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix)
  rfl

theorem selfcore_actual_marked_A_child_fat (fat : ∃ a : C,a≠mark) :
    MarkedLevelFatChild (selfcoreCountedAOriginalMarkedState (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix mark) (markedLevelLabel (selfcoreCountedAOriginalMarkedState (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix mark) (Sum.inr mark)) := by
  obtain ⟨a,different⟩ := fat
  refine ⟨⟨Sum.inr a,Sum.inr mark,?_,rfl,?_⟩,Sum.inr mark,rfl,rfl⟩
  · exact selfcore_actual_marked_A_ENTIRE_body_component n body point primitive returned matrix mark a
  · intro same
    exact different (Sum.inr.inj same)

theorem selfcore_actual_marked_A_ALL_other_components_singleton
    (q : MarkedLevelVertex (selfcoreCountedAOriginalMarkedState (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix mark)) (different : q≠markedLevelLabel (selfcoreCountedAOriginalMarkedState (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix mark) (Sum.inr mark))
    (a : (selfcoreCountedAOriginalMarkedState (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix mark).carrier) (member : markedLevelLabel (selfcoreCountedAOriginalMarkedState (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix mark) a=q) : a=markedLevelEntry (selfcoreCountedAOriginalMarkedState (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix mark) q := by
  have nonChild : (selfcoreActualAComponentSourceLabels (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).forward q≠(⟨1,by omega⟩ : Fin (n+2)) := by
    intro same
    apply different
    apply label_iso_injective (selfcoreActualAComponentSourceLabels (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix)
    exact same
  have physical : selfcoreNativeOneChildLabel (⟨1,by omega⟩ : Fin (n+2)) a=(selfcoreActualAComponentSourceLabels (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).forward q :=
    congrArg (selfcoreActualAComponentSourceLabels (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).forward member
  have nativePoint := selfcore_native_one_child_ALL_other_cells_are_singletons
    (⟨1,by omega⟩ : Fin (n+2)) point ((selfcoreActualAComponentSourceLabels (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).forward q) nonChild a physical
  have entryPhysical : selfcoreNativeOneChildLabel (⟨1,by omega⟩ : Fin (n+2)) (markedLevelEntry (selfcoreCountedAOriginalMarkedState (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix mark) q)=(selfcoreActualAComponentSourceLabels (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).forward q :=
    congrArg (selfcoreActualAComponentSourceLabels (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).forward (marked_level_entry_spec (selfcoreCountedAOriginalMarkedState (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix mark) q).1
  have entry := selfcore_native_one_child_ALL_other_cells_are_singletons
    (⟨1,by omega⟩ : Fin (n+2)) point ((selfcoreActualAComponentSourceLabels (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).forward q) nonChild (markedLevelEntry (selfcoreCountedAOriginalMarkedState (⟨0,by omega⟩ : Fin (n+2)) ⟨1,by omega⟩ (finListing (n+2)) body point primitive returned (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix mark) q) entryPhysical
  exact nativePoint.trans entry.symm

end
end ReducibleFlow.Formal


module
public import SelfcoreNativePhysicalSourceWordOrder
public import SelfcoreLiteralCrossFrameTaggedJoin

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

noncomputable def selfcoreSourceComponentLabels {V Q : Type} (E : V → V → Prop)
    (label : V → Q) (entry : Q → V) (entries : ∀ q,label (entry q)=q)
    (fibers : ∀ a b,componentOf E a=componentOf E b ↔ label a=label b) : LabelIso (Component E) Q where
  forward := Quotient.lift label (fun a b related => (fibers a b).mp (component_eq_iff.mpr related))
  backward := fun q => componentOf E (entry q)
  left_inverse := by
    intro q
    induction q using Quotient.inductionOn with
    | h a => exact (fibers (entry (label a)) a).mpr (entries (label a))
  right_inverse := entries

theorem selfcore_source_component_ALL_physical_coordinates {V Q : Type} (E : V → V → Prop)
    (label : V → Q) (entry : Q → V) (entries : ∀ q,label (entry q)=q)
    (fibers : ∀ a b,componentOf E a=componentOf E b ↔ label a=label b) (a : V) :
    (selfcoreSourceComponentLabels E label entry entries fibers).forward (componentOf E a)=label a := rfl

section
variable (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
  (state : SelfcoreNativeChainState (remaining.length+2)) (choice : selfcoreLiteralNativeChainChoice level remaining state)

noncomputable def selfcoreLiteralActualReturnSourceEntry (q : Fin (level.size+3)) :
    Option (selfcoreLiteralNativeChainAdvance level remaining state choice).carrier :=
  selfcoreCountedMReturnQuotientEntry (⟨0,by omega⟩ : Fin (level.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
    (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega)
    (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega)
    (finListing (level.size+3)) state.vertices state.point level.graph state.returned
    (remaining.length+1) state.assignment (remaining.map selfcoreLiteralMLevelFrame)
    (selfcoreLiteralCrossFrameActualGuard level remaining state choice) choice.snd.val q

theorem selfcore_literal_actual_return_source_ENTIRE_entry_coordinates (q : Fin (level.size+3)) :
    selfcoreNativeReturnPhysicalSourceLabel (⟨1,by omega⟩ : Fin (level.size+3)) ⟨2,by omega⟩ state.point
      (selfcoreLiteralActualReturnSourceEntry level remaining state choice q)=q :=
  selfcore_counted_M_return_quotient_ALL_actual_entries_exact (⟨0,by omega⟩ : Fin (level.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
    (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega)
    (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega)
    (finListing (level.size+3)) state.vertices state.point level.graph state.returned
    (remaining.length+1) state.assignment (remaining.map selfcoreLiteralMLevelFrame)
    (selfcoreLiteralCrossFrameActualGuard level remaining state choice) choice.snd.val q

theorem selfcore_literal_actual_return_source_header_coordinate :
    selfcoreLiteralActualReturnSourceEntry level remaining state choice ⟨0,by omega⟩=
      some (selfcoreLiteralNativeChainAdvance level remaining state choice).point :=
  selfcore_literal_cross_frame_actual_FULL_header_encode level remaining state choice

theorem selfcore_literal_actual_return_ALL_component_source_fibers
    (a b : Option (selfcoreLiteralNativeChainAdvance level remaining state choice).carrier) :
    componentOf (deleteVertex (selfcoreLiteralNativeChainAdvance level remaining state choice).returned.graph.val
      (some (selfcoreLiteralNativeChainAdvance level remaining state choice).point)) a=
    componentOf (deleteVertex (selfcoreLiteralNativeChainAdvance level remaining state choice).returned.graph.val
      (some (selfcoreLiteralNativeChainAdvance level remaining state choice).point)) b ↔
    selfcoreNativeReturnPhysicalSourceLabel (⟨1,by omega⟩ : Fin (level.size+3)) ⟨2,by omega⟩ state.point a=
      selfcoreNativeReturnPhysicalSourceLabel (⟨1,by omega⟩ : Fin (level.size+3)) ⟨2,by omega⟩ state.point b := by
  have recovered := selfcore_counted_M_actual_return_ALL_canonical_component_labels (⟨0,by omega⟩ : Fin (level.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
    (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega)
    (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega)
    (finListing (level.size+3)) state.vertices state.point level.graph state.returned
    (remaining.length+1) state.assignment (remaining.map selfcoreLiteralMLevelFrame)
    (selfcoreLiteralCrossFrameActualGuard level remaining state choice) choice.snd.val a b
  change componentOf (deleteVertex (selfcoreLiteralNativeChainAdvance level remaining state choice).returned.graph.val
    (selfcoreLiteralActualReturnSourceEntry level remaining state choice ⟨0,by omega⟩)) a=
    componentOf (deleteVertex (selfcoreLiteralNativeChainAdvance level remaining state choice).returned.graph.val
    (selfcoreLiteralActualReturnSourceEntry level remaining state choice ⟨0,by omega⟩)) b ↔ _ at recovered
  rw [selfcore_literal_actual_return_source_header_coordinate] at recovered
  exact recovered

noncomputable def selfcoreLiteralActualComponentSourceLabels :
    LabelIso (Component (deleteVertex (selfcoreLiteralNativeChainAdvance level remaining state choice).returned.graph.val
      (some (selfcoreLiteralNativeChainAdvance level remaining state choice).point))) (Fin (level.size+3)) :=
  selfcoreSourceComponentLabels _
    (selfcoreNativeReturnPhysicalSourceLabel (⟨1,by omega⟩ : Fin (level.size+3)) ⟨2,by omega⟩ state.point)
    (selfcoreLiteralActualReturnSourceEntry level remaining state choice)
    (selfcore_literal_actual_return_source_ENTIRE_entry_coordinates level remaining state choice)
    (selfcore_literal_actual_return_ALL_component_source_fibers level remaining state choice)

theorem selfcore_literal_actual_component_source_ALL_physical_coordinates
    (a : Option (selfcoreLiteralNativeChainAdvance level remaining state choice).carrier) :
    (selfcoreLiteralActualComponentSourceLabels level remaining state choice).forward
      (componentOf (deleteVertex (selfcoreLiteralNativeChainAdvance level remaining state choice).returned.graph.val
        (some (selfcoreLiteralNativeChainAdvance level remaining state choice).point)) a)=
    selfcoreNativeReturnPhysicalSourceLabel (⟨1,by omega⟩ : Fin (level.size+3)) ⟨2,by omega⟩ state.point a := rfl

theorem selfcore_literal_actual_component_ENTIRE_quotient_source_word :
    (quotientListing (optionListing (selfcoreLiteralNativeChainAdvance level remaining state choice).vertices)
      (sccSetoid (deleteVertex (selfcoreLiteralNativeChainAdvance level remaining state choice).returned.graph.val
        (some (selfcoreLiteralNativeChainAdvance level remaining state choice).point)))).elements.map
      (selfcoreLiteralActualComponentSourceLabels level remaining state choice).forward=
    uniqueList ((optionListing (selfcoreLiteralNativeChainAdvance level remaining state choice).vertices).elements.map
      (selfcoreNativeReturnPhysicalSourceLabel (⟨1,by omega⟩ : Fin (level.size+3)) ⟨2,by omega⟩ state.point)) := by
  change (uniqueList ((optionListing (selfcoreLiteralNativeChainAdvance level remaining state choice).vertices).elements.map
    (componentOf _))).map _=_
  rw [selfcore_ordered_uniqueList_map _ (label_iso_injective (selfcoreLiteralActualComponentSourceLabels level remaining state choice))]
  simp only [List.map_map,Function.comp_def,selfcore_literal_actual_component_source_ALL_physical_coordinates]
  rfl

theorem selfcore_literal_actual_component_ENTIRE_ordinary_source_order :
    ((quotientListing (optionListing (selfcoreLiteralNativeChainAdvance level remaining state choice).vertices)
      (sccSetoid (deleteVertex (selfcoreLiteralNativeChainAdvance level remaining state choice).returned.graph.val
        (some (selfcoreLiteralNativeChainAdvance level remaining state choice).point)))).elements.map
      (selfcoreLiteralActualComponentSourceLabels level remaining state choice).forward).filter
        (fun q => decide (q≠(⟨0,by omega⟩ : Fin (level.size+3)) ∧ q≠⟨1,by omega⟩ ∧ q≠⟨2,by omega⟩))=
    (finListing (level.size+3)).elements.filter
      (fun q => decide (q≠(⟨0,by omega⟩ : Fin (level.size+3)) ∧ q≠⟨1,by omega⟩ ∧ q≠⟨2,by omega⟩)) := by
  rw [selfcore_literal_actual_component_ENTIRE_quotient_source_word]
  exact selfcore_literal_M_LAST_dedup_ENTIRE_ordinary_physical_source_order level remaining state choice

end
end ReducibleFlow.Formal


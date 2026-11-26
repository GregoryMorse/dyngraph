module
public import SelfcoreActualMarkedARoleRecovery
public import SelfcoreLiteralChainCanonicalChildLabels

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

theorem selfcore_return_source_ALL_nonchild_fibers_singleton {Q C : Type}
    (child r : Q) (point : C)
    (a b : Option {v : SelfcoreNativeOneChildCarrier Q child C // v≠selfcoreNativeOneChildEntry child point r})
    (same : selfcoreNativeReturnPhysicalSourceLabel child r point a=selfcoreNativeReturnPhysicalSourceLabel child r point b)
    (notChild : selfcoreNativeReturnPhysicalSourceLabel child r point a≠child) : a=b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b =>
      have member : selfcoreNativeOneChildLabel child b.val=r := same.symm
      have native := selfcore_native_one_child_ALL_other_cells_are_singletons child point r notChild b.val member
      exact False.elim (b.property native)
  | some a =>
    cases b with
    | none =>
      have member : selfcoreNativeOneChildLabel child a.val=r := same
      have different : r≠child := member ▸ notChild
      have native := selfcore_native_one_child_ALL_other_cells_are_singletons child point r different a.val member
      exact False.elim (a.property native)
    | some b =>
      have nativeA := selfcore_native_one_child_ALL_other_cells_are_singletons child point
        (selfcoreNativeOneChildLabel child a.val) notChild a.val rfl
      have nativeB := selfcore_native_one_child_ALL_other_cells_are_singletons child point
        (selfcoreNativeOneChildLabel child a.val) notChild b.val same.symm
      exact congrArg some (Subtype.ext (nativeA.trans nativeB.symm))

section
variable (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
  (state : SelfcoreNativeChainState (remaining.length+2))
  (choice : selfcoreLiteralNativeChainChoice level remaining state)

theorem selfcore_actual_marked_M_ALL_body_source_coordinates (a : state.carrier) :
    (selfcoreLiteralActualComponentSourceLabels level remaining state choice).forward
      (markedLevelLabel (selfcoreLiteralActualMarkedReturnState level remaining state choice)
        (some (selfcoreLiteralNativeChainOldEmbedding level remaining state choice a)))=⟨1,by omega⟩ := rfl

theorem selfcore_actual_marked_M_ENTIRE_body_component (a : state.carrier) :
    markedLevelLabel (selfcoreLiteralActualMarkedReturnState level remaining state choice)
      (some (selfcoreLiteralNativeChainOldEmbedding level remaining state choice a))=
    markedLevelLabel (selfcoreLiteralActualMarkedReturnState level remaining state choice)
      (some (selfcoreLiteralNativeChainAdvance level remaining state choice).mark) := by
  apply label_iso_injective (selfcoreLiteralActualComponentSourceLabels level remaining state choice)
  rfl

theorem selfcore_actual_marked_M_mark_is_marked :
    (selfcoreLiteralActualMarkedReturnState level remaining state choice).marks
      (some (selfcoreLiteralNativeChainAdvance level remaining state choice).mark) := by
  refine ⟨rfl,?_⟩
  intro same
  have components := congrArg (fun a => markedLevelLabel
    (selfcoreLiteralActualMarkedReturnState level remaining state choice) (some a)) same
  exact (selfcore_actual_marked_M_ALL_role_distinctness level remaining state choice).1 components

theorem selfcore_actual_marked_M_child_fat (fat : ∃ a : state.carrier,a≠state.mark) :
    MarkedLevelFatChild (selfcoreLiteralActualMarkedReturnState level remaining state choice)
      (markedLevelLabel (selfcoreLiteralActualMarkedReturnState level remaining state choice)
        (some (selfcoreLiteralNativeChainAdvance level remaining state choice).mark)) := by
  obtain ⟨a,different⟩ := fat
  refine ⟨⟨some (selfcoreLiteralNativeChainOldEmbedding level remaining state choice a),
    some (selfcoreLiteralNativeChainAdvance level remaining state choice).mark,?_,rfl,?_⟩,
    some (selfcoreLiteralNativeChainAdvance level remaining state choice).mark,
    selfcore_actual_marked_M_mark_is_marked level remaining state choice,rfl⟩
  · exact selfcore_actual_marked_M_ENTIRE_body_component level remaining state choice a
  · intro same
    have values := congrArg Subtype.val (Option.some.inj same)
    change Sum.inr a=Sum.inr state.mark at values
    exact different (Sum.inr.inj values)

theorem selfcore_actual_marked_M_ALL_other_components_singleton
    (q : MarkedLevelVertex (selfcoreLiteralActualMarkedReturnState level remaining state choice))
    (different : q≠markedLevelLabel (selfcoreLiteralActualMarkedReturnState level remaining state choice)
      (some (selfcoreLiteralNativeChainAdvance level remaining state choice).mark))
    (a : (selfcoreLiteralActualMarkedReturnState level remaining state choice).carrier)
    (member : markedLevelLabel (selfcoreLiteralActualMarkedReturnState level remaining state choice) a=q) :
    a=markedLevelEntry (selfcoreLiteralActualMarkedReturnState level remaining state choice) q := by
  have nonChild : (selfcoreLiteralActualComponentSourceLabels level remaining state choice).forward q≠(⟨1,by omega⟩ : Fin (level.size+3)) := by
    intro same
    apply different
    apply label_iso_injective (selfcoreLiteralActualComponentSourceLabels level remaining state choice)
    exact same
  have physical := congrArg (selfcoreLiteralActualComponentSourceLabels level remaining state choice).forward member
  have entry := congrArg (selfcoreLiteralActualComponentSourceLabels level remaining state choice).forward
    (marked_level_entry_spec (selfcoreLiteralActualMarkedReturnState level remaining state choice) q).1
  have equal := physical.trans entry.symm
  exact selfcore_return_source_ALL_nonchild_fibers_singleton (⟨1,by omega⟩ : Fin (level.size+3)) ⟨2,by omega⟩ state.point
    a (markedLevelEntry (selfcoreLiteralActualMarkedReturnState level remaining state choice) q) equal
    (fun same => nonChild (physical.symm.trans same))

theorem selfcore_actual_marked_M_ENTIRE_child_fiber
    (a : (selfcoreLiteralActualMarkedReturnState level remaining state choice).carrier) :
    markedLevelLabel (selfcoreLiteralActualMarkedReturnState level remaining state choice) a=
      markedLevelLabel (selfcoreLiteralActualMarkedReturnState level remaining state choice)
        (some (selfcoreLiteralNativeChainAdvance level remaining state choice).mark) ↔
    ∃ old : state.carrier,a=some (selfcoreLiteralNativeChainOldEmbedding level remaining state choice old) ∧
      ∀ other : state.carrier,a=some (selfcoreLiteralNativeChainOldEmbedding level remaining state choice other) → other=old := by
  have coordinates : markedLevelLabel (selfcoreLiteralActualMarkedReturnState level remaining state choice) a=
      markedLevelLabel (selfcoreLiteralActualMarkedReturnState level remaining state choice)
        (some (selfcoreLiteralNativeChainAdvance level remaining state choice).mark) ↔
      selfcoreNativeReturnPhysicalSourceLabel (⟨1,by omega⟩ : Fin (level.size+3)) ⟨2,by omega⟩ state.point a=⟨1,by omega⟩ := by
    constructor
    · intro same
      exact congrArg (selfcoreLiteralActualComponentSourceLabels level remaining state choice).forward same
    · intro same
      exact label_iso_injective (selfcoreLiteralActualComponentSourceLabels level remaining state choice) same
  rw [coordinates]
  cases a with
  | none =>
    constructor
    · intro same
      have values := congrArg Fin.val same
      change 2=1 at values
      omega
    · rintro ⟨old,same,_⟩
      cases same
  | some a =>
    have source := selfcore_literal_native_chain_advance_canonical_child_labels level remaining state choice a
    have unique := selfcore_literal_native_chain_advance_canonical_child_unique_old level remaining state choice a
    constructor
    · intro member
      obtain ⟨old,same,only⟩ := unique.mp (source.mpr member)
      exact ⟨old,congrArg some same,fun other same => only other (Option.some.inj same)⟩
    · rintro ⟨old,same,only⟩
      exact source.mp (unique.mpr ⟨old,Option.some.inj same,fun other equal => only other (congrArg some equal)⟩)

end
end ReducibleFlow.Formal


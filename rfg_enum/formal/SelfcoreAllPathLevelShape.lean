module
public import OriginalTowerCoreLevelShape

@[expose] public section

/-! Actual all-path SCC shape follows from the ORIGINAL selfcore predicate;
no core-shape or alphabet correctness hypothesis is imposed on child states. -/
namespace ReducibleFlow.Formal
universe u

theorem selfcore_all_path_physical_fat_marked (state : MarkedStrongState.{u})
    (shape : CoreSelfcoreShape state) {target : MarkedStrongState.{u}}
    (path : MarkedFatReturnPath state target) (q : MarkedLevelVertex target)
    (different : q ≠ markedLevelLabel target target.header)
    (fat : ∃ a b, markedLevelLabel target a = q ∧ markedLevelLabel target b = q ∧ a ≠ b) :
    MarkedLevelFatChild target q := by
  rcases original_tower_all_path_recovery state path with root | ⟨node, iso, roots, marks⟩
  · cases root
    exact selfcore_level_physical_fat_marked state shape q different fat
  · let physical := node.returnState state
    let r := markedLevelTransportChild target physical iso q
    have ne := marked_level_transport_child_nonroot target physical iso roots q different
    have fiber := marked_level_transport_child_fiber target physical iso roots q different
    obtain ⟨a, b, first, second, differentVertices⟩ := fat
    have physicalFat : ∃ a b, markedLevelLabel physical a = r ∧ markedLevelLabel physical b = r ∧ a ≠ b :=
      ⟨iso.forward a, iso.forward b, (fiber a).mp first, (fiber b).mp second,
        fun same => differentVertices (iso_injective iso same)⟩
    have physicalMarked := original_tower_core_physical_fat_marked state shape node r ne physicalFat
    exact (marked_level_transport_child_fat target physical iso roots marks q different).mpr physicalMarked

/-- ALL ordinary unmarked level cells are physical singletons throughout
actual recursion. The only non-singleton cells are actual marked children. -/
theorem selfcore_all_path_unmarked_fiber_singleton (state : MarkedStrongState.{u})
    (shape : CoreSelfcoreShape state) {target : MarkedStrongState.{u}}
    (path : MarkedFatReturnPath state target) (q : MarkedLevelVertex target)
    (different : q ≠ markedLevelLabel target target.header)
    (unmarked : ¬ MarkedLevelRoots target q) :
    ∀ v, markedLevelLabel target v = q ↔ v = markedLevelEntry target q := by
  intro v
  constructor
  · intro member
    by_cases same : v = markedLevelEntry target q
    · exact same
    · have fat := selfcore_all_path_physical_fat_marked state shape path q different
        ⟨v, markedLevelEntry target q, member, (marked_level_entry_spec target q).1, same⟩
      exact False.elim (unmarked fat.2)
  · intro same
    exact same.symm ▸ (marked_level_entry_spec target q).1

end ReducibleFlow.Formal


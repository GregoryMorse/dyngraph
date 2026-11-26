module
public import TowerAncestorHistogramPrefix

@[expose] public section

/-! Actual canonical augmented-level return labels and physical shooter
columns. These interfaces use genuine marked fat children, not an assumed
histogram or arbitrary quotient partition. -/
namespace ReducibleFlow.Formal
universe u

theorem marked_tower_return_entry_fresh (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state) :
    markedLevelEntry (block.returnState state) (markedLevelLabel (block.returnState state) none) = none :=
  (marked_level_return_fresh_fiber state block _).mp (marked_level_entry_spec (block.returnState state) _).1

theorem marked_tower_return_above_original (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state)
    (loopless : Loopless (block.returnState state).relation) (a : {v // block.region v}) :
    MarkedTowerAboveExit (block.returnState state) loopless
      (some (markedLevelLabel (block.returnState state) none)) (some a) ↔
      ∃ b, ¬ block.region b ∧ state.relation a.val b := by
  let child := block.returnState state
  have different : markedLevelLabel child (some a) ≠ markedLevelLabel child none := by
    intro same
    have impossible := (marked_level_return_fresh_fiber state block _).mp same
    cases impossible
  constructor
  · rintro ⟨r, returned, outgoing⟩
    have same := Option.some.inj returned
    rw [← same] at outgoing
    have edge := (marked_tower_outgoing_physical_edge child loopless (some a) _).mp outgoing
    rw [marked_tower_return_entry_fresh state block] at edge
    exact edge.2
  · intro edge
    refine ⟨markedLevelLabel child none, rfl, ?_⟩
    apply (marked_tower_outgoing_physical_edge child loopless (some a) _).mpr
    rw [marked_tower_return_entry_fresh state block]
    exact ⟨different, edge⟩

/-- The entire actual exit-source carrier of a marked fat child consists
of original physical vertices in its old standalone SCC, with an original
arc leaving that SCC. Fresh return vertices are excluded by derivation. -/
theorem marked_tower_return_source_recovery (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state)
    (loopless : Loopless (block.returnState state).relation)
    (q : MarkedLevelVertex (block.returnState state))
    (different : q ≠ markedLevelLabel (block.returnState state) (block.returnState state).header)
    (fat : MarkedLevelFatChild (block.returnState state) q) :
    ∃ d : {v // block.region v},
      markedLevelEntry (block.returnState state) q = some d ∧ d ≠ block.entry ∧
      ∀ v, (markedLevelLabel (block.returnState state) v = q ∧
        ∃ r, (markedTowerLevelData (block.returnState state) loopless).outgoing v r) ↔
        ∃ a : {v // block.region v}, v = some a ∧
          DeletedSCC (inducedRelation state.relation block.region) block.entry d a ∧
          ∃ b, state.relation a.val b ∧
            ¬ (∃ z : {v // block.region v}, b = z.val ∧
              DeletedSCC (inducedRelation state.relation block.region) block.entry d z) := by
  let child := block.returnState state
  obtain ⟨d, entry, ne, fibers⟩ := marked_return_level_fat_child_old_scc state block q different fat
  refine ⟨d, entry, ne, ?_⟩
  intro v
  constructor
  · rintro ⟨member, outgoing⟩
    obtain ⟨a, same, old⟩ := (fibers v).mp member
    subst v
    obtain ⟨target, outside, edge⟩ := (marked_tower_child_exit_iff child loopless q (some a) member).mp outgoing
    refine ⟨a, rfl, old, ?_⟩
    cases target with
    | none =>
      obtain ⟨b, above, edge⟩ := edge
      refine ⟨b, edge, ?_⟩
      rintro ⟨z, same, _⟩
      exact above (same ▸ z.property)
    | some b =>
      refine ⟨b.val, edge, ?_⟩
      rintro ⟨z, same, oldz⟩
      have equal : b = z := Subtype.ext same
      exact outside ((fibers (some b)).mpr ⟨b, rfl, equal.symm ▸ oldz⟩)
  · rintro ⟨a, same, old, b, edge, outside⟩
    subst v
    have member := (fibers (some a)).mpr ⟨a, rfl, old⟩
    refine ⟨member, (marked_tower_child_exit_iff child loopless q (some a) member).mpr ?_⟩
    by_cases parent : block.region b
    · refine ⟨some ⟨b, parent⟩, ?_, edge⟩
      intro inside
      obtain ⟨z, same, oldz⟩ := (fibers (some ⟨b, parent⟩)).mp inside
      exact outside ⟨z, congrArg Subtype.val (Option.some.inj same), oldz⟩
    · refine ⟨none, ?_, b, parent, edge⟩
      intro inside
      obtain ⟨z, impossible, _⟩ := (fibers none).mp inside
      cases impossible

/-- The native return bit g is equivalent to an original physical child
vertex shooting outside its parent; no guessed histogram bit is used. -/
theorem marked_tower_return_shot_original (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state)
    (loopless : Loopless (block.returnState state).relation)
    (q : MarkedLevelVertex (block.returnState state))
    (different : q ≠ markedLevelLabel (block.returnState state) (block.returnState state).header)
    (fat : MarkedLevelFatChild (block.returnState state) q) :
    levelActualReturnShot (markedLevelRelation (block.returnState state))
      (some (markedLevelLabel (block.returnState state) none)) q = true ↔
      ∃ a : {v // block.region v}, markedLevelLabel (block.returnState state) (some a) = q ∧
        ∃ b, ¬ block.region b ∧ state.relation a.val b := by
  let child := block.returnState state
  obtain ⟨_, _, _, fibers⟩ := marked_return_level_fat_child_old_scc state block q different fat
  rw [marked_tower_return_shot_iff_above_source child loopless q
    (some (markedLevelLabel child none))]
  constructor
  · rintro ⟨source, above⟩
    obtain ⟨a, same, _⟩ := (fibers source.val).mp source.property.1
    refine ⟨a, same ▸ source.property.1, ?_⟩
    rw [same] at above
    exact (marked_tower_return_above_original state block loopless a).mp above
  · rintro ⟨a, member, above⟩
    have exit := (marked_tower_return_above_original state block loopless a).mpr above
    obtain ⟨r, returned, outgoing⟩ := exit
    exact ⟨⟨some a, member, r, outgoing⟩, r, returned, outgoing⟩

end ReducibleFlow.Formal


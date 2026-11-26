module
public import TowerReturnHierarchyPullback

@[expose] public section

/-! Complete original physical histogram/native population join. Frame
coordinates are exact regions; no count or histogram correctness is assumed. -/
namespace ReducibleFlow.Formal
universe u
open Classical

theorem tower_original_return_child_selection (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state)
    (q : MarkedLevelVertex (block.returnState state)) (test : state.carrier → Prop) :
    selectionSize (subtypeListing state.vertices (markedTowerReturnPhysicalChild state block q)).elements
      (fun a => test a.val) =
    selectionSize (subtypeListing state.vertices block.region).elements
      (fun a => markedLevelLabel (block.returnState state) (some a) = q ∧ test a.val) := by
  let C := markedTowerReturnPhysicalChild state block q
  let P := fun v => C v ∧ test v
  have first := contained_selection_size state.vertices (S := C) (P := P) (fun _ hit => hit.1)
  have flags : subsetRestriction C P = fun a : {v // C v} => test a.val := by
    funext a
    exact propext ⟨fun hit => hit.2, fun hit => ⟨a.property, hit⟩⟩
  rw [flags] at first
  have supported : ∀ v, P v → block.region v := by
    rintro v ⟨⟨a, same, _⟩, _⟩
    exact same ▸ a.property
  have second := contained_selection_size state.vertices supported
  have parentFlags : subsetRestriction block.region P =
      fun a : {v // block.region v} => markedLevelLabel (block.returnState state) (some a) = q ∧ test a.val := by
    funext a
    apply propext
    constructor
    · rintro ⟨⟨z, same, member⟩, chosen⟩
      have equal : a = z := Subtype.ext same
      exact ⟨equal.symm ▸ member, chosen⟩
    · rintro ⟨member, chosen⟩
      exact ⟨⟨a, rfl, member⟩, chosen⟩
  rw [parentFlags] at second
  exact first.trans second.symm

theorem tower_histogram_native_free_join (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state)
    (loopless : Loopless (block.returnState state).relation) (q : MarkedLevelVertex (block.returnState state))
    (depth : Nat) (frame : TowerPhysicalAncestorFrame state (depth + 1))
    (parentRegion : frame.region depth = block.region)
    (childRegion : frame.region (depth + 1) = markedTowerReturnPhysicalChild state block q) :
    ((finListing depth).elements.map (fun i => towerAncestorHistogram state depth frame i.castSucc)).sum =
    selectionSize (markedTowerExitSources (block.returnState state) loopless q).elements
      (fun a => MarkedTowerAboveExit (block.returnState state) loopless
        (some (markedLevelLabel (block.returnState state) none)) a.val) := by
  rw [tower_ancestor_histogram_prefix, marked_tower_return_free_population_original]
  have predicates : (fun a : {v // frame.region (depth + 1) v} =>
      ∃ i, towerPhysicalMinimumExit state frame a.val = some i ∧ i.val < depth) =
      fun a => ∃ b, ¬ block.region b ∧ state.relation a.val b := by
    funext a
    have iffExit := tower_physical_minimum_prefix state frame a.val depth (by omega)
    rw [parentRegion] at iffExit
    exact propext iffExit
  rw [predicates]
  change selectionSize (subtypeListing state.vertices (frame.region (depth + 1))).elements _ = _
  rw [childRegion]
  exact tower_original_return_child_selection state block q
    (fun v => ∃ b, ¬ block.region b ∧ state.relation v b)

theorem tower_histogram_native_mandatory_join (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state)
    (loopless : Loopless (block.returnState state).relation) (q : MarkedLevelVertex (block.returnState state))
    (different : q ≠ markedLevelLabel (block.returnState state) (block.returnState state).header)
    (fat : MarkedLevelFatChild (block.returnState state) q)
    (depth : Nat) (frame : TowerPhysicalAncestorFrame state (depth + 1))
    (parentRegion : frame.region depth = block.region)
    (childRegion : frame.region (depth + 1) = markedTowerReturnPhysicalChild state block q) :
    towerAncestorHistogram state depth frame ⟨depth, by omega⟩ =
    selectionSize (markedTowerExitSources (block.returnState state) loopless q).elements
      (fun a => ¬ MarkedTowerAboveExit (block.returnState state) loopless
        (some (markedLevelLabel (block.returnState state) none)) a.val) := by
  rw [marked_tower_return_mandatory_population_original state block loopless q different fat]
  have predicates : (fun a : {v // frame.region (depth + 1) v} =>
      towerPhysicalMinimumExit state frame a.val = some ⟨depth, by omega⟩) =
      fun a => (∃ b, ¬ markedTowerReturnPhysicalChild state block q b ∧ state.relation a.val b) ∧
        ¬ (∃ b, ¬ block.region b ∧ state.relation a.val b) := by
    funext a
    have iffExit := tower_physical_minimum_settled state depth frame a.val
    exact propext (by simpa only [parentRegion, childRegion] using iffExit)
  change selectionSize (subtypeListing state.vertices (frame.region (depth + 1))).elements
    (fun a => towerPhysicalMinimumExit state frame a.val = some ⟨depth, by omega⟩) = _
  rw [predicates]
  rw [childRegion]
  exact tower_original_return_child_selection state block q
    (fun v => (∃ b, ¬ markedTowerReturnPhysicalChild state block q b ∧ state.relation v b) ∧
      ¬ (∃ b, ¬ block.region b ∧ state.relation v b))

end ReducibleFlow.Formal


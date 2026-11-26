module
public import SelfcoreChainEdgeCodes
public import LayerAssemblyTrackedKeys

@[expose] public section

/-! The literal innermost alphabet is derived from canonical least fat
original-node selection. No recursive fat child survives at that node. -/
namespace ReducibleFlow.Formal
universe u
open Classical

theorem selfcore_terminal_no_fat_children (state : MarkedStrongState.{u})
    (m : state.carrier)
    (marks : ∀ v, state.marks v → v = state.header ∨ v = m)
    (node : OriginalTowerReturnNode state)
    (least : OriginalLeastFatMarkNode state m node.region node.entry.val)
    (q : MarkedLevelVertex (node.returnState state))
    (different : q ≠ markedLevelLabel (node.returnState state) (node.returnState state).header) :
    ¬ MarkedLevelFatChild (node.returnState state) q := by
  intro fat
  let child := node.returnState state
  obtain ⟨next, d, entry, region, value⟩ := original_tower_child_node_exists state node q different fat
  obtain ⟨marked, mark, label⟩ := fat.2
  have markM : next.region m := by
    cases marked with
    | none => exact False.elim mark
    | some a =>
      have am : a.val = m := (marks a.val mark.1).resolve_left
        (fun same => node.outsideHeader (same ▸ a.property))
      exact am ▸ (region.symm ▸ (show originalTowerChildRegion state node q a.val from ⟨a, rfl, label⟩))
  have noFresh : q ≠ markedLevelLabel child none := by
    intro same
    obtain ⟨a, b, first, second, ne⟩ := fat.1
    exact ne (((original_tower_return_fresh_fiber state node a).mp (first.trans same)).trans
      ((original_tower_return_fresh_fiber state node b).mp (second.trans same)).symm)
  have nextFat : ∃ v, next.region v ∧ v ≠ m := by
    obtain ⟨a, b, first, second, ne⟩ := fat.1
    cases a with
    | none => exact False.elim (noFresh first.symm)
    | some a =>
      cases b with
      | none => exact False.elim (noFresh second.symm)
      | some b =>
        have aIn : next.region a.val := region.symm ▸
          (show originalTowerChildRegion state node q a.val from ⟨a, rfl, first⟩)
        have bIn : next.region b.val := region.symm ▸
          (show originalTowerChildRegion state node q b.val from ⟨b, rfl, second⟩)
        classical
        by_cases am : a.val = m
        · have bm : b.val ≠ m := fun same => ne (congrArg some (Subtype.ext (am.trans same.symm)))
          exact ⟨b.val, bIn, bm⟩
        · exact ⟨a.val, aIn, am⟩
  have contains := least.2.2.2 next.region next.entry.val next.descent markM nextFat
  have forbidden : next.region node.entry.val := contains node.entry.val node.entry.property
  have physical : originalTowerChildRegion state node q node.entry.val := region ▸ forbidden
  obtain ⟨a, same, member⟩ := physical
  have equal : a = node.entry := Subtype.ext same.symm
  rw [equal] at member
  exact different member.symm

/-- EVERY deleted-header physical SCC of the innermost return graph is
an actual singleton, including unmarked fillers and the fresh return. -/
theorem selfcore_terminal_all_fibers_singleton (state : MarkedStrongState.{u})
    (shape : CoreSelfcoreShape state) (m : state.carrier)
    (marks : ∀ v, state.marks v → v = state.header ∨ v = m)
    (node : OriginalTowerReturnNode state)
    (least : OriginalLeastFatMarkNode state m node.region node.entry.val)
    (q : MarkedLevelVertex (node.returnState state))
    (different : q ≠ markedLevelLabel (node.returnState state) (node.returnState state).header) :
    ∀ v, markedLevelLabel (node.returnState state) v = q ↔ v = markedLevelEntry (node.returnState state) q := by
  intro v
  constructor
  · intro member
    classical
    by_cases same : v = markedLevelEntry (node.returnState state) q
    · exact same
    · have fat := original_tower_core_physical_fat_marked state shape node q different
        ⟨v, markedLevelEntry (node.returnState state) q, member,
          (marked_level_entry_spec (node.returnState state) q).1, same⟩
      exact False.elim (selfcore_terminal_no_fat_children state m marks node least q different fat)
  · intro same
    exact same.symm ▸ (marked_level_entry_spec (node.returnState state) q).1

theorem selfcore_terminal_physical_marks (state : MarkedStrongState.{u}) (m : state.carrier)
    (marked : state.marks m) (marks : ∀ v, state.marks v → v = state.header ∨ v = m)
    (node : OriginalTowerReturnNode state) (member : node.region m)
    (v : (node.returnState state).carrier) :
    (node.returnState state).marks v ↔ v = some ⟨m, member⟩ ∧ m ≠ node.entry.val := by
  cases v with
  | none => exact ⟨False.elim, fun same => by cases same.1⟩
  | some a =>
    constructor
    · intro mark
      have same : a.val = m := (marks a.val mark.1).resolve_left
        (fun same => node.outsideHeader (same ▸ a.property))
      exact ⟨congrArg some (Subtype.ext same), fun entry => mark.2 (Subtype.ext (same.trans entry))⟩
    · rintro ⟨same, different⟩
      have physical : a.val = m := congrArg Subtype.val (Option.some.inj same)
      exact ⟨physical.symm ▸ marked, fun entry => different (physical.symm.trans (congrArg Subtype.val entry))⟩

/-- Exact zero-child terminal roles: the entry-mark branch has no proper
mark, while the ordinary-mark branch has exactly its singleton mark SCC. -/
theorem selfcore_terminal_singleton_mark_role (state : MarkedStrongState.{u})
    (m : state.carrier) (marked : state.marks m)
    (marks : ∀ v, state.marks v → v = state.header ∨ v = m)
    (node : OriginalTowerReturnNode state)
    (least : OriginalLeastFatMarkNode state m node.region node.entry.val)
    (q : MarkedLevelVertex (node.returnState state)) :
    markedLevelSingletonMarks (node.returnState state) q ↔
      m ≠ node.entry.val ∧ q = markedLevelLabel (node.returnState state) (some ⟨m, least.2.1⟩) := by
  constructor
  · intro role
    obtain ⟨v, mark, label⟩ := role.2.1
    have physical := (selfcore_terminal_physical_marks state m marked marks node least.2.1 v).mp mark
    exact ⟨physical.2, (physical.1 ▸ label).symm⟩
  · rintro ⟨different, same⟩
    let v : (node.returnState state).carrier := some ⟨m, least.2.1⟩
    have mark : (node.returnState state).marks v :=
      (selfcore_terminal_physical_marks state m marked marks node least.2.1 v).mpr ⟨rfl, different⟩
    have nonroot : q ≠ markedLevelLabel (node.returnState state) (node.returnState state).header := by
      intro root
      have equal : v = (node.returnState state).header :=
        (marked_level_root_fiber (node.returnState state) v).mp (same.symm.trans root)
      exact different (congrArg Subtype.val (Option.some.inj equal))
    exact ⟨nonroot, ⟨v, mark, same.symm⟩,
      selfcore_terminal_no_fat_children state m marks node least q nonroot⟩

theorem selfcore_terminal_native_role_counts (state : MarkedStrongState.{u})
    (m : state.carrier) (marked : state.marks m)
    (marks : ∀ v, state.marks v → v = state.header ∨ v = m)
    (node : OriginalTowerReturnNode state)
    (least : OriginalLeastFatMarkNode state m node.region node.entry.val) :
    selectionSize (markedLevelVertices (node.returnState state)).elements
      (markedLevelChildSlots (node.returnState state)) = 0 ∧
    selectionSize (markedLevelVertices (node.returnState state)).elements
      (markedLevelSingletonMarks (node.returnState state)) =
      if m = node.entry.val then 0 else 1 := by
  classical
  refine ⟨?_, ?_⟩
  · apply (selection_size_zero_iff_absent (markedLevelVertices (node.returnState state)) _).mpr
    intro q slot
    exact selfcore_terminal_no_fat_children state m marks node least q slot.1 slot.2
  · have roles : markedLevelSingletonMarks (node.returnState state) =
        (fun q => q = markedLevelLabel (node.returnState state) (some ⟨m, least.2.1⟩) ∧ m ≠ node.entry.val) := by
      funext q
      exact propext ((selfcore_terminal_singleton_mark_role state m marked marks node least q).trans and_comm)
    rw [roles, selection_size_at_point, bit_value_decide]
    by_cases same : m = node.entry.val
    · simp only [same, ne_eq, not_true_eq_false, ite_false, ite_true]
    · simp only [same, ne_eq, not_false_eq_true, ite_true, ite_false]

end ReducibleFlow.Formal


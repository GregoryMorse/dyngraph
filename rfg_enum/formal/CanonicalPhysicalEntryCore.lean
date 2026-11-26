module
public import MarkedCoreHierarchyRelabeling

@[expose] public section

/-! The canonical core carried on its surviving ORIGINAL physical
labels. This is the core index needed for whole labeled-family grouping,
with the original header and every mark retained explicitly. -/
namespace ReducibleFlow.Formal

universe u

theorem canonical_entry_core_header_image (state : MarkedStrongState.{u}) :
    (canonicalEntryCoreGraphIso state).forward (canonicalMarkedCoreVertex state state.header) =
      ⟨state.header, canonical_core_header_visible state⟩ :=
  Subtype.ext (canonical_core_entry_label_header state)

noncomputable def canonicalPhysicalEntryCore (state : MarkedStrongState.{u}) : MarkedStrongState.{u} where
  carrier := {v // CanonicalCoreVisible state v}
  vertices := subtypeListing state.vertices _
  relation := canonicalEntryCoreRelation state
  header := ⟨state.header, canonical_core_header_visible state⟩
  marks v := state.marks v.val
  strong := graph_iso_strong (canonicalEntryCoreGraphIso state) (canonical_marked_core_strong state)
  headerValid := by
    have strong := graph_iso_strong (canonicalEntryCoreGraphIso state) (canonical_marked_core_strong state)
    have hu := iso_hu (canonicalEntryCoreGraphIso state) (collapse_hu (canonical_marked_core_header_valid state))
    rw [canonical_entry_core_header_image state] at hu
    let listing := subtypeListing state.vertices (CanonicalCoreVisible state)
    exact (finite_collapse_iff_hu listing.elements listing.complete (strong _)).mpr hu

theorem canonical_entry_core_marks_image (state : MarkedStrongState.{u})
    (q : CanonicalMarkedCoreVertex state) :
    (canonicalMarkedCleanCore state).marks q ↔
      (canonicalPhysicalEntryCore state).marks ((canonicalEntryCoreGraphIso state).forward q) := by
  have image : canonicalMarkedCoreVertex state ((canonicalCoreEntryLabels state).forward q).val = q :=
    (canonicalCoreEntryLabels state).left_inverse q
  have original := canonical_marked_core_physical_mark_iff state
    ((canonicalCoreEntryLabels state).forward q).val
  rw [image] at original
  exact original

theorem canonical_physical_entry_core_shape (state : MarkedStrongState.{u}) :
    CoreSelfcoreShape (canonicalPhysicalEntryCore state) :=
  marked_core_selfcore_shape_relabel (canonicalMarkedCleanCore state) (canonicalPhysicalEntryCore state)
    (canonicalEntryCoreGraphIso state) (canonical_entry_core_header_image state)
    (canonical_entry_core_marks_image state) (canonical_core_selfcore_shape state)

theorem canonical_physical_entry_core_position (state : MarkedStrongState.{u})
    (q : {v // CanonicalCoreVisible state v})
    (position : CanonicalInflatablePosition (canonicalMarkedCleanCore state)
      (canonicalMarkedCoreVertex state q.val)) :
    CanonicalInflatablePosition (canonicalPhysicalEntryCore state) q := by
  have moved := marked_core_inflatable_position_relabel (canonicalMarkedCleanCore state)
    (canonicalPhysicalEntryCore state) (canonicalEntryCoreGraphIso state)
    (canonical_entry_core_header_image state) (canonical_entry_core_marks_image state)
    (canonicalMarkedCoreVertex state q.val) position
  change CanonicalInflatablePosition (canonicalPhysicalEntryCore state)
    ((canonicalCoreEntryLabels state).forward ((canonicalCoreEntryLabels state).backward q)) at moved
  rw [(canonicalCoreEntryLabels state).right_inverse] at moved
  exact moved

noncomputable def canonicalPhysicalInflationFrame (state : MarkedStrongState.{u}) :
    CanonicalCoreInflationFrame (canonicalPhysicalEntryCore state) state.carrier where
  vertices := state.vertices
  label a := (canonicalCoreEntryLabels state).forward (canonicalMarkedCoreVertex state a)
  entry := Subtype.val
  entry_in q := (canonicalCoreEntryLabels state).right_inverse q
  noninflatable_singleton := by
    intro q absent a member
    have oldAbsent : ¬ CanonicalInflatablePosition (canonicalMarkedCleanCore state)
        (canonicalMarkedCoreVertex state q.val) :=
      fun position => absent (canonical_physical_entry_core_position state q position)
    have projected := congrArg (canonicalCoreEntryLabels state).backward member
    have same : canonicalMarkedCoreVertex state a = canonicalMarkedCoreVertex state q.val := by
      exact ((canonicalCoreEntryLabels state).left_inverse (canonicalMarkedCoreVertex state a)).symm.trans projected
    have singleton := (canonicalOriginalInflationFrame state).noninflatable_singleton
      (canonicalMarkedCoreVertex state q.val) oldAbsent a same
    have entryEq : (canonicalOriginalInflationFrame state).entry (canonicalMarkedCoreVertex state q.val) = q.val :=
      congrArg Subtype.val ((canonicalCoreEntryLabels state).right_inverse q)
    exact singleton.trans entryEq
  core_loopless q := fun edge => edge.1 rfl
  core_shape := canonical_physical_entry_core_shape state

theorem canonical_physical_inflation_label_fixes_visible (state : MarkedStrongState.{u})
    (q : {v // CanonicalCoreVisible state v}) :
    (canonicalPhysicalInflationFrame state).label q.val = q :=
  (canonicalCoreEntryLabels state).right_inverse q

theorem canonical_physical_inflation_label_marks_iff (state : MarkedStrongState.{u})
    (a : state.carrier) :
    (canonicalPhysicalEntryCore state).marks ((canonicalPhysicalInflationFrame state).label a) ↔ state.marks a := by
  have projected := canonical_core_representative_projection state a
  have physical := canonical_marked_core_physical_mark_iff state (canonicalCoreRepresentative state a)
  rw [projected] at physical
  exact physical.symm.trans (canonical_marked_core_physical_mark_iff state a)

/-- Every physical mark is a surviving original label, without selecting
an additional representative or moving it to a different entry. -/
theorem canonical_physical_inflation_label_mark (state : MarkedStrongState.{u})
    (a : state.carrier) (marked : state.marks a) :
    ((canonicalPhysicalInflationFrame state).label a).val = a :=
  canonical_core_entry_label_mark state a marked

theorem canonical_physical_entry_core_joint_validity (state : MarkedStrongState.{u}) :
    state.AllMarksValid ↔ (canonicalPhysicalEntryCore state).AllMarksValid :=
  (canonical_marked_core_joint_validity_iff state).trans
    (marked_state_joint_validity_relabel (canonicalMarkedCleanCore state) (canonicalPhysicalEntryCore state)
      (canonicalEntryCoreGraphIso state) (canonical_entry_core_marks_image state))

end ReducibleFlow.Formal


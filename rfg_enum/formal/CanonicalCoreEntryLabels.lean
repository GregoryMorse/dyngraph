module
public import CanonicalCoreUnquotient

@[expose] public section

/-! Lossless physical-entry labels for the actual canonical quotient.
The surviving labels are exactly original maximal-region entries and
vertices outside the selected regions.  Original header/marks survive. -/
namespace ReducibleFlow.Formal

universe u

def CanonicalCoreVisible (state : MarkedStrongState.{u}) (v : state.carrier) : Prop :=
  ∀ region : CanonicalCleanRegion state, region.val.1 v → v = region.val.2

noncomputable def canonicalCoreRepresentative (state : MarkedStrongState.{u})
    (v : state.carrier) : state.carrier := by
  classical
  exact if member : ∃ region : CanonicalCleanRegion state, region.val.1 v then
    (Classical.choose member).val.2 else v

theorem canonical_core_region_entry_in (state : MarkedStrongState.{u})
    (region : CanonicalCleanRegion state) : region.val.1 region.val.2 := by
  have hierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete
    (state.strong state.header)).mp state.headerValid
  exact descent_header_in hierarchy region.property.1.1

theorem canonical_core_representative_visible (state : MarkedStrongState.{u})
    (v : state.carrier) : CanonicalCoreVisible state (canonicalCoreRepresentative state v) := by
  classical
  unfold canonicalCoreRepresentative
  split
  · rename_i member
    let selected := Classical.choose member
    intro region entryIn
    have same := canonical_clean_region_overlap_eq state selected region selected.val.2
      (canonical_core_region_entry_in state selected) entryIn
    exact congrArg (fun r : CanonicalCleanRegion state => r.val.2) same
  · rename_i outside
    intro region member
    exact False.elim (outside ⟨region, member⟩)

theorem canonical_core_representative_projection (state : MarkedStrongState.{u})
    (v : state.carrier) :
    canonicalMarkedCoreVertex state (canonicalCoreRepresentative state v) =
      canonicalMarkedCoreVertex state v := by
  classical
  unfold canonicalCoreRepresentative
  split
  · rename_i member
    exact (canonical_marked_core_collapses_to_entry state (Classical.choose member).val.1
      (Classical.choose member).val.2 v (Classical.choose member).property
      (Classical.choose_spec member)).symm
  · rfl

theorem canonical_core_representative_fixes_visible (state : MarkedStrongState.{u})
    (v : state.carrier) (visible : CanonicalCoreVisible state v) :
    canonicalCoreRepresentative state v = v := by
  classical
  unfold canonicalCoreRepresentative
  split
  · rename_i member
    exact (visible (Classical.choose member) (Classical.choose_spec member)).symm
  · rfl

theorem canonical_core_visible_vertex_injective (state : MarkedStrongState.{u})
    (a b : state.carrier) (first : CanonicalCoreVisible state a) (second : CanonicalCoreVisible state b)
    (same : canonicalMarkedCoreVertex state a = canonicalMarkedCoreVertex state b) : a = b := by
  rcases (canonical_marked_core_vertex_eq_iff state a b).mp same
    with eq | ⟨S, e, maximal, ha, hb⟩
  · exact eq
  · exact (first ⟨(S, e), maximal⟩ ha).trans (second ⟨(S, e), maximal⟩ hb).symm

noncomputable def canonicalCoreEntryLabels (state : MarkedStrongState.{u}) :
    LabelIso (CanonicalMarkedCoreVertex state) {v // CanonicalCoreVisible state v} where
  forward := Quotient.lift (fun v =>
    (⟨canonicalCoreRepresentative state v, canonical_core_representative_visible state v⟩ :
      {v // CanonicalCoreVisible state v})) (by
      intro a b same
      apply Subtype.ext
      apply canonical_core_visible_vertex_injective state
        (canonicalCoreRepresentative state a) (canonicalCoreRepresentative state b)
        (canonical_core_representative_visible state a) (canonical_core_representative_visible state b)
      exact (canonical_core_representative_projection state a).trans
        ((Quotient.sound same).trans (canonical_core_representative_projection state b).symm))
  backward v := canonicalMarkedCoreVertex state v.val
  left_inverse := by
    intro q
    induction q using Quotient.inductionOn with
    | h v => exact canonical_core_representative_projection state v
  right_inverse := by
    intro v
    exact Subtype.ext (canonical_core_representative_fixes_visible state v.val v.property)

def canonicalEntryCoreRelation (state : MarkedStrongState.{u})
    (a b : {v // CanonicalCoreVisible state v}) : Prop :=
  canonicalMarkedCoreRelation state (canonicalMarkedCoreVertex state a.val)
    (canonicalMarkedCoreVertex state b.val)

noncomputable def canonicalEntryCoreGraphIso (state : MarkedStrongState.{u}) :
    GraphIso (canonicalMarkedCoreRelation state) (canonicalEntryCoreRelation state) where
  forward := (canonicalCoreEntryLabels state).forward
  backward := (canonicalCoreEntryLabels state).backward
  left_inverse := (canonicalCoreEntryLabels state).left_inverse
  right_inverse := (canonicalCoreEntryLabels state).right_inverse
  edge_iff := by
    intro a b
    change canonicalMarkedCoreRelation state a b ↔
      canonicalMarkedCoreRelation state
        ((canonicalCoreEntryLabels state).backward ((canonicalCoreEntryLabels state).forward a))
        ((canonicalCoreEntryLabels state).backward ((canonicalCoreEntryLabels state).forward b))
    rw [(canonicalCoreEntryLabels state).left_inverse, (canonicalCoreEntryLabels state).left_inverse]

theorem canonical_core_header_visible (state : MarkedStrongState.{u}) :
    CanonicalCoreVisible state state.header :=
  fun region member => False.elim (region.property.1.2.1 member)

theorem canonical_core_mark_visible (state : MarkedStrongState.{u})
    (v : state.carrier) (marked : state.marks v) : CanonicalCoreVisible state v :=
  fun region member => False.elim (region.property.1.2.2 v member marked)

/-- The actual quotient-to-entry selector keeps the precise original
header and every precise physical mark, rather than an anonymous label. -/
theorem canonical_core_entry_label_header (state : MarkedStrongState.{u}) :
    ((canonicalCoreEntryLabels state).forward (canonicalMarkedCoreVertex state state.header)).val =
      state.header :=
  canonical_core_representative_fixes_visible state state.header (canonical_core_header_visible state)

theorem canonical_core_entry_label_mark (state : MarkedStrongState.{u})
    (v : state.carrier) (marked : state.marks v) :
    ((canonicalCoreEntryLabels state).forward (canonicalMarkedCoreVertex state v)).val = v :=
  canonical_core_representative_fixes_visible state v (canonical_core_mark_visible state v marked)

end ReducibleFlow.Formal


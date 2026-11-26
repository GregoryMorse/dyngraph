module
public import TowerCanonicalAncestorFrames

@[expose] public section

/-! Actual augmented-return marked-fat children pull back to ORIGINAL
physical hierarchy children, including their ambient entry certificates. -/
namespace ReducibleFlow.Formal
universe u

theorem tower_return_induced_child_region (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state)
    (d : {v // block.region v}) (v : state.carrier) :
    (∃ a : {v // block.region v}, v = a.val ∧
      DeletedSCC (inducedRelation state.relation block.region) block.entry d a) ↔
      ChildRegion state.relation block.region block.entry.val d.val v := by
  constructor
  · rintro ⟨a, same, different, first, second⟩
    subst v
    exact ⟨a.property, (fun eq => different (Subtype.ext eq)),
      (deleted_reach_induced_iff block.entry d a).mp first,
      (deleted_reach_induced_iff block.entry a d).mp second⟩
  · rintro ⟨member, different, first, second⟩
    exact ⟨⟨v, member⟩, rfl, (fun eq => different (congrArg Subtype.val eq)),
      (deleted_reach_induced_iff block.entry d ⟨v, member⟩).mpr first,
      (deleted_reach_induced_iff block.entry ⟨v, member⟩ d).mpr second⟩

/-- One genuine augmented-return step retains its ORIGINAL physical region
and entry. The original parent descent is extended, not replaced by a new
hierarchy on augmented vertices. -/
theorem tower_return_child_original_descent (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state)
    (parent : HierarchyDescent state.relation (fun _ => True) state.header block.region block.entry.val)
    (q : MarkedLevelVertex (block.returnState state))
    (different : q ≠ markedLevelLabel (block.returnState state) (block.returnState state).header)
    (fat : MarkedLevelFatChild (block.returnState state) q) :
    ∃ d : {v // block.region v},
      markedLevelEntry (block.returnState state) q = some d ∧
      markedTowerReturnPhysicalChild state block q =
        ChildRegion state.relation block.region block.entry.val d.val ∧
      HierarchyDescent state.relation (fun _ => True) state.header
        (markedTowerReturnPhysicalChild state block q) d.val := by
  let child := block.returnState state
  obtain ⟨d, entry, ne, fibers⟩ := marked_return_level_fat_child_old_scc state block q different fat
  have region : markedTowerReturnPhysicalChild state block q =
      ChildRegion state.relation block.region block.entry.val d.val := by
    funext v
    apply propext
    constructor
    · rintro ⟨a, same, member⟩
      obtain ⟨z, equal, old⟩ := (fibers (some a)).mp member
      have az : a = z := Option.some.inj equal
      exact (tower_return_induced_child_region state block d v).mp ⟨a, same, az.symm ▸ old⟩
    · intro member
      obtain ⟨a, same, old⟩ := (tower_return_induced_child_region state block d v).mpr member
      exact ⟨a, same, (fibers (some a)).mpr ⟨a, rfl, old⟩⟩
  have physicalMember : markedTowerReturnPhysicalChild state block q d.val :=
    ⟨d, rfl, (fibers (some d)).mpr ⟨d, rfl, ne, sameSCC_refl _ d⟩⟩
  have ambient : ∀ a b, ¬ markedTowerReturnPhysicalChild state block q a →
      markedTowerReturnPhysicalChild state block q b → state.relation a b → b = d.val := by
    intro a b outside inside edge
    obtain ⟨target, targetEq, targetLabel⟩ := inside
    subst b
    by_cases parentA : block.region a
    · have sourceOutside : ¬ markedLevelLabel child (some ⟨a, parentA⟩) = q :=
        fun label => outside ⟨⟨a, parentA⟩, rfl, label⟩
      have targetEntry := (marked_level_entry_spec child q).2.1 (some ⟨a, parentA⟩) (some target)
        sourceOutside targetLabel edge
      rw [entry] at targetEntry
      exact congrArg Subtype.val (Option.some.inj targetEntry)
    · have same := block.commonEntry a target.val parentA target.property edge
      have member : ChildRegion state.relation block.region block.entry.val d.val target.val :=
        region ▸ ⟨target, rfl, targetLabel⟩
      exact False.elim (member.2.1 same)
  have rootHierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete
    (state.strong state.header)).mp state.headerValid
  have parentHierarchy := descent_hierarchy rootHierarchy parent
  cases parentHierarchy with
  | node rootIn parentEntry headers headersIn children =>
    have oldNe : d.val ≠ block.entry.val := fun eq => ne (Subtype.ext eq)
    have certificate := children d.val d.property oldNe
    have childEntry : ChildRegion state.relation block.region block.entry.val d.val d.val := region ▸ physicalMember
    have same : d.val = headers d.val := common_entry_unique
      (fun member => block.outsideHeader member.1) childEntry (state.strong state.header d.val)
      (by rw [← region]; exact ambient) (entry_from_child certificate)
    rw [← same] at certificate
    have descended : HierarchyDescent state.relation (fun _ => True) state.header
        (ChildRegion state.relation block.region block.entry.val d.val) d.val :=
      .child parent d.property oldNe childEntry certificate
    rw [← region] at descended
    exact ⟨d, entry, region, descended⟩

/-- The actual return step supplies a single ORIGINAL frame containing
both exact parent and child coordinates, without an arbitrary frame input. -/
theorem tower_return_child_original_frame (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state)
    (parent : HierarchyDescent state.relation (fun _ => True) state.header block.region block.entry.val)
    (q : MarkedLevelVertex (block.returnState state))
    (different : q ≠ markedLevelLabel (block.returnState state) (block.returnState state).header)
    (fat : MarkedLevelFatChild (block.returnState state) q) :
    ∃ d : {v // block.region v}, ∃ depth, ∃ frame : TowerPhysicalAncestorFrame state (depth + 1),
      markedLevelEntry (block.returnState state) q = some d ∧
      frame.region depth = block.region ∧ frame.header depth = block.entry.val ∧
      frame.region (depth + 1) = markedTowerReturnPhysicalChild state block q ∧
      frame.header (depth + 1) = d.val := by
  obtain ⟨d, entry, childRegion, path⟩ := tower_return_child_original_descent state block parent q different fat
  obtain ⟨depth, before, parentRegion, parentHeader⟩ := tower_canonical_ancestor_frame_exists state parent
  have rootHierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete
    (state.strong state.header)).mp state.headerValid
  have cert := descent_hierarchy rootHierarchy path
  have member := hierarchy_root_in cert
  have inside : ChildRegion state.relation block.region block.entry.val d.val d.val := childRegion ▸ member
  have ne : d.val ≠ block.entry.val := inside.2.1
  have oldMember : before.region depth d.val := parentRegion.symm ▸ d.property
  have oldNe : d.val ≠ before.header depth := parentHeader.symm ▸ ne
  have oldInside : ChildRegion state.relation (before.region depth) (before.header depth) d.val d.val := by
    rw [parentRegion, parentHeader]
    exact inside
  have oldCert : EntryHierarchy state.relation
      (ChildRegion state.relation (before.region depth) (before.header depth) d.val) d.val := by
    rw [parentRegion, parentHeader, ← childRegion]
    exact cert
  refine ⟨d, depth, towerAncestorAppend state before d.val d.val oldMember oldNe oldInside oldCert, entry, ?_, ?_, ?_, ?_⟩
  · simpa only [towerAncestorAppend, Nat.le_refl, ite_true] using parentRegion
  · simpa only [towerAncestorAppend, Nat.le_refl, ite_true] using parentHeader
  · simp only [towerAncestorAppend, ite_eq_right (show ¬ depth + 1 ≤ depth by omega), parentRegion, parentHeader, childRegion]
  · simp only [towerAncestorAppend, ite_eq_right (show ¬ depth + 1 ≤ depth by omega)]

end ReducibleFlow.Formal


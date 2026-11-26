module
public import SelfcoreCanonicalOneChildPhysicalLabels

@[expose] public section

/-! BOTH original augmented child-shooter/minimum-row label maps and exact
physical shot masks. Fresh return vertices are excluded by genuine fatness. -/
namespace ReducibleFlow.Formal
open Classical
universe u
section
variable (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state)
    (loopless : Loopless (block.returnState state).relation)
    (q : MarkedLevelVertex (block.returnState state))
    (different : q≠markedLevelLabel (block.returnState state) (block.returnState state).header)
    (fat : MarkedLevelFatChild (block.returnState state) q)
    (d : Nat) (frame : TowerPhysicalAncestorFrame state (d+1))
    (parentRegion : frame.region d=block.region)
    (childRegion : frame.region (d+1)=markedTowerReturnPhysicalChild state block q)

include different fat

public theorem portPrivate_SelfcoreActualCanonicalMinimumShooterLabels_noFresh : markedLevelLabel (block.returnState state) none≠q := by
  obtain ⟨_entry,_entryEq,_different,fibers⟩ := marked_return_level_fat_child_old_scc state block q different fat
  intro member
  obtain ⟨a,impossible,_⟩ := (fibers none).mp member
  cases impossible

public noncomputable def portPrivate_SelfcoreActualCanonicalMinimumShooterLabels_sourceToMinimum
    (source : MarkedTowerExitSource (block.returnState state) loopless q) :
    {a : {v // frame.region (d+1) v} // ∃ b, ¬ frame.region (d+1) b ∧ state.relation a.val b} := by
  cases value : source.val with
  | none => exact False.elim (portPrivate_SelfcoreActualCanonicalMinimumShooterLabels_noFresh state block q different fat (value ▸ source.property.1))
  | some a =>
    have member : markedLevelLabel (block.returnState state) (some a)=q := value ▸ source.property.1
    have outgoing : ∃ r,(markedTowerLevelData (block.returnState state) loopless).outgoing (some a) r :=
      value ▸ source.property.2
    have inside : frame.region (d+1) a.val := by
      rw [childRegion]
      exact ⟨a,rfl,member⟩
    have exterior := (marked_tower_return_exit_original state block loopless q
      (portPrivate_SelfcoreActualCanonicalMinimumShooterLabels_noFresh state block q different fat) a member).mp outgoing
    refine ⟨⟨a.val,inside⟩,?_⟩
    simpa only [childRegion] using exterior

public noncomputable def portPrivate_SelfcoreActualCanonicalMinimumShooterLabels_minimumToSource
    (a : {a : {v // frame.region (d+1) v} // ∃ b, ¬ frame.region (d+1) b ∧ state.relation a.val b}) :
    MarkedTowerExitSource (block.returnState state) loopless q := by
  let original : {v // block.region v} := ⟨a.val.val,by
    rw [← parentRegion]
    exact tower_ancestor_frame_nested state frame d (d+1) (by omega) (by omega) a.val.val a.val.property⟩
  have physical : markedTowerReturnPhysicalChild state block q a.val.val := childRegion ▸ a.val.property
  have member : markedLevelLabel (block.returnState state) (some original)=q := by
    obtain ⟨z,same,member⟩ := physical
    have equal : original=z := Subtype.ext same
    exact equal.symm ▸ member
  refine ⟨some original,member,?_⟩
  apply (marked_tower_return_exit_original state block loopless q
    (portPrivate_SelfcoreActualCanonicalMinimumShooterLabels_noFresh state block q different fat) original member).mpr
  simpa only [childRegion] using a.property

noncomputable def selfcoreActualCanonicalMinimumShooterLabels :
    LabelIso (MarkedTowerExitSource (block.returnState state) loopless q)
      {a : {v // frame.region (d+1) v} // ∃ b, ¬ frame.region (d+1) b ∧ state.relation a.val b} where
  forward := portPrivate_SelfcoreActualCanonicalMinimumShooterLabels_sourceToMinimum state block loopless q different fat d frame childRegion
  backward := portPrivate_SelfcoreActualCanonicalMinimumShooterLabels_minimumToSource state block loopless q different fat d frame parentRegion childRegion
  left_inverse := by
    rintro ⟨value,member,outgoing⟩
    apply Subtype.ext
    cases value with
    | none => exact False.elim (portPrivate_SelfcoreActualCanonicalMinimumShooterLabels_noFresh state block q different fat member)
    | some a => exact congrArg some (Subtype.ext rfl)
  right_inverse := by
    intro a
    apply Subtype.ext
    apply Subtype.ext
    simp only [portPrivate_SelfcoreActualCanonicalMinimumShooterLabels_minimumToSource,portPrivate_SelfcoreActualCanonicalMinimumShooterLabels_sourceToMinimum]

noncomputable def selfcoreActualCanonicalShooterMinimumAssignment
    (source : MarkedTowerExitSource (block.returnState state) loopless q) : Fin (d+1) :=
  selfcoreActualMinimumAssignment state d frame
    ((selfcoreActualCanonicalMinimumShooterLabels state block loopless q different fat d frame parentRegion childRegion).forward source)

theorem selfcore_actual_canonical_shooter_minimum_ALL_parent_shot_masks
    (source : MarkedTowerExitSource (block.returnState state) loopless q) :
  (selfcoreActualCanonicalShooterMinimumAssignment state block loopless q different fat d frame parentRegion childRegion source).val<d ↔
    (block.returnState state).relation source.val none := by
  rcases source with ⟨value,member,outgoing⟩
  cases value with
  | none => exact False.elim (portPrivate_SelfcoreActualCanonicalMinimumShooterLabels_noFresh state block q different fat member)
  | some a =>
    let source : MarkedTowerExitSource (block.returnState state) loopless q := ⟨some a,member,outgoing⟩
    let original := (selfcoreActualCanonicalMinimumShooterLabels state block loopless q different fat d frame parentRegion childRegion).forward source
    have physical := selfcore_original_minimum_assignment_ALL_actual_M_physical_return_shots
      state block d frame parentRegion original
    have same : original.val.val=a.val := rfl
    change _ ↔ ∃ b, ¬ block.region b ∧ state.relation a.val b
    change _ ↔ ∃ b, ¬ block.region b ∧ state.relation original.val.val b at physical
    rw [same] at physical
    exact physical

noncomputable def selfcoreActualCanonicalReturnRowSourceLabels :
  LabelIso
    {a : SelfcoreTowerCell (markedLevelLabel (block.returnState state)) q //
      returnRelation (block.returnState state).relation
        (fun v => markedLevelLabel (block.returnState state) v=q)
        ⟨markedLevelEntry (block.returnState state) q,(marked_level_entry_spec (block.returnState state) q).1⟩
        (some a) none}
    (MarkedTowerExitSource (block.returnState state) loopless q) where
  forward := fun a => ⟨a.val.val,a.val.property,
    (marked_tower_child_exit_iff (block.returnState state) loopless q a.val.val a.val.property).mpr a.property⟩
  backward := fun source => ⟨⟨source.val,source.property.1⟩,
    (marked_tower_child_exit_iff (block.returnState state) loopless q source.val source.property.1).mp source.property.2⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

noncomputable def selfcoreActualCanonicalReturnShooterMinimumLabels :=
  (selfcoreActualCanonicalReturnRowSourceLabels state block loopless q).trans
    (selfcoreActualCanonicalMinimumShooterLabels state block loopless q different fat d frame parentRegion childRegion)

theorem selfcore_actual_canonical_RETURN_shooter_minimum_ALL_native_physical_masks
    (source : {a : SelfcoreTowerCell (markedLevelLabel (block.returnState state)) q //
      returnRelation (block.returnState state).relation
        (fun v => markedLevelLabel (block.returnState state) v=q)
        ⟨markedLevelEntry (block.returnState state) q,(marked_level_entry_spec (block.returnState state) q).1⟩
        (some a) none}) :
  (selfcoreActualMinimumAssignment state d frame
    ((selfcoreActualCanonicalReturnShooterMinimumLabels state block loopless q different fat d frame parentRegion childRegion).forward source)).val<d ↔
    (block.returnState state).relation source.val.val none :=
  selfcore_actual_canonical_shooter_minimum_ALL_parent_shot_masks state block loopless q different fat d frame parentRegion childRegion
    ((selfcoreActualCanonicalReturnRowSourceLabels state block loopless q).forward source)

end
end ReducibleFlow.Formal


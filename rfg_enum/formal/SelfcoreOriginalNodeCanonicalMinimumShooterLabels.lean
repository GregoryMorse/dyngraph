module
public import SelfcoreOriginalNodeMPhysicalPrimitive

@[expose] public section

/-! ALL recovered original-node child shooters/minimum rows, with BOTH inverse
maps and exact physical parent-return masks. No top-header escape is assumed. -/
namespace ReducibleFlow.Formal
open Classical
universe u
section
variable (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
    (loopless : Loopless (node.returnState state).relation)
    (q : MarkedLevelVertex (node.returnState state))
    (different : q≠markedLevelLabel (node.returnState state) (node.returnState state).header)
    (fat : MarkedLevelFatChild (node.returnState state) q)
    (d : Nat) (frame : TowerPhysicalAncestorFrame state (d+1))
    (parentRegion : frame.region d=node.region)
    (childRegion : frame.region (d+1)=originalTowerChildRegion state node q)

include different fat

public theorem portPrivate_SelfcoreOriginalNodeCanonicalMinimumShooterLabels_noFresh : markedLevelLabel (node.returnState state) none≠q := by
  obtain ⟨_entry,_entryEq,_different,fibers⟩ := original_tower_child_physical_scc state node q different fat
  intro member
  obtain ⟨a,impossible,_⟩ := (fibers none).mp member
  cases impossible

public noncomputable def portPrivate_SelfcoreOriginalNodeCanonicalMinimumShooterLabels_sourceToMinimum
    (source : MarkedTowerExitSource (node.returnState state) loopless q) :
    {a : {v // frame.region (d+1) v} // ∃ b, ¬ frame.region (d+1) b ∧ state.relation a.val b} := by
  cases value : source.val with
  | none => exact False.elim (portPrivate_SelfcoreOriginalNodeCanonicalMinimumShooterLabels_noFresh state node q different fat (value ▸ source.property.1))
  | some a =>
    have member : markedLevelLabel (node.returnState state) (some a)=q := value ▸ source.property.1
    have outgoing : ∃ r,(markedTowerLevelData (node.returnState state) loopless).outgoing (some a) r :=
      value ▸ source.property.2
    have inside : frame.region (d+1) a.val := by
      rw [childRegion]
      exact ⟨a,rfl,member⟩
    have exterior := (selfcore_original_node_return_exit_physical state node loopless q
      (portPrivate_SelfcoreOriginalNodeCanonicalMinimumShooterLabels_noFresh state node q different fat) a member).mp outgoing
    refine ⟨⟨a.val,inside⟩,?_⟩
    simpa only [childRegion] using exterior

public noncomputable def portPrivate_SelfcoreOriginalNodeCanonicalMinimumShooterLabels_minimumToSource
    (a : {a : {v // frame.region (d+1) v} // ∃ b, ¬ frame.region (d+1) b ∧ state.relation a.val b}) :
    MarkedTowerExitSource (node.returnState state) loopless q := by
  let original : {v // node.region v} := ⟨a.val.val,by
    rw [← parentRegion]
    exact tower_ancestor_frame_nested state frame d (d+1) (by omega) (by omega) a.val.val a.val.property⟩
  have physical : originalTowerChildRegion state node q a.val.val := childRegion ▸ a.val.property
  have member : markedLevelLabel (node.returnState state) (some original)=q := by
    obtain ⟨z,same,member⟩ := physical
    have equal : original=z := Subtype.ext same
    exact equal.symm ▸ member
  refine ⟨some original,member,?_⟩
  apply (selfcore_original_node_return_exit_physical state node loopless q
    (portPrivate_SelfcoreOriginalNodeCanonicalMinimumShooterLabels_noFresh state node q different fat) original member).mpr
  simpa only [childRegion] using a.property

noncomputable def selfcoreOriginalNodeCanonicalMinimumShooterLabels :
    LabelIso (MarkedTowerExitSource (node.returnState state) loopless q)
      {a : {v // frame.region (d+1) v} // ∃ b, ¬ frame.region (d+1) b ∧ state.relation a.val b} where
  forward := portPrivate_SelfcoreOriginalNodeCanonicalMinimumShooterLabels_sourceToMinimum state node loopless q different fat d frame childRegion
  backward := portPrivate_SelfcoreOriginalNodeCanonicalMinimumShooterLabels_minimumToSource state node loopless q different fat d frame parentRegion childRegion
  left_inverse := by
    rintro ⟨value,member,outgoing⟩
    apply Subtype.ext
    cases value with
    | none => exact False.elim (portPrivate_SelfcoreOriginalNodeCanonicalMinimumShooterLabels_noFresh state node q different fat member)
    | some a => exact congrArg some (Subtype.ext rfl)
  right_inverse := by
    intro a
    apply Subtype.ext
    apply Subtype.ext
    simp only [portPrivate_SelfcoreOriginalNodeCanonicalMinimumShooterLabels_minimumToSource,portPrivate_SelfcoreOriginalNodeCanonicalMinimumShooterLabels_sourceToMinimum]

noncomputable def selfcoreOriginalNodeCanonicalShooterMinimumAssignment
    (source : MarkedTowerExitSource (node.returnState state) loopless q) : Fin (d+1) :=
  selfcoreActualMinimumAssignment state d frame
    ((selfcoreOriginalNodeCanonicalMinimumShooterLabels state node loopless q different fat d frame parentRegion childRegion).forward source)

theorem selfcore_original_node_canonical_shooter_minimum_ALL_parent_shot_masks
    (source : MarkedTowerExitSource (node.returnState state) loopless q) :
  (selfcoreOriginalNodeCanonicalShooterMinimumAssignment state node loopless q different fat d frame parentRegion childRegion source).val<d ↔
    (node.returnState state).relation source.val none := by
  rcases source with ⟨value,member,outgoing⟩
  cases value with
  | none => exact False.elim (portPrivate_SelfcoreOriginalNodeCanonicalMinimumShooterLabels_noFresh state node q different fat member)
  | some a =>
    let source : MarkedTowerExitSource (node.returnState state) loopless q := ⟨some a,member,outgoing⟩
    let original := (selfcoreOriginalNodeCanonicalMinimumShooterLabels state node loopless q different fat d frame parentRegion childRegion).forward source
    have recovered := selfcore_actual_minimum_assignment_recovers_original_signature state d frame original
    have exterior := tower_physical_minimum_prefix state frame original.val.val d (by omega)
    rw [parentRegion] at exterior
    have physical : (selfcoreActualMinimumAssignment state d frame original).val<d ↔
        ∃ b, ¬ node.region b ∧ state.relation original.val.val b := by
      apply Iff.trans ?_ exterior
      constructor
      · intro before; exact ⟨_,recovered,before⟩
      · rintro ⟨i,found,before⟩
        have same := Option.some.inj (recovered.symm.trans found)
        exact same.symm ▸ before
    have same : original.val.val=a.val := rfl
    change _ ↔ ∃ b, ¬ node.region b ∧ state.relation a.val b
    rw [same] at physical
    exact physical

noncomputable def selfcoreOriginalNodeCanonicalReturnRowSourceLabels :
  LabelIso
    {a : SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q //
      returnRelation (node.returnState state).relation
        (fun v => markedLevelLabel (node.returnState state) v=q)
        ⟨markedLevelEntry (node.returnState state) q,(marked_level_entry_spec (node.returnState state) q).1⟩
        (some a) none}
    (MarkedTowerExitSource (node.returnState state) loopless q) where
  forward := fun a => ⟨a.val.val,a.val.property,
    (marked_tower_child_exit_iff (node.returnState state) loopless q a.val.val a.val.property).mpr a.property⟩
  backward := fun source => ⟨⟨source.val,source.property.1⟩,
    (marked_tower_child_exit_iff (node.returnState state) loopless q source.val source.property.1).mp source.property.2⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

noncomputable def selfcoreOriginalNodeCanonicalReturnShooterMinimumLabels :=
  (selfcoreOriginalNodeCanonicalReturnRowSourceLabels state node loopless q).trans
    (selfcoreOriginalNodeCanonicalMinimumShooterLabels state node loopless q different fat d frame parentRegion childRegion)

theorem selfcore_original_node_canonical_RETURN_shooter_minimum_ALL_native_physical_masks
    (source : {a : SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q //
      returnRelation (node.returnState state).relation
        (fun v => markedLevelLabel (node.returnState state) v=q)
        ⟨markedLevelEntry (node.returnState state) q,(marked_level_entry_spec (node.returnState state) q).1⟩
        (some a) none}) :
  (selfcoreActualMinimumAssignment state d frame
    ((selfcoreOriginalNodeCanonicalReturnShooterMinimumLabels state node loopless q different fat d frame parentRegion childRegion).forward source)).val<d ↔
    (node.returnState state).relation source.val.val none :=
  selfcore_original_node_canonical_shooter_minimum_ALL_parent_shot_masks state node loopless q different fat d frame parentRegion childRegion
    ((selfcoreOriginalNodeCanonicalReturnRowSourceLabels state node loopless q).forward source)

end
end ReducibleFlow.Formal


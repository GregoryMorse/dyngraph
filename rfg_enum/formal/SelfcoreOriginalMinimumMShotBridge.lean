module
public import SelfcoreOriginalMPhysicalShotGuard
public import SelfcoreActualMinimumHistogram

@[expose] public section

/-! Canonical original-arc minimum assignments determine physical M return
shots and the literal reverse guard, without an assumed tag/shot equivalence. -/
namespace ReducibleFlow.Formal
open Classical
universe u

theorem selfcore_original_minimum_assignment_optional_iff_parent_return_arc
    (state : MarkedStrongState.{u}) (d : Nat) (frame : TowerPhysicalAncestorFrame state (d+1))
    (entry : {v // frame.region d v})
    (a : {a : {v // frame.region (d+1) v} // ∃ b, ¬ frame.region (d+1) b ∧ state.relation a.val b}) :
  (selfcoreActualMinimumAssignment state d frame a).val<d ↔
    returnRelation state.relation (frame.region d) entry
      (some (towerAncestorParentSource state d frame a.val)) none := by
  have recovered := selfcore_actual_minimum_assignment_recovers_original_signature state d frame a
  have optional : (selfcoreActualMinimumAssignment state d frame a).val<d ↔
      ∃ i,towerPhysicalMinimumExit state frame a.val.val=some i ∧ i.val<d := by
    constructor
    · intro before; exact ⟨_,recovered,before⟩
    · rintro ⟨i,found,before⟩
      have same := Option.some.inj (recovered.symm.trans found)
      exact same.symm ▸ before
  exact optional.trans (tower_ancestor_return_free state d frame entry
    (towerAncestorParentSource state d frame a.val))

theorem selfcore_original_minimum_assignment_ALL_actual_M_physical_return_shots
    (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state)
    (d : Nat) (frame : TowerPhysicalAncestorFrame state (d+1))
    (parentRegion : frame.region d=block.region)
    (a : {a : {v // frame.region (d+1) v} // ∃ b, ¬ frame.region (d+1) b ∧ state.relation a.val b}) :
  (selfcoreActualMinimumAssignment state d frame a).val<d ↔
    (block.returnState state).relation
      (some ⟨a.val.val,by
        rw [← parentRegion]
        exact tower_ancestor_frame_nested state frame d (d+1) (by omega) (by omega) a.val.val a.val.property⟩) none := by
  have recovered := selfcore_actual_minimum_assignment_recovers_original_signature state d frame a
  have exterior :=  tower_physical_minimum_prefix state frame a.val.val d (by omega)
  rw [parentRegion] at exterior
  change _ ↔ ∃ b, ¬ block.region b ∧ state.relation a.val.val b
  apply Iff.trans ?_ exterior
  constructor
  · intro before; exact ⟨_,recovered,before⟩
  · rintro ⟨i,found,before⟩
    have same := Option.some.inj (recovered.symm.trans found)
    exact same.symm ▸ before

theorem selfcore_original_minimum_assignment_ALL_actual_M_mandatory_mask
    (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state)
    (d : Nat) (frame : TowerPhysicalAncestorFrame state (d+1))
    (parentRegion : frame.region d=block.region)
    (a : {a : {v // frame.region (d+1) v} // ∃ b, ¬ frame.region (d+1) b ∧ state.relation a.val b}) :
  (¬ (selfcoreActualMinimumAssignment state d frame a).val<d) ↔
    ¬ (block.returnState state).relation
      (some ⟨a.val.val,by
        rw [← parentRegion]
        exact tower_ancestor_frame_nested state frame d (d+1) (by omega) (by omega) a.val.val a.val.property⟩) none :=
  not_congr (selfcore_original_minimum_assignment_ALL_actual_M_physical_return_shots
    state block d frame parentRegion a)

theorem selfcore_original_minimum_assignment_actual_M_literal_guard_NO_assumed_guard
    (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state)
    (loopless : Loopless (block.returnState state).relation)
    (q : MarkedLevelVertex (block.returnState state))
    (different : q≠markedLevelLabel (block.returnState state) (block.returnState state).header)
    (fat : MarkedLevelFatChild (block.returnState state) q)
    (d : Nat) (frame : TowerPhysicalAncestorFrame state (d+1))
    (parentRegion : frame.region d=block.region)
    (childRegion : frame.region (d+1)=markedTowerReturnPhysicalChild state block q)
    (physicalQ t : Nat) (previous : List (List Nat × Nat)) :
  standaloneValidHeaderSelfcoreReverseGuard
    (([physicalQ,bitValue (levelActualReturnShot (markedLevelRelation (block.returnState state))
      (some (markedLevelLabel (block.returnState state) none)) q)],t)::previous)
    (selectionSize (selfcoreActualMinimumRows state d frame).elements
      (fun a => (selfcoreActualMinimumAssignment state d frame a).val<d))=true := by
  have scalar := selfcore_actual_minimum_histogram_native_scalar_and_shot
    state block loopless q different fat d frame parentRegion childRegion
  have populations := selfcore_physical_histogram_prefix_last_populations
    (selfcoreActualMinimumRows state d frame) d (selfcoreActualMinimumAssignment state d frame)
  have shot := scalar.2
  rw [populations.1] at shot
  by_cases seen : levelActualReturnShot (markedLevelRelation (block.returnState state))
      (some (markedLevelLabel (block.returnState state) none)) q=true
  · have positive := shot.mp seen
    simp [standaloneValidHeaderSelfcoreReverseGuard,standaloneValidHeaderSelfcoreContextPreviousShot,
      seen,bitValue,positive]
  · have falseBit : levelActualReturnShot (markedLevelRelation (block.returnState state))
        (some (markedLevelLabel (block.returnState state) none)) q=false := by
      cases found : levelActualReturnShot (markedLevelRelation (block.returnState state))
        (some (markedLevelLabel (block.returnState state) none)) q <;> simp_all
    have empty : selectionSize (selfcoreActualMinimumRows state d frame).elements
        (fun a => (selfcoreActualMinimumAssignment state d frame a).val<d)=0 := by
      have notPositive : ¬ 0<selectionSize (selfcoreActualMinimumRows state d frame).elements
          (fun a => (selfcoreActualMinimumAssignment state d frame a).val<d) :=
        fun positive => seen (shot.mpr positive)
      omega
    simp [standaloneValidHeaderSelfcoreReverseGuard,standaloneValidHeaderSelfcoreContextPreviousShot,
      falseBit,bitValue,empty]

theorem selfcore_actual_original_child_extraction_HAS_minimum_masks_and_literal_M_guard
    (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state)
    (parent : HierarchyDescent state.relation (fun _ => True) state.header block.region block.entry.val)
    (loopless : Loopless (block.returnState state).relation)
    (q : MarkedLevelVertex (block.returnState state))
    (different : q≠markedLevelLabel (block.returnState state) (block.returnState state).header)
    (fat : MarkedLevelFatChild (block.returnState state) q)
    (physicalQ t : Nat) (previous : List (List Nat × Nat)) :
  ∃ d,∃ frame : TowerPhysicalAncestorFrame state (d+1),
    frame.region d=block.region ∧
    frame.region (d+1)=markedTowerReturnPhysicalChild state block q ∧
    standaloneValidHeaderSelfcoreReverseGuard
      (([physicalQ,bitValue (levelActualReturnShot (markedLevelRelation (block.returnState state))
        (some (markedLevelLabel (block.returnState state) none)) q)],t)::previous)
      (selectionSize (selfcoreActualMinimumRows state d frame).elements
        (fun a => (selfcoreActualMinimumAssignment state d frame a).val<d))=true ∧
    ∀ a : {a : {v // frame.region (d+1) v} // ∃ b, ¬ frame.region (d+1) b ∧ state.relation a.val b},
      (selfcoreActualMinimumAssignment state d frame a).val<d ↔
        ∃ b, ¬ block.region b ∧ state.relation a.val.val b := by
  obtain ⟨_entry,d,frame,_entryEq,parentRegion,_parentHeader,childRegion,_childHeader⟩ :=
    tower_return_child_original_frame state block parent q different fat
  refine ⟨d,frame,parentRegion,childRegion,?_,?_⟩
  · exact selfcore_original_minimum_assignment_actual_M_literal_guard_NO_assumed_guard
      state block loopless q different fat d frame parentRegion childRegion physicalQ t previous
  · intro a
    exact selfcore_original_minimum_assignment_ALL_actual_M_physical_return_shots
      state block d frame parentRegion a

end ReducibleFlow.Formal


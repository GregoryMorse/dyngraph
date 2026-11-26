module
public import SelfcoreReturnIsoShooterTransport

@[expose] public section

/-! Every actual parent return shooter has an original global minimum tag.
The complete native shooter carrier is transported with BOTH inverse maps. -/
namespace ReducibleFlow.Formal
open Classical
universe u

noncomputable def selfcoreOriginalNodeParentMinimumAssignment
    (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
    (depth : Nat) (frame : TowerPhysicalAncestorFrame state (depth+1))
    (parentRegion : frame.region depth=node.region)
    (source : {a : {v // node.region v} // (node.returnState state).relation (some a) none}) : Fin depth :=
  let exterior : ∃ b, ¬ frame.region depth b ∧ state.relation source.val.val b := by
    have physical : ∃ b, ¬ node.region b ∧ state.relation source.val.val b := source.property
    simpa only [parentRegion] using physical
  let evidence := (tower_physical_minimum_prefix state frame source.val.val depth (by omega)).mpr exterior
  ⟨(Classical.choose evidence).val,(Classical.choose_spec evidence).2⟩

theorem selfcore_original_node_parent_minimum_assignment_RECOVERS_global_signature
    (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
    (depth : Nat) (frame : TowerPhysicalAncestorFrame state (depth+1))
    (parentRegion : frame.region depth=node.region)
    (source : {a : {v // node.region v} // (node.returnState state).relation (some a) none}) :
  towerPhysicalMinimumExit state frame source.val.val=
    some ((selfcoreOriginalNodeParentMinimumAssignment state node depth frame parentRegion source).castSucc) := by
  let exterior : ∃ b, ¬ frame.region depth b ∧ state.relation source.val.val b := by
    have physical : ∃ b, ¬ node.region b ∧ state.relation source.val.val b := source.property
    simpa only [parentRegion] using physical
  let evidence := (tower_physical_minimum_prefix state frame source.val.val depth (by omega)).mpr exterior
  have recovered := (Classical.choose_spec evidence).1
  have same : Classical.choose evidence=
      (selfcoreOriginalNodeParentMinimumAssignment state node depth frame parentRegion source).castSucc := Fin.ext rfl
  exact recovered.trans (congrArg some same)

theorem selfcore_original_node_parent_minimum_assignment_ALL_original_prefix_getters
    (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
    (depth : Nat) (frame : TowerPhysicalAncestorFrame state (depth+1))
    (parentRegion : frame.region depth=node.region)
    (source : {a : {v // node.region v} // (node.returnState state).relation (some a) none})
    (j : Nat) (bounded : j≤depth) :
  (selfcoreOriginalNodeParentMinimumAssignment state node depth frame parentRegion source).val<j ↔
    ∃ b, ¬ frame.region j b ∧ state.relation source.val.val b := by
  have recovered := selfcore_original_node_parent_minimum_assignment_RECOVERS_global_signature
    state node depth frame parentRegion source
  apply Iff.trans ?_ (tower_physical_minimum_prefix state frame source.val.val j (by omega))
  constructor
  · intro before; exact ⟨_,recovered,before⟩
  · rintro ⟨i,found,before⟩
    have same := Option.some.inj (recovered.symm.trans found)
    have values := congrArg Fin.val same
    change (selfcoreOriginalNodeParentMinimumAssignment state node depth frame parentRegion source).val=i.val at values
    exact values.symm ▸ before

theorem selfcore_original_parent_child_minimum_tags_ALL_same_physical_sources
    (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
    (depth : Nat) (frame : TowerPhysicalAncestorFrame state (depth+1))
    (parentRegion : frame.region depth=node.region)
    (parent : {a : {v // node.region v} // (node.returnState state).relation (some a) none})
    (child : {a : {v // frame.region (depth+1) v} // ∃ b, ¬ frame.region (depth+1) b ∧ state.relation a.val b})
    (samePhysical : child.val.val=parent.val.val) :
  (selfcoreOriginalNodeParentMinimumAssignment state node depth frame parentRegion parent).castSucc=
    selfcoreActualMinimumAssignment state depth frame child := by
  have parentRecovered := selfcore_original_node_parent_minimum_assignment_RECOVERS_global_signature
    state node depth frame parentRegion parent
  have childRecovered := selfcore_actual_minimum_assignment_recovers_original_signature state depth frame child
  have sameGetter := congrArg (towerPhysicalMinimumExit state frame) samePhysical
  exact Option.some.inj (parentRecovered.symm.trans (sameGetter.symm.trans childRecovered))

section
variable
    (state : MarkedStrongState.{0}) (node : OriginalTowerReturnNode state) (valid : (node.returnState state).AllMarksValid)
    (loopless : Loopless (node.returnState state).relation)
    (q : MarkedLevelVertex (node.returnState state))
    (singleton : ∀ r,r≠q → ∀ a,markedLevelLabel (node.returnState state) a=r →
      a=markedLevelEntry (node.returnState state) r)
    (different : q≠markedLevelLabel (node.returnState state) (node.returnState state).header)
    (fat : MarkedLevelFatChild (node.returnState state) q)
    (d : Nat) (frame : TowerPhysicalAncestorFrame state (d+1))
    (parentRegion : frame.region d=node.region)
    (childRegion : frame.region (d+1)=originalTowerChildRegion state node q)
    (previous : List (List Nat × Nat))

noncomputable def selfcoreOriginalNodeNativeParentShooterLabels :=
  selfcoreReturnIsoShooterLabels
    (selfcoreOriginalNodeMNativeReturnGraphIso state node valid loopless q singleton different fat d frame parentRegion childRegion previous)
    (selfcore_original_node_M_return_reconstruction_original_fresh_return state node valid loopless q singleton different fat d frame parentRegion childRegion previous)

noncomputable def selfcoreOriginalNodeNativeParentMinimumAssignment
    (source : {a // (selfcoreOriginalNodeMNativeReturn state node valid loopless q singleton different fat d frame parentRegion childRegion previous).graph.val (some a) none}) : Fin d :=
  selfcoreOriginalNodeParentMinimumAssignment state node d frame parentRegion
    ((selfcoreOriginalNodeNativeParentShooterLabels state node valid loopless q singleton different fat d frame parentRegion childRegion previous).backward source)

theorem selfcore_original_node_native_parent_shooters_ALL_inverse_coordinates
    (source : {a // (selfcoreOriginalNodeMNativeReturn state node valid loopless q singleton different fat d frame parentRegion childRegion previous).graph.val (some a) none}) :
  (selfcoreOriginalNodeMNativeReturnGraphIso state node valid loopless q singleton different fat d frame parentRegion childRegion previous).backward (some source.val)=
    some ((selfcoreOriginalNodeNativeParentShooterLabels state node valid loopless q singleton different fat d frame parentRegion childRegion previous).backward source).val :=
  selfcore_return_iso_shooter_ALL_backward_physical_coordinates
    (selfcoreOriginalNodeMNativeReturnGraphIso state node valid loopless q singleton different fat d frame parentRegion childRegion previous)
    (selfcore_original_node_M_return_reconstruction_original_fresh_return state node valid loopless q singleton different fat d frame parentRegion childRegion previous) source

theorem selfcore_original_node_native_parent_minimum_ALL_original_prefix_getters
    (source : {a // (selfcoreOriginalNodeMNativeReturn state node valid loopless q singleton different fat d frame parentRegion childRegion previous).graph.val (some a) none})
    (j : Nat) (bounded : j≤d) :
  (selfcoreOriginalNodeNativeParentMinimumAssignment state node valid loopless q singleton different fat d frame parentRegion childRegion previous source).val<j ↔
    ∃ b, ¬ frame.region j b ∧ state.relation
      ((selfcoreOriginalNodeNativeParentShooterLabels state node valid loopless q singleton different fat d frame parentRegion childRegion previous).backward source).val.val b :=
  selfcore_original_node_parent_minimum_assignment_ALL_original_prefix_getters state node d frame parentRegion _ j bounded

end
end ReducibleFlow.Formal


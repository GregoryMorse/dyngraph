module
public import SelfcoreCountedMChildLiteralShooterJoin

@[expose] public section

/-! Terminal minimum tags use the complete actual ancestor frame itself.
No fictitious child descent or additional literal M level is appended. -/
namespace ReducibleFlow.Formal
open Classical
universe u

noncomputable def selfcoreOriginalNodeFrameMinimumAssignment
    (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
    {length : Nat} (frame : TowerPhysicalAncestorFrame state length)
    (boundary : Nat) (bounded : boundary≤length) (region : frame.region boundary=node.region)
    (source : {a : {v // node.region v} // (node.returnState state).relation (some a) none}) : Fin boundary :=
  let exterior : ∃ b,¬ frame.region boundary b ∧ state.relation source.val.val b := by
    have physical : ∃ b,¬ node.region b ∧ state.relation source.val.val b := source.property
    simpa only [region] using physical
  let evidence := (tower_physical_minimum_prefix state frame source.val.val boundary bounded).mpr exterior
  ⟨(Classical.choose evidence).val,(Classical.choose_spec evidence).2⟩

theorem selfcore_original_node_frame_minimum_RECOVERS_entire_signature
    (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
    {length : Nat} (frame : TowerPhysicalAncestorFrame state length)
    (boundary : Nat) (bounded : boundary≤length) (region : frame.region boundary=node.region)
    (source : {a : {v // node.region v} // (node.returnState state).relation (some a) none}) :
    towerPhysicalMinimumExit state frame source.val.val=
      some (⟨(selfcoreOriginalNodeFrameMinimumAssignment state node frame boundary bounded region source).val,
        by have bound := (selfcoreOriginalNodeFrameMinimumAssignment state node frame boundary bounded region source).isLt; omega⟩ : Fin length) := by
  let exterior : ∃ b,¬ frame.region boundary b ∧ state.relation source.val.val b := by
    have physical : ∃ b,¬ node.region b ∧ state.relation source.val.val b := source.property
    simpa only [region] using physical
  let evidence := (tower_physical_minimum_prefix state frame source.val.val boundary bounded).mpr exterior
  have same : Classical.choose evidence=(⟨(selfcoreOriginalNodeFrameMinimumAssignment state node frame boundary bounded region source).val,
    by have bound := (selfcoreOriginalNodeFrameMinimumAssignment state node frame boundary bounded region source).isLt; omega⟩ : Fin length) := Fin.ext rfl
  exact (Classical.choose_spec evidence).1.trans (congrArg some same)

theorem selfcore_original_node_frame_minimum_ALL_prefix_getters
    (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
    {length : Nat} (frame : TowerPhysicalAncestorFrame state length)
    (boundary : Nat) (bounded : boundary≤length) (region : frame.region boundary=node.region)
    (source : {a : {v // node.region v} // (node.returnState state).relation (some a) none})
    (j : Nat) (before : j≤boundary) :
    (selfcoreOriginalNodeFrameMinimumAssignment state node frame boundary bounded region source).val<j ↔
      ∃ b,¬ frame.region j b ∧ state.relation source.val.val b := by
  have recovered := selfcore_original_node_frame_minimum_RECOVERS_entire_signature state node frame boundary bounded region source
  apply Iff.trans ?_ (tower_physical_minimum_prefix state frame source.val.val j (by omega))
  constructor
  · intro before; exact ⟨_,recovered,before⟩
  · rintro ⟨i,found,before⟩
    have same := Option.some.inj (recovered.symm.trans found)
    have values := congrArg Fin.val same
    change (selfcoreOriginalNodeFrameMinimumAssignment state node frame boundary bounded region source).val=i.val at values
    exact values.symm ▸ before

/-- The new complete-frame interface agrees with the accepted successor-frame getter. -/
theorem selfcore_original_node_frame_minimum_successor_exact
    (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
    (depth : Nat) (frame : TowerPhysicalAncestorFrame state (depth+1))
    (region : frame.region depth=node.region)
    (source : {a : {v // node.region v} // (node.returnState state).relation (some a) none}) :
    selfcoreOriginalNodeFrameMinimumAssignment state node frame depth (by omega) region source=
      selfcoreOriginalNodeParentMinimumAssignment state node depth frame region source := by
  apply Fin.ext
  have first := selfcore_original_node_frame_minimum_RECOVERS_entire_signature state node frame depth (by omega) region source
  have second := selfcore_original_node_parent_minimum_assignment_RECOVERS_global_signature state node depth frame region source
  exact congrArg (fun i : Fin (depth+1) => i.val) (Option.some.inj (first.symm.trans second))

/-- Exact tag independence from unused later frame levels. -/
theorem selfcore_original_node_frame_minimum_ALL_common_prefixes
    (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
    {n k : Nat} (first : TowerPhysicalAncestorFrame state n) (second : TowerPhysicalAncestorFrame state k)
    (boundary : Nat) (firstBound : boundary≤n) (secondBound : boundary≤k)
    (firstRegion : first.region boundary=node.region) (secondRegion : second.region boundary=node.region)
    (common : ∀ j,j≤boundary → first.region j=second.region j)
    (source : {a : {v // node.region v} // (node.returnState state).relation (some a) none}) :
    selfcoreOriginalNodeFrameMinimumAssignment state node first boundary firstBound firstRegion source=
      selfcoreOriginalNodeFrameMinimumAssignment state node second boundary secondBound secondRegion source := by
  let a := selfcoreOriginalNodeFrameMinimumAssignment state node first boundary firstBound firstRegion source
  let b := selfcoreOriginalNodeFrameMinimumAssignment state node second boundary secondBound secondRegion source
  have ab : a.val<b.val+1 := by
    have bound : b.val+1≤boundary := by have h := b.isLt; omega
    have edge := (selfcore_original_node_frame_minimum_ALL_prefix_getters state node second boundary secondBound secondRegion source (b.val+1) bound).mp (by change b.val<b.val+1; omega)
    rw [← common (b.val+1) bound] at edge
    exact (selfcore_original_node_frame_minimum_ALL_prefix_getters state node first boundary firstBound firstRegion source (b.val+1) bound).mpr edge
  have ba : b.val<a.val+1 := by
    have bound : a.val+1≤boundary := by have h := a.isLt; omega
    have edge := (selfcore_original_node_frame_minimum_ALL_prefix_getters state node first boundary firstBound firstRegion source (a.val+1) bound).mp (by change a.val<a.val+1; omega)
    rw [common (a.val+1) bound] at edge
    exact (selfcore_original_node_frame_minimum_ALL_prefix_getters state node second boundary secondBound secondRegion source (a.val+1) bound).mpr edge
  exact Fin.ext (by omega)

/-- Restrict an actual frame; every retained step remains its original descent. -/
def selfcoreOriginalAncestorFramePrefix (state : MarkedStrongState.{u})
    {depth : Nat} (frame : TowerPhysicalAncestorFrame state depth) (length : Nat) (bounded : length≤depth) :
    TowerPhysicalAncestorFrame state length where
  region := frame.region
  header := frame.header
  representative := frame.representative
  initial := frame.initial
  initialHeader := frame.initialHeader
  proper := fun i before => frame.proper i (by omega)
  nextRegion := fun i before => frame.nextRegion i (by omega)
  nextEntry := fun i before => frame.nextEntry i (by omega)
  nextHierarchy := fun i before => frame.nextHierarchy i (by omega)

theorem selfcore_original_node_frame_minimum_actual_prefix_successor_exact
    (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
    {length : Nat} (frame : TowerPhysicalAncestorFrame state length)
    (boundary : Nat) (before : boundary<length) (region : frame.region boundary=node.region)
    (source : {a : {v // node.region v} // (node.returnState state).relation (some a) none}) :
    selfcoreOriginalNodeFrameMinimumAssignment state node frame boundary (by omega) region source=
      selfcoreOriginalNodeParentMinimumAssignment state node boundary
        (selfcoreOriginalAncestorFramePrefix state frame (boundary+1) (by omega)) region source := by
  exact (selfcore_original_node_frame_minimum_ALL_common_prefixes state node frame
    (selfcoreOriginalAncestorFramePrefix state frame (boundary+1) (by omega)) boundary (by omega) (by omega)
    region region (by intro j bounded; rfl) source).trans
    (selfcore_original_node_frame_minimum_successor_exact state node boundary
      (selfcoreOriginalAncestorFramePrefix state frame (boundary+1) (by omega)) region source)

theorem selfcore_original_terminal_complete_frame_depth_positive
    (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
    {depth : Nat} (frame : TowerPhysicalAncestorFrame state depth) (region : frame.region depth=node.region) :
    0<depth := by
  by_cases positive : 0<depth
  · exact positive
  · have zero : depth=0 := by omega
    have same : node.region=(fun _ => True) := region.symm.trans (zero ▸ frame.initial)
    exact False.elim (node.outsideHeader (by rw [same]; trivial))

section
variable (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
  (shape : CoreSelfcoreShape state) (m : state.carrier)
  (marks : ∀ v,state.marks v → v=state.header ∨ v=m)
  (node : OriginalTowerReturnNode state)
  (least : OriginalLeastFatMarkNode state m node.region node.entry.val)
  {depth : Nat} (frame : TowerPhysicalAncestorFrame state depth)
  (region : frame.region depth=node.region)

noncomputable def selfcoreOriginalTerminalCompleteFSChainStart : SelfcoreNativeChainState depth :=
  selfcoreLiteralFSChainStart depth (subtypeListing state.vertices node.region) node.entry
    (selfcoreOriginalTerminalBodyFlat state loopless shape m marks node least)
    (selfcoreOriginalTerminalExitSources state node) (selfcore_original_terminal_exit_sources_nonempty state node)
    (selfcoreOriginalNodeFrameMinimumAssignment state node frame depth (by omega) region)

theorem selfcore_original_terminal_complete_FS_ALL_minimum_getters
    (source : {a : {v : state.carrier // node.region v} // (node.returnState state).relation (some a) none}) :
    (selfcoreOriginalTerminalCompleteFSChainStart state loopless shape m marks node least frame region).assignment source=
      selfcoreOriginalNodeFrameMinimumAssignment state node frame depth (by omega) region source := rfl

noncomputable def selfcoreOriginalTerminalCompleteIsSourceAssignment
    (valid : (node.returnState state).AllMarksValid) (marked : state.marks m)
    (different : m≠node.entry.val)
    (source : {a : (node.returnState state).carrier //
      (selfcoreOriginalTerminalIsPrimitive state loopless shape m marks node least valid marked different).val.val.val a none}) : Fin depth :=
  match seen : source.val with
  | none => False.elim (by have edge := source.property; rw [seen] at edge; exact edge)
  | some a => selfcoreOriginalNodeFrameMinimumAssignment state node frame depth (by omega) region
      ⟨a,by have edge := source.property; rw [seen] at edge; exact edge⟩

noncomputable def selfcoreOriginalTerminalCompleteIsChainStart
    (valid : (node.returnState state).AllMarksValid) (marked : state.marks m)
    (different : m≠node.entry.val) : SelfcoreNativeChainState depth :=
  selfcoreLiteralIsChainStart depth (node.returnState state).header (some ⟨m,least.2.1⟩) none
    (by intro same; exact different (congrArg Subtype.val (Option.some.inj same)))
    (by intro same; cases same) (by intro same; cases same)
    (node.returnState state).vertices
    (selfcoreOriginalTerminalIsPrimitive state loopless shape m marks node least valid marked different)
    (selfcoreOriginalTerminalCompleteIsSourceAssignment state loopless shape m marks node least frame region valid marked different)

theorem selfcore_original_terminal_complete_Is_ALL_minimum_getters
    (valid : (node.returnState state).AllMarksValid) (marked : state.marks m)
    (different : m≠node.entry.val)
    (source : {a : {v : state.carrier // node.region v} // (node.returnState state).relation (some a) none}) :
    let primitive := selfcoreOriginalTerminalIsPrimitive state loopless shape m marks node least valid marked different
    let native := selfcoreLiteralIsTerminalShooterLabels (node.returnState state).header (some ⟨m,least.2.1⟩) none
      (by intro same; exact different (congrArg Subtype.val (Option.some.inj same)))
      (by intro same; cases same) (by intro same; cases same)
      (node.returnState state).vertices primitive
    let original : {a : (node.returnState state).carrier // primitive.val.val.val a none} := ⟨some source.val,source.property⟩
    (selfcoreOriginalTerminalCompleteIsChainStart state loopless shape m marks node least frame region valid marked different).assignment (native.forward original)=
      selfcoreOriginalNodeFrameMinimumAssignment state node frame depth (by omega) region source := by
  change selfcoreOriginalTerminalCompleteIsSourceAssignment state loopless shape m marks node least frame region valid marked different
    ((selfcoreLiteralIsTerminalShooterLabels (node.returnState state).header (some ⟨m,least.2.1⟩) none
      (by intro same; exact different (congrArg Subtype.val (Option.some.inj same)))
      (by intro same; cases same) (by intro same; cases same)
      (node.returnState state).vertices
      (selfcoreOriginalTerminalIsPrimitive state loopless shape m marks node least valid marked different)).backward
      ((selfcoreLiteralIsTerminalShooterLabels (node.returnState state).header (some ⟨m,least.2.1⟩) none
        (by intro same; exact different (congrArg Subtype.val (Option.some.inj same)))
        (by intro same; cases same) (by intro same; cases same)
        (node.returnState state).vertices
        (selfcoreOriginalTerminalIsPrimitive state loopless shape m marks node least valid marked different)).forward ⟨some source.val,source.property⟩))=_
  rw [LabelIso.left_inverse]
  rfl

theorem selfcore_original_terminal_complete_seed_exact_native_chain_arity
    (valid : state.AllMarksValid) (marked : state.marks m) :
    (selfcoreOriginalAncestorNativeMLevels state valid m marked node least frame region).length+1=depth := by
  have count := selfcore_original_ancestor_NATIVE_M_list_exact_WHOLE_length state valid m marked node least frame region
  have positive := selfcore_original_terminal_complete_frame_depth_positive state node frame region
  omega

end
end ReducibleFlow.Formal


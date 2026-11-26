module
public import SelfcoreOriginalNodeMAdjacentReturnIso

@[expose] public section

/-! Actual canonical physical states use the original mark and the complete
ancestor frame. Adjacent literal child states identify with these states. -/
namespace ReducibleFlow.Formal
open Classical

noncomputable def selfcoreOriginalNodePhysicalReturnAlphabet
    (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
    (node : OriginalTowerReturnNode state) :
    SelfcoreTowerReturnGraph {v : state.carrier // node.region v} node.entry where
  graph := ⟨(node.returnState state).relation,(node.returnState state).strong,
    by intro a edge; cases a with
      | none => exact edge
      | some a => exact loopless a.val edge,
    (node.returnState state).headerValid⟩
  bodyStrong := by
    intro a b
    exact reach_subtype_lift a.property b.property
      (original_tower_node_strong state node a.val b.val a.property b.property)
  returnRow := fun _ => Iff.rfl

noncomputable def selfcoreOriginalNodePhysicalChainState
    (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
    (node : OriginalTowerReturnNode state) {depth : Nat}
    (frame : TowerPhysicalAncestorFrame state depth) (boundary : Nat) (bounded : boundary≤depth)
    (region : frame.region boundary=node.region) (mark : {v : state.carrier // node.region v}) :
    SelfcoreNativeChainState boundary where
  carrier := {v : state.carrier // node.region v}
  vertices := subtypeListing state.vertices node.region
  point := node.entry
  mark := mark
  returned := selfcoreOriginalNodePhysicalReturnAlphabet state loopless node
  assignment := selfcoreOriginalNodeFrameMinimumAssignment state node frame boundary bounded region

theorem selfcore_original_node_physical_state_ENTIRE_return_graph
    (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
    (node : OriginalTowerReturnNode state) {depth : Nat}
    (frame : TowerPhysicalAncestorFrame state depth) (boundary : Nat) (bounded : boundary≤depth)
    (region : frame.region boundary=node.region) (mark : {v : state.carrier // node.region v}) :
    (selfcoreOriginalNodePhysicalChainState state loopless node frame boundary bounded region mark).returned.graph.val=
      (node.returnState state).relation := rfl

theorem selfcore_original_node_physical_state_common_frame_prefix_exact
    (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
    (node : OriginalTowerReturnNode state) {n k : Nat}
    (first : TowerPhysicalAncestorFrame state n) (second : TowerPhysicalAncestorFrame state k)
    (boundary : Nat) (firstBound : boundary≤n) (secondBound : boundary≤k)
    (firstRegion : first.region boundary=node.region) (secondRegion : second.region boundary=node.region)
    (common : ∀ j,j≤boundary → first.region j=second.region j)
    (mark : {v : state.carrier // node.region v}) :
    selfcoreOriginalNodePhysicalChainState state loopless node first boundary firstBound firstRegion mark=
      selfcoreOriginalNodePhysicalChainState state loopless node second boundary secondBound secondRegion mark := by
  have assignments : selfcoreOriginalNodeFrameMinimumAssignment state node first boundary firstBound firstRegion=
    selfcoreOriginalNodeFrameMinimumAssignment state node second boundary secondBound secondRegion := by
    funext a
    exact selfcore_original_node_frame_minimum_ALL_common_prefixes state node first second boundary firstBound secondBound
      firstRegion secondRegion common a
  dsimp only [selfcoreOriginalNodePhysicalChainState]
  rw [assignments]

noncomputable def selfcoreOriginalCanonicalFrameState
    (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
    {depth : Nat} (frame : TowerPhysicalAncestorFrame state depth)
    (i : Nat) (positive : 0<i) (bounded : i≤depth)
    (mark : state.carrier) (inside : frame.region i mark) : SelfcoreNativeChainState i :=
  selfcoreOriginalNodePhysicalChainState state loopless
    (selfcoreOriginalAncestorNode state frame i positive bounded) frame i bounded rfl ⟨mark,inside⟩

theorem selfcore_original_canonical_frame_state_actual_original_mark
    (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
    {depth : Nat} (frame : TowerPhysicalAncestorFrame state depth)
    (i : Nat) (positive : 0<i) (bounded : i≤depth)
    (mark : state.carrier) (inside : frame.region i mark) :
    (selfcoreOriginalCanonicalFrameState state loopless frame i positive bounded mark inside).mark.val=mark := rfl

theorem selfcore_original_canonical_frame_state_ALL_original_prefix_getters
    (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
    {depth : Nat} (frame : TowerPhysicalAncestorFrame state depth)
    (i : Nat) (positive : 0<i) (bounded : i≤depth)
    (mark : state.carrier) (inside : frame.region i mark)
    (source : {a : {v : state.carrier // frame.region i v} //
      (selfcoreOriginalCanonicalFrameState state loopless frame i positive bounded mark inside).returned.graph.val (some a) none})
    (j : Nat) (before : j≤i) :
    ((selfcoreOriginalCanonicalFrameState state loopless frame i positive bounded mark inside).assignment source).val<j ↔
      ∃ b,¬ frame.region j b ∧ state.relation source.val.val b :=
  selfcore_original_node_frame_minimum_ALL_prefix_getters state
    (selfcoreOriginalAncestorNode state frame i positive bounded) frame i bounded rfl source j before

section
variable (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
  (node : OriginalTowerReturnNode state) (localLoopless : Loopless (node.returnState state).relation)
  (q : MarkedLevelVertex (node.returnState state))
  (different : q≠markedLevelLabel (node.returnState state) (node.returnState state).header)
  (fat : MarkedLevelFatChild (node.returnState state) q)
  (next : OriginalTowerReturnNode state) (region : next.region=originalTowerChildRegion state node q)
  (d : Nat) (prefixFrame : TowerPhysicalAncestorFrame state (d+1))
  (childRegion : prefixFrame.region (d+1)=originalTowerChildRegion state node q)
  {depth : Nat} (frame : TowerPhysicalAncestorFrame state depth) (bounded : d+1≤depth)
  (nextRegion : frame.region (d+1)=next.region)
  (common : ∀ j,j≤d+1 → prefixFrame.region j=frame.region j)
  (mark : SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q)

noncomputable def selfcoreOriginalNodeMAdjacentOriginalMark : {v : state.carrier // next.region v} :=
  (selfcoreOriginalNodeMAdjacentBodyLabels state node q fat next region).forward mark

include common in
theorem selfcore_original_node_M_adjacent_physical_state_ENTIRE_canonical_state :
    selfcoreOriginalNodeMAdjacentPhysicalChainState state node localLoopless q different fat next region d prefixFrame childRegion mark=
    selfcoreOriginalNodePhysicalChainState state loopless next frame (d+1) bounded nextRegion
      (selfcoreOriginalNodeMAdjacentOriginalMark state node q fat next region mark) := by
  have assignments : selfcoreOriginalNodeFrameMinimumAssignment state next prefixFrame (d+1) (by omega)
      (childRegion.trans region.symm)=selfcoreOriginalNodeFrameMinimumAssignment state next frame (d+1) bounded nextRegion := by
    funext a
    exact selfcore_original_node_frame_minimum_ALL_common_prefixes state next prefixFrame frame (d+1) (by omega) bounded
      (childRegion.trans region.symm) nextRegion common a
  dsimp only [selfcoreOriginalNodeMAdjacentPhysicalChainState,selfcoreOriginalNodePhysicalChainState,
    selfcoreOriginalNodeMAdjacentOriginalMark]
  rw [assignments]
  rfl

end
end ReducibleFlow.Formal


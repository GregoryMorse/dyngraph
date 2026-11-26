module
public import SelfcoreOriginalCanonicalSeedUnique

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

/-- Node identity plus the actual ancestor regions gives literal state equality,
including every physical source minimum; no minimum equality is supplied. -/
theorem selfcore_original_physical_state_node_prefix_congruence
    (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
    (firstNode secondNode : OriginalTowerReturnNode state) (nodes : firstNode=secondNode)
    {firstDepth secondDepth : Nat}
    (first : TowerPhysicalAncestorFrame state firstDepth)
    (second : TowerPhysicalAncestorFrame state secondDepth)
    (i : Nat) (firstBound : i≤firstDepth) (secondBound : i≤secondDepth)
    (firstRegion : first.region i=firstNode.region) (secondRegion : second.region i=secondNode.region)
    (common : ∀ j,j≤i → first.region j=second.region j)
    (m : state.carrier) (firstMember : firstNode.region m) (secondMember : secondNode.region m) :
    selfcoreOriginalNodePhysicalChainState state loopless firstNode first i firstBound firstRegion ⟨m,firstMember⟩=
      selfcoreOriginalNodePhysicalChainState state loopless secondNode second i secondBound secondRegion ⟨m,secondMember⟩ := by
  cases nodes
  exact selfcore_original_node_physical_state_common_frame_prefix_exact state loopless firstNode first second
    i firstBound secondBound firstRegion secondRegion common ⟨m,firstMember⟩

section
variable (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
  (m : state.carrier)
  (firstTerminal secondTerminal : OriginalTowerReturnNode state)
  (firstLeast : OriginalLeastFatMarkNode state m firstTerminal.region firstTerminal.entry.val)
  (secondLeast : OriginalLeastFatMarkNode state m secondTerminal.region secondTerminal.entry.val)
  {firstDepth secondDepth : Nat}
  (first : TowerPhysicalAncestorFrame state firstDepth)
  (second : TowerPhysicalAncestorFrame state secondDepth)
  (firstEnd : first.region firstDepth=firstTerminal.region)
  (secondEnd : second.region secondDepth=secondTerminal.region)

include firstLeast secondLeast firstEnd secondEnd in
theorem selfcore_original_ALL_canonical_physical_prefix_states_unique
    (i : Nat) (positive : 0<i) (firstBound : i≤firstDepth) (secondBound : i≤secondDepth)
    (firstMember : first.region i m) (secondMember : second.region i m) :
    selfcoreOriginalCanonicalFrameState state loopless first i positive firstBound m firstMember=
      selfcoreOriginalCanonicalFrameState state loopless second i positive secondBound m secondMember := by
  have terminals := selfcore_original_least_terminal_source_node_unique state m firstTerminal secondTerminal firstLeast secondLeast
  have regions := firstEnd.trans ((congrArg OriginalTowerReturnNode.region terminals).trans secondEnd.symm)
  have nodes := selfcore_original_ALL_canonical_source_nodes_unique state m firstTerminal secondTerminal firstLeast secondLeast
    first second firstEnd secondEnd i positive firstBound secondBound
  unfold selfcoreOriginalCanonicalFrameState
  apply selfcore_original_physical_state_node_prefix_congruence _ _ _ _ nodes
  intro j bound
  exact (tower_ancestor_same_terminal_prefix state first second regions j (by omega) (by omega)).1

include firstLeast secondLeast firstEnd secondEnd in
theorem selfcore_original_ALL_recovery_physical_prefix_states_unique
    (i : Nat) (positive : 0<i) (firstBound : i≤firstDepth) (secondBound : i≤secondDepth) :
    selfcoreOriginalCanonicalRecoveryPhysicalState state loopless m firstTerminal firstLeast first firstEnd i positive firstBound=
      selfcoreOriginalCanonicalRecoveryPhysicalState state loopless m secondTerminal secondLeast second secondEnd i positive secondBound := by
  unfold selfcoreOriginalCanonicalRecoveryPhysicalState
  apply selfcore_original_ALL_canonical_physical_prefix_states_unique state loopless m firstTerminal secondTerminal
    firstLeast secondLeast first second firstEnd secondEnd i positive firstBound secondBound

include firstLeast secondLeast firstEnd secondEnd in
theorem selfcore_original_WHOLE_recovery_physical_state_roster_unique :
    ((finListing firstDepth).elements.map (fun j =>
      (⟨j.val+1,selfcoreOriginalCanonicalRecoveryPhysicalState state loopless m firstTerminal firstLeast first firstEnd
        (j.val+1) (by omega) (by have bound := j.isLt; omega)⟩ : (n : Nat) × SelfcoreNativeChainState n)))=
    ((finListing secondDepth).elements.map (fun j =>
      (⟨j.val+1,selfcoreOriginalCanonicalRecoveryPhysicalState state loopless m secondTerminal secondLeast second secondEnd
        (j.val+1) (by omega) (by have bound := j.isLt; omega)⟩ : (n : Nat) × SelfcoreNativeChainState n))) := by
  have depths := selfcore_original_least_terminal_source_depth_unique state m firstTerminal secondTerminal firstLeast secondLeast
    first second firstEnd secondEnd
  cases depths
  apply List.map_congr_left
  intro j _
  apply congrArg (fun physical : SelfcoreNativeChainState (j.val+1) =>
    (⟨j.val+1,physical⟩ : (n : Nat) × SelfcoreNativeChainState n))
  exact selfcore_original_ALL_recovery_physical_prefix_states_unique state loopless m firstTerminal secondTerminal
    firstLeast secondLeast first second firstEnd secondEnd (j.val+1) (by omega)
    (by have bound := j.isLt; omega) (by have bound := j.isLt; omega)

end
end ReducibleFlow.Formal


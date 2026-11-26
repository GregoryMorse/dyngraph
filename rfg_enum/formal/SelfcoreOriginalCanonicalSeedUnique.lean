module
public import SelfcoreOriginalCanonicalSourceOrderUnique
public import SelfcoreOriginalCanonicalCodeRecovery

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

/-- Canonical original arcs fix the entire initial binder, including its Fin tags. -/
theorem selfcore_original_terminal_complete_native_seed_common_frame_exact
    (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
    (shape : CoreSelfcoreShape state) (m : state.carrier)
    (marks : ∀ a,state.marks a → a=state.header ∨ a=m)
    (node : OriginalTowerReturnNode state)
    (least : OriginalLeastFatMarkNode state m node.region node.entry.val)
    {depth : Nat} (first second : TowerPhysicalAncestorFrame state depth)
    (firstEnd : first.region depth=node.region) (secondEnd : second.region depth=node.region)
    (common : ∀ j,j≤depth → first.region j=second.region j)
    (valid : (node.returnState state).AllMarksValid) (marked : state.marks m) :
    selfcoreOriginalTerminalCompleteNativeSeed state loopless shape m marks node least first firstEnd valid marked=
      selfcoreOriginalTerminalCompleteNativeSeed state loopless shape m marks node least second secondEnd valid marked := by
  have assignments : selfcoreOriginalNodeFrameMinimumAssignment state node first depth (by omega) firstEnd=
      selfcoreOriginalNodeFrameMinimumAssignment state node second depth (by omega) secondEnd := by
    funext source
    exact selfcore_original_node_frame_minimum_ALL_common_prefixes state node first second depth
      (by omega) (by omega) firstEnd secondEnd common source
  unfold selfcoreOriginalTerminalCompleteNativeSeed
  split
  · unfold selfcoreOriginalTerminalCompleteFSChainStart
    rw [assignments]
  · have nativeAssignments : selfcoreOriginalTerminalCompleteIsSourceAssignment state loopless shape m marks node least first firstEnd valid marked (by assumption)=
        selfcoreOriginalTerminalCompleteIsSourceAssignment state loopless shape m marks node least second secondEnd valid marked (by assumption) := by
      funext source
      unfold selfcoreOriginalTerminalCompleteIsSourceAssignment
      simp only [assignments]
    unfold selfcoreOriginalTerminalCompleteIsChainStart
    rw [nativeAssignments]

theorem selfcore_original_native_seed_schedule_Fin_cast_package_exact
    {n : Nat} (first second : List SelfcoreLiteralMLevel) (same : first=second)
    (firstSeed secondSeed : SelfcoreNativeChainState n) (seedSame : firstSeed=secondSeed)
    (firstBound : n=first.length+1) (secondBound : n=second.length+1) :
    (⟨first,firstBound ▸ firstSeed⟩ :
      (levels : List SelfcoreLiteralMLevel) × SelfcoreNativeChainState (levels.length+1))=
    ⟨second,secondBound ▸ secondSeed⟩ := by
  cases same
  cases seedSame
  rfl

section
variable (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
  (shape : CoreSelfcoreShape state) (valid : state.AllMarksValid)
  (m : state.carrier) (marked : state.marks m)
  (marks : ∀ a,state.marks a → a=state.header ∨ a=m)
  (firstTerminal secondTerminal : OriginalTowerReturnNode state)
  (firstLeast : OriginalLeastFatMarkNode state m firstTerminal.region firstTerminal.entry.val)
  (secondLeast : OriginalLeastFatMarkNode state m secondTerminal.region secondTerminal.entry.val)
  {firstDepth secondDepth : Nat}
  (first : TowerPhysicalAncestorFrame state firstDepth)
  (second : TowerPhysicalAncestorFrame state secondDepth)
  (firstEnd : first.region firstDepth=firstTerminal.region)
  (secondEnd : second.region secondDepth=secondTerminal.region)

include firstLeast secondLeast firstEnd secondEnd in
theorem selfcore_original_terminal_complete_native_seed_independent_extraction_exact :
    (⟨firstDepth,selfcoreOriginalTerminalCompleteNativeSeed state loopless shape m marks firstTerminal firstLeast first firstEnd
      (selfcore_original_terminal_actual_marked_validity state valid m marked firstTerminal firstLeast first firstEnd) marked⟩ :
      (n : Nat) × SelfcoreNativeChainState n)=
    ⟨secondDepth,selfcoreOriginalTerminalCompleteNativeSeed state loopless shape m marks secondTerminal secondLeast second secondEnd
      (selfcore_original_terminal_actual_marked_validity state valid m marked secondTerminal secondLeast second secondEnd) marked⟩ := by
  have depths := selfcore_original_least_terminal_source_depth_unique state m firstTerminal secondTerminal firstLeast secondLeast
    first second firstEnd secondEnd
  cases depths
  have nodes := selfcore_original_least_terminal_source_node_unique state m firstTerminal secondTerminal firstLeast secondLeast
  cases nodes
  apply congrArg (fun seed : SelfcoreNativeChainState firstDepth =>
    (⟨firstDepth,seed⟩ : (n : Nat) × SelfcoreNativeChainState n))
  apply selfcore_original_terminal_complete_native_seed_common_frame_exact
  intro j bound
  exact (tower_ancestor_same_terminal_prefix state first second (firstEnd.trans secondEnd.symm) j bound bound).1

include firstLeast secondLeast firstEnd secondEnd in
theorem selfcore_original_canonical_COMPLETE_seed_and_schedule_independent_extraction_exact :
    (⟨selfcoreOriginalAncestorNativeMLevels state valid m marked firstTerminal firstLeast first firstEnd,
      selfcoreOriginalCanonicalCompleteSeed state loopless shape valid m marked marks firstTerminal firstLeast first firstEnd⟩ :
      (levels : List SelfcoreLiteralMLevel) × SelfcoreNativeChainState (levels.length+1))=
    ⟨selfcoreOriginalAncestorNativeMLevels state valid m marked secondTerminal secondLeast second secondEnd,
      selfcoreOriginalCanonicalCompleteSeed state loopless shape valid m marked marks secondTerminal secondLeast second secondEnd⟩ := by
  have depths := selfcore_original_least_terminal_source_depth_unique state m firstTerminal secondTerminal firstLeast secondLeast
    first second firstEnd secondEnd
  cases depths
  have nodes := selfcore_original_least_terminal_source_node_unique state m firstTerminal secondTerminal firstLeast secondLeast
  cases nodes
  have schedules := selfcore_original_WHOLE_canonical_source_native_schedule_unique state valid m marked firstTerminal firstTerminal
    firstLeast secondLeast first second firstEnd secondEnd
  have seeds := selfcore_original_terminal_complete_native_seed_common_frame_exact state loopless shape m marks firstTerminal firstLeast
    first second firstEnd secondEnd
    (fun j bound => (tower_ancestor_same_terminal_prefix state first second (firstEnd.trans secondEnd.symm) j bound bound).1)
    (selfcore_original_terminal_actual_marked_validity state valid m marked firstTerminal firstLeast first firstEnd) marked
  unfold selfcoreOriginalCanonicalCompleteSeed
  exact selfcore_original_native_seed_schedule_Fin_cast_package_exact _ _ schedules _ _ seeds _ _

end
end ReducibleFlow.Formal


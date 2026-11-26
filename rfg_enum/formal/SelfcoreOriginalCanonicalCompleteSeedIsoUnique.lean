module
public import SelfcoreOriginalCanonicalWholeRecoveryUnique

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

theorem selfcore_seed_iso_type_cast_congruence
    {A B C D : Sort u} (firstEq : A=B) (secondEq : C=D) (first : B) (second : D)
    (same : HEq first second) : HEq (Eq.mpr firstEq first) (Eq.mpr secondEq second) := by
  cases firstEq
  cases secondEq
  exact same

theorem selfcore_seed_source_cast_ENTIRE_congruence
    {n k : Nat} (a b t : SelfcoreNativeChainState n) (c d u : SelfcoreNativeChainState k)
    (firstEq : a=b) (secondEq : c=d)
    (first : SelfcoreNativeChainStateIso a t) (second : SelfcoreNativeChainStateIso c u)
    (isos : HEq first second) :
    HEq (selfcoreReconstructionCastSource a b t firstEq first)
      (selfcoreReconstructionCastSource c d u secondEq second) := by
  cases firstEq
  cases secondEq
  exact isos

def selfcoreSeedPartsIsoCast {n k : Nat} (sizes : n=k)
    {first second : SelfcoreNativeChainState n} (iso : SelfcoreNativeChainStateIso first second) :
    SelfcoreNativeChainStateIso (sizes ▸ first) (sizes ▸ second) := by
  cases sizes
  exact iso

theorem selfcore_seed_parts_cast_ENTIRE_congruence
    {n k p q : Nat} (firstSize : n=p) (secondSize : k=q)
    {firstSource firstTarget : SelfcoreNativeChainState n} {secondSource secondTarget : SelfcoreNativeChainState k}
    (first : SelfcoreNativeChainStateIso firstSource firstTarget)
    (second : SelfcoreNativeChainStateIso secondSource secondTarget) (isos : HEq first second) :
    HEq (selfcoreSeedPartsIsoCast firstSize first) (selfcoreSeedPartsIsoCast secondSize second) := by
  cases firstSize
  cases secondSize
  exact isos

theorem selfcore_original_terminal_ENTIRE_native_seed_iso_common_frames
    (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
    (shape : CoreSelfcoreShape state) (m : state.carrier)
    (marks : ∀ a,state.marks a → a=state.header ∨ a=m)
    (node : OriginalTowerReturnNode state)
    (least : OriginalLeastFatMarkNode state m node.region node.entry.val)
    {depth : Nat} (first second : TowerPhysicalAncestorFrame state depth)
    (firstEnd : first.region depth=node.region) (secondEnd : second.region depth=node.region)
    (common : ∀ j,j≤depth → first.region j=second.region j)
    (valid : (node.returnState state).AllMarksValid) (marked : state.marks m) :
    HEq (selfcoreOriginalTerminalCompleteNativeSeedIso state loopless shape m marks node least first firstEnd valid marked)
      (selfcoreOriginalTerminalCompleteNativeSeedIso state loopless shape m marks node least second secondEnd valid marked) := by
  have sources := selfcore_original_node_physical_state_common_frame_prefix_exact state loopless node first second depth (by omega) (by omega)
    firstEnd secondEnd common ⟨m,least.2.1⟩
  have targets := selfcore_original_terminal_complete_native_seed_common_frame_exact state loopless shape m marks node least
    first second firstEnd secondEnd common valid marked
  by_cases atEntry : m=node.entry.val
  · simp only [selfcoreOriginalTerminalCompleteNativeSeedIso,selfcoreOriginalTerminalCompleteNativeSeed,dite_eq_left atEntry]
    apply selfcore_seed_iso_type_cast_congruence
    apply selfcore_reconstruction_tagged_iso_state_transport_ext _ _ _ _ sources
    · simpa only [selfcoreOriginalTerminalCompleteNativeSeed,dite_eq_left atEntry] using targets
    · rfl
  · simp only [selfcoreOriginalTerminalCompleteNativeSeedIso,selfcoreOriginalTerminalCompleteNativeSeed,dite_eq_right atEntry]
    apply selfcore_seed_iso_type_cast_congruence
    apply selfcore_reconstruction_tagged_iso_state_transport_ext _ _ _ _ sources
    · simpa only [selfcoreOriginalTerminalCompleteNativeSeed,dite_eq_right atEntry] using targets
    · rfl

section
variable (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
  (shape : CoreSelfcoreShape state) (valid : state.AllMarksValid)
  (m : state.carrier) (marked : state.marks m)
  (marks : ∀ a,state.marks a → a=state.header ∨ a=m)
  (firstTerminal secondTerminal : OriginalTowerReturnNode state)
  (firstLeast : OriginalLeastFatMarkNode state m firstTerminal.region firstTerminal.entry.val)
  (secondLeast : OriginalLeastFatMarkNode state m secondTerminal.region secondTerminal.entry.val)
  {firstDepth secondDepth : Nat}
  (first : TowerPhysicalAncestorFrame state firstDepth) (second : TowerPhysicalAncestorFrame state secondDepth)
  (firstEnd : first.region firstDepth=firstTerminal.region) (secondEnd : second.region secondDepth=secondTerminal.region)

include firstLeast secondLeast firstEnd secondEnd in
theorem selfcore_original_terminal_ENTIRE_native_seed_iso_independent_extraction_exact :
    HEq (selfcoreOriginalTerminalCompleteNativeSeedIso state loopless shape m marks firstTerminal firstLeast first firstEnd
      (selfcore_original_terminal_actual_marked_validity state valid m marked firstTerminal firstLeast first firstEnd) marked)
    (selfcoreOriginalTerminalCompleteNativeSeedIso state loopless shape m marks secondTerminal secondLeast second secondEnd
      (selfcore_original_terminal_actual_marked_validity state valid m marked secondTerminal secondLeast second secondEnd) marked) := by
  have depths := selfcore_original_least_terminal_source_depth_unique state m firstTerminal secondTerminal firstLeast secondLeast
    first second firstEnd secondEnd
  cases depths
  have nodes := selfcore_original_least_terminal_source_node_unique state m firstTerminal secondTerminal firstLeast secondLeast
  cases nodes
  apply selfcore_original_terminal_ENTIRE_native_seed_iso_common_frames
  intro j bound
  exact (tower_ancestor_same_terminal_prefix state first second (firstEnd.trans secondEnd.symm) j bound bound).1

include firstLeast secondLeast firstEnd secondEnd in
theorem selfcore_original_canonical_ENTIRE_complete_seed_iso_independent_extraction_exact :
    HEq (selfcoreOriginalCanonicalCompleteSeedIso state loopless shape valid m marked marks firstTerminal firstLeast first firstEnd)
      (selfcoreOriginalCanonicalCompleteSeedIso state loopless shape valid m marked marks secondTerminal secondLeast second secondEnd) := by
  have terminalIsos := selfcore_original_terminal_ENTIRE_native_seed_iso_independent_extraction_exact state loopless shape valid m marked marks
    firstTerminal secondTerminal firstLeast secondLeast first second firstEnd secondEnd
  unfold selfcoreOriginalCanonicalCompleteSeedIso
  dsimp only
  apply selfcore_seed_source_cast_ENTIRE_congruence
  apply selfcore_seed_parts_cast_ENTIRE_congruence
  apply selfcore_seed_source_cast_ENTIRE_congruence
  exact terminalIsos

end
end ReducibleFlow.Formal


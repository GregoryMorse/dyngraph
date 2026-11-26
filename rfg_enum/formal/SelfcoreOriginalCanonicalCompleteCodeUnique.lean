module
public import SelfcoreOriginalCanonicalCompleteSeedIsoUnique

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

theorem selfcore_complete_recovery_ENTIRE_fields_congruence
    (firstLevels secondLevels : List SelfcoreLiteralMLevel) (rosters : firstLevels=secondLevels)
    (firstSeed : SelfcoreNativeChainState (firstLevels.length+1))
    (secondSeed : SelfcoreNativeChainState (secondLevels.length+1)) (seeds : HEq firstSeed secondSeed)
    (firstParent secondParent : SelfcoreNativeChainState 1) (parents : firstParent=secondParent)
    (first : (code : SelfcoreLiteralNativeChainCode firstLevels firstSeed) ×
      SelfcoreNativeChainStateIso firstParent (selfcoreLiteralNativeChainProduce firstLevels firstSeed code))
    (second : (code : SelfcoreLiteralNativeChainCode secondLevels secondSeed) ×
      SelfcoreNativeChainStateIso secondParent (selfcoreLiteralNativeChainProduce secondLevels secondSeed code))
    (packages : HEq first second) : HEq first.fst second.fst ∧ HEq first.snd second.snd := by
  cases rosters
  cases eq_of_heq seeds
  cases parents
  have same := eq_of_heq packages
  exact ⟨heq_of_eq (congrArg Sigma.fst same),(Sigma.mk.inj same).2⟩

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
theorem selfcore_original_canonical_WHOLE_recovery_roster_transport
    (firstLevels secondLevels : List SelfcoreLiteralMLevel) (rosters : firstLevels=secondLevels)
    (firstBound : firstLevels.length+1≤firstDepth) (secondBound : secondLevels.length+1≤secondDepth)
    (firstSupport : ∀ j,(before : j<firstLevels.length) → firstLevels[j]'before=
      selfcoreOriginalAncestorLiteralMLevel state valid m marked firstTerminal firstLeast first firstEnd (firstLevels.length-j) (by omega) (by omega))
    (secondSupport : ∀ j,(before : j<secondLevels.length) → secondLevels[j]'before=
      selfcoreOriginalAncestorLiteralMLevel state valid m marked secondTerminal secondLeast second secondEnd (secondLevels.length-j) (by omega) (by omega))
    (firstInner : SelfcoreNativeChainState (firstLevels.length+1))
    (secondInner : SelfcoreNativeChainState (secondLevels.length+1)) (inners : HEq firstInner secondInner)
    (firstRecovered : SelfcoreNativeChainStateIso
      (selfcoreOriginalCanonicalRecoveryPhysicalState state loopless m firstTerminal firstLeast first firstEnd (firstLevels.length+1) (by omega) firstBound) firstInner)
    (secondRecovered : SelfcoreNativeChainStateIso
      (selfcoreOriginalCanonicalRecoveryPhysicalState state loopless m secondTerminal secondLeast second secondEnd (secondLevels.length+1) (by omega) secondBound) secondInner)
    (recoveries : HEq firstRecovered secondRecovered) :
    HEq (selfcoreOriginalCanonicalRecoverLiteralCode state loopless shape valid m marked marks firstTerminal firstLeast first firstEnd
      firstLevels firstBound firstSupport firstInner firstRecovered)
    (selfcoreOriginalCanonicalRecoverLiteralCode state loopless shape valid m marked marks secondTerminal secondLeast second secondEnd
      secondLevels secondBound secondSupport secondInner secondRecovered) := by
  cases rosters
  exact selfcore_original_canonical_WHOLE_literal_recovery_independent_extraction_exact state loopless shape valid m marked marks
    firstTerminal secondTerminal firstLeast secondLeast first second firstEnd secondEnd firstLevels firstBound secondBound
    firstSupport secondSupport firstInner secondInner (eq_of_heq inners) firstRecovered secondRecovered recoveries

include firstLeast secondLeast firstEnd secondEnd in
theorem selfcore_original_canonical_ENTIRE_complete_code_recovery_independent_extraction_exact :
    HEq (selfcoreOriginalCanonicalCompleteCodeRecovery state loopless shape valid m marked marks firstTerminal firstLeast first firstEnd)
      (selfcoreOriginalCanonicalCompleteCodeRecovery state loopless shape valid m marked marks secondTerminal secondLeast second secondEnd) := by
  have packages := selfcore_original_canonical_COMPLETE_seed_and_schedule_independent_extraction_exact state loopless shape valid m marked marks
    firstTerminal secondTerminal firstLeast secondLeast first second firstEnd secondEnd
  have rosters := (Sigma.mk.inj packages).1
  have seeds := (Sigma.mk.inj packages).2
  have isos := selfcore_original_canonical_ENTIRE_complete_seed_iso_independent_extraction_exact state loopless shape valid m marked marks
    firstTerminal secondTerminal firstLeast secondLeast first second firstEnd secondEnd
  unfold selfcoreOriginalCanonicalCompleteCodeRecovery
  dsimp only
  apply selfcore_original_canonical_WHOLE_recovery_roster_transport
  · exact rosters
  · exact seeds
  · exact isos

include firstLeast secondLeast firstEnd secondEnd in
theorem selfcore_original_canonical_ENTIRE_complete_literal_code_and_iso_independent_extraction_exact :
    HEq (selfcoreOriginalCanonicalCompleteLiteralCode state loopless shape valid m marked marks firstTerminal firstLeast first firstEnd)
      (selfcoreOriginalCanonicalCompleteLiteralCode state loopless shape valid m marked marks secondTerminal secondLeast second secondEnd) ∧
    HEq (selfcoreOriginalCanonicalCompleteRecoveredIso state loopless shape valid m marked marks firstTerminal firstLeast first firstEnd)
      (selfcoreOriginalCanonicalCompleteRecoveredIso state loopless shape valid m marked marks secondTerminal secondLeast second secondEnd) := by
  have seeds := selfcore_original_canonical_COMPLETE_seed_and_schedule_independent_extraction_exact state loopless shape valid m marked marks
    firstTerminal secondTerminal firstLeast secondLeast first second firstEnd secondEnd
  have parents := selfcore_original_ALL_recovery_physical_prefix_states_unique state loopless m firstTerminal secondTerminal firstLeast secondLeast
    first second firstEnd secondEnd 1 (by omega)
    (by have positive := selfcore_original_terminal_complete_frame_depth_positive state firstTerminal first firstEnd; omega)
    (by have positive := selfcore_original_terminal_complete_frame_depth_positive state secondTerminal second secondEnd; omega)
  have packages := selfcore_original_canonical_ENTIRE_complete_code_recovery_independent_extraction_exact state loopless shape valid m marked marks
    firstTerminal secondTerminal firstLeast secondLeast first second firstEnd secondEnd
  exact selfcore_complete_recovery_ENTIRE_fields_congruence _ _ (Sigma.mk.inj seeds).1 _ _ (Sigma.mk.inj seeds).2 _ _ parents _ _ packages

end
end ReducibleFlow.Formal


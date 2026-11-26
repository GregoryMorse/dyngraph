module
public import SelfcoreOriginalCanonicalStepTransportNaturality

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

theorem selfcore_original_reconstruction_mark_subtype_HEq
    (state : MarkedStrongState.{0}) (first second : OriginalTowerReturnNode state) (nodes : first=second)
    (m : state.carrier) (firstMember : first.region m) (secondMember : second.region m) :
    HEq (⟨m,firstMember⟩ : {a // first.region a}) (⟨m,secondMember⟩ : {a // second.region a}) := by
  cases nodes
  rfl

section
variable (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
  (firstNode secondNode : OriginalTowerReturnNode state) (nodes : firstNode=secondNode)
  (firstValid : (firstNode.returnState state).AllMarksValid) (secondValid : (secondNode.returnState state).AllMarksValid)
  (firstLoopless : Loopless (firstNode.returnState state).relation) (secondLoopless : Loopless (secondNode.returnState state).relation)
  (firstQ : MarkedLevelVertex (firstNode.returnState state)) (secondQ : MarkedLevelVertex (secondNode.returnState state))
  (firstSingleton : ∀ r,r≠firstQ → ∀ a,markedLevelLabel (firstNode.returnState state) a=r → a=markedLevelEntry (firstNode.returnState state) r)
  (secondSingleton : ∀ r,r≠secondQ → ∀ a,markedLevelLabel (secondNode.returnState state) a=r → a=markedLevelEntry (secondNode.returnState state) r)
  (firstDifferent : firstQ≠markedLevelLabel (firstNode.returnState state) (firstNode.returnState state).header)
  (secondDifferent : secondQ≠markedLevelLabel (secondNode.returnState state) (secondNode.returnState state).header)
  (firstFat : MarkedLevelFatChild (firstNode.returnState state) firstQ)
  (secondFat : MarkedLevelFatChild (secondNode.returnState state) secondQ)
  (firstNext secondNext : OriginalTowerReturnNode state) (nexts : firstNext=secondNext)
  (firstNextChild : firstNext.region=originalTowerChildRegion state firstNode firstQ)
  (secondNextChild : secondNext.region=originalTowerChildRegion state secondNode secondQ)
  (remaining : List SelfcoreLiteralMLevel) {firstDepth secondDepth : Nat}
  (first : TowerPhysicalAncestorFrame state firstDepth) (second : TowerPhysicalAncestorFrame state secondDepth)
  (firstBound : remaining.length+2≤firstDepth) (secondBound : remaining.length+2≤secondDepth)
  (firstParent : first.region (remaining.length+1)=firstNode.region)
  (secondParent : second.region (remaining.length+1)=secondNode.region)
  (firstChild : first.region (remaining.length+2)=originalTowerChildRegion state firstNode firstQ)
  (secondChild : second.region (remaining.length+2)=originalTowerChildRegion state secondNode secondQ)
  (firstMark : {a : state.carrier // firstNode.region a}) (secondMark : {a : state.carrier // secondNode.region a})
  (marks : HEq firstMark secondMark)
  (firstMember : markedLevelLabel (firstNode.returnState state) (some firstMark)=firstQ)
  (secondMember : markedLevelLabel (secondNode.returnState state) (some secondMark)=secondQ)
  (common : ∀ j,j≤remaining.length+2 → first.region j=second.region j)

include nodes nexts marks common in
theorem selfcore_original_canonical_next_state_node_congruence :
    selfcoreOriginalCanonicalNextState state loopless firstNode firstQ firstFat firstNext firstNextChild remaining
      first firstBound firstChild firstMark firstMember=
    selfcoreOriginalCanonicalNextState state loopless secondNode secondQ secondFat secondNext secondNextChild remaining
      second secondBound secondChild secondMark secondMember := by
  cases nodes
  cases nexts
  cases eq_of_heq marks
  have qs : firstQ=secondQ := firstMember.symm.trans secondMember
  cases qs
  exact selfcore_original_canonical_ENTIRE_next_state_common_frames state loopless firstNode firstQ firstFat firstNext firstNextChild remaining
    first second firstBound secondBound firstChild secondChild firstMark firstMember common

variable (firstInner secondInner : SelfcoreNativeChainState (remaining.length+2)) (inners : firstInner=secondInner)
  (firstRecovered : SelfcoreNativeChainStateIso
    (selfcoreOriginalCanonicalNextState state loopless firstNode firstQ firstFat firstNext firstNextChild remaining first firstBound firstChild firstMark firstMember) firstInner)
  (secondRecovered : SelfcoreNativeChainStateIso
    (selfcoreOriginalCanonicalNextState state loopless secondNode secondQ secondFat secondNext secondNextChild remaining second secondBound secondChild secondMark secondMember) secondInner)
  (recoveries : HEq firstRecovered secondRecovered)

include nodes nexts marks common inners recoveries in
theorem selfcore_original_canonical_actual_native_step_node_congruence :
    HEq (selfcoreOriginalCanonicalNativeStep state loopless firstNode firstValid firstLoopless firstQ firstSingleton firstDifferent firstFat firstNext firstNextChild
      remaining first firstBound firstParent firstChild firstMark firstMember firstInner firstRecovered)
    (selfcoreOriginalCanonicalNativeStep state loopless secondNode secondValid secondLoopless secondQ secondSingleton secondDifferent secondFat secondNext secondNextChild
      remaining second secondBound secondParent secondChild secondMark secondMember secondInner secondRecovered) := by
  cases nodes
  cases nexts
  cases eq_of_heq marks
  have qs : firstQ=secondQ := firstMember.symm.trans secondMember
  cases qs
  exact selfcore_original_canonical_ENTIRE_actual_native_step_common_frames state loopless firstNode firstValid firstLoopless firstQ
    firstSingleton firstDifferent firstFat firstNext firstNextChild remaining first second firstBound secondBound
    firstParent secondParent firstChild secondChild firstMark firstMember common firstInner secondInner inners firstRecovered secondRecovered recoveries

end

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
  (remaining : List SelfcoreLiteralMLevel)
  (firstBound : remaining.length+2≤firstDepth) (secondBound : remaining.length+2≤secondDepth)
  (firstInner secondInner : SelfcoreNativeChainState (remaining.length+2)) (inners : firstInner=secondInner)
  (firstRecovered : SelfcoreNativeChainStateIso
    (selfcoreOriginalCanonicalRecoveryPhysicalState state loopless m firstTerminal firstLeast first firstEnd (remaining.length+2) (by omega) firstBound) firstInner)
  (secondRecovered : SelfcoreNativeChainStateIso
    (selfcoreOriginalCanonicalRecoveryPhysicalState state loopless m secondTerminal secondLeast second secondEnd (remaining.length+2) (by omega) secondBound) secondInner)
  (recoveries : HEq firstRecovered secondRecovered)

include firstLeast secondLeast firstEnd secondEnd inners recoveries in
theorem selfcore_original_canonical_ENTIRE_recovery_step_independent_extraction_exact :
    HEq (selfcoreOriginalCanonicalRecoveryStep state loopless shape valid m marked marks firstTerminal firstLeast first firstEnd
      remaining firstBound firstInner firstRecovered)
    (selfcoreOriginalCanonicalRecoveryStep state loopless shape valid m marked marks secondTerminal secondLeast second secondEnd
      remaining secondBound secondInner secondRecovered) := by
  have terminals := selfcore_original_least_terminal_source_node_unique state m firstTerminal secondTerminal firstLeast secondLeast
  have regions := firstEnd.trans ((congrArg OriginalTowerReturnNode.region terminals).trans secondEnd.symm)
  have nodes := selfcore_original_ALL_canonical_source_nodes_unique state m firstTerminal secondTerminal firstLeast secondLeast
    first second firstEnd secondEnd (remaining.length+1) (by omega) (by omega) (by omega)
  have nexts := selfcore_original_ALL_canonical_source_nodes_unique state m firstTerminal secondTerminal firstLeast secondLeast
    first second firstEnd secondEnd (remaining.length+2) (by omega) firstBound secondBound
  unfold selfcoreOriginalCanonicalRecoveryStep
  dsimp only
  apply selfcore_original_canonical_actual_native_step_node_congruence
  · exact nodes
  · exact nexts
  · apply selfcore_original_reconstruction_mark_subtype_HEq _ _ _ nodes
  · intro j bound
    exact (tower_ancestor_same_terminal_prefix state first second regions j (by omega) (by omega)).1
  · exact inners
  · exact recoveries

end
end ReducibleFlow.Formal


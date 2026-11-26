module
public import SelfcoreOriginalCanonicalCompleteCodeUnique
public import SelfcoreOriginalOuterACompletePinned

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

theorem selfcore_outer_A_complete_child_produce_inputs_congruence
    (firstLevels secondLevels : List SelfcoreLiteralMLevel) (rosters : firstLevels=secondLevels)
    (firstSeed : SelfcoreNativeChainState (firstLevels.length+1))
    (secondSeed : SelfcoreNativeChainState (secondLevels.length+1)) (seeds : HEq firstSeed secondSeed)
    (firstCode : SelfcoreLiteralNativeChainCode firstLevels firstSeed)
    (secondCode : SelfcoreLiteralNativeChainCode secondLevels secondSeed) (codes : HEq firstCode secondCode) :
    selfcoreLiteralNativeChainProduce firstLevels firstSeed firstCode=
      selfcoreLiteralNativeChainProduce secondLevels secondSeed secondCode := by
  cases rosters
  cases eq_of_heq seeds
  cases eq_of_heq codes
  rfl

theorem selfcore_outer_A_recovered_iso_graph_congruence
    (firstSource secondSource firstTarget secondTarget : SelfcoreNativeChainState 1)
    (sources : firstSource=secondSource) (targets : firstTarget=secondTarget)
    (first : SelfcoreNativeChainStateIso firstSource firstTarget)
    (second : SelfcoreNativeChainStateIso secondSource secondTarget) (isos : HEq first second) : HEq first.graph second.graph := by
  cases sources
  cases targets
  cases eq_of_heq isos
  rfl

def selfcoreOuterANodeReturnIdentityIso (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
    (source target : OriginalTowerReturnNode state) (nodes : source=target) :
    GraphIso (selfcoreOriginalNodePhysicalReturnAlphabet state loopless source).graph.val
      (selfcoreOriginalNodePhysicalReturnAlphabet state loopless target).graph.val := by
  cases nodes
  exact ⟨id,id,fun _ => rfl,fun _ => rfl,fun _ _ => Iff.rfl⟩

theorem selfcore_outer_A_original_child_graph_composition_congruence
    (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
    (source firstNode secondNode : OriginalTowerReturnNode state)
    (firstEq : source=firstNode) (secondEq : source=secondNode)
    (firstTarget secondTarget : SelfcoreNativeChainState 1) (targets : firstTarget=secondTarget)
    (first : GraphIso (selfcoreOriginalNodePhysicalReturnAlphabet state loopless firstNode).graph.val firstTarget.returned.graph.val)
    (second : GraphIso (selfcoreOriginalNodePhysicalReturnAlphabet state loopless secondNode).graph.val secondTarget.returned.graph.val)
    (isos : HEq first second) :
    HEq ((selfcoreOuterANodeReturnIdentityIso state loopless source firstNode firstEq).trans first)
      ((selfcoreOuterANodeReturnIdentityIso state loopless source secondNode secondEq).trans second) := by
  cases firstEq
  cases secondEq
  cases targets
  cases eq_of_heq isos
  rfl

theorem selfcore_outer_A_ENTIRE_child_matrix_transport_congruence
    {C : Type} (E : Option C → Option C → Prop) (n : Nat)
    (firstTarget secondTarget : SelfcoreNativeChainState 1) (targets : firstTarget=secondTarget)
    (first : GraphIso E firstTarget.returned.graph.val) (second : GraphIso E secondTarget.returned.graph.val)
    (isos : HEq first second) (firstFresh : first.forward none=none) (secondFresh : second.forward none=none)
    (firstMatrix secondMatrix : ExitLiftEdges (Fin n) {a : C // E (some a) none} (fun _ => True))
    (matrices : firstMatrix=secondMatrix) :
    HEq ((selfcoreCountedAChildMatrixLabels (selfcoreReturnIsoShooterLabels first firstFresh)).forward firstMatrix)
      ((selfcoreCountedAChildMatrixLabels (selfcoreReturnIsoShooterLabels second secondFresh)).forward secondMatrix) := by
  cases targets
  cases eq_of_heq isos
  cases matrices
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
  (first : TowerPhysicalAncestorFrame state firstDepth) (second : TowerPhysicalAncestorFrame state secondDepth)
  (firstEnd : first.region firstDepth=firstTerminal.region) (secondEnd : second.region secondDepth=secondTerminal.region)

include firstLeast secondLeast firstEnd secondEnd in
theorem selfcore_original_outer_A_ENTIRE_complete_native_child_independent_extraction_exact :
    selfcoreOriginalOuterACompleteNativeChild state loopless shape valid m marked marks firstTerminal firstLeast first firstEnd=
      selfcoreOriginalOuterACompleteNativeChild state loopless shape valid m marked marks secondTerminal secondLeast second secondEnd := by
  have seeds := selfcore_original_canonical_COMPLETE_seed_and_schedule_independent_extraction_exact state loopless shape valid m marked marks
    firstTerminal secondTerminal firstLeast secondLeast first second firstEnd secondEnd
  have codes := (selfcore_original_canonical_ENTIRE_complete_literal_code_and_iso_independent_extraction_exact state loopless shape valid m marked marks
    firstTerminal secondTerminal firstLeast secondLeast first second firstEnd secondEnd).1
  exact selfcore_outer_A_complete_child_produce_inputs_congruence _ _ (Sigma.mk.inj seeds).1 _ _ (Sigma.mk.inj seeds).2 _ _ codes

include firstLeast secondLeast firstEnd secondEnd in
theorem selfcore_original_outer_A_ENTIRE_original_matrix_independent_extraction_exact :
    selfcoreOriginalOuterAExtractedMatrix state loopless shape valid m marked marks firstTerminal firstLeast first firstEnd=
      selfcoreOriginalOuterAExtractedMatrix state loopless shape valid m marked marks secondTerminal secondLeast second secondEnd := by
  rfl

include firstLeast secondLeast firstEnd secondEnd in
theorem selfcore_original_outer_A_ENTIRE_complete_child_graph_iso_independent_extraction_exact :
    HEq (selfcoreOriginalOuterACompleteChildGraphIso state loopless shape valid m marked marks firstTerminal firstLeast first firstEnd)
      (selfcoreOriginalOuterACompleteChildGraphIso state loopless shape valid m marked marks secondTerminal secondLeast second secondEnd) := by
  have targets := selfcore_original_outer_A_ENTIRE_complete_native_child_independent_extraction_exact state loopless shape valid m marked marks
    firstTerminal secondTerminal firstLeast secondLeast first second firstEnd secondEnd
  have sources := selfcore_original_ALL_recovery_physical_prefix_states_unique state loopless m firstTerminal secondTerminal firstLeast secondLeast
    first second firstEnd secondEnd 1 (by omega)
    (by have positive := selfcore_original_terminal_complete_frame_depth_positive state firstTerminal first firstEnd; omega)
    (by have positive := selfcore_original_terminal_complete_frame_depth_positive state secondTerminal second secondEnd; omega)
  have isos := (selfcore_original_canonical_ENTIRE_complete_literal_code_and_iso_independent_extraction_exact state loopless shape valid m marked marks
    firstTerminal secondTerminal firstLeast secondLeast first second firstEnd secondEnd).2
  have graphs := selfcore_outer_A_recovered_iso_graph_congruence _ _ _ _ sources targets _ _ isos
  unfold selfcoreOriginalOuterACompleteChildGraphIso
  exact selfcore_outer_A_original_child_graph_composition_congruence _ _ _ _ _ _ _ _ _ targets _ _ graphs

include firstLeast secondLeast firstEnd secondEnd in
theorem selfcore_original_outer_A_ENTIRE_complete_matrix_independent_extraction_exact :
    HEq (selfcoreOriginalOuterACompleteExtractedMatrix state loopless shape valid m marked marks firstTerminal firstLeast first firstEnd)
      (selfcoreOriginalOuterACompleteExtractedMatrix state loopless shape valid m marked marks secondTerminal secondLeast second secondEnd) := by
  have targets := selfcore_original_outer_A_ENTIRE_complete_native_child_independent_extraction_exact state loopless shape valid m marked marks
    firstTerminal secondTerminal firstLeast secondLeast first second firstEnd secondEnd
  have isos := selfcore_original_outer_A_ENTIRE_complete_child_graph_iso_independent_extraction_exact state loopless shape valid m marked marks
    firstTerminal secondTerminal firstLeast secondLeast first second firstEnd secondEnd
  have matrices := selfcore_original_outer_A_ENTIRE_original_matrix_independent_extraction_exact state loopless shape valid m marked marks
    firstTerminal secondTerminal firstLeast secondLeast first second firstEnd secondEnd
  unfold selfcoreOriginalOuterACompleteExtractedMatrix
  exact selfcore_outer_A_ENTIRE_child_matrix_transport_congruence _ _ _ _ targets _ _ isos _ _ _ _ matrices

end
end ReducibleFlow.Formal


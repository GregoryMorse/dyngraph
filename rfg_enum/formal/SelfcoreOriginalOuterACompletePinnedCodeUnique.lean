module
public import SelfcoreOriginalOuterACompleteMatrixUnique

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

/-- Actual A source pinning and whole M-chain code packaged without extra evidence. -/
noncomputable def selfcoreOuterACompletePinnedCodeAssembly {Q : Type}
    (vertices : FiniteListing Q) (h child : Q) (different : child≠h)
    (primitive : FlatMarkedWholeValidGraph Q h child)
    (levels : List SelfcoreLiteralMLevel) (seed : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels seed)
    (matrix : ExitLiftEdges (Fin (selectionSize vertices.elements (fun a => primitive.val.val child a)))
      {a : (selfcoreLiteralNativeChainProduce levels seed code).carrier //
        (selfcoreLiteralNativeChainProduce levels seed code).returned.graph.val (some a) none} (fun _ => True)) :
    (pinned : FlatMarkedWholeValidGraph
      (Fin ((subtypeListing vertices (fun a => a≠h ∧ a≠child)).elements.length+2)) ⟨0,by omega⟩ ⟨1,by omega⟩) ×
      SelfcoreLiteralNativeWholeMatrixCode levels seed
        (selectionSize (finListing _).elements (fun a => pinned.val.val ⟨1,by omega⟩ a)) :=
  let pinned := (selfcoreASourcePinnedPrimitiveMatrixLabels vertices h child different).forward ⟨primitive,matrix⟩
  ⟨pinned.fst,⟨code,pinned.snd⟩⟩

theorem selfcore_outer_A_ENTIRE_pinned_code_assembly_congruence {Q : Type}
    (vertices : FiniteListing Q) (h child : Q) (different : child≠h)
    (primitive : FlatMarkedWholeValidGraph Q h child)
    (firstLevels secondLevels : List SelfcoreLiteralMLevel) (rosters : firstLevels=secondLevels)
    (firstSeed : SelfcoreNativeChainState (firstLevels.length+1))
    (secondSeed : SelfcoreNativeChainState (secondLevels.length+1)) (seeds : HEq firstSeed secondSeed)
    (firstCode : SelfcoreLiteralNativeChainCode firstLevels firstSeed)
    (secondCode : SelfcoreLiteralNativeChainCode secondLevels secondSeed) (codes : HEq firstCode secondCode)
    (firstMatrix : ExitLiftEdges (Fin (selectionSize vertices.elements (fun a => primitive.val.val child a)))
      {a : (selfcoreLiteralNativeChainProduce firstLevels firstSeed firstCode).carrier //
        (selfcoreLiteralNativeChainProduce firstLevels firstSeed firstCode).returned.graph.val (some a) none} (fun _ => True))
    (secondMatrix : ExitLiftEdges (Fin (selectionSize vertices.elements (fun a => primitive.val.val child a)))
      {a : (selfcoreLiteralNativeChainProduce secondLevels secondSeed secondCode).carrier //
        (selfcoreLiteralNativeChainProduce secondLevels secondSeed secondCode).returned.graph.val (some a) none} (fun _ => True))
    (matrices : HEq firstMatrix secondMatrix) :
    HEq (selfcoreOuterACompletePinnedCodeAssembly vertices h child different primitive firstLevels firstSeed firstCode firstMatrix)
      (selfcoreOuterACompletePinnedCodeAssembly vertices h child different primitive secondLevels secondSeed secondCode secondMatrix) := by
  cases rosters
  cases eq_of_heq seeds
  cases eq_of_heq codes
  cases eq_of_heq matrices
  rfl

theorem selfcore_outer_A_ENTIRE_pinned_code_fields_congruence
    (n : Nat) (firstLevels secondLevels : List SelfcoreLiteralMLevel) (rosters : firstLevels=secondLevels)
    (firstSeed : SelfcoreNativeChainState (firstLevels.length+1))
    (secondSeed : SelfcoreNativeChainState (secondLevels.length+1)) (seeds : HEq firstSeed secondSeed)
    (first : (primitive : FlatMarkedWholeValidGraph (Fin (n+2)) ⟨0,by omega⟩ ⟨1,by omega⟩) ×
      SelfcoreLiteralNativeWholeMatrixCode firstLevels firstSeed
        (selectionSize (finListing (n+2)).elements (fun a => primitive.val.val ⟨1,by omega⟩ a)))
    (second : (primitive : FlatMarkedWholeValidGraph (Fin (n+2)) ⟨0,by omega⟩ ⟨1,by omega⟩) ×
      SelfcoreLiteralNativeWholeMatrixCode secondLevels secondSeed
        (selectionSize (finListing (n+2)).elements (fun a => primitive.val.val ⟨1,by omega⟩ a)))
    (packages : HEq first second) : first.fst=second.fst ∧ HEq first.snd second.snd := by
  cases rosters
  cases eq_of_heq seeds
  have same := eq_of_heq packages
  exact ⟨congrArg Sigma.fst same,(Sigma.mk.inj same).2⟩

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
theorem selfcore_original_outer_A_ENTIRE_complete_pinned_literal_code_independent_extraction_exact :
    HEq (selfcoreOriginalOuterACompletePinnedLiteralCode state loopless shape valid m marked marks firstTerminal firstLeast first firstEnd)
      (selfcoreOriginalOuterACompletePinnedLiteralCode state loopless shape valid m marked marks secondTerminal secondLeast second secondEnd) := by
  have seeds := selfcore_original_canonical_COMPLETE_seed_and_schedule_independent_extraction_exact state loopless shape valid m marked marks
    firstTerminal secondTerminal firstLeast secondLeast first second firstEnd secondEnd
  have codes := (selfcore_original_canonical_ENTIRE_complete_literal_code_and_iso_independent_extraction_exact state loopless shape valid m marked marks
    firstTerminal secondTerminal firstLeast secondLeast first second firstEnd secondEnd).1
  have matrices := selfcore_original_outer_A_ENTIRE_complete_matrix_independent_extraction_exact state loopless shape valid m marked marks
    firstTerminal secondTerminal firstLeast secondLeast first second firstEnd secondEnd
  exact selfcore_outer_A_ENTIRE_pinned_code_assembly_congruence _ _ _ _ _ _ _ (Sigma.mk.inj seeds).1 _ _ (Sigma.mk.inj seeds).2 _ _ codes _ _ matrices

include firstLeast secondLeast firstEnd secondEnd in
theorem selfcore_original_outer_A_ENTIRE_pinned_primitive_and_whole_matrix_code_independent_extraction_exact :
    (selfcoreOriginalOuterACompletePinnedLiteralCode state loopless shape valid m marked marks firstTerminal firstLeast first firstEnd).fst=
      (selfcoreOriginalOuterACompletePinnedLiteralCode state loopless shape valid m marked marks secondTerminal secondLeast second secondEnd).fst ∧
    HEq (selfcoreOriginalOuterACompletePinnedLiteralCode state loopless shape valid m marked marks firstTerminal firstLeast first firstEnd).snd
      (selfcoreOriginalOuterACompletePinnedLiteralCode state loopless shape valid m marked marks secondTerminal secondLeast second secondEnd).snd := by
  have seeds := selfcore_original_canonical_COMPLETE_seed_and_schedule_independent_extraction_exact state loopless shape valid m marked marks
    firstTerminal secondTerminal firstLeast secondLeast first second firstEnd secondEnd
  have packages := selfcore_original_outer_A_ENTIRE_complete_pinned_literal_code_independent_extraction_exact state loopless shape valid m marked marks
    firstTerminal secondTerminal firstLeast secondLeast first second firstEnd secondEnd
  exact selfcore_outer_A_ENTIRE_pinned_code_fields_congruence _ _ _ (Sigma.mk.inj seeds).1 _ _ (Sigma.mk.inj seeds).2 _ _ packages

end
end ReducibleFlow.Formal


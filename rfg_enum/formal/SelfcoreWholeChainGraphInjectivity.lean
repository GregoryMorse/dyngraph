module
public import SelfcoreCountedAFinalMatrixRecovery

@[expose] public section

/-! ENTIRE arbitrary-length native graph/code injectivity: the initial tags,
every literal M choice and the final A matrix are recovered from the graph. -/
namespace ReducibleFlow.Formal
open Classical

noncomputable def selfcoreLiteralNativeWholeMatrixGraphMap
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1)) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (code : SelfcoreLiteralNativeWholeMatrixCode levels state
      (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q))) :
  StrongRootedGraph (SelfcoreFixedPhysicalOuterCarrier levels state.carrier size)
    (selfcoreFixedPhysicalOuterRoot levels state.carrier size) :=
  selfcoreLiteralWHOLEFixedPhysicalOuterGraph levels state code.fst size primitive code.snd

theorem selfcore_WHOLE_native_fixed_state_graph_map_injective
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1)) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩) :
  Function.Injective (selfcoreLiteralNativeWholeMatrixGraphMap levels state size primitive) := by
  induction levels with
  | nil =>
    intro first second same
    exact selfcore_WHOLE_fixed_empty_chain_graph_forces_final_A_matrices_equal state size primitive first second same
  | cons level remaining ih =>
    intro first second same
    rcases first with ⟨⟨firstChoice,firstTail⟩,firstMatrix⟩
    rcases second with ⟨⟨secondChoice,secondTail⟩,secondMatrix⟩
    let liftedFirst : SelfcoreLiteralNativeSeedWholeMatrixCode (level::remaining) state
        (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)) :=
      ⟨state.assignment,⟨⟨firstChoice,firstTail⟩,firstMatrix⟩⟩
    let liftedSecond : SelfcoreLiteralNativeSeedWholeMatrixCode (level::remaining) state
        (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)) :=
      ⟨state.assignment,⟨⟨secondChoice,secondTail⟩,secondMatrix⟩⟩
    have lifted : selfcoreNativeWholeSeedFixedPhysicalGraphMap (level::remaining) state size primitive liftedFirst=
        selfcoreNativeWholeSeedFixedPhysicalGraphMap (level::remaining) state size primitive liftedSecond := same
    have recoveredChoice := selfcore_WHOLE_fixed_seed_graph_equality_forces_exact_first_native_choice
      level remaining state size primitive liftedFirst liftedSecond lifted
    have choices : firstChoice=secondChoice := eq_of_heq (Sigma.mk.inj recoveredChoice).2
    cases choices
    let next := selfcoreLiteralNativeChainAdvance level remaining state firstChoice
    have suffix := selfcore_WHOLE_fixed_graph_equality_forces_suffix_graph_equality level remaining state firstChoice size primitive
      ⟨firstTail,firstMatrix⟩ ⟨secondTail,secondMatrix⟩ same
    have tails := ih next suffix
    exact congrArg (fun tail : SelfcoreLiteralNativeWholeMatrixCode remaining next
        (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)) =>
      (⟨⟨firstChoice,tail.fst⟩,tail.snd⟩ : SelfcoreLiteralNativeWholeMatrixCode (level::remaining) state
        (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))) tails

theorem selfcore_WHOLE_native_seed_graph_map_injective {parts : Nat}
    (levels : List SelfcoreLiteralMLevel) (seed : SelfcoreNativeChainState parts) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩) :
  Function.Injective (selfcoreNativeWholeSeedFixedPhysicalGraphMap levels seed size primitive) := by
  intro first second same
  rcases first with ⟨firstAssignment,firstBody⟩
  rcases second with ⟨secondAssignment,secondBody⟩
  have assignments := selfcore_WHOLE_fixed_physical_graph_equality_forces_ALL_initial_tags_equal levels seed size primitive
    ⟨firstAssignment,firstBody⟩ ⟨secondAssignment,secondBody⟩ same
  change firstAssignment=secondAssignment at assignments
  cases assignments
  have bodies := selfcore_WHOLE_native_fixed_state_graph_map_injective levels
    (selfcoreNativeSeedRetag seed (levels.length+1) firstAssignment) size primitive same
  exact congrArg (fun body => Sigma.mk firstAssignment body) bodies

end ReducibleFlow.Formal


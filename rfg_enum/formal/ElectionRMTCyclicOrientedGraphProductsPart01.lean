module
public import OeisSourceStrongOrbitExports
public import OeisPointedExitOrbitExports
public import OeisLoopySourceSinkExports
public import OeisSourceSinkOrbitExports
public import NumericPointedCoReachNativeSum
public import OeisSourceSinkFixedNative
public import ActualSourceFixedInventoryFormula
public import ElectionRMTRestrictionNativeCells
public import TowerOriginalRawWholeSourceCaller

@[expose] public section

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_cyclic_ENTIRE_linear_hard_core_prefix_IS_same_original_chain
    (forward : Bool) (first last : List ElectionOriginalElevenResidual)
    (chain : ElectionRMTOpenHardCoreChain forward (first++last)) : ElectionRMTOpenHardCoreChain forward first := by
  induction first with
  | nil=>trivial
  | cons a rest ih=>
    cases rest with
    | nil=>trivial
    | cons b rest=>exact ⟨chain.1,ih chain.2⟩

/-- ALL word lengths and BOTH orientations: actual empty first/last
letters force the derived whole open residual to C/D. Every intermediate
prefix success and its retained first-survival flag are derived. -/
theorem election_ring_cyclic_ENTIRE_oriented_hard_core_WORD_with_empty_endpoints_HAS_exact_C_D_fold
    (forward : Bool) (middle : List ElectionOriginalElevenResidual)
    (members : ∀ residual,residual∈(electionRMTOpenEmptyResidual forward::middle)++[electionRMTOpenEmptyResidual forward]→
      residual∈electionRMTOpenPrimitiveAlphabet forward)
    (chain : ElectionRMTOpenHardCoreChain forward ((electionRMTOpenEmptyResidual forward::middle)++[electionRMTOpenEmptyResidual forward])) :
    electionRMTDerivedSeriesClassWord (((electionRMTOpenEmptyResidual forward::middle)++[electionRMTOpenEmptyResidual forward]).map some)=
      some (electionRMTOpenEmptyResidual forward) := by
  have emptyMember : electionRMTOpenEmptyResidual forward∈electionRMTOpenPrimitiveAlphabet forward:=by
    cases forward <;> simp [electionRMTOpenEmptyResidual,electionRMTOpenPrimitiveAlphabet]
  have emptyFlags:=election_ring_open_ENTIRE_primitive_oriented_letter_original_direction_and_FULL_flags forward _ emptyMember
  have emptyPromotion : electionRMTOpenDirectionPromotion forward (electionRMTOpenEmptyResidual forward)=true:=by cases forward <;> rfl
  have emptySurvival : electionRMTOpenDirectionSurvival forward (electionRMTOpenEmptyResidual forward)=true:=by cases forward <;> rfl
  have prefixChain:=election_ring_cyclic_ENTIRE_linear_hard_core_prefix_IS_same_original_chain forward _ _ chain
  obtain ⟨initial,evaluated,direction,survival⟩:=
    election_ring_open_ENTIRE_oriented_hard_core_tail_fold_succeeds_with_SAME_direction_and_first_flag forward true middle
      (electionRMTOpenEmptyResidual forward) (electionRMTOpenEmptyResidual forward) emptyFlags.1 rfl emptySurvival emptyMember
      (fun residual member=>members residual (List.mem_append_left _ (List.mem_cons_of_mem _ member))) prefixChain
  have initialFold : electionRMTDerivedSeriesClassWord ((electionRMTOpenEmptyResidual forward::middle).map some)=some initial:=evaluated
  have guard : electionOriginalSeriesDirectionClassAccept initial (electionRMTOpenEmptyResidual forward) forward=true:=by
    unfold electionOriginalSeriesDirectionClassAccept
    rw [direction,emptyFlags.1,emptyFlags.2.1,emptyPromotion]
    simp
  have step:=election_ring_open_ENTIRE_derived_binary_class_target_IS_summary_of_accepted_direction initial (electionRMTOpenEmptyResidual forward) forward guard
  rw [emptyPromotion,survival] at step
  have summary : electionRMTOpenSeriesResidual forward true true=electionRMTOpenEmptyResidual forward:=by cases forward <;> rfl
  rw [summary] at step
  rw [List.map_append,List.map_singleton,election_ring_open_ENTIRE_derived_class_WORD_snoc_of_actual_nonempty_prefix _
    (by simp),initialFold]
  exact step

/-- Endpoint formula joined to the SAME original whole physical open
spine/native graph. The C/D graph class is proved, not used as a premise. -/
theorem election_ring_cyclic_ENTIRE_actual_WHOLE_open_spine_empty_endpoints_DERIVE_original_C_D_GRAPH_class_and_FULL_native
    {U : Type} (vertices : FiniteListing U) (spine : ElectionSPPhysicalSeriesSpine U) (forward : Bool)
    (middle : List ElectionOriginalElevenResidual)
    (actual : electionRMTOpenSpineActualPrimitiveClassWord spine=
      ((electionRMTOpenEmptyResidual forward::middle)++[electionRMTOpenEmptyResidual forward]).map some)
    (members : ∀ residual,residual∈(electionRMTOpenEmptyResidual forward::middle)++[electionRMTOpenEmptyResidual forward]→
      residual∈electionRMTOpenPrimitiveAlphabet forward)
    (chain : ElectionRMTOpenHardCoreChain forward ((electionRMTOpenEmptyResidual forward::middle)++[electionRMTOpenEmptyResidual forward])) :
    ElectionOriginalElevenGraphResidual (electionSPPhysicalSeriesSpineEvaluate spine) (electionRMTOpenEmptyResidual forward) ∧
      electionOriginalElevenNativeClassify (electionSPSeriesSpineNative spine)
        (electionOriginalElevenGraphSeriesBit (electionSPPhysicalSeriesSpineEvaluate spine))=some (electionRMTOpenEmptyResidual forward) := by
  have evaluated:=election_ring_cyclic_ENTIRE_oriented_hard_core_WORD_with_empty_endpoints_HAS_exact_C_D_fold forward middle members chain
  have native:=election_ring_open_ENTIRE_actual_WHOLE_SPINE_derived_CLASS_FOLD_IS_SAME_original_FULL_native_classifier spine vertices _ (actual ▸ evaluated)
  refine ⟨?_,native⟩
  have graphNative:=native
  rw [election_sp_concat_ENTIRE_ALL_raw_spine_native_SAME_graph] at graphNative
  exact (election_eleven_residual_ENTIRE_native_CLASSIFIER_IFF_independent_original_GRAPH_predicate vertices
    (electionSPPhysicalSeriesSpineEvaluate spine) (electionRMTOpenEmptyResidual forward)).mp graphNative

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_cyclic_ENTIRE_no_adjacent_occupied_primitive_pair_HAS_actual_empty_endpoint
    (forward : Bool) (left right : ElectionOriginalElevenResidual)
    (first : left∈electionRMTOpenPrimitiveAlphabet forward) (last : right∈electionRMTOpenPrimitiveAlphabet forward)
    (separate : ¬(left∈[.rap,.rbp,.e] ∧ right∈[.rap,.rbp,.e])) :
    left=electionRMTOpenEmptyResidual forward ∨ right=electionRMTOpenEmptyResidual forward := by
  cases forward with
  | true=>
    simp only [electionRMTOpenPrimitiveAlphabet,ite_true,List.mem_cons,List.not_mem_nil,or_false] at first last
    rcases first with rfl|rfl|rfl <;> rcases last with rfl|rfl|rfl <;> simp_all [electionRMTOpenEmptyResidual]
  | false=>
    simp only [electionRMTOpenPrimitiveAlphabet,Bool.false_eq_true,ite_false,List.mem_cons,List.not_mem_nil,or_false] at first last
    rcases first with rfl|rfl|rfl <;> rcases last with rfl|rfl|rfl <;> simp_all [electionRMTOpenEmptyResidual]

theorem election_ring_cyclic_ENTIRE_ordered_FIN_word_adjacent_positions_DERIVE_linear_hard_core_chain
    (forward : Bool) (size : Nat) :
    ∀ f : Fin size→ElectionOriginalElevenResidual,
      (∀ a b : Fin size,b.val=a.val+1→f a=electionRMTOpenEmptyResidual forward ∨ f b=electionRMTOpenEmptyResidual forward)→
      ElectionRMTOpenHardCoreChain forward ((List.finRange size).map f) := by
  induction size with
  | zero=>intro f adjacent;trivial
  | succ size ih=>
    intro f adjacent
    have tailChain:=ih (fun i=>f i.succ) (fun a b same=>adjacent a.succ b.succ (by simp only [Fin.val_succ];omega))
    rw [List.finRange_succ,List.map_cons,List.map_map]
    cases size with
    | zero=>trivial
    | succ size=>
      rw [List.finRange_succ,List.map_cons,List.map_map]
      refine ⟨adjacent 0 (Fin.succ 0) rfl,?_⟩
      simpa only [List.finRange_succ,List.map_cons,List.map_map,Function.comp_def] using tailChain

def electionRMTCyclicOpenLetterWord {n : Nat} (letters : Fin (n+2)→ElectionRMTCyclicPrimitiveResidual) : List ElectionOriginalElevenResidual :=
  (List.finRange (n+1)).map (fun i=>(letters ⟨i.val+1,by have bound:=i.isLt;omega⟩).val)

theorem election_ring_cyclic_ENTIRE_actual_open_WORD_has_original_FIRST_and_LAST_positions
    {n : Nat} (positive : 0<n) (letters : Fin (n+2)→ElectionRMTCyclicPrimitiveResidual) :
    ∃ middle,electionRMTCyclicOpenLetterWord letters=
      ((letters ⟨1,by omega⟩).val::middle)++[(letters ⟨n+1,by omega⟩).val] := by
  cases n with
  | zero=>omega
  | succ n=>
    unfold electionRMTCyclicOpenLetterWord
    rw [List.finRange_succ_last,List.map_append,List.map_singleton,List.finRange_succ,List.map_cons,List.map_map]
    exact ⟨_,rfl⟩

/-- The actual open positions ONE..n+ONE inherit their alphabet and
linear adjacency from the original complete cyclic successor law. -/
theorem election_ring_cyclic_ENTIRE_original_cyclic_oriented_law_DERIVES_actual_ordered_OPEN_word_chain
    {n : Nat} (letters : Fin (n+2)→ElectionRMTCyclicPrimitiveResidual) (forward : Bool)
    (members : ∀ cell,(letters cell).val∈electionRMTOpenPrimitiveAlphabet forward)
    (separate : ∀ cell,¬((letters cell).val∈[.rap,.rbp,.e] ∧ (letters (electionRMTCyclicWordNext cell)).val∈[.rap,.rbp,.e])) :
    (∀ residual,residual∈electionRMTCyclicOpenLetterWord letters→residual∈electionRMTOpenPrimitiveAlphabet forward) ∧
      ElectionRMTOpenHardCoreChain forward (electionRMTCyclicOpenLetterWord letters) := by
  constructor
  · intro residual member
    obtain ⟨i,_,same⟩:=List.mem_map.mp member
    rw [←same]
    exact members _
  · apply election_ring_cyclic_ENTIRE_ordered_FIN_word_adjacent_positions_DERIVE_linear_hard_core_chain
    intro a b next
    let first : Fin (n+2):=⟨a.val+1,by have bound:=a.isLt;omega⟩
    let last : Fin (n+2):=⟨b.val+1,by have bound:=b.isLt;omega⟩
    have following : first.val+1<n+2:=by have bound:=b.isLt;change a.val+1+1<n+2;omega
    have same : electionRMTCyclicWordNext first=last:=by
      apply Fin.ext
      simp only [electionRMTCyclicWordNext,dite_eq_left following]
      change a.val+1+1=b.val+1
      omega
    apply election_ring_cyclic_ENTIRE_no_adjacent_occupied_primitive_pair_HAS_actual_empty_endpoint forward _ _ (members first) (members last)
    rw [←same]
    exact separate first

theorem election_ring_cyclic_ENTIRE_occupied_closing_FORCES_BOTH_actual_open_endpoints_empty
    {n : Nat} (positive : 0<n) (letters : Fin (n+2)→ElectionRMTCyclicPrimitiveResidual) (forward : Bool)
    (members : ∀ cell,(letters cell).val∈electionRMTOpenPrimitiveAlphabet forward)
    (separate : ∀ cell,¬((letters cell).val∈[.rap,.rbp,.e] ∧ (letters (electionRMTCyclicWordNext cell)).val∈[.rap,.rbp,.e]))
    (occupied : (letters ⟨0,by omega⟩).val≠electionRMTOpenEmptyResidual forward) :
    ∃ middle,electionRMTCyclicOpenLetterWord letters=
      (electionRMTOpenEmptyResidual forward::middle)++[electionRMTOpenEmptyResidual forward] := by
  let zero : Fin (n+2):=⟨0,by omega⟩
  let first : Fin (n+2):=⟨1,by omega⟩
  let last : Fin (n+2):=⟨n+1,by omega⟩
  have nextZero : electionRMTCyclicWordNext zero=first:=by
    have yes : zero.val+1<n+2:=by change 0+1<n+2;omega
    apply Fin.ext
    simp only [electionRMTCyclicWordNext,dite_eq_left yes]
    rfl
  have nextLast : electionRMTCyclicWordNext last=zero:=by
    have no : ¬last.val+1<n+2:=by change ¬n+1+1<n+2;omega
    apply Fin.ext
    simp only [electionRMTCyclicWordNext,dite_eq_right no]
    rfl
  have firstPair:=election_ring_cyclic_ENTIRE_no_adjacent_occupied_primitive_pair_HAS_actual_empty_endpoint forward _ _
    (members zero) (members first) (by rw [←nextZero];exact separate zero)
  have lastPair:=election_ring_cyclic_ENTIRE_no_adjacent_occupied_primitive_pair_HAS_actual_empty_endpoint forward _ _
    (members last) (members zero) (by rw [←nextLast];exact separate last)
  have firstEmpty : (letters first).val=electionRMTOpenEmptyResidual forward:=firstPair.elim (fun impossible=>False.elim (occupied impossible)) id
  have lastEmpty : (letters last).val=electionRMTOpenEmptyResidual forward:=lastPair.elim id (fun impossible=>False.elim (occupied impossible))
  obtain ⟨middle,word⟩:=election_ring_cyclic_ENTIRE_actual_open_WORD_has_original_FIRST_and_LAST_positions positive letters
  refine ⟨middle,?_⟩
  change electionRMTCyclicOpenLetterWord letters=((letters first).val::middle)++[(letters last).val] at word
  rw [firstEmpty,lastEmpty] at word
  exact word

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_cyclic_ENTIRE_original_C_actual_pole_exchange_IS_same_original_D_GRAPH
    {U : Type} (vertices : FiniteListing U) (graph : Sum (Fin 2) U→Sum (Fin 2) U→Prop)
    (member : ElectionOriginalElevenGraphResidual graph .c) :
    ElectionOriginalElevenGraphResidual (transportedRelation (electionSPPoleSwapLabels U) graph) .d := by
  have tag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode graph (Sum.inl 0) (Sum.inl 1)))=10:=by
    rw [election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits (sumListing (finListing 2) vertices)]
    exact member
  have swapped:=((election_parallel_oneway_ENTIRE_actual_POLE_SWAP_A_B_AND_C_D_TAGS
    (sumListing (finListing 2) vertices) graph (Sum.inl 0) (Sum.inl 1)).2).mpr tag
  have actual : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (transportedRelation (electionSPPoleSwapLabels U) graph) (Sum.inl 0) (Sum.inl 1)))=12:=by
    rw [←election_sp_states_ENTIRE_actual_normalized_exchange,election_mso_native_poles_ENTIRE_original_swap_code]
    exact swapped
  rw [election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits (sumListing (finListing 2) vertices)] at actual
  exact actual

theorem election_ring_cyclic_ENTIRE_actual_closing_pole_gauge_reverses_original_EMPTY_class
    {U : Type} (vertices : FiniteListing U) (graph : Sum (Fin 2) U→Sum (Fin 2) U→Prop) (forward : Bool)
    (member : ElectionOriginalElevenGraphResidual (transportedRelation (electionSPPoleSwapLabels U) graph) (electionRMTOpenEmptyResidual forward)) :
    ElectionOriginalElevenGraphResidual graph (electionRMTOpenEmptyResidual (!forward)) := by
  cases forward with
  | true=>
    have same:=election_ring_cyclic_ENTIRE_original_C_actual_pole_exchange_IS_same_original_D_GRAPH vertices _ member
    rw [election_sp_reverse_ENTIRE_literal_poles_twice] at same
    exact same
  | false=>
    have same:=election_ring_raw_join_ENTIRE_original_D_actual_pole_exchange_IS_same_original_C_GRAPH vertices _ member
    rw [election_sp_reverse_ENTIRE_literal_poles_twice] at same
    exact same

theorem election_ring_cyclic_ENTIRE_actual_closing_pole_gauge_reverses_SAME_original_proper_completion
    {U : Type} (vertices : FiniteListing U) (graph : Sum (Fin 2) U→Sum (Fin 2) U→Prop) (forward : Bool)
    (proper : ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
      (transportedRelation (electionSPPoleSwapLabels U) graph) (Sum.inl 0) (Sum.inl 1) forward (!forward))) :
    ElectionOriginalProperBlockCondition (electionOriginalPoleClosure graph (Sum.inl 0) (Sum.inl 1) (!forward) forward) := by
  cases forward with
  | true=>exact (election_series_ENTIRE_original_CHILD_POLE_SWAP_FORWARD_IFF_BACKWARD vertices graph).mp proper
  | false=>
    have original:=(election_series_ENTIRE_original_CHILD_POLE_SWAP_FORWARD_IFF_BACKWARD vertices
      (transportedRelation (electionSPPoleSwapLabels U) graph)).mpr proper
    rw [election_sp_reverse_ENTIRE_literal_poles_twice] at original
    exact original

/-- ENTIRE actual open-spine/complete-closing native gate, all orders and
both orientations. The cyclic hard-core law is on independent ORIGINAL
Gamma classes; open success, endpoint C/D and the final RAW gate are derived.
The closing ZERO pole reversal and both physical stocks remain explicit. -/
theorem election_ring_cyclic_ENTIRE_oriented_actual_open_WORD_and_gauged_closing_GRAPH_DERIVE_FULL_original_RAW_native_gate
    {L R : Type} {n : Nat} (leftVertices : FiniteListing L) (rightVertices : FiniteListing R) (positive : 0<n)
    (spine : ElectionSPPhysicalSeriesSpine L) (closing : Sum (Fin 2) R→Sum (Fin 2) R→Prop)
    (closingRaw : Strong (UndirectedSupport closing)) (letters : Fin (n+2)→ElectionRMTCyclicPrimitiveResidual)
    (actualOpen : electionRMTOpenSpineActualPrimitiveClassWord spine=(electionRMTCyclicOpenLetterWord letters).map some)
    (actualClosing : ElectionOriginalElevenGraphResidual (transportedRelation (electionSPPoleSwapLabels R) closing) (letters ⟨0,by omega⟩).val)
    (law : ElectionRMTCyclicOrientedHardCoreLaw letters) :
    electionOriginalExecutableStateAccept (electionOriginalExecutableGlueState false (electionSPSeriesSpineNative spine)
      (electionOriginalBlockFiniteCode closing (Sum.inl 0) (Sum.inl 1)))=true := by
  have directionCase (forward : Bool) (members : ∀ cell,(letters cell).val∈electionRMTOpenPrimitiveAlphabet forward) :
      electionOriginalExecutableStateAccept (electionOriginalExecutableGlueState false (electionSPSeriesSpineNative spine)
        (electionOriginalBlockFiniteCode closing (Sum.inl 0) (Sum.inl 1)))=true:=by
    have openWord:=election_ring_cyclic_ENTIRE_original_cyclic_oriented_law_DERIVES_actual_ordered_OPEN_word_chain letters forward members law.2
    obtain ⟨output,evaluated,native,accepted,openProper⟩:=
      election_ring_open_ENTIRE_actual_WHOLE_SPINE_oriented_hard_core_WORD_DERIVES_original_NATIVE_and_proper_completion
        leftVertices spine forward _ actualOpen openWord.1 openWord.2
    let opened:=electionSPPhysicalSeriesSpineEvaluate spine
    have openRaw:=((election_sp_series_domain_ENTIRE_ALL_raw_spines_domain_and_RAW spine).2)
    have closingFlags:=election_ring_open_ENTIRE_primitive_oriented_letter_original_direction_and_FULL_flags forward _ (members ⟨0,by omega⟩)
    have closingNormalizedProper:=election_ring_raw_join_ENTIRE_original_GRAPH_class_direction_DERIVES_same_one_way_proper_completion
      rightVertices (transportedRelation (electionSPPoleSwapLabels R) closing) _ actualClosing forward closingFlags.1
    have closingProper:=election_ring_cyclic_ENTIRE_actual_closing_pole_gauge_reverses_SAME_original_proper_completion rightVertices closing forward closingNormalizedProper
    rw [election_sp_concat_ENTIRE_ALL_raw_spine_native_SAME_graph]
    by_cases empty : (letters ⟨0,by omega⟩).val=electionRMTOpenEmptyResidual forward
    · have closingEmpty:=actualClosing
      rw [empty] at closingEmpty
      have originalEmpty:=election_ring_cyclic_ENTIRE_actual_closing_pole_gauge_reverses_original_EMPTY_class rightVertices closing forward closingEmpty
      rw [election_sp_states_ENTIRE_actual_parallel_comm]
      cases forward with
      | true=>exact (election_ring_raw_join_ENTIRE_original_D_and_opposite_completion_DERIVE_WHOLE_RAW_proper_and_FULL_native_ACCEPT
          rightVertices leftVertices closing opened closingRaw openRaw originalEmpty openProper).2
      | false=>exact (election_ring_raw_join_ENTIRE_original_C_and_opposite_completion_DERIVE_WHOLE_RAW_proper_and_FULL_native_ACCEPT
          rightVertices leftVertices closing opened closingRaw openRaw originalEmpty openProper).2
    · obtain ⟨middle,endpoints⟩:=election_ring_cyclic_ENTIRE_occupied_closing_FORCES_BOTH_actual_open_endpoints_empty positive letters forward members law.2 empty
      have actual:=actualOpen
      rw [endpoints] at actual
      have endpointClass:=(election_ring_cyclic_ENTIRE_actual_WHOLE_open_spine_empty_endpoints_DERIVE_original_C_D_GRAPH_class_and_FULL_native
        leftVertices spine forward middle actual (endpoints ▸ openWord.1) (endpoints ▸ openWord.2)).1
      cases forward with
      | true=>exact (election_ring_raw_join_ENTIRE_original_C_and_opposite_completion_DERIVE_WHOLE_RAW_proper_and_FULL_native_ACCEPT
          leftVertices rightVertices opened closing openRaw closingRaw endpointClass closingProper).2
      | false=>exact (election_ring_raw_join_ENTIRE_original_D_and_opposite_completion_DERIVE_WHOLE_RAW_proper_and_FULL_native_ACCEPT
          leftVertices rightVertices opened closing openRaw closingRaw endpointClass closingProper).2
  rcases law.1 with forward|backward
  · exact directionCase true forward
  · exact directionCase false backward

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_cyclic_ENTIRE_actual_factor_pole_swap_COMMUTES_with_SAME_private_stock_relabel
    {U W : Type} (labels : LabelIso U W) (factor : ElectionSPTerminalIrreducibleFactor U) :
    electionSPSeriesFactorPoleSwap (electionSPSeriesFactorRelabel labels factor)=
      electionSPSeriesFactorRelabel labels (electionSPSeriesFactorPoleSwap factor) := by
  apply Subtype.ext
  exact election_series_head_ENTIRE_pole_swap_commutes_ALL_physical_relabel labels factor.val

noncomputable def electionRMTCyclicFrameGaugedFactor {V : Type} (frame : ElectionRMTIndependentPhysicalGammaFrame V)
    (family : ElectionRMTCyclicGammaGraphFamily frame.snd) (slot : ElectionRMTCyclicGammaSlot frame.snd) :
    ElectionSPTerminalIrreducibleFactor (ElectionRMTCyclicGammaCell frame.snd slot) :=
  if ((electionRMTGammaClosingFirstRoster frame.snd).forward slot).val=0 then electionSPSeriesFactorPoleSwap (family slot) else family slot

/-- EVERY actual original normalized Gamma graph follows its own physical
word-owner stock map. Closing ZERO's pole reversal commutes with that SAME
stock transport, including all directed arcs/flags and independent labels. -/
theorem election_ring_cyclic_ENTIRE_actual_FRAME_gauged_Gamma_EQUALS_original_WORD_gauged_Gamma_under_physical_stock_map
    {V : Type} (frame : ElectionRMTIndependentPhysicalGammaFrame V) (family : ElectionRMTCyclicGammaGraphFamily frame.snd)
    (slot : ElectionRMTCyclicGammaSlot frame.snd) :
    electionRMTCyclicWordCellFactor (electionRMTPhysicalFrameWordOwner frame)
      ((electionRMTPhysicalFrameWordGammaGraphLabels frame).forward family) ((electionRMTGammaClosingFirstRoster frame.snd).forward slot)=
      electionSPSeriesFactorRelabel (electionRMTPhysicalGammaWordOwnerCellLabels frame slot) (electionRMTCyclicFrameGaugedFactor frame family slot) := by
  unfold electionRMTCyclicWordCellFactor electionRMTCyclicFrameGaugedFactor
  have actual:=election_rmt_word_coordinates_ENTIRE_GRAPH_family_EVERY_actual_slot frame family slot
  by_cases closing : ((electionRMTGammaClosingFirstRoster frame.snd).forward slot).val=0
  · simp only [ite_eq_left closing,actual]
    exact election_ring_cyclic_ENTIRE_actual_factor_pole_swap_COMMUTES_with_SAME_private_stock_relabel _ _
  · simp only [ite_eq_right closing,actual]

theorem election_ring_cyclic_ENTIRE_actual_FRAME_WORD_gauged_GRAPH_residuals_are_the_SAME_original_predicates
    {V : Type} (vertices : FiniteListing V) (frame : ElectionRMTIndependentPhysicalGammaFrame V)
    (family : ElectionRMTCyclicGammaGraphFamily frame.snd) (slot : ElectionRMTCyclicGammaSlot frame.snd)
    (residual : ElectionOriginalElevenResidual) :
    ElectionOriginalElevenGraphResidual
      (electionRMTCyclicWordCellFactor (electionRMTPhysicalFrameWordOwner frame)
        ((electionRMTPhysicalFrameWordGammaGraphLabels frame).forward family) ((electionRMTGammaClosingFirstRoster frame.snd).forward slot)).val residual↔
      ElectionOriginalElevenGraphResidual (electionRMTCyclicFrameGaugedFactor frame family slot).val residual := by
  rw [election_ring_cyclic_ENTIRE_actual_FRAME_gauged_Gamma_EQUALS_original_WORD_gauged_Gamma_under_physical_stock_map]
  exact election_head_local_body_ENTIRE_ALL_original_GRAPH_residuals_preserved_by_actual_stock_transport
    (electionRMTCyclicGammaCellListing (ordinaryTwoMarkListing vertices frame.fst.val.fst frame.fst.val.snd) frame.snd slot)
    (electionRMTCompleteWordOwnerCellListing vertices (electionRMTPhysicalFrameWordOwner frame) ((electionRMTGammaClosingFirstRoster frame.snd).forward slot))
    (electionRMTPhysicalGammaWordOwnerCellLabels frame slot) (electionRMTCyclicFrameGaugedFactor frame family slot).val residual

/-- Complete original open index word, in its actual physical order,
is literally positions ONE through n+ONE of the same closing-first word. -/
theorem election_ring_cyclic_ENTIRE_actual_FRAME_open_allocation_letter_WORD_IS_same_complete_cyclic_OPEN_word
    {V : Type} (frame : ElectionRMTIndependentPhysicalGammaFrame V)
    (letters : Fin ((electionSPSeriesAllocationFlat frame.snd.snd.val).fst+2)→ElectionRMTCyclicPrimitiveResidual) :
    (electionSPSeriesAllocationIndexWord frame.snd.snd.val).map
      (fun i=>(letters ((electionRMTGammaClosingFirstRoster frame.snd).forward (Sum.inr i))).val)=electionRMTCyclicOpenLetterWord letters := by
  have ordered:=election_sp_flat_allocation_ENTIRE_ALL_factor_positions_IN_ORDER frame.snd.snd.val
  unfold electionRMTCyclicOpenLetterWord
  rw [←ordered,List.map_map]
  rfl

theorem election_ring_cyclic_ENTIRE_actual_FRAME_positive_flat_open_joint_count
    {V : Type} (frame : ElectionRMTIndependentPhysicalGammaFrame V) : 0<(electionSPSeriesAllocationFlat frame.snd.snd.val).fst := by
  have ordered:=congrArg List.length (election_sp_flat_allocation_ENTIRE_ALL_factor_positions_IN_ORDER frame.snd.snd.val)
  simp only [List.length_map,List.length_finRange] at ordered
  have positive:=frame.snd.snd.property
  omega

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_cyclic_ENTIRE_original_FRAME_WORD_class_coordinates_DERIVE_SAME_actual_OPEN_spine_word
    {V : Type} (vertices : FiniteListing V) (frame : ElectionRMTIndependentPhysicalGammaFrame V)
    (family : ElectionRMTCyclicGammaGraphFamily frame.snd)
    (letters : Fin ((electionSPSeriesAllocationFlat frame.snd.snd.val).fst+2)→ElectionRMTCyclicPrimitiveResidual)
    (classes : ∀ cell,ElectionOriginalElevenGraphResidual
      (electionRMTCyclicWordCellFactor (electionRMTPhysicalFrameWordOwner frame)
        ((electionRMTPhysicalFrameWordGammaGraphLabels frame).forward family) cell).val (letters cell).val) :
    electionRMTOpenSpineActualPrimitiveClassWord (electionSPSeriesAllocationBuild frame.snd.snd.val (fun i=>family (Sum.inr i)))=
      (electionRMTCyclicOpenLetterWord letters).map some := by
  let innerVertices:=ordinaryTwoMarkListing vertices frame.fst.val.fst frame.fst.val.snd
  have cellClasses : ∀ i,ElectionOriginalElevenGraphResidual (family (Sum.inr i)).val
      (letters ((electionRMTGammaClosingFirstRoster frame.snd).forward (Sum.inr i))).val:=by
    intro i
    have original:=(election_ring_cyclic_ENTIRE_actual_FRAME_WORD_gauged_GRAPH_residuals_are_the_SAME_original_predicates
      vertices frame family (Sum.inr i) _).mp (classes _)
    have nonzero : ((electionRMTGammaClosingFirstRoster frame.snd).forward (Sum.inr i)).val≠0:=by
      change ((electionSPSeriesAllocationFlatIndexLabels frame.snd.snd.val).forward i).val+1≠0
      omega
    simpa only [electionRMTCyclicFrameGaugedFactor,ite_eq_right nonzero] using original
  have actual:=election_ring_open_ENTIRE_original_ALLOCATION_actual_factor_GRAPH_classes_give_SAME_ENTIRE_native_class_WORD
    (subtypeListing innerVertices frame.snd.fst.val) frame.snd.snd.val (fun i=>family (Sum.inr i))
    (fun i=>(letters ((electionRMTGammaClosingFirstRoster frame.snd).forward (Sum.inr i))).val) cellClasses
  rw [election_ring_cyclic_ENTIRE_actual_FRAME_open_allocation_letter_WORD_IS_same_complete_cyclic_OPEN_word] at actual
  exact actual

/-- Actual complete physical FRAME, ALL Gamma graphs, all orders. The
independent oriented original graph classes DERIVE the COMPLETE final native
word gate; the source allocation order and closing pole reversal are joined
above, with no assumed accepted child/prefix or assembled-parent gate. -/
theorem election_ring_cyclic_ENTIRE_actual_original_FRAME_oriented_Gamma_GRAPH_WORD_DERIVES_COMPLETE_native_GATE
    {V : Type} (vertices : FiniteListing V) (frame : ElectionRMTIndependentPhysicalGammaFrame V)
    (family : ElectionRMTCyclicGammaGraphFamily frame.snd)
    (letters : Fin ((electionSPSeriesAllocationFlat frame.snd.snd.val).fst+2)→ElectionRMTCyclicPrimitiveResidual)
    (classes : ∀ cell,ElectionOriginalElevenGraphResidual
      (electionRMTCyclicWordCellFactor (electionRMTPhysicalFrameWordOwner frame)
        ((electionRMTPhysicalFrameWordGammaGraphLabels frame).forward family) cell).val (letters cell).val)
    (law : ElectionRMTCyclicOrientedHardCoreLaw letters) :
    ElectionRMTCompleteWordGammaNativeAccepted (electionRMTCompleteWordGammaFamilyFiniteNative vertices (electionRMTPhysicalFrameWordOwner frame)
      ((electionRMTPhysicalFrameWordGammaGraphLabels frame).forward family)) := by
  let innerVertices:=ordinaryTwoMarkListing vertices frame.fst.val.fst frame.fst.val.snd
  let leftVertices:=subtypeListing innerVertices frame.snd.fst.val
  let rightVertices:=electionRMTCyclicGammaCellListing innerVertices frame.snd (Sum.inl ())
  let factors : ElectionSPSeriesAllocationFactors frame.snd.snd.val:=fun i=>family (Sum.inr i)
  let spine:=electionSPSeriesAllocationBuild frame.snd.snd.val factors
  have actualOpen:=election_ring_cyclic_ENTIRE_original_FRAME_WORD_class_coordinates_DERIVE_SAME_actual_OPEN_spine_word vertices frame family letters classes
  have actualClosing:=(election_ring_cyclic_ENTIRE_actual_FRAME_WORD_gauged_GRAPH_residuals_are_the_SAME_original_predicates
    vertices frame family (Sum.inl ()) _).mp (classes _)
  change ElectionOriginalElevenGraphResidual
    (transportedRelation (electionSPPoleSwapLabels _) (family (Sum.inl ())).val) (letters ⟨0,by omega⟩).val at actualClosing
  have accepted:=election_ring_cyclic_ENTIRE_oriented_actual_open_WORD_and_gauged_closing_GRAPH_DERIVE_FULL_original_RAW_native_gate
    leftVertices rightVertices (election_ring_cyclic_ENTIRE_actual_FRAME_positive_flat_open_joint_count frame)
    spine (family (Sum.inl ())).val (family (Sum.inl ())).property.2.1 letters actualOpen actualClosing law
  let output:=electionOriginalExecutableGlueState false (electionSPSeriesSpineNative spine)
    (electionOriginalBlockFiniteCode (family (Sum.inl ())).val (Sum.inl 0) (Sum.inl 1))
  refine ⟨output,?_,accepted⟩
  rw [election_rmt_word_coordinates_ENTIRE_GRAPH_family_COMPLETE_native_WORD]
  have ordered:=election_sp_spine_ENTIRE_actual_ordered_factor_word spine
  rw [election_sp_allocation_ENTIRE_actual_ALL_factor_native_word] at ordered
  change electionSPNativeSeriesWord ((electionSPSeriesAllocationIndexWord frame.snd.snd.val).map
    (fun i=>electionOriginalBlockFiniteCode (family (Sum.inr i)).val (Sum.inl 0) (Sum.inl 1)))=some (electionSPSeriesSpineNative spine) at ordered
  change (electionSPNativeSeriesWord ((electionSPSeriesAllocationIndexWord frame.snd.snd.val).map
    (fun i=>electionOriginalBlockFiniteCode (family (Sum.inr i)).val (Sum.inl 0) (Sum.inl 1)))).map
      (fun state=>electionOriginalExecutableGlueState false state
        (electionOriginalBlockFiniteCode (family (Sum.inl ())).val (Sum.inl 0) (Sum.inl 1)))=some output
  rw [ordered]
  rfl

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Arbitrary independent ORIGINAL boundary word/owners/Gamma graphs.
Surjectivity is the proved original physical-frame bijection, so the actual
complete native gate is derived for EVERY source word, not merely for words
already assumed to arise from an accepted graph or a chosen grammar. -/
theorem election_ring_cyclic_ENTIRE_original_independent_WORD_oriented_Gamma_GRAPH_classes_DERIVE_COMPLETE_native_GATE
    {V : Type} {n : Nat} (vertices : FiniteListing V) (positive : 0<n)
    (word : ElectionRMTCompleteBoundaryWordOwner V n) (family : ElectionRMTCompleteWordGammaGraphFamily word)
    (letters : Fin (n+2)→ElectionRMTCyclicPrimitiveResidual)
    (classes : ∀ cell,ElectionOriginalElevenGraphResidual (electionRMTCyclicWordCellFactor word family cell).val (letters cell).val)
    (law : ElectionRMTCyclicOrientedHardCoreLaw letters) :
    ElectionRMTCompleteWordGammaNativeAccepted (electionRMTCompleteWordGammaFamilyFiniteNative vertices word family) := by
  let P:=fun data : Sigma (fun k : {k : Nat // 0<k}=>ElectionRMTCompleteBoundaryWordOwner V k.val)=>
    ∀ (family : ElectionRMTCompleteWordGammaGraphFamily data.snd) (letters : Fin (data.fst.val+2)→ElectionRMTCyclicPrimitiveResidual),
      (∀ cell,ElectionOriginalElevenGraphResidual (electionRMTCyclicWordCellFactor data.snd family cell).val (letters cell).val)→
      ElectionRMTCyclicOrientedHardCoreLaw letters→
      ElectionRMTCompleteWordGammaNativeAccepted (electionRMTCompleteWordGammaFamilyFiniteNative vertices data.snd family)
  let labels:=electionRMTIndependentPhysicalBoundaryWordOwnerLabels V
  have everyFrame : ∀ frame,P (labels.forward frame):=by
    intro frame family letters classes law
    let source:=(electionRMTPhysicalFrameWordGammaGraphLabels frame).backward family
    have same : (electionRMTPhysicalFrameWordGammaGraphLabels frame).forward source=family:=
      (electionRMTPhysicalFrameWordGammaGraphLabels frame).right_inverse family
    have originalClasses : ∀ cell,ElectionOriginalElevenGraphResidual
        (electionRMTCyclicWordCellFactor (electionRMTPhysicalFrameWordOwner frame)
          ((electionRMTPhysicalFrameWordGammaGraphLabels frame).forward source) cell).val (letters cell).val:=by
      rw [same]
      exact classes
    have actual:=election_ring_cyclic_ENTIRE_actual_original_FRAME_oriented_Gamma_GRAPH_WORD_DERIVES_COMPLETE_native_GATE
      vertices frame source letters originalClasses law
    rw [same] at actual
    exact actual
  let data : Sigma (fun k : {k : Nat // 0<k}=>ElectionRMTCompleteBoundaryWordOwner V k.val):=⟨⟨n,positive⟩,word⟩
  have original : P data:=Eq.mp (congrArg P (labels.right_inverse data)) (everyFrame (labels.backward data))
  exact original family letters classes law

theorem election_ring_cyclic_ENTIRE_COMPLETE_original_native_gate_IFF_independent_oriented_Gamma_GRAPH_classes
    {V : Type} {n : Nat} (vertices : FiniteListing V) (positive : 0<n)
    (word : ElectionRMTCompleteBoundaryWordOwner V n) (family : ElectionRMTCompleteWordGammaGraphFamily word) :
    ElectionRMTCompleteWordGammaNativeAccepted (electionRMTCompleteWordGammaFamilyFiniteNative vertices word family)↔
      ∃ letters : Fin (n+2)→ElectionRMTCyclicPrimitiveResidual,ElectionRMTCyclicOrientedHardCoreLaw letters ∧
        ∀ cell,ElectionOriginalElevenGraphResidual (electionRMTCyclicWordCellFactor word family cell).val (letters cell).val := by
  constructor
  · intro accepted
    let actual : ElectionRMTCompleteWordGammaAcceptedFamily vertices word:=⟨family,accepted⟩
    exact ⟨electionRMTCyclicAcceptedGammaLetters vertices positive word actual,
      election_ring_orientation_ENTIRE_original_COMPLETE_native_gate_DERIVES_oriented_hard_core_WORD vertices positive word actual,
      fun cell=>(election_ring_pair_ENTIRE_actual_cyclic_letters_HAVE_original_GRAPH_and_FULL_native_meanings vertices positive word actual cell).1⟩
  · rintro ⟨letters,law,classes⟩
    exact election_ring_cyclic_ENTIRE_original_independent_WORD_oriented_Gamma_GRAPH_classes_DERIVE_COMPLETE_native_GATE
      vertices positive word family letters classes law

/-- ORIGINAL whole graph properness is EXACTLY the independent oriented
hard-core GRAPH language, at EVERY order and on the SAME original stocks.
All Gamma classes/adjacency/orientation are derived in the forward direction;
all actual raw HU/support/native clauses are derived in the reverse. -/
theorem election_ring_cyclic_ENTIRE_original_WHOLE_GRAPH_proper_IFF_independent_oriented_Gamma_GRAPH_classes
    {V : Type} {n : Nat} (vertices : FiniteListing V) (positive : 0<n)
    (word : ElectionRMTCompleteBoundaryWordOwner V n) (family : ElectionRMTCompleteWordGammaGraphFamily word) :
    ElectionOriginalProperBlockCondition (electionRMTCompleteWordGammaGraphEvaluate word family)↔
      ∃ letters : Fin (n+2)→ElectionRMTCyclicPrimitiveResidual,ElectionRMTCyclicOrientedHardCoreLaw letters ∧
        ∀ cell,ElectionOriginalElevenGraphResidual (electionRMTCyclicWordCellFactor word family cell).val (letters cell).val := by
  constructor
  · intro proper
    have primitive:=election_ring_pair_ENTIRE_original_WHOLE_ring_DERIVES_EVERY_gauged_Gamma_unique_primitive_graph_class vertices positive word family proper
    let letters : Fin (n+2)→ElectionRMTCyclicPrimitiveResidual:=fun cell=>⟨Classical.choose (primitive cell),(Classical.choose_spec (primitive cell)).1⟩
    have classes : ∀ cell,ElectionOriginalElevenGraphResidual (electionRMTCyclicWordCellFactor word family cell).val (letters cell).val:=
      fun cell=>(Classical.choose_spec (primitive cell)).2.1
    have ten : ElectionRMTCyclicPrimitiveTenLaw letters:=fun cell=>
      election_ring_pair_ENTIRE_original_WHOLE_ring_DERIVES_EVERY_actual_adjacent_pair_IN_exact_TEN vertices positive word family proper cell
        _ _ (classes cell) (classes (electionRMTCyclicWordNext cell))
    have noMixed : ∀ first last,¬((letters first).val=.c ∧ (letters last).val=.d):=by
      intro first last both
      have firstClass:=classes first
      have lastClass:=classes last
      rw [both.1] at firstClass
      rw [both.2] at lastClass
      exact election_ring_orientation_ENTIRE_original_WHOLE_STRONG_FORBIDS_actual_C_and_D_cells
        vertices word family proper.1.2.1 first last firstClass lastClass
    exact ⟨letters,(election_ring_orientation_ENTIRE_cyclic_TEN_and_NO_mixed_C_D_IFF_oriented_hard_core_WORD letters).mpr ⟨ten,noMixed⟩,classes⟩
  · rintro ⟨letters,law,classes⟩
    have accepted:=election_ring_cyclic_ENTIRE_original_independent_WORD_oriented_Gamma_GRAPH_classes_DERIVE_COMPLETE_native_GATE
      vertices positive word family letters classes law
    exact election_ring_factor_ENTIRE_actual_COMPLETE_native_WORD_gate_DERIVES_original_WHOLE_graph_proper vertices positive word ⟨family,accepted⟩

theorem election_ring_cyclic_ENTIRE_COMPLETE_original_native_gate_IFF_SAME_original_WHOLE_GRAPH_proper
    {V : Type} {n : Nat} (vertices : FiniteListing V) (positive : 0<n)
    (word : ElectionRMTCompleteBoundaryWordOwner V n) (family : ElectionRMTCompleteWordGammaGraphFamily word) :
    ElectionRMTCompleteWordGammaNativeAccepted (electionRMTCompleteWordGammaFamilyFiniteNative vertices word family)↔
      ElectionOriginalProperBlockCondition (electionRMTCompleteWordGammaGraphEvaluate word family) :=
  (election_ring_cyclic_ENTIRE_COMPLETE_original_native_gate_IFF_independent_oriented_Gamma_GRAPH_classes vertices positive word family).trans
    (election_ring_cyclic_ENTIRE_original_WHOLE_GRAPH_proper_IFF_independent_oriented_Gamma_GRAPH_classes vertices positive word family).symm

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

def electionRMTCyclicWordLocalGaugedFactor {V : Type} {n : Nat} (word : ElectionRMTCompleteBoundaryWordOwner V n)
    (cell : Fin (n+2)) (factor : ElectionSPTerminalIrreducibleFactor (ElectionRMTCompleteWordOwnerCell word cell)) :
    ElectionSPTerminalIrreducibleFactor (ElectionRMTCompleteWordOwnerCell word cell) :=
  if cell.val=0 then electionSPSeriesFactorPoleSwap factor else factor

/-- Independent original GRAPH cell: no whole native/parent acceptance
predicate occurs here. Closing ZERO retains its actual local pole gauge. -/
abbrev ElectionRMTIndependentOrientedGammaGraphCell {V : Type} {n : Nat} (word : ElectionRMTCompleteBoundaryWordOwner V n)
    (letters : ElectionRMTCyclicOrientedHardCoreWord n) (cell : Fin (n+2)) :=
  {factor : ElectionSPTerminalIrreducibleFactor (ElectionRMTCompleteWordOwnerCell word cell) //
    ElectionOriginalElevenGraphResidual (electionRMTCyclicWordLocalGaugedFactor word cell factor).val (letters.val cell).val}

abbrev ElectionRMTIndependentOrientedGammaGraphData {V : Type} {n : Nat} (word : ElectionRMTCompleteBoundaryWordOwner V n) :=
  Sigma (fun letters : ElectionRMTCyclicOrientedHardCoreWord n=>
    (cell : Fin (n+2))→ElectionRMTIndependentOrientedGammaGraphCell word letters cell)

/-- BOTH entire original accepted Gamma-family/independent oriented-word
GRAPH-cell maps. The final native gate has been REMOVED from the target
fibers by the proved original whole-graph converse, not retained as a filter. -/
noncomputable def electionRMTOriginalAcceptedIndependentOrientedGammaGraphLabels
    {V : Type} {n : Nat} (vertices : FiniteListing V) (positive : 0<n) (word : ElectionRMTCompleteBoundaryWordOwner V n) :
    LabelIso (ElectionRMTCompleteWordGammaAcceptedFamily vertices word) (ElectionRMTIndependentOrientedGammaGraphData word) where
  forward family:=⟨electionRMTCyclicAcceptedGammaOrientedHardCoreWord vertices positive word family,
    fun cell=>⟨family.val cell,
      (election_ring_pair_ENTIRE_actual_cyclic_letters_HAVE_original_GRAPH_and_FULL_native_meanings vertices positive word family cell).1⟩⟩
  backward data:=⟨fun cell=>(data.snd cell).val,
    election_ring_cyclic_ENTIRE_original_independent_WORD_oriented_Gamma_GRAPH_classes_DERIVE_COMPLETE_native_GATE
      vertices positive word (fun cell=>(data.snd cell).val) data.fst.val (fun cell=>(data.snd cell).property) data.fst.property⟩
  left_inverse family:=by apply Subtype.ext;funext cell;rfl
  right_inverse data:=by
    rcases data with ⟨letters,factors⟩
    let family : ElectionRMTCompleteWordGammaAcceptedFamily vertices word:=
      ⟨fun cell=>(factors cell).val,
        election_ring_cyclic_ENTIRE_original_independent_WORD_oriented_Gamma_GRAPH_classes_DERIVE_COMPLETE_native_GATE
          vertices positive word (fun cell=>(factors cell).val) letters.val (fun cell=>(factors cell).property) letters.property⟩
    have same : electionRMTCyclicAcceptedGammaOrientedHardCoreWord vertices positive word family=letters:=by
      apply Subtype.ext
      funext cell
      apply Subtype.ext
      exact election_eleven_residual_ENTIRE_independent_original_GRAPH_classes_DISJOINT
        (electionRMTCompleteWordOwnerCellListing vertices word cell) (electionRMTCyclicWordCellFactor word family.val cell).val _ _
        (election_ring_pair_ENTIRE_actual_cyclic_letters_HAVE_original_GRAPH_and_FULL_native_meanings vertices positive word family cell).1 (factors cell).property
    have transport : ∀ (first second : ElectionRMTCyclicOrientedHardCoreWord n) (equal : first=second)
        (left : (cell : Fin (n+2))→ElectionRMTIndependentOrientedGammaGraphCell word first cell)
        (right : (cell : Fin (n+2))→ElectionRMTIndependentOrientedGammaGraphCell word second cell),
        (∀ cell,(left cell).val=(right cell).val)→HEq left right := by
      intro first second equal left right values
      cases equal
      apply heq_of_eq
      funext cell
      exact Subtype.ext (values cell)
    apply Sigma.ext same
    exact transport _ _ same _ _ (fun _=>rfl)

noncomputable def electionRMTOriginalPhysicalSourceIndependentOrientedGammaGraphLabels {V : Type} (vertices : FiniteListing V) :
    LabelIso (ElectionRMTPhysicalCyclicSource vertices)
      (Sigma (fun data : Sigma (fun n : {n : Nat // 0<n}=>ElectionRMTCompleteBoundaryWordOwner V n.val)=>
        ElectionRMTIndependentOrientedGammaGraphData data.snd)) :=
  (electionRMTPhysicalSourceCompleteWordGammaGraphLabels vertices).trans
    (fiberwiseLabelIso (fun data=>electionRMTOriginalAcceptedIndependentOrientedGammaGraphLabels vertices data.fst.property data.snd))

theorem election_ring_cyclic_ENTIRE_original_SOURCE_independent_oriented_GRAPH_cells_FORWARD_preserves_WHOLE_physical_GRAPH
    {V : Type} (vertices : FiniteListing V) (source : ElectionRMTPhysicalCyclicSource vertices) :
    let data:=(electionRMTOriginalPhysicalSourceIndependentOrientedGammaGraphLabels vertices).forward source
    electionRMTCompleteWordGammaGraphEvaluate data.fst.snd (fun cell=>(data.snd.snd cell).val)=electionRMTPhysicalCyclicSourceGraph vertices source :=
  election_rmt_word_coordinates_ENTIRE_original_SOURCE_FORWARD_WHOLE_physical_graph vertices source

theorem election_ring_cyclic_ENTIRE_original_SOURCE_independent_oriented_GRAPH_cells_BACKWARD_preserves_WHOLE_physical_GRAPH
    {V : Type} (vertices : FiniteListing V)
    (data : Sigma (fun word : Sigma (fun n : {n : Nat // 0<n}=>ElectionRMTCompleteBoundaryWordOwner V n.val)=>
      ElectionRMTIndependentOrientedGammaGraphData word.snd)) :
    electionRMTCompleteWordGammaGraphEvaluate data.fst.snd (fun cell=>(data.snd.snd cell).val)=
      electionRMTPhysicalCyclicSourceGraph vertices ((electionRMTOriginalPhysicalSourceIndependentOrientedGammaGraphLabels vertices).backward data) :=
  election_rmt_word_coordinates_ENTIRE_original_SOURCE_BACKWARD_WHOLE_physical_graph vertices
    ⟨data.fst,(electionRMTOriginalAcceptedIndependentOrientedGammaGraphLabels vertices data.fst.fst.property data.fst.snd).backward data.snd⟩

theorem election_ring_cyclic_ENTIRE_original_SOURCE_independent_oriented_GRAPH_cells_FORWARD_preserves_FULL_native_WORD
    {V : Type} (vertices : FiniteListing V) (source : ElectionRMTPhysicalCyclicSource vertices) :
    let data:=(electionRMTOriginalPhysicalSourceIndependentOrientedGammaGraphLabels vertices).forward source
    electionRMTCompleteWordGammaNativeWordResult (electionRMTCompleteWordGammaFamilyFiniteNative vertices data.fst.snd (fun cell=>(data.snd.snd cell).val))=
      some (electionRMTCompleteCyclicPortNative (ordinaryTwoMarkListing vertices source.fst.val.fst source.fst.val.snd) source.snd.val) :=
  election_rmt_word_coordinates_ENTIRE_original_SOURCE_FORWARD_FULL_native vertices source

theorem election_ring_cyclic_ENTIRE_original_SOURCE_independent_oriented_GRAPH_cells_BACKWARD_preserves_FULL_native_WORD
    {V : Type} (vertices : FiniteListing V)
    (data : Sigma (fun word : Sigma (fun n : {n : Nat // 0<n}=>ElectionRMTCompleteBoundaryWordOwner V n.val)=>
      ElectionRMTIndependentOrientedGammaGraphData word.snd)) :
    let source:=(electionRMTOriginalPhysicalSourceIndependentOrientedGammaGraphLabels vertices).backward data
    electionRMTCompleteWordGammaNativeWordResult (electionRMTCompleteWordGammaFamilyFiniteNative vertices data.fst.snd (fun cell=>(data.snd.snd cell).val))=
      some (electionRMTCompleteCyclicPortNative (ordinaryTwoMarkListing vertices source.fst.val.fst source.fst.val.snd) source.snd.val) :=
  election_rmt_word_coordinates_ENTIRE_original_SOURCE_BACKWARD_FULL_native vertices
    ⟨data.fst,(electionRMTOriginalAcceptedIndependentOrientedGammaGraphLabels vertices data.fst.fst.property data.fst.snd).backward data.snd⟩

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionRMTIndependentOrientedGammaGraphCellListing
    {V : Type} {n : Nat} (vertices : FiniteListing V) (word : ElectionRMTCompleteBoundaryWordOwner V n)
    (letters : ElectionRMTCyclicOrientedHardCoreWord n) (cell : Fin (n+2)) :
    FiniteListing (ElectionRMTIndependentOrientedGammaGraphCell word letters cell) :=
  subtypeListing (electionSPSeriesIrreducibleFactorListing (electionRMTCompleteWordOwnerCellListing vertices word cell))
    (fun factor=>ElectionOriginalElevenGraphResidual (electionRMTCyclicWordLocalGaugedFactor word cell factor).val (letters.val cell).val)

noncomputable def electionRMTIndependentOrientedGammaGraphDataListing
    {V : Type} {n : Nat} (vertices : FiniteListing V) (word : ElectionRMTCompleteBoundaryWordOwner V n) :
    FiniteListing (ElectionRMTIndependentOrientedGammaGraphData word) :=
  sigmaListing (electionRMTCyclicOrientedHardCoreWordListing n) (fun letters=>
    generalPiListing (finListing (n+2)) (electionRMTIndependentOrientedGammaGraphCellListing vertices word letters))

/-- The COMPLETE original native graph count is an all-order sum of
independent original GRAPH-cell products. There is no parent native gate
in the target cells or in their product, including the actual closing cell. -/
theorem election_ring_cyclic_ENTIRE_original_COMPLETE_native_GRAPH_count_IS_independent_oriented_WORD_GRAPH_CELL_product
    {V : Type} {n : Nat} (vertices : FiniteListing V) (positive : 0<n) (word : ElectionRMTCompleteBoundaryWordOwner V n) :
    finiteCardinality ⟨electionRMTActualCompleteNativeWordGammaFamilyListing vertices word⟩=
      ((electionRMTCyclicOrientedHardCoreWordListing n).elements.map (fun letters=>
        ((finListing (n+2)).elements.map (fun cell=>
          finiteCardinality ⟨electionRMTIndependentOrientedGammaGraphCellListing vertices word letters cell⟩)).prod)).sum := by
  let target:=electionRMTIndependentOrientedGammaGraphDataListing vertices word
  let labels:=electionRMTOriginalAcceptedIndependentOrientedGammaGraphLabels vertices positive word
  refine (cardinality_bijection _ ⟨target⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse).trans ?_
  rw [cardinality_sigma (electionRMTCyclicOrientedHardCoreWordListing n) (fun letters=>
    ⟨generalPiListing (finListing (n+2)) (electionRMTIndependentOrientedGammaGraphCellListing vertices word letters)⟩)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro letters _
  exact cardinality_pi_general (finListing (n+2))
    (fun cell=>⟨electionRMTIndependentOrientedGammaGraphCellListing vertices word letters cell⟩) _

noncomputable def electionRMTOriginalWholeProperWordGammaGraphListing
    {V : Type} {n : Nat} (vertices : FiniteListing V) (word : ElectionRMTCompleteBoundaryWordOwner V n) :
    FiniteListing {family : ElectionRMTCompleteWordGammaGraphFamily word //
      ElectionOriginalProperBlockCondition (electionRMTCompleteWordGammaGraphEvaluate word family)} :=
  subtypeListing (generalPiListing (finListing (n+2)) (fun cell=>
    electionSPSeriesIrreducibleFactorListing (electionRMTCompleteWordOwnerCellListing vertices word cell)))
    (fun family=>ElectionOriginalProperBlockCondition (electionRMTCompleteWordGammaGraphEvaluate word family))

/-- Exact SAME original whole-proper GRAPH population, with both independent
oriented GRAPH-cell inverse maps and no acceptance filter on the target. -/
noncomputable def electionRMTOriginalWholeProperIndependentOrientedGammaGraphLabels
    {V : Type} {n : Nat} (vertices : FiniteListing V) (positive : 0<n) (word : ElectionRMTCompleteBoundaryWordOwner V n) :
    LabelIso {family : ElectionRMTCompleteWordGammaGraphFamily word //
      ElectionOriginalProperBlockCondition (electionRMTCompleteWordGammaGraphEvaluate word family)}
      (ElectionRMTIndependentOrientedGammaGraphData word) :=
  (markedSubtypeLabels (LabelIso.identity (ElectionRMTCompleteWordGammaGraphFamily word))
    (fun family=>ElectionOriginalProperBlockCondition (electionRMTCompleteWordGammaGraphEvaluate word family))
    (fun family=>ElectionRMTCompleteWordGammaNativeAccepted (electionRMTCompleteWordGammaFamilyFiniteNative vertices word family))
    (fun family=>election_ring_cyclic_ENTIRE_COMPLETE_original_native_gate_IFF_SAME_original_WHOLE_GRAPH_proper vertices positive word family)).trans
      (electionRMTOriginalAcceptedIndependentOrientedGammaGraphLabels vertices positive word)

/-- ALL orders and every actual private stock: the original WHOLE proper
graph count itself, not a grammar-defined substitute, is the independent
oriented hard-core word sum of literal original graph class cell products. -/
theorem election_ring_cyclic_ENTIRE_original_WHOLE_proper_GRAPH_count_IS_independent_oriented_WORD_GRAPH_CELL_product
    {V : Type} {n : Nat} (vertices : FiniteListing V) (positive : 0<n) (word : ElectionRMTCompleteBoundaryWordOwner V n) :
    finiteCardinality ⟨electionRMTOriginalWholeProperWordGammaGraphListing vertices word⟩=
      ((electionRMTCyclicOrientedHardCoreWordListing n).elements.map (fun letters=>
        ((finListing (n+2)).elements.map (fun cell=>
          finiteCardinality ⟨electionRMTIndependentOrientedGammaGraphCellListing vertices word letters cell⟩)).prod)).sum := by
  let target:=electionRMTIndependentOrientedGammaGraphDataListing vertices word
  let labels:=electionRMTOriginalWholeProperIndependentOrientedGammaGraphLabels vertices positive word
  refine (cardinality_bijection _ ⟨target⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse).trans ?_
  rw [cardinality_sigma (electionRMTCyclicOrientedHardCoreWordListing n) (fun letters=>
    ⟨generalPiListing (finListing (n+2)) (electionRMTIndependentOrientedGammaGraphCellListing vertices word letters)⟩)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro letters _
  exact cardinality_pi_general (finListing (n+2))
    (fun cell=>⟨electionRMTIndependentOrientedGammaGraphCellListing vertices word letters cell⟩) _

/-- An arbitrary extra source/phase condition remains literally on the
complete independent product. No unproved independence of that condition
is used to factor it into cell weights. -/
theorem election_ring_cyclic_ENTIRE_original_COMPLETE_native_GRAPH_count_EVERY_source_predicate_on_independent_GRAPH_products
    {V : Type} {n : Nat} (vertices : FiniteListing V) (positive : 0<n) (word : ElectionRMTCompleteBoundaryWordOwner V n)
    (P : ElectionRMTCompleteWordGammaAcceptedFamily vertices word→Prop) :
    finiteCardinality ⟨subtypeListing (electionRMTActualCompleteNativeWordGammaFamilyListing vertices word) P⟩=
      ((electionRMTCyclicOrientedHardCoreWordListing n).elements.map (fun letters=>
        finiteCardinality ⟨subtypeListing
          (generalPiListing (finListing (n+2)) (electionRMTIndependentOrientedGammaGraphCellListing vertices word letters))
          (fun factors=>P ((electionRMTOriginalAcceptedIndependentOrientedGammaGraphLabels vertices positive word).backward ⟨letters,factors⟩))⟩)).sum := by
  let labels:=electionRMTOriginalAcceptedIndependentOrientedGammaGraphLabels vertices positive word
  let fibers:=fun letters : ElectionRMTCyclicOrientedHardCoreWord n=>subtypeListing
    (generalPiListing (finListing (n+2)) (electionRMTIndependentOrientedGammaGraphCellListing vertices word letters))
    (fun factors=>P (labels.backward ⟨letters,factors⟩))
  let target:=sigmaListing (electionRMTCyclicOrientedHardCoreWordListing n) fibers
  let maps := (restrictedLabelIso labels P (fun data=>P (labels.backward data)) (fun family=>by
    rw [labels.left_inverse])).trans (electionSPSigmaPredicateLabels (fun data=>P (labels.backward data)))
  exact (cardinality_bijection _ ⟨target⟩ maps.forward maps.backward maps.left_inverse maps.right_inverse).trans
    (cardinality_sigma (electionRMTCyclicOrientedHardCoreWordListing n) (fun letters=>⟨fibers letters⟩) ⟨target⟩)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal

/-- Preserve the previous auxiliary audit name after module-local proof sharing changes. -/
theorem election_ring_cyclic_ENTIRE_occupied_closing_FORCES_BOTH_actual_open_endpoints_empty._proof_1_3
    {n : Nat} (positive : 0<n) (impossible : n+1+1<n+2) : False :=
  election_ring_cyclic_ENTIRE_occupied_closing_FORCES_BOTH_actual_open_endpoints_empty._proof_1_2 positive impossible

/-- Preserve the previous auxiliary audit name after module-local proof sharing changes. -/
theorem election_ring_cyclic_ENTIRE_original_cyclic_oriented_law_DERIVES_actual_ordered_OPEN_word_chain._proof_1_5
    {n : Nat} (a b : Fin (n+1)) (next : b.val=a.val+1) (impossible : ¬a.val+1+1=b.val+1) : False :=
  election_ring_cyclic_ENTIRE_original_cyclic_oriented_law_DERIVES_actual_ordered_OPEN_word_chain._proof_1_4 a b next impossible

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Closing gauges at both actual ends conjugate the local pole action
to its original global sign; the entire private-stock transport is retained. -/
theorem election_ring_phase_ENTIRE_two_closing_gauges_CONJUGATE_actual_GRAPH_factor_action
    {U W : Type} (sign first last : Bool) (labels : LabelIso U W)
    (factor : ElectionSPTerminalIrreducibleFactor U) :
    (if last then electionSPSeriesFactorPoleSwap
      (electionRMTFactorAction (Bool.xor sign (Bool.xor first last)) labels factor)
      else electionRMTFactorAction (Bool.xor sign (Bool.xor first last)) labels factor)=
      electionRMTFactorAction sign labels (if first then electionSPSeriesFactorPoleSwap factor else factor) := by
  cases sign <;> cases first <;> cases last <;>
    simp [electionRMTFactorAction,
      election_ring_cyclic_ENTIRE_actual_factor_pole_swap_COMMUTES_with_SAME_private_stock_relabel,
      election_sp_reversal_section_ENTIRE_pole_swap_twice]

/-- EVERY actual Gamma covariance of the original signed frame becomes
the SAME global phase sign after the literal source/target closing gauges. -/
theorem election_ring_phase_ENTIRE_original_FRAME_Gamma_covariance_DERIVES_normalized_GRAPH_action
    {V : Type} (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (family : ElectionRMTIndependentSignedPhysicalGammaSection permutation phase frame)
    (slot : ElectionRMTCyclicGammaSlot frame.val.snd) :
    let matching:=electionRMTSignedGammaReturnMatching permutation phase frame
    electionRMTCyclicFrameGaugedFactor frame.val family.val (matching.slots.forward slot)=
      electionRMTFactorAction phase.snd (matching.privateLabels slot)
        (electionRMTCyclicFrameGaugedFactor frame.val family.val slot) := by
  let matching:=electionRMTSignedGammaReturnMatching permutation phase frame
  have step : electionRMTFactorAction (matching.exchange slot) (matching.privateLabels slot) (family.val slot)=
      family.val (matching.slots.forward slot) :=
    Subtype.ext ((election_rmt_action_ENTIRE_factor_actual_graph _ _ _).trans (family.property.2 slot))
  have gauge:=election_rmt_word_action_ENTIRE_original_FIXED_FRAME_closing_gauge permutation phase frame slot
  change matching.exchange slot=Bool.xor phase.snd
    (Bool.xor (decide (((electionRMTGammaClosingFirstRoster frame.val.snd).forward slot).val=0))
      (decide (((electionRMTGammaClosingFirstRoster frame.val.snd).forward (matching.slots.forward slot)).val=0))) at gauge
  have normalized:=election_ring_phase_ENTIRE_two_closing_gauges_CONJUGATE_actual_GRAPH_factor_action phase.snd
    (decide (((electionRMTGammaClosingFirstRoster frame.val.snd).forward slot).val=0))
    (decide (((electionRMTGammaClosingFirstRoster frame.val.snd).forward (matching.slots.forward slot)).val=0))
    (matching.privateLabels slot) (family.val slot)
  rw [←gauge,step] at normalized
  simpa only [electionRMTCyclicFrameGaugedFactor,decide_eq_true_eq] using normalized

/-- Literal reflected physical action exchanges the original C and D
GRAPH predicates, on arbitrary independent private stocks and labels. -/
theorem election_ring_phase_ENTIRE_actual_reflected_GRAPH_factor_action_EXCHANGES_original_C_D
    {U W : Type} (source : FiniteListing U) (target : FiniteListing W) (labels : LabelIso U W)
    (factor : ElectionSPTerminalIrreducibleFactor U) :
    (ElectionOriginalElevenGraphResidual factor.val .c→
      ElectionOriginalElevenGraphResidual (electionRMTFactorAction true labels factor).val .d) ∧
    (ElectionOriginalElevenGraphResidual factor.val .d→
      ElectionOriginalElevenGraphResidual (electionRMTFactorAction true labels factor).val .c) := by
  constructor
  · intro member
    have swapped:=election_ring_cyclic_ENTIRE_original_C_actual_pole_exchange_IS_same_original_D_GRAPH source factor.val member
    exact (election_head_local_body_ENTIRE_ALL_original_GRAPH_residuals_preserved_by_actual_stock_transport
      source target labels (electionSPSeriesFactorPoleSwap factor).val .d).mpr swapped
  · intro member
    have swapped:=election_ring_raw_join_ENTIRE_original_D_actual_pole_exchange_IS_same_original_C_GRAPH source factor.val member
    exact (election_head_local_body_ENTIRE_ALL_original_GRAPH_residuals_preserved_by_actual_stock_transport
      source target labels (electionSPSeriesFactorPoleSwap factor).val .c).mpr swapped

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- EVERY original reflected signed-frame section is empty. Its whole
properness, independent Gamma stocks and actual covariance are retained;
the empty C/D cell and common orientation are DERIVED from its full gate. -/
theorem election_ring_reflection_ENTIRE_original_signed_FRAME_GRAPH_section_IS_EMPTY
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,true))
    (family : ElectionRMTIndependentSignedPhysicalGammaSection permutation (power,true) frame) : False := by
  let matching:=electionRMTSignedGammaReturnMatching permutation (power,true) frame
  let roster:=electionRMTGammaClosingFirstRoster frame.val.snd
  let word:=electionRMTPhysicalFrameWordOwner frame.val
  have positive:=election_ring_cyclic_ENTIRE_actual_FRAME_positive_flat_open_joint_count frame.val
  let actual : ElectionRMTCompleteWordGammaAcceptedFamily vertices word:=
    (electionRMTPhysicalFrameAcceptedWordGammaGraphLabels vertices frame.val).forward ⟨family.val,family.property.1⟩
  let letters:=electionRMTCyclicAcceptedGammaLetters vertices positive word actual
  have law:=election_ring_orientation_ENTIRE_original_COMPLETE_native_gate_DERIVES_oriented_hard_core_WORD
    vertices positive word actual
  have conditions:=(election_ring_orientation_ENTIRE_cyclic_TEN_and_NO_mixed_C_D_IFF_oriented_hard_core_WORD letters).mp law
  have classes (slot : ElectionRMTCyclicGammaSlot frame.val.snd) :
      ElectionOriginalElevenGraphResidual (electionRMTCyclicFrameGaugedFactor frame.val family.val slot).val
        (letters (roster.forward slot)).val :=
    (election_ring_cyclic_ENTIRE_actual_FRAME_WORD_gauged_GRAPH_residuals_are_the_SAME_original_predicates
      vertices frame.val family.val slot _).mp
        (election_ring_pair_ENTIRE_actual_cyclic_letters_HAVE_original_GRAPH_and_FULL_native_meanings
          vertices positive word actual (roster.forward slot)).1
  obtain ⟨cell,empty⟩:=
    (election_ring_pair_ENTIRE_cyclic_TEN_WORD_has_NO_adjacent_occupied_cells_and_HAS_actual_empty_cell letters conditions.1).2
  let slot:=roster.backward cell
  let image:=matching.slots.forward slot
  have origin : (letters (roster.forward slot)).val∈[.c,.d] := by
    rw [roster.right_inverse]
    exact empty
  have step:=election_ring_phase_ENTIRE_original_FRAME_Gamma_covariance_DERIVES_normalized_GRAPH_action
    permutation (power,true) frame family slot
  change electionRMTCyclicFrameGaugedFactor frame.val family.val image=
    electionRMTFactorAction true (matching.privateLabels slot)
      (electionRMTCyclicFrameGaugedFactor frame.val family.val slot) at step
  let listings:=fun i=>electionRMTCyclicGammaCellListing
    (ordinaryTwoMarkListing vertices frame.val.fst.val.fst frame.val.fst.val.snd) frame.val.snd i
  have exchange:=election_ring_phase_ENTIRE_actual_reflected_GRAPH_factor_action_EXCHANGES_original_C_D
    (listings slot) (listings image) (matching.privateLabels slot)
      (electionRMTCyclicFrameGaugedFactor frame.val family.val slot)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at origin
  rcases origin with isC|isD
  · have sourceC:=classes slot
    rw [isC] at sourceC
    have targetD : ElectionOriginalElevenGraphResidual
        (electionRMTCyclicFrameGaugedFactor frame.val family.val image).val .d := by
      rw [step]
      exact exchange.1 sourceC
    have imageD : (letters (roster.forward image)).val=.d :=
      election_eleven_residual_ENTIRE_independent_original_GRAPH_classes_DISJOINT
        (listings image) (electionRMTCyclicFrameGaugedFactor frame.val family.val image).val _ _ (classes image) targetD
    exact conditions.2 (roster.forward slot) (roster.forward image) ⟨isC,imageD⟩
  · have sourceD:=classes slot
    rw [isD] at sourceD
    have targetC : ElectionOriginalElevenGraphResidual
        (electionRMTCyclicFrameGaugedFactor frame.val family.val image).val .c := by
      rw [step]
      exact exchange.2 sourceD
    have imageC : (letters (roster.forward image)).val=.c :=
      election_eleven_residual_ENTIRE_independent_original_GRAPH_classes_DISJOINT
        (listings image) (electionRMTCyclicFrameGaugedFactor frame.val family.val image).val _ _ (classes image) targetC
    exact conditions.2 (roster.forward image) (roster.forward slot) ⟨imageC,isD⟩

/-- The actual original WHOLE compensated fixed SOURCE has no reflected
element, at ANY degree and for ANY physical permutation. This uses its
original complete SOURCE/frame inverse, with no assumed language input. -/
theorem election_ring_reflection_ENTIRE_original_compensated_fixed_SOURCE_IS_EMPTY
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (source : ElectionRMTCompensatedFixedRSource vertices permutation degree (power,true)) : False := by
  let data:=(electionRMTIndependentSignedPhysicalGammaSourceSectionLabels vertices permutation degree (power,true)).forward source
  exact election_ring_reflection_ENTIRE_original_signed_FRAME_GRAPH_section_IS_EMPTY
    vertices permutation power data.fst data.snd

theorem election_ring_reflection_ENTIRE_original_signed_FRAME_GRAPH_count_IS_ZERO
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,true)) :
    finiteCardinality ⟨electionRMTIndependentSignedPhysicalGammaSectionListing vertices permutation (power,true) frame⟩=0 :=
  cardinality_empty _ (election_ring_reflection_ENTIRE_original_signed_FRAME_GRAPH_section_IS_EMPTY vertices permutation power frame)

theorem election_ring_reflection_ENTIRE_original_compensated_fixed_SOURCE_count_IS_ZERO
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (power : Fin degree) :
    finiteCardinality ⟨electionRMTCompensatedFixedRSourceListing vertices permutation degree (power,true)⟩=0 :=
  cardinality_empty _ (election_ring_reflection_ENTIRE_original_compensated_fixed_SOURCE_IS_EMPTY vertices permutation power)

/-- Every literal native/state/mask restriction on the SAME whole
reflected SOURCE also has count ZERO; no factor-only population replaces it. -/
theorem election_ring_reflection_ENTIRE_original_compensated_fixed_SOURCE_EVERY_native_or_source_predicate_count_IS_ZERO
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (P : ElectionRMTCompensatedFixedRSource vertices permutation degree (power,true)→Prop) :
    finiteCardinality ⟨subtypeListing (electionRMTCompensatedFixedRSourceListing vertices permutation degree (power,true)) P⟩=0 :=
  cardinality_empty _ (fun source=>election_ring_reflection_ENTIRE_original_compensated_fixed_SOURCE_IS_EMPTY vertices permutation power source.val)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Drop only reflected summands proved ZERO; the literal rotation phases
and all their original populations remain intact. -/
theorem election_ring_phase_ENTIRE_actual_signed_SUM_with_ZERO_reflections_IS_rotation_SUM
    {degree : Nat} (counts : Fin degree×Bool→Nat) (zero : ∀ power,counts (power,true)=0) :
    ((productListing (finListing degree) boolListing).elements.map counts).sum=
      ((finListing degree).elements.map (fun power=>counts (power,false))).sum := by
  have all : ∀ powers : List (Fin degree),((listProduct powers [false,true]).map counts).sum=
      (powers.map (fun power=>counts (power,false))).sum := by
    intro powers
    induction powers with
    | nil=>rfl
    | cons power powers ih=>
      simpa [listProduct,zero] using congrArg (fun rest=>counts (power,false)+rest) ih
  exact all (finListing degree).elements

/-- ALL orders: the actual original fixed-R stock is counted by genuine
rotation SOURCE fibers only. The original2*degree factor is retained;
no unproved class-weight or orientation cancellation is inserted. -/
theorem election_ring_reflection_ENTIRE_original_FIXED_R_count_IS_rotation_only_SOURCE_SUM
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) :
    ((finListing degree).elements.map (fun power=>
      finiteCardinality ⟨electionRMTCompensatedFixedRSourceListing vertices permutation degree (power,false)⟩)).sum=
      (2*degree)*finiteCardinality ⟨electionRMTOriginalFixedMarkedRDegreeListing vertices permutation degree⟩ := by
  have drop:=election_ring_phase_ENTIRE_actual_signed_SUM_with_ZERO_reflections_IS_rotation_SUM
    (fun phase=>finiteCardinality ⟨electionRMTCompensatedFixedRSourceListing vertices permutation degree phase⟩)
    (election_ring_reflection_ENTIRE_original_compensated_fixed_SOURCE_count_IS_ZERO vertices permutation)
  exact drop.symm.trans (election_rmt_fixed_count_ENTIRE_ALL_signed_PHASE_fixed_SOURCE_SUM_IS_original_FIXED_R vertices permutation degree)

/-- The actual original RM SOURCE has the SAME full fixed-R source as its
parent and retains its genuine M and unordered-pole predicates. -/
theorem election_ring_reflection_ENTIRE_original_compensated_fixed_RM_SOURCE_IS_EMPTY
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (source : ElectionRMTCompensatedFixedRMSource vertices permutation degree (power,true)) : False :=
  election_ring_reflection_ENTIRE_original_compensated_fixed_SOURCE_IS_EMPTY vertices permutation power source.val

theorem election_ring_reflection_ENTIRE_original_compensated_fixed_RM_SOURCE_count_IS_ZERO
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (power : Fin degree) :
    finiteCardinality ⟨electionRMTCompensatedFixedRMSourceListing vertices permutation degree (power,true)⟩=0 :=
  cardinality_empty _ (election_ring_reflection_ENTIRE_original_compensated_fixed_RM_SOURCE_IS_EMPTY vertices permutation power)

/-- ALL original graph-only Euler-RM inputs and all orders: reflected
phases vanish by the WHOLE original SOURCE theorem, leaving literal
rotation sources with the proved original orientation factor2. -/
theorem election_ring_reflection_ENTIRE_original_GRAPH_EULER_RM_count_IS_rotation_only_SOURCE_SUM
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) :
    ((finListing degree).elements.map (fun power=>
      finiteCardinality ⟨electionRMTCompensatedFixedRMSourceListing vertices permutation degree (power,false)⟩)).sum=
      2*finiteCardinality ⟨electionRMTOriginalGlobalFixedRMDegreeListing vertices permutation degree⟩ := by
  have drop:=election_ring_phase_ENTIRE_actual_signed_SUM_with_ZERO_reflections_IS_rotation_SUM
    (fun phase=>finiteCardinality ⟨electionRMTCompensatedFixedRMSourceListing vertices permutation degree phase⟩)
    (election_ring_reflection_ENTIRE_original_compensated_fixed_RM_SOURCE_count_IS_ZERO vertices permutation)
  exact drop.symm.trans (election_rmt_fixed_RM_ENTIRE_ALL_signed_PHASE_SOURCE_SUM_IS_actual_GRAPH_EULER_RM vertices permutation degree)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Actual covariance family BEFORE deriving whole properness/native
acceptance. No whole-parent gate occurs in this independent input. -/
abbrev ElectionRMTSignedRawCovariantGammaFamily {V : Type} (permutation : LabelIso V V)
    {degree : Nat} (phase : Fin degree×Bool) (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase) :=
  {factors : ElectionRMTCyclicGammaGraphFamily frame.val.snd //
    ElectionRMTIndependentPhysicalGammaCovariance permutation phase frame.val frame.property.2 factors}

/-- Normalize EVERY actual raw covariance without using whole properness.
This is the transport needed BEFORE deriving the reverse allocation's gate. -/
theorem election_ring_rotation_ENTIRE_RAW_covariance_DERIVES_normalized_GRAPH_action_BEFORE_parent_gate
    {V : Type} (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (family : ElectionRMTSignedRawCovariantGammaFamily permutation phase frame)
    (slot : ElectionRMTCyclicGammaSlot frame.val.snd) :
    let matching:=electionRMTSignedGammaReturnMatching permutation phase frame
    electionRMTCyclicFrameGaugedFactor frame.val family.val (matching.slots.forward slot)=
      electionRMTFactorAction phase.snd (matching.privateLabels slot)
        (electionRMTCyclicFrameGaugedFactor frame.val family.val slot) := by
  let matching:=electionRMTSignedGammaReturnMatching permutation phase frame
  have step : electionRMTFactorAction (matching.exchange slot) (matching.privateLabels slot) (family.val slot)=
      family.val (matching.slots.forward slot) :=
    Subtype.ext ((election_rmt_action_ENTIRE_factor_actual_graph _ _ _).trans (family.property slot))
  have gauge:=election_rmt_word_action_ENTIRE_original_FIXED_FRAME_closing_gauge permutation phase frame slot
  change matching.exchange slot=Bool.xor phase.snd
    (Bool.xor (decide (((electionRMTGammaClosingFirstRoster frame.val.snd).forward slot).val=0))
      (decide (((electionRMTGammaClosingFirstRoster frame.val.snd).forward (matching.slots.forward slot)).val=0))) at gauge
  have normalized:=election_ring_phase_ENTIRE_two_closing_gauges_CONJUGATE_actual_GRAPH_factor_action phase.snd
    (decide (((electionRMTGammaClosingFirstRoster frame.val.snd).forward slot).val=0))
    (decide (((electionRMTGammaClosingFirstRoster frame.val.snd).forward (matching.slots.forward slot)).val=0))
    (matching.privateLabels slot) (family.val slot)
  rw [←gauge,step] at normalized
  simpa only [electionRMTCyclicFrameGaugedFactor,decide_eq_true_eq] using normalized

/-- ALL original graph residuals, on actual independent private stocks,
are constant along a rotation's normalized Gamma covariance. -/
theorem election_ring_rotation_ENTIRE_RAW_covariance_preserves_ALL_original_GRAPH_classes
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (family : ElectionRMTSignedRawCovariantGammaFamily permutation (power,false) frame)
    (slot : ElectionRMTCyclicGammaSlot frame.val.snd) (residual : ElectionOriginalElevenResidual) :
    let matching:=electionRMTSignedGammaReturnMatching permutation (power,false) frame
    ElectionOriginalElevenGraphResidual (electionRMTCyclicFrameGaugedFactor frame.val family.val (matching.slots.forward slot)).val residual↔
      ElectionOriginalElevenGraphResidual (electionRMTCyclicFrameGaugedFactor frame.val family.val slot).val residual := by
  dsimp only
  rw [election_ring_rotation_ENTIRE_RAW_covariance_DERIVES_normalized_GRAPH_action_BEFORE_parent_gate]
  exact election_head_local_body_ENTIRE_ALL_original_GRAPH_residuals_preserved_by_actual_stock_transport
    (electionRMTCyclicGammaCellListing (ordinaryTwoMarkListing vertices frame.val.fst.val.fst frame.val.fst.val.snd) frame.val.snd slot)
    (electionRMTCyclicGammaCellListing (ordinaryTwoMarkListing vertices frame.val.fst.val.fst frame.val.fst.val.snd) frame.val.snd
      ((electionRMTSignedGammaReturnMatching permutation (power,false) frame).slots.forward slot))
    ((electionRMTSignedGammaReturnMatching permutation (power,false) frame).privateLabels slot)
    (electionRMTCyclicFrameGaugedFactor frame.val family.val slot).val residual

/-- Every original finite slot is a forward power of its actual orbit
representative; no finite-prefix condition replaces the complete family. -/
theorem election_ring_rotation_ENTIRE_actual_slot_PROPERTY_from_ALL_orbit_representatives
    {I : Type} (indices : FiniteListing I) (slots : LabelIso I I) (P : I→Prop)
    (initial : ∀ orbit,P (permutationOrbitRepresentative slots orbit))
    (advance : ∀ slot,P slot→P (slots.forward slot)) : ∀ slot,P slot := by
  intro slot
  obtain ⟨⟨orbit,k⟩,same⟩:=finite_orbit_coordinates_vertex_surjective indices slots slot
  have all : ∀ n,P ((slots.power n).forward (permutationOrbitRepresentative slots orbit)) := by
    intro n
    induction n with
    | zero=>exact initial orbit
    | succ n ih=>exact advance _ ih
  exact same ▸ all k.val

abbrev ElectionRMTRotationOrientedGraphWord {V : Type} (permutation : LabelIso V V)
    {degree : Nat} (power : Fin degree) (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false)) :=
  {letters : Fin ((electionSPSeriesAllocationFlat frame.val.snd.snd.val).fst+2)→ElectionRMTCyclicPrimitiveResidual //
    ElectionRMTCyclicOrientedHardCoreLaw letters ∧
    ∀ slot,letters ((electionRMTGammaClosingFirstRoster frame.val.snd).forward
      ((electionRMTSignedGammaReturnMatching permutation (power,false) frame).slots.forward slot))=
      letters ((electionRMTGammaClosingFirstRoster frame.val.snd).forward slot)}

/-- For the entire raw rotation family, independent oriented-letter GRAPH
classes need be supplied only at the actual orbit representatives. Whole
properness/native acceptance has NOT been assumed in either direction. -/
theorem election_ring_rotation_ENTIRE_RAW_all_slot_GRAPH_classes_IFF_original_orbit_representative_classes
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (family : ElectionRMTSignedRawCovariantGammaFamily permutation (power,false) frame)
    (letters : ElectionRMTRotationOrientedGraphWord permutation power frame) :
    (∀ slot,ElectionOriginalElevenGraphResidual (electionRMTCyclicFrameGaugedFactor frame.val family.val slot).val
      (letters.val ((electionRMTGammaClosingFirstRoster frame.val.snd).forward slot)).val)↔
    (∀ orbit,ElectionOriginalElevenGraphResidual
      (electionRMTCyclicFrameGaugedFactor frame.val family.val
        (permutationOrbitRepresentative (electionRMTSignedGammaReturnMatching permutation (power,false) frame).slots orbit)).val
      (letters.val ((electionRMTGammaClosingFirstRoster frame.val.snd).forward
        (permutationOrbitRepresentative (electionRMTSignedGammaReturnMatching permutation (power,false) frame).slots orbit))).val) := by
  constructor
  · intro classes orbit;exact classes _
  · intro initial
    apply election_ring_rotation_ENTIRE_actual_slot_PROPERTY_from_ALL_orbit_representatives
      (electionRMTCyclicGammaSlotListing frame.val.snd)
      (electionRMTSignedGammaReturnMatching permutation (power,false) frame).slots
      (fun slot=>ElectionOriginalElevenGraphResidual (electionRMTCyclicFrameGaugedFactor frame.val family.val slot).val
        (letters.val ((electionRMTGammaClosingFirstRoster frame.val.snd).forward slot)).val) initial
    intro slot member
    rw [letters.property.2 slot]
    exact (election_ring_rotation_ENTIRE_RAW_covariance_preserves_ALL_original_GRAPH_classes
      vertices permutation power frame family slot _).mpr member

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The actual return-graph inverse restores the SAME original graph
at the actual orbit representative, including every pole/private arc. -/
theorem election_ring_rotation_ENTIRE_returned_GRAPH_BACKWARD_representative_IS_same_original_factor
    {I : Type} (indices : FiniteListing I) (slots : LabelIso I I) (cells : I→Type)
    (exchange : I→Bool) (labels : ∀ i,LabelIso (cells i) (cells (slots.forward i)))
    (graphs : (orbit : PermutationOrbit slots)→ElectionRMTGammaActualReturnedGraph indices slots cells exchange labels orbit)
    (orbit : PermutationOrbit slots) :
    ((electionRMTGammaWholeActualReturnGraphLabels indices slots cells exchange labels).backward graphs).val
      (permutationOrbitRepresentative slots orbit)=(graphs orbit).val := by
  have atZero:=election_rmt_return_product_ENTIRE_BACKWARD_EVERY_actual_slot indices slots cells exchange labels graphs orbit
    ⟨0,finite_orbit_period_positive indices slots orbit⟩
  change ((electionRMTGammaWholeActualReturnGraphLabels indices slots cells exchange labels).backward graphs).val
    (permutationOrbitRepresentative slots orbit)=
      electionRMTFactorAction false (LabelIso.identity _) (graphs orbit).val at atZero
  exact atZero.trans (election_rmt_return_product_ENTIRE_factor_action_identity _)

/-- The forward returned graph IS the same original representative graph;
this is a physical factor coordinate law, not merely an abstract inverse. -/
theorem election_ring_rotation_ENTIRE_returned_GRAPH_FORWARD_representative_IS_same_original_factor
    {I : Type} (indices : FiniteListing I) (slots : LabelIso I I) (cells : I→Type)
    (exchange : I→Bool) (labels : ∀ i,LabelIso (cells i) (cells (slots.forward i)))
    (family : ElectionRMTGammaCovariantGraphFamily slots cells exchange labels)
    (orbit : PermutationOrbit slots) :
    (((electionRMTGammaWholeActualReturnGraphLabels indices slots cells exchange labels).forward family) orbit).val=
      family.val (permutationOrbitRepresentative slots orbit) := by
  let maps:=electionRMTGammaWholeActualReturnGraphLabels indices slots cells exchange labels
  have coordinate:=election_ring_rotation_ENTIRE_returned_GRAPH_BACKWARD_representative_IS_same_original_factor
    indices slots cells exchange labels (maps.forward family) orbit
  exact coordinate.symm.trans (congrArg (fun raw=>raw.val (permutationOrbitRepresentative slots orbit)) (maps.left_inverse family))

/-- The representative's actual closing gauge on its independent returned
GRAPH. Its private stock and actual original return predicate are retained. -/
noncomputable def electionRMTRotationReturnedGraphNormalizedFactor {V : Type} (permutation : LabelIso V V)
    {degree : Nat} (power : Fin degree) (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation (power,false) frame)
    (graph : ElectionRMTSignedGammaReturnedGraph permutation (power,false) frame orbit) :=
  if ((electionRMTGammaClosingFirstRoster frame.val.snd).forward
      (permutationOrbitRepresentative (electionRMTSignedGammaReturnMatching permutation (power,false) frame).slots orbit)).val=0
    then electionSPSeriesFactorPoleSwap graph.val else graph.val

abbrev ElectionRMTRotationIndependentReturnedGraphClassCell {V : Type} (permutation : LabelIso V V)
    {degree : Nat} (power : Fin degree) (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (letters : ElectionRMTRotationOrientedGraphWord permutation power frame)
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation (power,false) frame) :=
  {graph : ElectionRMTSignedGammaReturnedGraph permutation (power,false) frame orbit //
    ElectionOriginalElevenGraphResidual (electionRMTRotationReturnedGraphNormalizedFactor permutation power frame orbit graph).val
      (letters.val ((electionRMTGammaClosingFirstRoster frame.val.snd).forward
        (permutationOrbitRepresentative (electionRMTSignedGammaReturnMatching permutation (power,false) frame).slots orbit))).val}

/-- No full native/proper-parent gate occurs in this independent product:
one original returned GRAPH class cell per actual slot orbit. -/
abbrev ElectionRMTRotationIndependentReturnedGraphData {V : Type} (permutation : LabelIso V V)
    {degree : Nat} (power : Fin degree) (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false)) :=
  Sigma (fun letters : ElectionRMTRotationOrientedGraphWord permutation power frame=>
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation (power,false) frame)→
      ElectionRMTRotationIndependentReturnedGraphClassCell permutation power frame letters orbit)

noncomputable def electionRMTRotationIndependentReturnedDataRawFamily {V : Type} (permutation : LabelIso V V)
    {degree : Nat} (power : Fin degree) (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (data : ElectionRMTRotationIndependentReturnedGraphData permutation power frame) :
    ElectionRMTSignedRawCovariantGammaFamily permutation (power,false) frame :=
  (electionRMTSignedGammaReturnedGraphFamilyLabels permutation (power,false) frame).backward (fun orbit=>(data.snd orbit).val)

/-- Every independent returned class supplies the exact original graph
class at its actual representative after raw physical expansion. -/
theorem election_ring_rotation_ENTIRE_independent_returned_GRAPH_cells_DERIVE_ALL_original_representative_classes
    {V : Type} (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (data : ElectionRMTRotationIndependentReturnedGraphData permutation power frame)
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation (power,false) frame) :
    ElectionOriginalElevenGraphResidual
      (electionRMTCyclicFrameGaugedFactor frame.val
        (electionRMTRotationIndependentReturnedDataRawFamily permutation power frame data).val
        (permutationOrbitRepresentative (electionRMTSignedGammaReturnMatching permutation (power,false) frame).slots orbit)).val
      (data.fst.val ((electionRMTGammaClosingFirstRoster frame.val.snd).forward
        (permutationOrbitRepresentative (electionRMTSignedGammaReturnMatching permutation (power,false) frame).slots orbit))).val := by
  have coordinate:=election_ring_rotation_ENTIRE_returned_GRAPH_BACKWARD_representative_IS_same_original_factor
    (electionRMTCyclicGammaSlotListing frame.val.snd)
    (electionRMTSignedGammaReturnMatching permutation (power,false) frame).slots
    (ElectionRMTCyclicGammaCell frame.val.snd)
    (electionRMTSignedGammaReturnMatching permutation (power,false) frame).exchange
    (electionRMTSignedGammaReturnMatching permutation (power,false) frame).privateLabels
    (fun orbit=>(data.snd orbit).val) orbit
  have original:=(data.snd orbit).property
  change (electionRMTRotationIndependentReturnedDataRawFamily permutation power frame data).val
    (permutationOrbitRepresentative (electionRMTSignedGammaReturnMatching permutation (power,false) frame).slots orbit)=
      (data.snd orbit).val.val at coordinate
  dsimp only [electionRMTCyclicFrameGaugedFactor,electionRMTRotationReturnedGraphNormalizedFactor] at original ⊢
  rw [coordinate]
  exact original

/-- The FULL original parent gate is DERIVED after independently assembling
the returned graphs. Raw covariance/class transport is used first, avoiding
any circular properness premise in the reverse construction. -/
theorem election_ring_rotation_ENTIRE_independent_returned_GRAPH_product_DERIVES_WHOLE_original_proper_AND_FULL_native
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (data : ElectionRMTRotationIndependentReturnedGraphData permutation power frame) :
    let raw:=electionRMTRotationIndependentReturnedDataRawFamily permutation power frame data
    ElectionOriginalProperBlockCondition (electionRMTCyclicGammaGraphEvaluate frame.val.snd raw.val) ∧
      ElectionRMTCompleteWordGammaNativeAccepted
        (electionRMTCompleteWordGammaFamilyFiniteNative vertices (electionRMTPhysicalFrameWordOwner frame.val)
          ((electionRMTPhysicalFrameWordGammaGraphLabels frame.val).forward raw.val)) := by
  let raw:=electionRMTRotationIndependentReturnedDataRawFamily permutation power frame data
  have classes:=(election_ring_rotation_ENTIRE_RAW_all_slot_GRAPH_classes_IFF_original_orbit_representative_classes
    vertices permutation power frame raw data.fst).mpr
      (election_ring_rotation_ENTIRE_independent_returned_GRAPH_cells_DERIVE_ALL_original_representative_classes permutation power frame data)
  let roster:=electionRMTGammaClosingFirstRoster frame.val.snd
  have wordClasses (cell : Fin ((electionSPSeriesAllocationFlat frame.val.snd.snd.val).fst+2)) :
      ElectionOriginalElevenGraphResidual
        (electionRMTCyclicWordCellFactor (electionRMTPhysicalFrameWordOwner frame.val)
          ((electionRMTPhysicalFrameWordGammaGraphLabels frame.val).forward raw.val) cell).val (data.fst.val cell).val := by
    have same:=(election_ring_cyclic_ENTIRE_actual_FRAME_WORD_gauged_GRAPH_residuals_are_the_SAME_original_predicates
      vertices frame.val raw.val (roster.backward cell) _).mpr (classes (roster.backward cell))
    exact Eq.mp (congrArg (fun position : Fin ((electionSPSeriesAllocationFlat frame.val.snd.snd.val).fst+2)=>
      ElectionOriginalElevenGraphResidual
        (electionRMTCyclicWordCellFactor (electionRMTPhysicalFrameWordOwner frame.val)
          ((electionRMTPhysicalFrameWordGammaGraphLabels frame.val).forward raw.val) position).val
        (data.fst.val position).val) (roster.right_inverse cell)) same
  have gate:=election_ring_cyclic_ENTIRE_actual_original_FRAME_oriented_Gamma_GRAPH_WORD_DERIVES_COMPLETE_native_GATE
    vertices frame.val raw.val data.fst.val wordClasses data.fst.property.1
  have proper:=(electionRMTPhysicalFrameAcceptedWordGammaGraphLabels vertices frame.val).backward
    ⟨(electionRMTPhysicalFrameWordGammaGraphLabels frame.val).forward raw.val,gate⟩ |>.property
  change ElectionOriginalProperBlockCondition (electionRMTCyclicGammaGraphEvaluate frame.val.snd
    ((electionRMTPhysicalFrameWordGammaGraphLabels frame.val).backward
      ((electionRMTPhysicalFrameWordGammaGraphLabels frame.val).forward raw.val))) at proper
  rw [(electionRMTPhysicalFrameWordGammaGraphLabels frame.val).left_inverse] at proper
  exact ⟨proper,gate⟩

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionRMTRotationOriginalOrientedGraphWord {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (family : ElectionRMTIndependentSignedPhysicalGammaSection permutation (power,false) frame) :
    ElectionRMTRotationOrientedGraphWord permutation power frame := by
  let word:=electionRMTPhysicalFrameWordOwner frame.val
  have positive:=election_ring_cyclic_ENTIRE_actual_FRAME_positive_flat_open_joint_count frame.val
  let actual : ElectionRMTCompleteWordGammaAcceptedFamily vertices word:=
    (electionRMTPhysicalFrameAcceptedWordGammaGraphLabels vertices frame.val).forward ⟨family.val,family.property.1⟩
  let letters:=electionRMTCyclicAcceptedGammaLetters vertices positive word actual
  let roster:=electionRMTGammaClosingFirstRoster frame.val.snd
  have classes (slot : ElectionRMTCyclicGammaSlot frame.val.snd) :
      ElectionOriginalElevenGraphResidual (electionRMTCyclicFrameGaugedFactor frame.val family.val slot).val
        (letters (roster.forward slot)).val :=
    (election_ring_cyclic_ENTIRE_actual_FRAME_WORD_gauged_GRAPH_residuals_are_the_SAME_original_predicates
      vertices frame.val family.val slot _).mp
        (election_ring_pair_ENTIRE_actual_cyclic_letters_HAVE_original_GRAPH_and_FULL_native_meanings
          vertices positive word actual (roster.forward slot)).1
  refine ⟨letters,election_ring_orientation_ENTIRE_original_COMPLETE_native_gate_DERIVES_oriented_hard_core_WORD
    vertices positive word actual,?_⟩
  intro slot
  apply Subtype.ext
  exact election_eleven_residual_ENTIRE_independent_original_GRAPH_classes_DISJOINT
    (electionRMTCyclicGammaCellListing (ordinaryTwoMarkListing vertices frame.val.fst.val.fst frame.val.fst.val.snd)
      frame.val.snd ((electionRMTSignedGammaReturnMatching permutation (power,false) frame).slots.forward slot))
    (electionRMTCyclicFrameGaugedFactor frame.val family.val
      ((electionRMTSignedGammaReturnMatching permutation (power,false) frame).slots.forward slot)).val _ _
    (classes _) ((election_ring_rotation_ENTIRE_RAW_covariance_preserves_ALL_original_GRAPH_classes
      vertices permutation power frame ⟨family.val,family.property.2⟩ slot _).mpr (classes slot))

theorem election_ring_rotation_ENTIRE_original_oriented_WORD_HAS_ALL_actual_FRAME_GRAPH_classes
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (family : ElectionRMTIndependentSignedPhysicalGammaSection permutation (power,false) frame)
    (slot : ElectionRMTCyclicGammaSlot frame.val.snd) :
    ElectionOriginalElevenGraphResidual (electionRMTCyclicFrameGaugedFactor frame.val family.val slot).val
      ((electionRMTRotationOriginalOrientedGraphWord vertices permutation power frame family).val
        ((electionRMTGammaClosingFirstRoster frame.val.snd).forward slot)).val := by
  exact (election_ring_cyclic_ENTIRE_actual_FRAME_WORD_gauged_GRAPH_residuals_are_the_SAME_original_predicates
    vertices frame.val family.val slot _).mp
      (election_ring_pair_ENTIRE_actual_cyclic_letters_HAVE_original_GRAPH_and_FULL_native_meanings vertices
        (election_ring_cyclic_ENTIRE_actual_FRAME_positive_flat_open_joint_count frame.val)
        (electionRMTPhysicalFrameWordOwner frame.val)
        ((electionRMTPhysicalFrameAcceptedWordGammaGraphLabels vertices frame.val).forward ⟨family.val,family.property.1⟩)
        ((electionRMTGammaClosingFirstRoster frame.val.snd).forward slot)).1

noncomputable def electionRMTRotationIndependentReturnedDataProperFamily {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (data : ElectionRMTRotationIndependentReturnedGraphData permutation power frame) :
    ElectionRMTIndependentSignedPhysicalGammaSection permutation (power,false) frame :=
  ⟨(electionRMTRotationIndependentReturnedDataRawFamily permutation power frame data).val,
    (election_ring_rotation_ENTIRE_independent_returned_GRAPH_product_DERIVES_WHOLE_original_proper_AND_FULL_native
      vertices permutation power frame data).1,
    (electionRMTRotationIndependentReturnedDataRawFamily permutation power frame data).property⟩

noncomputable def electionRMTRotationOriginalProperFamilyIndependentReturnedData {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (family : ElectionRMTIndependentSignedPhysicalGammaSection permutation (power,false) frame) :
    ElectionRMTRotationIndependentReturnedGraphData permutation power frame := by
  let letters:=electionRMTRotationOriginalOrientedGraphWord vertices permutation power frame family
  let raw : ElectionRMTSignedRawCovariantGammaFamily permutation (power,false) frame:=⟨family.val,family.property.2⟩
  let graphs:=(electionRMTSignedGammaReturnedGraphFamilyLabels permutation (power,false) frame).forward raw
  refine ⟨letters,fun orbit=>⟨graphs orbit,?_⟩⟩
  have same:=election_ring_rotation_ENTIRE_returned_GRAPH_FORWARD_representative_IS_same_original_factor
    (electionRMTCyclicGammaSlotListing frame.val.snd)
    (electionRMTSignedGammaReturnMatching permutation (power,false) frame).slots
    (ElectionRMTCyclicGammaCell frame.val.snd)
    (electionRMTSignedGammaReturnMatching permutation (power,false) frame).exchange
    (electionRMTSignedGammaReturnMatching permutation (power,false) frame).privateLabels raw orbit
  have original:=election_ring_rotation_ENTIRE_original_oriented_WORD_HAS_ALL_actual_FRAME_GRAPH_classes
    vertices permutation power frame family
      (permutationOrbitRepresentative (electionRMTSignedGammaReturnMatching permutation (power,false) frame).slots orbit)
  change (graphs orbit).val=family.val
    (permutationOrbitRepresentative (electionRMTSignedGammaReturnMatching permutation (power,false) frame).slots orbit) at same
  dsimp only [electionRMTRotationReturnedGraphNormalizedFactor]
  rw [same]
  exact original

/-- BOTH original complete rotation-frame family / independent oriented
returned-GRAPH-cell inverses. The independent target contains no final
whole proper/native gate; reverse acceptance has been DERIVED on raw graphs. -/
noncomputable def electionRMTRotationOriginalFrameIndependentReturnedGraphLabels {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false)) :
    LabelIso (ElectionRMTIndependentSignedPhysicalGammaSection permutation (power,false) frame)
      (ElectionRMTRotationIndependentReturnedGraphData permutation power frame) where
  forward:=electionRMTRotationOriginalProperFamilyIndependentReturnedData vertices permutation power frame
  backward:=electionRMTRotationIndependentReturnedDataProperFamily vertices permutation power frame
  left_inverse family:=by
    apply Subtype.ext
    exact congrArg (fun raw : ElectionRMTSignedRawCovariantGammaFamily permutation (power,false) frame=>raw.val)
      ((electionRMTSignedGammaReturnedGraphFamilyLabels permutation (power,false) frame).left_inverse
      (⟨family.val,family.property.2⟩ : ElectionRMTSignedRawCovariantGammaFamily permutation (power,false) frame))
  right_inverse data:=by
    let restored:=electionRMTRotationIndependentReturnedDataProperFamily vertices permutation power frame data
    let chosen:=electionRMTRotationOriginalOrientedGraphWord vertices permutation power frame restored
    let roster:=electionRMTGammaClosingFirstRoster frame.val.snd
    have all:=(election_ring_rotation_ENTIRE_RAW_all_slot_GRAPH_classes_IFF_original_orbit_representative_classes
      vertices permutation power frame
      (electionRMTRotationIndependentReturnedDataRawFamily permutation power frame data) data.fst).mpr
        (election_ring_rotation_ENTIRE_independent_returned_GRAPH_cells_DERIVE_ALL_original_representative_classes permutation power frame data)
    have same : chosen=data.fst := by
      apply Subtype.ext
      funext cell
      apply Subtype.ext
      let slot:=roster.backward cell
      have first:=election_ring_rotation_ENTIRE_original_oriented_WORD_HAS_ALL_actual_FRAME_GRAPH_classes
        vertices permutation power frame restored slot
      have second:=all slot
      have atSlot:=election_eleven_residual_ENTIRE_independent_original_GRAPH_classes_DISJOINT
        (electionRMTCyclicGammaCellListing (ordinaryTwoMarkListing vertices frame.val.fst.val.fst frame.val.fst.val.snd) frame.val.snd slot)
        (electionRMTCyclicFrameGaugedFactor frame.val restored.val slot).val _ _ first second
      change (chosen.val (roster.forward (roster.backward cell))).val=(data.fst.val (roster.forward (roster.backward cell))).val at atSlot
      simpa only [roster.right_inverse] using atSlot
    have transport : ∀ (first second : ElectionRMTRotationOrientedGraphWord permutation power frame) (equal : first=second)
        (left : (orbit : ElectionRMTSignedGammaReturnOrbit permutation (power,false) frame)→ElectionRMTRotationIndependentReturnedGraphClassCell permutation power frame first orbit)
        (right : (orbit : ElectionRMTSignedGammaReturnOrbit permutation (power,false) frame)→ElectionRMTRotationIndependentReturnedGraphClassCell permutation power frame second orbit),
        (∀ orbit,(left orbit).val=(right orbit).val)→HEq left right := by
      intro first second equal left right values
      cases equal
      apply heq_of_eq
      funext orbit
      exact Subtype.ext (values orbit)
    apply Sigma.ext same
    apply transport _ _ same
    intro orbit
    exact congrFun ((electionRMTSignedGammaReturnedGraphFamilyLabels permutation (power,false) frame).right_inverse
      (fun orbit=>(data.snd orbit).val)) orbit

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

abbrev ElectionRMTRotationIndependentWholeSourceData {V : Type} (permutation : LabelIso V V)
    (degree : Nat) (power : Fin degree) :=
  Sigma (fun frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false)=>
    ElectionRMTRotationIndependentReturnedGraphData permutation power frame)

/-- BOTH actual original compensated rotation SOURCE / independently
fixed physical frame, oriented word and returned GRAPH-cell product maps. -/
noncomputable def electionRMTRotationOriginalSourceIndependentReturnedGraphLabels {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (degree : Nat) (power : Fin degree) :
    LabelIso (ElectionRMTCompensatedFixedRSource vertices permutation degree (power,false))
      (ElectionRMTRotationIndependentWholeSourceData permutation degree power) :=
  (electionRMTIndependentSignedPhysicalGammaSourceSectionLabels vertices permutation degree (power,false)).trans
    (fiberwiseLabelIso (electionRMTRotationOriginalFrameIndependentReturnedGraphLabels vertices permutation power))

/-- The independent original physical graph is assembled from EVERY raw
Gamma graph restored by the actual return chart. It is defined without a
SOURCE inverse or a whole-parent acceptance filter. -/
noncomputable def electionRMTRotationIndependentReturnedWholeGraph {V : Type} (permutation : LabelIso V V)
    (degree : Nat) (power : Fin degree) (data : ElectionRMTRotationIndependentWholeSourceData permutation degree power) : V→V→Prop :=
  electionRMTIndependentPhysicalGammaGraph data.fst.val
    (electionRMTRotationIndependentReturnedDataRawFamily permutation power data.fst data.snd).val

noncomputable def electionRMTRotationIndependentReturnedWholeNative {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (degree : Nat) (power : Fin degree)
    (data : ElectionRMTRotationIndependentWholeSourceData permutation degree power) : Option ElectionOriginalBlockFiniteState :=
  electionRMTIndependentPhysicalGammaNativeWordResult vertices data.fst.val
    (electionRMTRotationIndependentReturnedDataRawFamily permutation power data.fst data.snd).val

/-- Original physical SOURCE allocation observes the complete literal graph
of the arbitrary independent frame/Gamma payload. The packed equality avoids
rewriting dependent private carriers separately. -/
theorem election_ring_rotation_ENTIRE_original_physical_SOURCE_BACKWARD_observes_ALL_independent_Gamma_GRAPH
    {V : Type} (vertices : FiniteListing V)
    (payload : Sigma (fun frame : ElectionRMTIndependentPhysicalGammaFrame V=>ElectionRMTIndependentPhysicalGammaAcceptedFamily frame)) :
    electionRMTIndependentPhysicalGammaGraph payload.fst payload.snd.val=
      electionRMTPhysicalCyclicSourceGraph vertices ((electionRMTIndependentPhysicalGammaSourceLabels vertices).backward payload) := by
  let maps:=electionRMTIndependentPhysicalGammaSourceLabels vertices
  let observe:=fun actual : Sigma (fun frame : ElectionRMTIndependentPhysicalGammaFrame V=>ElectionRMTIndependentPhysicalGammaAcceptedFamily frame)=>
    electionRMTIndependentPhysicalGammaGraph actual.fst actual.snd.val
  have original:=election_rmt_signed_frame_ENTIRE_SOURCE_WHOLE_graph_IS_independent vertices (maps.backward payload)
  have coordinates:=congrArg observe (maps.right_inverse payload)
  exact coordinates.symm.trans original.symm

theorem election_ring_rotation_ENTIRE_original_physical_SOURCE_BACKWARD_observes_FULL_independent_Gamma_NATIVE
    {V : Type} (vertices : FiniteListing V)
    (payload : Sigma (fun frame : ElectionRMTIndependentPhysicalGammaFrame V=>ElectionRMTIndependentPhysicalGammaAcceptedFamily frame)) :
    electionRMTIndependentPhysicalGammaNativeWordResult vertices payload.fst payload.snd.val=
      some (electionRMTCompleteCyclicPortNative
        (ordinaryTwoMarkListing vertices
          ((electionRMTIndependentPhysicalGammaSourceLabels vertices).backward payload).fst.val.fst
          ((electionRMTIndependentPhysicalGammaSourceLabels vertices).backward payload).fst.val.snd)
        ((electionRMTIndependentPhysicalGammaSourceLabels vertices).backward payload).snd.val) := by
  let maps:=electionRMTIndependentPhysicalGammaSourceLabels vertices
  let observe:=fun actual : Sigma (fun frame : ElectionRMTIndependentPhysicalGammaFrame V=>ElectionRMTIndependentPhysicalGammaAcceptedFamily frame)=>
    electionRMTIndependentPhysicalGammaNativeWordResult vertices actual.fst actual.snd.val
  have original:=election_rmt_signed_frame_ENTIRE_SOURCE_FORWARD_FULL_native_word vertices (maps.backward payload)
  have coordinates:=congrArg observe (maps.right_inverse payload)
  exact coordinates.symm.trans original

/-- The global inverse's raw SOURCE value is exactly the existing original
physical allocator on the independently restored raw Gamma graphs. -/
theorem election_ring_rotation_ENTIRE_independent_returned_GRAPH_SOURCE_BACKWARD_IS_actual_physical_allocation
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) (power : Fin degree)
    (data : ElectionRMTRotationIndependentWholeSourceData permutation degree power) :
    ((electionRMTRotationOriginalSourceIndependentReturnedGraphLabels vertices permutation degree power).backward data).val.val=
      (electionRMTIndependentPhysicalGammaSourceLabels vertices).backward
        ⟨data.fst.val,⟨(electionRMTRotationIndependentReturnedDataRawFamily permutation power data.fst data.snd).val,
          (election_ring_rotation_ENTIRE_independent_returned_GRAPH_product_DERIVES_WHOLE_original_proper_AND_FULL_native
            vertices permutation power data.fst data.snd).1⟩⟩ := rfl

theorem election_ring_rotation_ENTIRE_independent_returned_GRAPH_SOURCE_BACKWARD_preserves_WHOLE_physical_GRAPH
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) (power : Fin degree)
    (data : ElectionRMTRotationIndependentWholeSourceData permutation degree power) :
    electionRMTRotationIndependentReturnedWholeGraph permutation degree power data=
      electionRMTPhysicalCyclicSourceGraph vertices
        ((electionRMTRotationOriginalSourceIndependentReturnedGraphLabels vertices permutation degree power).backward data).val.val := by
  have original:=election_ring_rotation_ENTIRE_original_physical_SOURCE_BACKWARD_observes_ALL_independent_Gamma_GRAPH vertices
    ⟨data.fst.val,⟨(electionRMTRotationIndependentReturnedDataRawFamily permutation power data.fst data.snd).val,
      (election_ring_rotation_ENTIRE_independent_returned_GRAPH_product_DERIVES_WHOLE_original_proper_AND_FULL_native
        vertices permutation power data.fst data.snd).1⟩⟩
  exact original.trans (congrArg (electionRMTPhysicalCyclicSourceGraph vertices)
    (election_ring_rotation_ENTIRE_independent_returned_GRAPH_SOURCE_BACKWARD_IS_actual_physical_allocation vertices permutation degree power data).symm)

theorem election_ring_rotation_ENTIRE_independent_returned_GRAPH_SOURCE_FORWARD_preserves_WHOLE_physical_GRAPH
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) (power : Fin degree)
    (source : ElectionRMTCompensatedFixedRSource vertices permutation degree (power,false)) :
    electionRMTRotationIndependentReturnedWholeGraph permutation degree power
      ((electionRMTRotationOriginalSourceIndependentReturnedGraphLabels vertices permutation degree power).forward source)=
      electionRMTPhysicalCyclicSourceGraph vertices source.val.val := by
  have backward:=election_ring_rotation_ENTIRE_independent_returned_GRAPH_SOURCE_BACKWARD_preserves_WHOLE_physical_GRAPH
    vertices permutation degree power
      ((electionRMTRotationOriginalSourceIndependentReturnedGraphLabels vertices permutation degree power).forward source)
  have cancel:=congrArg (fun actual : ElectionRMTCompensatedFixedRSource vertices permutation degree (power,false)=>
    electionRMTPhysicalCyclicSourceGraph vertices actual.val.val)
      ((electionRMTRotationOriginalSourceIndependentReturnedGraphLabels vertices permutation degree power).left_inverse source)
  exact backward.trans cancel

theorem election_ring_rotation_ENTIRE_independent_returned_GRAPH_SOURCE_BACKWARD_preserves_FULL_native
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) (power : Fin degree)
    (data : ElectionRMTRotationIndependentWholeSourceData permutation degree power) :
    electionRMTRotationIndependentReturnedWholeNative vertices permutation degree power data=
      some (electionRMTSignedDegreeSourceWholeNative vertices
        ((electionRMTRotationOriginalSourceIndependentReturnedGraphLabels vertices permutation degree power).backward data).val) := by
  let observe:=fun actual : ElectionRMTPhysicalCyclicSource vertices=>
    some (electionRMTCompleteCyclicPortNative (ordinaryTwoMarkListing vertices actual.fst.val.fst actual.fst.val.snd) actual.snd.val)
  have original:=election_ring_rotation_ENTIRE_original_physical_SOURCE_BACKWARD_observes_FULL_independent_Gamma_NATIVE vertices
    ⟨data.fst.val,⟨(electionRMTRotationIndependentReturnedDataRawFamily permutation power data.fst data.snd).val,
      (election_ring_rotation_ENTIRE_independent_returned_GRAPH_product_DERIVES_WHOLE_original_proper_AND_FULL_native
        vertices permutation power data.fst data.snd).1⟩⟩
  exact original.trans (congrArg observe
    (election_ring_rotation_ENTIRE_independent_returned_GRAPH_SOURCE_BACKWARD_IS_actual_physical_allocation vertices permutation degree power data).symm)

theorem election_ring_rotation_ENTIRE_independent_returned_GRAPH_SOURCE_FORWARD_preserves_FULL_native
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) (power : Fin degree)
    (source : ElectionRMTCompensatedFixedRSource vertices permutation degree (power,false)) :
    electionRMTRotationIndependentReturnedWholeNative vertices permutation degree power
      ((electionRMTRotationOriginalSourceIndependentReturnedGraphLabels vertices permutation degree power).forward source)=
      some (electionRMTSignedDegreeSourceWholeNative vertices source.val) := by
  have backward:=election_ring_rotation_ENTIRE_independent_returned_GRAPH_SOURCE_BACKWARD_preserves_FULL_native
    vertices permutation degree power
      ((electionRMTRotationOriginalSourceIndependentReturnedGraphLabels vertices permutation degree power).forward source)
  have cancel:=congrArg (fun actual : ElectionRMTCompensatedFixedRSource vertices permutation degree (power,false)=>
    some (electionRMTSignedDegreeSourceWholeNative vertices actual.val))
      ((electionRMTRotationOriginalSourceIndependentReturnedGraphLabels vertices permutation degree power).left_inverse source)
  exact backward.trans cancel

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionRMTRotationOrientedGraphWordListing {V : Type} (permutation : LabelIso V V)
    {degree : Nat} (power : Fin degree) (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false)) :
    FiniteListing (ElectionRMTRotationOrientedGraphWord permutation power frame) :=
  subtypeListing (electionRMTPrimitiveCompleteWordListing (electionSPSeriesAllocationFlat frame.val.snd.snd.val).fst)
    (fun letters=>ElectionRMTCyclicOrientedHardCoreLaw letters ∧
      ∀ slot,letters ((electionRMTGammaClosingFirstRoster frame.val.snd).forward
        ((electionRMTSignedGammaReturnMatching permutation (power,false) frame).slots.forward slot))=
        letters ((electionRMTGammaClosingFirstRoster frame.val.snd).forward slot))

noncomputable def electionRMTRotationIndependentReturnedGraphClassCellListing {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (letters : ElectionRMTRotationOrientedGraphWord permutation power frame)
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation (power,false) frame) :
    FiniteListing (ElectionRMTRotationIndependentReturnedGraphClassCell permutation power frame letters orbit) :=
  subtypeListing (electionRMTSignedGammaReturnedGraphListing vertices permutation (power,false) frame orbit)
    (fun graph=>ElectionOriginalElevenGraphResidual
      (electionRMTRotationReturnedGraphNormalizedFactor permutation power frame orbit graph).val
      (letters.val ((electionRMTGammaClosingFirstRoster frame.val.snd).forward
        (permutationOrbitRepresentative (electionRMTSignedGammaReturnMatching permutation (power,false) frame).slots orbit))).val)

noncomputable def electionRMTRotationIndependentReturnedGraphDataListing {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false)) :
    FiniteListing (ElectionRMTRotationIndependentReturnedGraphData permutation power frame) :=
  sigmaListing (electionRMTRotationOrientedGraphWordListing permutation power frame) (fun letters=>
    generalPiListing (electionRMTSignedGammaReturnOrbitListing permutation (power,false) frame)
      (electionRMTRotationIndependentReturnedGraphClassCellListing vertices permutation power frame letters))

/-- Exact all-order independent returned GRAPH-cell census. Each literal
return graph retains its real private return permutation and closing gauge;
there is no complete native/proper-parent gate inside the product. -/
theorem election_ring_rotation_ENTIRE_independent_returned_GRAPH_data_count_IS_oriented_WORD_sum_original_RETURN_CELL_product
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false)) :
    finiteCardinality ⟨electionRMTRotationIndependentReturnedGraphDataListing vertices permutation power frame⟩=
      ((electionRMTRotationOrientedGraphWordListing permutation power frame).elements.map (fun letters=>
        ((electionRMTSignedGammaReturnOrbitListing permutation (power,false) frame).elements.map (fun orbit=>
          finiteCardinality ⟨electionRMTRotationIndependentReturnedGraphClassCellListing vertices permutation power frame letters orbit⟩)).prod)).sum := by
  rw [cardinality_sigma (electionRMTRotationOrientedGraphWordListing permutation power frame) (fun letters=>
    ⟨generalPiListing (electionRMTSignedGammaReturnOrbitListing permutation (power,false) frame)
      (electionRMTRotationIndependentReturnedGraphClassCellListing vertices permutation power frame letters)⟩)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro letters _
  exact cardinality_pi_general (electionRMTSignedGammaReturnOrbitListing permutation (power,false) frame)
    (fun orbit=>⟨electionRMTRotationIndependentReturnedGraphClassCellListing vertices permutation power frame letters orbit⟩) _

/-- The SAME original complete proper/covariant physical-frame population,
counted through both actual graph inverses, has that independent product. -/
theorem election_ring_rotation_ENTIRE_original_FRAME_GRAPH_count_IS_oriented_WORD_sum_original_RETURN_CELL_product
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false)) :
    finiteCardinality ⟨electionRMTIndependentSignedPhysicalGammaSectionListing vertices permutation (power,false) frame⟩=
      ((electionRMTRotationOrientedGraphWordListing permutation power frame).elements.map (fun letters=>
        ((electionRMTSignedGammaReturnOrbitListing permutation (power,false) frame).elements.map (fun orbit=>
          finiteCardinality ⟨electionRMTRotationIndependentReturnedGraphClassCellListing vertices permutation power frame letters orbit⟩)).prod)).sum := by
  let maps:=electionRMTRotationOriginalFrameIndependentReturnedGraphLabels vertices permutation power frame
  exact (cardinality_bijection _ ⟨electionRMTRotationIndependentReturnedGraphDataListing vertices permutation power frame⟩
    maps.forward maps.backward maps.left_inverse maps.right_inverse).trans
      (election_ring_rotation_ENTIRE_independent_returned_GRAPH_data_count_IS_oriented_WORD_sum_original_RETURN_CELL_product vertices permutation power frame)

noncomputable def electionRMTRotationIndependentWholeSourceDataListing {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (degree : Nat) (power : Fin degree) :
    FiniteListing (ElectionRMTRotationIndependentWholeSourceData permutation degree power) :=
  sigmaListing (electionRMTIndependentSignedPhysicalGammaFrameListing vertices permutation degree (power,false))
    (electionRMTRotationIndependentReturnedGraphDataListing vertices permutation power)

/-- The ENTIRE actual original rotation SOURCE count, ALL physical stocks
and orders: fixed-frame sum, independent oriented-word sum, and literal
returned GRAPH class cell product. Its final native gate has been DERIVED
and removed from the target fibers, not retained as an acceptance filter. -/
theorem election_ring_rotation_ENTIRE_original_WHOLE_SOURCE_count_IS_physical_FRAME_oriented_WORD_actual_RETURN_GRAPH_CELL_product
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) (power : Fin degree) :
    finiteCardinality ⟨electionRMTCompensatedFixedRSourceListing vertices permutation degree (power,false)⟩=
      ((electionRMTIndependentSignedPhysicalGammaFrameListing vertices permutation degree (power,false)).elements.map (fun frame=>
        ((electionRMTRotationOrientedGraphWordListing permutation power frame).elements.map (fun letters=>
          ((electionRMTSignedGammaReturnOrbitListing permutation (power,false) frame).elements.map (fun orbit=>
            finiteCardinality ⟨electionRMTRotationIndependentReturnedGraphClassCellListing vertices permutation power frame letters orbit⟩)).prod)).sum)).sum := by
  let maps:=electionRMTRotationOriginalSourceIndependentReturnedGraphLabels vertices permutation degree power
  refine (cardinality_bijection _ ⟨electionRMTRotationIndependentWholeSourceDataListing vertices permutation degree power⟩
    maps.forward maps.backward maps.left_inverse maps.right_inverse).trans ?_
  rw [cardinality_sigma (electionRMTIndependentSignedPhysicalGammaFrameListing vertices permutation degree (power,false))
    (fun frame=>⟨electionRMTRotationIndependentReturnedGraphDataListing vertices permutation power frame⟩)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro frame _
  exact election_ring_rotation_ENTIRE_independent_returned_GRAPH_data_count_IS_oriented_WORD_sum_original_RETURN_CELL_product vertices permutation power frame

/-- Join the independent original GRAPH-cell products to the genuine
ORIGINAL fixed-R population at EVERY order. The proved original2*degree
source multiplicity is retained; no phi/trace or orientation-factor
cancellation is assumed as an extra premise. -/
theorem election_ring_rotation_ENTIRE_original_FIXED_R_GRAPH_count_IS_ALL_actual_physical_RETURN_GRAPH_products
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) :
    (2*degree)*finiteCardinality ⟨electionRMTOriginalFixedMarkedRDegreeListing vertices permutation degree⟩=
      ((finListing degree).elements.map (fun power=>
        ((electionRMTIndependentSignedPhysicalGammaFrameListing vertices permutation degree (power,false)).elements.map (fun frame=>
          ((electionRMTRotationOrientedGraphWordListing permutation power frame).elements.map (fun letters=>
            ((electionRMTSignedGammaReturnOrbitListing permutation (power,false) frame).elements.map (fun orbit=>
              finiteCardinality ⟨electionRMTRotationIndependentReturnedGraphClassCellListing vertices permutation power frame letters orbit⟩)).prod)).sum)).sum)).sum := by
  refine (election_ring_reflection_ENTIRE_original_FIXED_R_count_IS_rotation_only_SOURCE_SUM vertices permutation degree).symm.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro power _
  exact election_ring_rotation_ENTIRE_original_WHOLE_SOURCE_count_IS_physical_FRAME_oriented_WORD_actual_RETURN_GRAPH_CELL_product vertices permutation degree power

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

def electionRMTRingPrimitiveMirrorValue : ElectionOriginalElevenResidual→ElectionOriginalElevenResidual
  | .rap=>.rbp | .rbp=>.rap | .c=>.d | .d=>.c | residual=>residual

theorem election_ring_orientation_ENTIRE_literal_primitive_MIRROR_value_TWICE
    (residual : ElectionOriginalElevenResidual) :
    electionRMTRingPrimitiveMirrorValue (electionRMTRingPrimitiveMirrorValue residual)=residual := by
  cases residual <;> rfl

def electionRMTRingPrimitiveMirror (residual : ElectionRMTCyclicPrimitiveResidual) : ElectionRMTCyclicPrimitiveResidual :=
  ⟨electionRMTRingPrimitiveMirrorValue residual.val,by
    rcases residual with ⟨residual,allowed⟩
    cases residual <;> simp_all [electionRMTRingPrimitiveMirrorValue]⟩

theorem election_ring_orientation_ENTIRE_literal_primitive_MIRROR_TWICE (residual : ElectionRMTCyclicPrimitiveResidual) :
    electionRMTRingPrimitiveMirror (electionRMTRingPrimitiveMirror residual)=residual :=
  Subtype.ext (election_ring_orientation_ENTIRE_literal_primitive_MIRROR_value_TWICE residual.val)

/-- Actual pole exchange, on the SAME original irreducible graph stock,
exchanges all five primitive GRAPH classes. RAP/RBP refinement zeros come
from the proved terminal-irreducible graph theorem, not an assumed table. -/
theorem election_ring_orientation_ENTIRE_actual_original_Gamma_GRAPH_pole_swap_MIRRORS_ALL_primitive_classes
    {U : Type} (vertices : FiniteListing U) (factor : ElectionSPTerminalIrreducibleFactor U)
    (residual : ElectionRMTCyclicPrimitiveResidual)
    (member : ElectionOriginalElevenGraphResidual factor.val residual.val) :
    ElectionOriginalElevenGraphResidual (electionSPSeriesFactorPoleSwap factor).val
      (electionRMTRingPrimitiveMirror residual).val := by
  rcases residual with ⟨residual,allowed⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
  rcases allowed with rfl|rfl|rfl|rfl|rfl
  · have tag:=(election_oneway_ports_ENTIRE_irreducible_native_BASE_TAG_IFF_original_PRIMITIVE_RESIDUAL
      false vertices factor.val factor.property.2.1 factor.property.2.2).mpr member
    have swapped:=((election_parallel_oneway_ENTIRE_actual_POLE_SWAP_A_B_AND_C_D_TAGS
      (sumListing (finListing 2) vertices) factor.val (Sum.inl 1) (Sum.inl 0)).1).mp tag
    apply (election_oneway_ports_ENTIRE_irreducible_native_BASE_TAG_IFF_original_PRIMITIVE_RESIDUAL
      true vertices (electionSPSeriesFactorPoleSwap factor).val
      (electionSPSeriesFactorPoleSwap factor).property.2.1 (electionSPSeriesFactorPoleSwap factor).property.2.2).mp
    change electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (transportedRelation (electionSPPoleSwapLabels U) factor.val) (Sum.inl 0) (Sum.inl 1)))=4
    rw [←election_sp_states_ENTIRE_actual_normalized_exchange,election_mso_native_poles_ENTIRE_original_swap_code]
    exact swapped
  · have tag:=(election_oneway_ports_ENTIRE_irreducible_native_BASE_TAG_IFF_original_PRIMITIVE_RESIDUAL
      true vertices factor.val factor.property.2.1 factor.property.2.2).mpr member
    have swapped:=((election_parallel_oneway_ENTIRE_actual_POLE_SWAP_A_B_AND_C_D_TAGS
      (sumListing (finListing 2) vertices) factor.val (Sum.inl 0) (Sum.inl 1)).1).mpr tag
    apply (election_oneway_ports_ENTIRE_irreducible_native_BASE_TAG_IFF_original_PRIMITIVE_RESIDUAL
      false vertices (electionSPSeriesFactorPoleSwap factor).val
      (electionSPSeriesFactorPoleSwap factor).property.2.1 (electionSPSeriesFactorPoleSwap factor).property.2.2).mp
    change electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (transportedRelation (electionSPPoleSwapLabels U) factor.val) (Sum.inl 0) (Sum.inl 1)))=2
    rw [←election_sp_states_ENTIRE_actual_normalized_exchange,election_mso_native_poles_ENTIRE_original_swap_code]
    exact swapped
  · exact election_ring_cyclic_ENTIRE_original_C_actual_pole_exchange_IS_same_original_D_GRAPH vertices factor.val member
  · exact election_ring_raw_join_ENTIRE_original_D_actual_pole_exchange_IS_same_original_C_GRAPH vertices factor.val member
  · have tag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode factor.val (Sum.inl 0) (Sum.inl 1)))=14 := by
      rw [election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits (sumListing (finListing 2) vertices)]
      exact member
    have bits:=election_mso_pole_swap_ENTIRE_ALL_three_original_signature_bits
      (sumListing (finListing 2) vertices) factor.val (Sum.inl 0) (Sum.inl 1)
    rw [election_mso_pole_swap_ENTIRE_actual_block_transition] at bits
    have swapped : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode factor.val (Sum.inl 1) (Sum.inl 0)))=14 := by
      rw [bits]
      generalize electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode factor.val (Sum.inl 0) (Sum.inl 1))=signature at tag ⊢
      rcases signature with ⟨first,last,both⟩
      cases first <;> cases last <;> cases both <;> simp_all [electionOriginalNetworkClosureTag]
    have actual : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (electionSPSeriesFactorPoleSwap factor).val (Sum.inl 0) (Sum.inl 1)))=14 := by
      change electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (transportedRelation (electionSPPoleSwapLabels U) factor.val) (Sum.inl 0) (Sum.inl 1)))=14
      rw [←election_sp_states_ENTIRE_actual_normalized_exchange,election_mso_native_poles_ENTIRE_original_swap_code]
      exact swapped
    rw [election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits (sumListing (finListing 2) vertices)] at actual
    exact actual

/-- Pole exchange commutes with EVERY actual private return and local pole
parity. This retains the original graph-fixedness predicate, not only code. -/
theorem election_ring_orientation_ENTIRE_actual_Gamma_pole_swap_COMMUTES_full_GRAPH_factor_action
    {U W : Type} (exchange : Bool) (labels : LabelIso U W) (factor : ElectionSPTerminalIrreducibleFactor U) :
    electionSPSeriesFactorPoleSwap (electionRMTFactorAction exchange labels factor)=
      electionRMTFactorAction exchange labels (electionSPSeriesFactorPoleSwap factor) := by
  cases exchange <;> simp [electionRMTFactorAction,
    election_ring_cyclic_ENTIRE_actual_factor_pole_swap_COMMUTES_with_SAME_private_stock_relabel,
    election_sp_reversal_section_ENTIRE_pole_swap_twice]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_orientation_ENTIRE_primitive_MIRROR_forward_IFF_backward
    (residual : ElectionOriginalElevenResidual) :
    electionRMTRingPrimitiveMirrorValue residual∈[.rap,.c,.e]↔residual∈[.rbp,.d,.e] := by
  cases residual <;> simp [electionRMTRingPrimitiveMirrorValue]

theorem election_ring_orientation_ENTIRE_primitive_MIRROR_backward_IFF_forward
    (residual : ElectionOriginalElevenResidual) :
    electionRMTRingPrimitiveMirrorValue residual∈[.rbp,.d,.e]↔residual∈[.rap,.c,.e] := by
  cases residual <;> simp [electionRMTRingPrimitiveMirrorValue]

theorem election_ring_orientation_ENTIRE_primitive_MIRROR_occupied_IFF_original
    (residual : ElectionOriginalElevenResidual) :
    electionRMTRingPrimitiveMirrorValue residual∈[.rap,.rbp,.e]↔residual∈[.rap,.rbp,.e] := by
  cases residual <;> simp [electionRMTRingPrimitiveMirrorValue]

theorem election_ring_orientation_ENTIRE_actual_primitive_WORD_MIRROR_preserves_cyclic_hard_core_law
    {n : Nat} (letters : Fin (n+2)→ElectionRMTCyclicPrimitiveResidual)
    (law : ElectionRMTCyclicOrientedHardCoreLaw letters) :
    ElectionRMTCyclicOrientedHardCoreLaw (fun cell=>electionRMTRingPrimitiveMirror (letters cell)) := by
  constructor
  · rcases law.1 with forward|backward
    · exact Or.inr (fun cell=>(election_ring_orientation_ENTIRE_primitive_MIRROR_backward_IFF_forward _).mpr (forward cell))
    · exact Or.inl (fun cell=>(election_ring_orientation_ENTIRE_primitive_MIRROR_forward_IFF_backward _).mpr (backward cell))
  · intro cell both
    exact law.2 cell ⟨(election_ring_orientation_ENTIRE_primitive_MIRROR_occupied_IFF_original _).mp both.1,
      (election_ring_orientation_ENTIRE_primitive_MIRROR_occupied_IFF_original _).mp both.2⟩

def electionRMTRotationOrientedGraphWordMirror {V : Type} (permutation : LabelIso V V)
    {degree : Nat} (power : Fin degree) (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (letters : ElectionRMTRotationOrientedGraphWord permutation power frame) :
    ElectionRMTRotationOrientedGraphWord permutation power frame :=
  ⟨fun cell=>electionRMTRingPrimitiveMirror (letters.val cell),
    election_ring_orientation_ENTIRE_actual_primitive_WORD_MIRROR_preserves_cyclic_hard_core_law letters.val letters.property.1,
    fun slot=>congrArg electionRMTRingPrimitiveMirror (letters.property.2 slot)⟩

theorem election_ring_orientation_ENTIRE_actual_rotation_WORD_MIRROR_TWICE
    {V : Type} (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (letters : ElectionRMTRotationOrientedGraphWord permutation power frame) :
    electionRMTRotationOrientedGraphWordMirror permutation power frame
      (electionRMTRotationOrientedGraphWordMirror permutation power frame letters)=letters := by
  apply Subtype.ext
  funext cell
  exact election_ring_orientation_ENTIRE_literal_primitive_MIRROR_TWICE (letters.val cell)

/-- Pole exchange on the ONE actual returned original GRAPH, preserving
its SAME private return map and accumulated original pole parity. -/
noncomputable def electionRMTSignedReturnedGraphPoleSwap {V : Type} (permutation : LabelIso V V)
    {degree : Nat} (phase : Fin degree×Bool) (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation phase frame)
    (graph : ElectionRMTSignedGammaReturnedGraph permutation phase frame orbit) :
    ElectionRMTSignedGammaReturnedGraph permutation phase frame orbit := by
  let matching:=electionRMTSignedGammaReturnMatching permutation phase frame
  let indices:=electionRMTCyclicGammaSlotListing frame.val.snd
  let parity:=electionRMTGammaOrbitReturnPoleParity indices matching.slots matching.exchange orbit
  let returned:=electionRMTGammaOrbitReturnPrivateLabels indices matching.slots (ElectionRMTCyclicGammaCell frame.val.snd) matching.privateLabels orbit
  have fixed : electionRMTFactorAction parity returned graph.val=graph.val :=
    Subtype.ext ((election_rmt_action_ENTIRE_factor_actual_graph _ _ _).trans graph.property)
  have swapped : electionRMTFactorAction parity returned (electionSPSeriesFactorPoleSwap graph.val)=
      electionSPSeriesFactorPoleSwap graph.val :=
    (election_ring_orientation_ENTIRE_actual_Gamma_pole_swap_COMMUTES_full_GRAPH_factor_action parity returned graph.val).symm.trans
      (congrArg electionSPSeriesFactorPoleSwap fixed)
  exact ⟨electionSPSeriesFactorPoleSwap graph.val,
    (election_rmt_action_ENTIRE_factor_actual_graph _ _ _).symm.trans (congrArg Subtype.val swapped)⟩

theorem election_ring_orientation_ENTIRE_actual_returned_GRAPH_POLE_SWAP_TWICE
    {V : Type} (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation phase frame)
    (graph : ElectionRMTSignedGammaReturnedGraph permutation phase frame orbit) :
    electionRMTSignedReturnedGraphPoleSwap permutation phase frame orbit
      (electionRMTSignedReturnedGraphPoleSwap permutation phase frame orbit graph)=graph := by
  apply Subtype.ext
  exact election_sp_reversal_section_ENTIRE_pole_swap_twice graph.val

theorem election_ring_orientation_ENTIRE_actual_returned_GRAPH_MIRROR_keeps_closing_gauge_and_private_stock
    {V : Type} (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation (power,false) frame)
    (graph : ElectionRMTSignedGammaReturnedGraph permutation (power,false) frame orbit) :
    electionRMTRotationReturnedGraphNormalizedFactor permutation power frame orbit
      (electionRMTSignedReturnedGraphPoleSwap permutation (power,false) frame orbit graph)=
      electionSPSeriesFactorPoleSwap (electionRMTRotationReturnedGraphNormalizedFactor permutation power frame orbit graph) := by
  unfold electionRMTRotationReturnedGraphNormalizedFactor
  split <;> rfl

noncomputable def electionRMTRotationReturnedGraphClassCellMirror {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (letters : ElectionRMTRotationOrientedGraphWord permutation power frame)
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation (power,false) frame)
    (graph : ElectionRMTRotationIndependentReturnedGraphClassCell permutation power frame letters orbit) :
    ElectionRMTRotationIndependentReturnedGraphClassCell permutation power frame
      (electionRMTRotationOrientedGraphWordMirror permutation power frame letters) orbit := by
  refine ⟨electionRMTSignedReturnedGraphPoleSwap permutation (power,false) frame orbit graph.val,?_⟩
  rw [election_ring_orientation_ENTIRE_actual_returned_GRAPH_MIRROR_keeps_closing_gauge_and_private_stock]
  exact election_ring_orientation_ENTIRE_actual_original_Gamma_GRAPH_pole_swap_MIRRORS_ALL_primitive_classes
    (electionRMTCyclicGammaCellListing (ordinaryTwoMarkListing vertices frame.val.fst.val.fst frame.val.fst.val.snd)
      frame.val.snd (permutationOrbitRepresentative (electionRMTSignedGammaReturnMatching permutation (power,false) frame).slots orbit))
    (electionRMTRotationReturnedGraphNormalizedFactor permutation power frame orbit graph.val)
    (letters.val ((electionRMTGammaClosingFirstRoster frame.val.snd).forward
      (permutationOrbitRepresentative (electionRMTSignedGammaReturnMatching permutation (power,false) frame).slots orbit))) graph.property

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Actual GRAPH involution at the SAME frame and rotation phase. Every
private return/profile is fixed; only the original Gamma pole incidences
are exchanged, and the opposite oriented class word is DERIVED. -/
noncomputable def electionRMTRotationIndependentReturnedDataMirror {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (data : ElectionRMTRotationIndependentReturnedGraphData permutation power frame) :
    ElectionRMTRotationIndependentReturnedGraphData permutation power frame :=
  ⟨electionRMTRotationOrientedGraphWordMirror permutation power frame data.fst,
    fun orbit=>electionRMTRotationReturnedGraphClassCellMirror vertices permutation power frame data.fst orbit (data.snd orbit)⟩

theorem election_ring_orientation_ENTIRE_actual_returned_GRAPH_product_MIRROR_TWICE
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (data : ElectionRMTRotationIndependentReturnedGraphData permutation power frame) :
    electionRMTRotationIndependentReturnedDataMirror vertices permutation power frame
      (electionRMTRotationIndependentReturnedDataMirror vertices permutation power frame data)=data := by
  have same:=election_ring_orientation_ENTIRE_actual_rotation_WORD_MIRROR_TWICE permutation power frame data.fst
  have transport : ∀ (first second : ElectionRMTRotationOrientedGraphWord permutation power frame) (equal : first=second)
      (left : (orbit : ElectionRMTSignedGammaReturnOrbit permutation (power,false) frame)→ElectionRMTRotationIndependentReturnedGraphClassCell permutation power frame first orbit)
      (right : (orbit : ElectionRMTSignedGammaReturnOrbit permutation (power,false) frame)→ElectionRMTRotationIndependentReturnedGraphClassCell permutation power frame second orbit),
      (∀ orbit,(left orbit).val=(right orbit).val)→HEq left right := by
    intro first second equal left right values
    cases equal
    apply heq_of_eq
    funext orbit
    exact Subtype.ext (values orbit)
  apply Sigma.ext same
  apply transport _ _ same
  intro orbit
  exact election_ring_orientation_ENTIRE_actual_returned_GRAPH_POLE_SWAP_TWICE permutation (power,false) frame orbit (data.snd orbit).val

def ElectionRMTRotationReturnedDataForward {V : Type} (permutation : LabelIso V V)
    {degree : Nat} (power : Fin degree) (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (data : ElectionRMTRotationIndependentReturnedGraphData permutation power frame) : Prop :=
  ∀ cell,(data.fst.val cell).val∈[.rap,.c,.e]

abbrev ElectionRMTRotationForwardReturnedGraphData {V : Type} (permutation : LabelIso V V)
    {degree : Nat} (power : Fin degree) (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false)) :=
  {data : ElectionRMTRotationIndependentReturnedGraphData permutation power frame //
    ElectionRMTRotationReturnedDataForward permutation power frame data}

/-- Exactly ONE common orientation occurs on a genuine independent
returned graph family. Its actual graph involution exchanges the two;
the disjointness is derived from the complete cyclic hard-core law. -/
theorem election_ring_orientation_ENTIRE_actual_returned_GRAPH_MIRROR_forward_IFF_NOT_original_forward
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (data : ElectionRMTRotationIndependentReturnedGraphData permutation power frame) :
    ElectionRMTRotationReturnedDataForward permutation power frame
      (electionRMTRotationIndependentReturnedDataMirror vertices permutation power frame data)↔
      ¬ElectionRMTRotationReturnedDataForward permutation power frame data := by
  have disjoint:=election_ring_orientation_ENTIRE_two_cyclic_hard_core_orientations_ARE_DISJOINT data.fst.val data.fst.property.1.2
  constructor
  · intro reflected original
    apply disjoint
    refine ⟨original,fun cell=>?_⟩
    exact (election_ring_orientation_ENTIRE_primitive_MIRROR_forward_IFF_backward _).mp (reflected cell)
  · intro notForward
    have backward : ∀ cell,(data.fst.val cell).val∈[.rbp,.d,.e] :=
      data.fst.property.1.1.elim (fun forward=>False.elim (notForward forward)) id
    intro cell
    exact (election_ring_orientation_ENTIRE_primitive_MIRROR_forward_IFF_backward _).mpr (backward cell)

/-- BOTH actual returned-GRAPH family / forward-oriented original GRAPH
family plus one bit inverse maps. No equality of scalar character weights
is assumed, and the original frame/private returns remain unchanged. -/
noncomputable def electionRMTRotationActualTwoOrientationGraphLabels {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false)) :
    LabelIso (ElectionRMTRotationIndependentReturnedGraphData permutation power frame)
      ((ElectionRMTRotationForwardReturnedGraphData permutation power frame)×Bool) where
  forward data:=if forward : ElectionRMTRotationReturnedDataForward permutation power frame data then (⟨data,forward⟩,false)
    else (⟨electionRMTRotationIndependentReturnedDataMirror vertices permutation power frame data,
      (election_ring_orientation_ENTIRE_actual_returned_GRAPH_MIRROR_forward_IFF_NOT_original_forward vertices permutation power frame data).mpr forward⟩,true)
  backward data:=if data.snd then electionRMTRotationIndependentReturnedDataMirror vertices permutation power frame data.fst.val else data.fst.val
  left_inverse data:=by
    by_cases forward : ElectionRMTRotationReturnedDataForward permutation power frame data
    · simp [forward]
    · simp [forward,election_ring_orientation_ENTIRE_actual_returned_GRAPH_product_MIRROR_TWICE]
  right_inverse data:=by
    rcases data with ⟨⟨data,forward⟩,sign⟩
    cases sign with
    | false=>simp [forward]
    | true=>
      have notForward : ¬ElectionRMTRotationReturnedDataForward permutation power frame
          (electionRMTRotationIndependentReturnedDataMirror vertices permutation power frame data) :=
        fun bad=>(election_ring_orientation_ENTIRE_actual_returned_GRAPH_MIRROR_forward_IFF_NOT_original_forward
          vertices permutation power frame data).mp bad forward
      simp [notForward,election_ring_orientation_ENTIRE_actual_returned_GRAPH_product_MIRROR_TWICE]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

abbrev ElectionRMTRotationForwardOrientedGraphWord {V : Type} (permutation : LabelIso V V)
    {degree : Nat} (power : Fin degree) (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false)) :=
  {letters : ElectionRMTRotationOrientedGraphWord permutation power frame //
    ∀ cell,(letters.val cell).val∈[.rap,.c,.e]}

noncomputable def electionRMTRotationForwardOrientedGraphWordListing {V : Type} (permutation : LabelIso V V)
    {degree : Nat} (power : Fin degree) (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false)) :
    FiniteListing (ElectionRMTRotationForwardOrientedGraphWord permutation power frame) :=
  subtypeListing (electionRMTRotationOrientedGraphWordListing permutation power frame)
    (fun letters=>∀ cell,(letters.val cell).val∈[.rap,.c,.e])

noncomputable def electionRMTRotationForwardReturnedGraphDataListing {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false)) :
    FiniteListing (ElectionRMTRotationForwardReturnedGraphData permutation power frame) :=
  subtypeListing (electionRMTRotationIndependentReturnedGraphDataListing vertices permutation power frame)
    (ElectionRMTRotationReturnedDataForward permutation power frame)

/-- The forward orientation is a restriction of the independent WORD
only. EVERY returned original graph cell remains independent. -/
def electionRMTRotationForwardReturnedDataWordProductLabels {V : Type} (permutation : LabelIso V V)
    {degree : Nat} (power : Fin degree) (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false)) :
    LabelIso (ElectionRMTRotationForwardReturnedGraphData permutation power frame)
      (Sigma (fun letters : ElectionRMTRotationForwardOrientedGraphWord permutation power frame=>
        (orbit : ElectionRMTSignedGammaReturnOrbit permutation (power,false) frame)→
          ElectionRMTRotationIndependentReturnedGraphClassCell permutation power frame letters.val orbit)) :=
  electionRMTOpenDegreeSigmaLabels (fun letters : ElectionRMTRotationOrientedGraphWord permutation power frame=>
    ∀ cell,(letters.val cell).val∈[.rap,.c,.e])

noncomputable def electionRMTRotationForwardReturnedWordProductListing {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false)) :=
  sigmaListing (electionRMTRotationForwardOrientedGraphWordListing permutation power frame) (fun letters=>
    generalPiListing (electionRMTSignedGammaReturnOrbitListing permutation (power,false) frame)
      (electionRMTRotationIndependentReturnedGraphClassCellListing vertices permutation power frame letters.val))

theorem election_ring_orientation_ENTIRE_actual_FORWARD_returned_GRAPH_count_IS_independent_three_class_WORD_product
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false)) :
    finiteCardinality ⟨electionRMTRotationForwardReturnedGraphDataListing vertices permutation power frame⟩=
      ((electionRMTRotationForwardOrientedGraphWordListing permutation power frame).elements.map (fun letters=>
        ((electionRMTSignedGammaReturnOrbitListing permutation (power,false) frame).elements.map (fun orbit=>
          finiteCardinality ⟨electionRMTRotationIndependentReturnedGraphClassCellListing vertices permutation power frame letters.val orbit⟩)).prod)).sum := by
  let maps:=electionRMTRotationForwardReturnedDataWordProductLabels permutation power frame
  refine (cardinality_bijection _ ⟨electionRMTRotationForwardReturnedWordProductListing vertices permutation power frame⟩
    maps.forward maps.backward maps.left_inverse maps.right_inverse).trans ?_
  rw [cardinality_sigma (electionRMTRotationForwardOrientedGraphWordListing permutation power frame) (fun letters=>
    ⟨generalPiListing (electionRMTSignedGammaReturnOrbitListing permutation (power,false) frame)
      (electionRMTRotationIndependentReturnedGraphClassCellListing vertices permutation power frame letters.val)⟩)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro letters _
  exact cardinality_pi_general (electionRMTSignedGammaReturnOrbitListing permutation (power,false) frame)
    (fun orbit=>⟨electionRMTRotationIndependentReturnedGraphClassCellListing vertices permutation power frame letters.val orbit⟩) _

/-- The factor TWO is DERIVED from the actual original returned GRAPH
involution and BOTH inverse maps, with all private profiles fixed. -/
theorem election_ring_orientation_ENTIRE_actual_returned_GRAPH_count_IS_TWICE_forward_GRAPH_count
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false)) :
    finiteCardinality ⟨electionRMTRotationIndependentReturnedGraphDataListing vertices permutation power frame⟩=
      2*finiteCardinality ⟨electionRMTRotationForwardReturnedGraphDataListing vertices permutation power frame⟩ := by
  let maps:=electionRMTRotationActualTwoOrientationGraphLabels vertices permutation power frame
  let target:=productListing (electionRMTRotationForwardReturnedGraphDataListing vertices permutation power frame) boolListing
  have first:=cardinality_bijection
    ⟨electionRMTRotationIndependentReturnedGraphDataListing vertices permutation power frame⟩
    ⟨target⟩ maps.forward maps.backward maps.left_inverse maps.right_inverse
  have product:=cardinality_product ⟨electionRMTRotationForwardReturnedGraphDataListing vertices permutation power frame⟩ ⟨boolListing⟩ ⟨target⟩
  have bits : finiteCardinality ⟨boolListing⟩=2:=cardinality_from_listing _ boolListing
  exact first.trans (product.trans (by rw [bits,Nat.mul_comm]))

abbrev ElectionRMTRotationForwardWholeSourceData {V : Type} (permutation : LabelIso V V)
    (degree : Nat) (power : Fin degree) :=
  Sigma (fun frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false)=>
    ElectionRMTRotationForwardReturnedGraphData permutation power frame)

/-- BOTH ENTIRE original SOURCE/forward original returned-GRAPH product
plus one orientation bit maps. The frame and actual private monodromies
are fixed by the pairing; no scalar symmetry hypothesis is used. -/
noncomputable def electionRMTRotationWholeOriginalSourceForwardGraphOrientationLabels {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (degree : Nat) (power : Fin degree) :
    LabelIso (ElectionRMTCompensatedFixedRSource vertices permutation degree (power,false))
      ((ElectionRMTRotationForwardWholeSourceData permutation degree power)×Bool) :=
  ((electionRMTRotationOriginalSourceIndependentReturnedGraphLabels vertices permutation degree power).trans
    (fiberwiseLabelIso (electionRMTRotationActualTwoOrientationGraphLabels vertices permutation power))).trans
      (show LabelIso
        (Sigma (fun frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false)=>
          (ElectionRMTRotationForwardReturnedGraphData permutation power frame)×Bool))
        ((ElectionRMTRotationForwardWholeSourceData permutation degree power)×Bool) from {
        forward data:=(⟨data.fst,data.snd.fst⟩,data.snd.snd)
        backward data:=⟨data.fst.fst,(data.fst.snd,data.snd)⟩
        left_inverse _:=rfl
        right_inverse _:=rfl })

noncomputable def electionRMTRotationForwardWholeSourceDataListing {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (degree : Nat) (power : Fin degree) :
    FiniteListing (ElectionRMTRotationForwardWholeSourceData permutation degree power) :=
  sigmaListing (electionRMTIndependentSignedPhysicalGammaFrameListing vertices permutation degree (power,false))
    (electionRMTRotationForwardReturnedGraphDataListing vertices permutation power)

theorem election_ring_orientation_ENTIRE_original_ROTATION_SOURCE_count_IS_TWICE_forward_GRAPH_count
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) (power : Fin degree) :
    finiteCardinality ⟨electionRMTCompensatedFixedRSourceListing vertices permutation degree (power,false)⟩=
      2*finiteCardinality ⟨electionRMTRotationForwardWholeSourceDataListing vertices permutation degree power⟩ := by
  let maps:=electionRMTRotationWholeOriginalSourceForwardGraphOrientationLabels vertices permutation degree power
  let target:=productListing (electionRMTRotationForwardWholeSourceDataListing vertices permutation degree power) boolListing
  have first:=cardinality_bijection
    ⟨electionRMTCompensatedFixedRSourceListing vertices permutation degree (power,false)⟩
    ⟨target⟩ maps.forward maps.backward maps.left_inverse maps.right_inverse
  have product:=cardinality_product ⟨electionRMTRotationForwardWholeSourceDataListing vertices permutation degree power⟩ ⟨boolListing⟩ ⟨target⟩
  have bits : finiteCardinality ⟨boolListing⟩=2:=cardinality_from_listing _ boolListing
  exact first.trans (product.trans (by rw [bits,Nat.mul_comm]))

/-- Cancel precisely the actual orientation factor TWO against the
original2*degree SOURCE multiplicity. ALL original physical graphs and
rotation phases remain, at every order and every physical permutation. -/
theorem election_ring_orientation_ENTIRE_original_FIXED_R_GRAPH_count_degree_EQUALS_all_forward_source_GRAPH_fibers
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) :
    degree*finiteCardinality ⟨electionRMTOriginalFixedMarkedRDegreeListing vertices permutation degree⟩=
      ((finListing degree).elements.map (fun power=>
        finiteCardinality ⟨electionRMTRotationForwardWholeSourceDataListing vertices permutation degree power⟩)).sum := by
  have original:=election_ring_reflection_ENTIRE_original_FIXED_R_count_IS_rotation_only_SOURCE_SUM vertices permutation degree
  have every:=congrArg List.sum (List.map_congr_left (fun power _=>
    election_ring_orientation_ENTIRE_original_ROTATION_SOURCE_count_IS_TWICE_forward_GRAPH_count vertices permutation degree power)
      (l:=(finListing degree).elements))
  have distribute : ∀ powers : List (Fin degree),
      (powers.map (fun power=>2*finiteCardinality ⟨electionRMTRotationForwardWholeSourceDataListing vertices permutation degree power⟩)).sum=
      2*(powers.map (fun power=>finiteCardinality ⟨electionRMTRotationForwardWholeSourceDataListing vertices permutation degree power⟩)).sum := by
    intro powers
    induction powers with
    | nil=>rfl
    | cons power powers ih=>simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]
  have twice:=original.symm.trans (every.trans (distribute _))
  rw [Nat.mul_assoc] at twice
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0<2) twice

/-- ALL-order original fixed-R graph count in the actual THREE forward
graph classes RAP/C/E. The orientation factor has been proved and cancelled;
the remaining original degree factor and actual return-cell products are
explicit. Character/phi/trace evaluation remains a separate obligation. -/
theorem election_ring_orientation_ENTIRE_original_FIXED_R_GRAPH_degree_count_IS_three_class_WORD_actual_return_GRAPH_products
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) :
    degree*finiteCardinality ⟨electionRMTOriginalFixedMarkedRDegreeListing vertices permutation degree⟩=
      ((finListing degree).elements.map (fun power=>
        ((electionRMTIndependentSignedPhysicalGammaFrameListing vertices permutation degree (power,false)).elements.map (fun frame=>
          ((electionRMTRotationForwardOrientedGraphWordListing permutation power frame).elements.map (fun letters=>
            ((electionRMTSignedGammaReturnOrbitListing permutation (power,false) frame).elements.map (fun orbit=>
              finiteCardinality ⟨electionRMTRotationIndependentReturnedGraphClassCellListing vertices permutation power frame letters.val orbit⟩)).prod)).sum)).sum)).sum := by
  refine (election_ring_orientation_ENTIRE_original_FIXED_R_GRAPH_count_degree_EQUALS_all_forward_source_GRAPH_fibers vertices permutation degree).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro power _
  rw [cardinality_sigma (electionRMTIndependentSignedPhysicalGammaFrameListing vertices permutation degree (power,false))
    (fun frame=>⟨electionRMTRotationForwardReturnedGraphDataListing vertices permutation power frame⟩)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro frame _
  exact election_ring_orientation_ENTIRE_actual_FORWARD_returned_GRAPH_count_IS_independent_three_class_WORD_product vertices permutation power frame

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- EVERY actual rotation orbit has ordinary pole return, derived from
the original physical closing gauge and its exact period. -/
theorem election_ring_character_ENTIRE_original_ROTATION_return_pole_parity_IS_FALSE
    {V : Type} (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation (power,false) frame) :
    electionRMTGammaOrbitReturnPoleParity (electionRMTCyclicGammaSlotListing frame.val.snd)
      (electionRMTSignedGammaReturnMatching permutation (power,false) frame).slots
      (electionRMTSignedGammaReturnMatching permutation (power,false) frame).exchange orbit=false :=
  election_rmt_word_action_ENTIRE_original_ALL_returned_Gamma_PHASE_PERIOD_mode permutation (power,false) frame orbit

/-- The same actual private return; normalization changes only the
two pole incidences and retains every original private physical vertex. -/
noncomputable def electionRMTRotationReturnedGraphOrdinaryNormalizedLabels
    {V : Type} (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation (power,false) frame) :
    let matching:=electionRMTSignedGammaReturnMatching permutation (power,false) frame
    let returned:=electionRMTGammaOrbitReturnPrivateLabels (electionRMTCyclicGammaSlotListing frame.val.snd)
      matching.slots (ElectionRMTCyclicGammaCell frame.val.snd) matching.privateLabels orbit
    LabelIso (ElectionRMTSignedGammaReturnedGraph permutation (power,false) frame orbit)
      {factor : ElectionSPTerminalIrreducibleFactor
          (ElectionRMTCyclicGammaCell frame.val.snd (permutationOrbitRepresentative matching.slots orbit)) //
        PermutationInvariant (electionPhysicalParallelInteriorLabels returned) factor.val} := by
  dsimp only
  let matching:=electionRMTSignedGammaReturnMatching permutation (power,false) frame
  let returned:=electionRMTGammaOrbitReturnPrivateLabels (electionRMTCyclicGammaSlotListing frame.val.snd)
    matching.slots (ElectionRMTCyclicGammaCell frame.val.snd) matching.privateLabels orbit
  let ordinary : LabelIso (ElectionRMTSignedGammaReturnedGraph permutation (power,false) frame orbit)
      {factor : ElectionSPTerminalIrreducibleFactor
          (ElectionRMTCyclicGammaCell frame.val.snd (permutationOrbitRepresentative matching.slots orbit)) //
        PermutationInvariant (electionPhysicalParallelInteriorLabels returned) factor.val} := {
    forward graph:=⟨graph.val,by
      have fixed:=(congrArg (fun mode=>transportedRelation (electionSPPhysicalPoleActionLabels mode returned) graph.val.val)
        (election_ring_character_ENTIRE_original_ROTATION_return_pole_parity_IS_FALSE permutation power frame orbit)).symm.trans graph.property
      exact (election_sp_section_ENTIRE_transport_fixed_IFF_covariance _ _).mp fixed⟩
    backward graph:=⟨graph.val,by
      rw [election_ring_character_ENTIRE_original_ROTATION_return_pole_parity_IS_FALSE]
      exact (election_sp_section_ENTIRE_transport_fixed_IFF_covariance _ _).mpr graph.property⟩
    left_inverse _:=rfl
    right_inverse _:=rfl }
  let gauge : LabelIso (ElectionRMTSignedGammaReturnedGraph permutation (power,false) frame orbit)
      (ElectionRMTSignedGammaReturnedGraph permutation (power,false) frame orbit) := {
    forward graph:=if ((electionRMTGammaClosingFirstRoster frame.val.snd).forward
      (permutationOrbitRepresentative matching.slots orbit)).val=0 then
        electionRMTSignedReturnedGraphPoleSwap permutation (power,false) frame orbit graph else graph
    backward graph:=if ((electionRMTGammaClosingFirstRoster frame.val.snd).forward
      (permutationOrbitRepresentative matching.slots orbit)).val=0 then
        electionRMTSignedReturnedGraphPoleSwap permutation (power,false) frame orbit graph else graph
    left_inverse graph:=by split <;> simp_all only [election_ring_orientation_ENTIRE_actual_returned_GRAPH_POLE_SWAP_TWICE]
    right_inverse graph:=by split <;> simp_all only [election_ring_orientation_ENTIRE_actual_returned_GRAPH_POLE_SWAP_TWICE] }
  exact gauge.trans ordinary

theorem election_ring_character_ENTIRE_actual_return_normalization_preserves_FULL_original_Gamma_GRAPH
    {V : Type} (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation (power,false) frame)
    (graph : ElectionRMTSignedGammaReturnedGraph permutation (power,false) frame orbit) :
    ((electionRMTRotationReturnedGraphOrdinaryNormalizedLabels permutation power frame orbit).forward graph).val=
      electionRMTRotationReturnedGraphNormalizedFactor permutation power frame orbit graph := by
  by_cases closing : ((electionRMTGammaClosingFirstRoster frame.val.snd).forward
    (permutationOrbitRepresentative (electionRMTSignedGammaReturnMatching permutation (power,false) frame).slots orbit)).val=0
  all_goals simp [electionRMTRotationReturnedGraphOrdinaryNormalizedLabels,
    electionRMTRotationReturnedGraphNormalizedFactor,closing,LabelIso.trans,electionRMTSignedReturnedGraphPoleSwap]

/-- BOTH actual original returned graph-class/previously protected
original classified A-body port maps, with the genuine private return.
No rooted attachments or source weight hypothesis are inserted. -/
noncomputable def electionRMTRotationReturnedGraphOriginalClassifiedBodyLabels
    {V : Type} (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (letters : ElectionRMTRotationOrientedGraphWord permutation power frame)
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation (power,false) frame) :
    let matching:=electionRMTSignedGammaReturnMatching permutation (power,false) frame
    let returned:=electionRMTGammaOrbitReturnPrivateLabels (electionRMTCyclicGammaSlotListing frame.val.snd)
      matching.slots (ElectionRMTCyclicGammaCell frame.val.snd) matching.privateLabels orbit
    let residual:=(letters.val ((electionRMTGammaClosingFirstRoster frame.val.snd).forward
      (permutationOrbitRepresentative matching.slots orbit))).val
    LabelIso (ElectionRMTRotationIndependentReturnedGraphClassCell permutation power frame letters orbit)
      (ElectionHeadClassifiedFixedAFactor returned residual) := by
  dsimp only
  refine restrictedLabelIso (electionRMTRotationReturnedGraphOrdinaryNormalizedLabels permutation power frame orbit) _ _ ?_
  intro graph
  rw [election_ring_character_ENTIRE_actual_return_normalization_preserves_FULL_original_Gamma_GRAPH]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionRMTRingClassifiedOriginalPABodyLabels
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso (ElectionHeadClassifiedFixedAFactor labels .rap) (ElectionOriginalPAFixedGraph labels) where
  forward graph:=⟨⟨graph.val.val,
    (election_oneway_ports_ENTIRE_irreducible_native_BASE_TAG_IFF_original_PRIMITIVE_RESIDUAL
      false vertices graph.val.val.val graph.val.val.property.2.1 graph.val.val.property.2.2).mpr graph.property⟩,
    (election_sp_section_ENTIRE_transport_fixed_IFF_covariance _ _).mpr graph.val.property⟩
  backward graph:=⟨⟨graph.val.val,
    (election_sp_section_ENTIRE_transport_fixed_IFF_covariance _ _).mp graph.property⟩,
    (election_oneway_ports_ENTIRE_irreducible_native_BASE_TAG_IFF_original_PRIMITIVE_RESIDUAL
      false vertices graph.val.val.val graph.val.val.property.2.1 graph.val.val.property.2.2).mp graph.val.property⟩
  left_inverse _:=rfl
  right_inverse _:=rfl

/-- The three ORIGINAL forward body character sources. The domain is
exactly RAP/C/E. C/E use the original genuine nonbare P source plus
literal ONE, whose actual bare graph stock is proved separately. -/
noncomputable def electionRMTRingOriginalForwardBodyCharacterSource
    (residual : {residual : ElectionOriginalElevenResidual // residual∈[.rap,.c,.e]})
    (bound : Nat) : ElectionRationalCycleTable :=
  if residual.val=.rap then electionNetworkOriginalPABareSourceIndex false bound
  else if residual.val=.c then electionRationalCycleAdd bound
    [electionNetworkOriginalCDEBareSourceIndex ⟨10,by simp⟩ false bound,electionRationalCycleOne]
  else electionRationalCycleAdd bound
    [electionNetworkOriginalCDEBareSourceIndex ⟨14,by simp⟩ false bound,electionRationalCycleOne]

/-- Actual promoted original C/D/E BODY graphs, INCLUDING the bare
pole seed, have the genuine literal nonbare P plus ONE source count.
The body stock, private action and complete centralizer remain intact. -/
theorem election_ring_character_ENTIRE_original_promoted_CDE_BODY_GRAPH_count_IS_genuine_P_plus_ONE
    {U : Type} (classTag : ElectionOriginalCDEParallelTag) (vertices : FiniteListing U)
    (labels : LabelIso U U) (bound : Nat) (within : vertices.elements.length≤bound) :
    (electionOriginalCDEAllParallelFixedGraphListing classTag vertices labels).elements.length=
      (electionRationalCycleGet (electionRationalCycleAdd bound
        [electionNetworkOriginalCDEBareSourceIndex classTag false bound,electionRationalCycleOne])
        (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels))*
          (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels) : Rat)).floor.toNat := by
  let maps:=electionNetworkOriginalCDEPromotionBodyCaseLabels classTag false vertices labels
  have total : (electionOriginalCDEAllParallelFixedGraphListing classTag vertices labels).elements.length=
      (electionNetworkOriginalCDEBodyGraphListing classTag false vertices labels).elements.length+
        (electionNetworkCDEPromotionSeedStockListing false U).elements.length := by
    have counts:=bijection_listing_length (electionNetworkOriginalCDEPromotionBodyGraphListing classTag false vertices labels)
      (sumListing (electionNetworkOriginalCDEBodyGraphListing classTag false vertices labels)
        (electionNetworkCDEPromotionSeedStockListing false U)) maps.forward maps.backward maps.left_inverse maps.right_inverse
    simpa only [ElectionNetworkOriginalCDEPromotionBodyGraph,electionNetworkOriginalCDEPromotionBodyGraphListing,
      sumListing,List.length_append,List.length_map] using counts
  have value : electionRationalCycleGet (electionRationalCycleAdd bound
      [electionNetworkOriginalCDEBareSourceIndex classTag false bound,electionRationalCycleOne])
        (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels))=
      mkRat ((electionOriginalCDEAllParallelFixedGraphListing classTag vertices labels).elements.length : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels)) := by
    rw [election_rational_cycle_ENTIRE_add_get bound _ (by
      intro table member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl
      · exact (election_network_CDE_body_ENTIRE_BOTH_literal_SOURCE_unique_ordered_positive_bounded classTag false bound).1
      · exact election_rational_cycle_ENTIRE_one_unique)
      _,ite_eq_left (show (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels)).sum≤bound by
        rw [unrestricted_profile_word_weight,actual_permutation_numeric_profile_weight];exact within)]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
    rw [election_network_CDE_body_ENTIRE_BOTH_actual_PHYSICAL_GRAPH_count_IS_literal_BARE_SOURCE_getter classTag false vertices labels bound within]
    have seed:=election_CDE_promotion_ENTIRE_BOTH_actual_PHYSICAL_seed_STOCK_count_IS_literal_ONE_column false vertices labels
    change electionRationalCycleGet electionRationalCycleOne _=_ at seed
    rw [seed,←mk_rat_common_den_add _ _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),←Int.natCast_add,←total]
  rw [value,election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),
    Rat.floor_intCast,Int.toNat_natCast]

/-- No character-weight hypothesis: EACH original forward classified
BODY graph count is derived from its protected genuine source operator
on EVERY actual private stock/action and containing cutoff. -/
theorem election_ring_character_ENTIRE_original_FORWARD_BODY_GRAPH_count_IS_genuine_SOURCE
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U)
    (residual : {residual : ElectionOriginalElevenResidual // residual∈[.rap,.c,.e]})
    (bound : Nat) (within : vertices.elements.length≤bound) :
    (electionHeadClassifiedFixedAFactorListing vertices labels residual.val).elements.length=
      (electionRationalCycleGet (electionRMTRingOriginalForwardBodyCharacterSource residual bound)
        (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels))*
          (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels) : Rat)).floor.toNat := by
  rcases residual with ⟨residual,allowed⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
  rcases allowed with rfl|rfl|rfl
  all_goals simp only [electionRMTRingOriginalForwardBodyCharacterSource,reduceCtorEq,ite_true,ite_false]
  · let maps:=electionRMTRingClassifiedOriginalPABodyLabels vertices labels
    have count:=bijection_listing_length (electionHeadClassifiedFixedAFactorListing vertices labels .rap)
      (electionNetworkOriginalPABodyGraphListing false vertices labels) maps.forward maps.backward maps.left_inverse maps.right_inverse
    exact count.trans (election_network_PA_source_ENTIRE_BOTH_actual_PHYSICAL_BODY_GRAPH_count_IS_literal_BARE_SOURCE_native_INTEGER
      false vertices labels bound within)
  · have count:=(election_head_local_body_ENTIRE_BOTH_original_CDE_A_body_GRAPH_count_IS_classified_fixed_A
      ⟨10,by simp⟩ vertices labels).symm
    exact count.trans (election_ring_character_ENTIRE_original_promoted_CDE_BODY_GRAPH_count_IS_genuine_P_plus_ONE
      ⟨10,by simp⟩ vertices labels bound within)
  · have count:=(election_head_local_body_ENTIRE_BOTH_original_CDE_A_body_GRAPH_count_IS_classified_fixed_A
      ⟨14,by simp⟩ vertices labels).symm
    exact count.trans (election_ring_character_ENTIRE_original_promoted_CDE_BODY_GRAPH_count_IS_genuine_P_plus_ONE
      ⟨14,by simp⟩ vertices labels bound within)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- An actual private Gamma stock is bounded by the ORIGINAL physical
vertex stock, using its genuine embedding and BOTH original poles. -/
theorem election_ring_character_ENTIRE_actual_private_Gamma_stock_fits_ORIGINAL_order
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat}
    (power : Fin degree) (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (slot : ElectionRMTCyclicGammaSlot frame.val.snd) :
    (electionRMTCyclicGammaCellListing
      (ordinaryTwoMarkListing vertices frame.val.fst.val.fst frame.val.fst.val.snd) frame.val.snd slot).elements.length≤
      vertices.elements.length := by
  let ordinary:=ordinaryTwoMarkListing vertices frame.val.fst.val.fst frame.val.fst.val.snd
  let points:=electionRMTCyclicGammaCellListing ordinary frame.val.snd slot
  have embedding:=cardinality_injection ⟨sumListing (finListing 2) points⟩ ⟨sumListing (finListing 2) ordinary⟩
    (electionRMTCyclicGammaEmbedding frame.val.snd slot)
    (election_rmt_gamma_cells_ENTIRE_EVERY_slot_embedding_injective frame.val.snd slot)
  rw [cardinality_from_listing _ (sumListing (finListing 2) points),
    cardinality_from_listing _ (sumListing (finListing 2) ordinary)] at embedding
  simp only [sumListing,List.length_append,List.length_map,finListing] at embedding
  have size:=two_header_marked_size vertices frame.val.fst.val.fst frame.val.fst.val.snd frame.val.fst.property
  change points.elements.length≤vertices.elements.length
  change vertices.elements.length=2+ordinary.elements.length at size
  omega

noncomputable def electionRMTRotationForwardOriginalBodyResidual {V : Type} (permutation : LabelIso V V) {degree : Nat}
    (power : Fin degree) (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (letters : ElectionRMTRotationForwardOrientedGraphWord permutation power frame)
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation (power,false) frame) :
    {residual : ElectionOriginalElevenResidual // residual∈[.rap,.c,.e]} :=
  ⟨(letters.val.val ((electionRMTGammaClosingFirstRoster frame.val.snd).forward
    (permutationOrbitRepresentative (electionRMTSignedGammaReturnMatching permutation (power,false) frame).slots orbit))).val,
    letters.property _⟩

/-- EVERY actual original returned graph-class cell equals its genuine
original bare A source on its REAL owner-histogram MATRIX profile. The
original order supplies the cutoff; the FULL centralizer is retained.
The source includes the genuine C/E bare seed, not an edgeless Gamma. -/
theorem election_ring_character_ENTIRE_actual_returned_FORWARD_GRAPH_cell_IS_genuine_original_BODY_SOURCE_MATRIX_column
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat}
    (power : Fin degree) (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (letters : ElectionRMTRotationForwardOrientedGraphWord permutation power frame)
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation (power,false) frame)
    (bound : Nat) (within : vertices.elements.length≤bound) :
    finiteCardinality ⟨electionRMTRotationIndependentReturnedGraphClassCellListing vertices permutation power frame letters.val orbit⟩=
      (electionRationalCycleGet (electionRMTRingOriginalForwardBodyCharacterSource
        (electionRMTRotationForwardOriginalBodyResidual permutation power frame letters orbit) bound)
        (unrestrictedCycleProfileWord (electionRMTSignedGammaLiteralHistogramColumnProfile vertices permutation (power,false) frame orbit))*
          (numericCycleCentralizerFactor (electionRMTSignedGammaLiteralHistogramColumnProfile vertices permutation (power,false) frame orbit) : Rat)).floor.toNat := by
  let matching:=electionRMTSignedGammaReturnMatching permutation (power,false) frame
  let points:=electionRMTCyclicGammaCellListing
    (ordinaryTwoMarkListing vertices frame.val.fst.val.fst frame.val.fst.val.snd) frame.val.snd
    (permutationOrbitRepresentative matching.slots orbit)
  let returned:=electionRMTGammaOrbitReturnPrivateLabels (electionRMTCyclicGammaSlotListing frame.val.snd)
    matching.slots (ElectionRMTCyclicGammaCell frame.val.snd) matching.privateLabels orbit
  let residual:=electionRMTRotationForwardOriginalBodyResidual permutation power frame letters orbit
  let maps:=electionRMTRotationReturnedGraphOriginalClassifiedBodyLabels permutation power frame letters.val orbit
  have first:=bijection_listing_length
    (electionRMTRotationIndependentReturnedGraphClassCellListing vertices permutation power frame letters.val orbit)
    (electionHeadClassifiedFixedAFactorListing points returned residual.val)
    maps.forward maps.backward maps.left_inverse maps.right_inverse
  have count:=election_ring_character_ENTIRE_original_FORWARD_BODY_GRAPH_count_IS_genuine_SOURCE
    points returned residual bound
    (Nat.le_trans (election_ring_character_ENTIRE_actual_private_Gamma_stock_fits_ORIGINAL_order vertices permutation power frame _) within)
  have inventory : (actualPermutationNumericProfile points returned).multiplicity=
      (electionRMTSignedGammaLiteralHistogramColumnProfile vertices permutation (power,false) frame orbit).multiplicity :=
    (election_rmt_roster_histogram_ENTIRE_original_Gamma_inventory_IS_actual_HISTOGRAM_column vertices permutation (power,false) frame orbit).trans
      (congrArg NumericCycleProfile.multiplicity
        (election_rmt_literal_matrix_ENTIRE_actual_Gamma_PROFILE_IS_literal_MATRIX_COLUMN vertices permutation (power,false) frame orbit))
  rw [ggf_profile_word_inventory_equal _ _ inventory,numeric_centralizer_factor_profile_invariant _ _ inventory] at count
  exact (cardinality_from_listing _ (electionRMTRotationIndependentReturnedGraphClassCellListing vertices permutation power frame letters.val orbit)).trans
    (first.trans count)

/-- ALL-order SAME original fixed-R graph count in the actual genuine
RAP/C/E body CHARACTER SOURCE operators on the REAL physical owner-matrix
return columns. No source weight or desired grammar is assumed. The
original degree factor, whole fixed-frame sum and actual cyclic word law
remain explicit; rooted substitution and phi/trace are later joins. -/
theorem election_ring_character_ENTIRE_original_FIXED_R_GRAPH_degree_count_IS_genuine_original_BODY_SOURCE_matrix_products
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (degree bound : Nat)
    (within : vertices.elements.length≤bound) :
    degree*finiteCardinality ⟨electionRMTOriginalFixedMarkedRDegreeListing vertices permutation degree⟩=
      ((finListing degree).elements.map (fun power=>
        ((electionRMTIndependentSignedPhysicalGammaFrameListing vertices permutation degree (power,false)).elements.map (fun frame=>
          ((electionRMTRotationForwardOrientedGraphWordListing permutation power frame).elements.map (fun letters=>
            ((electionRMTSignedGammaReturnOrbitListing permutation (power,false) frame).elements.map (fun orbit=>
              (electionRationalCycleGet (electionRMTRingOriginalForwardBodyCharacterSource
                (electionRMTRotationForwardOriginalBodyResidual permutation power frame letters orbit) bound)
                (unrestrictedCycleProfileWord (electionRMTSignedGammaLiteralHistogramColumnProfile vertices permutation (power,false) frame orbit))*
                  (numericCycleCentralizerFactor (electionRMTSignedGammaLiteralHistogramColumnProfile vertices permutation (power,false) frame orbit) : Rat)).floor.toNat)).prod)).sum)).sum)).sum := by
  refine (election_ring_orientation_ENTIRE_original_FIXED_R_GRAPH_degree_count_IS_three_class_WORD_actual_return_GRAPH_products vertices permutation degree).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro power _
  apply congrArg List.sum
  apply List.map_congr_left
  intro frame _
  apply congrArg List.sum
  apply List.map_congr_left
  intro letters _
  apply congrArg List.prod
  apply List.map_congr_left
  intro orbit _
  exact election_ring_character_ENTIRE_actual_returned_FORWARD_GRAPH_cell_IS_genuine_original_BODY_SOURCE_MATRIX_column
    vertices permutation power frame letters orbit bound within

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_trace_ENTIRE_covariant_word_constant_on_actual_return_ORBIT
    {I A : Type} (slots : LabelIso I I)
    (word : {word : I→A // ∀ i,word (slots.forward i)=word i})
    {a b : I} (same : SamePermutationOrbit slots a b) : word.val a=word.val b := by
  induction same with
  | refl=>rfl
  | @tail c d before step ih=>
    rcases step with next|previous
    · exact ih.trans ((congrArg word.val next).trans (word.property c)).symm
    · exact ih.trans ((congrArg word.val previous).trans (word.property d))

def electionRMTRingCovariantWordActualOrbitLabels {I A : Type} (slots : LabelIso I I) :
    LabelIso {word : I→A // ∀ i,word (slots.forward i)=word i} (PermutationOrbit slots→A) where
  forward word:=Quotient.lift word.val (fun _ _ same=>
    election_ring_trace_ENTIRE_covariant_word_constant_on_actual_return_ORBIT slots word same)
  backward word:=⟨fun i=>word (permutationOrbitOf slots i),
    fun i=>congrArg word (permutation_orbit_forward slots i)⟩
  left_inverse _:=Subtype.ext rfl
  right_inverse word:=by
    funext orbit
    induction orbit using Quotient.inductionOn with
    | h _=>rfl

theorem election_ring_trace_ENTIRE_original_WORD_next_IS_actual_cyclic_permutation
    {n : Nat} (cell : Fin (n+2)) :
    electionRMTCyclicWordNext cell=(cyclicPermutation (n+2) (by omega)).forward cell := by
  apply Fin.ext
  rw [cyclic_permutation_value]
  unfold electionRMTCyclicWordNext
  split
  · exact (Nat.mod_eq_of_lt (by assumption)).symm
  · have last : cell.val+1=n+2:=by have bound:=cell.isLt;omega
    simp only [last,Nat.mod_self]

/-- Actual cyclic successor on the original PHYSICAL Gamma slots,
through the already protected closing-first roster, including closing once. -/
noncomputable def electionRMTRingActualSlotSuccessor {U : Type} (frame : ElectionRMTCyclicGammaFrame U) :
    LabelIso (ElectionRMTCyclicGammaSlot frame) (ElectionRMTCyclicGammaSlot frame) :=
  ((electionRMTGammaClosingFirstRoster frame).trans
    (cyclicPermutation ((electionSPSeriesAllocationFlat frame.snd.val).fst+2) (by omega))).trans
      (electionRMTGammaClosingFirstRoster frame).symm

theorem election_ring_trace_ENTIRE_actual_slot_successor_HAS_original_roster_coordinates
    {U : Type} (frame : ElectionRMTCyclicGammaFrame U) (slot : ElectionRMTCyclicGammaSlot frame) :
    (electionRMTGammaClosingFirstRoster frame).forward ((electionRMTRingActualSlotSuccessor frame).forward slot)=
      (cyclicPermutation ((electionSPSeriesAllocationFlat frame.snd.val).fst+2) (by omega)).forward
        ((electionRMTGammaClosingFirstRoster frame).forward slot) :=
  (electionRMTGammaClosingFirstRoster frame).right_inverse _

/-- Successor COMMUTES with the actual compensated rotation matching.
This is derived from its real inverse-phase action, not a quotient-cycle
or desired grammar hypothesis. -/
theorem election_ring_trace_ENTIRE_actual_slot_successor_COMMUTES_original_rotation
    {V : Type} (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (slot : ElectionRMTCyclicGammaSlot frame.val.snd) :
    (electionRMTRingActualSlotSuccessor frame.val.snd).forward
        ((electionRMTSignedGammaReturnMatching permutation (power,false) frame).slots.forward slot)=
      (electionRMTSignedGammaReturnMatching permutation (power,false) frame).slots.forward
        ((electionRMTRingActualSlotSuccessor frame.val.snd).forward slot) := by
  apply label_iso_injective (electionRMTGammaClosingFirstRoster frame.val.snd)
  rw [election_ring_trace_ENTIRE_actual_slot_successor_HAS_original_roster_coordinates,
    election_rmt_roster_histogram_ENTIRE_original_matching_slots_CONJUGATE_literal_owner,
    election_rmt_roster_histogram_ENTIRE_original_matching_slots_CONJUGATE_literal_owner,
    election_ring_trace_ENTIRE_actual_slot_successor_HAS_original_roster_coordinates]
  exact (label_power_commutes _ _ _).symm

/-- The ORIGINAL successor descends to the actual returned graph slots.
No Gamma stock is split into repeated copies of its orbit period. -/
noncomputable def electionRMTRingActualReturnOrbitSuccessor {V : Type} (permutation : LabelIso V V)
    {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false)) :
    LabelIso (ElectionRMTSignedGammaReturnOrbit permutation (power,false) frame)
      (ElectionRMTSignedGammaReturnOrbit permutation (power,false) frame) :=
  equivariantOrbitLabels (electionRMTRingActualSlotSuccessor frame.val.snd)
    (electionRMTSignedGammaReturnMatching permutation (power,false) frame).slots
    (electionRMTSignedGammaReturnMatching permutation (power,false) frame).slots
    (election_ring_trace_ENTIRE_actual_slot_successor_COMMUTES_original_rotation permutation power frame)

/-- EVERY actual returned slot lies on ONE successor cycle, at EVERY
original rotation phase. Singleton quotient cycles are retained. -/
theorem election_ring_trace_ENTIRE_actual_return_ORBIT_successor_IS_single_cycle
    {V : Type} (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (first last : ElectionRMTSignedGammaReturnOrbit permutation (power,false) frame) :
    SamePermutationOrbit (electionRMTRingActualReturnOrbitSuccessor permutation power frame) first last := by
  induction first using Quotient.inductionOn with
  | h first=>
    induction last using Quotient.inductionOn with
    | h last=>
      let roster:=electionRMTGammaClosingFirstRoster frame.val.snd
      let next:=electionRMTRingActualSlotSuccessor frame.val.snd
      let matching:=electionRMTSignedGammaReturnMatching permutation (power,false) frame
      have actual : SamePermutationOrbit next first last:=
        (same_permutation_orbit_embedding_iff next _ roster.forward (label_iso_injective roster)
          (election_ring_trace_ENTIRE_actual_slot_successor_HAS_original_roster_coordinates frame.val.snd) first last).mp
            (cyclic_single_orbit _ (by omega) _ _)
      exact reach_map (permutationOrbitOf matching.slots) (fun a b step=>by
        rcases step with forward|backward
        · exact Or.inl (congrArg (permutationOrbitOf matching.slots) forward)
        · exact Or.inr (congrArg (permutationOrbitOf matching.slots) backward)) actual

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionRMTRingOriginalCovariantWordActualOrbitLabels
    {V : Type} (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false)) :
    let matching:=electionRMTSignedGammaReturnMatching permutation (power,false) frame
    let roster:=electionRMTGammaClosingFirstRoster frame.val.snd
    LabelIso {word : Fin ((electionSPSeriesAllocationFlat frame.val.snd.snd.val).fst+2)→ElectionRMTCyclicPrimitiveResidual //
      ∀ slot,word (roster.forward (matching.slots.forward slot))=word (roster.forward slot)}
      (ElectionRMTSignedGammaReturnOrbit permutation (power,false) frame→ElectionRMTCyclicPrimitiveResidual) := by
  dsimp only
  let matching:=electionRMTSignedGammaReturnMatching permutation (power,false) frame
  let roster:=electionRMTGammaClosingFirstRoster frame.val.snd
  let labels:=electionRMTRingCovariantWordActualOrbitLabels (A:=ElectionRMTCyclicPrimitiveResidual) matching.slots
  exact {
    forward word:=labels.forward ⟨fun slot=>word.val (roster.forward slot),word.property⟩
    backward word:=⟨fun cell=>word (permutationOrbitOf matching.slots (roster.backward cell)),by
      intro slot
      change word (permutationOrbitOf matching.slots (roster.backward (roster.forward (matching.slots.forward slot))))=
        word (permutationOrbitOf matching.slots (roster.backward (roster.forward slot)))
      rw [roster.left_inverse,roster.left_inverse]
      exact congrArg word (permutation_orbit_forward matching.slots slot)⟩
    left_inverse word:=by
      apply Subtype.ext
      funext cell
      have same:=congrFun (congrArg Subtype.val
        (labels.left_inverse ⟨fun slot=>word.val (roster.forward slot),word.property⟩)) (roster.backward cell)
      exact same.trans (congrArg word.val (roster.right_inverse cell))
    right_inverse word:=by
      funext orbit
      induction orbit using Quotient.inductionOn with
      | h slot=>exact congrArg word (congrArg (permutationOrbitOf matching.slots) (roster.left_inverse slot)) }

abbrev ElectionRMTRingForwardReturnedOrbitWord {V : Type} (permutation : LabelIso V V) {degree : Nat}
    (power : Fin degree) (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false)) :=
  {letters : ElectionRMTSignedGammaReturnOrbit permutation (power,false) frame→ElectionRMTCyclicPrimitiveResidual //
    (∀ orbit,(letters orbit).val∈[.rap,.c,.e]) ∧
      ∀ orbit,¬((letters orbit).val∈[.rap,.rbp,.e] ∧
        (letters ((electionRMTRingActualReturnOrbitSuccessor permutation power frame).forward orbit)).val∈[.rap,.rbp,.e])}

/-- BOTH actual covariant forward original WORD/word on genuine returned
GRAPH orbits maps. ALL original cyclic adjacencies descend, including a
self adjacency when the actual return quotient has only one vertex. -/
noncomputable def electionRMTRingForwardOriginalWordReturnedOrbitWordLabels
    {V : Type} (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false)) :
    LabelIso (ElectionRMTRotationForwardOrientedGraphWord permutation power frame)
      (ElectionRMTRingForwardReturnedOrbitWord permutation power frame) := by
  let matching:=electionRMTSignedGammaReturnMatching permutation (power,false) frame
  let roster:=electionRMTGammaClosingFirstRoster frame.val.snd
  let raw:=electionRMTRingOriginalCovariantWordActualOrbitLabels permutation power frame
  let first : LabelIso (ElectionRMTRotationForwardOrientedGraphWord permutation power frame)
      {word : {word : Fin ((electionSPSeriesAllocationFlat frame.val.snd.snd.val).fst+2)→ElectionRMTCyclicPrimitiveResidual //
        ∀ slot,word (roster.forward (matching.slots.forward slot))=word (roster.forward slot)} //
        (∀ cell,(word.val cell).val∈[.rap,.c,.e]) ∧
          ∀ cell,¬((word.val cell).val∈[.rap,.rbp,.e] ∧
            (word.val (electionRMTCyclicWordNext cell)).val∈[.rap,.rbp,.e])} := {
    forward word:=⟨⟨word.val.val,word.val.property.2⟩,word.property,word.val.property.1.2⟩
    backward word:=⟨⟨word.val.val,⟨Or.inl word.property.1,word.property.2⟩,word.val.property⟩,word.property.1⟩
    left_inverse _:=rfl
    right_inverse _:=rfl }
  refine first.trans (restrictedLabelIso raw _ _ ?_)
  intro word
  constructor
  · rintro ⟨forward,separate⟩
    constructor
    · intro orbit
      induction orbit using Quotient.inductionOn with
      | h slot=>exact forward (roster.forward slot)
    · intro orbit
      induction orbit using Quotient.inductionOn with
      | h slot=>
        change ¬((word.val (roster.forward slot)).val∈[.rap,.rbp,.e] ∧
          (word.val (roster.forward ((electionRMTRingActualSlotSuccessor frame.val.snd).forward slot))).val∈[.rap,.rbp,.e])
        rw [election_ring_trace_ENTIRE_actual_slot_successor_HAS_original_roster_coordinates,
          ←election_ring_trace_ENTIRE_original_WORD_next_IS_actual_cyclic_permutation]
        exact separate _
  · rintro ⟨forward,separate⟩
    constructor
    · intro cell
      have same:=forward (permutationOrbitOf matching.slots (roster.backward cell))
      change (word.val (roster.forward (roster.backward cell))).val∈[.rap,.c,.e] at same
      simpa only [roster.right_inverse] using same
    · intro cell
      have same:=separate (permutationOrbitOf matching.slots (roster.backward cell))
      change ¬((word.val (roster.forward (roster.backward cell))).val∈[.rap,.rbp,.e] ∧
        (word.val (roster.forward ((electionRMTRingActualSlotSuccessor frame.val.snd).forward (roster.backward cell)))).val∈[.rap,.rbp,.e]) at same
      rw [election_ring_trace_ENTIRE_actual_slot_successor_HAS_original_roster_coordinates,
        ←election_ring_trace_ENTIRE_original_WORD_next_IS_actual_cyclic_permutation,roster.right_inverse] at same
      exact same

theorem election_ring_trace_ENTIRE_forward_return_ORBIT_word_observes_SAME_actual_original_representative
    {V : Type} (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (word : ElectionRMTRotationForwardOrientedGraphWord permutation power frame)
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation (power,false) frame) :
    ((electionRMTRingForwardOriginalWordReturnedOrbitWordLabels permutation power frame).forward word).val orbit=
      word.val.val ((electionRMTGammaClosingFirstRoster frame.val.snd).forward
        (permutationOrbitRepresentative (electionRMTSignedGammaReturnMatching permutation (power,false) frame).slots orbit)) := by
  let matching:=electionRMTSignedGammaReturnMatching permutation (power,false) frame
  let observed:=(electionRMTRingForwardOriginalWordReturnedOrbitWordLabels permutation power frame).forward word
  have same:=congrArg observed.val (permutation_orbit_representative_member matching.slots orbit)
  exact same.symm

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionRMTRingForwardReturnedOrbitWordListing {V : Type} (permutation : LabelIso V V)
    {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false)) :
    FiniteListing (ElectionRMTRingForwardReturnedOrbitWord permutation power frame) :=
  subtypeListing (functionListing (electionRMTSignedGammaReturnOrbitListing permutation (power,false) frame)
    electionRMTPrimitiveResidualListing ⟨.rap,by simp⟩) _

abbrev ElectionRMTRingReturnedOrbitWordGraphCell {V : Type} (permutation : LabelIso V V) {degree : Nat}
    (power : Fin degree) (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (word : ElectionRMTRingForwardReturnedOrbitWord permutation power frame)
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation (power,false) frame) :=
  {graph : ElectionRMTSignedGammaReturnedGraph permutation (power,false) frame orbit //
    ElectionOriginalElevenGraphResidual
      (electionRMTRotationReturnedGraphNormalizedFactor permutation power frame orbit graph).val (word.val orbit).val}

abbrev ElectionRMTRingReturnedOrbitWordGraphProduct {V : Type} (permutation : LabelIso V V) {degree : Nat}
    (power : Fin degree) (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false)) :=
  Sigma (fun word : ElectionRMTRingForwardReturnedOrbitWord permutation power frame=>
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation (power,false) frame)→
      ElectionRMTRingReturnedOrbitWordGraphCell permutation power frame word orbit)

/-- Each cell map keeps EXACTLY the same original returned GRAPH,
including every private vertex and real pole flag. Only the word's
coordinate changes from the original position to its ACTUAL orbit. -/
noncomputable def electionRMTRingOriginalWordOrbitWordGraphCellLabels
    {V : Type} (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (word : ElectionRMTRotationForwardOrientedGraphWord permutation power frame)
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation (power,false) frame) :
    LabelIso (ElectionRMTRotationIndependentReturnedGraphClassCell permutation power frame word.val orbit)
      (ElectionRMTRingReturnedOrbitWordGraphCell permutation power frame
        ((electionRMTRingForwardOriginalWordReturnedOrbitWordLabels permutation power frame).forward word) orbit) where
  forward graph:=⟨graph.val,by
    rw [election_ring_trace_ENTIRE_forward_return_ORBIT_word_observes_SAME_actual_original_representative]
    exact graph.property⟩
  backward graph:=⟨graph.val,by
    exact Eq.mp (congrArg (fun residual : ElectionRMTCyclicPrimitiveResidual=>ElectionOriginalElevenGraphResidual
      (electionRMTRotationReturnedGraphNormalizedFactor permutation power frame orbit graph.val).val residual.val)
      (election_ring_trace_ENTIRE_forward_return_ORBIT_word_observes_SAME_actual_original_representative
        permutation power frame word orbit)) graph.property⟩
  left_inverse _:=rfl
  right_inverse _:=rfl

/-- BOTH complete actual forward returned-GRAPH product / independent
cyclic word on real returned GRAPH slots maps. The target has no original
position covariance test or complete native/proper acceptance filter. -/
noncomputable def electionRMTRingForwardReturnedGraphOrbitWordProductLabels
    {V : Type} (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false)) :
    LabelIso (ElectionRMTRotationForwardReturnedGraphData permutation power frame)
      (ElectionRMTRingReturnedOrbitWordGraphProduct permutation power frame) :=
  (electionRMTRotationForwardReturnedDataWordProductLabels permutation power frame).trans
    ((fiberwiseLabelIso (fun word=>dependentPiFiberwiseLabels _ _
      (electionRMTRingOriginalWordOrbitWordGraphCellLabels permutation power frame word))).trans
        (dependentSigmaReindexLabels
          (electionRMTRingForwardOriginalWordReturnedOrbitWordLabels permutation power frame)
          (fun word=>(orbit : ElectionRMTSignedGammaReturnOrbit permutation (power,false) frame)→
            ElectionRMTRingReturnedOrbitWordGraphCell permutation power frame word orbit)))

/-- BOTH ENTIRE original compensated rotation SOURCE / actual frame,
independent cyclic returned-orbit GRAPH-word product and orientation bit
maps. Each graph appears ONCE per real return orbit, never once per
original position or once per step of the return period. -/
noncomputable def electionRMTRingOriginalWholeSourceReturnedOrbitWordGraphLabels
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) (power : Fin degree) :
    LabelIso (ElectionRMTCompensatedFixedRSource vertices permutation degree (power,false))
      ((Sigma (fun frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false)=>
        ElectionRMTRingReturnedOrbitWordGraphProduct permutation power frame))×Bool) :=
  (electionRMTRotationWholeOriginalSourceForwardGraphOrientationLabels vertices permutation degree power).trans
    (productTransportLabels (fiberwiseLabelIso
      (electionRMTRingForwardReturnedGraphOrbitWordProductLabels permutation power)) (LabelIso.identity Bool))

/-- ALL-order original fixed-R count on the genuine returned-orbit
SUCCESSOR CYCLE. It has ONE original graph/source cell per actual return
orbit and the actual cyclic exclusion law, including singleton cycles.
The weights are the protected genuine original bare A source operators
at REAL owner-matrix profiles with FULL centralizers. No covariance or
native acceptance gate remains in this independent cyclic word target. -/
theorem election_ring_trace_ENTIRE_original_FIXED_R_GRAPH_degree_count_IS_actual_RETURN_ORBIT_cyclic_word_genuine_SOURCE_products
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (degree bound : Nat)
    (within : vertices.elements.length≤bound) :
    degree*finiteCardinality ⟨electionRMTOriginalFixedMarkedRDegreeListing vertices permutation degree⟩=
      ((finListing degree).elements.map (fun power=>
        ((electionRMTIndependentSignedPhysicalGammaFrameListing vertices permutation degree (power,false)).elements.map (fun frame=>
          ((electionRMTRingForwardReturnedOrbitWordListing permutation power frame).elements.map (fun word=>
            ((electionRMTSignedGammaReturnOrbitListing permutation (power,false) frame).elements.map (fun orbit=>
              (electionRationalCycleGet (electionRMTRingOriginalForwardBodyCharacterSource
                ⟨(word.val orbit).val,word.property.1 orbit⟩ bound)
                (unrestrictedCycleProfileWord (electionRMTSignedGammaLiteralHistogramColumnProfile vertices permutation (power,false) frame orbit))*
                  (numericCycleCentralizerFactor (electionRMTSignedGammaLiteralHistogramColumnProfile vertices permutation (power,false) frame orbit) : Rat)).floor.toNat)).prod)).sum)).sum)).sum := by
  refine (election_ring_character_ENTIRE_original_FIXED_R_GRAPH_degree_count_IS_genuine_original_BODY_SOURCE_matrix_products
    vertices permutation degree bound within).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro power _
  apply congrArg List.sum
  apply List.map_congr_left
  intro frame _
  apply weighted_sum_relabel (electionRMTRotationForwardOrientedGraphWordListing permutation power frame)
    (electionRMTRingForwardReturnedOrbitWordListing permutation power frame)
    (electionRMTRingForwardOriginalWordReturnedOrbitWordLabels permutation power frame)
  intro word
  apply congrArg List.prod
  apply List.map_congr_left
  intro orbit _
  have same : electionRMTRotationForwardOriginalBodyResidual permutation power frame word orbit=
      ⟨(((electionRMTRingForwardOriginalWordReturnedOrbitWordLabels permutation power frame).forward word).val orbit).val,
        ((electionRMTRingForwardOriginalWordReturnedOrbitWordLabels permutation power frame).forward word).property.1 orbit⟩ :=
    Subtype.ext (congrArg (fun residual : ElectionRMTCyclicPrimitiveResidual=>residual.val)
      (election_ring_trace_ENTIRE_forward_return_ORBIT_word_observes_SAME_actual_original_representative
        permutation power frame word orbit).symm)
  exact congrArg (fun residual=>
    (electionRationalCycleGet (electionRMTRingOriginalForwardBodyCharacterSource residual bound)
      (unrestrictedCycleProfileWord (electionRMTSignedGammaLiteralHistogramColumnProfile vertices permutation (power,false) frame orbit))*
        (numericCycleCentralizerFactor (electionRMTSignedGammaLiteralHistogramColumnProfile vertices permutation (power,false) frame orbit) : Rat)).floor.toNat) same

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- ALL actual Gamma return orbits of one original rotation have the
SAME exact period, derived from the genuine successor conjugacy. -/
theorem election_ring_trace_ENTIRE_original_rotation_ALL_actual_slot_return_periods_EQUAL
    {V : Type} (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (first last : ElectionRMTSignedGammaReturnOrbit permutation (power,false) frame) :
    finiteOrbitPeriod (electionRMTCyclicGammaSlotListing frame.val.snd)
        (electionRMTSignedGammaReturnMatching permutation (power,false) frame).slots first=
      finiteOrbitPeriod (electionRMTCyclicGammaSlotListing frame.val.snd)
        (electionRMTSignedGammaReturnMatching permutation (power,false) frame).slots last := by
  let indices:=electionRMTCyclicGammaSlotListing frame.val.snd
  let matching:=electionRMTSignedGammaReturnMatching permutation (power,false) frame
  let next:=electionRMTRingActualReturnOrbitSuccessor permutation power frame
  let periods : {word : ElectionRMTSignedGammaReturnOrbit permutation (power,false) frame→Nat //
      ∀ orbit,word (next.forward orbit)=word orbit} := ⟨finiteOrbitPeriod indices matching.slots,by
    intro orbit
    have length:=equivariant_orbit_length_preserved indices indices matching.slots matching.slots
      (electionRMTRingActualSlotSuccessor frame.val.snd).forward
      (label_iso_injective (electionRMTRingActualSlotSuccessor frame.val.snd))
      (election_ring_trace_ENTIRE_actual_slot_successor_COMMUTES_original_rotation permutation power frame) orbit
    change PermutationOrbitLength indices matching.slots orbit=PermutationOrbitLength indices matching.slots (next.forward orbit) at length
    exact (finite_orbit_length_eq_period indices matching.slots (next.forward orbit)).symm.trans
      (length.symm.trans (finite_orbit_length_eq_period indices matching.slots orbit))⟩
  exact election_ring_trace_ENTIRE_covariant_word_constant_on_actual_return_ORBIT next periods
    (election_ring_trace_ENTIRE_actual_return_ORBIT_successor_IS_single_cycle permutation power frame first last)

/-- The ORIGINAL degree is exactly the number of true returned GRAPH
slots times their genuine COMMON return period. This is the actual
cycle-atlas census, including the one-vertex quotient case. -/
theorem election_ring_trace_ENTIRE_original_degree_IS_actual_return_ORBIT_count_times_exact_period
    {V : Type} (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (anchor : ElectionRMTSignedGammaReturnOrbit permutation (power,false) frame) :
    degree=(electionRMTSignedGammaReturnOrbitListing permutation (power,false) frame).elements.length*
      finiteOrbitPeriod (electionRMTCyclicGammaSlotListing frame.val.snd)
        (electionRMTSignedGammaReturnMatching permutation (power,false) frame).slots anchor := by
  let indices:=electionRMTCyclicGammaSlotListing frame.val.snd
  let matching:=electionRMTSignedGammaReturnMatching permutation (power,false) frame
  let orbits:=electionRMTSignedGammaReturnOrbitListing permutation (power,false) frame
  let positions:=fun orbit=>finListing (finiteOrbitPeriod indices matching.slots orbit)
  let atlas:=finitePermutationCycleLabels indices matching.slots
  have reindexed:=cardinality_bijection ⟨indices⟩ ⟨sigmaListing orbits positions⟩
    atlas.forward atlas.backward atlas.left_inverse atlas.right_inverse
  have grouped:=cardinality_sigma orbits (fun orbit=>⟨positions orbit⟩) ⟨sigmaListing orbits positions⟩
  have sum : indices.elements.length=(orbits.elements.map (fun _=>finiteOrbitPeriod indices matching.slots anchor)).sum := by
    refine (cardinality_from_listing ⟨indices⟩ indices).symm.trans (reindexed.trans (grouped.trans ?_))
    apply congrArg List.sum
    apply List.map_congr_left
    intro orbit _
    have count:=cardinality_from_listing ⟨positions orbit⟩ (positions orbit)
    simp only [positions,finListing,List.length_finRange] at count
    exact count.trans (election_ring_trace_ENTIRE_original_rotation_ALL_actual_slot_return_periods_EQUAL
      permutation power frame orbit anchor)
  have physical:=bijection_listing_length indices
    (finListing ((electionSPSeriesAllocationFlat frame.val.snd.snd.val).fst+2))
    (electionRMTGammaClosingFirstRoster frame.val.snd).forward
    (electionRMTGammaClosingFirstRoster frame.val.snd).backward
    (electionRMTGammaClosingFirstRoster frame.val.snd).left_inverse
    (electionRMTGammaClosingFirstRoster frame.val.snd).right_inverse
  have degreeLaw:=(election_rmt_word_action_ENTIRE_actual_degree_IS_original_WORD_length frame.val).trans frame.property.1
  change (electionSPSeriesAllocationFlat frame.val.snd.snd.val).fst+2=degree at degreeLaw
  simp only [finListing,List.length_finRange] at physical
  exact (physical.trans degreeLaw).symm.trans (sum.trans (sum_map_constant _ _))

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

abbrev ElectionRMTRingForwardLetter :=
  {residual : ElectionOriginalElevenResidual // residual∈[.rap,.c,.e]}

def electionRMTRingForwardCLetter : ElectionRMTRingForwardLetter:=⟨.c,by simp⟩
def electionRMTRingForwardRALetter : ElectionRMTRingForwardLetter:=⟨.rap,by simp⟩
def electionRMTRingForwardELetter : ElectionRMTRingForwardLetter:=⟨.e,by simp⟩

noncomputable def electionRMTRingForwardLetterListing : FiniteListing ElectionRMTRingForwardLetter where
  elements:=[electionRMTRingForwardCLetter,electionRMTRingForwardRALetter,electionRMTRingForwardELetter]
  nodup:=by simp [electionRMTRingForwardCLetter,electionRMTRingForwardRALetter,electionRMTRingForwardELetter]
  complete letter:=by
    rcases letter with ⟨letter,allowed⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
    rcases allowed with rfl|rfl|rfl <;>
      simp [electionRMTRingForwardCLetter,electionRMTRingForwardRALetter,electionRMTRingForwardELetter]

noncomputable def electionRMTRingForwardLetterState (letter : ElectionRMTRingForwardLetter) : Fin 2:=
  if letter.val=.c then 0 else 1

/-- Cardinality arithmetic for the EXISTING literal matrix functions.
The matrix multiplication/identity/transfer clauses use only zero/one,
addition and multiplication. No whole dual execution model is asserted. -/
def electionRMTRingGraphCardinalityOps : ElectionAVNetworkDualOps Nat where
  zero:=0
  one:=1
  add first rest:=first+rest.sum
  scale number scalar:=(scalar*(number : Rat)).floor.toNat
  mul:=Nat.mul

noncomputable def electionRMTRingLiteralGraphTransfer (weight : ElectionRMTRingForwardLetter→Nat) : ElectionAVBlockMatrix Nat:=
  electionAVBlockRingTransfer electionRMTRingGraphCardinalityOps
    (weight electionRMTRingForwardCLetter) (weight electionRMTRingForwardRALetter+weight electionRMTRingForwardELetter)

/-- Each factor is the SAME protected literal two-by-two transfer and
each multiplication is the SAME protected literal two-by-two loop. -/
noncomputable def electionRMTRingLiteralGraphMatrixProduct : List (ElectionRMTRingForwardLetter→Nat)→ElectionAVBlockMatrix Nat
  | []=>electionAVBlockDualMatOne electionRMTRingGraphCardinalityOps
  | weight::rest=>electionAVBlockDualMatMul electionRMTRingGraphCardinalityOps
    (electionRMTRingLiteralGraphTransfer weight) (electionRMTRingLiteralGraphMatrixProduct rest)

noncomputable def ElectionRMTRingLetterPathAccepted (previous finish : Fin 2) : List ElectionRMTRingForwardLetter→Prop
  | []=>previous=finish
  | letter::rest=>¬(previous=1 ∧ electionRMTRingForwardLetterState letter=1) ∧
      ElectionRMTRingLetterPathAccepted (electionRMTRingForwardLetterState letter) finish rest

noncomputable def electionRMTRingLetterPathWeight : List (ElectionRMTRingForwardLetter→Nat)→
    Fin 2→Fin 2→List ElectionRMTRingForwardLetter→Nat
  | [],previous,finish,[]=>if previous=finish then 1 else 0
  | weight::weights,previous,finish,letter::letters=>
      if previous=1 ∧ electionRMTRingForwardLetterState letter=1 then 0 else
        weight letter*electionRMTRingLetterPathWeight weights (electionRMTRingForwardLetterState letter) finish letters
  | _,_,_,_=>0

/-- ALL-length actual literal matrix entries are the complete independent
THREE-original-letter path sums. RAP/E merge by ordinary distributivity,
not a postulated equality of graph-character weights. -/
theorem election_ring_trace_ENTIRE_literal_two_by_two_MATRIX_entry_IS_complete_original_THREE_letter_PATH_sum
    (weights : List (ElectionRMTRingForwardLetter→Nat)) (previous finish : Fin 2) :
    electionRMTRingLiteralGraphMatrixProduct weights previous finish=
      ((fixedWordCandidates electionRMTRingForwardLetterListing.elements weights.length).map
        (electionRMTRingLetterPathWeight weights previous finish)).sum := by
  induction weights generalizing previous finish with
  | nil=>simp [electionRMTRingLiteralGraphMatrixProduct,electionAVBlockDualMatOne,electionRMTRingGraphCardinalityOps,
      fixedWordCandidates,electionRMTRingLetterPathWeight]
  | cons weight weights ih=>
    simp only [electionRMTRingForwardLetterListing,electionRMTRingForwardCLetter,
      electionRMTRingForwardRALetter,electionRMTRingForwardELetter] at ih
    simp only [List.length_cons,fixedWordCandidates,electionRMTRingForwardLetterListing,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,List.sum_append,List.map_map,Function.comp_def,
      electionRMTRingLetterPathWeight,electionRMTRingForwardLetterState,
      electionRMTRingForwardCLetter,electionRMTRingForwardRALetter,electionRMTRingForwardELetter,
      reduceCtorEq,ite_true,ite_false]
    rcases election_mso_series_ENTIRE_two_pole_cases previous with rfl|rfl
    all_goals simp only [show (0 : Fin 2)≠1 by decide,
      and_false,and_true,ite_false,ite_true,and_self,
      sum_map_zero_weights,Nat.add_zero]
    all_goals rw [sum_map_mul_left_nat]
    · rw [sum_map_mul_left_nat,sum_map_mul_left_nat,←ih,←ih]
      simp [electionRMTRingLiteralGraphMatrixProduct,electionAVBlockDualMatMul,electionRMTRingGraphCardinalityOps,
        electionRMTRingLiteralGraphTransfer,electionAVBlockRingTransfer,electionRMTRingForwardCLetter,
        electionRMTRingForwardRALetter,electionRMTRingForwardELetter,Nat.add_mul]
    · rw [←ih]
      simp [electionRMTRingLiteralGraphMatrixProduct,electionAVBlockDualMatMul,electionRMTRingGraphCardinalityOps,
        electionRMTRingLiteralGraphTransfer,electionAVBlockRingTransfer,electionRMTRingForwardCLetter]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionRMTRingLetterWordWeight : List (ElectionRMTRingForwardLetter→Nat)→List ElectionRMTRingForwardLetter→Nat
  | [],[]=>1
  | weight::weights,letter::letters=>weight letter*electionRMTRingLetterWordWeight weights letters
  | _,_=>0

noncomputable def electionRMTRingLetterFinalState (previous : Fin 2) : List ElectionRMTRingForwardLetter→Fin 2
  | []=>previous
  | letter::letters=>electionRMTRingLetterFinalState (electionRMTRingForwardLetterState letter) letters

noncomputable def ElectionRMTRingLetterAllowedAfter (previous : Fin 2) : List ElectionRMTRingForwardLetter→Prop
  | []=>True
  | letter::letters=>¬(previous=1 ∧ electionRMTRingForwardLetterState letter=1) ∧
      ElectionRMTRingLetterAllowedAfter (electionRMTRingForwardLetterState letter) letters

theorem election_ring_trace_ENTIRE_original_letter_PATH_ACCEPTANCE_IS_all_adjacencies_AND_real_final_state
    (previous finish : Fin 2) (letters : List ElectionRMTRingForwardLetter) :
    ElectionRMTRingLetterPathAccepted previous finish letters ↔
      ElectionRMTRingLetterAllowedAfter previous letters ∧ electionRMTRingLetterFinalState previous letters=finish := by
  induction letters generalizing previous with
  | nil=>simp [ElectionRMTRingLetterPathAccepted,ElectionRMTRingLetterAllowedAfter,electionRMTRingLetterFinalState]
  | cons letter letters ih=>
    simp only [ElectionRMTRingLetterPathAccepted,ElectionRMTRingLetterAllowedAfter,electionRMTRingLetterFinalState,ih,and_assoc]

theorem election_ring_trace_ENTIRE_literal_PATH_WEIGHT_IS_original_WORD_product_OR_exact_ZERO
    (weights : List (ElectionRMTRingForwardLetter→Nat)) (previous finish : Fin 2)
    (letters : List ElectionRMTRingForwardLetter) :
    electionRMTRingLetterPathWeight weights previous finish letters=
      if ElectionRMTRingLetterPathAccepted previous finish letters then electionRMTRingLetterWordWeight weights letters else 0 := by
  induction weights generalizing previous letters with
  | nil=>
    cases letters with
    | nil=>
      by_cases same : previous=finish
      all_goals simp [electionRMTRingLetterPathWeight,electionRMTRingLetterWordWeight,ElectionRMTRingLetterPathAccepted,same]
    | cons _ _=>simp [electionRMTRingLetterPathWeight,electionRMTRingLetterWordWeight]
  | cons weight weights ih=>
    cases letters with
    | nil=>simp [electionRMTRingLetterPathWeight,electionRMTRingLetterWordWeight]
    | cons letter letters=>
      by_cases blocked : previous=1 ∧ electionRMTRingForwardLetterState letter=1
      · simp [electionRMTRingLetterPathWeight,ElectionRMTRingLetterPathAccepted,blocked]
      · by_cases tail : ElectionRMTRingLetterPathAccepted (electionRMTRingForwardLetterState letter) finish letters
        all_goals simp [electionRMTRingLetterPathWeight,electionRMTRingLetterWordWeight,ElectionRMTRingLetterPathAccepted,blocked,ih,tail]

/-- A nonempty cyclic word has EXACTLY its real last-state closing
choice. The trace does not count it twice; singleton self exclusion is
the same local rule, not a separate exception or dropped condition. -/
theorem election_ring_trace_ENTIRE_BOTH_diagonal_PATHS_count_each_original_nonempty_CYCLIC_WORD_once
    (weights : List (ElectionRMTRingForwardLetter→Nat)) (letters : List ElectionRMTRingForwardLetter)
    (nonempty : letters≠[]) :
    electionRMTRingLetterPathWeight weights 0 0 letters+electionRMTRingLetterPathWeight weights 1 1 letters=
      if ElectionRMTRingLetterAllowedAfter (electionRMTRingLetterFinalState 0 letters) letters then
        electionRMTRingLetterWordWeight weights letters else 0 := by
  have final : electionRMTRingLetterFinalState 1 letters=electionRMTRingLetterFinalState 0 letters := by
    cases letters with
    | nil=>exact False.elim (nonempty rfl)
    | cons _ _=>rfl
  rw [election_ring_trace_ENTIRE_literal_PATH_WEIGHT_IS_original_WORD_product_OR_exact_ZERO,
    election_ring_trace_ENTIRE_literal_PATH_WEIGHT_IS_original_WORD_product_OR_exact_ZERO]
  have first:=election_ring_trace_ENTIRE_original_letter_PATH_ACCEPTANCE_IS_all_adjacencies_AND_real_final_state 0 0 letters
  have last:=election_ring_trace_ENTIRE_original_letter_PATH_ACCEPTANCE_IS_all_adjacencies_AND_real_final_state 1 1 letters
  rw [first,last,final]
  rcases election_mso_series_ENTIRE_two_pole_cases (electionRMTRingLetterFinalState 0 letters) with zero|one
  · simp only [zero,show (0 : Fin 2)≠1 by decide,and_true,and_false,ite_false,Nat.add_zero]
  · simp only [one,show (1 : Fin 2)≠0 by decide,and_true,and_false,ite_false,Nat.zero_add]

/-- ALL positive lengths: the ACTUAL literal two-by-two trace is the
independent ORIGINAL three-letter cyclic graph-word sum. Full weights at
every position are arbitrary here; the actual graph-source join supplies
their proved values, not an assumed scalar character model. -/
theorem election_ring_trace_ENTIRE_literal_two_by_two_TRACE_IS_all_original_CYCLIC_THREE_letter_WORD_products
    (weights : List (ElectionRMTRingForwardLetter→Nat)) (positive : 0<weights.length) :
    electionRMTRingLiteralGraphMatrixProduct weights 0 0+electionRMTRingLiteralGraphMatrixProduct weights 1 1=
      ((fixedWordCandidates electionRMTRingForwardLetterListing.elements weights.length).map (fun letters=>
        if ElectionRMTRingLetterAllowedAfter (electionRMTRingLetterFinalState 0 letters) letters then
          electionRMTRingLetterWordWeight weights letters else 0)).sum := by
  rw [election_ring_trace_ENTIRE_literal_two_by_two_MATRIX_entry_IS_complete_original_THREE_letter_PATH_sum,
    election_ring_trace_ENTIRE_literal_two_by_two_MATRIX_entry_IS_complete_original_THREE_letter_PATH_sum,
    ←sum_map_add_weights]
  apply congrArg List.sum
  apply List.map_congr_left
  intro letters member
  apply election_ring_trace_ENTIRE_BOTH_diagonal_PATHS_count_each_original_nonempty_CYCLIC_WORD_once
  intro empty
  have length:=fixed_word_candidates_length member
  rw [empty] at length
  simp only [List.length_nil] at length
  omega

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

def electionRMTRingFunctionWordListLabels {A : Type} (n : Nat) :
    LabelIso (Fin n→A) (FixedLengthWord A n) where
  forward word:=⟨List.ofFn word,List.length_ofFn⟩
  backward word i:=word.val[i.val]'(by rw [word.property];exact i.isLt)
  left_inverse word:=by funext i;exact List.getElem_ofFn _
  right_inverse word:=by
    apply Subtype.ext
    apply List.ext_getElem (by simp only [List.length_ofFn,word.property])
    intro i left right
    simp only [List.getElem_ofFn]

theorem election_ring_trace_ENTIRE_actual_finite_PATH_reads_ALL_linear_adjacencies_AND_last_position
    (n : Nat) (previous finish : Fin 2) (word : Fin (n+1)→ElectionRMTRingForwardLetter) :
    ElectionRMTRingLetterPathAccepted previous finish (List.ofFn word) ↔
      ¬(previous=1 ∧ electionRMTRingForwardLetterState (word 0)=1) ∧
      (∀ i : Fin n,¬(electionRMTRingForwardLetterState (word i.castSucc)=1 ∧
        electionRMTRingForwardLetterState (word i.succ)=1)) ∧
      electionRMTRingForwardLetterState (word (Fin.last n))=finish := by
  induction n generalizing previous with
  | zero=>simp [List.ofFn_succ,ElectionRMTRingLetterPathAccepted]
  | succ n ih=>
    rw [List.ofFn_succ,ElectionRMTRingLetterPathAccepted,ih]
    simp [Fin.forall_fin_succ,and_assoc]

theorem election_ring_trace_ENTIRE_actual_finite_WORD_final_state_IS_original_last_position
    (n : Nat) (previous : Fin 2) (word : Fin (n+1)→ElectionRMTRingForwardLetter) :
    electionRMTRingLetterFinalState previous (List.ofFn word)=electionRMTRingForwardLetterState (word (Fin.last n)) := by
  induction n generalizing previous with
  | zero=>simp [List.ofFn_succ,electionRMTRingLetterFinalState]
  | succ n ih=>
    rw [List.ofFn_succ,electionRMTRingLetterFinalState,ih]
    rfl

theorem election_ring_trace_ENTIRE_actual_cyclic_FIN_exclusion_IS_closing_AND_all_linear_adjacencies
    (n : Nat) (word : Fin (n+1)→ElectionRMTRingForwardLetter) :
    (∀ i,¬(electionRMTRingForwardLetterState (word i)=1 ∧
      electionRMTRingForwardLetterState (word ((cyclicPermutation (n+1) (by omega)).forward i))=1)) ↔
      ¬(electionRMTRingForwardLetterState (word (Fin.last n))=1 ∧ electionRMTRingForwardLetterState (word 0)=1) ∧
        ∀ i : Fin n,¬(electionRMTRingForwardLetterState (word i.castSucc)=1 ∧
          electionRMTRingForwardLetterState (word i.succ)=1) := by
  have following (i : Fin n) : (cyclicPermutation (n+1) (by omega)).forward i.castSucc=i.succ := by
    apply Fin.ext
    rw [cyclic_permutation_value]
    exact Nat.mod_eq_of_lt i.succ.isLt
  have closing : (cyclicPermutation (n+1) (by omega)).forward (Fin.last n)=0 := by
    apply Fin.ext
    rw [cyclic_permutation_value]
    exact Nat.mod_self (n+1)
  constructor
  · intro all
    exact ⟨by simpa only [closing] using all (Fin.last n),fun i=>by simpa only [following i] using all i.castSucc⟩
  · rintro ⟨last,linear⟩ i
    by_cases atLast : i.val=n
    · have same : i=Fin.last n:=Fin.ext atLast
      simpa only [same,closing] using last
    · let j : Fin n:=⟨i.val,by have bound:=i.isLt;omega⟩
      have same : i=j.castSucc:=Fin.ext rfl
      simpa only [same,following j] using linear j

theorem election_ring_trace_ENTIRE_closed_list_PATH_IS_same_original_cyclic_FIN_exclusion
    (n : Nat) (word : Fin (n+1)→ElectionRMTRingForwardLetter) :
    ElectionRMTRingLetterAllowedAfter (electionRMTRingLetterFinalState 0 (List.ofFn word)) (List.ofFn word) ↔
      ∀ i,¬(electionRMTRingForwardLetterState (word i)=1 ∧
        electionRMTRingForwardLetterState (word ((cyclicPermutation (n+1) (by omega)).forward i))=1) := by
  rw [election_ring_trace_ENTIRE_actual_finite_WORD_final_state_IS_original_last_position]
  have path:=election_ring_trace_ENTIRE_actual_finite_PATH_reads_ALL_linear_adjacencies_AND_last_position n
    (electionRMTRingForwardLetterState (word (Fin.last n))) (electionRMTRingForwardLetterState (word (Fin.last n))) word
  rw [election_ring_trace_ENTIRE_original_letter_PATH_ACCEPTANCE_IS_all_adjacencies_AND_real_final_state,
    election_ring_trace_ENTIRE_actual_finite_WORD_final_state_IS_original_last_position] at path
  have clean : ElectionRMTRingLetterAllowedAfter (electionRMTRingForwardLetterState (word (Fin.last n))) (List.ofFn word) ↔
      ¬(electionRMTRingForwardLetterState (word (Fin.last n))=1 ∧ electionRMTRingForwardLetterState (word 0)=1) ∧
        ∀ i : Fin n,¬(electionRMTRingForwardLetterState (word i.castSucc)=1 ∧ electionRMTRingForwardLetterState (word i.succ)=1) := by
    simpa only [and_true] using path
  exact clean.trans (election_ring_trace_ENTIRE_actual_cyclic_FIN_exclusion_IS_closing_AND_all_linear_adjacencies n word).symm

theorem election_ring_trace_ENTIRE_actual_finite_WORD_weight_IS_product_over_EVERY_original_position
    (n : Nat) (weights : Fin n→ElectionRMTRingForwardLetter→Nat) (word : Fin n→ElectionRMTRingForwardLetter) :
    electionRMTRingLetterWordWeight (List.ofFn weights) (List.ofFn word)=
      (List.ofFn (fun i=>weights i (word i))).prod := by
  induction n with
  | zero=>simp [electionRMTRingLetterWordWeight]
  | succ n ih=>
    rw [List.ofFn_succ,List.ofFn_succ,electionRMTRingLetterWordWeight,List.ofFn_succ,List.prod_cons,ih]

noncomputable def electionRMTRingCyclicFiniteLetterListing (n : Nat) :
    FiniteListing {word : Fin (n+1)→ElectionRMTRingForwardLetter //
      ∀ i,¬(electionRMTRingForwardLetterState (word i)=1 ∧
        electionRMTRingForwardLetterState (word ((cyclicPermutation (n+1) (by omega)).forward i))=1)} :=
  subtypeListing (functionListing (finListing (n+1)) electionRMTRingForwardLetterListing electionRMTRingForwardCLetter) _

/-- The literal two-by-two trace equals the COMPLETE independent cyclic
Fin-word sum at EVERY positive length, with arbitrary position-specific
graph weights. Thus variable actual return profiles are retained. -/
theorem election_ring_trace_ENTIRE_literal_two_by_two_TRACE_IS_complete_original_cyclic_FIN_WORD_weight_sum
    (n : Nat) (weights : Fin (n+1)→ElectionRMTRingForwardLetter→Nat) :
    electionRMTRingLiteralGraphMatrixProduct (List.ofFn weights) 0 0+
      electionRMTRingLiteralGraphMatrixProduct (List.ofFn weights) 1 1=
        ((electionRMTRingCyclicFiniteLetterListing n).elements.map (fun word=>
          (List.ofFn (fun i=>weights i (word.val i))).prod)).sum := by
  let raw:=functionListing (finListing (n+1)) electionRMTRingForwardLetterListing electionRMTRingForwardCLetter
  let rows:=fixedLengthWordListing electionRMTRingForwardLetterListing (n+1)
  have reindex:=weighted_sum_relabel raw rows (electionRMTRingFunctionWordListLabels (A:=ElectionRMTRingForwardLetter) (n+1))
    (fun word=>if ∀ i,¬(electionRMTRingForwardLetterState (word i)=1 ∧
        electionRMTRingForwardLetterState (word ((cyclicPermutation (n+1) (by omega)).forward i))=1) then
      (List.ofFn (fun i=>weights i (word i))).prod else 0)
    (fun word=>if ElectionRMTRingLetterAllowedAfter (electionRMTRingLetterFinalState 0 word.val) word.val then
      electionRMTRingLetterWordWeight (List.ofFn weights) word.val else 0) (by
      intro word
      change (if _ then _ else _)=(if ElectionRMTRingLetterAllowedAfter
        (electionRMTRingLetterFinalState 0 (List.ofFn word)) (List.ofFn word) then
          electionRMTRingLetterWordWeight (List.ofFn weights) (List.ofFn word) else 0)
      rw [election_ring_trace_ENTIRE_closed_list_PATH_IS_same_original_cyclic_FIN_exclusion,
        election_ring_trace_ENTIRE_actual_finite_WORD_weight_IS_product_over_EVERY_original_position]
      split <;> simp_all)
  have rowSum : (rows.elements.map (fun word=>if ElectionRMTRingLetterAllowedAfter
        (electionRMTRingLetterFinalState 0 word.val) word.val then
          electionRMTRingLetterWordWeight (List.ofFn weights) word.val else 0)).sum=
      ((fixedWordCandidates electionRMTRingForwardLetterListing.elements (n+1)).map (fun word=>
        if ElectionRMTRingLetterAllowedAfter (electionRMTRingLetterFinalState 0 word) word then
          electionRMTRingLetterWordWeight (List.ofFn weights) word else 0)).sum := by
    have values:=fixed_length_word_listing_values electionRMTRingForwardLetterListing (n+1)
    have same:=congrArg (fun lists=>(lists.map (fun word=>if ElectionRMTRingLetterAllowedAfter
      (electionRMTRingLetterFinalState 0 word) word then electionRMTRingLetterWordWeight (List.ofFn weights) word else 0)).sum) values
    simpa only [List.map_map,Function.comp_def] using same
  have trace:=election_ring_trace_ENTIRE_literal_two_by_two_TRACE_IS_all_original_CYCLIC_THREE_letter_WORD_products
    (List.ofFn weights) (by simp only [List.length_ofFn];omega)
  rw [List.length_ofFn] at trace
  refine trace.trans ((reindex.trans rowSum).symm.trans ?_)
  exact (weighted_subtype_sum raw _ (fun word=>(List.ofFn (fun i=>weights i (word i))).prod)).symm

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionRMTRingActualReturnClosingOrbit {V : Type} (permutation : LabelIso V V)
    {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false)) :
    ElectionRMTSignedGammaReturnOrbit permutation (power,false) frame :=
  permutationOrbitOf (electionRMTSignedGammaReturnMatching permutation (power,false) frame).slots
    ((electionRMTGammaClosingFirstRoster frame.val.snd).backward ⟨0,by omega⟩)

noncomputable def electionRMTRingActualReturnCycleLastIndex {V : Type} (permutation : LabelIso V V)
    {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false)) : Nat :=
  finiteOrbitPeriod (electionRMTSignedGammaReturnOrbitListing permutation (power,false) frame)
    (electionRMTRingActualReturnOrbitSuccessor permutation power frame)
    (permutationOrbitOf (electionRMTRingActualReturnOrbitSuccessor permutation power frame)
      (electionRMTRingActualReturnClosingOrbit permutation power frame))-1

/-- BOTH cyclic positions/actual returned GRAPH slots maps, derived from
the actual single successor cycle. The period is real; no gcd quotient,
desired cycle shape or trace identity is supplied as a premise. -/
noncomputable def electionRMTRingActualReturnCycleLabels {V : Type} (permutation : LabelIso V V)
    {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false)) :
    LabelIso (Fin (electionRMTRingActualReturnCycleLastIndex permutation power frame+1))
      (ElectionRMTSignedGammaReturnOrbit permutation (power,false) frame) := by
  let vertices:=electionRMTSignedGammaReturnOrbitListing permutation (power,false) frame
  let next:=electionRMTRingActualReturnOrbitSuccessor permutation power frame
  let anchor:=permutationOrbitOf next (electionRMTRingActualReturnClosingOrbit permutation power frame)
  let period:=finiteOrbitPeriod vertices next anchor
  have positive:=finite_orbit_period_positive vertices next anchor
  let sizes : LabelIso (Fin (period-1+1)) (Fin period) := {
    forward i:=⟨i.val,by have bound:=i.isLt;omega⟩
    backward i:=⟨i.val,by have bound:=i.isLt;omega⟩
    left_inverse _:=rfl
    right_inverse _:=rfl }
  let all : LabelIso (OrbitVertexFiber next anchor)
      (ElectionRMTSignedGammaReturnOrbit permutation (power,false) frame) := {
    forward vertex:=vertex.val
    backward vertex:=⟨vertex,permutation_orbit_eq_iff.mpr
      (election_ring_trace_ENTIRE_actual_return_ORBIT_successor_IS_single_cycle permutation power frame vertex
        (electionRMTRingActualReturnClosingOrbit permutation power frame))⟩
    left_inverse _:=rfl
    right_inverse _:=rfl }
  exact (sizes.trans (finiteOrbitPositionLabels vertices next anchor)).trans all

theorem election_ring_trace_ENTIRE_actual_return_cycle_atlas_preserves_EVERY_original_successor
    {V : Type} (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (i : Fin (electionRMTRingActualReturnCycleLastIndex permutation power frame+1)) :
    (electionRMTRingActualReturnCycleLabels permutation power frame).forward
        ((cyclicPermutation (electionRMTRingActualReturnCycleLastIndex permutation power frame+1) (by omega)).forward i)=
      (electionRMTRingActualReturnOrbitSuccessor permutation power frame).forward
        ((electionRMTRingActualReturnCycleLabels permutation power frame).forward i) := by
  let vertices:=electionRMTSignedGammaReturnOrbitListing permutation (power,false) frame
  let next:=electionRMTRingActualReturnOrbitSuccessor permutation power frame
  let anchor:=permutationOrbitOf next (electionRMTRingActualReturnClosingOrbit permutation power frame)
  let period:=finiteOrbitPeriod vertices next anchor
  have positive:=finite_orbit_period_positive vertices next anchor
  have size : period-1+1=period:=by omega
  change Fin (period-1+1) at i
  let position : Fin period:=⟨i.val,by have bound:=i.isLt;change i.val<period-1+1 at bound;omega⟩
  have step:=finite_orbit_coordinates_vertex_commutes vertices next ⟨anchor,position⟩
  change finiteOrbitPositionVertex vertices next anchor ((cyclicPermutation period positive).forward position)=
    next.forward (finiteOrbitPositionVertex vertices next anchor position) at step
  have indices : (⟨((cyclicPermutation (period-1+1) (by omega)).forward i).val,
      by have bound:=((cyclicPermutation (period-1+1) (by omega)).forward i).isLt;omega⟩ : Fin period)=
      (cyclicPermutation period positive).forward position := by
    apply Fin.ext
    change ((cyclicPermutation (period-1+1) (by omega)).forward i).val=_
    rw [cyclic_permutation_value,cyclic_permutation_value]
    exact congrArg (fun denominator=>(i.val+1)%denominator) size
  change finiteOrbitPositionVertex vertices next anchor _=next.forward (finiteOrbitPositionVertex vertices next anchor position)
  exact (congrArg (finiteOrbitPositionVertex vertices next anchor) indices).trans step

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_trace_ENTIRE_forward_letter_state_IS_original_occupied_class
    (letter : ElectionRMTRingForwardLetter) :
    electionRMTRingForwardLetterState letter=1 ↔ letter.val∈[.rap,.rbp,.e] := by
  rcases letter with ⟨letter,allowed⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
  rcases allowed with rfl|rfl|rfl <;> simp [electionRMTRingForwardLetterState]

def electionRMTRingForwardLetterPrimitive (letter : ElectionRMTRingForwardLetter) : ElectionRMTCyclicPrimitiveResidual:=
  ⟨letter.val,by
    rcases letter with ⟨letter,allowed⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
    rcases allowed with rfl|rfl|rfl <;> simp⟩

abbrev ElectionRMTRingCyclicFiniteLetterWord (n : Nat) :=
  {word : Fin (n+1)→ElectionRMTRingForwardLetter //
    ∀ i,¬(electionRMTRingForwardLetterState (word i)=1 ∧
      electionRMTRingForwardLetterState (word ((cyclicPermutation (n+1) (by omega)).forward i))=1)}

/-- BOTH independent ACTUAL returned-orbit cyclic words/cyclic Fin words
maps, preserving the entire original three-letter alphabet and every
original cyclic exclusion. The finite cycle is DERIVED, not assumed. -/
noncomputable def electionRMTRingActualReturnedWordCyclicFinLabels
    {V : Type} (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false)) :
    LabelIso (ElectionRMTRingForwardReturnedOrbitWord permutation power frame)
      (ElectionRMTRingCyclicFiniteLetterWord (electionRMTRingActualReturnCycleLastIndex permutation power frame)) := by
  let labels:=electionRMTRingActualReturnCycleLabels permutation power frame
  let next:=electionRMTRingActualReturnOrbitSuccessor permutation power frame
  let cycle:=cyclicPermutation (electionRMTRingActualReturnCycleLastIndex permutation power frame+1) (by omega)
  have commutes:=election_ring_trace_ENTIRE_actual_return_cycle_atlas_preserves_EVERY_original_successor permutation power frame
  exact {
    forward word:=⟨fun i=>⟨(word.val (labels.forward i)).val,word.property.1 _⟩,by
      intro i both
      apply word.property.2 (labels.forward i)
      constructor
      · exact (election_ring_trace_ENTIRE_forward_letter_state_IS_original_occupied_class _).mp both.1
      · have member:=(election_ring_trace_ENTIRE_forward_letter_state_IS_original_occupied_class _).mp both.2
        change (word.val (labels.forward (cycle.forward i))).val∈[.rap,.rbp,.e] at member
        rw [commutes] at member
        exact member⟩
    backward word:=⟨fun orbit=>electionRMTRingForwardLetterPrimitive (word.val (labels.backward orbit)),
      (fun orbit=>(word.val (labels.backward orbit)).property),by
        intro orbit both
        apply word.property (labels.backward orbit)
        constructor
        · exact (election_ring_trace_ENTIRE_forward_letter_state_IS_original_occupied_class _).mpr both.1
        · have member:=(election_ring_trace_ENTIRE_forward_letter_state_IS_original_occupied_class _).mpr both.2
          change electionRMTRingForwardLetterState (word.val (labels.backward (next.forward orbit)))=1 at member
          rw [conjugate_backward_commutes labels cycle next commutes] at member
          exact member⟩
    left_inverse word:=by
      apply Subtype.ext
      funext orbit
      apply Subtype.ext
      exact congrArg (fun orbit=>(word.val orbit).val) (labels.right_inverse orbit)
    right_inverse word:=by
      apply Subtype.ext
      funext i
      apply Subtype.ext
      exact congrArg (fun i=>(word.val i).val) (labels.left_inverse i) }

/-- ALL actual rotation phases: the returned-GRAPH cyclic word sum is
EXACTLY the literal two-by-two transfer PRODUCT trace, ONE factor per
actual returned graph slot. Arbitrary position-specific weights survive;
the original graph/source count theorem supplies their genuine values. -/
theorem election_ring_trace_ENTIRE_actual_RETURN_ORBIT_cyclic_WORD_sum_IS_literal_two_by_two_TRANSFER_product_TRACE
    {V : Type} (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (weight : ElectionRMTSignedGammaReturnOrbit permutation (power,false) frame→ElectionRMTRingForwardLetter→Nat) :
    ((electionRMTRingForwardReturnedOrbitWordListing permutation power frame).elements.map (fun word=>
      ((electionRMTSignedGammaReturnOrbitListing permutation (power,false) frame).elements.map (fun orbit=>
        weight orbit ⟨(word.val orbit).val,word.property.1 orbit⟩)).prod)).sum=
      electionRMTRingLiteralGraphMatrixProduct
        (List.ofFn (fun i=>weight ((electionRMTRingActualReturnCycleLabels permutation power frame).forward i))) 0 0+
      electionRMTRingLiteralGraphMatrixProduct
        (List.ofFn (fun i=>weight ((electionRMTRingActualReturnCycleLabels permutation power frame).forward i))) 1 1 := by
  let labels:=electionRMTRingActualReturnCycleLabels permutation power frame
  let n:=electionRMTRingActualReturnCycleLastIndex permutation power frame
  let words:=electionRMTRingActualReturnedWordCyclicFinLabels permutation power frame
  have reindex:=weighted_sum_relabel (electionRMTRingForwardReturnedOrbitWordListing permutation power frame)
    (electionRMTRingCyclicFiniteLetterListing n) words
    (fun word=>((electionRMTSignedGammaReturnOrbitListing permutation (power,false) frame).elements.map (fun orbit=>
      weight orbit ⟨(word.val orbit).val,word.property.1 orbit⟩)).prod)
    (fun word=>(List.ofFn (fun i=>weight (labels.forward i) (word.val i))).prod) (by
      intro word
      have product:=weighted_product_relabel (electionRMTSignedGammaReturnOrbitListing permutation (power,false) frame)
        (finListing (n+1)) labels.symm
        (fun orbit=>weight orbit ⟨(word.val orbit).val,word.property.1 orbit⟩)
        (fun i=>weight (labels.forward i) ((words.forward word).val i)) (by
          intro orbit
          change weight orbit ⟨(word.val orbit).val,word.property.1 orbit⟩=
            weight (labels.forward (labels.backward orbit))
              ⟨(word.val (labels.forward (labels.backward orbit))).val,word.property.1 _⟩
          rw [labels.right_inverse])
      simpa only [finListing,List.finRange,List.map_ofFn,Function.comp_def] using product)
  exact reindex.trans (election_ring_trace_ENTIRE_literal_two_by_two_TRACE_IS_complete_original_cyclic_FIN_WORD_weight_sum n
    (fun i=>weight (labels.forward i))).symm

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Computed ORIGINAL bare A body source at the REAL actual return
profile. FR1034 proves these exact getters count the actual graph cells,
including C/E bare seeds, full centralizers and integer extraction. -/
noncomputable def electionRMTRingActualReturnOriginalBodySourceWeight
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat}
    (power : Fin degree) (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (bound : Nat) (orbit : ElectionRMTSignedGammaReturnOrbit permutation (power,false) frame)
    (letter : ElectionRMTRingForwardLetter) : Nat :=
  (electionRationalCycleGet (electionRMTRingOriginalForwardBodyCharacterSource letter bound)
    (unrestrictedCycleProfileWord (electionRMTSignedGammaLiteralHistogramColumnProfile vertices permutation (power,false) frame orbit))*
      (numericCycleCentralizerFactor (electionRMTSignedGammaLiteralHistogramColumnProfile vertices permutation (power,false) frame orbit) : Rat)).floor.toNat

/-- ALL-order SAME original fixed-R graph population is now counted by
the ACTUAL literal two-by-two transfer PRODUCT TRACE, summed over ALL
original physical fixed frames and rotation phases. There is ONE factor
per true returned GRAPH slot with its REAL source/profile/centralizer.
No desired grammar, character-weight model, uniform-weight assumption or
whole-parent acceptance gate is a premise. Phi/histogram convolution and
rooted WHOLE-network substitution are distinct remaining joins. -/
theorem election_ring_trace_ENTIRE_original_FIXED_R_GRAPH_degree_count_IS_actual_literal_two_by_two_genuine_SOURCE_TRANSFER_product_TRACE
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (degree bound : Nat)
    (within : vertices.elements.length≤bound) :
    degree*finiteCardinality ⟨electionRMTOriginalFixedMarkedRDegreeListing vertices permutation degree⟩=
      ((finListing degree).elements.map (fun power=>
        ((electionRMTIndependentSignedPhysicalGammaFrameListing vertices permutation degree (power,false)).elements.map (fun frame=>
          electionRMTRingLiteralGraphMatrixProduct
            (List.ofFn (fun i=>electionRMTRingActualReturnOriginalBodySourceWeight vertices permutation power frame bound
              ((electionRMTRingActualReturnCycleLabels permutation power frame).forward i))) 0 0+
          electionRMTRingLiteralGraphMatrixProduct
            (List.ofFn (fun i=>electionRMTRingActualReturnOriginalBodySourceWeight vertices permutation power frame bound
              ((electionRMTRingActualReturnCycleLabels permutation power frame).forward i))) 1 1)).sum)).sum := by
  refine (election_ring_trace_ENTIRE_original_FIXED_R_GRAPH_degree_count_IS_actual_RETURN_ORBIT_cyclic_word_genuine_SOURCE_products
    vertices permutation degree bound within).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro power _
  apply congrArg List.sum
  apply List.map_congr_left
  intro frame _
  exact election_ring_trace_ENTIRE_actual_RETURN_ORBIT_cyclic_WORD_sum_IS_literal_two_by_two_TRANSFER_product_TRACE
    permutation power frame (electionRMTRingActualReturnOriginalBodySourceWeight vertices permutation power frame bound)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionRMTRingActualFrameOriginalSourceTrace
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat}
    (power : Fin degree) (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (bound : Nat) : Nat :=
  electionRMTRingLiteralGraphMatrixProduct
    (List.ofFn (fun i=>electionRMTRingActualReturnOriginalBodySourceWeight vertices permutation power frame bound
      ((electionRMTRingActualReturnCycleLabels permutation power frame).forward i))) 0 0+
  electionRMTRingLiteralGraphMatrixProduct
    (List.ofFn (fun i=>electionRMTRingActualReturnOriginalBodySourceWeight vertices permutation power frame bound
      ((electionRMTRingActualReturnCycleLabels permutation power frame).forward i))) 1 1

/-- The actual FORWARD graph population at EACH original physical frame
is the literal genuine-source transfer product trace, with no uniform
weight premise and no graph or native acceptance filter in its word sum. -/
theorem election_ring_trace_ENTIRE_original_FORWARD_FRAME_GRAPH_count_IS_genuine_SOURCE_TRACE
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat}
    (power : Fin degree) (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (bound : Nat) (within : vertices.elements.length≤bound) :
    finiteCardinality ⟨electionRMTRotationForwardReturnedGraphDataListing vertices permutation power frame⟩=
      electionRMTRingActualFrameOriginalSourceTrace vertices permutation power frame bound := by
  refine (election_ring_orientation_ENTIRE_actual_FORWARD_returned_GRAPH_count_IS_independent_three_class_WORD_product
    vertices permutation power frame).trans ?_
  have products : ((electionRMTRotationForwardOrientedGraphWordListing permutation power frame).elements.map (fun word=>
      ((electionRMTSignedGammaReturnOrbitListing permutation (power,false) frame).elements.map (fun orbit=>
        finiteCardinality ⟨electionRMTRotationIndependentReturnedGraphClassCellListing vertices permutation power frame word.val orbit⟩)).prod)).sum=
    ((electionRMTRingForwardReturnedOrbitWordListing permutation power frame).elements.map (fun word=>
      ((electionRMTSignedGammaReturnOrbitListing permutation (power,false) frame).elements.map (fun orbit=>
        electionRMTRingActualReturnOriginalBodySourceWeight vertices permutation power frame bound orbit
          ⟨(word.val orbit).val,word.property.1 orbit⟩)).prod)).sum := by
    apply weighted_sum_relabel (electionRMTRotationForwardOrientedGraphWordListing permutation power frame)
      (electionRMTRingForwardReturnedOrbitWordListing permutation power frame)
      (electionRMTRingForwardOriginalWordReturnedOrbitWordLabels permutation power frame)
    intro word
    apply congrArg List.prod
    apply List.map_congr_left
    intro orbit _
    have counted:=election_ring_character_ENTIRE_actual_returned_FORWARD_GRAPH_cell_IS_genuine_original_BODY_SOURCE_MATRIX_column
      vertices permutation power frame word orbit bound within
    have same : electionRMTRotationForwardOriginalBodyResidual permutation power frame word orbit=
        ⟨(((electionRMTRingForwardOriginalWordReturnedOrbitWordLabels permutation power frame).forward word).val orbit).val,
          ((electionRMTRingForwardOriginalWordReturnedOrbitWordLabels permutation power frame).forward word).property.1 orbit⟩ :=
      Subtype.ext (congrArg (fun residual : ElectionRMTCyclicPrimitiveResidual=>residual.val)
        (election_ring_trace_ENTIRE_forward_return_ORBIT_word_observes_SAME_actual_original_representative
          permutation power frame word orbit).symm)
    exact counted.trans (congrArg (electionRMTRingActualReturnOriginalBodySourceWeight vertices permutation power frame bound orbit) same)
  exact products.trans (election_ring_trace_ENTIRE_actual_RETURN_ORBIT_cyclic_WORD_sum_IS_literal_two_by_two_TRANSFER_product_TRACE
    permutation power frame (electionRMTRingActualReturnOriginalBodySourceWeight vertices permutation power frame bound))

/-- ALL original complete proper-frame graphs, including both original
orientations, are exactly TWO times the genuine-source trace at that SAME
frame. TWO is the protected actual graph involution, not a scalar model. -/
theorem election_ring_trace_ENTIRE_original_COMPLETE_FRAME_GRAPH_count_IS_TWO_genuine_SOURCE_TRACES
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat}
    (power : Fin degree) (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (bound : Nat) (within : vertices.elements.length≤bound) :
    finiteCardinality ⟨electionRMTIndependentSignedPhysicalGammaSectionListing vertices permutation (power,false) frame⟩=
      2*electionRMTRingActualFrameOriginalSourceTrace vertices permutation power frame bound := by
  let maps:=electionRMTRotationOriginalFrameIndependentReturnedGraphLabels vertices permutation power frame
  have actual:=cardinality_bijection
    ⟨electionRMTIndependentSignedPhysicalGammaSectionListing vertices permutation (power,false) frame⟩
    ⟨electionRMTRotationIndependentReturnedGraphDataListing vertices permutation power frame⟩
    maps.forward maps.backward maps.left_inverse maps.right_inverse
  exact actual.trans ((election_ring_orientation_ENTIRE_actual_returned_GRAPH_count_IS_TWICE_forward_GRAPH_count
    vertices permutation power frame).trans (congrArg (fun count=>2*count)
      (election_ring_trace_ENTIRE_original_FORWARD_FRAME_GRAPH_count_IS_genuine_SOURCE_TRACE
        vertices permutation power frame bound within)))

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Genuine source trace at one independent original boundary and every
actual equivariant private owner. All original returned graph profiles,
closing gauges and private source calls are retained. -/
noncomputable def electionRMTRingBoundaryOriginalSourceTraceCoefficient
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n)
    (power : Fin (n+2)) (boundary : ElectionRMTCovariantBoundaryWord permutation n (power,false)) : Nat :=
  ((electionRMTAllPhaseEquivariantOwnerListing (electionRMTBoundaryRemainingListing vertices boundary.val) (finListing (n+2))
    (electionRMTBoundaryRemainingPermutation permutation (power,false) boundary)
    (electionRMTGammaOwnerCompensatedIndexLabels n (power,false))).elements.map (fun owner=>
      let word:=(electionRMTPhaseFixedWordOwnerCovariantLabels permutation n (power,false)).backward ⟨boundary,owner⟩
      let frame:=(electionRMTOriginalSignedDegreeFrameCompleteWordOwnerLabels permutation n positive (power,false)).backward word
      electionRMTRingActualFrameOriginalSourceTrace vertices permutation power frame vertices.elements.length)).sum

/-- Canonical coefficient has ONLY the true private inventory, original
degree parameter and rotation phase. It COMPUTES the genuine original
BODY source traces; it is not a count alias, native gate or assumed model. -/
noncomputable def electionRMTRingCanonicalOriginalSourceTraceCoefficient
    (profile : NumericCycleProfile) (n : Nat) (positive : 0<n) (power : Fin (n+2)) : Nat :=
  electionRMTRingBoundaryOriginalSourceTraceCoefficient (electionRMTCanonicalBoundaryPopulationListing profile n)
    (electionRMTCanonicalBoundaryPermutation profile n (power,false)) n positive power
    (electionRMTCanonicalCovariantBoundary profile n (power,false))

/-- ENTIRE original fixed graph/native boundary coefficient equals TWO
times its genuine independent forward source traces. The actual graph
maps supply the equality, so the final native gate is DERIVED, not assumed
of any new independent cell or cyclic word. -/
theorem election_ring_trace_ENTIRE_actual_BOUNDARY_GRAPH_coefficient_IS_TWO_genuine_SOURCE_TRACE_coefficient
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n)
    (power : Fin (n+2)) (boundary : ElectionRMTCovariantBoundaryWord permutation n (power,false)) :
    electionRMTBoundaryTrueGammaCoefficient vertices permutation (power,false) boundary=
      2*electionRMTRingBoundaryOriginalSourceTraceCoefficient vertices permutation n positive power boundary := by
  unfold electionRMTBoundaryTrueGammaCoefficient electionRMTRingBoundaryOriginalSourceTraceCoefficient
  rw [←sum_map_mul_left_nat]
  apply congrArg List.sum
  apply List.map_congr_left
  intro owner _
  let word:=(electionRMTPhaseFixedWordOwnerCovariantLabels permutation n (power,false)).backward ⟨boundary,owner⟩
  have actual:=election_rmt_histogram_weight_ENTIRE_reconstructed_original_FRAME_count_IS_same_WORD_weight
    vertices permutation n positive (power,false) word
  exact actual.symm.trans (election_ring_trace_ENTIRE_original_COMPLETE_FRAME_GRAPH_count_IS_TWO_genuine_SOURCE_TRACES
    vertices permutation power
      ((electionRMTOriginalSignedDegreeFrameCompleteWordOwnerLabels permutation n positive (power,false)).backward word)
      vertices.elements.length (Nat.le_refl _))

theorem election_ring_trace_ENTIRE_canonical_original_GRAPH_coefficient_IS_TWO_genuine_SOURCE_TRACE_coefficient
    (profile : NumericCycleProfile) (n : Nat) (positive : 0<n) (power : Fin (n+2)) :
    electionRMTCanonicalBoundaryTrueGammaCoefficient profile n (power,false)=
      2*electionRMTRingCanonicalOriginalSourceTraceCoefficient profile n positive power :=
  election_ring_trace_ENTIRE_actual_BOUNDARY_GRAPH_coefficient_IS_TWO_genuine_SOURCE_TRACE_coefficient
    (electionRMTCanonicalBoundaryPopulationListing profile n) (electionRMTCanonicalBoundaryPermutation profile n (power,false))
    n positive power (electionRMTCanonicalCovariantBoundary profile n (power,false))

/-- EVERY original boundary's COMPLETE genuine source trace coefficient
is the SAME canonical true private-profile coefficient, through the original
whole-graph conjugacy. Cutoffs are genuine containing original graph orders;
no uniform individual return-profile weight is assumed. -/
theorem election_ring_trace_ENTIRE_EVERY_original_BOUNDARY_genuine_SOURCE_TRACE_IS_canonical_private_PROFILE
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n)
    (power : Fin (n+2)) (boundary : ElectionRMTCovariantBoundaryWord permutation n (power,false)) :
    electionRMTRingBoundaryOriginalSourceTraceCoefficient vertices permutation n positive power boundary=
      electionRMTRingCanonicalOriginalSourceTraceCoefficient
        (electionRMTRemainingInventoryNumericProfile vertices permutation n (power,false)) n positive power := by
  have actual:=election_ring_trace_ENTIRE_actual_BOUNDARY_GRAPH_coefficient_IS_TWO_genuine_SOURCE_TRACE_coefficient
    vertices permutation n positive power boundary
  have same:=election_rmt_canonical_boundary_ENTIRE_EVERY_original_boundary_coefficient_IS_numeric_profile_coefficient
    vertices permutation (power,false) boundary
  have canonical:=election_ring_trace_ENTIRE_canonical_original_GRAPH_coefficient_IS_TWO_genuine_SOURCE_TRACE_coefficient
    (electionRMTRemainingInventoryNumericProfile vertices permutation n (power,false)) n positive power
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0<2) (actual.symm.trans (same.trans canonical))

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The protected explicit NUMERIC private histogram/native operator is
TWO times the computed genuine original BODY-source trace coefficient.
This joins the prior independently proved pure operator to the actual
graph/source traces; no accepted native grammar is a premise. -/
theorem election_ring_trace_ENTIRE_pure_NUMERIC_histogram_GRAPH_operator_IS_TWO_genuine_SOURCE_TRACE_coefficient
    (profile : NumericCycleProfile) (n : Nat) (positive : 0<n) (power : Fin (n+2)) :
    electionRMTNumericHistogramGammaOperator profile n (power,false)=
      2*electionRMTRingCanonicalOriginalSourceTraceCoefficient profile n positive power := by
  have pure:=election_rmt_numeric_private_ENTIRE_canonical_true_coefficient_IS_pure_numeric_finite_Gamma
    profile n positive (power,false)
  have histogram:=election_rmt_guarded_operator_ENTIRE_independent_GRAPH_coefficient_IS_explicit_histogram_Gamma_operator
    (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) n (power,false)
  exact (pure.trans histogram).symm.trans
    (election_ring_trace_ENTIRE_canonical_original_GRAPH_coefficient_IS_TWO_genuine_SOURCE_TRACE_coefficient profile n positive power)

/-- ALL original compensated rotation SOURCE graphs: the ENTIRE physical
boundary population is the exact original PHASE/FALLING factor, and the
remaining count is the genuine canonical private-profile source trace.
Impossible/empty boundary choices remain ZERO through the same formula. -/
theorem election_ring_trace_ENTIRE_original_ROTATION_SOURCE_count_IS_TWO_boundary_PHASE_FALLING_times_genuine_SOURCE_TRACE
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n)
    (power : Fin (n+2)) :
    finiteCardinality ⟨electionRMTCompensatedFixedRSourceListing vertices permutation (n+2) (power,false)⟩=
      2*(electionRMTNumericBoundaryPhaseFallingFactor vertices permutation n (power,false)*
        electionRMTRingCanonicalOriginalSourceTraceCoefficient
          (electionRMTRemainingInventoryNumericProfile vertices permutation n (power,false)) n positive power) := by
  rw [election_rmt_canonical_boundary_ENTIRE_original_SIGNED_SOURCE_count_IS_boundary_PHASE_FALLING_times_numeric_profile_Gamma
    vertices permutation n positive (power,false),
    election_ring_trace_ENTIRE_canonical_original_GRAPH_coefficient_IS_TWO_genuine_SOURCE_TRACE_coefficient]
  exact Nat.mul_left_comm _ _ _

/-- ALL-order SAME original fixed-R graph count with ALL physical boundary
choices eliminated: original phase/FALLING times a genuine BODY-source
trace coefficient at the exact original-minus-boundary private inventory.
The protected actual orientation TWO is cancelled, retaining the original
degree. Owner/profile/Adams/phi and rooted-caller joins remain separate. -/
theorem election_ring_trace_ENTIRE_original_FIXED_R_GRAPH_degree_count_IS_boundary_PHASE_FALLING_genuine_SOURCE_TRACE_profile_SUM
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n) :
    (n+2)*finiteCardinality ⟨electionRMTOriginalFixedMarkedRDegreeListing vertices permutation (n+2)⟩=
      ((finListing (n+2)).elements.map (fun power=>
        electionRMTNumericBoundaryPhaseFallingFactor vertices permutation n (power,false)*
          electionRMTRingCanonicalOriginalSourceTraceCoefficient
            (electionRMTRemainingInventoryNumericProfile vertices permutation n (power,false)) n positive power)).sum := by
  have original:=election_ring_reflection_ENTIRE_original_FIXED_R_count_IS_rotation_only_SOURCE_SUM vertices permutation (n+2)
  have every:=congrArg List.sum (List.map_congr_left (fun power _=>
    election_ring_trace_ENTIRE_original_ROTATION_SOURCE_count_IS_TWO_boundary_PHASE_FALLING_times_genuine_SOURCE_TRACE
      vertices permutation n positive power) (l:=(finListing (n+2)).elements))
  have twice:=original.symm.trans (every.trans (sum_map_mul_left_nat _ 2 _))
  rw [Nat.mul_assoc] at twice
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0<2) twice

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Literal finite-slot forward words. The complete cyclic exclusions are
derived from the original graph maps below, never required of original graphs. -/
abbrev ElectionRMTRingFiniteOwnerForwardWord (n : Nat) {degree : Nat} (power : Fin degree) :=
  {letters : {letters : Fin (n+2)→ElectionRMTCyclicPrimitiveResidual //
      ElectionRMTCyclicOrientedHardCoreLaw letters ∧
        ∀ cell,letters ((electionRMTNaturalOwnerIndexLabels n
          (electionRMTPhysicalDihedralPhaseInverse (power,false)).fst.val false).forward cell)=letters cell} //
    ∀ cell,(letters.val cell).val∈[.rap,.c,.e]}

noncomputable def electionRMTRingFiniteOwnerForwardWordListing (n : Nat) {degree : Nat} (power : Fin degree) :
    FiniteListing (ElectionRMTRingFiniteOwnerForwardWord n power) :=
  subtypeListing (subtypeListing (generalPiListing (finListing (n+2)) (fun _=>electionRMTPrimitiveResidualListing))
    (fun letters=>ElectionRMTCyclicOrientedHardCoreLaw letters ∧
      ∀ cell,letters ((electionRMTNaturalOwnerIndexLabels n
        (electionRMTPhysicalDihedralPhaseInverse (power,false)).fst.val false).forward cell)=letters cell))
    (fun letters=>∀ cell,(letters.val cell).val∈[.rap,.c,.e])

noncomputable def electionRMTRingOriginalFrameFiniteForwardWordLabels
    {V : Type} (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false)) :
    LabelIso (ElectionRMTRotationForwardOrientedGraphWord permutation power frame)
      (ElectionRMTRingFiniteOwnerForwardWord (electionSPSeriesAllocationFlat frame.val.snd.snd.val).fst power) := by
  let roster:=electionRMTGammaClosingFirstRoster frame.val.snd
  refine {
    forward:=fun word=>⟨⟨word.val.val,word.val.property.1,?_⟩,word.property⟩
    backward:=fun word=>⟨⟨word.val.val,word.val.property.1,?_⟩,word.property⟩
    left_inverse:=fun _=>rfl
    right_inverse:=fun _=>rfl }
  · intro cell
    have fixed:=word.val.property.2 (roster.backward cell)
    rw [election_rmt_roster_histogram_ENTIRE_original_matching_slots_CONJUGATE_literal_owner,
      roster.right_inverse] at fixed
    exact fixed
  · intro slot
    rw [election_rmt_roster_histogram_ENTIRE_original_matching_slots_CONJUGATE_literal_owner]
    exact word.val.property.2 _

noncomputable def electionRMTRingOriginalFrameFiniteReturnOrbitLabels
    {V : Type} (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false)) :
    LabelIso (ElectionRMTSignedGammaReturnOrbit permutation (power,false) frame)
      (ElectionRMTFiniteOwnerReturnOrbit (electionSPSeriesAllocationFlat frame.val.snd.snd.val).fst (power,false)) :=
  equivariantOrbitLabels (electionRMTGammaClosingFirstRoster frame.val.snd)
    (electionRMTSignedGammaReturnMatching permutation (power,false) frame).slots _
    (election_rmt_roster_histogram_ENTIRE_original_matching_slots_CONJUGATE_literal_owner permutation (power,false) frame)

theorem election_ring_source_matrix_ENTIRE_original_return_PROFILE_IS_pure_finite_MATRIX_column
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation (power,false) frame) :
    electionRMTSignedGammaLiteralHistogramColumnProfile vertices permutation (power,false) frame orbit=
      electionRMTFiniteOwnerHistogramColumnProfile (electionRMTSignedFrameRemainingListing vertices permutation (power,false) frame)
        (electionRMTSignedFrameRemainingPermutation permutation (power,false) frame)
        (electionSPSeriesAllocationFlat frame.val.snd.snd.val).fst (power,false)
        (electionSPActualOwnerHistogramMatrix _ _ _ (electionRMTSignedFrameLiteralOwnerFunction permutation (power,false) frame))
        ((electionRMTRingOriginalFrameFiniteReturnOrbitLabels permutation power frame).forward orbit) := by
  let target:=electionRMTNaturalOwnerIndexLabels (electionSPSeriesAllocationFlat frame.val.snd.snd.val).fst
    (electionRMTPhysicalDihedralPhaseInverse (power,false)).fst.val false
  let labels:=electionRMTRingOriginalFrameFiniteReturnOrbitLabels permutation power frame
  have represented : permutationOrbitOf target ((electionRMTGammaClosingFirstRoster frame.val.snd).forward
      (permutationOrbitRepresentative (electionRMTSignedGammaReturnMatching permutation (power,false) frame).slots orbit))=
      labels.forward orbit := by
    exact congrArg labels.forward (permutation_orbit_representative_member _ orbit)
  have period:=election_rmt_literal_matrix_ENTIRE_actual_slot_period_IS_literal_owner_orbit_period
    permutation (power,false) frame orbit
  change _=finiteOrbitPeriod _ target (permutationOrbitOf target _) at period
  rw [represented] at period
  have unrestricted (color : PermutationOrbit target) (period : Nat) (positive : 0<period) :
      electionRMTRealizedOwnerHistogramColumnProfile
        (electionRMTSignedFrameRemainingListing vertices permutation (power,false) frame)
        (electionRMTSignedFrameRemainingPermutation permutation (power,false) frame) target
        (electionSPActualOwnerHistogramMatrix _ _ target (electionRMTSignedFrameLiteralOwnerFunction permutation (power,false) frame))
        ⟨electionRMTSignedFrameLiteralOwnerFunction permutation (power,false) frame,rfl⟩ color period positive=
      electionRMTUnrestrictedOwnerHistogramColumnProfile
        (electionRMTSignedFrameRemainingListing vertices permutation (power,false) frame)
        (electionRMTSignedFrameRemainingPermutation permutation (power,false) frame) target
        (electionSPActualOwnerHistogramMatrix _ _ target (electionRMTSignedFrameLiteralOwnerFunction permutation (power,false) frame))
        color period positive := by
    apply election_sp_owner_profile_ENTIRE_numeric_profile_ext
    · rfl
    · rfl
  unfold electionRMTSignedGammaLiteralHistogramColumnProfile electionRMTFiniteOwnerHistogramColumnProfile
  dsimp only
  rw [permutation_orbit_representative_member]
  refine (unrestricted _ _ _).trans ?_
  change electionRMTUnrestrictedOwnerHistogramColumnProfile _ _ target _ (permutationOrbitOf target _) _ _=
    electionRMTUnrestrictedOwnerHistogramColumnProfile _ _ target _ (labels.forward orbit) _ _
  simp only [represented,period]
  rfl

noncomputable def electionRMTRingOriginalBodySourceProfileWeight
    (profile : NumericCycleProfile) (bound : Nat) (letter : ElectionRMTRingForwardLetter) : Nat :=
  (electionRationalCycleGet (electionRMTRingOriginalForwardBodyCharacterSource letter bound)
    (unrestrictedCycleProfileWord profile)*(numericCycleCentralizerFactor profile : Rat)).floor.toNat

/-- Matrix-only source weight: no original frame, matching, owner realization,
whole graph or native acceptance test occurs in this definition. -/
noncomputable def electionRMTRingFiniteHistogramOriginalSourceWeight
    {U : Type} (vertices : FiniteListing U) (source : LabelIso U U) (n : Nat) {degree : Nat}
    (power : Fin degree) (bound : Nat)
    (matrix : ElectionSPActualOwnerHistogramMatrix vertices source (electionRMTNaturalOwnerIndexLabels n
      (electionRMTPhysicalDihedralPhaseInverse (power,false)).fst.val false)) : Nat :=
  ((electionRMTRingFiniteOwnerForwardWordListing n power).elements.map (fun letters=>
    ((permutationOrbitListing (finListing (n+2)) _).elements.map (fun orbit=>
      electionRMTRingOriginalBodySourceProfileWeight (electionRMTFiniteOwnerHistogramColumnProfile vertices source n (power,false) matrix orbit)
        bound ⟨(letters.val.val (permutationOrbitRepresentative _ orbit)).val,letters.property _⟩)).prod)).sum

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_source_matrix_ENTIRE_original_forward_letter_IS_pure_return_ORBIT_letter
    {V : Type} (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (word : ElectionRMTRotationForwardOrientedGraphWord permutation power frame)
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation (power,false) frame) :
    electionRMTRotationForwardOriginalBodyResidual permutation power frame word orbit=
      ⟨((((electionRMTRingOriginalFrameFiniteForwardWordLabels permutation power frame).forward word).val.val
          (permutationOrbitRepresentative _ ((electionRMTRingOriginalFrameFiniteReturnOrbitLabels permutation power frame).forward orbit))).val),
        ((electionRMTRingOriginalFrameFiniteForwardWordLabels permutation power frame).forward word).property _⟩ := by
  let target:=electionRMTNaturalOwnerIndexLabels (electionSPSeriesAllocationFlat frame.val.snd.snd.val).fst
    (electionRMTPhysicalDihedralPhaseInverse (power,false)).fst.val false
  let labels:=electionRMTRingOriginalFrameFiniteReturnOrbitLabels permutation power frame
  let w:=(electionRMTRingOriginalFrameFiniteForwardWordLabels permutation power frame).forward word
  have represented : permutationOrbitOf target ((electionRMTGammaClosingFirstRoster frame.val.snd).forward
      (permutationOrbitRepresentative (electionRMTSignedGammaReturnMatching permutation (power,false) frame).slots orbit))=
      labels.forward orbit := congrArg labels.forward (permutation_orbit_representative_member _ orbit)
  have same:=election_ring_trace_ENTIRE_covariant_word_constant_on_actual_return_ORBIT target
    ⟨w.val.val,w.val.property.2⟩ (permutation_orbit_eq_iff.mp
      (represented.trans (permutation_orbit_representative_member target (labels.forward orbit)).symm))
  exact Subtype.ext (congrArg (fun residual : ElectionRMTCyclicPrimitiveResidual=>residual.val) same)

/-- EACH genuine forward graph count is now a matrix-only bare-source
word product. The definition on the right contains no recovered frame,
actual matching, whole graph or final native acceptance filter. -/
theorem election_ring_source_matrix_ENTIRE_original_FORWARD_FRAME_GRAPH_count_IS_pure_MATRIX_SOURCE_weight
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (bound : Nat) (within : vertices.elements.length≤bound) :
    finiteCardinality ⟨electionRMTRotationForwardReturnedGraphDataListing vertices permutation power frame⟩=
      electionRMTRingFiniteHistogramOriginalSourceWeight
        (electionRMTSignedFrameRemainingListing vertices permutation (power,false) frame)
        (electionRMTSignedFrameRemainingPermutation permutation (power,false) frame)
        (electionSPSeriesAllocationFlat frame.val.snd.snd.val).fst power bound
        (electionSPActualOwnerHistogramMatrix _ _ _ (electionRMTSignedFrameLiteralOwnerFunction permutation (power,false) frame)) := by
  refine (election_ring_orientation_ENTIRE_actual_FORWARD_returned_GRAPH_count_IS_independent_three_class_WORD_product
    vertices permutation power frame).trans ?_
  apply weighted_sum_relabel (electionRMTRotationForwardOrientedGraphWordListing permutation power frame)
    (electionRMTRingFiniteOwnerForwardWordListing _ power)
    (electionRMTRingOriginalFrameFiniteForwardWordLabels permutation power frame)
  intro word
  apply weighted_product_relabel (electionRMTSignedGammaReturnOrbitListing permutation (power,false) frame)
    (permutationOrbitListing (finListing _) _)
    (electionRMTRingOriginalFrameFiniteReturnOrbitLabels permutation power frame)
  intro orbit
  have counted:=election_ring_character_ENTIRE_actual_returned_FORWARD_GRAPH_cell_IS_genuine_original_BODY_SOURCE_MATRIX_column
    vertices permutation power frame word orbit bound within
  change _=electionRMTRingOriginalBodySourceProfileWeight
    (electionRMTSignedGammaLiteralHistogramColumnProfile vertices permutation (power,false) frame orbit) bound
    (electionRMTRotationForwardOriginalBodyResidual permutation power frame word orbit) at counted
  refine counted.trans ?_
  rw [election_ring_source_matrix_ENTIRE_original_return_PROFILE_IS_pure_finite_MATRIX_column]
  exact congrArg (electionRMTRingOriginalBodySourceProfileWeight _ bound)
    (election_ring_source_matrix_ENTIRE_original_forward_letter_IS_pure_return_ORBIT_letter permutation power frame word orbit)

theorem election_ring_source_matrix_ENTIRE_original_COMPLETE_FRAME_GRAPH_count_IS_TWO_pure_MATRIX_SOURCE_weights
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (bound : Nat) (within : vertices.elements.length≤bound) :
    finiteCardinality ⟨electionRMTIndependentSignedPhysicalGammaSectionListing vertices permutation (power,false) frame⟩=
      2*electionRMTRingFiniteHistogramOriginalSourceWeight
        (electionRMTSignedFrameRemainingListing vertices permutation (power,false) frame)
        (electionRMTSignedFrameRemainingPermutation permutation (power,false) frame)
        (electionSPSeriesAllocationFlat frame.val.snd.snd.val).fst power bound
        (electionSPActualOwnerHistogramMatrix _ _ _ (electionRMTSignedFrameLiteralOwnerFunction permutation (power,false) frame)) := by
  have trace:=election_ring_trace_ENTIRE_original_COMPLETE_FRAME_GRAPH_count_IS_TWO_genuine_SOURCE_TRACES
    vertices permutation power frame bound within
  have forward:=election_ring_trace_ENTIRE_original_FORWARD_FRAME_GRAPH_count_IS_genuine_SOURCE_TRACE
    vertices permutation power frame bound within
  exact trace.trans (congrArg (fun count=>2*count) (forward.symm.trans
    (election_ring_source_matrix_ENTIRE_original_FORWARD_FRAME_GRAPH_count_IS_pure_MATRIX_SOURCE_weight
      vertices permutation power frame bound within)))

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionRMTRingPureWordOriginalSourceWeight
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) {degree n : Nat}
    (power : Fin degree) (word : ElectionRMTCompleteBoundaryWordOwner V n)
    (fixed : ElectionRMTCompleteWordOwnerPhaseFixed permutation (power,false) word) (bound : Nat) : Nat :=
  electionRMTRingFiniteHistogramOriginalSourceWeight
    (subtypeListing vertices (fun v=>∀ p,v≠word.boundary p))
    (electionRMTPureWordRemainingPermutation permutation (power,false) word fixed) n power bound
    (electionSPActualOwnerHistogramMatrix _ _ _ (electionRMTPureWordOwnerFunction permutation (power,false) word fixed))

theorem election_ring_source_matrix_ENTIRE_original_FRAME_GRAPH_count_IS_TWO_pure_WORD_MATRIX_SOURCE_weights
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (power : Fin degree)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree (power,false))
    (fixed : ElectionRMTCompleteWordOwnerPhaseFixed permutation (power,false) (electionRMTPhysicalFrameWordOwner frame.val))
    (bound : Nat) (within : vertices.elements.length≤bound) :
    finiteCardinality ⟨electionRMTIndependentSignedPhysicalGammaSectionListing vertices permutation (power,false) frame⟩=
      2*electionRMTRingPureWordOriginalSourceWeight vertices permutation power (electionRMTPhysicalFrameWordOwner frame.val) fixed bound := by
  refine (election_ring_source_matrix_ENTIRE_original_COMPLETE_FRAME_GRAPH_count_IS_TWO_pure_MATRIX_SOURCE_weights
    vertices permutation power frame bound within).trans ?_
  have owners:=election_rmt_pure_word_ENTIRE_actual_literal_owner_IS_pure_WORD_owner permutation (power,false) frame fixed
  exact congrArg (fun owner=>2*electionRMTRingFiniteHistogramOriginalSourceWeight
      (electionRMTSignedFrameRemainingListing vertices permutation (power,false) frame)
      (electionRMTSignedFrameRemainingPermutation permutation (power,false) frame)
      (electionSPSeriesAllocationFlat frame.val.snd.snd.val).fst power bound
      (electionSPActualOwnerHistogramMatrix _ _ _ owner)) owners

theorem election_ring_source_matrix_ENTIRE_reconstructed_FRAME_count_IS_TWO_given_pure_WORD_SOURCE_weights
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n)
    (power : Fin (n+2))
    (word : {word : ElectionRMTCompleteBoundaryWordOwner V n // ElectionRMTCompleteWordOwnerPhaseFixed permutation (power,false) word})
    (bound : Nat) (within : vertices.elements.length≤bound) :
    finiteCardinality ⟨electionRMTIndependentSignedPhysicalGammaSectionListing vertices permutation (power,false)
      ((electionRMTOriginalSignedDegreeFrameCompleteWordOwnerLabels permutation n positive (power,false)).backward word)⟩=
      2*electionRMTRingPureWordOriginalSourceWeight vertices permutation power word.val word.property bound := by
  let labels:=electionRMTOriginalSignedFrameBoundaryWordOwnerLabels permutation (n+2) (power,false)
  let data:=(electionRMTIndependentSignedWordOwnerSizeLabels permutation n positive (power,false)).backward word
  let frame:=labels.backward data
  have original:=election_ring_source_matrix_ENTIRE_original_FRAME_GRAPH_count_IS_TWO_pure_WORD_MATRIX_SOURCE_weights
    vertices permutation power frame (labels.forward frame).property.2 bound within
  have recovered:=congrArg (fun data : ElectionRMTIndependentSignedBoundaryWordOwner permutation (n+2) (power,false)=>
    2*electionRMTRingPureWordOriginalSourceWeight vertices permutation power data.val.snd data.property.2 bound)
    (labels.right_inverse data)
  exact original.trans recovered

/-- Explicit guarded histogram/divisor-phase sum of genuine source products.
No original frame, matching, owner function, recovered graph or complete native
gate occurs in this coefficient. Impossible histograms retain guarded zero. -/
noncomputable def electionRMTRingFiniteHistogramOriginalSourceOperator
    {U : Type} (vertices : FiniteListing U) (source : LabelIso U U) (n : Nat) {degree : Nat}
    (power : Fin degree) (bound : Nat) : Nat :=
  ((electionRMTAllPhaseOwnerHistogramListing vertices (finListing (n+2)) source
    (electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse (power,false)).fst.val false)).elements.map
    (fun matrix=>electionRMTAllPhaseOwnerHistogramMultinomialFactor vertices (finListing (n+2)) source _ matrix *
      electionRMTRingFiniteHistogramOriginalSourceWeight vertices source n power bound matrix)).sum

/-- EACH actual boundary's ENTIRE original whole-graph coefficient is TWO
times a genuinely explicit guarded histogram/source operator. Both the owner
sum and every reconstructed frame have been eliminated on the right. -/
theorem election_ring_source_matrix_ENTIRE_actual_BOUNDARY_GRAPH_coefficient_IS_TWO_guarded_MATRIX_SOURCE_operator
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n)
    (power : Fin (n+2)) (boundary : ElectionRMTCovariantBoundaryWord permutation n (power,false))
    (bound : Nat) (within : vertices.elements.length≤bound) :
    electionRMTBoundaryTrueGammaCoefficient vertices permutation (power,false) boundary=
      2*electionRMTRingFiniteHistogramOriginalSourceOperator (electionRMTBoundaryRemainingListing vertices boundary.val)
        (electionRMTBoundaryRemainingPermutation permutation (power,false) boundary) n power bound := by
  unfold electionRMTBoundaryTrueGammaCoefficient
  have every:=congrArg List.sum (List.map_congr_left (fun owner _=>by
    let word:=(electionRMTPhaseFixedWordOwnerCovariantLabels permutation n (power,false)).backward ⟨boundary,owner⟩
    have actual:=election_rmt_histogram_weight_ENTIRE_reconstructed_original_FRAME_count_IS_same_WORD_weight
      vertices permutation n positive (power,false) word
    exact actual.symm.trans
      (election_ring_source_matrix_ENTIRE_reconstructed_FRAME_count_IS_TWO_given_pure_WORD_SOURCE_weights
        vertices permutation n positive power word bound within))
    (l:=(electionRMTAllPhaseEquivariantOwnerListing (electionRMTBoundaryRemainingListing vertices boundary.val) (finListing (n+2))
      (electionRMTBoundaryRemainingPermutation permutation (power,false) boundary)
      (electionRMTGammaOwnerCompensatedIndexLabels n (power,false))).elements))
  refine every.trans ?_
  rw [sum_map_mul_left_nat]
  apply congrArg (fun count=>2*count)
  exact election_rmt_all_phase_histogram_ENTIRE_actual_OWNER_weighted_GUARDED_MULTINOMIAL_PHASE_SUM
    (electionRMTBoundaryRemainingListing vertices boundary.val) (finListing (n+2))
    (electionRMTBoundaryRemainingPermutation permutation (power,false) boundary)
    (electionRMTGammaOwnerCompensatedIndexLabels n (power,false))
    (electionRMTRingFiniteHistogramOriginalSourceWeight _ _ n power bound)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_source_matrix_ENTIRE_pure_owner_return_COLUMN_inventory_conjugacy
    {U W : Type} (vertices : FiniteListing U) (targets : FiniteListing W)
    (source : LabelIso U U) (target : LabelIso W W) (n : Nat) {degree : Nat} (power : Fin degree)
    (labels : LabelIso U W) (commutes : ∀ v,labels.forward (source.forward v)=target.forward (labels.forward v))
    (first : ElectionSPActualEquivariantFunction source (electionRMTNaturalOwnerIndexLabels n
      (electionRMTPhysicalDihedralPhaseInverse (power,false)).fst.val false))
    (second : ElectionSPActualEquivariantFunction target (electionRMTNaturalOwnerIndexLabels n
      (electionRMTPhysicalDihedralPhaseInverse (power,false)).fst.val false))
    (owners : ∀ v,second.val (labels.forward v)=first.val v)
    (orbit : ElectionRMTFiniteOwnerReturnOrbit n (power,false)) :
    (electionRMTFiniteOwnerHistogramColumnProfile vertices source n (power,false)
      (electionSPActualOwnerHistogramMatrix vertices source _ first) orbit).multiplicity=
    (electionRMTFiniteOwnerHistogramColumnProfile targets target n (power,false)
      (electionSPActualOwnerHistogramMatrix targets target _ second) orbit).multiplicity := by
  let slots:=electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse (power,false)).fst.val false
  let indices:=finListing (n+2)
  let i:=permutationOrbitRepresentative slots orbit
  let cells:=electionRMTFiniteOwnerPopulationCellLabels source target n (power,false) labels first second owners i
  let firstPoints:=electionSPActualFunctionFiberListing vertices source slots first i
  let secondPoints:=electionSPActualFunctionFiberListing targets target slots second i
  let firstReturn:=electionRMTGammaOrbitReturnPrivateLabels indices slots (ElectionSPActualFunctionFiber source slots first)
    (electionRMTEquivariantOwnerPrivateStep source slots first) orbit
  let secondReturn:=electionRMTGammaOrbitReturnPrivateLabels indices slots (ElectionSPActualFunctionFiber target slots second)
    (electionRMTEquivariantOwnerPrivateStep target slots second) orbit
  have inventory:=permutation_orbit_inventory_relabel firstPoints secondPoints cells firstReturn secondReturn (by
    intro v
    apply Subtype.ext
    have firstPower:=congrArg (fun x : ElectionSPActualFunctionFiber source slots first i=>x.val)
      (election_rmt_direct_return_ENTIRE_Gamma_private_return_IS_function_fiber_return source indices slots first orbit v)
    have secondPower:=congrArg (fun x : ElectionSPActualFunctionFiber target slots second i=>x.val)
      (election_rmt_direct_return_ENTIRE_Gamma_private_return_IS_function_fiber_return target indices slots second orbit (cells.forward v))
    change labels.forward (firstReturn.forward v).val=(secondReturn.forward (cells.forward v)).val
    rw [firstPower,secondPower]
    exact election_conjugacy_ENTIRE_original_vertex_power labels source target commutes _ v.val)
  have firstInventory:=election_rmt_direct_return_ENTIRE_actual_private_inventory_IS_numeric_MATRIX_column
    vertices source n (power,false) first orbit
  have secondInventory:=election_rmt_direct_return_ENTIRE_actual_private_inventory_IS_numeric_MATRIX_column
    targets target n (power,false) second orbit
  have firstColumn:=congrArg NumericCycleProfile.multiplicity
    (election_rmt_guarded_operator_ENTIRE_actual_return_profile_IS_unrestricted_MATRIX_column vertices source n (power,false) first orbit)
  have secondColumn:=congrArg NumericCycleProfile.multiplicity
    (election_rmt_guarded_operator_ENTIRE_actual_return_profile_IS_unrestricted_MATRIX_column targets target n (power,false) second orbit)
  exact firstColumn.symm.trans (firstInventory.symm.trans (inventory.trans (secondInventory.trans secondColumn)))

theorem election_ring_source_matrix_ENTIRE_genuine_BODY_source_weight_inventory_invariant
    (first second : NumericCycleProfile) (same : first.multiplicity=second.multiplicity)
    (bound : Nat) (letter : ElectionRMTRingForwardLetter) :
    electionRMTRingOriginalBodySourceProfileWeight first bound letter=
      electionRMTRingOriginalBodySourceProfileWeight second bound letter := by
  unfold electionRMTRingOriginalBodySourceProfileWeight
  rw [ggf_profile_word_inventory_equal first second same,numeric_centralizer_factor_profile_invariant first second same]

theorem election_ring_source_matrix_ENTIRE_pure_realized_MATRIX_SOURCE_weight_population_conjugacy
    {U W : Type} (vertices : FiniteListing U) (targets : FiniteListing W)
    (source : LabelIso U U) (target : LabelIso W W) (n : Nat) {degree : Nat} (power : Fin degree) (bound : Nat)
    (labels : LabelIso U W) (commutes : ∀ v,labels.forward (source.forward v)=target.forward (labels.forward v))
    (first : ElectionSPActualEquivariantFunction source (electionRMTNaturalOwnerIndexLabels n
      (electionRMTPhysicalDihedralPhaseInverse (power,false)).fst.val false))
    (second : ElectionSPActualEquivariantFunction target (electionRMTNaturalOwnerIndexLabels n
      (electionRMTPhysicalDihedralPhaseInverse (power,false)).fst.val false))
    (owners : ∀ v,second.val (labels.forward v)=first.val v) :
    electionRMTRingFiniteHistogramOriginalSourceWeight vertices source n power bound (electionSPActualOwnerHistogramMatrix vertices source _ first)=
      electionRMTRingFiniteHistogramOriginalSourceWeight targets target n power bound (electionSPActualOwnerHistogramMatrix targets target _ second) := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro letters _
  apply congrArg List.prod
  apply List.map_congr_left
  intro orbit _
  exact election_ring_source_matrix_ENTIRE_genuine_BODY_source_weight_inventory_invariant _ _
    (election_ring_source_matrix_ENTIRE_pure_owner_return_COLUMN_inventory_conjugacy
      vertices targets source target n power labels commutes first second owners orbit) bound _

/-- ENTIRE explicit guarded source operator is invariant under genuine private
population conjugacy. All original rows and impossible/zero/empty matrices are
retained by the all-owner guarded histogram theorem, without matrix realization
or character-model hypotheses in the resulting operator. -/
theorem election_ring_source_matrix_ENTIRE_pure_guarded_MATRIX_SOURCE_operator_population_conjugacy
    {U W : Type} (vertices : FiniteListing U) (targets : FiniteListing W)
    (source : LabelIso U U) (target : LabelIso W W) (n : Nat) {degree : Nat} (power : Fin degree) (bound : Nat)
    (labels : LabelIso U W) (commutes : ∀ v,labels.forward (source.forward v)=target.forward (labels.forward v)) :
    electionRMTRingFiniteHistogramOriginalSourceOperator vertices source n power bound=
      electionRMTRingFiniteHistogramOriginalSourceOperator targets target n power bound := by
  let slots:=electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse (power,false)).fst.val false
  let ownerLabels:=electionSPActualCycleFunctionConjugacyLabels source target labels slots commutes
  have firstGrouped:=election_rmt_all_phase_histogram_ENTIRE_actual_OWNER_weighted_GUARDED_MULTINOMIAL_PHASE_SUM
    vertices (finListing (n+2)) source slots (electionRMTRingFiniteHistogramOriginalSourceWeight vertices source n power bound)
  have secondGrouped:=election_rmt_all_phase_histogram_ENTIRE_actual_OWNER_weighted_GUARDED_MULTINOMIAL_PHASE_SUM
    targets (finListing (n+2)) target slots (electionRMTRingFiniteHistogramOriginalSourceWeight targets target n power bound)
  refine firstGrouped.symm.trans ((weighted_sum_relabel _ _ ownerLabels _ _ ?_).trans secondGrouped)
  intro owner
  exact election_ring_source_matrix_ENTIRE_pure_realized_MATRIX_SOURCE_weight_population_conjugacy
    vertices targets source target n power bound labels commutes owner (ownerLabels.forward owner)
    (election_sp_remainder_ENTIRE_actual_function_conjugacy_EVERY_physical_value source target labels slots commutes owner)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- PURE numeric private cycles, literal finite slots and guarded matrix-only
genuine original BODY-source products. No original boundary, recovered frame,
matching, owner function, whole graph or native acceptance test occurs here. -/
noncomputable def electionRMTRingNumericHistogramOriginalSourceOperator
    (profile : NumericCycleProfile) (n : Nat) (power : Fin (n+2)) : Nat :=
  electionRMTRingFiniteHistogramOriginalSourceOperator
    (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) n power
    (n+2+(numericCycleProfileVertexListing profile).elements.length)

theorem election_ring_source_matrix_ENTIRE_canonical_original_GRAPH_coefficient_IS_TWO_pure_NUMERIC_MATRIX_SOURCE_operators
    (profile : NumericCycleProfile) (n : Nat) (positive : 0<n) (power : Fin (n+2)) :
    electionRMTCanonicalBoundaryTrueGammaCoefficient profile n (power,false)=
      2*electionRMTRingNumericHistogramOriginalSourceOperator profile n power := by
  let bound:=n+2+(numericCycleProfileVertexListing profile).elements.length
  have within : (electionRMTCanonicalBoundaryPopulationListing profile n).elements.length≤bound := by
    simp only [electionRMTCanonicalBoundaryPopulationListing,sumListing,List.length_append,List.length_map,finListing,List.length_finRange]
    dsimp only [bound]
    omega
  have actual:=election_ring_source_matrix_ENTIRE_actual_BOUNDARY_GRAPH_coefficient_IS_TWO_guarded_MATRIX_SOURCE_operator
    (electionRMTCanonicalBoundaryPopulationListing profile n) (electionRMTCanonicalBoundaryPermutation profile n (power,false))
    n positive power (electionRMTCanonicalCovariantBoundary profile n (power,false)) bound within
  have pure:=election_ring_source_matrix_ENTIRE_pure_guarded_MATRIX_SOURCE_operator_population_conjugacy
    (numericCycleProfileVertexListing profile)
    (electionRMTBoundaryRemainingListing (electionRMTCanonicalBoundaryPopulationListing profile n)
      (electionRMTCanonicalCovariantBoundary profile n (power,false)).val)
    (numericCycleProfilePermutation profile)
    (electionRMTBoundaryRemainingPermutation (electionRMTCanonicalBoundaryPermutation profile n (power,false)) (power,false)
      (electionRMTCanonicalCovariantBoundary profile n (power,false))) n power bound
    (electionRMTCanonicalBoundaryPrivateLabels profile n (power,false))
    (election_rmt_canonical_boundary_ENTIRE_private_labels_commute profile n (power,false))
  exact actual.trans (congrArg (fun count=>2*count) pure.symm)

/-- The remaining canonical owner/frame trace chart is ELIMINATED by the
explicit pure numeric guarded matrix-source operator, at EVERY private profile
and original rotation. This is an equality of genuine graph-derived counts. -/
theorem election_ring_source_matrix_ENTIRE_canonical_source_TRACE_IS_pure_NUMERIC_MATRIX_SOURCE_operator
    (profile : NumericCycleProfile) (n : Nat) (positive : 0<n) (power : Fin (n+2)) :
    electionRMTRingCanonicalOriginalSourceTraceCoefficient profile n positive power=
      electionRMTRingNumericHistogramOriginalSourceOperator profile n power := by
  have trace:=election_ring_trace_ENTIRE_canonical_original_GRAPH_coefficient_IS_TWO_genuine_SOURCE_TRACE_coefficient
    profile n positive power
  have matrix:=election_ring_source_matrix_ENTIRE_canonical_original_GRAPH_coefficient_IS_TWO_pure_NUMERIC_MATRIX_SOURCE_operators
    profile n positive power
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0<2) (trace.symm.trans matrix)

/-- COMPLETE original independent numeric Gamma/native operator, including
its entire native-word gate, equals TWO explicit genuine matrix-source sums.
The new source expression contains no such gate or graph filter. -/
theorem election_ring_source_matrix_ENTIRE_pure_NUMERIC_GRAPH_native_histogram_operator_IS_TWO_genuine_SOURCE_operators
    (profile : NumericCycleProfile) (n : Nat) (positive : 0<n) (power : Fin (n+2)) :
    electionRMTNumericHistogramGammaOperator profile n (power,false)=
      2*electionRMTRingNumericHistogramOriginalSourceOperator profile n power :=
  (election_ring_trace_ENTIRE_pure_NUMERIC_histogram_GRAPH_operator_IS_TWO_genuine_SOURCE_TRACE_coefficient
    profile n positive power).trans (congrArg (fun count=>2*count)
      (election_ring_source_matrix_ENTIRE_canonical_source_TRACE_IS_pure_NUMERIC_MATRIX_SOURCE_operator profile n positive power))

theorem election_ring_source_matrix_ENTIRE_EVERY_original_BOUNDARY_GRAPH_coefficient_IS_TWO_pure_NUMERIC_SOURCE_operators
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n)
    (power : Fin (n+2)) (boundary : ElectionRMTCovariantBoundaryWord permutation n (power,false)) :
    electionRMTBoundaryTrueGammaCoefficient vertices permutation (power,false) boundary=
      2*electionRMTRingNumericHistogramOriginalSourceOperator
        (electionRMTRemainingInventoryNumericProfile vertices permutation n (power,false)) n power :=
  (election_rmt_canonical_boundary_ENTIRE_EVERY_original_boundary_coefficient_IS_numeric_profile_coefficient
    vertices permutation (power,false) boundary).trans
    (election_ring_source_matrix_ENTIRE_canonical_original_GRAPH_coefficient_IS_TWO_pure_NUMERIC_MATRIX_SOURCE_operators
      _ n positive power)

theorem election_ring_source_matrix_ENTIRE_original_ROTATION_SOURCE_count_IS_TWO_boundary_PHASE_FALLING_times_pure_NUMERIC_SOURCE_operator
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n)
    (power : Fin (n+2)) :
    finiteCardinality ⟨electionRMTCompensatedFixedRSourceListing vertices permutation (n+2) (power,false)⟩=
      2*(electionRMTNumericBoundaryPhaseFallingFactor vertices permutation n (power,false)*
        electionRMTRingNumericHistogramOriginalSourceOperator
          (electionRMTRemainingInventoryNumericProfile vertices permutation n (power,false)) n power) := by
  rw [election_ring_trace_ENTIRE_original_ROTATION_SOURCE_count_IS_TWO_boundary_PHASE_FALLING_times_genuine_SOURCE_TRACE
    vertices permutation n positive power,
    election_ring_source_matrix_ENTIRE_canonical_source_TRACE_IS_pure_NUMERIC_MATRIX_SOURCE_operator]

/-- ALL-order SAME original fixed-R graph count: ALL physical boundaries,
all actual owners and every recovered frame have disappeared into exact
boundary PHASE/FALLING and a pure NUMERIC guarded source-matrix sum. Full
centralizers, actual original primitive classes, all cyclic exclusions,
impossible/empty/private populations and the original degree survive. Uniform
source powers/phi/rooted WHOLE-network substitution are separate next joins. -/
theorem election_ring_source_matrix_ENTIRE_original_FIXED_R_GRAPH_degree_count_IS_boundary_PHASE_FALLING_pure_NUMERIC_SOURCE_matrix_SUM
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n) :
    (n+2)*finiteCardinality ⟨electionRMTOriginalFixedMarkedRDegreeListing vertices permutation (n+2)⟩=
      ((finListing (n+2)).elements.map (fun power=>
        electionRMTNumericBoundaryPhaseFallingFactor vertices permutation n (power,false)*
          electionRMTRingNumericHistogramOriginalSourceOperator
            (electionRMTRemainingInventoryNumericProfile vertices permutation n (power,false)) n power)).sum := by
  refine (election_ring_trace_ENTIRE_original_FIXED_R_GRAPH_degree_count_IS_boundary_PHASE_FALLING_genuine_SOURCE_TRACE_profile_SUM
    vertices permutation n positive).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro power _
  exact congrArg (fun count=>electionRMTNumericBoundaryPhaseFallingFactor vertices permutation n (power,false)*count)
    (election_ring_source_matrix_ENTIRE_canonical_source_TRACE_IS_pure_NUMERIC_MATRIX_SOURCE_operator _ n positive power)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_source_adams_ENTIRE_genuine_BODY_source_unique_ordered
    (letter : ElectionRMTRingForwardLetter) (bound : Nat) :
    electionRationalCycleUnique (electionRMTRingOriginalForwardBodyCharacterSource letter bound) ∧
      ElectionRationalCycleOrdered (electionRMTRingOriginalForwardBodyCharacterSource letter bound) := by
  rcases letter with ⟨letter,allowed⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
  rcases allowed with rfl|rfl|rfl
  all_goals simp only [electionRMTRingOriginalForwardBodyCharacterSource,reduceCtorEq,ite_true,ite_false]
  · have p:=election_network_PA_compose_ENTIRE_BOTH_literal_BARE_SOURCE_dictionary_PROPERTIES false bound
    exact ⟨p.1,p.2.1⟩
  all_goals
    refine ⟨election_rational_cycle_ENTIRE_add_unique _ _,election_rational_cycle_ENTIRE_add_ordered _ _ ?_⟩
    intro table member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl
    · exact (election_network_CDE_body_ENTIRE_BOTH_literal_SOURCE_unique_ordered_positive_bounded _ false bound).2.1
    · exact election_rational_cycle_ENTIRE_one_ordered

/-- Rational-to-integer extraction is exact for EVERY genuine original BODY
source, not merely a floor constraint. All C/E bare pole seeds are retained. -/
theorem election_ring_source_adams_ENTIRE_genuine_BODY_source_getter_IS_FULL_normalized_INTEGER
    (letter : ElectionRMTRingForwardLetter) (bound : Nat) (profile : NumericCycleProfile)
    (within : numericCycleProfileWeight profile≤bound) :
    electionRationalCycleGet (electionRMTRingOriginalForwardBodyCharacterSource letter bound) (unrestrictedCycleProfileWord profile)=
      mkRat (electionRMTRingOriginalBodySourceProfileWeight profile bound letter : Int) (numericCycleCentralizerFactor profile) := by
  have rational : ∃ count : Nat,
      electionRationalCycleGet (electionRMTRingOriginalForwardBodyCharacterSource letter bound) (unrestrictedCycleProfileWord profile)=
        mkRat (count : Int) (numericCycleCentralizerFactor profile) := by
    let vertices:=numericCycleProfileVertexListing profile
    let labels:=numericCycleProfilePermutation profile
    have fits : vertices.elements.length≤bound := by rw [numeric_cycle_profile_vertex_weight];exact within
    have inventory : (actualPermutationNumericProfile vertices labels).multiplicity=profile.multiplicity :=
      numeric_cycle_profile_permutation_inventory profile
    have cde (tag : ElectionOriginalCDEParallelTag) : ∃ count : Nat,
        electionRationalCycleGet (electionRationalCycleAdd bound
          [electionNetworkOriginalCDEBareSourceIndex tag false bound,electionRationalCycleOne])
          (unrestrictedCycleProfileWord profile)=mkRat (count : Int) (numericCycleCentralizerFactor profile) := by
      refine ⟨(electionNetworkOriginalCDEBodyGraphListing tag false vertices labels).elements.length+
        (electionNetworkCDEPromotionSeedStockListing false (NumericCycleProfileVertex profile)).elements.length,?_⟩
      have getter:=election_network_CDE_body_ENTIRE_BOTH_actual_PHYSICAL_GRAPH_count_IS_literal_BARE_SOURCE_getter
        tag false vertices labels bound fits
      have seed:=election_CDE_promotion_ENTIRE_BOTH_actual_PHYSICAL_seed_STOCK_count_IS_literal_ONE_column false vertices labels
      change electionRationalCycleGet electionRationalCycleOne _=_ at seed
      rw [ggf_profile_word_inventory_equal _ _ inventory,numeric_centralizer_factor_profile_invariant _ _ inventory] at getter seed
      rw [election_rational_cycle_ENTIRE_add_get bound _ (by
        intro table member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl|rfl
        · exact (election_network_CDE_body_ENTIRE_BOTH_literal_SOURCE_unique_ordered_positive_bounded tag false bound).1
        · exact election_rational_cycle_ENTIRE_one_unique)
        _,ite_eq_left (show (unrestrictedCycleProfileWord profile).sum≤bound by rw [unrestricted_profile_word_weight];exact within)]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
      rw [getter,seed,←mk_rat_common_den_add _ _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive profile)),←Int.natCast_add]
    rcases letter with ⟨letter,allowed⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
    rcases allowed with rfl|rfl|rfl
    · refine ⟨(electionOriginalParallelATagFixedGraphListing vertices labels false).elements.length,?_⟩
      have getter:=(election_P_A_scalar_ENTIRE_ALL_original_PHYSICAL_WHOLE_GRAPH_counts_IS_literal_genuine_SOURCE_getter vertices labels bound fits).symm
      rw [ggf_profile_word_inventory_equal _ _ inventory,numeric_centralizer_factor_profile_invariant _ _ inventory] at getter
      simpa only [electionRMTRingOriginalForwardBodyCharacterSource,ite_true,electionNetworkOriginalPABareSourceIndex] using getter
    · simpa only [electionRMTRingOriginalForwardBodyCharacterSource,reduceCtorEq,ite_true,ite_false] using cde ⟨10,by simp⟩
    · simpa only [electionRMTRingOriginalForwardBodyCharacterSource,reduceCtorEq,ite_true,ite_false] using cde ⟨14,by simp⟩
  obtain ⟨count,getter⟩:=rational
  unfold electionRMTRingOriginalBodySourceProfileWeight
  rw [getter,election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive profile)),
    Rat.floor_intCast,Int.toNat_natCast]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Every private cycle chooses its genuine physical phase around one target
cycle, and its returned graph belongs to the original RAP/C/E BODY stock. -/
noncomputable def electionRMTRingOriginalBodyCyclicKernel {U : Type}
    (vertices : FiniteListing U) (source : LabelIso U U) (period : Nat) (positive : 0<period)
    (bodyBound : Nat) (letter : ElectionRMTRingForwardLetter) : Nat :=
  ((electionRMTAllPhaseOwnerHistogramListing vertices (finListing period) source (cyclicPermutation period positive)).elements.map
    (fun matrix=>electionRMTAllPhaseOwnerHistogramMultinomialFactor vertices (finListing period) source _ matrix *
      ((permutationOrbitListing (finListing period) (cyclicPermutation period positive)).elements.map (fun orbit=>
        electionRMTRingOriginalBodySourceProfileWeight
          (electionBlockTreeHistogramSourceColumn vertices (finListing period) source _ matrix orbit) bodyBound letter)).prod)).sum

noncomputable def electionRMTRingOriginalBodyCyclicAtomCount
    (bodyBound : Nat) (letter : ElectionRMTRingForwardLetter) (length : Nat) (profile : NumericCycleProfile) : Nat :=
  if NumericCycleProfileDivisible profile (length+1) then
    (length+1)^numericCycleProfileCycleCount profile * electionRMTRingOriginalBodySourceProfileWeight
      (numericCycleProfileQuotient profile (length+1) (Nat.zero_lt_succ length)) bodyBound letter else 0

/-- The ENTIRE one-cycle guarded source/physical-phase kernel is its exact
divisor-phase count on the complete original private inventory, including empty
stocks, forbidden source lengths and the genuine C/E ONE seeds. -/
theorem election_ring_source_adams_ENTIRE_original_BODY_cyclic_guarded_kernel_IS_complete_phase_count
    {U : Type} (vertices : FiniteListing U) (source : LabelIso U U) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices source=profile.multiplicity)
    (length bodyBound : Nat) (letter : ElectionRMTRingForwardLetter) :
    electionRMTRingOriginalBodyCyclicKernel vertices source (length+1) (Nat.zero_lt_succ length) bodyBound letter=
      electionRMTRingOriginalBodyCyclicAtomCount bodyBound letter length profile := by
  let period:=length+1
  let positive:=Nat.zero_lt_succ length
  let target:=cyclicPermutation period positive
  let weight:=fun matrix : ElectionSPActualOwnerHistogramMatrix vertices source target=>
    ((permutationOrbitListing (finListing period) target).elements.map (fun orbit=>
      electionRMTRingOriginalBodySourceProfileWeight
        (electionBlockTreeHistogramSourceColumn vertices (finListing period) source target matrix orbit) bodyBound letter)).prod
  have colorWeight (colors : PermutationOrbit source→PermutationOrbit target) :
      weight (electionRMTAllPhaseOwnerColorMatrix vertices source target colors)=
        electionRMTRingOriginalBodySourceProfileWeight (numericCycleProfileQuotient profile period positive) bodyBound letter := by
    have reindex:=weighted_product_relabel (permutationOrbitListing (finListing period) target) unitListing
      (electionBlockCyclicOrbitUnitLabels period positive)
      (fun orbit=>electionRMTRingOriginalBodySourceProfileWeight
        (electionBlockTreeHistogramSourceColumn vertices (finListing period) source target
          (electionRMTAllPhaseOwnerColorMatrix vertices source target colors) orbit) bodyBound letter)
      (fun _=>electionRMTRingOriginalBodySourceProfileWeight (numericCycleProfileQuotient profile period positive) bodyBound letter)
      (fun orbit=>election_ring_source_matrix_ENTIRE_genuine_BODY_source_weight_inventory_invariant _ _
        (election_block_adams_ENTIRE_cyclic_color_SOURCE_column_ALL_lengths vertices source profile same period positive colors orbit) bodyBound letter)
    exact reindex.trans (by change _*1=_;exact Nat.mul_one _)
  have grouped:=election_rmt_all_phase_histogram_ENTIRE_actual_color_GUARDED_MULTINOMIAL_SUM
    vertices (finListing period) source target weight
  let phases:=((permutationOrbitListing vertices source).elements.map (fun orbit=>
    if period∣finiteOrbitPeriod vertices source orbit then period else 0)).prod
  have rows : ∀ colors : PermutationOrbit source→PermutationOrbit target,
      ((permutationOrbitListing vertices source).elements.map (fun orbit=>electionRMTAllPhaseOwnerDivisorCoefficient
        (finListing period) target (finiteOrbitPeriod vertices source orbit) (colors orbit))).prod *
      weight (electionRMTAllPhaseOwnerColorMatrix vertices source target colors)=
        phases*electionRMTRingOriginalBodySourceProfileWeight (numericCycleProfileQuotient profile period positive) bodyBound letter := by
    intro colors
    rw [colorWeight]
    apply congrArg (fun phase=>phase*electionRMTRingOriginalBodySourceProfileWeight (numericCycleProfileQuotient profile period positive) bodyBound letter)
    apply congrArg List.prod
    apply List.map_congr_left
    intro orbit _
    unfold electionRMTAllPhaseOwnerDivisorCoefficient
    rw [election_block_adams_ENTIRE_cyclic_actual_orbit_PERIOD]
  have reindex:=weighted_sum_relabel
    (generalPiListing (permutationOrbitListing vertices source) (fun _=>permutationOrbitListing (finListing period) target))
    unitListing (electionBlockCyclicColorAssignmentUnitLabels source period positive) _
    (fun _=>phases*electionRMTRingOriginalBodySourceProfileWeight (numericCycleProfileQuotient profile period positive) bodyBound letter) rows
  have exactPhase:=grouped.symm.trans (reindex.trans (by change _+0=_;exact Nat.add_zero _))
  change electionRMTRingOriginalBodyCyclicKernel vertices source period positive bodyBound letter=
    phases*electionRMTRingOriginalBodySourceProfileWeight (numericCycleProfileQuotient profile period positive) bodyBound letter at exactPhase
  refine exactPhase.trans ?_
  change phases*_=electionRMTRingOriginalBodyCyclicAtomCount bodyBound letter length profile
  dsimp only [phases]
  rw [election_block_adams_ENTIRE_actual_cyclic_PHASE_product_IS_divisor_POWER vertices source profile same period]
  dsimp only [period,positive]
  unfold electionRMTRingOriginalBodyCyclicAtomCount
  by_cases divisible : NumericCycleProfileDivisible profile (length+1)
  · rw [ite_eq_left divisible,ite_eq_left divisible]
  · rw [ite_eq_right divisible,ite_eq_right divisible,Nat.zero_mul]

theorem election_ring_source_adams_ENTIRE_original_BODY_atom_FULL_centralizer_normalization
    (bodyBound : Nat) (letter : ElectionRMTRingForwardLetter) (length : Nat) (profile : NumericCycleProfile) :
    mkRat (electionRMTRingOriginalBodyCyclicAtomCount bodyBound letter length profile : Int) (numericCycleCentralizerFactor profile)=
      if NumericCycleProfileDivisible profile (length+1) then
        mkRat (electionRMTRingOriginalBodySourceProfileWeight
          (numericCycleProfileQuotient profile (length+1) (Nat.zero_lt_succ length)) bodyBound letter : Int)
          (numericCycleCentralizerFactor (numericCycleProfileQuotient profile (length+1) (Nat.zero_lt_succ length))) else 0 := by
  unfold electionRMTRingOriginalBodyCyclicAtomCount
  by_cases divisible : NumericCycleProfileDivisible profile (length+1)
  · rw [ite_eq_left divisible,ite_eq_left divisible,
      election_block_adams_ENTIRE_ALL_profiles_FULL_centralizer_quotient_dilation profile length divisible,Int.natCast_mul]
    exact Rat.mkRat_mul_left (Nat.ne_of_gt (Nat.pow_pos (Nat.zero_lt_succ length)))
  · rw [ite_eq_right divisible,ite_eq_right divisible,Int.natCast_zero,Rat.zero_mkRat]

/-- GENUINE original RAP/C/E source atoms, with independently specified product
and BODY cutoffs. The literal sparse Adams getter is the ENTIRE actual cyclic
phase/returned-BODY coefficient divided by its FULL private centralizer. -/
theorem election_ring_source_adams_ENTIRE_original_BODY_atom_IS_actual_sparse_ADAMS_getter
    (length productBound bodyBound : Nat) (letter : ElectionRMTRingForwardLetter)
    (profile : NumericCycleProfile) (productFits : numericCycleProfileWeight profile≤productBound)
    (bodyFits : numericCycleProfileWeight profile≤bodyBound) :
    mkRat (electionRMTRingOriginalBodyCyclicAtomCount bodyBound letter length profile : Int) (numericCycleCentralizerFactor profile)=
      electionRationalCycleGet (electionRationalCycleAdams productBound
        (electionRMTRingOriginalForwardBodyCharacterSource letter bodyBound) (length+1)) (unrestrictedCycleProfileWord profile) := by
  rw [election_ring_source_adams_ENTIRE_original_BODY_atom_FULL_centralizer_normalization,
    election_rational_cycle_ENTIRE_Adams_FULL_get productBound _
      (election_ring_source_adams_ENTIRE_genuine_BODY_source_unique_ordered letter bodyBound).1
      (length+1) (Nat.zero_lt_succ length) _ (ggf_profile_word_ordered profile)]
  have wordBound : (unrestrictedCycleProfileWord profile).sum≤productBound := by rw [unrestricted_profile_word_weight];exact productFits
  by_cases divisible : NumericCycleProfileDivisible profile (length+1)
  · have quotientFits : numericCycleProfileWeight (numericCycleProfileQuotient profile (length+1) (Nat.zero_lt_succ length))≤bodyBound := by
      rw [log_ci_divisible_quotient_weight profile (length+1) (Nat.zero_lt_succ length) divisible]
      exact Nat.le_trans (Nat.div_le_self _ _) bodyFits
    rw [ite_eq_left divisible,ite_eq_left ⟨wordBound,standalone_unlabeled_profile_word_divisible profile (length+1) divisible⟩,
      standalone_unlabeled_quotient_word_native profile (length+1) (Nat.zero_lt_succ length) divisible,
      election_ring_source_adams_ENTIRE_genuine_BODY_source_getter_IS_FULL_normalized_INTEGER letter bodyBound _ quotientFits]
  · have failed : ¬∀ size,size∈unrestrictedCycleProfileWord profile→length+1∣size := by
      intro all
      apply divisible
      intro index occupied
      exact all index.val (List.count_pos_iff.mp ((unrestricted_profile_word_multiplicity profile index.val).symm ▸ occupied))
    rw [ite_eq_right divisible,ite_eq_right (fun valid=>failed valid.2)]

theorem election_ring_source_adams_ENTIRE_original_BODY_cyclic_GRAPH_source_kernel_IS_actual_sparse_ADAMS_getter
    {U : Type} (vertices : FiniteListing U) (source : LabelIso U U) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices source=profile.multiplicity)
    (length productBound bodyBound : Nat) (letter : ElectionRMTRingForwardLetter)
    (productFits : numericCycleProfileWeight profile≤productBound) (bodyFits : numericCycleProfileWeight profile≤bodyBound) :
    mkRat (electionRMTRingOriginalBodyCyclicKernel vertices source (length+1) (Nat.zero_lt_succ length) bodyBound letter : Int)
      (numericCycleCentralizerFactor profile)=
      electionRationalCycleGet (electionRationalCycleAdams productBound
        (electionRMTRingOriginalForwardBodyCharacterSource letter bodyBound) (length+1)) (unrestrictedCycleProfileWord profile) := by
  rw [election_ring_source_adams_ENTIRE_original_BODY_cyclic_guarded_kernel_IS_complete_phase_count vertices source profile same]
  exact election_ring_source_adams_ENTIRE_original_BODY_atom_IS_actual_sparse_ADAMS_getter length productBound bodyBound letter profile productFits bodyFits

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionRMTRingOriginalBodyCyclicPrivateReturn {U : Type}
    (source : LabelIso U U) (length : Nat)
    (owner : ElectionSPActualEquivariantFunction source (cyclicPermutation (length+1) (Nat.zero_lt_succ length)))
    (orbit : PermutationOrbit (cyclicPermutation (length+1) (Nat.zero_lt_succ length))) :=
  electionSPActualFunctionFiberReturn source _ owner (permutationOrbitRepresentative _ orbit)
    (finiteOrbitPeriod (finListing (length+1)) _ orbit)
    (finite_orbit_period_exact (finListing (length+1)) _ orbit).2.1

/-- Independent physical owners, ALL their actual phase choices, and ONE
original classified BODY graph fixed by its actual private return per target
orbit. This stock has no original parent/native/grammar acceptance premise. -/
abbrev ElectionRMTRingOriginalBodyCyclicGraphAllocation {U : Type}
    (source : LabelIso U U) (length : Nat) (letter : ElectionRMTRingForwardLetter) :=
  Sigma (fun owner : ElectionSPActualEquivariantFunction source (cyclicPermutation (length+1) (Nat.zero_lt_succ length))=>
    (orbit : PermutationOrbit (cyclicPermutation (length+1) (Nat.zero_lt_succ length)))→
      ElectionHeadClassifiedFixedAFactor (electionRMTRingOriginalBodyCyclicPrivateReturn source length owner orbit) letter.val)

noncomputable def electionRMTRingOriginalBodyCyclicGraphAllocationListing {U : Type}
    (vertices : FiniteListing U) (source : LabelIso U U) (length : Nat) (letter : ElectionRMTRingForwardLetter) :
    FiniteListing (ElectionRMTRingOriginalBodyCyclicGraphAllocation source length letter) :=
  sigmaListing (electionRMTAllPhaseEquivariantOwnerListing vertices (finListing (length+1)) source
    (cyclicPermutation (length+1) (Nat.zero_lt_succ length))) (fun owner=>
      generalPiListing (permutationOrbitListing (finListing (length+1)) _)
        (fun orbit=>electionHeadClassifiedFixedAFactorListing (electionSPActualFunctionFiberListing vertices source _ owner
          (permutationOrbitRepresentative _ orbit)) (electionRMTRingOriginalBodyCyclicPrivateReturn source length owner orbit) letter.val))

/-- The genuine cyclic source kernel counts the ENTIRE independent physical
owner/actual-return original BODY graph stock, at every containing BODY cutoff.
No numeric-character model is a hypothesis. -/
theorem election_ring_source_adams_ENTIRE_actual_cyclic_BODY_GRAPH_allocation_count_IS_genuine_source_kernel
    {U : Type} (vertices : FiniteListing U) (source : LabelIso U U) (length bodyBound : Nat)
    (letter : ElectionRMTRingForwardLetter) (within : vertices.elements.length≤bodyBound) :
    finiteCardinality ⟨electionRMTRingOriginalBodyCyclicGraphAllocationListing vertices source length letter⟩=
      electionRMTRingOriginalBodyCyclicKernel vertices source (length+1) (Nat.zero_lt_succ length) bodyBound letter := by
  let target:=cyclicPermutation (length+1) (Nat.zero_lt_succ length)
  let indices:=finListing (length+1)
  let owners:=electionRMTAllPhaseEquivariantOwnerListing vertices indices source target
  let cells:=fun (owner : ElectionSPActualEquivariantFunction source target) orbit=>
    electionHeadClassifiedFixedAFactorListing (electionSPActualFunctionFiberListing vertices source target owner
      (permutationOrbitRepresentative target orbit)) (electionRMTRingOriginalBodyCyclicPrivateReturn source length owner orbit) letter.val
  have cellCount (owner : ElectionSPActualEquivariantFunction source target) (orbit : PermutationOrbit target) :
      finiteCardinality ⟨cells owner orbit⟩=electionRMTRingOriginalBodySourceProfileWeight
        (electionBlockTreeHistogramSourceColumn vertices indices source target (electionSPActualOwnerHistogramMatrix vertices source target owner) orbit)
        bodyBound letter := by
    let points:=electionSPActualFunctionFiberListing vertices source target owner (permutationOrbitRepresentative target orbit)
    let returned:=electionRMTRingOriginalBodyCyclicPrivateReturn source length owner orbit
    have injection:=cardinality_injection ⟨points⟩ ⟨vertices⟩ (fun v=>v.val) (fun _ _ same=>Subtype.ext same)
    rw [cardinality_from_listing _ points,cardinality_from_listing _ vertices] at injection
    have size : points.elements.length≤vertices.elements.length := injection
    have counted:=election_ring_character_ENTIRE_original_FORWARD_BODY_GRAPH_count_IS_genuine_SOURCE
      points returned letter bodyBound (Nat.le_trans size within)
    change (cells owner orbit).elements.length=electionRMTRingOriginalBodySourceProfileWeight (actualPermutationNumericProfile points returned) bodyBound letter at counted
    have inventory:=election_block_tree_profiles_ENTIRE_actual_private_return_IS_unrestricted_column vertices indices source target owner orbit
      (permutationOrbitRepresentative target orbit) (permutation_orbit_representative_member target orbit)
      (finite_orbit_period_exact indices target orbit)
    exact (cardinality_from_listing _ (cells owner orbit)).trans (counted.trans
      (election_ring_source_matrix_ENTIRE_genuine_BODY_source_weight_inventory_invariant _ _ inventory bodyBound letter))
  have counted : finiteCardinality ⟨electionRMTRingOriginalBodyCyclicGraphAllocationListing vertices source length letter⟩=
      (owners.elements.map (fun owner=>((permutationOrbitListing indices target).elements.map (fun orbit=>
        electionRMTRingOriginalBodySourceProfileWeight (electionBlockTreeHistogramSourceColumn vertices indices source target
          (electionSPActualOwnerHistogramMatrix vertices source target owner) orbit) bodyBound letter)).prod)).sum := by
    rw [cardinality_sigma owners (fun owner=>⟨generalPiListing (permutationOrbitListing indices target) (cells owner)⟩)]
    apply congrArg List.sum
    apply List.map_congr_left
    intro owner _
    rw [cardinality_pi_general (permutationOrbitListing indices target) (fun orbit=>⟨cells owner orbit⟩) _]
    apply congrArg List.prod
    apply List.map_congr_left
    intro orbit _
    exact cellCount owner orbit
  exact counted.trans (election_rmt_all_phase_histogram_ENTIRE_actual_OWNER_weighted_GUARDED_MULTINOMIAL_PHASE_SUM vertices indices source target
    (fun matrix=>((permutationOrbitListing indices target).elements.map (fun orbit=>
      electionRMTRingOriginalBodySourceProfileWeight (electionBlockTreeHistogramSourceColumn vertices indices source target matrix orbit) bodyBound letter)).prod))

theorem election_ring_source_adams_ENTIRE_actual_cyclic_BODY_GRAPH_allocation_count_IS_complete_phase_count
    {U : Type} (vertices : FiniteListing U) (source : LabelIso U U) (length bodyBound : Nat)
    (letter : ElectionRMTRingForwardLetter) (within : vertices.elements.length≤bodyBound) :
    finiteCardinality ⟨electionRMTRingOriginalBodyCyclicGraphAllocationListing vertices source length letter⟩=
      electionRMTRingOriginalBodyCyclicAtomCount bodyBound letter length (actualPermutationNumericProfile vertices source) :=
  (election_ring_source_adams_ENTIRE_actual_cyclic_BODY_GRAPH_allocation_count_IS_genuine_source_kernel
    vertices source length bodyBound letter within).trans
    (election_ring_source_adams_ENTIRE_original_BODY_cyclic_guarded_kernel_IS_complete_phase_count vertices source _ rfl length bodyBound letter)

theorem election_ring_source_adams_ENTIRE_actual_cyclic_BODY_GRAPH_allocation_FULL_normalization_IS_literal_ADAMS
    {U : Type} (vertices : FiniteListing U) (source : LabelIso U U) (length productBound bodyBound : Nat)
    (letter : ElectionRMTRingForwardLetter) (productFits : vertices.elements.length≤productBound)
    (bodyFits : vertices.elements.length≤bodyBound) :
    mkRat (finiteCardinality ⟨electionRMTRingOriginalBodyCyclicGraphAllocationListing vertices source length letter⟩ : Int)
      (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices source))=
      electionRationalCycleGet (electionRationalCycleAdams productBound
        (electionRMTRingOriginalForwardBodyCharacterSource letter bodyBound) (length+1))
        (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices source)) := by
  rw [election_ring_source_adams_ENTIRE_actual_cyclic_BODY_GRAPH_allocation_count_IS_complete_phase_count vertices source length bodyBound letter bodyFits]
  exact election_ring_source_adams_ENTIRE_original_BODY_atom_IS_actual_sparse_ADAMS_getter length productBound bodyBound letter _
    (by rw [actual_permutation_numeric_profile_weight];exact productFits)
    (by rw [actual_permutation_numeric_profile_weight];exact bodyFits)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_source_adams_ENTIRE_original_BODY_atom_count_inventory_invariant
    (bodyBound : Nat) (letter : ElectionRMTRingForwardLetter) (length : Nat)
    (first second : NumericCycleProfile) (same : first.multiplicity=second.multiplicity) :
    electionRMTRingOriginalBodyCyclicAtomCount bodyBound letter length first=
      electionRMTRingOriginalBodyCyclicAtomCount bodyBound letter length second := by
  have transfer (a b : NumericCycleProfile) (same : a.multiplicity=b.multiplicity)
      (divisible : NumericCycleProfileDivisible a (length+1)) : NumericCycleProfileDivisible b (length+1) := by
    intro i occupied
    have within : i.val≤a.bound := by
      apply Classical.byContradiction
      intro above
      have empty:=a.outside i.val (by omega)
      rw [congrFun same i.val] at empty
      omega
    exact divisible ⟨i.val,by omega⟩ ((congrFun same i.val).symm ▸ occupied)
  have divides : NumericCycleProfileDivisible first (length+1)↔NumericCycleProfileDivisible second (length+1) :=
    ⟨transfer first second same,transfer second first same.symm⟩
  have quotient : (numericCycleProfileQuotient first (length+1) (Nat.zero_lt_succ length)).multiplicity=
      (numericCycleProfileQuotient second (length+1) (Nat.zero_lt_succ length)).multiplicity :=
    funext (fun q=>congrFun same ((length+1)*q))
  unfold electionRMTRingOriginalBodyCyclicAtomCount
  rw [divides,numeric_cycle_profile_cycle_count_invariant first second same,
    election_ring_source_matrix_ENTIRE_genuine_BODY_source_weight_inventory_invariant _ _ quotient bodyBound letter]

/-- Full independent physical allocation of an ARBITRARY mixed return word.
Every step selects ALL invariant private support, all actual cyclic phases and
one genuine original classified BODY graph per target return. The complement
is independently allocated to the remaining word. No parent grammar is assumed. -/
noncomputable def ElectionRMTRingOriginalMixedBodyGraphAllocation :
    List (Nat×ElectionRMTRingForwardLetter)→{U : Type}→LabelIso U U→Type
  | [],U,_=>{_u : Unit // ∀ _v : U,False}
  | atom::rest,_,source=>Sigma (fun selected : InvariantPredicate source=>
      ElectionRMTRingOriginalBodyCyclicGraphAllocation (invariantSubsetPermutation source selected) atom.fst atom.snd ×
        ElectionRMTRingOriginalMixedBodyGraphAllocation rest
          (invariantSubsetPermutation source (complementInvariantPredicate source selected)))

noncomputable def electionRMTRingOriginalMixedBodyGraphAllocationListing :
    (word : List (Nat×ElectionRMTRingForwardLetter))→{U : Type}→(vertices : FiniteListing U)→(source : LabelIso U U)→
      FiniteListing (ElectionRMTRingOriginalMixedBodyGraphAllocation word source)
  | [],_,_,_=>subtypeListing unitListing (fun _=>∀ _v,False)
  | atom::rest,_,vertices,source=>sigmaListing (invariantPredicateListing vertices source) (fun selected=>productListing
      (electionRMTRingOriginalBodyCyclicGraphAllocationListing (subtypeListing vertices selected.val)
        (invariantSubsetPermutation source selected) atom.fst atom.snd)
      (electionRMTRingOriginalMixedBodyGraphAllocationListing rest (subtypeListing vertices (fun v=>¬selected.val v))
        (invariantSubsetPermutation source (complementInvariantPredicate source selected))))

noncomputable def electionRMTRingOriginalMixedBodyGraphCount (bodyBound : Nat) :
    List (Nat×ElectionRMTRingForwardLetter)→NumericCycleProfile→Nat
  | [],profile=>if numericCycleProfileWeight profile=0 then 1 else 0
  | atom::rest,profile=>electionHeadNumericWholeConvolution
      (electionRMTRingOriginalBodyCyclicAtomCount bodyBound atom.snd atom.fst)
      (electionRMTRingOriginalMixedBodyGraphCount bodyBound rest) profile

theorem election_ring_source_adams_ENTIRE_ALL_mixed_WORD_BODY_GRAPH_counts_inventory_invariant
    (bodyBound : Nat) (word : List (Nat×ElectionRMTRingForwardLetter))
    (first second : NumericCycleProfile) (same : first.multiplicity=second.multiplicity) :
    electionRMTRingOriginalMixedBodyGraphCount bodyBound word first=
      electionRMTRingOriginalMixedBodyGraphCount bodyBound word second := by
  induction word generalizing first second with
  | nil=>simp only [electionRMTRingOriginalMixedBodyGraphCount,numeric_cycle_profile_weight_invariant first second same]
  | cons atom rest ih=>
    exact election_head_product_ENTIRE_numeric_WHOLE_convolution_PROFILE_invariant _ _
      (election_ring_source_adams_ENTIRE_original_BODY_atom_count_inventory_invariant bodyBound atom.snd atom.fst)
      (fun a b same=>ih a b same) first second same

theorem election_ring_source_adams_ENTIRE_actual_private_subset_size_le
    {U : Type} (vertices : FiniteListing U) (selected : U→Prop) :
    (subtypeListing vertices selected).elements.length≤vertices.elements.length := by
  have injection:=cardinality_injection ⟨subtypeListing vertices selected⟩ ⟨vertices⟩ (fun v=>v.val) (fun _ _ same=>Subtype.ext same)
  rw [cardinality_from_listing _ (subtypeListing vertices selected),cardinality_from_listing _ vertices] at injection
  exact injection

/-- At EVERY mixed-word length, the explicit numeric recurrence counts the
ENTIRE independently specified physical-support/owner/actual-return original
BODY graph stock. Both empty and repeated-cycle populations are retained. -/
theorem election_ring_source_adams_ENTIRE_ALL_mixed_WORD_actual_BODY_GRAPH_allocation_count_IS_complete_numeric_convolution
    (word : List (Nat×ElectionRMTRingForwardLetter)) {U : Type} (vertices : FiniteListing U) (source : LabelIso U U)
    (bodyBound : Nat) (within : vertices.elements.length≤bodyBound) :
    finiteCardinality ⟨electionRMTRingOriginalMixedBodyGraphAllocationListing word vertices source⟩=
      electionRMTRingOriginalMixedBodyGraphCount bodyBound word (actualPermutationNumericProfile vertices source) := by
  induction word generalizing U with
  | nil=>
    have empty : (∀ v : U,False)↔vertices.elements.length=0 := by
      constructor
      · intro absent
        exact congrArg List.length (finite_listing_empty vertices absent)
      · intro none v
        have positive:=finite_listing_positive vertices v
        omega
    change finiteCardinality ⟨subtypeListing unitListing (fun _ : Unit=>∀ _v : U,False)⟩=
      if numericCycleProfileWeight (actualPermutationNumericProfile vertices source)=0 then 1 else 0
    rw [actual_permutation_numeric_profile_weight]
    by_cases absent : ∀ v : U,False
    · rw [ite_eq_left (empty.mp absent)]
      have count:=cardinality_bijection ⟨subtypeListing unitListing (fun _ : Unit=>∀ _v : U,False)⟩ ⟨unitListing⟩
        (fun _=>()) (fun _=>⟨(),absent⟩)
        (fun point=>Subtype.ext (by cases point.val;rfl)) (fun point=>by cases point;rfl)
      exact count.trans (by rw [cardinality_from_listing _ unitListing];rfl)
    · rw [ite_eq_right (fun none=>absent (empty.mpr none))]
      have none:=finite_listing_empty (subtypeListing unitListing (fun _ : Unit=>∀ _v : U,False)) (fun point=>absent point.property)
      rw [cardinality_from_listing _ (subtypeListing unitListing (fun _ : Unit=>∀ _v : U,False)),none]
      rfl
  | cons atom rest ih=>
    let selections:=invariantPredicateListing vertices source
    let left:=fun selected : InvariantPredicate source=>electionRMTRingOriginalBodyCyclicGraphAllocationListing
      (subtypeListing vertices selected.val) (invariantSubsetPermutation source selected) atom.fst atom.snd
    let right:=fun selected : InvariantPredicate source=>electionRMTRingOriginalMixedBodyGraphAllocationListing rest
      (subtypeListing vertices (fun v=>¬selected.val v)) (invariantSubsetPermutation source (complementInvariantPredicate source selected))
    change finiteCardinality ⟨sigmaListing selections (fun selected=>productListing (left selected) (right selected))⟩=
      electionHeadNumericWholeConvolution (electionRMTRingOriginalBodyCyclicAtomCount bodyBound atom.snd atom.fst)
        (electionRMTRingOriginalMixedBodyGraphCount bodyBound rest) (actualPermutationNumericProfile vertices source)
    rw [cardinality_sigma selections (fun selected=>⟨productListing (left selected) (right selected)⟩)]
    refine (congrArg List.sum (List.map_congr_left (fun selected _=>?_))).trans
      (election_head_product_ENTIRE_actual_PHYSICAL_support_sum_IS_numeric_WHOLE_convolution vertices source _ _
        (election_ring_source_adams_ENTIRE_original_BODY_atom_count_inventory_invariant bodyBound atom.snd atom.fst)
        (election_ring_source_adams_ENTIRE_ALL_mixed_WORD_BODY_GRAPH_counts_inventory_invariant bodyBound rest))
    rw [cardinality_product ⟨left selected⟩ ⟨right selected⟩]
    have l:=election_ring_source_adams_ENTIRE_actual_cyclic_BODY_GRAPH_allocation_count_IS_complete_phase_count
      (subtypeListing vertices selected.val) (invariantSubsetPermutation source selected) atom.fst bodyBound atom.snd
      (Nat.le_trans (election_ring_source_adams_ENTIRE_actual_private_subset_size_le vertices selected.val) within)
    have r:=ih (subtypeListing vertices (fun v=>¬selected.val v))
      (invariantSubsetPermutation source (complementInvariantPredicate source selected))
      (Nat.le_trans (election_ring_source_adams_ENTIRE_actual_private_subset_size_le vertices _) within)
    exact (congrArg (fun count=>count*finiteCardinality ⟨right selected⟩) l).trans
      (congrArg (fun count=>electionRMTRingOriginalBodyCyclicAtomCount bodyBound atom.snd atom.fst
        (actualMarkedNumericProfile vertices source selected)*count) r)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Literal protected sparse Adams and Cauchy multiplication on an ARBITRARY
mixed original BODY return word. Periods are positive by construction. -/
noncomputable def electionRMTRingOriginalMixedBodySourceProduct (productBound bodyBound : Nat) :
    List (Nat×ElectionRMTRingForwardLetter)→ElectionRationalCycleTable
  | []=>electionRationalCycleOne
  | atom::rest=>electionRationalCycleMul productBound
      (electionRationalCycleAdams productBound (electionRMTRingOriginalForwardBodyCharacterSource atom.snd bodyBound) (atom.fst+1))
      (electionRMTRingOriginalMixedBodySourceProduct productBound bodyBound rest)

theorem election_ring_source_adams_ENTIRE_ALL_mixed_WORD_actual_SOURCE_products_unique_ordered
    (productBound bodyBound : Nat) (word : List (Nat×ElectionRMTRingForwardLetter)) :
    electionRationalCycleUnique (electionRMTRingOriginalMixedBodySourceProduct productBound bodyBound word) ∧
      ElectionRationalCycleOrdered (electionRMTRingOriginalMixedBodySourceProduct productBound bodyBound word) := by
  cases word with
  | nil=>exact ⟨election_rational_cycle_ENTIRE_one_unique,election_rational_cycle_ENTIRE_one_ordered⟩
  | cons atom rest=>exact ⟨election_rational_cycle_ENTIRE_mul_unique _ _ _,election_rational_cycle_ENTIRE_mul_ordered _ _ _⟩

/-- EVERY profile and mixed-word length: literal sparse Adams/Cauchy source
products equal the independently derived full-profile convolution count over
all actual cyclic phases and original BODY returns, divided by the FULL
private centralizer. No scalar character model or fixed prefix is assumed. -/
theorem election_ring_source_adams_ENTIRE_ALL_mixed_WORD_actual_SOURCE_product_IS_FULL_normalized_GRAPH_convolution
    (productBound bodyBound : Nat) (productWithinBody : productBound≤bodyBound)
    (word : List (Nat×ElectionRMTRingForwardLetter)) (profile : NumericCycleProfile)
    (within : numericCycleProfileWeight profile≤productBound) :
    electionRationalCycleGet (electionRMTRingOriginalMixedBodySourceProduct productBound bodyBound word) (unrestrictedCycleProfileWord profile)=
      mkRat (electionRMTRingOriginalMixedBodyGraphCount bodyBound word profile : Int) (numericCycleCentralizerFactor profile) := by
  induction word generalizing profile with
  | nil=>
    change electionRationalCycleGet electionRationalCycleOne (unrestrictedCycleProfileWord profile)=
      mkRat ((if numericCycleProfileWeight profile=0 then 1 else 0 : Nat) : Int) (numericCycleCentralizerFactor profile)
    rw [election_rational_cycle_ENTIRE_one_numeric_profile_get]
    by_cases empty : numericCycleProfileWeight profile=0
    · have noCycles : numericCycleProfileCycleCount profile=0 := by
        apply Classical.byContradiction
        intro present
        have positive:=numeric_nonempty_profile_weight_positive profile present
        omega
      have noInventory:=election_block_adams_ENTIRE_ZERO_cycle_count_ALL_inventory_ZERO profile noCycles
      rw [ite_eq_left empty,ite_eq_left empty,election_block_adams_ENTIRE_ZERO_inventory_centralizer_ONE profile noInventory,mk_rat_integer]
      rfl
    · rw [ite_eq_right empty,ite_eq_right empty,Int.natCast_zero,Rat.zero_mkRat]
  | cons atom rest ih=>
    let left:=electionRationalCycleAdams productBound (electionRMTRingOriginalForwardBodyCharacterSource atom.snd bodyBound) (atom.fst+1)
    let right:=electionRMTRingOriginalMixedBodySourceProduct productBound bodyBound rest
    have bodyProperties:=election_ring_source_adams_ENTIRE_genuine_BODY_source_unique_ordered atom.snd bodyBound
    have leftUnique:=election_rational_cycle_ENTIRE_Adams_unique productBound _ bodyProperties.1 (atom.fst+1) (Nat.zero_lt_succ atom.fst)
    have leftOrdered:=election_rational_cycle_ENTIRE_Adams_ordered productBound _ bodyProperties.2 (atom.fst+1)
    have rightProperties:=election_ring_source_adams_ENTIRE_ALL_mixed_WORD_actual_SOURCE_products_unique_ordered productBound bodyBound rest
    exact election_head_product_ENTIRE_actual_SOURCE_MUL_IS_complete_WHOLE_support_coefficient productBound
      (electionRMTRingOriginalBodyCyclicAtomCount bodyBound atom.snd atom.fst)
      (electionRMTRingOriginalMixedBodyGraphCount bodyBound rest) left right leftOrdered rightProperties.2 leftUnique rightProperties.1
      (fun p fits=>(election_ring_source_adams_ENTIRE_original_BODY_atom_IS_actual_sparse_ADAMS_getter atom.fst productBound bodyBound
        atom.snd p fits (Nat.le_trans fits productWithinBody)).symm)
      (fun p fits=>ih p fits) profile within

/-- Load-bearing ALL-length actual source/ENTIRE independent physical GRAPH
allocation count join. Every invariant private support, phase, original BODY
graph, empty allocation and repeated cycle is retained; source and BODY cutoffs
are independent containing bounds. This is not yet the full R-ring regrouping. -/
theorem election_ring_source_adams_ENTIRE_ALL_mixed_WORD_actual_SOURCE_getter_IS_complete_PHYSICAL_BODY_GRAPH_allocation_count
    (productBound bodyBound : Nat) (productWithinBody : productBound≤bodyBound)
    (word : List (Nat×ElectionRMTRingForwardLetter)) {U : Type} (vertices : FiniteListing U) (source : LabelIso U U)
    (within : vertices.elements.length≤productBound) :
    electionRationalCycleGet (electionRMTRingOriginalMixedBodySourceProduct productBound bodyBound word)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices source))=
      mkRat (finiteCardinality ⟨electionRMTRingOriginalMixedBodyGraphAllocationListing word vertices source⟩ : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices source)) := by
  have getter:=election_ring_source_adams_ENTIRE_ALL_mixed_WORD_actual_SOURCE_product_IS_FULL_normalized_GRAPH_convolution
    productBound bodyBound productWithinBody word (actualPermutationNumericProfile vertices source)
    (by rw [actual_permutation_numeric_profile_weight];exact within)
  have counted:=election_ring_source_adams_ENTIRE_ALL_mixed_WORD_actual_BODY_GRAPH_allocation_count_IS_complete_numeric_convolution
    word vertices source bodyBound (Nat.le_trans within productWithinBody)
  exact getter.trans (congrArg (fun count : Nat=>mkRat (count : Int) (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices source))) counted.symm)

/-- The actual source Counter centralizer and rational integer extraction
recover the complete physical BODY-return allocation population for EVERY
mixed word and original private permutation, with no finite-order substitute. -/
theorem election_ring_source_adams_ENTIRE_ALL_mixed_WORD_actual_SOURCE_native_INTEGER_IS_complete_PHYSICAL_BODY_GRAPH_allocation_count
    (productBound bodyBound : Nat) (productWithinBody : productBound≤bodyBound)
    (word : List (Nat×ElectionRMTRingForwardLetter)) {U : Type} (vertices : FiniteListing U) (source : LabelIso U U)
    (within : vertices.elements.length≤productBound) :
    (electionRationalCycleGet (electionRMTRingOriginalMixedBodySourceProduct productBound bodyBound word)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices source))*
      (electionSourceCycleCentralizer (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices source)) : Rat)).floor.toNat=
      finiteCardinality ⟨electionRMTRingOriginalMixedBodyGraphAllocationListing word vertices source⟩ := by
  rw [election_ring_source_adams_ENTIRE_ALL_mixed_WORD_actual_SOURCE_getter_IS_complete_PHYSICAL_BODY_GRAPH_allocation_count
    productBound bodyBound productWithinBody word vertices source within,
    election_source_cycle_centralizer_ENTIRE_numeric_profile,
    election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),
    Rat.floor_intCast,Int.toNat_natCast]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- BOTH actual private-fiber maps between two points of ONE genuine target
orbit. Every physical vertex moves by the specified original sigma power. -/
def electionRMTRingActualOwnerFiberPhaseLabels {U I : Type}
    (source : LabelIso U U) (slots : LabelIso I I) (owner : ElectionSPActualEquivariantFunction source slots)
    (first last : I) (power : Nat) (reaches : (slots.power power).forward first=last) :
    LabelIso (ElectionSPActualFunctionFiber source slots owner first) (ElectionSPActualFunctionFiber source slots owner last) where
  forward v:=⟨(source.power power).forward v.val,
    (election_sp_owner_phases_ENTIRE_actual_function_power source slots owner power v.val).trans
      ((congrArg (slots.power power).forward v.property).trans reaches)⟩
  backward v:=⟨(source.power power).backward v.val,by
    apply label_iso_injective (slots.power power)
    exact (election_sp_owner_phases_ENTIRE_actual_function_power source slots owner power ((source.power power).backward v.val)).symm.trans
      ((congrArg owner.val ((source.power power).right_inverse v.val)).trans (v.property.trans reaches.symm))⟩
  left_inverse v:=Subtype.ext ((source.power power).left_inverse v.val)
  right_inverse v:=Subtype.ext ((source.power power).right_inverse v.val)

theorem election_ring_allocation_ENTIRE_actual_owner_fiber_PHASE_preserves_private_RETURN
    {U I : Type} (source : LabelIso U U) (slots : LabelIso I I) (owner : ElectionSPActualEquivariantFunction source slots)
    (first last : I) (power period : Nat) (reaches : (slots.power power).forward first=last)
    (firstReturn : (slots.power period).forward first=first) (lastReturn : (slots.power period).forward last=last)
    (v : ElectionSPActualFunctionFiber source slots owner first) :
    (electionRMTRingActualOwnerFiberPhaseLabels source slots owner first last power reaches).forward
      ((electionSPActualFunctionFiberReturn source slots owner first period firstReturn).forward v)=
      (electionSPActualFunctionFiberReturn source slots owner last period lastReturn).forward
        ((electionRMTRingActualOwnerFiberPhaseLabels source slots owner first last power reaches).forward v) := by
  apply Subtype.ext
  change (source.power power).forward ((source.power period).forward v.val)=
    (source.power period).forward ((source.power power).forward v.val)
  exact (label_power_add_apply source power period v.val).symm.trans
    ((congrArg (fun n=>(source.power n).forward v.val) (Nat.add_comm power period)).trans
      (label_power_add_apply source period power v.val))

/-- BOTH original classified BODY graph maps under the actual private phase
transport. Original directed edges, both poles, fixedness and class survive. -/
noncomputable def electionRMTRingActualReturnedBodyPhaseLabels {U I : Type}
    (vertices : FiniteListing U) (source : LabelIso U U) (slots : LabelIso I I)
    (owner : ElectionSPActualEquivariantFunction source slots)
    (first last : I) (power period : Nat) (reaches : (slots.power power).forward first=last)
    (firstReturn : (slots.power period).forward first=first) (lastReturn : (slots.power period).forward last=last)
    (letter : ElectionRMTRingForwardLetter) :
    LabelIso (ElectionHeadClassifiedFixedAFactor (electionSPActualFunctionFiberReturn source slots owner first period firstReturn) letter.val)
      (ElectionHeadClassifiedFixedAFactor (electionSPActualFunctionFiberReturn source slots owner last period lastReturn) letter.val) :=
  electionHeadClassifiedFixedAFactorLabels (electionSPActualFunctionFiberListing vertices source slots owner first)
    (electionSPActualFunctionFiberListing vertices source slots owner last)
    (electionRMTRingActualOwnerFiberPhaseLabels source slots owner first last power reaches) _ _
    (election_ring_allocation_ENTIRE_actual_owner_fiber_PHASE_preserves_private_RETURN source slots owner first last power period reaches firstReturn lastReturn)
    letter.val

/-- A generic genuine returned-BODY family uses the actual target roster and
its exact periods. No recovered frame, source decoder or parent gate occurs. -/
noncomputable def electionRMTRingActualOwnerBodyReturn {U I : Type}
    (source : LabelIso U U) (indices : FiniteListing I) (slots : LabelIso I I)
    (owner : ElectionSPActualEquivariantFunction source slots) (orbit : PermutationOrbit slots) :=
  electionSPActualFunctionFiberReturn source slots owner (permutationOrbitRepresentative slots orbit)
    (finiteOrbitPeriod indices slots orbit) (finite_orbit_period_exact indices slots orbit).2.1

abbrev ElectionRMTRingActualReturnedBodyAllocation {U I : Type}
    (source : LabelIso U U) (indices : FiniteListing I) (slots : LabelIso I I)
    (letters : PermutationOrbit slots→ElectionRMTRingForwardLetter) :=
  Sigma (fun owner : ElectionSPActualEquivariantFunction source slots=>
    (orbit : PermutationOrbit slots)→ElectionHeadClassifiedFixedAFactor
      (electionRMTRingActualOwnerBodyReturn source indices slots owner orbit) (letters orbit).val)

noncomputable def electionRMTRingActualReturnedBodyAllocationListing {U I : Type}
    (vertices : FiniteListing U) (source : LabelIso U U) (indices : FiniteListing I) (slots : LabelIso I I)
    (letters : PermutationOrbit slots→ElectionRMTRingForwardLetter) :
    FiniteListing (ElectionRMTRingActualReturnedBodyAllocation source indices slots letters) :=
  sigmaListing (electionRMTAllPhaseEquivariantOwnerListing vertices indices source slots) (fun owner=>
    generalPiListing (permutationOrbitListing indices slots) (fun orbit=>electionHeadClassifiedFixedAFactorListing
      (electionSPActualFunctionFiberListing vertices source slots owner (permutationOrbitRepresentative slots orbit))
      (electionRMTRingActualOwnerBodyReturn source indices slots owner orbit) (letters orbit).val))

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The target representative change is an ACTUAL bounded target-orbit phase,
derived from the genuine conjugacy and exact original period. -/
noncomputable def electionRMTRingTargetRepresentativePhase {I J : Type}
    (indices : FiniteListing I) (slots : LabelIso I I) (target : LabelIso J J)
    (labels : LabelIso I J) (commutes : ∀ i,labels.forward (slots.forward i)=target.forward (labels.forward i))
    (orbit : PermutationOrbit slots) :
    {phase : Fin (finiteOrbitPeriod indices slots orbit) //
      (target.power phase.val).forward (labels.forward (permutationOrbitRepresentative slots orbit))=
        permutationOrbitRepresentative target ((equivariantOrbitLabels labels slots target commutes).forward orbit)} := by
  let maps:=equivariantOrbitLabels labels slots target commutes
  let first:=labels.forward (permutationOrbitRepresentative slots orbit)
  let last:=permutationOrbitRepresentative target (maps.forward orbit)
  have member : permutationOrbitOf target first=maps.forward orbit :=
    congrArg maps.forward (permutation_orbit_representative_member slots orbit)
  have same : SamePermutationOrbit target first last :=
    permutation_orbit_eq_iff.mp (member.trans (permutation_orbit_representative_member target _).symm)
  have exactFirst:=election_rmt_boundary_cycles_ENTIRE_injective_function_exact_period slots target
    ⟨labels.forward,commutes⟩ (fun _ _ equal=>label_iso_injective labels equal) _ _ (finite_orbit_period_exact indices slots orbit)
  let witness:=exact_period_orbit_coordinate exactFirst same
  exact ⟨Classical.choose witness,Classical.choose_spec witness⟩

/-- BOTH complete private-fiber maps: genuine private conjugacy followed by
the derived original target phase. No representative alignment is assumed. -/
noncomputable def electionRMTRingTwoPopulationReturnedBodyFiberLabels {U W I J : Type}
    (source : LabelIso U U) (targetSource : LabelIso W W) (indices : FiniteListing I)
    (slots : LabelIso I I) (targetSlots : LabelIso J J)
    (privateLabels : LabelIso U W) (baseLabels : LabelIso I J)
    (baseCommutes : ∀ i,baseLabels.forward (slots.forward i)=targetSlots.forward (baseLabels.forward i))
    (first : ElectionSPActualEquivariantFunction source slots) (second : ElectionSPActualEquivariantFunction targetSource targetSlots)
    (owners : ∀ v,second.val (privateLabels.forward v)=baseLabels.forward (first.val v)) (orbit : PermutationOrbit slots) :
    LabelIso (ElectionSPActualFunctionFiber source slots first (permutationOrbitRepresentative slots orbit))
      (ElectionSPActualFunctionFiber targetSource targetSlots second (permutationOrbitRepresentative targetSlots
        ((equivariantOrbitLabels baseLabels slots targetSlots baseCommutes).forward orbit))) :=
  (electionBlockTreeTwoPopulationOwnerFiberLabels source targetSource slots targetSlots privateLabels baseLabels first second owners _).trans
    (electionRMTRingActualOwnerFiberPhaseLabels targetSource targetSlots second _ _
      (electionRMTRingTargetRepresentativePhase indices slots targetSlots baseLabels baseCommutes orbit).val.val
      (electionRMTRingTargetRepresentativePhase indices slots targetSlots baseLabels baseCommutes orbit).property)

theorem election_ring_allocation_ENTIRE_two_population_BODY_fiber_maps_preserve_ACTUAL_private_RETURN
    {U W I J : Type} (source : LabelIso U U) (targetSource : LabelIso W W)
    (indices : FiniteListing I) (targets : FiniteListing J) (slots : LabelIso I I) (targetSlots : LabelIso J J)
    (privateLabels : LabelIso U W) (baseLabels : LabelIso I J)
    (privateCommutes : ∀ v,privateLabels.forward (source.forward v)=targetSource.forward (privateLabels.forward v))
    (baseCommutes : ∀ i,baseLabels.forward (slots.forward i)=targetSlots.forward (baseLabels.forward i))
    (first : ElectionSPActualEquivariantFunction source slots) (second : ElectionSPActualEquivariantFunction targetSource targetSlots)
    (owners : ∀ v,second.val (privateLabels.forward v)=baseLabels.forward (first.val v))
    (orbit : PermutationOrbit slots) (v : ElectionSPActualFunctionFiber source slots first (permutationOrbitRepresentative slots orbit)) :
    (electionRMTRingTwoPopulationReturnedBodyFiberLabels source targetSource indices slots targetSlots privateLabels baseLabels baseCommutes first second owners orbit).forward
      ((electionRMTRingActualOwnerBodyReturn source indices slots first orbit).forward v)=
      (electionRMTRingActualOwnerBodyReturn targetSource targets targetSlots second
        ((equivariantOrbitLabels baseLabels slots targetSlots baseCommutes).forward orbit)).forward
        ((electionRMTRingTwoPopulationReturnedBodyFiberLabels source targetSource indices slots targetSlots privateLabels baseLabels baseCommutes first second owners orbit).forward v) := by
  let maps:=equivariantOrbitLabels baseLabels slots targetSlots baseCommutes
  have periods : finiteOrbitPeriod indices slots orbit=finiteOrbitPeriod targets targetSlots (maps.forward orbit) :=
    (finite_orbit_length_eq_period indices slots orbit).symm.trans
      ((equivariant_orbit_length_preserved indices targets slots targetSlots baseLabels.forward (label_iso_injective baseLabels) baseCommutes orbit).trans
        (finite_orbit_length_eq_period targets targetSlots (maps.forward orbit)))
  let phase:=electionRMTRingTargetRepresentativePhase indices slots targetSlots baseLabels baseCommutes orbit
  apply Subtype.ext
  change (targetSource.power phase.val.val).forward (privateLabels.forward ((source.power (finiteOrbitPeriod indices slots orbit)).forward v.val))=
    (targetSource.power (finiteOrbitPeriod targets targetSlots (maps.forward orbit))).forward
      ((targetSource.power phase.val.val).forward (privateLabels.forward v.val))
  rw [election_conjugacy_ENTIRE_original_vertex_power privateLabels source targetSource privateCommutes,←periods]
  exact (label_power_add_apply targetSource phase.val.val (finiteOrbitPeriod indices slots orbit) (privateLabels.forward v.val)).symm.trans
    ((congrArg (fun n=>(targetSource.power n).forward (privateLabels.forward v.val)) (Nat.add_comm _ _)).trans
      (label_power_add_apply targetSource (finiteOrbitPeriod indices slots orbit) phase.val.val (privateLabels.forward v.val)))

/-- BOTH original classified BODY graph maps on their real selected private
carriers and real return powers, including all domain/pole/class conditions. -/
noncomputable def electionRMTRingTwoPopulationReturnedBodyGraphLabels {U W I J : Type}
    (vertices : FiniteListing U) (targetVertices : FiniteListing W) (source : LabelIso U U) (targetSource : LabelIso W W)
    (indices : FiniteListing I) (targets : FiniteListing J) (slots : LabelIso I I) (targetSlots : LabelIso J J)
    (privateLabels : LabelIso U W) (baseLabels : LabelIso I J)
    (privateCommutes : ∀ v,privateLabels.forward (source.forward v)=targetSource.forward (privateLabels.forward v))
    (baseCommutes : ∀ i,baseLabels.forward (slots.forward i)=targetSlots.forward (baseLabels.forward i))
    (first : ElectionSPActualEquivariantFunction source slots) (second : ElectionSPActualEquivariantFunction targetSource targetSlots)
    (owners : ∀ v,second.val (privateLabels.forward v)=baseLabels.forward (first.val v))
    (orbit : PermutationOrbit slots) (letter : ElectionRMTRingForwardLetter) :
    LabelIso (ElectionHeadClassifiedFixedAFactor (electionRMTRingActualOwnerBodyReturn source indices slots first orbit) letter.val)
      (ElectionHeadClassifiedFixedAFactor (electionRMTRingActualOwnerBodyReturn targetSource targets targetSlots second
        ((equivariantOrbitLabels baseLabels slots targetSlots baseCommutes).forward orbit)) letter.val) :=
  electionHeadClassifiedFixedAFactorLabels (electionSPActualFunctionFiberListing vertices source slots first (permutationOrbitRepresentative slots orbit))
    (electionSPActualFunctionFiberListing targetVertices targetSource targetSlots second (permutationOrbitRepresentative targetSlots _))
    (electionRMTRingTwoPopulationReturnedBodyFiberLabels source targetSource indices slots targetSlots privateLabels baseLabels baseCommutes first second owners orbit) _ _
    (election_ring_allocation_ENTIRE_two_population_BODY_fiber_maps_preserve_ACTUAL_private_RETURN
      source targetSource indices targets slots targetSlots privateLabels baseLabels privateCommutes baseCommutes first second owners orbit) letter.val

noncomputable def electionRMTRingActualReturnedBodyTwoPopulationLabels {U W I J : Type}
    (vertices : FiniteListing U) (targetVertices : FiniteListing W) (source : LabelIso U U) (targetSource : LabelIso W W)
    (indices : FiniteListing I) (targets : FiniteListing J) (slots : LabelIso I I) (targetSlots : LabelIso J J)
    (privateLabels : LabelIso U W) (baseLabels : LabelIso I J)
    (privateCommutes : ∀ v,privateLabels.forward (source.forward v)=targetSource.forward (privateLabels.forward v))
    (baseCommutes : ∀ i,baseLabels.forward (slots.forward i)=targetSlots.forward (baseLabels.forward i))
    (letters : PermutationOrbit slots→ElectionRMTRingForwardLetter) (targetLetters : PermutationOrbit targetSlots→ElectionRMTRingForwardLetter)
    (classes : ∀ orbit,targetLetters ((equivariantOrbitLabels baseLabels slots targetSlots baseCommutes).forward orbit)=letters orbit) :
    LabelIso (ElectionRMTRingActualReturnedBodyAllocation source indices slots letters)
      (ElectionRMTRingActualReturnedBodyAllocation targetSource targets targetSlots targetLetters) := by
  let owners:=electionBlockTreeTwoPopulationOwnerLabels source targetSource slots targetSlots privateLabels baseLabels privateCommutes baseCommutes
  let orbits:=equivariantOrbitLabels baseLabels slots targetSlots baseCommutes
  let targetFiber:=fun owner : ElectionSPActualEquivariantFunction targetSource targetSlots=>
    (orbit : PermutationOrbit targetSlots)→ElectionHeadClassifiedFixedAFactor
      (electionRMTRingActualOwnerBodyReturn targetSource targets targetSlots owner orbit) (targetLetters orbit).val
  refine (sigmaFiberwiseLabels _ (fun owner=>targetFiber (owners.forward owner)) (fun owner=>?_)).trans
    (dependentSigmaReindexLabels owners targetFiber)
  refine (dependentPiFiberwiseLabels _ (fun orbit=>ElectionHeadClassifiedFixedAFactor
      (electionRMTRingActualOwnerBodyReturn targetSource targets targetSlots (owners.forward owner) (orbits.forward orbit))
      (targetLetters (orbits.forward orbit)).val) (fun orbit=>?_)).trans
    (dependentPiReindexLabels orbits (fun orbit=>ElectionHeadClassifiedFixedAFactor
      (electionRMTRingActualOwnerBodyReturn targetSource targets targetSlots (owners.forward owner) orbit) (targetLetters orbit).val)).symm
  exact (electionRMTRingTwoPopulationReturnedBodyGraphLabels vertices targetVertices source targetSource indices targets slots targetSlots
    privateLabels baseLabels privateCommutes baseCommutes owner (owners.forward owner)
    (election_block_tree_profiles_ENTIRE_two_population_owner_EVERY_value source targetSource slots targetSlots privateLabels baseLabels privateCommutes baseCommutes owner)
    orbit (letters orbit)).trans (fiberEqualityLabels (fun letter : ElectionRMTRingForwardLetter=>ElectionHeadClassifiedFixedAFactor
      (electionRMTRingActualOwnerBodyReturn targetSource targets targetSlots (owners.forward owner) (orbits.forward orbit)) letter.val) (classes orbit).symm)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionRMTRingTargetOrbitEmbeddingPhase {I J : Type}
    (indices : FiniteListing I) (slots : LabelIso I I) (target : LabelIso J J) (embed : I→J)
    (injective : ∀ {i j},embed i=embed j→i=j) (commutes : ∀ i,embed (slots.forward i)=target.forward (embed i))
    (orbit : PermutationOrbit slots) :
    {phase : Fin (finiteOrbitPeriod indices slots orbit) //
      (target.power phase.val).forward (embed (permutationOrbitRepresentative slots orbit))=
        permutationOrbitRepresentative target (equivariantOrbitMap slots target embed commutes orbit)} := by
  let first:=embed (permutationOrbitRepresentative slots orbit)
  let last:=permutationOrbitRepresentative target (equivariantOrbitMap slots target embed commutes orbit)
  have member : permutationOrbitOf target first=equivariantOrbitMap slots target embed commutes orbit :=
    congrArg (equivariantOrbitMap slots target embed commutes) (permutation_orbit_representative_member slots orbit)
  have same : SamePermutationOrbit target first last:=
    permutation_orbit_eq_iff.mp (member.trans (permutation_orbit_representative_member target _).symm)
  have exactFirst:=election_rmt_boundary_cycles_ENTIRE_injective_function_exact_period slots target
    ⟨embed,commutes⟩ (fun _ _ equal=>injective equal) _ _ (finite_orbit_period_exact indices slots orbit)
  let witness:=exact_period_orbit_coordinate exactFirst same
  exact ⟨Classical.choose witness,Classical.choose_spec witness⟩

/-- BOTH returned BODY graph maps along a genuine target orbit embedding and
bijective actual private fibers. The entire private population need not be
bijective: this includes each independent side of a physical support split. -/
noncomputable def electionRMTRingEmbeddedReturnedBodyGraphLabels {U W I J : Type}
    (vertices : FiniteListing U) (targetVertices : FiniteListing W) (source : LabelIso U U) (targetSource : LabelIso W W)
    (indices : FiniteListing I) (targets : FiniteListing J) (slots : LabelIso I I) (targetSlots : LabelIso J J)
    (privateEmbed : U→W) (baseEmbed : I→J) (baseInjective : ∀ {i j},baseEmbed i=baseEmbed j→i=j)
    (privateCommutes : ∀ v,privateEmbed (source.forward v)=targetSource.forward (privateEmbed v))
    (baseCommutes : ∀ i,baseEmbed (slots.forward i)=targetSlots.forward (baseEmbed i))
    (first : ElectionSPActualEquivariantFunction source slots) (second : ElectionSPActualEquivariantFunction targetSource targetSlots)
    (seed : ∀ i,LabelIso (ElectionSPActualFunctionFiber source slots first i) (ElectionSPActualFunctionFiber targetSource targetSlots second (baseEmbed i)))
    (seedValues : ∀ i v,((seed i).forward v).val=privateEmbed v.val)
    (orbit : PermutationOrbit slots) (letter : ElectionRMTRingForwardLetter) :
    LabelIso (ElectionHeadClassifiedFixedAFactor (electionRMTRingActualOwnerBodyReturn source indices slots first orbit) letter.val)
      (ElectionHeadClassifiedFixedAFactor (electionRMTRingActualOwnerBodyReturn targetSource targets targetSlots second
        (equivariantOrbitMap slots targetSlots baseEmbed baseCommutes orbit)) letter.val) := by
  let i:=permutationOrbitRepresentative slots orbit
  let moved:=equivariantOrbitMap slots targetSlots baseEmbed baseCommutes orbit
  let j:=permutationOrbitRepresentative targetSlots moved
  let phase:=electionRMTRingTargetOrbitEmbeddingPhase indices slots targetSlots baseEmbed baseInjective baseCommutes orbit
  let cells:=(seed i).trans (electionRMTRingActualOwnerFiberPhaseLabels targetSource targetSlots second (baseEmbed i) j phase.val.val phase.property)
  have periods : finiteOrbitPeriod indices slots orbit=finiteOrbitPeriod targets targetSlots moved := by
    have firstPeriod:=election_rmt_boundary_cycles_ENTIRE_injective_function_exact_period slots targetSlots
      ⟨baseEmbed,baseCommutes⟩ (fun _ _ equal=>baseInjective equal) i _ (finite_orbit_period_exact indices slots orbit)
    have member : permutationOrbitOf targetSlots (baseEmbed i)=moved :=
      congrArg (equivariantOrbitMap slots targetSlots baseEmbed baseCommutes) (permutation_orbit_representative_member slots orbit)
    have same : SamePermutationOrbit targetSlots (baseEmbed i) j:=
      permutation_orbit_eq_iff.mp (member.trans (permutation_orbit_representative_member targetSlots moved).symm)
    have lastPeriod:=(exact_period_constant_on_orbit targetSlots (baseEmbed i) j _ same).mp firstPeriod
    exact exact_permutation_period_unique targetSlots j _ _ lastPeriod (finite_orbit_period_exact targets targetSlots moved)
  refine electionHeadClassifiedFixedAFactorLabels (electionSPActualFunctionFiberListing vertices source slots first i)
    (electionSPActualFunctionFiberListing targetVertices targetSource targetSlots second j) cells _ _ ?_ letter.val
  intro v
  apply Subtype.ext
  change (targetSource.power phase.val.val).forward ((seed i).forward
      ((electionRMTRingActualOwnerBodyReturn source indices slots first orbit).forward v)).val=
    (targetSource.power (finiteOrbitPeriod targets targetSlots moved)).forward
      ((targetSource.power phase.val.val).forward ((seed i).forward v).val)
  rw [seedValues,seedValues]
  change (targetSource.power phase.val.val).forward (privateEmbed ((source.power (finiteOrbitPeriod indices slots orbit)).forward v.val))=_
  have powers:=election_sp_owner_phases_ENTIRE_actual_function_power source targetSource ⟨privateEmbed,privateCommutes⟩
    (finiteOrbitPeriod indices slots orbit) v.val
  change privateEmbed ((source.power (finiteOrbitPeriod indices slots orbit)).forward v.val)=
    (targetSource.power (finiteOrbitPeriod indices slots orbit)).forward (privateEmbed v.val) at powers
  rw [powers,←periods]
  exact (label_power_add_apply targetSource phase.val.val (finiteOrbitPeriod indices slots orbit) (privateEmbed v.val)).symm.trans
    ((congrArg (fun n=>(targetSource.power n).forward (privateEmbed v.val)) (Nat.add_comm _ _)).trans
      (label_power_add_apply targetSource (finiteOrbitPeriod indices slots orbit) phase.val.val (privateEmbed v.val)))

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionRMTRingReturnedBodyFamilyPopulationLabels {U W I J : Type}
    (vertices : FiniteListing U) (targetVertices : FiniteListing W) (source : LabelIso U U) (targetSource : LabelIso W W)
    (indices : FiniteListing I) (targets : FiniteListing J) (slots : LabelIso I I) (targetSlots : LabelIso J J)
    (privateLabels : LabelIso U W) (baseLabels : LabelIso I J)
    (privateCommutes : ∀ v,privateLabels.forward (source.forward v)=targetSource.forward (privateLabels.forward v))
    (baseCommutes : ∀ i,baseLabels.forward (slots.forward i)=targetSlots.forward (baseLabels.forward i))
    (first : ElectionSPActualEquivariantFunction source slots) (second : ElectionSPActualEquivariantFunction targetSource targetSlots)
    (owners : ∀ v,second.val (privateLabels.forward v)=baseLabels.forward (first.val v))
    (letters : PermutationOrbit slots→ElectionRMTRingForwardLetter) (targetLetters : PermutationOrbit targetSlots→ElectionRMTRingForwardLetter)
    (classes : ∀ orbit,targetLetters ((equivariantOrbitLabels baseLabels slots targetSlots baseCommutes).forward orbit)=letters orbit) :
    LabelIso ((orbit : PermutationOrbit slots)→ElectionHeadClassifiedFixedAFactor
      (electionRMTRingActualOwnerBodyReturn source indices slots first orbit) (letters orbit).val)
      ((orbit : PermutationOrbit targetSlots)→ElectionHeadClassifiedFixedAFactor
        (electionRMTRingActualOwnerBodyReturn targetSource targets targetSlots second orbit) (targetLetters orbit).val) := by
  let orbits:=equivariantOrbitLabels baseLabels slots targetSlots baseCommutes
  refine (dependentPiFiberwiseLabels _ (fun orbit=>ElectionHeadClassifiedFixedAFactor
      (electionRMTRingActualOwnerBodyReturn targetSource targets targetSlots second (orbits.forward orbit)) (targetLetters (orbits.forward orbit)).val)
      (fun orbit=>?_)).trans (dependentPiReindexLabels orbits (fun orbit=>ElectionHeadClassifiedFixedAFactor
        (electionRMTRingActualOwnerBodyReturn targetSource targets targetSlots second orbit) (targetLetters orbit).val)).symm
  exact (electionRMTRingTwoPopulationReturnedBodyGraphLabels vertices targetVertices source targetSource indices targets slots targetSlots
    privateLabels baseLabels privateCommutes baseCommutes first second owners orbit (letters orbit)).trans
    (fiberEqualityLabels (fun letter : ElectionRMTRingForwardLetter=>ElectionHeadClassifiedFixedAFactor
      (electionRMTRingActualOwnerBodyReturn targetSource targets targetSlots second (orbits.forward orbit)) letter.val) (classes orbit).symm)

/-- BOTH complete direct-sum BODY family maps, on independently specified
owners and physical populations. Real base phases handle all representative
changes; no graph cardinality or assumed product supplies these inverses. -/
noncomputable def electionRMTRingDirectSumReturnedBodyFamilyLabels {A B I J : Type}
    (lefts : FiniteListing A) (rights : FiniteListing B) (firsts : FiniteListing I) (seconds : FiniteListing J)
    (leftSource : LabelIso A A) (rightSource : LabelIso B B) (first : LabelIso I I) (second : LabelIso J J)
    (left : ElectionSPActualEquivariantFunction leftSource first) (right : ElectionSPActualEquivariantFunction rightSource second)
    (letters : PermutationOrbit (first.sum second)→ElectionRMTRingForwardLetter) :
    LabelIso ((orbit : PermutationOrbit (first.sum second))→ElectionHeadClassifiedFixedAFactor
      (electionRMTRingActualOwnerBodyReturn (leftSource.sum rightSource) (sumListing firsts seconds) (first.sum second)
        (electionBlockDirectSumOwner leftSource rightSource first second left right) orbit) (letters orbit).val)
      (((orbit : PermutationOrbit first)→ElectionHeadClassifiedFixedAFactor
        (electionRMTRingActualOwnerBodyReturn leftSource firsts first left orbit)
        (letters ((sumPermutationOrbitLabels first second).forward (.inl orbit))).val) ×
       ((orbit : PermutationOrbit second)→ElectionHeadClassifiedFixedAFactor
        (electionRMTRingActualOwnerBodyReturn rightSource seconds second right orbit)
        (letters ((sumPermutationOrbitLabels first second).forward (.inr orbit))).val)) := by
  let bigOwner:=electionBlockDirectSumOwner leftSource rightSource first second left right
  let orbits:=sumPermutationOrbitLabels first second
  let bigFiber:=fun orbit=>ElectionHeadClassifiedFixedAFactor
    (electionRMTRingActualOwnerBodyReturn (leftSource.sum rightSource) (sumListing firsts seconds) (first.sum second) bigOwner orbit) (letters orbit).val
  let leftMaps:=fun orbit=>electionRMTRingEmbeddedReturnedBodyGraphLabels lefts (sumListing lefts rights) leftSource (leftSource.sum rightSource)
    firsts (sumListing firsts seconds) first (first.sum second) Sum.inl Sum.inl (fun equal=>Sum.inl.inj equal)
    (fun _=>rfl) (fun _=>rfl) left bigOwner (electionBlockDirectSumOwnerLeftFiberLabels leftSource rightSource first second left right)
    (fun _ _=>rfl) orbit (letters (orbits.forward (.inl orbit)))
  let rightMaps:=fun orbit=>electionRMTRingEmbeddedReturnedBodyGraphLabels rights (sumListing lefts rights) rightSource (leftSource.sum rightSource)
    seconds (sumListing firsts seconds) second (first.sum second) Sum.inr Sum.inr (fun equal=>Sum.inr.inj equal)
    (fun _=>rfl) (fun _=>rfl) right bigOwner (electionBlockDirectSumOwnerRightFiberLabels leftSource rightSource first second left right)
    (fun _ _=>rfl) orbit (letters (orbits.forward (.inr orbit)))
  let split : LabelIso ((o : Sum (PermutationOrbit first) (PermutationOrbit second))→bigFiber (orbits.forward o))
      (((o : PermutationOrbit first)→bigFiber (orbits.forward (.inl o))) × ((o : PermutationOrbit second)→bigFiber (orbits.forward (.inr o)))) := {
    forward family:=(fun o=>family (.inl o),fun o=>family (.inr o))
    backward family:=fun o=>match o with | .inl o=>family.fst o | .inr o=>family.snd o
    left_inverse family:=by funext o;cases o <;> rfl
    right_inverse _:=rfl }
  exact (dependentPiReindexLabels orbits bigFiber).trans (split.trans
    (electionSectorProductLabels (dependentPiFiberwiseLabels _ _ leftMaps).symm (dependentPiFiberwiseLabels _ _ rightMaps).symm))

noncomputable def electionRMTRingSplitOwnerReturnedBodyFamilyLabels {U I J : Type}
    (vertices : FiniteListing U) (firsts : FiniteListing I) (seconds : FiniteListing J)
    (source : LabelIso U U) (first : LabelIso I I) (second : LabelIso J J)
    (data : ElectionBlockIndependentSplitOwners source first second)
    (letters : PermutationOrbit (first.sum second)→ElectionRMTRingForwardLetter) :
    LabelIso ((orbit : PermutationOrbit (first.sum second))→ElectionHeadClassifiedFixedAFactor
      (electionRMTRingActualOwnerBodyReturn source (sumListing firsts seconds) (first.sum second)
        (electionBlockJoinSplitOwners source first second data) orbit) (letters orbit).val)
      (((orbit : PermutationOrbit first)→ElectionHeadClassifiedFixedAFactor
        (electionRMTRingActualOwnerBodyReturn (invariantSubsetPermutation source data.fst) firsts first data.snd.fst orbit)
        (letters ((sumPermutationOrbitLabels first second).forward (.inl orbit))).val) ×
       ((orbit : PermutationOrbit second)→ElectionHeadClassifiedFixedAFactor
        (electionRMTRingActualOwnerBodyReturn (invariantSubsetPermutation source (complementInvariantPredicate source data.fst)) seconds second data.snd.snd orbit)
        (letters ((sumPermutationOrbitLabels first second).forward (.inr orbit))).val)) := by
  let lefts:=subtypeListing vertices data.fst.val
  let rights:=subtypeListing vertices (fun v=>¬data.fst.val v)
  let leftSource:=invariantSubsetPermutation source data.fst
  let rightSource:=invariantSubsetPermutation source (complementInvariantPredicate source data.fst)
  let joined:=electionBlockJoinSplitOwners source first second data
  let direct:=electionBlockDirectSumOwner leftSource rightSource first second data.snd.fst data.snd.snd
  have owners : ∀ v,direct.val ((predicateLabelIso data.fst.val).forward v)=(LabelIso.identity (Sum I J)).forward (joined.val v) := by
    intro v
    by_cases member : data.fst.val v
    · change direct.val (if member : data.fst.val v then
        (Sum.inl (⟨v,member⟩ : {v : U // data.fst.val v}) : Sum {v : U // data.fst.val v} {v : U // (complementInvariantPredicate source data.fst).val v})
        else Sum.inr ⟨v,member⟩)=joined.val v
      rw [dite_eq_left member]
      change _=(if member : data.fst.val v then Sum.inl (data.snd.fst.val ⟨v,member⟩) else Sum.inr (data.snd.snd.val ⟨v,member⟩))
      rw [dite_eq_left member]
      rfl
    · change direct.val (if member : data.fst.val v then
        (Sum.inl (⟨v,member⟩ : {v : U // data.fst.val v}) : Sum {v : U // data.fst.val v} {v : U // (complementInvariantPredicate source data.fst).val v})
        else Sum.inr ⟨v,member⟩)=joined.val v
      rw [dite_eq_right member]
      change _=(if member : data.fst.val v then Sum.inl (data.snd.fst.val ⟨v,member⟩) else Sum.inr (data.snd.snd.val ⟨v,member⟩))
      rw [dite_eq_right member]
      rfl
  have classes : ∀ orbit,letters ((equivariantOrbitLabels (LabelIso.identity (Sum I J)) (first.sum second) (first.sum second) (fun _=>rfl)).forward orbit)=letters orbit := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h _=>rfl
  exact (electionRMTRingReturnedBodyFamilyPopulationLabels vertices (sumListing lefts rights) source (leftSource.sum rightSource)
    (sumListing firsts seconds) (sumListing firsts seconds) (first.sum second) (first.sum second)
    (predicateLabelIso data.fst.val) (LabelIso.identity _) (invariant_subset_split_commutes source data.fst) (fun _=>rfl)
    joined direct owners letters letters classes).trans
    (electionRMTRingDirectSumReturnedBodyFamilyLabels lefts rights firsts seconds leftSource rightSource first second data.snd.fst data.snd.snd letters)

/-- BOTH global target-support split maps for ENTIRE physical owner/returned
original BODY graph allocations. Every actual invariant support and BOTH
independent private graph populations survive, before any parent grammar. -/
noncomputable def electionRMTRingActualReturnedBodyIndependentSupportSplitLabels {U I J : Type}
    (vertices : FiniteListing U) (firsts : FiniteListing I) (seconds : FiniteListing J)
    (source : LabelIso U U) (first : LabelIso I I) (second : LabelIso J J)
    (letters : PermutationOrbit (first.sum second)→ElectionRMTRingForwardLetter) :
    LabelIso (ElectionRMTRingActualReturnedBodyAllocation source (sumListing firsts seconds) (first.sum second) letters)
      (Sigma (fun selected : InvariantPredicate source=>
        ElectionRMTRingActualReturnedBodyAllocation (invariantSubsetPermutation source selected) firsts first
          (fun orbit=>letters ((sumPermutationOrbitLabels first second).forward (.inl orbit))) ×
        ElectionRMTRingActualReturnedBodyAllocation (invariantSubsetPermutation source (complementInvariantPredicate source selected)) seconds second
          (fun orbit=>letters ((sumPermutationOrbitLabels first second).forward (.inr orbit))))) := by
  let owners:=electionBlockIndependentTargetSplitOwnerLabels source first second
  let fiber:=fun owner : ElectionSPActualEquivariantFunction source (first.sum second)=>
    (orbit : PermutationOrbit (first.sum second))→ElectionHeadClassifiedFixedAFactor
      (electionRMTRingActualOwnerBodyReturn source (sumListing firsts seconds) (first.sum second) owner orbit) (letters orbit).val
  let splitFiber:=fun data : ElectionBlockIndependentSplitOwners source first second=>
    ((orbit : PermutationOrbit first)→ElectionHeadClassifiedFixedAFactor
      (electionRMTRingActualOwnerBodyReturn (invariantSubsetPermutation source data.fst) firsts first data.snd.fst orbit)
      (letters ((sumPermutationOrbitLabels first second).forward (.inl orbit))).val) ×
    ((orbit : PermutationOrbit second)→ElectionHeadClassifiedFixedAFactor
      (electionRMTRingActualOwnerBodyReturn (invariantSubsetPermutation source (complementInvariantPredicate source data.fst)) seconds second data.snd.snd orbit)
      (letters ((sumPermutationOrbitLabels first second).forward (.inr orbit))).val)
  let splitAllocation:=Sigma (fun selected : InvariantPredicate source=>
    ElectionRMTRingActualReturnedBodyAllocation (invariantSubsetPermutation source selected) firsts first
      (fun orbit=>letters ((sumPermutationOrbitLabels first second).forward (.inl orbit))) ×
    ElectionRMTRingActualReturnedBodyAllocation (invariantSubsetPermutation source (complementInvariantPredicate source selected)) seconds second
      (fun orbit=>letters ((sumPermutationOrbitLabels first second).forward (.inr orbit))))
  let regroup : LabelIso (Sigma splitFiber) splitAllocation := {
    forward data:=⟨data.fst.fst,⟨data.fst.snd.fst,data.snd.fst⟩,⟨data.fst.snd.snd,data.snd.snd⟩⟩
    backward data:=⟨⟨data.fst,data.snd.fst.fst,data.snd.snd.fst⟩,data.snd.fst.snd,data.snd.snd.snd⟩
    left_inverse _:=rfl
    right_inverse _:=rfl }
  exact (dependentSigmaReindexLabels owners.symm fiber).symm.trans
    ((sigmaFiberwiseLabels _ splitFiber (fun data=>electionRMTRingSplitOwnerReturnedBodyFamilyLabels vertices firsts seconds source first second data letters)).trans regroup)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

def ElectionRMTRingMixedCyclicTarget : List (Nat×ElectionRMTRingForwardLetter)→Type
  | []=>Empty
  | atom::rest=>Sum (Fin (atom.fst+1)) (ElectionRMTRingMixedCyclicTarget rest)

noncomputable def electionRMTRingMixedCyclicTargetListing :
    (word : List (Nat×ElectionRMTRingForwardLetter))→FiniteListing (ElectionRMTRingMixedCyclicTarget word)
  | []=>⟨[],by simp,fun v=>Empty.elim v⟩
  | atom::rest=>sumListing (finListing (atom.fst+1)) (electionRMTRingMixedCyclicTargetListing rest)

def electionRMTRingMixedCyclicTargetPermutation : (word : List (Nat×ElectionRMTRingForwardLetter))→
    LabelIso (ElectionRMTRingMixedCyclicTarget word) (ElectionRMTRingMixedCyclicTarget word)
  | []=>LabelIso.identity Empty
  | atom::rest=>(cyclicPermutation (atom.fst+1) (Nat.zero_lt_succ atom.fst)).sum (electionRMTRingMixedCyclicTargetPermutation rest)

noncomputable def electionRMTRingMixedCyclicTargetLetters : (word : List (Nat×ElectionRMTRingForwardLetter))→
    PermutationOrbit (electionRMTRingMixedCyclicTargetPermutation word)→ElectionRMTRingForwardLetter
  | [],orbit=>Empty.elim (permutationOrbitRepresentative _ orbit)
  | atom::rest,orbit=>Sum.elim (fun _=>atom.snd) (electionRMTRingMixedCyclicTargetLetters rest)
      ((sumPermutationOrbitLabels (cyclicPermutation (atom.fst+1) (Nat.zero_lt_succ atom.fst))
        (electionRMTRingMixedCyclicTargetPermutation rest)).backward orbit)

/-- BOTH full returned-original-BODY family / recursive independent physical
allocation maps at EVERY mixed target-word length. Actual phase-based graph
transport handles every base choice; no source decoder defines the inverse. -/
noncomputable def electionRMTRingMixedCyclicTargetActualBodyAllocationLabels :
    (word : List (Nat×ElectionRMTRingForwardLetter))→{U : Type}→(vertices : FiniteListing U)→(source : LabelIso U U)→
      LabelIso (ElectionRMTRingActualReturnedBodyAllocation source (electionRMTRingMixedCyclicTargetListing word)
        (electionRMTRingMixedCyclicTargetPermutation word) (electionRMTRingMixedCyclicTargetLetters word))
        (ElectionRMTRingOriginalMixedBodyGraphAllocation word source)
  | [],_,_,source=>by
    let target:=electionRMTRingMixedCyclicTargetPermutation []
    let fiber:=fun owner : ElectionSPActualEquivariantFunction source target=>
      (orbit : PermutationOrbit target)→ElectionHeadClassifiedFixedAFactor
        (electionRMTRingActualOwnerBodyReturn source (electionRMTRingMixedCyclicTargetListing []) target owner orbit)
        (electionRMTRingMixedCyclicTargetLetters [] orbit).val
    let discard:=sigmaFiberwiseLabels fiber (fun _=>Unit) (fun _=>{
      forward:=fun _=>()
      backward:=fun _ orbit=>Empty.elim (permutationOrbitRepresentative target orbit)
      left_inverse:=fun family=>by funext orbit;exact Empty.elim (permutationOrbitRepresentative target orbit)
      right_inverse:=fun point=>by cases point;rfl })
    let forget : LabelIso (Sigma (fun _ : ElectionSPActualEquivariantFunction source target=>Unit))
        (ElectionSPActualEquivariantFunction source target) := {
      forward:=fun point=>point.fst
      backward:=fun point=>⟨point,()⟩
      left_inverse:=fun point=>by rcases point with ⟨owner,u⟩;cases u;rfl
      right_inverse:=fun _=>rfl }
    let empty : LabelIso (ElectionSPActualEquivariantFunction source target) (ElectionRMTRingOriginalMixedBodyGraphAllocation [] source) := {
      forward:=fun owner=>⟨(),fun v=>Empty.elim (owner.val v)⟩
      backward:=fun point=>⟨fun v=>False.elim (point.property v),fun v=>False.elim (point.property v)⟩
      left_inverse:=fun owner=>Subtype.ext (funext (fun v=>Empty.elim (owner.val v)))
      right_inverse:=fun point=>Subtype.ext (by cases point.val;rfl) }
    exact discard.trans (forget.trans empty)
  | atom::rest,_,vertices,source=>by
    let firsts:=finListing (atom.fst+1)
    let seconds:=electionRMTRingMixedCyclicTargetListing rest
    let first:=cyclicPermutation (atom.fst+1) (Nat.zero_lt_succ atom.fst)
    let second:=electionRMTRingMixedCyclicTargetPermutation rest
    let letters:=electionRMTRingMixedCyclicTargetLetters (atom::rest)
    have leftClasses : (fun orbit=>letters ((sumPermutationOrbitLabels first second).forward (.inl orbit)))=(fun _=>atom.snd) := by
      funext orbit
      change Sum.elim _ _ ((sumPermutationOrbitLabels first second).backward ((sumPermutationOrbitLabels first second).forward (.inl orbit)))=_
      rw [(sumPermutationOrbitLabels first second).left_inverse]
      rfl
    have rightClasses : (fun orbit=>letters ((sumPermutationOrbitLabels first second).forward (.inr orbit)))=electionRMTRingMixedCyclicTargetLetters rest := by
      funext orbit
      change Sum.elim _ _ ((sumPermutationOrbitLabels first second).backward ((sumPermutationOrbitLabels first second).forward (.inr orbit)))=_
      rw [(sumPermutationOrbitLabels first second).left_inverse]
      rfl
    refine (electionRMTRingActualReturnedBodyIndependentSupportSplitLabels vertices firsts seconds source first second letters).trans
      (sigmaFiberwiseLabels _ _ (fun selected=>?_))
    let left:=fiberEqualityLabels (fun content=>ElectionRMTRingActualReturnedBodyAllocation
      (invariantSubsetPermutation source selected) firsts first content) leftClasses
    let right:=fiberEqualityLabels (fun content=>ElectionRMTRingActualReturnedBodyAllocation
      (invariantSubsetPermutation source (complementInvariantPredicate source selected)) seconds second content) rightClasses
    exact electionSectorProductLabels left (right.trans (electionRMTRingMixedCyclicTargetActualBodyAllocationLabels rest
      (subtypeListing vertices (fun v=>¬selected.val v)) (invariantSubsetPermutation source (complementInvariantPredicate source selected))))

theorem election_ring_allocation_ENTIRE_ALL_mixed_cyclic_target_returned_BODY_GRAPH_count_IS_recursive_physical_allocation_count
    (word : List (Nat×ElectionRMTRingForwardLetter)) {U : Type} (vertices : FiniteListing U) (source : LabelIso U U) :
    finiteCardinality ⟨electionRMTRingActualReturnedBodyAllocationListing vertices source
      (electionRMTRingMixedCyclicTargetListing word) (electionRMTRingMixedCyclicTargetPermutation word) (electionRMTRingMixedCyclicTargetLetters word)⟩=
      finiteCardinality ⟨electionRMTRingOriginalMixedBodyGraphAllocationListing word vertices source⟩ := by
  let maps:=electionRMTRingMixedCyclicTargetActualBodyAllocationLabels word vertices source
  exact cardinality_bijection _ _ maps.forward maps.backward maps.left_inverse maps.right_inverse

/-- ALL-length complete actual returned-BODY family count at independent
cyclic target words is the genuine actual sparse Adams/Cauchy getter, with
the original FULL private centralizer. Both physical allocation maps supply
this equality; it is not a model premise or a finite prefix check. -/
theorem election_ring_allocation_ENTIRE_ALL_mixed_cyclic_target_returned_BODY_GRAPH_FULL_normalization_IS_actual_sparse_SOURCE_product
    (productBound bodyBound : Nat) (productWithinBody : productBound≤bodyBound)
    (word : List (Nat×ElectionRMTRingForwardLetter)) {U : Type} (vertices : FiniteListing U) (source : LabelIso U U)
    (within : vertices.elements.length≤productBound) :
    mkRat (finiteCardinality ⟨electionRMTRingActualReturnedBodyAllocationListing vertices source
      (electionRMTRingMixedCyclicTargetListing word) (electionRMTRingMixedCyclicTargetPermutation word) (electionRMTRingMixedCyclicTargetLetters word)⟩ : Int)
      (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices source))=
      electionRationalCycleGet (electionRMTRingOriginalMixedBodySourceProduct productBound bodyBound word)
        (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices source)) := by
  rw [election_ring_allocation_ENTIRE_ALL_mixed_cyclic_target_returned_BODY_GRAPH_count_IS_recursive_physical_allocation_count word vertices source]
  exact (election_ring_source_adams_ENTIRE_ALL_mixed_WORD_actual_SOURCE_getter_IS_complete_PHYSICAL_BODY_GRAPH_allocation_count
    productBound bodyBound productWithinBody word vertices source within).symm

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

def electionRMTRingFinSuccSigmaLabels {n : Nat} (fiber : Fin (n+1)→Type) :
    LabelIso (Sigma fiber) (Sum (fiber 0) (Sigma (fun i : Fin n=>fiber i.succ))) where
  forward point:=by
    rcases point with ⟨i,value⟩
    cases i using Fin.cases with
    | zero=>exact .inl value
    | succ i=>exact .inr ⟨i,value⟩
  backward
    | .inl value=>⟨0,value⟩
    | .inr ⟨i,value⟩=>⟨i.succ,value⟩
  left_inverse point:=by
    rcases point with ⟨i,value⟩
    cases i using Fin.cases <;> rfl
  right_inverse point:=by
    cases point with
    | inl value=>rfl
    | inr point=>rcases point with ⟨i,value⟩;rfl

def electionRMTRingMixedTargetAtlasSizes (word : List (Nat×ElectionRMTRingForwardLetter))
    (i : Fin word.length) : Nat := (word[i.val]'i.isLt).fst+1

noncomputable def electionRMTRingMixedTargetCycleLabels : (word : List (Nat×ElectionRMTRingForwardLetter))→
    LabelIso (ElectionRMTRingMixedCyclicTarget word) (CyclicAtlasVertex (electionRMTRingMixedTargetAtlasSizes word))
  | []=>{
    forward:=fun point=>Empty.elim point
    backward:=fun point=>Fin.elim0 point.fst
    left_inverse:=fun point=>Empty.elim point
    right_inverse:=fun point=>Fin.elim0 point.fst }
  | atom::rest=>(sumLabelIso (LabelIso.identity (Fin (atom.fst+1))) (electionRMTRingMixedTargetCycleLabels rest)).trans
      (electionRMTRingFinSuccSigmaLabels (fun i=>Fin (electionRMTRingMixedTargetAtlasSizes (atom::rest) i))).symm

theorem election_ring_allocation_ENTIRE_mixed_target_CYCLE_atlas_preserves_EVERY_actual_successor
    (word : List (Nat×ElectionRMTRingForwardLetter)) (v : ElectionRMTRingMixedCyclicTarget word) :
    (electionRMTRingMixedTargetCycleLabels word).forward ((electionRMTRingMixedCyclicTargetPermutation word).forward v)=
      (cyclicAtlasPermutation (electionRMTRingMixedTargetAtlasSizes word) (fun _=>Nat.zero_lt_succ _)).forward
        ((electionRMTRingMixedTargetCycleLabels word).forward v) := by
  induction word with
  | nil=>exact Empty.elim v
  | cons atom rest ih=>
    cases v with
    | inl position=>rfl
    | inr v=>
      change (electionRMTRingFinSuccSigmaLabels (fun i : Fin (rest.length+1)=>Fin (electionRMTRingMixedTargetAtlasSizes (atom::rest) i))).backward (.inr ((electionRMTRingMixedTargetCycleLabels rest).forward
          ((electionRMTRingMixedCyclicTargetPermutation rest).forward v)))=
        (cyclicAtlasPermutation (electionRMTRingMixedTargetAtlasSizes (atom::rest)) (fun _=>Nat.zero_lt_succ _)).forward
          ((electionRMTRingFinSuccSigmaLabels (fun i : Fin (rest.length+1)=>Fin (electionRMTRingMixedTargetAtlasSizes (atom::rest) i))).backward
            (.inr ((electionRMTRingMixedTargetCycleLabels rest).forward v)))
      rw [ih v]
      cases (electionRMTRingMixedTargetCycleLabels rest).forward v with
      | mk i position=>rfl

theorem election_ring_allocation_ENTIRE_mixed_target_CYCLE_atlas_preserves_original_BODY_class
    (word : List (Nat×ElectionRMTRingForwardLetter)) (v : ElectionRMTRingMixedCyclicTarget word) :
    electionRMTRingMixedCyclicTargetLetters word (permutationOrbitOf (electionRMTRingMixedCyclicTargetPermutation word) v)=
      (word[((electionRMTRingMixedTargetCycleLabels word).forward v).fst.val]'((electionRMTRingMixedTargetCycleLabels word).forward v).fst.isLt).snd := by
  induction word with
  | nil=>exact Empty.elim v
  | cons atom rest ih=>
    cases v with
    | inl position=>rfl
    | inr v=>exact ih v

noncomputable def electionRMTRingMixedTargetCycleAtlas (word : List (Nat×ElectionRMTRingForwardLetter)) :
    PermutationCycleAtlas (electionRMTRingMixedCyclicTargetPermutation word) (electionRMTRingMixedTargetAtlasSizes word)
      (fun _=>Nat.zero_lt_succ _) where
  labels:=electionRMTRingMixedTargetCycleLabels word
  commutes:=election_ring_allocation_ENTIRE_mixed_target_CYCLE_atlas_preserves_EVERY_actual_successor word

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionRMTRingActualTargetReturnWord {I : Type}
    (indices : FiniteListing I) (slots : LabelIso I I) (letters : PermutationOrbit slots→ElectionRMTRingForwardLetter) :
    List (Nat×ElectionRMTRingForwardLetter) :=
  (permutationOrbitListing indices slots).elements.map (fun orbit=>(finiteOrbitPeriod indices slots orbit-1,letters orbit))

noncomputable def electionRMTRingActualTargetOrbitWordPositions {I : Type}
    (indices : FiniteListing I) (slots : LabelIso I I) (letters : PermutationOrbit slots→ElectionRMTRingForwardLetter) :
    LabelIso (PermutationOrbit slots) (Fin (electionRMTRingActualTargetReturnWord indices slots letters).length) :=
  (listingLabelIso (permutationOrbitListing indices slots)).trans (finLabelIso (by
    simp only [electionRMTRingActualTargetReturnWord,List.length_map]))

theorem election_ring_allocation_ENTIRE_actual_target_WORD_recovers_EVERY_original_period_and_BODY_class
    {I : Type} (indices : FiniteListing I) (slots : LabelIso I I) (letters : PermutationOrbit slots→ElectionRMTRingForwardLetter)
    (orbit : PermutationOrbit slots) :
    (electionRMTRingActualTargetReturnWord indices slots letters)[((electionRMTRingActualTargetOrbitWordPositions indices slots letters).forward orbit).val]'
        ((electionRMTRingActualTargetOrbitWordPositions indices slots letters).forward orbit).isLt=
      (finiteOrbitPeriod indices slots orbit-1,letters orbit) := by
  let cycles:=permutationOrbitListing indices slots
  have recover:=(listingLabelIso cycles).left_inverse orbit
  change cycles.elements[((listingLabelIso cycles).forward orbit).val]'((listingLabelIso cycles).forward orbit).isLt=orbit at recover
  change (cycles.elements.map (fun orbit=>(finiteOrbitPeriod indices slots orbit-1,letters orbit)))[((listingLabelIso cycles).forward orbit).val]'(by simpa only [List.length_map] using ((listingLabelIso cycles).forward orbit).isLt)=(_,_)
  rw [List.getElem_map,recover]

theorem election_ring_allocation_ENTIRE_actual_target_WORD_atlas_sizes_ARE_exact_original_periods
    {I : Type} (indices : FiniteListing I) (slots : LabelIso I I) (letters : PermutationOrbit slots→ElectionRMTRingForwardLetter)
    (orbit : PermutationOrbit slots) :
    electionRMTRingMixedTargetAtlasSizes (electionRMTRingActualTargetReturnWord indices slots letters)
      ((electionRMTRingActualTargetOrbitWordPositions indices slots letters).forward orbit)=finiteOrbitPeriod indices slots orbit := by
  unfold electionRMTRingMixedTargetAtlasSizes
  rw [election_ring_allocation_ENTIRE_actual_target_WORD_recovers_EVERY_original_period_and_BODY_class]
  have positive:=finite_orbit_period_positive indices slots orbit
  dsimp only
  omega

noncomputable def electionRMTRingActualTargetWordCycleAtlas {I : Type}
    (indices : FiniteListing I) (slots : LabelIso I I) (letters : PermutationOrbit slots→ElectionRMTRingForwardLetter) :=
  transportedCycleAtlas slots (finiteOrbitPeriod indices slots)
    (electionRMTRingMixedTargetAtlasSizes (electionRMTRingActualTargetReturnWord indices slots letters))
    (finite_orbit_period_positive indices slots) (fun _=>Nat.zero_lt_succ _)
    (finitePermutationCycleAtlas indices slots) (electionRMTRingActualTargetOrbitWordPositions indices slots letters)
    (election_ring_allocation_ENTIRE_actual_target_WORD_atlas_sizes_ARE_exact_original_periods indices slots letters)

noncomputable def electionRMTRingActualTargetMixedWordLabels {I : Type}
    (indices : FiniteListing I) (slots : LabelIso I I) (letters : PermutationOrbit slots→ElectionRMTRingForwardLetter) :
    LabelIso I (ElectionRMTRingMixedCyclicTarget (electionRMTRingActualTargetReturnWord indices slots letters)) :=
  (electionRMTRingActualTargetWordCycleAtlas indices slots letters).labels.trans
    (electionRMTRingMixedTargetCycleLabels (electionRMTRingActualTargetReturnWord indices slots letters)).symm

theorem election_ring_allocation_ENTIRE_original_target_MIXED_WORD_maps_preserve_EVERY_actual_slot_step
    {I : Type} (indices : FiniteListing I) (slots : LabelIso I I) (letters : PermutationOrbit slots→ElectionRMTRingForwardLetter) (i : I) :
    (electionRMTRingActualTargetMixedWordLabels indices slots letters).forward (slots.forward i)=
      (electionRMTRingMixedCyclicTargetPermutation (electionRMTRingActualTargetReturnWord indices slots letters)).forward
        ((electionRMTRingActualTargetMixedWordLabels indices slots letters).forward i) := by
  let actual:=electionRMTRingActualTargetWordCycleAtlas indices slots letters
  let word:=electionRMTRingActualTargetReturnWord indices slots letters
  let mixed:=electionRMTRingMixedTargetCycleAtlas word
  exact (congrArg mixed.labels.backward (actual.commutes i)).trans
    (conjugate_backward_commutes mixed.labels _ _ mixed.commutes (actual.labels.forward i))

theorem election_ring_allocation_ENTIRE_actual_target_MIXED_WORD_maps_preserve_EVERY_original_BODY_class
    {I : Type} (indices : FiniteListing I) (slots : LabelIso I I) (letters : PermutationOrbit slots→ElectionRMTRingForwardLetter) (i : I) :
    electionRMTRingMixedCyclicTargetLetters (electionRMTRingActualTargetReturnWord indices slots letters)
      (permutationOrbitOf (electionRMTRingMixedCyclicTargetPermutation (electionRMTRingActualTargetReturnWord indices slots letters))
        ((electionRMTRingActualTargetMixedWordLabels indices slots letters).forward i))=
      letters (permutationOrbitOf slots i) := by
  let word:=electionRMTRingActualTargetReturnWord indices slots letters
  let actual:=electionRMTRingActualTargetWordCycleAtlas indices slots letters
  let mixed:=electionRMTRingMixedTargetCycleAtlas word
  let original:=finitePermutationCycleAtlas indices slots
  let positions:=electionRMTRingActualTargetOrbitWordPositions indices slots letters
  have originalIndex : (original.labels.forward i).fst=permutationOrbitOf slots i := by
    have recovered:=congrArg (permutationOrbitOf slots) (original.labels.left_inverse i)
    have member:=finite_orbit_position_member indices slots (original.labels.forward i).fst (original.labels.forward i).snd
    exact member.symm.trans recovered
  have index : (actual.labels.forward i).fst=positions.forward (permutationOrbitOf slots i) :=
    (transported_cycle_atlas_index slots (finiteOrbitPeriod indices slots) (electionRMTRingMixedTargetAtlasSizes word)
      (finite_orbit_period_positive indices slots) (fun _=>Nat.zero_lt_succ _) original positions
      (election_ring_allocation_ENTIRE_actual_target_WORD_atlas_sizes_ARE_exact_original_periods indices slots letters) i).trans
      (congrArg positions.forward originalIndex)
  have coordinates : mixed.labels.forward ((electionRMTRingActualTargetMixedWordLabels indices slots letters).forward i)=actual.labels.forward i :=
    mixed.labels.right_inverse (actual.labels.forward i)
  have read:=election_ring_allocation_ENTIRE_mixed_target_CYCLE_atlas_preserves_original_BODY_class word
    ((electionRMTRingActualTargetMixedWordLabels indices slots letters).forward i)
  refine read.trans ?_
  refine (congrArg (fun point : CyclicAtlasVertex (electionRMTRingMixedTargetAtlasSizes word)=>
    (word[point.fst.val]'point.fst.isLt).snd) coordinates).trans ?_
  exact (congrArg (fun point : Fin word.length=>(word[point.val]'point.isLt).snd) index).trans
    (congrArg Prod.snd (election_ring_allocation_ENTIRE_actual_target_WORD_recovers_EVERY_original_period_and_BODY_class indices slots letters (permutationOrbitOf slots i)))

/-- BOTH complete arbitrary ORIGINAL target/actual returned-BODY families and
independent recursive mixed physical allocations. The word, exact periods,
classes and actual target conjugacy are DERIVED from the entire original orbit
roster; no desired decomposition/grammar is a premise. -/
noncomputable def electionRMTRingActualTargetReturnedBodyMixedAllocationLabels {U I : Type}
    (vertices : FiniteListing U) (source : LabelIso U U) (indices : FiniteListing I) (slots : LabelIso I I)
    (letters : PermutationOrbit slots→ElectionRMTRingForwardLetter) :
    LabelIso (ElectionRMTRingActualReturnedBodyAllocation source indices slots letters)
      (ElectionRMTRingOriginalMixedBodyGraphAllocation (electionRMTRingActualTargetReturnWord indices slots letters) source) := by
  let word:=electionRMTRingActualTargetReturnWord indices slots letters
  let bases:=electionRMTRingActualTargetMixedWordLabels indices slots letters
  let commute:=election_ring_allocation_ENTIRE_original_target_MIXED_WORD_maps_preserve_EVERY_actual_slot_step indices slots letters
  have classes : ∀ orbit,electionRMTRingMixedCyclicTargetLetters word ((equivariantOrbitLabels bases slots
      (electionRMTRingMixedCyclicTargetPermutation word) commute).forward orbit)=letters orbit := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h i=>exact election_ring_allocation_ENTIRE_actual_target_MIXED_WORD_maps_preserve_EVERY_original_BODY_class indices slots letters i
  exact (electionRMTRingActualReturnedBodyTwoPopulationLabels vertices vertices source source indices
    (electionRMTRingMixedCyclicTargetListing word) slots (electionRMTRingMixedCyclicTargetPermutation word)
    (LabelIso.identity _) bases (fun _=>rfl) commute letters (electionRMTRingMixedCyclicTargetLetters word) classes).trans
    (electionRMTRingMixedCyclicTargetActualBodyAllocationLabels word vertices source)

theorem election_ring_allocation_ENTIRE_original_target_returned_BODY_GRAPH_FULL_normalization_IS_actual_mixed_Adams_Cauchy_SOURCE_product
    (productBound bodyBound : Nat) (productWithinBody : productBound≤bodyBound)
    {U I : Type} (vertices : FiniteListing U) (source : LabelIso U U) (indices : FiniteListing I) (slots : LabelIso I I)
    (letters : PermutationOrbit slots→ElectionRMTRingForwardLetter) (within : vertices.elements.length≤productBound) :
    mkRat (finiteCardinality ⟨electionRMTRingActualReturnedBodyAllocationListing vertices source indices slots letters⟩ : Int)
      (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices source))=
      electionRationalCycleGet (electionRMTRingOriginalMixedBodySourceProduct productBound bodyBound
        (electionRMTRingActualTargetReturnWord indices slots letters)) (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices source)) := by
  let maps:=electionRMTRingActualTargetReturnedBodyMixedAllocationLabels vertices source indices slots letters
  have counted:=cardinality_bijection ⟨electionRMTRingActualReturnedBodyAllocationListing vertices source indices slots letters⟩
    ⟨electionRMTRingOriginalMixedBodyGraphAllocationListing (electionRMTRingActualTargetReturnWord indices slots letters) vertices source⟩
    maps.forward maps.backward maps.left_inverse maps.right_inverse
  exact (congrArg (fun count : Nat=>mkRat (count : Int) (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices source))) counted).trans
    (election_ring_source_adams_ENTIRE_ALL_mixed_WORD_actual_SOURCE_getter_IS_complete_PHYSICAL_BODY_GRAPH_allocation_count productBound bodyBound productWithinBody _ vertices source within).symm

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionRMTRingActualReturnedBodySourceKernel {U I : Type}
    (vertices : FiniteListing U) (source : LabelIso U U) (indices : FiniteListing I) (slots : LabelIso I I)
    (letters : PermutationOrbit slots→ElectionRMTRingForwardLetter) (bodyBound : Nat) : Nat :=
  ((electionRMTAllPhaseOwnerHistogramListing vertices indices source slots).elements.map (fun matrix=>
    electionRMTAllPhaseOwnerHistogramMultinomialFactor vertices indices source slots matrix *
      ((permutationOrbitListing indices slots).elements.map (fun orbit=>electionRMTRingOriginalBodySourceProfileWeight
        (electionBlockTreeHistogramSourceColumn vertices indices source slots matrix orbit) bodyBound (letters orbit))).prod)).sum

theorem election_ring_allocation_ENTIRE_arbitrary_original_target_BODY_GRAPH_count_IS_guarded_genuine_SOURCE_kernel
    {U I : Type} (vertices : FiniteListing U) (source : LabelIso U U) (indices : FiniteListing I) (slots : LabelIso I I)
    (letters : PermutationOrbit slots→ElectionRMTRingForwardLetter) (bodyBound : Nat) (within : vertices.elements.length≤bodyBound) :
    finiteCardinality ⟨electionRMTRingActualReturnedBodyAllocationListing vertices source indices slots letters⟩=
      electionRMTRingActualReturnedBodySourceKernel vertices source indices slots letters bodyBound := by
  let owners:=electionRMTAllPhaseEquivariantOwnerListing vertices indices source slots
  let cells:=fun (owner : ElectionSPActualEquivariantFunction source slots) orbit=>
    electionHeadClassifiedFixedAFactorListing (electionSPActualFunctionFiberListing vertices source slots owner
      (permutationOrbitRepresentative slots orbit)) (electionRMTRingActualOwnerBodyReturn source indices slots owner orbit) (letters orbit).val
  have cellCount (owner : ElectionSPActualEquivariantFunction source slots) (orbit : PermutationOrbit slots) :
      finiteCardinality ⟨cells owner orbit⟩=electionRMTRingOriginalBodySourceProfileWeight
        (electionBlockTreeHistogramSourceColumn vertices indices source slots (electionSPActualOwnerHistogramMatrix vertices source slots owner) orbit)
        bodyBound (letters orbit) := by
    let points:=electionSPActualFunctionFiberListing vertices source slots owner (permutationOrbitRepresentative slots orbit)
    let returned:=electionRMTRingActualOwnerBodyReturn source indices slots owner orbit
    have injection:=cardinality_injection ⟨points⟩ ⟨vertices⟩ (fun v=>v.val) (fun _ _ same=>Subtype.ext same)
    rw [cardinality_from_listing _ points,cardinality_from_listing _ vertices] at injection
    have counted:=election_ring_character_ENTIRE_original_FORWARD_BODY_GRAPH_count_IS_genuine_SOURCE
      points returned (letters orbit) bodyBound (Nat.le_trans injection within)
    change (cells owner orbit).elements.length=electionRMTRingOriginalBodySourceProfileWeight (actualPermutationNumericProfile points returned) bodyBound (letters orbit) at counted
    have inventory:=election_block_tree_profiles_ENTIRE_actual_private_return_IS_unrestricted_column vertices indices source slots owner orbit
      (permutationOrbitRepresentative slots orbit) (permutation_orbit_representative_member slots orbit) (finite_orbit_period_exact indices slots orbit)
    exact (cardinality_from_listing _ (cells owner orbit)).trans (counted.trans
      (election_ring_source_matrix_ENTIRE_genuine_BODY_source_weight_inventory_invariant _ _ inventory bodyBound (letters orbit)))
  have counted : finiteCardinality ⟨electionRMTRingActualReturnedBodyAllocationListing vertices source indices slots letters⟩=
      (owners.elements.map (fun owner=>((permutationOrbitListing indices slots).elements.map (fun orbit=>
        electionRMTRingOriginalBodySourceProfileWeight (electionBlockTreeHistogramSourceColumn vertices indices source slots
          (electionSPActualOwnerHistogramMatrix vertices source slots owner) orbit) bodyBound (letters orbit))).prod)).sum := by
    rw [cardinality_sigma owners (fun owner=>⟨generalPiListing (permutationOrbitListing indices slots) (cells owner)⟩)]
    apply congrArg List.sum
    apply List.map_congr_left
    intro owner _
    rw [cardinality_pi_general (permutationOrbitListing indices slots) (fun orbit=>⟨cells owner orbit⟩) _]
    apply congrArg List.prod
    apply List.map_congr_left
    intro orbit _
    exact cellCount owner orbit
  exact counted.trans (election_rmt_all_phase_histogram_ENTIRE_actual_OWNER_weighted_GUARDED_MULTINOMIAL_PHASE_SUM vertices indices source slots
    (fun matrix=>((permutationOrbitListing indices slots).elements.map (fun orbit=>
      electionRMTRingOriginalBodySourceProfileWeight (electionBlockTreeHistogramSourceColumn vertices indices source slots matrix orbit) bodyBound (letters orbit))).prod))

noncomputable def electionRMTRingFiniteWordReturnedBodyLetters (n : Nat) {degree : Nat} (power : Fin degree)
    (word : ElectionRMTRingFiniteOwnerForwardWord n power) (orbit : ElectionRMTFiniteOwnerReturnOrbit n (power,false)) : ElectionRMTRingForwardLetter :=
  ⟨(word.val.val (permutationOrbitRepresentative _ orbit)).val,word.property _⟩

theorem election_ring_allocation_ENTIRE_original_finite_WORD_BODY_GRAPH_count_IS_matrix_only_SOURCE_products
    {U : Type} (vertices : FiniteListing U) (source : LabelIso U U) (n : Nat) {degree : Nat} (power : Fin degree)
    (word : ElectionRMTRingFiniteOwnerForwardWord n power) (bodyBound : Nat) (within : vertices.elements.length≤bodyBound) :
    finiteCardinality ⟨electionRMTRingActualReturnedBodyAllocationListing vertices source (finListing (n+2))
      (electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse (power,false)).fst.val false)
      (electionRMTRingFiniteWordReturnedBodyLetters n power word)⟩=
      ((electionRMTAllPhaseOwnerHistogramListing vertices (finListing (n+2)) source
        (electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse (power,false)).fst.val false)).elements.map (fun matrix=>
          electionRMTAllPhaseOwnerHistogramMultinomialFactor vertices (finListing (n+2)) source _ matrix *
            ((permutationOrbitListing (finListing (n+2)) _).elements.map (fun orbit=>electionRMTRingOriginalBodySourceProfileWeight
              (electionRMTFiniteOwnerHistogramColumnProfile vertices source n (power,false) matrix orbit) bodyBound
              (electionRMTRingFiniteWordReturnedBodyLetters n power word orbit))).prod)).sum := by
  refine (election_ring_allocation_ENTIRE_arbitrary_original_target_BODY_GRAPH_count_IS_guarded_genuine_SOURCE_kernel
    vertices source (finListing (n+2)) _ (electionRMTRingFiniteWordReturnedBodyLetters n power word) bodyBound within).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro matrix _
  apply congrArg (fun count=>electionRMTAllPhaseOwnerHistogramMultinomialFactor vertices (finListing (n+2)) source _ matrix*count)
  apply congrArg List.prod
  apply List.map_congr_left
  intro orbit _
  apply congrArg (fun profile=>electionRMTRingOriginalBodySourceProfileWeight profile bodyBound _)
  unfold electionRMTFiniteOwnerHistogramColumnProfile electionBlockTreeHistogramSourceColumn
  dsimp only
  rw [permutation_orbit_representative_member]

theorem election_ring_allocation_ENTIRE_original_R_pure_guarded_SOURCE_operator_IS_ALL_actual_WORD_BODY_GRAPH_allocation_count
    {U : Type} (vertices : FiniteListing U) (source : LabelIso U U) (n : Nat) {degree : Nat} (power : Fin degree)
    (bodyBound : Nat) (within : vertices.elements.length≤bodyBound) :
    electionRMTRingFiniteHistogramOriginalSourceOperator vertices source n power bodyBound=
      ((electionRMTRingFiniteOwnerForwardWordListing n power).elements.map (fun word=>finiteCardinality
        ⟨electionRMTRingActualReturnedBodyAllocationListing vertices source (finListing (n+2))
          (electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse (power,false)).fst.val false)
          (electionRMTRingFiniteWordReturnedBodyLetters n power word)⟩)).sum := by
  let slots:=electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse (power,false)).fst.val false
  let matrices:=(electionRMTAllPhaseOwnerHistogramListing vertices (finListing (n+2)) source slots).elements
  let words:=(electionRMTRingFiniteOwnerForwardWordListing n power).elements
  let value:=fun matrix word=>electionRMTAllPhaseOwnerHistogramMultinomialFactor vertices (finListing (n+2)) source slots matrix *
    ((permutationOrbitListing (finListing (n+2)) slots).elements.map (fun orbit=>electionRMTRingOriginalBodySourceProfileWeight
      (electionRMTFiniteOwnerHistogramColumnProfile vertices source n (power,false) matrix orbit) bodyBound
      (electionRMTRingFiniteWordReturnedBodyLetters n power word orbit))).prod
  have distribute : electionRMTRingFiniteHistogramOriginalSourceOperator vertices source n power bodyBound=
      (matrices.map (fun matrix=>(words.map (value matrix)).sum)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro matrix _
    exact (sum_map_mul_left_nat words (electionRMTAllPhaseOwnerHistogramMultinomialFactor vertices (finListing (n+2)) source slots matrix) _).symm
  refine distribute.trans ((sum_map_exchange matrices words value).trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro word _
  exact (election_ring_allocation_ENTIRE_original_finite_WORD_BODY_GRAPH_count_IS_matrix_only_SOURCE_products vertices source n power word bodyBound within).symm

theorem election_ring_allocation_ENTIRE_arbitrary_original_target_BODY_GRAPH_count_IS_actual_mixed_SOURCE_native_INTEGER
    (productBound bodyBound : Nat) (productWithinBody : productBound≤bodyBound)
    {U I : Type} (vertices : FiniteListing U) (source : LabelIso U U) (indices : FiniteListing I) (slots : LabelIso I I)
    (letters : PermutationOrbit slots→ElectionRMTRingForwardLetter) (within : vertices.elements.length≤productBound) :
    finiteCardinality ⟨electionRMTRingActualReturnedBodyAllocationListing vertices source indices slots letters⟩=
      (electionRationalCycleGet (electionRMTRingOriginalMixedBodySourceProduct productBound bodyBound
        (electionRMTRingActualTargetReturnWord indices slots letters)) (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices source))*
        (electionSourceCycleCentralizer (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices source)) : Rat)).floor.toNat := by
  rw [←election_ring_allocation_ENTIRE_original_target_returned_BODY_GRAPH_FULL_normalization_IS_actual_mixed_Adams_Cauchy_SOURCE_product
    productBound bodyBound productWithinBody vertices source indices slots letters within,
    election_source_cycle_centralizer_ENTIRE_numeric_profile,
    election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),
    Rat.floor_intCast,Int.toNat_natCast]

/-- Actual sparse original BODY products at the complete exact return word,
summed over ALL derived original cyclic class WORDs. No physical owner,
histogram matrix, recovered frame, graph filter or native-parent gate remains. -/
noncomputable def electionRMTRingFiniteWordOriginalSparseProductCount
    {U : Type} (vertices : FiniteListing U) (source : LabelIso U U) (n : Nat) {degree : Nat} (power : Fin degree)
    (productBound bodyBound : Nat) : Nat :=
  ((electionRMTRingFiniteOwnerForwardWordListing n power).elements.map (fun word=>
    (electionRationalCycleGet (electionRMTRingOriginalMixedBodySourceProduct productBound bodyBound
      (electionRMTRingActualTargetReturnWord (finListing (n+2))
        (electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse (power,false)).fst.val false)
        (electionRMTRingFiniteWordReturnedBodyLetters n power word))) (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices source))*
      (electionSourceCycleCentralizer (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices source)) : Rat)).floor.toNat)).sum

theorem election_ring_allocation_ENTIRE_original_R_pure_guarded_SOURCE_operator_IS_actual_sparse_ADAMS_CAUCHY_products
    {U : Type} (vertices : FiniteListing U) (source : LabelIso U U) (n : Nat) {degree : Nat} (power : Fin degree)
    (productBound bodyBound : Nat) (productWithinBody : productBound≤bodyBound) (within : vertices.elements.length≤productBound) :
    electionRMTRingFiniteHistogramOriginalSourceOperator vertices source n power bodyBound=
      electionRMTRingFiniteWordOriginalSparseProductCount vertices source n power productBound bodyBound := by
  refine (election_ring_allocation_ENTIRE_original_R_pure_guarded_SOURCE_operator_IS_ALL_actual_WORD_BODY_GRAPH_allocation_count
    vertices source n power bodyBound (Nat.le_trans within productWithinBody)).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro word _
  exact election_ring_allocation_ENTIRE_arbitrary_original_target_BODY_GRAPH_count_IS_actual_mixed_SOURCE_native_INTEGER
    productBound bodyBound productWithinBody vertices source (finListing (n+2)) _ (electionRMTRingFiniteWordReturnedBodyLetters n power word) within

noncomputable def electionRMTRingNumericOriginalSparseProductCount (profile : NumericCycleProfile) (n : Nat) (power : Fin (n+2)) : Nat :=
  electionRMTRingFiniteWordOriginalSparseProductCount (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) n power
    (numericCycleProfileVertexListing profile).elements.length (n+2+(numericCycleProfileVertexListing profile).elements.length)

theorem election_ring_allocation_ENTIRE_original_R_pure_NUMERIC_SOURCE_operator_IS_actual_sparse_ADAMS_CAUCHY_product_count
    (profile : NumericCycleProfile) (n : Nat) (power : Fin (n+2)) :
    electionRMTRingNumericHistogramOriginalSourceOperator profile n power=electionRMTRingNumericOriginalSparseProductCount profile n power :=
  election_ring_allocation_ENTIRE_original_R_pure_guarded_SOURCE_operator_IS_actual_sparse_ADAMS_CAUCHY_products _ _ n power _ _ (by omega) (Nat.le_refl _)

/-- ALL-order SAME original fixed-R graph count now uses ACTUAL sparse Adams
and Cauchy products of the genuine original BODY sources. Exact original
rotation phases, boundary PHASE/FALLING, private inventory, all primitive cyclic
WORD exclusions, actual return periods, FULL Counter centralizers and native
integer extraction survive. Uniform transfer POWERS/phi/rooted caller follow. -/
theorem election_ring_allocation_ENTIRE_original_FIXED_R_GRAPH_degree_count_IS_boundary_PHASE_FALLING_actual_sparse_ADAMS_CAUCHY_SOURCE_product_SUM
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n) :
    (n+2)*finiteCardinality ⟨electionRMTOriginalFixedMarkedRDegreeListing vertices permutation (n+2)⟩=
      ((finListing (n+2)).elements.map (fun power=>electionRMTNumericBoundaryPhaseFallingFactor vertices permutation n (power,false)*
        electionRMTRingNumericOriginalSparseProductCount (electionRMTRemainingInventoryNumericProfile vertices permutation n (power,false)) n power)).sum := by
  refine (election_ring_source_matrix_ENTIRE_original_FIXED_R_GRAPH_degree_count_IS_boundary_PHASE_FALLING_pure_NUMERIC_SOURCE_matrix_SUM
    vertices permutation n positive).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro power _
  exact congrArg (fun count=>electionRMTNumericBoundaryPhaseFallingFactor vertices permutation n (power,false)*count)
    (election_ring_allocation_ENTIRE_original_R_pure_NUMERIC_SOURCE_operator_IS_actual_sparse_ADAMS_CAUCHY_product_count _ n power)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

def electionRMTRingFiniteSlotAction (n : Nat) {degree : Nat} (power : Fin degree) : LabelIso (Fin (n+2)) (Fin (n+2)) :=
  electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse (power,false)).fst.val false

theorem election_ring_uniform_ENTIRE_finite_successor_COMMUTES_original_rotation
    (n : Nat) {degree : Nat} (power : Fin degree) (i : Fin (n+2)) :
    (cyclicPermutation (n+2) (by omega)).forward ((electionRMTRingFiniteSlotAction n power).forward i)=
      (electionRMTRingFiniteSlotAction n power).forward ((cyclicPermutation (n+2) (by omega)).forward i) := by
  exact (label_power_commutes (cyclicPermutation (n+2) (by omega))
    (electionRMTPhysicalDihedralPhaseInverse (power,false)).fst.val i).symm

noncomputable def electionRMTRingFiniteReturnOrbitSuccessor (n : Nat) {degree : Nat} (power : Fin degree) :=
  equivariantOrbitLabels (cyclicPermutation (n+2) (by omega)) (electionRMTRingFiniteSlotAction n power)
    (electionRMTRingFiniteSlotAction n power)
    (election_ring_uniform_ENTIRE_finite_successor_COMMUTES_original_rotation n power)

theorem election_ring_uniform_ENTIRE_finite_return_ORBIT_successor_IS_single_cycle
    (n : Nat) {degree : Nat} (power : Fin degree)
    (first last : PermutationOrbit (electionRMTRingFiniteSlotAction n power)) :
    SamePermutationOrbit (electionRMTRingFiniteReturnOrbitSuccessor n power) first last := by
  induction first using Quotient.inductionOn with
  | h first=>
    induction last using Quotient.inductionOn with
    | h last=>
      exact reach_map (permutationOrbitOf (electionRMTRingFiniteSlotAction n power)) (fun a b step=>by
        rcases step with forward|backward
        · exact Or.inl (congrArg (permutationOrbitOf (electionRMTRingFiniteSlotAction n power)) forward)
        · exact Or.inr (congrArg (permutationOrbitOf (electionRMTRingFiniteSlotAction n power)) backward))
          (cyclic_single_orbit (n+2) (by omega) first last)

theorem election_ring_uniform_ENTIRE_finite_rotation_ALL_original_return_periods_EQUAL
    (n : Nat) {degree : Nat} (power : Fin degree)
    (first last : PermutationOrbit (electionRMTRingFiniteSlotAction n power)) :
    finiteOrbitPeriod (finListing (n+2)) (electionRMTRingFiniteSlotAction n power) first=
      finiteOrbitPeriod (finListing (n+2)) (electionRMTRingFiniteSlotAction n power) last := by
  let indices:=finListing (n+2)
  let slots:=electionRMTRingFiniteSlotAction n power
  let next:=electionRMTRingFiniteReturnOrbitSuccessor n power
  let periods : {word : PermutationOrbit slots→Nat // ∀ orbit,word (next.forward orbit)=word orbit} :=
    ⟨finiteOrbitPeriod indices slots,by
      intro orbit
      have length:=equivariant_orbit_length_preserved indices indices slots slots
        (cyclicPermutation (n+2) (by omega)).forward (label_iso_injective _)
        (election_ring_uniform_ENTIRE_finite_successor_COMMUTES_original_rotation n power) orbit
      change PermutationOrbitLength indices slots orbit=PermutationOrbitLength indices slots (next.forward orbit) at length
      exact (finite_orbit_length_eq_period indices slots (next.forward orbit)).symm.trans
        (length.symm.trans (finite_orbit_length_eq_period indices slots orbit))⟩
  exact election_ring_trace_ENTIRE_covariant_word_constant_on_actual_return_ORBIT next periods
    (election_ring_uniform_ENTIRE_finite_return_ORBIT_successor_IS_single_cycle n power first last)

noncomputable def electionRMTRingFiniteReturnCycleLastIndex (n : Nat) {degree : Nat} (power : Fin degree) : Nat :=
  finiteOrbitPeriod (permutationOrbitListing (finListing (n+2)) (electionRMTRingFiniteSlotAction n power))
    (electionRMTRingFiniteReturnOrbitSuccessor n power)
    (permutationOrbitOf (electionRMTRingFiniteReturnOrbitSuccessor n power)
      (permutationOrbitOf (electionRMTRingFiniteSlotAction n power) ⟨0,by omega⟩))-1

/-- BOTH cyclic positions/actual returned GRAPH slots maps, derived from
the actual single successor cycle. The period is real; no gcd quotient,
desired cycle shape or trace identity is supplied as a premise. -/
noncomputable def electionRMTRingFiniteReturnCycleLabels (n : Nat) {degree : Nat} (power : Fin degree) :
    LabelIso (Fin (electionRMTRingFiniteReturnCycleLastIndex n power+1))
      (PermutationOrbit (electionRMTRingFiniteSlotAction n power)) := by
  let vertices:=permutationOrbitListing (finListing (n+2)) (electionRMTRingFiniteSlotAction n power)
  let next:=electionRMTRingFiniteReturnOrbitSuccessor n power
  let anchor:=permutationOrbitOf next (permutationOrbitOf (electionRMTRingFiniteSlotAction n power) ⟨0,by omega⟩)
  let period:=finiteOrbitPeriod vertices next anchor
  have positive:=finite_orbit_period_positive vertices next anchor
  let sizes : LabelIso (Fin (period-1+1)) (Fin period) := {
    forward i:=⟨i.val,by have bound:=i.isLt;omega⟩
    backward i:=⟨i.val,by have bound:=i.isLt;omega⟩
    left_inverse _:=rfl
    right_inverse _:=rfl }
  let all : LabelIso (OrbitVertexFiber next anchor)
      (PermutationOrbit (electionRMTRingFiniteSlotAction n power)) := {
    forward vertex:=vertex.val
    backward vertex:=⟨vertex,permutation_orbit_eq_iff.mpr
      (election_ring_uniform_ENTIRE_finite_return_ORBIT_successor_IS_single_cycle n power vertex
        (permutationOrbitOf (electionRMTRingFiniteSlotAction n power) ⟨0,by omega⟩))⟩
    left_inverse _:=rfl
    right_inverse _:=rfl }
  exact (sizes.trans (finiteOrbitPositionLabels vertices next anchor)).trans all

theorem election_ring_uniform_ENTIRE_finite_return_cycle_preserves_EVERY_original_successor
    (n : Nat) {degree : Nat} (power : Fin degree)
    (i : Fin (electionRMTRingFiniteReturnCycleLastIndex n power+1)) :
    (electionRMTRingFiniteReturnCycleLabels n power).forward
        ((cyclicPermutation (electionRMTRingFiniteReturnCycleLastIndex n power+1) (by omega)).forward i)=
      (electionRMTRingFiniteReturnOrbitSuccessor n power).forward
        ((electionRMTRingFiniteReturnCycleLabels n power).forward i) := by
  let vertices:=permutationOrbitListing (finListing (n+2)) (electionRMTRingFiniteSlotAction n power)
  let next:=electionRMTRingFiniteReturnOrbitSuccessor n power
  let anchor:=permutationOrbitOf next (permutationOrbitOf (electionRMTRingFiniteSlotAction n power) ⟨0,by omega⟩)
  let period:=finiteOrbitPeriod vertices next anchor
  have positive:=finite_orbit_period_positive vertices next anchor
  have size : period-1+1=period:=by omega
  change Fin (period-1+1) at i
  let position : Fin period:=⟨i.val,by have bound:=i.isLt;change i.val<period-1+1 at bound;omega⟩
  have step:=finite_orbit_coordinates_vertex_commutes vertices next ⟨anchor,position⟩
  change finiteOrbitPositionVertex vertices next anchor ((cyclicPermutation period positive).forward position)=
    next.forward (finiteOrbitPositionVertex vertices next anchor position) at step
  have indices : (⟨((cyclicPermutation (period-1+1) (by omega)).forward i).val,
      by have bound:=((cyclicPermutation (period-1+1) (by omega)).forward i).isLt;omega⟩ : Fin period)=
      (cyclicPermutation period positive).forward position := by
    apply Fin.ext
    change ((cyclicPermutation (period-1+1) (by omega)).forward i).val=_
    rw [cyclic_permutation_value,cyclic_permutation_value]
    exact congrArg (fun denominator=>(i.val+1)%denominator) size
  change finiteOrbitPositionVertex vertices next anchor _=next.forward (finiteOrbitPositionVertex vertices next anchor position)
  exact (congrArg (finiteOrbitPositionVertex vertices next anchor) indices).trans step


end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

abbrev ElectionRMTRingFiniteOrbitForwardWord (n : Nat) {degree : Nat} (power : Fin degree) :=
  {letters : PermutationOrbit (electionRMTRingFiniteSlotAction n power)→ElectionRMTRingForwardLetter //
    ∀ orbit,¬(electionRMTRingForwardLetterState (letters orbit)=1 ∧
      electionRMTRingForwardLetterState (letters ((electionRMTRingFiniteReturnOrbitSuccessor n power).forward orbit))=1)}

noncomputable def electionRMTRingFiniteOwnerOrbitForwardWordLabels (n : Nat) {degree : Nat} (power : Fin degree) :
    LabelIso (ElectionRMTRingFiniteOwnerForwardWord n power) (ElectionRMTRingFiniteOrbitForwardWord n power) := by
  let slots:=electionRMTRingFiniteSlotAction n power
  let cycle:=cyclicPermutation (n+2) (by omega)
  let raw:=electionRMTRingCovariantWordActualOrbitLabels (A:=ElectionRMTCyclicPrimitiveResidual) slots
  refine {
    forward:=fun word=>⟨fun orbit=>⟨((raw.forward ⟨word.val.val,word.val.property.2⟩) orbit).val,by
      induction orbit using Quotient.inductionOn with
      | h i=>exact word.property i⟩,?_⟩
    backward:=fun word=>⟨⟨fun i=>electionRMTRingForwardLetterPrimitive (word.val (permutationOrbitOf slots i)),?_,?_⟩,
      fun i=>(word.val (permutationOrbitOf slots i)).property⟩
    left_inverse:=?_
    right_inverse:=?_ }
  · intro orbit
    induction orbit using Quotient.inductionOn with
    | h i=>
      intro both
      have left:=(election_ring_trace_ENTIRE_forward_letter_state_IS_original_occupied_class _).mp both.1
      have right:=(election_ring_trace_ENTIRE_forward_letter_state_IS_original_occupied_class _).mp both.2
      change (word.val.val (cycle.forward i)).val∈[.rap,.rbp,.e] at right
      rw [←election_ring_trace_ENTIRE_original_WORD_next_IS_actual_cyclic_permutation] at right
      exact word.val.property.1.2 i ⟨left,right⟩
  · constructor
    · exact Or.inl (fun i=>(word.val (permutationOrbitOf slots i)).property)
    · intro i both
      apply word.property (permutationOrbitOf slots i)
      constructor
      · exact (election_ring_trace_ENTIRE_forward_letter_state_IS_original_occupied_class _).mpr both.1
      · have member:=(election_ring_trace_ENTIRE_forward_letter_state_IS_original_occupied_class _).mpr both.2
        rw [election_ring_trace_ENTIRE_original_WORD_next_IS_actual_cyclic_permutation] at member
        exact member
  · intro i
    exact congrArg (fun orbit=>electionRMTRingForwardLetterPrimitive (word.val orbit)) (permutation_orbit_forward slots i)
  · intro word
    apply Subtype.ext
    apply Subtype.ext
    rfl
  · intro word
    apply Subtype.ext
    funext orbit
    induction orbit using Quotient.inductionOn with
    | h i=>rfl

noncomputable def electionRMTRingFiniteOrbitCyclicWordLabels (n : Nat) {degree : Nat} (power : Fin degree) :
    LabelIso (ElectionRMTRingFiniteOrbitForwardWord n power)
      (ElectionRMTRingCyclicFiniteLetterWord (electionRMTRingFiniteReturnCycleLastIndex n power)) := by
  let labels:=electionRMTRingFiniteReturnCycleLabels n power
  let next:=electionRMTRingFiniteReturnOrbitSuccessor n power
  let cycle:=cyclicPermutation (electionRMTRingFiniteReturnCycleLastIndex n power+1) (by omega)
  have commutes:=election_ring_uniform_ENTIRE_finite_return_cycle_preserves_EVERY_original_successor n power
  exact {
    forward word:=⟨fun i=>word.val (labels.forward i),by
      intro i both
      apply word.property (labels.forward i)
      exact ⟨both.1,by
        have right:=both.2
        change electionRMTRingForwardLetterState (word.val (labels.forward (cycle.forward i)))=1 at right
        rw [commutes] at right
        exact right⟩⟩
    backward word:=⟨fun orbit=>word.val (labels.backward orbit),by
      intro orbit both
      apply word.property (labels.backward orbit)
      exact ⟨both.1,by
        have right:=both.2
        change electionRMTRingForwardLetterState (word.val (labels.backward (next.forward orbit)))=1 at right
        rw [conjugate_backward_commutes labels cycle next commutes] at right
        exact right⟩⟩
    left_inverse word:=by apply Subtype.ext;funext orbit;exact congrArg word.val (labels.right_inverse orbit)
    right_inverse word:=by apply Subtype.ext;funext i;exact congrArg word.val (labels.left_inverse i) }

noncomputable def electionRMTRingFiniteOwnerCyclicWordLabels (n : Nat) {degree : Nat} (power : Fin degree) :=
  (electionRMTRingFiniteOwnerOrbitForwardWordLabels n power).trans (electionRMTRingFiniteOrbitCyclicWordLabels n power)

theorem election_ring_uniform_ENTIRE_original_finite_WORD_at_EVERY_return_ORBIT_IS_cyclic_WORD
    (n : Nat) {degree : Nat} (power : Fin degree) (word : ElectionRMTRingFiniteOwnerForwardWord n power)
    (i : Fin (electionRMTRingFiniteReturnCycleLastIndex n power+1)) :
    ((electionRMTRingFiniteOwnerCyclicWordLabels n power).forward word).val i=
      electionRMTRingFiniteWordReturnedBodyLetters n power word ((electionRMTRingFiniteReturnCycleLabels n power).forward i) := by
  let orbit:=(electionRMTRingFiniteReturnCycleLabels n power).forward i
  apply Subtype.ext
  have same:=congrFun (congrArg Subtype.val ((electionRMTRingCovariantWordActualOrbitLabels
    (A:=ElectionRMTCyclicPrimitiveResidual) (electionRMTRingFiniteSlotAction n power)).left_inverse
      ⟨word.val.val,word.val.property.2⟩)) (permutationOrbitRepresentative _ orbit)
  let raw:=electionRMTRingCovariantWordActualOrbitLabels (A:=ElectionRMTCyclicPrimitiveResidual) (electionRMTRingFiniteSlotAction n power)
  have read:=congrArg (fun o=>raw.forward ⟨word.val.val,word.val.property.2⟩ o)
    (permutation_orbit_representative_member (electionRMTRingFiniteSlotAction n power) orbit)
  exact congrArg (fun (x : ElectionRMTCyclicPrimitiveResidual)=>x.val) (read.symm.trans same)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionRMTRingOrderedTargetReturnWord {I : Type} {k : Nat}
    (indices : FiniteListing I) (slots : LabelIso I I) (letters : PermutationOrbit slots→ElectionRMTRingForwardLetter) (order : LabelIso (Fin k) (PermutationOrbit slots)) :
    List (Nat×ElectionRMTRingForwardLetter) :=
  List.ofFn (fun i=> (finiteOrbitPeriod indices slots (order.forward i)-1,letters (order.forward i)))

noncomputable def electionRMTRingOrderedTargetOrbitWordPositions {I : Type} {k : Nat}
    (indices : FiniteListing I) (slots : LabelIso I I) (letters : PermutationOrbit slots→ElectionRMTRingForwardLetter)
    (order : LabelIso (Fin k) (PermutationOrbit slots)) :
    LabelIso (PermutationOrbit slots) (Fin (electionRMTRingOrderedTargetReturnWord indices slots letters order).length) :=
  order.symm.trans (finLabelIso (by simp only [electionRMTRingOrderedTargetReturnWord,List.length_ofFn]))

theorem election_ring_allocation_ENTIRE_ordered_target_WORD_recovers_EVERY_original_period_and_BODY_class
    {I : Type} {k : Nat} (indices : FiniteListing I) (slots : LabelIso I I) (letters : PermutationOrbit slots→ElectionRMTRingForwardLetter) (order : LabelIso (Fin k) (PermutationOrbit slots))
    (orbit : PermutationOrbit slots) :
    (electionRMTRingOrderedTargetReturnWord indices slots letters order)[((electionRMTRingOrderedTargetOrbitWordPositions indices slots letters order).forward orbit).val]'
        ((electionRMTRingOrderedTargetOrbitWordPositions indices slots letters order).forward orbit).isLt=
      (finiteOrbitPeriod indices slots orbit-1,letters orbit) := by
  change (List.ofFn (fun i=> (finiteOrbitPeriod indices slots (order.forward i)-1,letters (order.forward i))))[(order.backward orbit).val]'(by simpa only [List.length_ofFn] using (order.backward orbit).isLt)=(_,_)
  rw [List.getElem_ofFn,order.right_inverse]

theorem election_ring_allocation_ENTIRE_ordered_target_WORD_atlas_sizes_ARE_exact_original_periods
    {I : Type} {k : Nat} (indices : FiniteListing I) (slots : LabelIso I I) (letters : PermutationOrbit slots→ElectionRMTRingForwardLetter) (order : LabelIso (Fin k) (PermutationOrbit slots))
    (orbit : PermutationOrbit slots) :
    electionRMTRingMixedTargetAtlasSizes (electionRMTRingOrderedTargetReturnWord indices slots letters order)
      ((electionRMTRingOrderedTargetOrbitWordPositions indices slots letters order).forward orbit)=finiteOrbitPeriod indices slots orbit := by
  unfold electionRMTRingMixedTargetAtlasSizes
  rw [election_ring_allocation_ENTIRE_ordered_target_WORD_recovers_EVERY_original_period_and_BODY_class]
  have positive:=finite_orbit_period_positive indices slots orbit
  dsimp only
  omega

noncomputable def electionRMTRingOrderedTargetWordCycleAtlas {I : Type} {k : Nat}
    (indices : FiniteListing I) (slots : LabelIso I I) (letters : PermutationOrbit slots→ElectionRMTRingForwardLetter) (order : LabelIso (Fin k) (PermutationOrbit slots)) :=
  transportedCycleAtlas slots (finiteOrbitPeriod indices slots)
    (electionRMTRingMixedTargetAtlasSizes (electionRMTRingOrderedTargetReturnWord indices slots letters order))
    (finite_orbit_period_positive indices slots) (fun _=>Nat.zero_lt_succ _)
    (finitePermutationCycleAtlas indices slots) (electionRMTRingOrderedTargetOrbitWordPositions indices slots letters order)
    (election_ring_allocation_ENTIRE_ordered_target_WORD_atlas_sizes_ARE_exact_original_periods indices slots letters order)

noncomputable def electionRMTRingOrderedTargetMixedWordLabels {I : Type} {k : Nat}
    (indices : FiniteListing I) (slots : LabelIso I I) (letters : PermutationOrbit slots→ElectionRMTRingForwardLetter) (order : LabelIso (Fin k) (PermutationOrbit slots)) :
    LabelIso I (ElectionRMTRingMixedCyclicTarget (electionRMTRingOrderedTargetReturnWord indices slots letters order)) :=
  (electionRMTRingOrderedTargetWordCycleAtlas indices slots letters order).labels.trans
    (electionRMTRingMixedTargetCycleLabels (electionRMTRingOrderedTargetReturnWord indices slots letters order)).symm

theorem election_ring_allocation_ENTIRE_ordered_original_target_MIXED_WORD_maps_preserve_EVERY_actual_slot_step
    {I : Type} {k : Nat} (indices : FiniteListing I) (slots : LabelIso I I) (letters : PermutationOrbit slots→ElectionRMTRingForwardLetter) (order : LabelIso (Fin k) (PermutationOrbit slots)) (i : I) :
    (electionRMTRingOrderedTargetMixedWordLabels indices slots letters order).forward (slots.forward i)=
      (electionRMTRingMixedCyclicTargetPermutation (electionRMTRingOrderedTargetReturnWord indices slots letters order)).forward
        ((electionRMTRingOrderedTargetMixedWordLabels indices slots letters order).forward i) := by
  let actual:=electionRMTRingOrderedTargetWordCycleAtlas indices slots letters order
  let word:=electionRMTRingOrderedTargetReturnWord indices slots letters order
  let mixed:=electionRMTRingMixedTargetCycleAtlas word
  exact (congrArg mixed.labels.backward (actual.commutes i)).trans
    (conjugate_backward_commutes mixed.labels _ _ mixed.commutes (actual.labels.forward i))

theorem election_ring_allocation_ENTIRE_ordered_target_MIXED_WORD_maps_preserve_EVERY_original_BODY_class
    {I : Type} {k : Nat} (indices : FiniteListing I) (slots : LabelIso I I) (letters : PermutationOrbit slots→ElectionRMTRingForwardLetter) (order : LabelIso (Fin k) (PermutationOrbit slots)) (i : I) :
    electionRMTRingMixedCyclicTargetLetters (electionRMTRingOrderedTargetReturnWord indices slots letters order)
      (permutationOrbitOf (electionRMTRingMixedCyclicTargetPermutation (electionRMTRingOrderedTargetReturnWord indices slots letters order))
        ((electionRMTRingOrderedTargetMixedWordLabels indices slots letters order).forward i))=
      letters (permutationOrbitOf slots i) := by
  let word:=electionRMTRingOrderedTargetReturnWord indices slots letters order
  let actual:=electionRMTRingOrderedTargetWordCycleAtlas indices slots letters order
  let mixed:=electionRMTRingMixedTargetCycleAtlas word
  let original:=finitePermutationCycleAtlas indices slots
  let positions:=electionRMTRingOrderedTargetOrbitWordPositions indices slots letters order
  have originalIndex : (original.labels.forward i).fst=permutationOrbitOf slots i := by
    have recovered:=congrArg (permutationOrbitOf slots) (original.labels.left_inverse i)
    have member:=finite_orbit_position_member indices slots (original.labels.forward i).fst (original.labels.forward i).snd
    exact member.symm.trans recovered
  have index : (actual.labels.forward i).fst=positions.forward (permutationOrbitOf slots i) :=
    (transported_cycle_atlas_index slots (finiteOrbitPeriod indices slots) (electionRMTRingMixedTargetAtlasSizes word)
      (finite_orbit_period_positive indices slots) (fun _=>Nat.zero_lt_succ _) original positions
      (election_ring_allocation_ENTIRE_ordered_target_WORD_atlas_sizes_ARE_exact_original_periods indices slots letters order) i).trans
      (congrArg positions.forward originalIndex)
  have coordinates : mixed.labels.forward ((electionRMTRingOrderedTargetMixedWordLabels indices slots letters order).forward i)=actual.labels.forward i :=
    mixed.labels.right_inverse (actual.labels.forward i)
  have read:=election_ring_allocation_ENTIRE_mixed_target_CYCLE_atlas_preserves_original_BODY_class word
    ((electionRMTRingOrderedTargetMixedWordLabels indices slots letters order).forward i)
  refine read.trans ?_
  refine (congrArg (fun point : CyclicAtlasVertex (electionRMTRingMixedTargetAtlasSizes word)=>
    (word[point.fst.val]'point.fst.isLt).snd) coordinates).trans ?_
  exact (congrArg (fun point : Fin word.length=>(word[point.val]'point.isLt).snd) index).trans
    (congrArg Prod.snd (election_ring_allocation_ENTIRE_ordered_target_WORD_recovers_EVERY_original_period_and_BODY_class indices slots letters order (permutationOrbitOf slots i)))

/-- BOTH complete arbitrary ORIGINAL target/actual returned-BODY families and
independent recursive mixed physical allocations. The word, exact periods,
classes and actual target conjugacy are DERIVED from the entire original orbit
roster; no desired decomposition/grammar is a premise. -/
noncomputable def electionRMTRingOrderedTargetReturnedBodyMixedAllocationLabels {U I : Type} {k : Nat}
    (vertices : FiniteListing U) (source : LabelIso U U) (indices : FiniteListing I) (slots : LabelIso I I)
    (letters : PermutationOrbit slots→ElectionRMTRingForwardLetter) (order : LabelIso (Fin k) (PermutationOrbit slots)) :
    LabelIso (ElectionRMTRingActualReturnedBodyAllocation source indices slots letters)
      (ElectionRMTRingOriginalMixedBodyGraphAllocation (electionRMTRingOrderedTargetReturnWord indices slots letters order) source) := by
  let word:=electionRMTRingOrderedTargetReturnWord indices slots letters order
  let bases:=electionRMTRingOrderedTargetMixedWordLabels indices slots letters order
  let commute:=election_ring_allocation_ENTIRE_ordered_original_target_MIXED_WORD_maps_preserve_EVERY_actual_slot_step indices slots letters order
  have classes : ∀ orbit,electionRMTRingMixedCyclicTargetLetters word ((equivariantOrbitLabels bases slots
      (electionRMTRingMixedCyclicTargetPermutation word) commute).forward orbit)=letters orbit := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h i=>exact election_ring_allocation_ENTIRE_ordered_target_MIXED_WORD_maps_preserve_EVERY_original_BODY_class indices slots letters order i
  exact (electionRMTRingActualReturnedBodyTwoPopulationLabels vertices vertices source source indices
    (electionRMTRingMixedCyclicTargetListing word) slots (electionRMTRingMixedCyclicTargetPermutation word)
    (LabelIso.identity _) bases (fun _=>rfl) commute letters (electionRMTRingMixedCyclicTargetLetters word) classes).trans
    (electionRMTRingMixedCyclicTargetActualBodyAllocationLabels word vertices source)

theorem election_ring_allocation_ENTIRE_ordered_original_target_returned_BODY_GRAPH_FULL_normalization_IS_actual_mixed_Adams_Cauchy_SOURCE_product
    (productBound bodyBound : Nat) (productWithinBody : productBound≤bodyBound)
    {U I : Type} {k : Nat} (vertices : FiniteListing U) (source : LabelIso U U) (indices : FiniteListing I) (slots : LabelIso I I)
    (letters : PermutationOrbit slots→ElectionRMTRingForwardLetter) (order : LabelIso (Fin k) (PermutationOrbit slots)) (within : vertices.elements.length≤productBound) :
    mkRat (finiteCardinality ⟨electionRMTRingActualReturnedBodyAllocationListing vertices source indices slots letters⟩ : Int)
      (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices source))=
      electionRationalCycleGet (electionRMTRingOriginalMixedBodySourceProduct productBound bodyBound
        (electionRMTRingOrderedTargetReturnWord indices slots letters order)) (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices source)) := by
  let maps:=electionRMTRingOrderedTargetReturnedBodyMixedAllocationLabels vertices source indices slots letters order
  have counted:=cardinality_bijection ⟨electionRMTRingActualReturnedBodyAllocationListing vertices source indices slots letters⟩
    ⟨electionRMTRingOriginalMixedBodyGraphAllocationListing (electionRMTRingOrderedTargetReturnWord indices slots letters order) vertices source⟩
    maps.forward maps.backward maps.left_inverse maps.right_inverse
  exact (congrArg (fun count : Nat=>mkRat (count : Int) (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices source))) counted).trans
    (election_ring_source_adams_ENTIRE_ALL_mixed_WORD_actual_SOURCE_getter_IS_complete_PHYSICAL_BODY_GRAPH_allocation_count productBound bodyBound productWithinBody _ vertices source within).symm

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionRMTRingFiniteCommonReturnPeriodMinusOne (n : Nat) {degree : Nat} (power : Fin degree) : Nat :=
  finiteOrbitPeriod (finListing (n+2)) (electionRMTRingFiniteSlotAction n power)
    (permutationOrbitOf (electionRMTRingFiniteSlotAction n power) ⟨0,by omega⟩)-1

theorem election_ring_uniform_ENTIRE_EVERY_literal_rotation_return_period_IS_common_positive_period
    (n : Nat) {degree : Nat} (power : Fin degree) (orbit : PermutationOrbit (electionRMTRingFiniteSlotAction n power)) :
    finiteOrbitPeriod (finListing (n+2)) (electionRMTRingFiniteSlotAction n power) orbit=
      electionRMTRingFiniteCommonReturnPeriodMinusOne n power+1 := by
  have equal:=election_ring_uniform_ENTIRE_finite_rotation_ALL_original_return_periods_EQUAL n power orbit
    (permutationOrbitOf (electionRMTRingFiniteSlotAction n power) ⟨0,by omega⟩)
  have positive:=finite_orbit_period_positive (finListing (n+2)) (electionRMTRingFiniteSlotAction n power)
    (permutationOrbitOf (electionRMTRingFiniteSlotAction n power) ⟨0,by omega⟩)
  unfold electionRMTRingFiniteCommonReturnPeriodMinusOne
  omega

theorem election_ring_uniform_ENTIRE_original_degree_IS_quotient_cycle_length_TIMES_common_return_period
    (n : Nat) {degree : Nat} (power : Fin degree) :
    n+2=(electionRMTRingFiniteReturnCycleLastIndex n power+1)*(electionRMTRingFiniteCommonReturnPeriodMinusOne n power+1) := by
  let indices:=finListing (n+2)
  let slots:=electionRMTRingFiniteSlotAction n power
  let orbits:=permutationOrbitListing indices slots
  let positions:=fun orbit=>finListing (finiteOrbitPeriod indices slots orbit)
  let atlas:=finitePermutationCycleLabels indices slots
  have reindexed:=cardinality_bijection ⟨indices⟩ ⟨sigmaListing orbits positions⟩
    atlas.forward atlas.backward atlas.left_inverse atlas.right_inverse
  have grouped:=cardinality_sigma orbits (fun orbit=>⟨positions orbit⟩) ⟨sigmaListing orbits positions⟩
  have sum : indices.elements.length=(orbits.elements.map (fun _=>electionRMTRingFiniteCommonReturnPeriodMinusOne n power+1)).sum := by
    refine (cardinality_from_listing ⟨indices⟩ indices).symm.trans (reindexed.trans (grouped.trans ?_))
    apply congrArg List.sum
    apply List.map_congr_left
    intro orbit _
    have count:=cardinality_from_listing ⟨positions orbit⟩ (positions orbit)
    simp only [positions,finListing,List.length_finRange] at count
    exact count.trans (election_ring_uniform_ENTIRE_EVERY_literal_rotation_return_period_IS_common_positive_period n power orbit)
  have count:=bijection_listing_length (finListing (electionRMTRingFiniteReturnCycleLastIndex n power+1)) orbits
    (electionRMTRingFiniteReturnCycleLabels n power).forward (electionRMTRingFiniteReturnCycleLabels n power).backward
    (electionRMTRingFiniteReturnCycleLabels n power).left_inverse (electionRMTRingFiniteReturnCycleLabels n power).right_inverse
  simp only [indices,finListing,List.length_finRange] at sum count
  have counted:=sum.trans (sum_map_constant _ _)
  rw [←count] at counted
  exact counted

noncomputable def electionRMTRingUniformCyclicBodyReturnWord (n : Nat) {degree : Nat} (power : Fin degree)
    (word : ElectionRMTRingCyclicFiniteLetterWord (electionRMTRingFiniteReturnCycleLastIndex n power)) : List (Nat×ElectionRMTRingForwardLetter) :=
  List.ofFn (fun i=>(electionRMTRingFiniteCommonReturnPeriodMinusOne n power,word.val i))

theorem election_ring_uniform_ENTIRE_original_finite_WORD_ordered_actual_return_word_IS_uniform_cyclic_WORD
    (n : Nat) {degree : Nat} (power : Fin degree) (word : ElectionRMTRingFiniteOwnerForwardWord n power) :
    electionRMTRingOrderedTargetReturnWord (finListing (n+2)) (electionRMTRingFiniteSlotAction n power)
      (electionRMTRingFiniteWordReturnedBodyLetters n power word) (electionRMTRingFiniteReturnCycleLabels n power)=
      electionRMTRingUniformCyclicBodyReturnWord n power ((electionRMTRingFiniteOwnerCyclicWordLabels n power).forward word) := by
  apply congrArg List.ofFn
  funext i
  apply Prod.ext
  · have equal:=election_ring_uniform_ENTIRE_EVERY_literal_rotation_return_period_IS_common_positive_period n power
      ((electionRMTRingFiniteReturnCycleLabels n power).forward i)
    dsimp only
    omega
  · exact (election_ring_uniform_ENTIRE_original_finite_WORD_at_EVERY_return_ORBIT_IS_cyclic_WORD n power word i).symm

/-- BOTH maps retain EVERY physical owner and original returned BODY graph,
while the source factors are now in the DERIVED quotient-successor order and
have the exact COMMON positive period at EVERY position. -/
noncomputable def electionRMTRingFiniteOwnerUniformCyclicBodyAllocationLabels {U : Type}
    (vertices : FiniteListing U) (source : LabelIso U U) (n : Nat) {degree : Nat} (power : Fin degree)
    (word : ElectionRMTRingFiniteOwnerForwardWord n power) :
    LabelIso (ElectionRMTRingActualReturnedBodyAllocation source (finListing (n+2)) (electionRMTRingFiniteSlotAction n power)
      (electionRMTRingFiniteWordReturnedBodyLetters n power word))
      (ElectionRMTRingOriginalMixedBodyGraphAllocation (electionRMTRingUniformCyclicBodyReturnWord n power
        ((electionRMTRingFiniteOwnerCyclicWordLabels n power).forward word)) source) := by
  have maps:=electionRMTRingOrderedTargetReturnedBodyMixedAllocationLabels vertices source (finListing (n+2))
    (electionRMTRingFiniteSlotAction n power) (electionRMTRingFiniteWordReturnedBodyLetters n power word)
    (electionRMTRingFiniteReturnCycleLabels n power)
  rw [election_ring_uniform_ENTIRE_original_finite_WORD_ordered_actual_return_word_IS_uniform_cyclic_WORD] at maps
  exact maps

theorem election_ring_uniform_ENTIRE_original_finite_WORD_BODY_GRAPH_count_IS_uniform_cyclic_Adams_Cauchy_SOURCE
    {U : Type} (vertices : FiniteListing U) (source : LabelIso U U) (n : Nat) {degree : Nat} (power : Fin degree)
    (word : ElectionRMTRingFiniteOwnerForwardWord n power) (productBound bodyBound : Nat)
    (productWithinBody : productBound≤bodyBound) (within : vertices.elements.length≤productBound) :
    finiteCardinality ⟨electionRMTRingActualReturnedBodyAllocationListing vertices source (finListing (n+2))
      (electionRMTRingFiniteSlotAction n power) (electionRMTRingFiniteWordReturnedBodyLetters n power word)⟩=
      (electionRationalCycleGet (electionRMTRingOriginalMixedBodySourceProduct productBound bodyBound
        (electionRMTRingUniformCyclicBodyReturnWord n power ((electionRMTRingFiniteOwnerCyclicWordLabels n power).forward word)))
        (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices source))*
        (electionSourceCycleCentralizer (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices source)) : Rat)).floor.toNat := by
  have counted:=election_ring_allocation_ENTIRE_ordered_original_target_returned_BODY_GRAPH_FULL_normalization_IS_actual_mixed_Adams_Cauchy_SOURCE_product
    productBound bodyBound productWithinBody vertices source (finListing (n+2)) (electionRMTRingFiniteSlotAction n power)
    (electionRMTRingFiniteWordReturnedBodyLetters n power word) (electionRMTRingFiniteReturnCycleLabels n power) within
  rw [election_ring_uniform_ENTIRE_original_finite_WORD_ordered_actual_return_word_IS_uniform_cyclic_WORD] at counted
  rw [←counted,election_source_cycle_centralizer_ENTIRE_numeric_profile,
    election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),
    Rat.floor_intCast,Int.toNat_natCast]

noncomputable def electionRMTRingUniformCyclicBodySourceCount {U : Type} (vertices : FiniteListing U) (source : LabelIso U U)
    (n : Nat) {degree : Nat} (power : Fin degree) (productBound bodyBound : Nat) : Nat :=
  ((electionRMTRingCyclicFiniteLetterListing (electionRMTRingFiniteReturnCycleLastIndex n power)).elements.map (fun word=>
    (electionRationalCycleGet (electionRMTRingOriginalMixedBodySourceProduct productBound bodyBound
      (electionRMTRingUniformCyclicBodyReturnWord n power word)) (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices source))*
        (electionSourceCycleCentralizer (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices source)) : Rat)).floor.toNat)).sum

theorem election_ring_uniform_ENTIRE_original_R_guarded_SOURCE_operator_IS_complete_uniform_cyclic_Adams_Cauchy_SOURCE_count
    {U : Type} (vertices : FiniteListing U) (source : LabelIso U U) (n : Nat) {degree : Nat} (power : Fin degree)
    (productBound bodyBound : Nat) (productWithinBody : productBound≤bodyBound) (within : vertices.elements.length≤productBound) :
    electionRMTRingFiniteHistogramOriginalSourceOperator vertices source n power bodyBound=
      electionRMTRingUniformCyclicBodySourceCount vertices source n power productBound bodyBound := by
  refine (election_ring_allocation_ENTIRE_original_R_pure_guarded_SOURCE_operator_IS_ALL_actual_WORD_BODY_GRAPH_allocation_count
    vertices source n power bodyBound (Nat.le_trans within productWithinBody)).trans ?_
  exact weighted_sum_relabel (electionRMTRingFiniteOwnerForwardWordListing n power)
    (electionRMTRingCyclicFiniteLetterListing (electionRMTRingFiniteReturnCycleLastIndex n power))
    (electionRMTRingFiniteOwnerCyclicWordLabels n power) _ _ (fun word=>
      election_ring_uniform_ENTIRE_original_finite_WORD_BODY_GRAPH_count_IS_uniform_cyclic_Adams_Cauchy_SOURCE
        vertices source n power word productBound bodyBound productWithinBody within)

noncomputable def electionRMTRingNumericUniformCyclicBodySourceCount (profile : NumericCycleProfile) (n : Nat) (power : Fin (n+2)) : Nat :=
  electionRMTRingUniformCyclicBodySourceCount (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) n power
    (numericCycleProfileVertexListing profile).elements.length (n+2+(numericCycleProfileVertexListing profile).elements.length)

theorem election_ring_uniform_ENTIRE_original_R_numeric_SOURCE_operator_IS_complete_uniform_cyclic_Adams_Cauchy_SOURCE_count
    (profile : NumericCycleProfile) (n : Nat) (power : Fin (n+2)) :
    electionRMTRingNumericHistogramOriginalSourceOperator profile n power=electionRMTRingNumericUniformCyclicBodySourceCount profile n power :=
  election_ring_uniform_ENTIRE_original_R_guarded_SOURCE_operator_IS_complete_uniform_cyclic_Adams_Cauchy_SOURCE_count _ _ n power _ _ (by omega) (Nat.le_refl _)

/-- ALL-order SAME original fixed-R degree count: the actual private inventory
is counted by the complete quotient-CYCLIC source WORD sum, with exact common
Adams period and every cyclic exclusion including singleton self adjacency.
No recovered frame, owner/histogram or assumed uniform scalar weight remains. -/
theorem election_ring_uniform_ENTIRE_original_FIXED_R_GRAPH_degree_count_IS_boundary_PHASE_FALLING_uniform_CYCLIC_SOURCE_WORD_sum
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n) :
    (n+2)*finiteCardinality ⟨electionRMTOriginalFixedMarkedRDegreeListing vertices permutation (n+2)⟩=
      ((finListing (n+2)).elements.map (fun power=>electionRMTNumericBoundaryPhaseFallingFactor vertices permutation n (power,false)*
        electionRMTRingNumericUniformCyclicBodySourceCount (electionRMTRemainingInventoryNumericProfile vertices permutation n (power,false)) n power)).sum := by
  refine (election_ring_source_matrix_ENTIRE_original_FIXED_R_GRAPH_degree_count_IS_boundary_PHASE_FALLING_pure_NUMERIC_SOURCE_matrix_SUM
    vertices permutation n positive).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro power _
  exact congrArg (fun count=>electionRMTNumericBoundaryPhaseFallingFactor vertices permutation n (power,false)*count)
    (election_ring_uniform_ENTIRE_original_R_numeric_SOURCE_operator_IS_complete_uniform_cyclic_Adams_Cauchy_SOURCE_count _ n power)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionRMTRingUniformCyclicBodySourceTable (n : Nat) {degree : Nat} (power : Fin degree)
    (productBound bodyBound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleAdd productBound
    ((electionRMTRingCyclicFiniteLetterListing (electionRMTRingFiniteReturnCycleLastIndex n power)).elements.map (fun word=>
      electionRMTRingOriginalMixedBodySourceProduct productBound bodyBound (electionRMTRingUniformCyclicBodyReturnWord n power word)))

theorem election_ring_uniform_ENTIRE_complete_cyclic_WORD_SOURCE_table_unique_ordered
    (n : Nat) {degree : Nat} (power : Fin degree) (productBound bodyBound : Nat) :
    electionRationalCycleUnique (electionRMTRingUniformCyclicBodySourceTable n power productBound bodyBound) ∧
      ElectionRationalCycleOrdered (electionRMTRingUniformCyclicBodySourceTable n power productBound bodyBound) :=
by
  refine ⟨election_rational_cycle_ENTIRE_add_unique _ _,election_rational_cycle_ENTIRE_add_ordered _ _ ?_⟩
  intro table member
  obtain ⟨word,_,rfl⟩:=List.mem_map.mp member
  exact (election_ring_source_adams_ENTIRE_ALL_mixed_WORD_actual_SOURCE_products_unique_ordered productBound bodyBound _).2

/-- The COMPLETE actual cyclic source table has the normalized original graph
count at EVERY containing private profile. The sum is performed BEFORE native
integer extraction; no coefficient-wise floor distributes by assumption. -/
theorem election_ring_uniform_ENTIRE_complete_cyclic_WORD_SOURCE_table_getter_IS_FULL_normalized_original_R_operator
    {U : Type} (vertices : FiniteListing U) (source : LabelIso U U) (n : Nat) {degree : Nat} (power : Fin degree)
    (productBound bodyBound : Nat) (productWithinBody : productBound≤bodyBound) (within : vertices.elements.length≤productBound) :
    electionRationalCycleGet (electionRMTRingUniformCyclicBodySourceTable n power productBound bodyBound)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices source))=
      mkRat (electionRMTRingFiniteHistogramOriginalSourceOperator vertices source n power bodyBound : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices source)) := by
  let words:=(electionRMTRingCyclicFiniteLetterListing (electionRMTRingFiniteReturnCycleLastIndex n power)).elements
  let product:=fun word=>electionRMTRingOriginalMixedBodySourceProduct productBound bodyBound (electionRMTRingUniformCyclicBodyReturnWord n power word)
  let count:=fun word=>finiteCardinality ⟨electionRMTRingOriginalMixedBodyGraphAllocationListing (electionRMTRingUniformCyclicBodyReturnWord n power word) vertices source⟩
  have unique : ∀ table,table∈words.map product→electionRationalCycleUnique table := by
    intro table member
    obtain ⟨word,_,rfl⟩:=List.mem_map.mp member
    exact (election_ring_source_adams_ENTIRE_ALL_mixed_WORD_actual_SOURCE_products_unique_ordered productBound bodyBound _).1
  have keyWithin : (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices source)).sum≤productBound := by
    rw [unrestricted_profile_word_weight,actual_permutation_numeric_profile_weight]
    exact within
  rw [electionRMTRingUniformCyclicBodySourceTable,election_rational_cycle_ENTIRE_add_get _ _ unique,ite_eq_left keyWithin]
  simp only [List.map_map,Function.comp_def]
  have getters : (words.map (fun word=>electionRationalCycleGet (product word)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices source)))).sum=
      (words.map (fun word=>mkRat (count word : Int) (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices source)))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro word _
    exact election_ring_source_adams_ENTIRE_ALL_mixed_WORD_actual_SOURCE_getter_IS_complete_PHYSICAL_BODY_GRAPH_allocation_count
      productBound bodyBound productWithinBody _ vertices source within
  refine getters.trans ?_
  rw [←sum_mk_rat_common_den _ _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),sum_map_nat_cast]
  apply congrArg (fun total : Nat=>mkRat (total : Int) (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices source)))
  have counted:=(election_ring_uniform_ENTIRE_original_R_guarded_SOURCE_operator_IS_complete_uniform_cyclic_Adams_Cauchy_SOURCE_count
    vertices source n power productBound bodyBound productWithinBody within).symm
  refine Eq.trans ?_ counted
  apply congrArg List.sum
  apply List.map_congr_left
  intro word _
  exact (election_ring_source_adams_ENTIRE_ALL_mixed_WORD_actual_SOURCE_native_INTEGER_IS_complete_PHYSICAL_BODY_GRAPH_allocation_count
    productBound bodyBound productWithinBody _ vertices source within).symm

theorem election_ring_uniform_ENTIRE_complete_cyclic_WORD_SOURCE_table_native_INTEGER_IS_original_R_operator
    {U : Type} (vertices : FiniteListing U) (source : LabelIso U U) (n : Nat) {degree : Nat} (power : Fin degree)
    (productBound bodyBound : Nat) (productWithinBody : productBound≤bodyBound) (within : vertices.elements.length≤productBound) :
    (electionRationalCycleGet (electionRMTRingUniformCyclicBodySourceTable n power productBound bodyBound)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices source))*
      (electionSourceCycleCentralizer (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices source)) : Rat)).floor.toNat=
      electionRMTRingFiniteHistogramOriginalSourceOperator vertices source n power bodyBound := by
  rw [election_ring_uniform_ENTIRE_complete_cyclic_WORD_SOURCE_table_getter_IS_FULL_normalized_original_R_operator
    vertices source n power productBound bodyBound productWithinBody within,
    election_source_cycle_centralizer_ENTIRE_numeric_profile,
    election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),
    Rat.floor_intCast,Int.toNat_natCast]

noncomputable def electionRMTRingNumericUniformCyclicSourceTableCount (profile : NumericCycleProfile) (n : Nat) (power : Fin (n+2)) : Nat :=
  (electionRationalCycleGet (electionRMTRingUniformCyclicBodySourceTable n power (numericCycleProfileVertexListing profile).elements.length
    (n+2+(numericCycleProfileVertexListing profile).elements.length)) (unrestrictedCycleProfileWord profile)*
      (electionSourceCycleCentralizer (unrestrictedCycleProfileWord profile) : Rat)).floor.toNat

theorem election_ring_uniform_ENTIRE_original_R_numeric_operator_IS_uniform_cyclic_SOURCE_TABLE_native_count
    (profile : NumericCycleProfile) (n : Nat) (power : Fin (n+2)) :
    electionRMTRingNumericHistogramOriginalSourceOperator profile n power=electionRMTRingNumericUniformCyclicSourceTableCount profile n power := by
  have native:=election_ring_uniform_ENTIRE_complete_cyclic_WORD_SOURCE_table_native_INTEGER_IS_original_R_operator
    (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) n power
    (numericCycleProfileVertexListing profile).elements.length (n+2+(numericCycleProfileVertexListing profile).elements.length) (by omega) (Nat.le_refl _)
  have key : unrestrictedCycleProfileWord (actualPermutationNumericProfile (numericCycleProfileVertexListing profile)
      (numericCycleProfilePermutation profile))=unrestrictedCycleProfileWord profile := by
    apply election_sorted_words_ENTIRE_count_injective _ _ (ggf_profile_word_ordered _) (ggf_profile_word_ordered _)
    funext length
    rw [unrestricted_profile_word_multiplicity,unrestricted_profile_word_multiplicity]
    exact congrFun (numeric_cycle_profile_permutation_inventory profile) length
  rw [key] at native
  exact native.symm

/-- ALL-order SAME fixed-R graph degree count now uses ONE actual source-table
coefficient per original rotation: complete cyclic WORD sum of uniform Adams
factors, FULL private centralizer, then the actual native integer extraction. -/
theorem election_ring_uniform_ENTIRE_original_FIXED_R_GRAPH_degree_count_IS_boundary_PHASE_FALLING_uniform_CYCLIC_SOURCE_TABLE_native_sum
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n) :
    (n+2)*finiteCardinality ⟨electionRMTOriginalFixedMarkedRDegreeListing vertices permutation (n+2)⟩=
      ((finListing (n+2)).elements.map (fun power=>electionRMTNumericBoundaryPhaseFallingFactor vertices permutation n (power,false)*
        electionRMTRingNumericUniformCyclicSourceTableCount (electionRMTRemainingInventoryNumericProfile vertices permutation n (power,false)) n power)).sum := by
  refine (election_ring_source_matrix_ENTIRE_original_FIXED_R_GRAPH_degree_count_IS_boundary_PHASE_FALLING_pure_NUMERIC_SOURCE_matrix_SUM
    vertices permutation n positive).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro power _
  exact congrArg (fun count=>electionRMTNumericBoundaryPhaseFallingFactor vertices permutation n (power,false)*count)
    (election_ring_uniform_ENTIRE_original_R_numeric_operator_IS_uniform_cyclic_SOURCE_TABLE_native_count _ n power)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Actual sparse Cauchy product distributes over the COMPLETE finite source
sum. Intermediate mass guards are redundant once total mass fits the cutoff. -/
theorem election_ring_power_ENTIRE_actual_SOURCE_CAUCHY_distributes_RIGHT_over_complete_ADD
    (bound : Nat) (left : ElectionRationalCycleTable) (tables : List ElectionRationalCycleTable)
    (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionRationalCycleMul bound left (electionRationalCycleAdd bound tables)) observe=
      (tables.map (fun right=>electionRationalCycleObservation (electionRationalCycleMul bound left right) observe)).sum := by
  simp only [election_rational_cycle_ENTIRE_mul_observation,election_rational_cycle_ENTIRE_add_observation]
  have cut (p q : List Nat) :
      (if q.sum≤bound then if p.sum+q.sum≤bound then observe (sortedMassList (p++q)) else 0 else 0)=
        (if p.sum+q.sum≤bound then observe (sortedMassList (p++q)) else 0) := by
    by_cases total : p.sum+q.sum≤bound
    · have fits : q.sum≤bound:=by omega
      simp only [ite_eq_left total,ite_eq_left fits]
    · simp only [ite_eq_right total,ite_self]
  simp only [cut]
  exact election_rational_cycle_ENTIRE_observation_sum tables left _

theorem election_ring_power_ENTIRE_actual_SOURCE_CAUCHY_distributes_LEFT_over_complete_ADD
    (bound : Nat) (tables : List ElectionRationalCycleTable) (right : ElectionRationalCycleTable)
    (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionRationalCycleMul bound (electionRationalCycleAdd bound tables) right) observe=
      (tables.map (fun left=>electionRationalCycleObservation (electionRationalCycleMul bound left right) observe)).sum := by
  rw [election_rational_cycle_ENTIRE_mul_comm_observation,
    election_ring_power_ENTIRE_actual_SOURCE_CAUCHY_distributes_RIGHT_over_complete_ADD]
  apply congrArg List.sum
  apply List.map_congr_left
  intro left _
  exact election_rational_cycle_ENTIRE_mul_comm_observation bound right left observe

theorem election_ring_power_ENTIRE_actual_SOURCE_CAUCHY_ZERO_RIGHT
    (bound : Nat) (left : ElectionRationalCycleTable) (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionRationalCycleMul bound left []) observe=0 := by
  rw [election_rational_cycle_ENTIRE_mul_observation]
  change electionRationalCycleObservation left (fun _=>0)=0
  exact election_rational_cycle_ENTIRE_observation_zero left

theorem election_ring_power_ENTIRE_actual_SOURCE_CAUCHY_ZERO_LEFT
    (bound : Nat) (right : ElectionRationalCycleTable) (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionRationalCycleMul bound [] right) observe=0 := by
  rw [election_rational_cycle_ENTIRE_mul_comm_observation,
    election_ring_power_ENTIRE_actual_SOURCE_CAUCHY_ZERO_RIGHT]

/-- REAL rational source scalar operations for the unpointed BODY count.
This does not assert a rooted or derivative dual model. -/
def electionRMTRingBodySourceTableOps (bound : Nat) : ElectionAVNetworkDualOps ElectionRationalCycleTable where
  zero:=[]
  one:=electionRationalCycleOne
  add first rest:=electionRationalCycleAdd bound (first::rest)
  scale table scalar:=electionRationalCycleScale bound table scalar
  mul:=electionRationalCycleMul bound

noncomputable def electionRMTRingLiteralBodySourceTransfer (bound : Nat) (weights : ElectionRMTRingForwardLetter→ElectionRationalCycleTable) :
    ElectionAVBlockMatrix ElectionRationalCycleTable :=
  electionAVBlockRingTransfer (electionRMTRingBodySourceTableOps bound) (weights electionRMTRingForwardCLetter)
    (electionRationalCycleAdd bound [weights electionRMTRingForwardRALetter,weights electionRMTRingForwardELetter])

noncomputable def electionRMTRingLiteralBodySourceMatrixProduct (bound : Nat) :
    List (ElectionRMTRingForwardLetter→ElectionRationalCycleTable)→ElectionAVBlockMatrix ElectionRationalCycleTable
  | []=>electionAVBlockDualMatOne (electionRMTRingBodySourceTableOps bound)
  | weight::rest=>electionAVBlockDualMatMul (electionRMTRingBodySourceTableOps bound)
    (electionRMTRingLiteralBodySourceTransfer bound weight) (electionRMTRingLiteralBodySourceMatrixProduct bound rest)

noncomputable def electionRMTRingBodySourceLetterPathWeight (bound : Nat) :
    List (ElectionRMTRingForwardLetter→ElectionRationalCycleTable)→Fin 2→Fin 2→List ElectionRMTRingForwardLetter→ElectionRationalCycleTable
  | [],previous,finish,[]=>if previous=finish then electionRationalCycleOne else []
  | weight::weights,previous,finish,letter::letters=>
      if previous=1 ∧ electionRMTRingForwardLetterState letter=1 then [] else
        electionRationalCycleMul bound (weight letter)
          (electionRMTRingBodySourceLetterPathWeight bound weights (electionRMTRingForwardLetterState letter) finish letters)
  | _,_,_,_=>[]

theorem election_ring_power_ENTIRE_actual_SOURCE_letter_PATH_WEIGHT_bounded
    (bound : Nat) (weights : List (ElectionRMTRingForwardLetter→ElectionRationalCycleTable)) (previous finish : Fin 2)
    (letters : List ElectionRMTRingForwardLetter) :
    ElectionRationalCycleBounded bound (electionRMTRingBodySourceLetterPathWeight bound weights previous finish letters) := by
  cases weights with
  | nil=>cases letters with
    | nil=>by_cases same : previous=finish
           · simpa only [electionRMTRingBodySourceLetterPathWeight,ite_eq_left same] using election_rational_cycle_ENTIRE_one_bounded bound
           · simp only [electionRMTRingBodySourceLetterPathWeight,ite_eq_right same];intro entry absent;cases absent
    | cons _ _=>intro entry absent;cases absent
  | cons weight weights=>cases letters with
    | nil=>intro entry absent;cases absent
    | cons letter letters=>
      by_cases blocked : previous=1 ∧ electionRMTRingForwardLetterState letter=1
      · simp only [electionRMTRingBodySourceLetterPathWeight,ite_eq_left blocked];intro entry absent;cases absent
      · simp only [electionRMTRingBodySourceLetterPathWeight,ite_eq_right blocked]
        exact election_rational_cycle_ENTIRE_clean_bounded bound _

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_power_ENTIRE_SOURCE_ZERO_observation (observe : List Nat→Rat) :
    electionRationalCycleObservation [] observe=0 := rfl

theorem election_ring_power_ENTIRE_actual_SOURCE_MATRIX_entry_IS_complete_THREE_letter_PATH_sum
    (bound : Nat) (weights : List (ElectionRMTRingForwardLetter→ElectionRationalCycleTable)) (previous finish : Fin 2)
    (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionRMTRingLiteralBodySourceMatrixProduct bound weights previous finish) observe=
      ((fixedWordCandidates electionRMTRingForwardLetterListing.elements weights.length).map (fun letters=>
        electionRationalCycleObservation (electionRMTRingBodySourceLetterPathWeight bound weights previous finish letters) observe)).sum := by
  induction weights generalizing previous finish observe with
  | nil=>simp [electionRMTRingLiteralBodySourceMatrixProduct,electionAVBlockDualMatOne,electionRMTRingBodySourceTableOps,
      fixedWordCandidates,electionRMTRingBodySourceLetterPathWeight,Rat.add_zero]
  | cons weight weights ih=>
    have expand (w : ElectionRationalCycleTable) (state : Fin 2) :
        electionRationalCycleObservation (electionRationalCycleMul bound w
          (electionRMTRingLiteralBodySourceMatrixProduct bound weights state finish)) observe=
        ((fixedWordCandidates electionRMTRingForwardLetterListing.elements weights.length).map (fun letters=>
          electionRationalCycleObservation (electionRationalCycleMul bound w
            (electionRMTRingBodySourceLetterPathWeight bound weights state finish letters)) observe)).sum := by
      simp only [election_rational_cycle_ENTIRE_mul_observation,ih]
      exact election_rational_cycle_ENTIRE_observation_sum _ w _
    have add (a b : ElectionRationalCycleTable) (aBound : ElectionRationalCycleBounded bound a)
        (bBound : ElectionRationalCycleBounded bound b) :
        electionRationalCycleObservation (electionRationalCycleAdd bound [a,b]) observe=
          electionRationalCycleObservation a observe+electionRationalCycleObservation b observe := by
      rw [election_rational_cycle_ENTIRE_add_bounded_observation bound [a,b] (by
        intro table member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl|rfl
        · exact aBound
        · exact bBound)]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
    have zeroSum (l : List (List ElectionRMTRingForwardLetter)) : (l.map (fun _=>(0 : Rat))).sum=0 :=
      election_sparse_rational_ENTIRE_sum_zero l _ (fun _ _=>rfl)
    rcases election_mso_series_ENTIRE_two_pole_cases previous with rfl|rfl
    all_goals simp only [List.length_cons,fixedWordCandidates,electionRMTRingForwardLetterListing,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,List.sum_append,List.map_map,Function.comp_def,
      electionRMTRingBodySourceLetterPathWeight,electionRMTRingForwardLetterState,
      electionRMTRingForwardCLetter,electionRMTRingForwardRALetter,electionRMTRingForwardELetter,
      reduceCtorEq,ite_true,ite_false,show (0 : Fin 2)≠1 by decide,
      and_false,and_true,ite_false,ite_true,and_self,election_ring_power_ENTIRE_SOURCE_ZERO_observation,zeroSum,Rat.add_zero]
    all_goals change electionRationalCycleObservation (electionRationalCycleAdd bound [electionRationalCycleMul bound _ _,electionRationalCycleMul bound _ _]) observe=_
    all_goals rw [add _ _ (by exact election_rational_cycle_ENTIRE_clean_bounded bound _) (by exact election_rational_cycle_ENTIRE_clean_bounded bound _)]
    · change electionRationalCycleObservation (electionRationalCycleMul bound (weight electionRMTRingForwardCLetter) _) observe+
        electionRationalCycleObservation (electionRationalCycleMul bound (electionRationalCycleAdd bound
          [weight electionRMTRingForwardRALetter,weight electionRMTRingForwardELetter]) _) observe=_
      rw [election_ring_power_ENTIRE_actual_SOURCE_CAUCHY_distributes_LEFT_over_complete_ADD]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero,expand]
      rfl
    · change electionRationalCycleObservation (electionRationalCycleMul bound (weight electionRMTRingForwardCLetter) _) observe+
        electionRationalCycleObservation (electionRationalCycleMul bound [] _) observe=_
      rw [election_ring_power_ENTIRE_actual_SOURCE_CAUCHY_ZERO_LEFT,Rat.add_zero,expand]
      rfl

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionRMTRingBodySourceLetterWordWeight (bound : Nat) :
    List (ElectionRMTRingForwardLetter→ElectionRationalCycleTable)→List ElectionRMTRingForwardLetter→ElectionRationalCycleTable
  | [],[]=>electionRationalCycleOne
  | weight::weights,letter::letters=>electionRationalCycleMul bound (weight letter)
      (electionRMTRingBodySourceLetterWordWeight bound weights letters)
  | _,_=>[]

theorem election_ring_power_ENTIRE_actual_SOURCE_letter_WORD_WEIGHT_bounded
    (bound : Nat) (weights : List (ElectionRMTRingForwardLetter→ElectionRationalCycleTable))
    (letters : List ElectionRMTRingForwardLetter) :
    ElectionRationalCycleBounded bound (electionRMTRingBodySourceLetterWordWeight bound weights letters) := by
  cases weights with
  | nil=>cases letters with
    | nil=>exact election_rational_cycle_ENTIRE_one_bounded bound
    | cons _ _=>intro entry absent;cases absent
  | cons weight weights=>cases letters with
    | nil=>intro entry absent;cases absent
    | cons letter letters=>exact election_rational_cycle_ENTIRE_clean_bounded bound _

theorem election_ring_power_ENTIRE_actual_SOURCE_PATH_WEIGHT_IS_original_WORD_product_OR_exact_ZERO
    (bound : Nat) (weights : List (ElectionRMTRingForwardLetter→ElectionRationalCycleTable)) (previous finish : Fin 2)
    (letters : List ElectionRMTRingForwardLetter) (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionRMTRingBodySourceLetterPathWeight bound weights previous finish letters) observe=
      if ElectionRMTRingLetterPathAccepted previous finish letters then
        electionRationalCycleObservation (electionRMTRingBodySourceLetterWordWeight bound weights letters) observe else 0 := by
  induction weights generalizing previous letters observe with
  | nil=>
    cases letters with
    | nil=>by_cases same : previous=finish
           all_goals simp [electionRMTRingBodySourceLetterPathWeight,electionRMTRingBodySourceLetterWordWeight,
             ElectionRMTRingLetterPathAccepted,same,election_ring_power_ENTIRE_SOURCE_ZERO_observation]
    | cons _ _=>simp [electionRMTRingBodySourceLetterPathWeight,electionRMTRingBodySourceLetterWordWeight,
        election_ring_power_ENTIRE_SOURCE_ZERO_observation]
  | cons weight weights ih=>
    cases letters with
    | nil=>simp [electionRMTRingBodySourceLetterPathWeight,electionRMTRingBodySourceLetterWordWeight,
        election_ring_power_ENTIRE_SOURCE_ZERO_observation]
    | cons letter letters=>
      by_cases blocked : previous=1 ∧ electionRMTRingForwardLetterState letter=1
      · simp [electionRMTRingBodySourceLetterPathWeight,ElectionRMTRingLetterPathAccepted,blocked,
          election_ring_power_ENTIRE_SOURCE_ZERO_observation]
      · by_cases tail : ElectionRMTRingLetterPathAccepted (electionRMTRingForwardLetterState letter) finish letters
        all_goals simp only [electionRMTRingBodySourceLetterPathWeight,electionRMTRingBodySourceLetterWordWeight,
          ElectionRMTRingLetterPathAccepted,blocked,not_false_eq_true,and_true,and_false,
          tail,ite_true,ite_false,election_rational_cycle_ENTIRE_mul_observation,ih,
          election_rational_cycle_ENTIRE_observation_zero]

theorem election_ring_power_ENTIRE_BOTH_actual_SOURCE_diagonal_PATHS_count_EACH_nonempty_CYCLIC_WORD_once
    (bound : Nat) (weights : List (ElectionRMTRingForwardLetter→ElectionRationalCycleTable))
    (letters : List ElectionRMTRingForwardLetter) (nonempty : letters≠[]) (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionRMTRingBodySourceLetterPathWeight bound weights 0 0 letters) observe+
      electionRationalCycleObservation (electionRMTRingBodySourceLetterPathWeight bound weights 1 1 letters) observe=
      if ElectionRMTRingLetterAllowedAfter (electionRMTRingLetterFinalState 0 letters) letters then
        electionRationalCycleObservation (electionRMTRingBodySourceLetterWordWeight bound weights letters) observe else 0 := by
  have final : electionRMTRingLetterFinalState 1 letters=electionRMTRingLetterFinalState 0 letters := by
    cases letters with
    | nil=>exact False.elim (nonempty rfl)
    | cons _ _=>rfl
  rw [election_ring_power_ENTIRE_actual_SOURCE_PATH_WEIGHT_IS_original_WORD_product_OR_exact_ZERO,
    election_ring_power_ENTIRE_actual_SOURCE_PATH_WEIGHT_IS_original_WORD_product_OR_exact_ZERO]
  rw [election_ring_trace_ENTIRE_original_letter_PATH_ACCEPTANCE_IS_all_adjacencies_AND_real_final_state,
    election_ring_trace_ENTIRE_original_letter_PATH_ACCEPTANCE_IS_all_adjacencies_AND_real_final_state,final]
  rcases election_mso_series_ENTIRE_two_pole_cases (electionRMTRingLetterFinalState 0 letters) with zero|one
  · simp only [zero,show (0 : Fin 2)≠1 by decide,and_true,and_false,ite_false,Rat.add_zero]
  · simp only [one,show (1 : Fin 2)≠0 by decide,and_true,and_false,ite_false,Rat.zero_add]

theorem election_ring_power_ENTIRE_actual_SOURCE_TRACE_IS_complete_original_CYCLIC_three_letter_WORD_sum
    (bound : Nat) (weights : List (ElectionRMTRingForwardLetter→ElectionRationalCycleTable))
    (positive : 0<weights.length) (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionRMTRingLiteralBodySourceMatrixProduct bound weights 0 0) observe+
      electionRationalCycleObservation (electionRMTRingLiteralBodySourceMatrixProduct bound weights 1 1) observe=
      ((fixedWordCandidates electionRMTRingForwardLetterListing.elements weights.length).map (fun letters=>
        if ElectionRMTRingLetterAllowedAfter (electionRMTRingLetterFinalState 0 letters) letters then
          electionRationalCycleObservation (electionRMTRingBodySourceLetterWordWeight bound weights letters) observe else 0)).sum := by
  rw [election_ring_power_ENTIRE_actual_SOURCE_MATRIX_entry_IS_complete_THREE_letter_PATH_sum,
    election_ring_power_ENTIRE_actual_SOURCE_MATRIX_entry_IS_complete_THREE_letter_PATH_sum,
    ←election_sparse_rational_ENTIRE_sum_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro letters member
  apply election_ring_power_ENTIRE_BOTH_actual_SOURCE_diagonal_PATHS_count_EACH_nonempty_CYCLIC_WORD_once
  intro empty
  have length:=fixed_word_candidates_length member
  rw [empty] at length
  simp only [List.length_nil] at length
  omega

theorem election_ring_power_ENTIRE_actual_SOURCE_TRACE_IS_complete_original_cyclic_FIN_WORD_sum
    (bound n : Nat) (weights : Fin (n+1)→ElectionRMTRingForwardLetter→ElectionRationalCycleTable) (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionRMTRingLiteralBodySourceMatrixProduct bound (List.ofFn weights) 0 0) observe+
      electionRationalCycleObservation (electionRMTRingLiteralBodySourceMatrixProduct bound (List.ofFn weights) 1 1) observe=
      ((electionRMTRingCyclicFiniteLetterListing n).elements.map (fun word=>
        electionRationalCycleObservation (electionRMTRingBodySourceLetterWordWeight bound (List.ofFn weights) (List.ofFn word.val)) observe)).sum := by
  let raw:=functionListing (finListing (n+1)) electionRMTRingForwardLetterListing electionRMTRingForwardCLetter
  let rows:=fixedLengthWordListing electionRMTRingForwardLetterListing (n+1)
  have reindex:=weighted_sum_relabel_rational raw rows (electionRMTRingFunctionWordListLabels (A:=ElectionRMTRingForwardLetter) (n+1))
    (fun word=>if ∀ i,¬(electionRMTRingForwardLetterState (word i)=1 ∧
        electionRMTRingForwardLetterState (word ((cyclicPermutation (n+1) (by omega)).forward i))=1) then
      electionRationalCycleObservation (electionRMTRingBodySourceLetterWordWeight bound (List.ofFn weights) (List.ofFn word)) observe else 0)
    (fun word=>if ElectionRMTRingLetterAllowedAfter (electionRMTRingLetterFinalState 0 word.val) word.val then
      electionRationalCycleObservation (electionRMTRingBodySourceLetterWordWeight bound (List.ofFn weights) word.val) observe else 0) (by
      intro word
      change _=(if ElectionRMTRingLetterAllowedAfter
        (electionRMTRingLetterFinalState 0 (List.ofFn word)) (List.ofFn word) then
          electionRationalCycleObservation (electionRMTRingBodySourceLetterWordWeight bound (List.ofFn weights) (List.ofFn word)) observe else 0)
      rw [election_ring_trace_ENTIRE_closed_list_PATH_IS_same_original_cyclic_FIN_exclusion]
      split <;> simp_all)
  have rowSum : (rows.elements.map (fun word=>if ElectionRMTRingLetterAllowedAfter
        (electionRMTRingLetterFinalState 0 word.val) word.val then
          electionRationalCycleObservation (electionRMTRingBodySourceLetterWordWeight bound (List.ofFn weights) word.val) observe else 0)).sum=
      ((fixedWordCandidates electionRMTRingForwardLetterListing.elements (n+1)).map (fun word=>
        if ElectionRMTRingLetterAllowedAfter (electionRMTRingLetterFinalState 0 word) word then
          electionRationalCycleObservation (electionRMTRingBodySourceLetterWordWeight bound (List.ofFn weights) word) observe else 0)).sum := by
    have values:=fixed_length_word_listing_values electionRMTRingForwardLetterListing (n+1)
    have same:=congrArg (fun lists=>(lists.map (fun word=>if ElectionRMTRingLetterAllowedAfter
      (electionRMTRingLetterFinalState 0 word) word then electionRationalCycleObservation
        (electionRMTRingBodySourceLetterWordWeight bound (List.ofFn weights) word) observe else 0)).sum) values
    simpa only [List.map_map,Function.comp_def] using same
  have trace:=election_ring_power_ENTIRE_actual_SOURCE_TRACE_IS_complete_original_CYCLIC_three_letter_WORD_sum
    bound (List.ofFn weights) (by simp only [List.length_ofFn];omega) observe
  rw [List.length_ofFn] at trace
  refine trace.trans ((reindex.trans rowSum).symm.trans ?_)
  exact (weighted_subtype_sum_rational raw _ (fun word=>electionRationalCycleObservation
    (electionRMTRingBodySourceLetterWordWeight bound (List.ofFn weights) (List.ofFn word)) observe)).symm

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_power_ENTIRE_actual_SOURCE_MATRIX_MUL_cell_observation
    (bound : Nat) (a b : ElectionAVBlockMatrix ElectionRationalCycleTable) (i j : Fin 2) (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionAVBlockDualMatMul (electionRMTRingBodySourceTableOps bound) a b i j) observe=
      electionRationalCycleObservation (electionRationalCycleMul bound (a i 0) (b 0 j)) observe+
        electionRationalCycleObservation (electionRationalCycleMul bound (a i 1) (b 1 j)) observe := by
  change electionRationalCycleObservation (electionRationalCycleAdd bound [_ , _]) observe=_
  rw [election_rational_cycle_ENTIRE_add_bounded_observation _ _ (by
    intro table member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl
    all_goals exact election_rational_cycle_ENTIRE_clean_bounded bound _)]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero,electionRMTRingBodySourceTableOps]

theorem election_ring_power_ENTIRE_actual_SOURCE_MATRIX_MUL_associative_ALL_WORDS
    (bound : Nat) (a b c : ElectionAVBlockMatrix ElectionRationalCycleTable) :
    ElectionAVBlockMatricesModels ElectionAVNetworkWordSame
      (electionAVBlockDualMatMul (electionRMTRingBodySourceTableOps bound)
        (electionAVBlockDualMatMul (electionRMTRingBodySourceTableOps bound) a b) c)
      (electionAVBlockDualMatMul (electionRMTRingBodySourceTableOps bound) a
        (electionAVBlockDualMatMul (electionRMTRingBodySourceTableOps bound) b c)) := by
  intro i j observe
  rw [election_ring_power_ENTIRE_actual_SOURCE_MATRIX_MUL_cell_observation,
    election_ring_power_ENTIRE_actual_SOURCE_MATRIX_MUL_cell_observation]
  change electionRationalCycleObservation (electionRationalCycleMul bound (electionRationalCycleAdd bound [_ , _]) _) observe+
      electionRationalCycleObservation (electionRationalCycleMul bound (electionRationalCycleAdd bound [_ , _]) _) observe=
    electionRationalCycleObservation (electionRationalCycleMul bound _ (electionRationalCycleAdd bound [_ , _])) observe+
      electionRationalCycleObservation (electionRationalCycleMul bound _ (electionRationalCycleAdd bound [_ , _])) observe
  simp only [electionRMTRingBodySourceTableOps,election_ring_power_ENTIRE_actual_SOURCE_CAUCHY_distributes_LEFT_over_complete_ADD,
    election_ring_power_ENTIRE_actual_SOURCE_CAUCHY_distributes_RIGHT_over_complete_ADD,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero,
    election_rational_cycle_ENTIRE_mul_assoc_observation]
  simp only [Rat.add_assoc,Rat.add_left_comm]

theorem election_ring_power_ENTIRE_actual_SOURCE_MATRIX_MUL_preserves_ALL_WORDS
    (bound : Nat) (a b c d : ElectionAVBlockMatrix ElectionRationalCycleTable)
    (first : ElectionAVBlockMatricesModels ElectionAVNetworkWordSame a c)
    (last : ElectionAVBlockMatricesModels ElectionAVNetworkWordSame b d) :
    ElectionAVBlockMatricesModels ElectionAVNetworkWordSame
      (electionAVBlockDualMatMul (electionRMTRingBodySourceTableOps bound) a b)
      (electionAVBlockDualMatMul (electionRMTRingBodySourceTableOps bound) c d) := by
  intro i j observe
  rw [election_ring_power_ENTIRE_actual_SOURCE_MATRIX_MUL_cell_observation,
    election_ring_power_ENTIRE_actual_SOURCE_MATRIX_MUL_cell_observation]
  have zero:=election_AV_word_identification_ENTIRE_MUL_preserves_ALL_WORD_observations bound _ _ _ _ (first i 0) (last 0 j) observe
  have one:=election_AV_word_identification_ENTIRE_MUL_preserves_ALL_WORD_observations bound _ _ _ _ (first i 1) (last 1 j) observe
  exact (congrArg (fun value=>value+_) zero).trans (congrArg (fun value=>_+value) one)

theorem election_ring_power_ENTIRE_actual_SOURCE_MATRIX_IDENTITY_commutes_ALL_WORDS
    (bound : Nat) (a : ElectionAVBlockMatrix ElectionRationalCycleTable) :
    ElectionAVBlockMatricesModels ElectionAVNetworkWordSame
      (electionAVBlockDualMatMul (electionRMTRingBodySourceTableOps bound)
        (electionAVBlockDualMatOne (electionRMTRingBodySourceTableOps bound)) a)
      (electionAVBlockDualMatMul (electionRMTRingBodySourceTableOps bound) a
        (electionAVBlockDualMatOne (electionRMTRingBodySourceTableOps bound))) := by
  intro i j observe
  rw [election_ring_power_ENTIRE_actual_SOURCE_MATRIX_MUL_cell_observation,
    election_ring_power_ENTIRE_actual_SOURCE_MATRIX_MUL_cell_observation]
  rcases election_mso_series_ENTIRE_two_pole_cases i with rfl|rfl
  all_goals rcases election_mso_series_ENTIRE_two_pole_cases j with rfl|rfl
  all_goals simp only [electionAVBlockDualMatOne,electionRMTRingBodySourceTableOps,ite_true,
    show (0 : Fin 2)≠1 by decide,show (1 : Fin 2)≠0 by decide,ite_false,
    election_ring_power_ENTIRE_actual_SOURCE_CAUCHY_ZERO_LEFT,election_ring_power_ENTIRE_actual_SOURCE_CAUCHY_ZERO_RIGHT,
    Rat.add_zero,Rat.zero_add]
  all_goals exact election_rational_cycle_ENTIRE_mul_comm_observation bound _ _ observe

noncomputable def electionRMTRingBodySourceMatrixPower (bound : Nat)
    (transfer : ElectionAVBlockMatrix ElectionRationalCycleTable) : Nat→ElectionAVBlockMatrix ElectionRationalCycleTable
  | 0=>electionAVBlockDualMatOne (electionRMTRingBodySourceTableOps bound)
  | k+1=>electionAVBlockDualMatMul (electionRMTRingBodySourceTableOps bound) transfer
      (electionRMTRingBodySourceMatrixPower bound transfer k)

theorem election_ring_power_ENTIRE_actual_SOURCE_TRANSFER_commutes_EVERY_real_MATRIX_POWER
    (bound : Nat) (transfer : ElectionAVBlockMatrix ElectionRationalCycleTable) (k : Nat) :
    ElectionAVBlockMatricesModels ElectionAVNetworkWordSame
      (electionAVBlockDualMatMul (electionRMTRingBodySourceTableOps bound)
        (electionRMTRingBodySourceMatrixPower bound transfer k) transfer)
      (electionAVBlockDualMatMul (electionRMTRingBodySourceTableOps bound) transfer
        (electionRMTRingBodySourceMatrixPower bound transfer k)) := by
  induction k with
  | zero=>exact election_ring_power_ENTIRE_actual_SOURCE_MATRIX_IDENTITY_commutes_ALL_WORDS bound transfer
  | succ k ih=>
    have assoc:=election_ring_power_ENTIRE_actual_SOURCE_MATRIX_MUL_associative_ALL_WORDS bound transfer
      (electionRMTRingBodySourceMatrixPower bound transfer k) transfer
    have replace:=election_ring_power_ENTIRE_actual_SOURCE_MATRIX_MUL_preserves_ALL_WORDS bound transfer _ transfer _
      (fun _ _ _=>rfl) ih
    intro i j observe
    exact (assoc i j observe).trans (replace i j observe)

theorem election_ring_power_ENTIRE_actual_INNER_RIGHT_multiplication_IS_same_SOURCE_TRANSFER_POWER_ALL_WORDS
    (bound : Nat) (transfer : ElectionAVBlockMatrix ElectionRationalCycleTable) (period : Nat)
    (initial : ElectionRationalCycleTable) (steps : Nat) :
    ElectionAVBlockMatricesModels ElectionAVNetworkWordSame
      (electionAVBlockRingInnerRun (electionRMTRingBodySourceTableOps bound) transfer period initial steps).fst
      (electionRMTRingBodySourceMatrixPower bound transfer steps) := by
  induction steps with
  | zero=>intro _ _ _;rfl
  | succ steps ih=>
    have replace:=election_ring_power_ENTIRE_actual_SOURCE_MATRIX_MUL_preserves_ALL_WORDS bound _ transfer _ transfer
      ih (fun _ _ _=>rfl)
    have commute:=election_ring_power_ENTIRE_actual_SOURCE_TRANSFER_commutes_EVERY_real_MATRIX_POWER bound transfer steps
    intro i j observe
    change electionRationalCycleObservation ((electionAVBlockRingInnerRun (electionRMTRingBodySourceTableOps bound) transfer period initial (steps+1)).fst i j) observe=_
    rw [election_AV_ring_matrix_ENTIRE_actual_INNER_loop_successor]
    exact (replace i j observe).trans (commute i j observe)

theorem election_ring_power_ENTIRE_constant_SOURCE_matrix_PRODUCT_IS_real_TRANSFER_POWER
    (bound : Nat) (weight : ElectionRMTRingForwardLetter→ElectionRationalCycleTable) (steps : Nat) :
    electionRMTRingLiteralBodySourceMatrixProduct bound (List.replicate steps weight)=
      electionRMTRingBodySourceMatrixPower bound (electionRMTRingLiteralBodySourceTransfer bound weight) steps := by
  induction steps with
  | zero=>rfl
  | succ steps ih=>simp only [List.replicate_succ,electionRMTRingLiteralBodySourceMatrixProduct,electionRMTRingBodySourceMatrixPower,ih]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionRMTRingUniformBodySourceTransfer (productBound bodyBound periodMinusOne : Nat) :
    ElectionAVBlockMatrix ElectionRationalCycleTable :=
  electionRMTRingLiteralBodySourceTransfer productBound (fun letter=>electionRationalCycleAdams productBound
    (electionRMTRingOriginalForwardBodyCharacterSource letter bodyBound) (periodMinusOne+1))

noncomputable def electionRMTRingUniformBodySourcePowerTrace (productBound bodyBound periodMinusOne cycleLast : Nat) :
    ElectionRationalCycleTable :=
  electionRationalCycleAdd productBound
    [electionRMTRingBodySourceMatrixPower productBound (electionRMTRingUniformBodySourceTransfer productBound bodyBound periodMinusOne) (cycleLast+1) 0 0,
     electionRMTRingBodySourceMatrixPower productBound (electionRMTRingUniformBodySourceTransfer productBound bodyBound periodMinusOne) (cycleLast+1) 1 1]

theorem election_ring_power_ENTIRE_actual_SOURCE_MATRIX_POWER_bounded_EVERY_cell
    (bound : Nat) (transfer : ElectionAVBlockMatrix ElectionRationalCycleTable) (steps : Nat) (i j : Fin 2) :
    ElectionRationalCycleBounded bound (electionRMTRingBodySourceMatrixPower bound transfer steps i j) := by
  cases steps with
  | zero=>by_cases same : i=j
          · simpa only [electionRMTRingBodySourceMatrixPower,electionAVBlockDualMatOne,ite_eq_left same,electionRMTRingBodySourceTableOps] using
              election_rational_cycle_ENTIRE_one_bounded bound
          · simp only [electionRMTRingBodySourceMatrixPower,electionAVBlockDualMatOne,ite_eq_right same,electionRMTRingBodySourceTableOps]
            intro entry absent;cases absent
  | succ _=>exact election_rational_cycle_ENTIRE_clean_bounded bound _

theorem election_ring_power_ENTIRE_constant_BODY_SOURCE_WORD_IS_literal_uniform_Adams_Cauchy_product
    (productBound bodyBound periodMinusOne length : Nat) (word : Fin length→ElectionRMTRingForwardLetter) :
    electionRMTRingBodySourceLetterWordWeight productBound
      (List.replicate length (fun letter=>electionRationalCycleAdams productBound
        (electionRMTRingOriginalForwardBodyCharacterSource letter bodyBound) (periodMinusOne+1))) (List.ofFn word)=
      electionRMTRingOriginalMixedBodySourceProduct productBound bodyBound (List.ofFn (fun i=>(periodMinusOne,word i))) := by
  induction length with
  | zero=>rfl
  | succ length ih=>
    rw [List.replicate_succ,List.ofFn_succ,List.ofFn_succ,
      electionRMTRingBodySourceLetterWordWeight,electionRMTRingOriginalMixedBodySourceProduct,ih]

/-- COMPLETE cyclic source WORD sum equals the ACTUAL literal two-by-two
TRANSFER POWER TRACE at EVERY coefficient/observation. Cauchy products retain
all private-profile splits; singleton closing exclusions are unchanged. -/
theorem election_ring_power_ENTIRE_complete_uniform_CYCLIC_BODY_SOURCE_TABLE_IS_actual_TRANSFER_POWER_TRACE
    (n : Nat) {degree : Nat} (power : Fin degree) (productBound bodyBound : Nat) :
    ElectionAVNetworkWordSame (electionRMTRingUniformCyclicBodySourceTable n power productBound bodyBound)
      (electionRMTRingUniformBodySourcePowerTrace productBound bodyBound
        (electionRMTRingFiniteCommonReturnPeriodMinusOne n power) (electionRMTRingFiniteReturnCycleLastIndex n power)) := by
  let cycleLast:=electionRMTRingFiniteReturnCycleLastIndex n power
  let periodMinusOne:=electionRMTRingFiniteCommonReturnPeriodMinusOne n power
  let weight:=fun letter=>electionRationalCycleAdams productBound
    (electionRMTRingOriginalForwardBodyCharacterSource letter bodyBound) (periodMinusOne+1)
  have constant (q : Nat) : List.ofFn (fun _ : Fin q=>weight)=List.replicate q weight := by
    induction q with
    | zero=>rfl
    | succ q ih=>rw [List.ofFn_succ,List.replicate_succ,ih]
  have mixedBound (word : List (Nat×ElectionRMTRingForwardLetter)) :
      ElectionRationalCycleBounded productBound (electionRMTRingOriginalMixedBodySourceProduct productBound bodyBound word) := by
    cases word with
    | nil=>exact election_rational_cycle_ENTIRE_one_bounded productBound
    | cons _ _=>exact election_rational_cycle_ENTIRE_clean_bounded productBound _
  intro observe
  have trace:=election_ring_power_ENTIRE_actual_SOURCE_TRACE_IS_complete_original_cyclic_FIN_WORD_sum productBound cycleLast
    (fun _=>weight) observe
  simp only [constant,election_ring_power_ENTIRE_constant_SOURCE_matrix_PRODUCT_IS_real_TRANSFER_POWER] at trace
  dsimp only [weight] at trace
  simp only [election_ring_power_ENTIRE_constant_BODY_SOURCE_WORD_IS_literal_uniform_Adams_Cauchy_product] at trace
  unfold electionRMTRingUniformCyclicBodySourceTable electionRMTRingUniformBodySourcePowerTrace
  rw [election_rational_cycle_ENTIRE_add_bounded_observation _ _ (by
    intro table member
    obtain ⟨word,_,rfl⟩:=List.mem_map.mp member
    exact mixedBound _),election_rational_cycle_ENTIRE_add_bounded_observation _ _ (by
      intro table member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl
      all_goals exact election_ring_power_ENTIRE_actual_SOURCE_MATRIX_POWER_bounded_EVERY_cell _ _ _ _ _)]
  simp only [List.map_map,Function.comp_def,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
  exact trace.symm

theorem election_ring_power_ENTIRE_complete_uniform_CYCLIC_SOURCE_and_actual_TRANSFER_POWER_TRACE_have_same_ALL_getters
    (n : Nat) {degree : Nat} (power : Fin degree) (productBound bodyBound : Nat) (key : List Nat) :
    electionRationalCycleGet (electionRMTRingUniformCyclicBodySourceTable n power productBound bodyBound) key=
      electionRationalCycleGet (electionRMTRingUniformBodySourcePowerTrace productBound bodyBound
        (electionRMTRingFiniteCommonReturnPeriodMinusOne n power) (electionRMTRingFiniteReturnCycleLastIndex n power)) key := by
  have same:=election_ring_power_ENTIRE_complete_uniform_CYCLIC_BODY_SOURCE_TABLE_IS_actual_TRANSFER_POWER_TRACE n power productBound bodyBound
    (fun candidate=>if candidate=key then 1 else 0)
  have traceUnique : electionRationalCycleUnique (electionRMTRingUniformBodySourcePowerTrace productBound bodyBound
      (electionRMTRingFiniteCommonReturnPeriodMinusOne n power) (electionRMTRingFiniteReturnCycleLastIndex n power)) :=
    election_rational_cycle_ENTIRE_add_unique _ _
  rw [election_rational_cycle_ENTIRE_observation_actual_get _
    (election_ring_uniform_ENTIRE_complete_cyclic_WORD_SOURCE_table_unique_ordered n power productBound bodyBound).1,
    election_rational_cycle_ENTIRE_observation_actual_get _ traceUnique] at same
  exact same

theorem election_ring_power_ENTIRE_actual_uniform_SOURCE_TRANSFER_POWER_TRACE_FULL_normalized_original_R_getter
    {U : Type} (vertices : FiniteListing U) (source : LabelIso U U) (n : Nat) {degree : Nat} (power : Fin degree)
    (productBound bodyBound : Nat) (productWithinBody : productBound≤bodyBound) (within : vertices.elements.length≤productBound) :
    electionRationalCycleGet (electionRMTRingUniformBodySourcePowerTrace productBound bodyBound
      (electionRMTRingFiniteCommonReturnPeriodMinusOne n power) (electionRMTRingFiniteReturnCycleLastIndex n power))
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices source))=
      mkRat (electionRMTRingFiniteHistogramOriginalSourceOperator vertices source n power bodyBound : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices source)) := by
  rw [←election_ring_power_ENTIRE_complete_uniform_CYCLIC_SOURCE_and_actual_TRANSFER_POWER_TRACE_have_same_ALL_getters]
  exact election_ring_uniform_ENTIRE_complete_cyclic_WORD_SOURCE_table_getter_IS_FULL_normalized_original_R_operator
    vertices source n power productBound bodyBound productWithinBody within

noncomputable def electionRMTRingNumericUniformSourcePowerTraceCount (profile : NumericCycleProfile) (n : Nat) (power : Fin (n+2)) : Nat :=
  (electionRationalCycleGet (electionRMTRingUniformBodySourcePowerTrace (numericCycleProfileVertexListing profile).elements.length
    (n+2+(numericCycleProfileVertexListing profile).elements.length) (electionRMTRingFiniteCommonReturnPeriodMinusOne n power)
      (electionRMTRingFiniteReturnCycleLastIndex n power)) (unrestrictedCycleProfileWord profile)*
      (electionSourceCycleCentralizer (unrestrictedCycleProfileWord profile) : Rat)).floor.toNat

theorem election_ring_power_ENTIRE_original_R_numeric_SOURCE_operator_IS_actual_uniform_TRANSFER_POWER_TRACE_native_count
    (profile : NumericCycleProfile) (n : Nat) (power : Fin (n+2)) :
    electionRMTRingNumericHistogramOriginalSourceOperator profile n power=electionRMTRingNumericUniformSourcePowerTraceCount profile n power := by
  rw [election_ring_uniform_ENTIRE_original_R_numeric_operator_IS_uniform_cyclic_SOURCE_TABLE_native_count]
  unfold electionRMTRingNumericUniformCyclicSourceTableCount electionRMTRingNumericUniformSourcePowerTraceCount
  rw [election_ring_power_ENTIRE_complete_uniform_CYCLIC_SOURCE_and_actual_TRANSFER_POWER_TRACE_have_same_ALL_getters]

/-- ALL-order SAME original fixed-R degree count now joins the ACTUAL uniform
source TRANSFER POWER TRACE and native integer extraction, with exact boundary
PHASE/FALLING, private inventory and one factor per true return-orbit vertex. -/
theorem election_ring_power_ENTIRE_original_FIXED_R_GRAPH_degree_count_IS_boundary_PHASE_FALLING_actual_uniform_SOURCE_TRANSFER_POWER_TRACE_sum
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n) :
    (n+2)*finiteCardinality ⟨electionRMTOriginalFixedMarkedRDegreeListing vertices permutation (n+2)⟩=
      ((finListing (n+2)).elements.map (fun power=>electionRMTNumericBoundaryPhaseFallingFactor vertices permutation n (power,false)*
        electionRMTRingNumericUniformSourcePowerTraceCount (electionRMTRemainingInventoryNumericProfile vertices permutation n (power,false)) n power)).sum := by
  refine (election_ring_source_matrix_ENTIRE_original_FIXED_R_GRAPH_degree_count_IS_boundary_PHASE_FALLING_pure_NUMERIC_SOURCE_matrix_SUM
    vertices permutation n positive).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro power _
  exact congrArg (fun count=>electionRMTNumericBoundaryPhaseFallingFactor vertices permutation n (power,false)*count)
    (election_ring_power_ENTIRE_original_R_numeric_SOURCE_operator_IS_actual_uniform_TRANSFER_POWER_TRACE_native_count _ n power)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Exact projection of EVERY real source dual operation to its ordinary
source table. No derivative/rooted interpretation is supplied or inferred. -/
theorem election_ring_power_ENTIRE_actual_SOURCE_DUAL_ops_project_EXACTLY_to_ordinary_CAUCHY_tables
    (bound : Nat) : ElectionAVNetworkDualOpsModels (electionAVNetworkCycleDualOps bound)
      (electionRMTRingBodySourceTableOps bound) (fun dual table=>dual.fst=table) := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · intro a b xs ys same related
    have mapped : xs.map Prod.fst=ys := by
      induction related with
      | nil=>rfl
      | cons head _ ih=>simp only [List.map_cons,head,ih]
    change electionRationalCycleAdd bound (a.fst::xs.map Prod.fst)=electionRationalCycleAdd bound (b::ys)
    rw [same,mapped]
  · intro a b same scalar
    change electionRationalCycleScale bound a.fst scalar=electionRationalCycleScale bound b scalar
    rw [same]
  · intro a b c d first last
    change electionRationalCycleMul bound a.fst b.fst=electionRationalCycleMul bound c d
    rw [first,last]

theorem election_ring_power_ENTIRE_actual_SOURCE_DUAL_INNER_run_projects_EVERY_partial_POWER_AND_trace_output
    (bound : Nat) (transfer : ElectionAVBlockMatrix ElectionAVSourceCycleDual) (period : Nat)
    (initial : ElectionAVSourceCycleDual) (steps : Nat) :
    (∀ i j,((electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps bound) transfer period initial steps).fst i j).fst=
      (electionAVBlockRingInnerRun (electionRMTRingBodySourceTableOps bound) (fun i j=>(transfer i j).fst) period initial.fst steps).fst i j) ∧
    (electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps bound) transfer period initial steps).snd.fst=
      (electionAVBlockRingInnerRun (electionRMTRingBodySourceTableOps bound) (fun i j=>(transfer i j).fst) period initial.fst steps).snd := by
  exact election_AV_ring_matrix_ENTIRE_complete_actual_INNER_loop_models_ALL_partial_powers_and_FULL_trace
    (election_ring_power_ENTIRE_actual_SOURCE_DUAL_ops_project_EXACTLY_to_ordinary_CAUCHY_tables bound) transfer _
    (fun _ _=>rfl) period initial initial.fst rfl steps

theorem election_ring_power_ENTIRE_actual_SOURCE_DUAL_INNER_EVERY_partial_ordinary_POWER_IS_real_CAUCHY_TRANSFER_POWER
    (bound : Nat) (transfer : ElectionAVBlockMatrix ElectionAVSourceCycleDual) (period : Nat)
    (initial : ElectionAVSourceCycleDual) (steps : Nat) (i j : Fin 2) :
    ElectionAVNetworkWordSame ((electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps bound) transfer period initial steps).fst i j).fst
      (electionRMTRingBodySourceMatrixPower bound (fun i j=>(transfer i j).fst) steps i j) := by
  have projected:=(election_ring_power_ENTIRE_actual_SOURCE_DUAL_INNER_run_projects_EVERY_partial_POWER_AND_trace_output bound transfer period initial steps).1 i j
  have power:=election_ring_power_ENTIRE_actual_INNER_RIGHT_multiplication_IS_same_SOURCE_TRANSFER_POWER_ALL_WORDS
    bound (fun i j=>(transfer i j).fst) period initial.fst steps i j
  intro observe
  exact (congrArg (fun table=>electionRationalCycleObservation table observe) projected).trans (power observe)

noncomputable def electionRMTRingBodySourceWeightedPowerTraceAccumulator (bound : Nat)
    (transfer : ElectionAVBlockMatrix ElectionRationalCycleTable) (period : Nat) (initial : ElectionRationalCycleTable) : Nat→ElectionRationalCycleTable
  | 0=>initial
  | k+1=>if 3≤period*(k+1) then electionRationalCycleAdd bound
      [electionRMTRingBodySourceWeightedPowerTraceAccumulator bound transfer period initial k,
       electionRationalCycleScale bound (electionRationalCycleAdd bound
         [electionRMTRingBodySourceMatrixPower bound transfer (k+1) 0 0,electionRMTRingBodySourceMatrixPower bound transfer (k+1) 1 1])
         (mkRat (electionAVBlockPhi period : Int) (period*(k+1)))] else
       electionRMTRingBodySourceWeightedPowerTraceAccumulator bound transfer period initial k

theorem election_ring_power_ENTIRE_actual_INNER_ordinary_OUTPUT_IS_ALL_eligible_weighted_SOURCE_POWER_TRACES
    (bound : Nat) (transfer : ElectionAVBlockMatrix ElectionRationalCycleTable) (period : Nat)
    (initial : ElectionRationalCycleTable) (steps : Nat) :
    ElectionAVNetworkWordSame (electionAVBlockRingInnerRun (electionRMTRingBodySourceTableOps bound) transfer period initial steps).snd
      (electionRMTRingBodySourceWeightedPowerTraceAccumulator bound transfer period initial steps) := by
  induction steps with
  | zero=>intro _;rfl
  | succ steps ih=>
    let actual:=electionAVBlockRingInnerRun (electionRMTRingBodySourceTableOps bound) transfer period initial (steps+1)
    have power:=election_ring_power_ENTIRE_actual_INNER_RIGHT_multiplication_IS_same_SOURCE_TRANSFER_POWER_ALL_WORDS
      bound transfer period initial (steps+1)
    have trace:=election_AV_word_identification_ENTIRE_ADD_preserves_ALL_WORD_observations bound _ _
      (.cons (power 0 0) (.cons (power 1 1) .nil))
    have weighted:=election_AV_word_identification_ENTIRE_SCALE_preserves_ALL_WORD_observations bound _ _ trace
      (mkRat (electionAVBlockPhi period : Int) (period*(steps+1)))
    have out:=election_AV_word_identification_ENTIRE_ADD_preserves_ALL_WORD_observations bound _ _
      (.cons ih (.cons weighted .nil))
    by_cases eligible : 3≤period*(steps+1)
    · intro observe
      have next:=out observe
      rw [election_AV_ring_matrix_ENTIRE_actual_INNER_loop_successor] at next
      simpa only [election_AV_ring_matrix_ENTIRE_actual_INNER_loop_successor,electionAVBlockRingInnerStep,
        electionRMTRingBodySourceWeightedPowerTraceAccumulator,ite_eq_left eligible,electionRMTRingBodySourceTableOps] using next
    · intro observe
      simpa only [election_AV_ring_matrix_ENTIRE_actual_INNER_loop_successor,electionAVBlockRingInnerStep,
        electionRMTRingBodySourceWeightedPowerTraceAccumulator,ite_eq_right eligible] using ih observe

/-- ENTIRE actual SOURCE dual inner ordinary output, at EVERY partial loop,
retains multiply FIRST, degree>=3, literal phi/(period*length), all source
cutoffs and arbitrary initial/pointed data. The original graph interpretation
of the rooted/derivative caller and rotation phi regrouping remain separate. -/
theorem election_ring_power_ENTIRE_actual_SOURCE_DUAL_INNER_ordinary_OUTPUT_IS_complete_literal_weighted_SOURCE_POWER_TRACE_accumulation
    (bound : Nat) (transfer : ElectionAVBlockMatrix ElectionAVSourceCycleDual) (period : Nat)
    (initial : ElectionAVSourceCycleDual) (steps : Nat) :
    ElectionAVNetworkWordSame (electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps bound) transfer period initial steps).snd.fst
      (electionRMTRingBodySourceWeightedPowerTraceAccumulator bound (fun i j=>(transfer i j).fst) period initial.fst steps) := by
  have projected:=(election_ring_power_ENTIRE_actual_SOURCE_DUAL_INNER_run_projects_EVERY_partial_POWER_AND_trace_output bound transfer period initial steps).2
  have output:=election_ring_power_ENTIRE_actual_INNER_ordinary_OUTPUT_IS_ALL_eligible_weighted_SOURCE_POWER_TRACES
    bound (fun i j=>(transfer i j).fst) period initial.fst steps
  intro observe
  exact (congrArg (fun table=>electionRationalCycleObservation table observe) projected).trans (output observe)

/-- The ACTUAL dual transfer function instantiated with the proved genuine
unpointed original BODY Adams tables. Pointed tables remain arbitrary; this
ordinary-count bridge does not identify the rooted/derivative caller. -/
noncomputable def electionRMTRingGenuineBodyActualDualTransfer (productBound bodyBound periodMinusOne : Nat)
    (emptyPointed occupiedPointed : ElectionRationalCycleTable) : ElectionAVBlockMatrix ElectionAVSourceCycleDual :=
  electionAVBlockRingTransfer (electionAVNetworkCycleDualOps productBound)
    (electionRationalCycleAdams productBound (electionRMTRingOriginalForwardBodyCharacterSource electionRMTRingForwardCLetter bodyBound) (periodMinusOne+1),emptyPointed)
    (electionRationalCycleAdd productBound
      [electionRationalCycleAdams productBound (electionRMTRingOriginalForwardBodyCharacterSource electionRMTRingForwardRALetter bodyBound) (periodMinusOne+1),
       electionRationalCycleAdams productBound (electionRMTRingOriginalForwardBodyCharacterSource electionRMTRingForwardELetter bodyBound) (periodMinusOne+1)],occupiedPointed)

noncomputable def electionRMTRingGenuineBodyActualInnerOrdinaryTrace (productBound bodyBound periodMinusOne cycleLast : Nat)
    (emptyPointed occupiedPointed : ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  let run:=electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps productBound)
    (electionRMTRingGenuineBodyActualDualTransfer productBound bodyBound periodMinusOne emptyPointed occupiedPointed)
    (periodMinusOne+1) ([],[]) (cycleLast+1)
  (electionAVSourceCycleDualAdd productBound (run.fst 0 0) [run.fst 1 1]).fst

theorem election_ring_power_ENTIRE_genuine_BODY_actual_DUAL_INNER_ordinary_TRACE_IS_same_complete_SOURCE_POWER_TRACE
    (productBound bodyBound periodMinusOne cycleLast : Nat) (emptyPointed occupiedPointed : ElectionRationalCycleTable) :
    ElectionAVNetworkWordSame (electionRMTRingGenuineBodyActualInnerOrdinaryTrace productBound bodyBound periodMinusOne cycleLast emptyPointed occupiedPointed)
      (electionRMTRingUniformBodySourcePowerTrace productBound bodyBound periodMinusOne cycleLast) := by
  let dual:=electionRMTRingGenuineBodyActualDualTransfer productBound bodyBound periodMinusOne emptyPointed occupiedPointed
  let scalar:=electionRMTRingUniformBodySourceTransfer productBound bodyBound periodMinusOne
  have projected : (fun i j=>(dual i j).fst)=scalar := by
    funext i j
    exact election_AV_ring_matrix_ENTIRE_actual_TRANSFER_models_EVERY_cell_BOTH_columns
      (election_ring_power_ENTIRE_actual_SOURCE_DUAL_ops_project_EXACTLY_to_ordinary_CAUCHY_tables productBound)
      _ _ _ _ rfl rfl i j
  have cell (i j : Fin 2) : ElectionAVNetworkWordSame
      ((electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps productBound) dual (periodMinusOne+1) ([],[]) (cycleLast+1)).fst i j).fst
      (electionRMTRingBodySourceMatrixPower productBound scalar (cycleLast+1) i j) := by
    have same:=election_ring_power_ENTIRE_actual_SOURCE_DUAL_INNER_EVERY_partial_ordinary_POWER_IS_real_CAUCHY_TRANSFER_POWER
      productBound dual (periodMinusOne+1) ([],[]) (cycleLast+1) i j
    rw [projected] at same
    exact same
  exact election_AV_word_identification_ENTIRE_ADD_preserves_ALL_WORD_observations productBound _ _
    (.cons (cell 0 0) (.cons (cell 1 1) .nil))

theorem election_ring_power_ENTIRE_genuine_BODY_actual_DUAL_INNER_ordinary_TRACE_getter_IS_FULL_normalized_original_R_GRAPH_operator
    {U : Type} (vertices : FiniteListing U) (source : LabelIso U U) (n : Nat) {degree : Nat} (power : Fin degree)
    (productBound bodyBound : Nat) (productWithinBody : productBound≤bodyBound) (within : vertices.elements.length≤productBound)
    (emptyPointed occupiedPointed : ElectionRationalCycleTable) :
    electionRationalCycleGet (electionRMTRingGenuineBodyActualInnerOrdinaryTrace productBound bodyBound
      (electionRMTRingFiniteCommonReturnPeriodMinusOne n power) (electionRMTRingFiniteReturnCycleLastIndex n power) emptyPointed occupiedPointed)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices source))=
      mkRat (electionRMTRingFiniteHistogramOriginalSourceOperator vertices source n power bodyBound : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices source)) := by
  let key:=unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices source)
  have same:=election_ring_power_ENTIRE_genuine_BODY_actual_DUAL_INNER_ordinary_TRACE_IS_same_complete_SOURCE_POWER_TRACE
    productBound bodyBound (electionRMTRingFiniteCommonReturnPeriodMinusOne n power) (electionRMTRingFiniteReturnCycleLastIndex n power)
    emptyPointed occupiedPointed (fun candidate=>if candidate=key then 1 else 0)
  have actualUnique : electionRationalCycleUnique (electionRMTRingGenuineBodyActualInnerOrdinaryTrace productBound bodyBound
      (electionRMTRingFiniteCommonReturnPeriodMinusOne n power) (electionRMTRingFiniteReturnCycleLastIndex n power) emptyPointed occupiedPointed) :=
    election_rational_cycle_ENTIRE_add_unique _ _
  have powerUnique : electionRationalCycleUnique (electionRMTRingUniformBodySourcePowerTrace productBound bodyBound
      (electionRMTRingFiniteCommonReturnPeriodMinusOne n power) (electionRMTRingFiniteReturnCycleLastIndex n power)) :=
    election_rational_cycle_ENTIRE_add_unique _ _
  rw [election_rational_cycle_ENTIRE_observation_actual_get _ actualUnique,
    election_rational_cycle_ENTIRE_observation_actual_get _ powerUnique] at same
  exact same.trans (election_ring_power_ENTIRE_actual_uniform_SOURCE_TRANSFER_POWER_TRACE_FULL_normalized_original_R_getter
    vertices source n power productBound bodyBound productWithinBody within)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_phi_ENTIRE_nested_actual_permutation_POWER_IS_product_power
    {V : Type} (permutation : LabelIso V V) (step turns : Nat) (v : V) :
    ((permutation.power step).power turns).forward v=(permutation.power (step*turns)).forward v := by
  induction turns with
  | zero=>rfl
  | succ turns ih=>
    have total : step*(turns+1)=step+step*turns := by rw [Nat.mul_succ,Nat.add_comm]
    rw [label_power_succ_apply,ih,total,label_power_add_apply]

theorem election_ring_phi_ENTIRE_return_DIVISIBILITY_IS_degree_div_GCD
    (degree step turns : Nat) (positive : 0<degree) :
    degree∣step*turns ↔ degree/Nat.gcd degree step∣turns := by
  let g:=Nat.gcd degree step
  have gPositive : 0<g:=Nat.gcd_pos_of_pos_left step positive
  have factor : g*(degree/g)=degree := (Nat.mul_comm _ _).trans (Nat.div_mul_cancel (Nat.gcd_dvd_left degree step))
  constructor
  · intro returned
    have lifted : degree∣g*turns:=Nat.dvd_gcd_mul_iff_dvd_mul.mpr returned
    have actual : g*(degree/g)∣g*turns := by rw [factor];exact lifted
    exact Nat.dvd_of_mul_dvd_mul_left gPositive actual
  · intro reduced
    have actual : g*(degree/g)∣g*turns:=Nat.mul_dvd_mul_left g reduced
    rw [factor] at actual
    exact Nat.dvd_gcd_mul_iff_dvd_mul.mp actual

theorem election_ring_phi_ENTIRE_actual_cyclic_rotation_RETURNS_IFF_exact_arithmetic_period_divides
    (degree : Nat) (positive : 0<degree) (step turns : Nat) (v : Fin degree) :
    (((cyclicPermutation degree positive).power step).power turns).forward v=v ↔
      degree/Nat.gcd degree step∣turns := by
  rw [election_ring_phi_ENTIRE_nested_actual_permutation_POWER_IS_product_power,cyclic_power_fixed_iff]
  exact (Iff.intro Nat.dvd_of_mod_eq_zero Nat.mod_eq_zero_of_dvd).trans
    (election_ring_phi_ENTIRE_return_DIVISIBILITY_IS_degree_div_GCD degree step turns positive)

theorem election_ring_phi_ENTIRE_actual_cyclic_rotation_HAS_exact_degree_div_GCD_period
    (degree : Nat) (positive : 0<degree) (step : Nat) (v : Fin degree) :
    ExactPermutationPeriod ((cyclicPermutation degree positive).power step) v (degree/Nat.gcd degree step) := by
  have periodPositive:=Nat.div_gcd_pos_of_pos_left step positive
  refine ⟨periodPositive,?_,?_⟩
  · exact (election_ring_phi_ENTIRE_actual_cyclic_rotation_RETURNS_IFF_exact_arithmetic_period_divides degree positive step _ v).mpr (Nat.dvd_refl _)
  · intro turns turnsPositive earlier returned
    have divides:=(election_ring_phi_ENTIRE_actual_cyclic_rotation_RETURNS_IFF_exact_arithmetic_period_divides degree positive step turns v).mp returned
    have lower:=Nat.le_of_dvd turnsPositive divides
    omega

theorem election_ring_phi_ENTIRE_actual_finite_rotation_EVERY_true_return_period_IS_degree_div_GCD
    (degree : Nat) (positive : 0<degree) (step : Nat)
    (orbit : PermutationOrbit ((cyclicPermutation degree positive).power step)) :
    finiteOrbitPeriod (finListing degree) ((cyclicPermutation degree positive).power step) orbit=degree/Nat.gcd degree step := by
  let slots:=(cyclicPermutation degree positive).power step
  let v:=permutationOrbitRepresentative slots orbit
  have original:=finite_orbit_period_exact (finListing degree) slots orbit
  have exactPeriod:=election_ring_phi_ENTIRE_actual_cyclic_rotation_HAS_exact_degree_div_GCD_period degree positive step v
  exact Nat.dvd_antisymm
    (exact_period_divides_any_return slots v _ _ original exactPeriod.2.1)
    (exact_period_divides_any_return slots v _ _ exactPeriod original.2.1)

theorem election_ring_phi_ENTIRE_actual_inverse_rotation_phase_HAS_same_GCD
    {degree : Nat} (power : Fin degree) :
    Nat.gcd degree (electionRMTPhysicalPhaseNeg power).val=Nat.gcd degree power.val := by
  change Nat.gcd degree ((degree-power.val)%degree)=_
  exact (Nat.gcd_comm _ _).trans ((Nat.gcd_rec degree (degree-power.val)).symm.trans
    (Nat.gcd_self_sub_right (Nat.le_of_lt power.isLt)))

theorem election_ring_phi_ENTIRE_original_rotation_EVERY_true_SLOT_period_IS_degree_div_GCD
    (n : Nat) (power : Fin (n+2)) (orbit : PermutationOrbit (electionRMTRingFiniteSlotAction n power)) :
    finiteOrbitPeriod (finListing (n+2)) (electionRMTRingFiniteSlotAction n power) orbit=(n+2)/Nat.gcd (n+2) power.val := by
  have period:=election_ring_phi_ENTIRE_actual_finite_rotation_EVERY_true_return_period_IS_degree_div_GCD
    (n+2) (by omega) (electionRMTPhysicalPhaseNeg power).val orbit
  rw [election_ring_phi_ENTIRE_actual_inverse_rotation_phase_HAS_same_GCD] at period
  exact period

theorem election_ring_phi_ENTIRE_original_rotation_common_positive_period_IS_degree_div_GCD
    (n : Nat) (power : Fin (n+2)) :
    electionRMTRingFiniteCommonReturnPeriodMinusOne n power+1=(n+2)/Nat.gcd (n+2) power.val := by
  have period:=election_ring_phi_ENTIRE_original_rotation_EVERY_true_SLOT_period_IS_degree_div_GCD n power
    (permutationOrbitOf (electionRMTRingFiniteSlotAction n power) ⟨0,by omega⟩)
  exact (election_ring_uniform_ENTIRE_EVERY_literal_rotation_return_period_IS_common_positive_period n power _).symm.trans period

theorem election_ring_phi_ENTIRE_original_rotation_quotient_cycle_length_IS_actual_GCD
    (n : Nat) (power : Fin (n+2)) :
    electionRMTRingFiniteReturnCycleLastIndex n power+1=Nat.gcd (n+2) power.val := by
  have degree:=election_ring_uniform_ENTIRE_original_degree_IS_quotient_cycle_length_TIMES_common_return_period n power
  have positive:=Nat.div_gcd_pos_of_pos_left power.val (show 0<n+2 by omega)
  rw [election_ring_phi_ENTIRE_original_rotation_common_positive_period_IS_degree_div_GCD] at degree
  have factor : Nat.gcd (n+2) power.val*((n+2)/Nat.gcd (n+2) power.val)=n+2 :=
    (Nat.mul_comm _ _).trans (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _))
  exact Nat.eq_of_mul_eq_mul_right positive (degree.symm.trans factor.symm)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

abbrev ElectionRMTRingPrimitivePhaseResidue (period : Nat) := {u : Fin period // Nat.gcd period u.val=1}

noncomputable def electionRMTRingPrimitivePhaseResidueListing (period : Nat) : FiniteListing (ElectionRMTRingPrimitivePhaseResidue period) :=
  subtypeListing (finListing period) (fun u=>Nat.gcd period u.val=1)

theorem election_ring_phi_ENTIRE_actual_SOURCE_PHI_IS_complete_primitive_residue_count
    (period : Nat) (positive : 0<period) :
    (electionRMTRingPrimitivePhaseResidueListing period).elements.length=electionAVBlockPhi period := by
  let indices:=finListing period
  let cycle:=cyclicPermutation period positive
  have covariance (u : Fin period) : Nat.gcd period (cycle.forward u).val=Nat.gcd (u.val+1) period := by
    rw [cyclic_permutation_value]
    exact (Nat.gcd_comm _ _).trans ((Nat.gcd_rec period (u.val+1)).symm.trans (Nat.gcd_comm _ _))
  have reindex:=weighted_sum_relabel indices indices cycle
    (fun u=>if Nat.gcd (u.val+1) period=1 then 1 else 0)
    (fun u=>if Nat.gcd period u.val=1 then 1 else 0) (by
      intro u
      by_cases primitive : Nat.gcd (u.val+1) period=1
      · have same:=(covariance u).trans primitive
        simp only [ite_eq_left primitive,ite_eq_left same]
      · have different : Nat.gcd period (cycle.forward u).val≠1 := fun same=>primitive ((covariance u).symm.trans same)
        simp only [ite_eq_right primitive,ite_eq_right different])
  have selected:=weighted_subtype_sum indices (fun u=>Nat.gcd period u.val=1) (fun _=>1)
  rw [sum_map_constant,Nat.mul_one] at selected
  have rangeMap (bound : Nat) (term : Nat→Nat) : (List.range bound).map term=(List.finRange bound).map (fun i=>term i.val) := by
    induction bound with
    | zero=>rfl
    | succ bound ih=>
      rw [List.range_succ,List.finRange_succ_last]
      simp only [List.map_append,List.map_map,Function.comp_def,Fin.val_castSucc,Fin.val_last,List.map_cons,List.map_nil,ih]
  exact selected.trans (reindex.symm.trans (congrArg List.sum (rangeMap period
    (fun index=>if Nat.gcd (index+1) period=1 then 1 else 0))).symm)

theorem election_ring_phi_ENTIRE_actual_phase_order_IS_period_IFF_GCD_IS_degree_div_period
    (degree period step : Nat) (degreePositive : 0<degree) (periodPositive : 0<period) (divides : period∣degree) :
    degree/Nat.gcd degree step=period ↔ Nat.gcd degree step=degree/period := by
  let g:=Nat.gcd degree step
  have actualFactor : g*(degree/g)=degree := (Nat.mul_comm _ _).trans (Nat.div_mul_cancel (Nat.gcd_dvd_left degree step))
  have desiredFactor : degree/period*period=degree := Nat.div_mul_cancel divides
  constructor
  · intro order
    have same : g*period=degree/period*period := (congrArg (fun q=>g*q) order.symm).trans (actualFactor.trans desiredFactor.symm)
    exact Nat.eq_of_mul_eq_mul_right periodPositive same
  · intro same
    have quotientPositive:=Nat.pos_of_dvd_of_pos divides degreePositive
    have gPositive : 0<degree/period:=Nat.div_pos (Nat.le_of_dvd degreePositive divides) periodPositive
    have factor : degree=(degree/period)*period:=desiredFactor.symm
    calc
      degree/Nat.gcd degree step=degree/(degree/period):=congrArg (fun k=>degree/k) same
      _=((degree/period)*period)/(degree/period):=congrArg (fun k=>k/(degree/period)) factor
      _=period:=Nat.mul_div_cancel_left period gPositive

noncomputable def electionRMTRingActualOrderPrimitiveResidueLabels (degree period : Nat)
    (degreePositive : 0<degree) (periodPositive : 0<period) (divides : period∣degree) :
    LabelIso {power : Fin degree // degree/Nat.gcd degree power.val=period} (ElectionRMTRingPrimitivePhaseResidue period) := by
  let g:=degree/period
  have gPositive : 0<g:=Nat.div_pos (Nat.le_of_dvd degreePositive divides) periodPositive
  have factor : g*period=degree:=Nat.div_mul_cancel divides
  have actualGcd (power : {power : Fin degree // degree/Nat.gcd degree power.val=period}) : Nat.gcd degree power.val.val=g :=
    (election_ring_phi_ENTIRE_actual_phase_order_IS_period_IFF_GCD_IS_degree_div_period degree period power.val.val degreePositive periodPositive divides).mp power.property
  have gcdDivides (power : {power : Fin degree // degree/Nat.gcd degree power.val=period}) : g∣power.val.val :=
    (actualGcd power) ▸Nat.gcd_dvd_right degree power.val.val
  refine {
    forward power:=⟨⟨power.val.val/g,(Nat.div_lt_iff_lt_mul gPositive).mpr (by
      have bound:=power.val.isLt
      rw [Nat.mul_comm period g,factor]
      exact bound)⟩,?_⟩
    backward u:=⟨⟨g*u.val.val,by
      have bound:=Nat.mul_lt_mul_of_pos_left u.val.isLt gPositive
      rw [factor] at bound
      exact bound⟩,?_⟩
    left_inverse:=?_
    right_inverse:=?_ }
  · have normalized:=Nat.gcd_div (show g∣degree from ⟨period,factor.symm⟩) (gcdDivides power)
    have quotient : degree/g=period := by rw [←factor,Nat.mul_div_cancel_left _ gPositive]
    rw [quotient,actualGcd,Nat.div_self gPositive] at normalized
    exact normalized
  · apply (election_ring_phi_ENTIRE_actual_phase_order_IS_period_IFF_GCD_IS_degree_div_period degree period (g*u.val.val) degreePositive periodPositive divides).mpr
    change Nat.gcd degree (g*u.val.val)=g
    calc
      Nat.gcd degree (g*u.val.val)=Nat.gcd (g*period) (g*u.val.val):=congrArg (fun d=>Nat.gcd d (g*u.val.val)) factor.symm
      _=g*Nat.gcd period u.val.val:=Nat.gcd_mul_left _ _ _
      _=g:=by rw [u.property,Nat.mul_one]
  · intro power
    apply Subtype.ext
    apply Fin.ext
    exact (Nat.mul_comm _ _).trans (Nat.div_mul_cancel (gcdDivides power))
  · intro u
    apply Subtype.ext
    apply Fin.ext
    exact Nat.mul_div_cancel_left u.val.val gPositive

theorem election_ring_phi_ENTIRE_ALL_actual_rotation_phases_of_exact_order_have_SOURCE_PHI_count
    (degree period : Nat) (degreePositive : 0<degree) (periodPositive : 0<period) (divides : period∣degree) :
    (subtypeListing (finListing degree) (fun power=>degree/Nat.gcd degree power.val=period)).elements.length=electionAVBlockPhi period := by
  let maps:=electionRMTRingActualOrderPrimitiveResidueLabels degree period degreePositive periodPositive divides
  exact (bijection_listing_length _ (electionRMTRingPrimitivePhaseResidueListing period)
    maps.forward maps.backward maps.left_inverse maps.right_inverse).trans
      (election_ring_phi_ENTIRE_actual_SOURCE_PHI_IS_complete_primitive_residue_count period periodPositive)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

def electionRMTRingRotationOrder (degree : Nat) (power : Fin degree) : Nat := degree/Nat.gcd degree power.val

theorem election_ring_phi_ENTIRE_EVERY_actual_rotation_order_positive_bounded_divides_degree
    (degree : Nat) (positive : 0<degree) (power : Fin degree) :
    0<electionRMTRingRotationOrder degree power ∧ electionRMTRingRotationOrder degree power≤degree ∧
      electionRMTRingRotationOrder degree power∣degree := by
  exact ⟨Nat.div_gcd_pos_of_pos_left power.val positive,Nat.div_le_self _ _,
    ⟨Nat.gcd degree power.val,(Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm⟩⟩

def electionRMTRingRotationOrderIndex (degree : Nat) (positive : 0<degree) (power : Fin degree) : Fin degree :=
  ⟨electionRMTRingRotationOrder degree power-1,by
    have bounds:=election_ring_phi_ENTIRE_EVERY_actual_rotation_order_positive_bounded_divides_degree degree positive power
    omega⟩

theorem election_ring_phi_ENTIRE_complete_actual_rotation_order_fibre_count_including_impossible_periods
    (degree period : Nat) (degreePositive : 0<degree) (periodPositive : 0<period) :
    (subtypeListing (finListing degree) (fun power=>electionRMTRingRotationOrder degree power=period)).elements.length=
      if period∣degree then electionAVBlockPhi period else 0 := by
  by_cases divides : period∣degree
  · rw [ite_eq_left divides]
    exact election_ring_phi_ENTIRE_ALL_actual_rotation_phases_of_exact_order_have_SOURCE_PHI_count degree period degreePositive periodPositive divides
  · rw [ite_eq_right divides]
    cases (subtypeListing (finListing degree) (fun power=>electionRMTRingRotationOrder degree power=period)).elements with
    | nil=>rfl
    | cons power rest=>
      have actual:=(election_ring_phi_ENTIRE_EVERY_actual_rotation_order_positive_bounded_divides_degree degree degreePositive power.val).2.2
      rw [power.property] at actual
      exact False.elim (divides actual)

theorem election_ring_phi_ENTIRE_ALL_actual_rotation_PHASE_weight_sum_IS_complete_SOURCE_PHI_divisor_sum
    (degree : Nat) (positive : 0<degree) (weight : Nat→Nat) :
    ((finListing degree).elements.map (fun power=>weight (electionRMTRingRotationOrder degree power))).sum=
      ((finListing degree).elements.map (fun index=>if index.val+1∣degree then electionAVBlockPhi (index.val+1)*weight (index.val+1) else 0)).sum := by
  let indices:=finListing degree
  let tag:=electionRMTRingRotationOrderIndex degree positive
  let fibres:=fun index=>subtypeListing indices (fun power=>tag power=index)
  let labels : LabelIso (Fin degree) (Sigma (fun index : Fin degree=>{power : Fin degree // tag power=index})) := {
    forward power:=⟨tag power,⟨power,rfl⟩⟩
    backward part:=part.snd.val
    left_inverse _:=rfl
    right_inverse:=by rintro ⟨index,⟨power,same⟩⟩;cases same;rfl }
  have count (index : Fin degree) : (fibres index).elements.length=
      if index.val+1∣degree then electionAVBlockPhi (index.val+1) else 0 := by
    let target:=subtypeListing indices (fun power=>electionRMTRingRotationOrder degree power=index.val+1)
    have property (power : Fin degree) : tag power=index ↔ electionRMTRingRotationOrder degree power=index.val+1 := by
      have bounds:=election_ring_phi_ENTIRE_EVERY_actual_rotation_order_positive_bounded_divides_degree degree positive power
      constructor
      · intro same
        have values:=congrArg Fin.val same
        change electionRMTRingRotationOrder degree power-1=index.val at values
        omega
      · intro same
        apply Fin.ext
        change electionRMTRingRotationOrder degree power-1=index.val
        omega
    let maps : LabelIso {power : Fin degree // tag power=index} {power : Fin degree // electionRMTRingRotationOrder degree power=index.val+1} := {
      forward power:=⟨power.val,(property power.val).mp power.property⟩
      backward power:=⟨power.val,(property power.val).mpr power.property⟩
      left_inverse _:=rfl
      right_inverse _:=rfl }
    exact (bijection_listing_length (fibres index) target maps.forward maps.backward maps.left_inverse maps.right_inverse).trans
      (election_ring_phi_ENTIRE_complete_actual_rotation_order_fibre_count_including_impossible_periods degree (index.val+1) positive (Nat.zero_lt_succ _))
  have transported:=weighted_sum_relabel indices (sigmaListing indices fibres) labels
    (fun power=>weight (electionRMTRingRotationOrder degree power)) (fun part=>weight (part.fst.val+1)) (by
      intro power
      have bounds:=election_ring_phi_ENTIRE_EVERY_actual_rotation_order_positive_bounded_divides_degree degree positive power
      change weight (electionRMTRingRotationOrder degree power)=weight (electionRMTRingRotationOrder degree power-1+1)
      exact congrArg weight (by omega))
  refine transported.trans ((weighted_sigma_sum indices fibres (fun part=>weight (part.fst.val+1))).trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro index _
  change ((fibres index).elements.map (fun _=>weight (index.val+1))).sum=_
  rw [sum_map_constant,count]
  split
  · rfl
  · exact Nat.zero_mul _

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_phi_ENTIRE_actual_boundary_rotation_IS_same_original_SLOT_action
    (n : Nat) (power : Fin (n+2)) :
    electionRMTBoundaryCompensatedIndexLabels n (power,false)=electionRMTRingFiniteSlotAction n power := rfl

theorem election_ring_phi_ENTIRE_actual_rotation_GCD_IS_degree_div_exact_order
    (degree : Nat) (positive : 0<degree) (power : Fin degree) :
    Nat.gcd degree power.val=degree/electionRMTRingRotationOrder degree power := by
  have order:=election_ring_phi_ENTIRE_EVERY_actual_rotation_order_positive_bounded_divides_degree degree positive power
  exact (election_ring_phi_ENTIRE_actual_phase_order_IS_period_IFF_GCD_IS_degree_div_period degree _ power.val positive order.1 order.2.2).mp rfl

theorem election_ring_phi_ENTIRE_actual_rotation_true_ORBIT_roster_length_IS_GCD
    (n : Nat) (power : Fin (n+2)) :
    (permutationOrbitListing (finListing (n+2)) (electionRMTRingFiniteSlotAction n power)).elements.length=Nat.gcd (n+2) power.val := by
  have count:=bijection_listing_length (finListing (electionRMTRingFiniteReturnCycleLastIndex n power+1))
    (permutationOrbitListing (finListing (n+2)) (electionRMTRingFiniteSlotAction n power))
    (electionRMTRingFiniteReturnCycleLabels n power).forward (electionRMTRingFiniteReturnCycleLabels n power).backward
    (electionRMTRingFiniteReturnCycleLabels n power).left_inverse (electionRMTRingFiniteReturnCycleLabels n power).right_inverse
  rw [fin_listing_length] at count
  exact count.symm.trans (election_ring_phi_ENTIRE_original_rotation_quotient_cycle_length_IS_actual_GCD n power)

theorem election_ring_phi_ENTIRE_actual_boundary_rotation_inventory_IS_exact_order_quotient_multiplicity
    (n : Nat) (power : Fin (n+2)) (length : Nat) :
    PermutationOrbitInventory (finListing (n+2)) (electionRMTBoundaryCompensatedIndexLabels n (power,false)) length=
      if length=electionRMTRingRotationOrder (n+2) power then Nat.gcd (n+2) power.val else 0 := by
  rw [election_ring_phi_ENTIRE_actual_boundary_rotation_IS_same_original_SLOT_action]
  unfold PermutationOrbitInventory
  have terms : ((permutationOrbitListing (finListing (n+2)) (electionRMTRingFiniteSlotAction n power)).elements.map
      (fun orbit=>if PermutationOrbitLength (finListing (n+2)) (electionRMTRingFiniteSlotAction n power) orbit=length then 1 else 0)).sum=
      ((permutationOrbitListing (finListing (n+2)) (electionRMTRingFiniteSlotAction n power)).elements.map
        (fun _=>if electionRMTRingRotationOrder (n+2) power=length then 1 else 0)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro orbit _
    have period:=(finite_orbit_length_eq_period (finListing (n+2)) (electionRMTRingFiniteSlotAction n power) orbit).trans
      (election_ring_phi_ENTIRE_original_rotation_EVERY_true_SLOT_period_IS_degree_div_GCD n power orbit)
    rw [period]
    simp only [electionRMTRingRotationOrder]
    split <;> simp_all
  rw [terms,sum_map_constant,election_ring_phi_ENTIRE_actual_rotation_true_ORBIT_roster_length_IS_GCD]
  by_cases same : length=electionRMTRingRotationOrder (n+2) power
  · rw [ite_eq_left same,ite_eq_left same.symm,Nat.mul_one]
  · rw [ite_eq_right same,ite_eq_right (Ne.symm same),Nat.mul_zero]

theorem election_ring_phi_ENTIRE_actual_boundary_rotation_PHASE_product_IS_exact_order_power_quotient
    (n : Nat) (power : Fin (n+2)) :
    ((permutationOrbitListing (finListing (n+2)) (electionRMTBoundaryCompensatedIndexLabels n (power,false))).elements.map
      (finiteOrbitPeriod (finListing (n+2)) (electionRMTBoundaryCompensatedIndexLabels n (power,false)))).prod=
      (electionRMTRingRotationOrder (n+2) power)^(Nat.gcd (n+2) power.val) := by
  rw [election_ring_phi_ENTIRE_actual_boundary_rotation_IS_same_original_SLOT_action]
  have terms : ((permutationOrbitListing (finListing (n+2)) (electionRMTRingFiniteSlotAction n power)).elements.map
      (finiteOrbitPeriod (finListing (n+2)) (electionRMTRingFiniteSlotAction n power))).prod=
      ((permutationOrbitListing (finListing (n+2)) (electionRMTRingFiniteSlotAction n power)).elements.map
        (fun _=>electionRMTRingRotationOrder (n+2) power)).prod := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro orbit _
    exact election_ring_phi_ENTIRE_original_rotation_EVERY_true_SLOT_period_IS_degree_div_GCD n power orbit
  rw [terms,list_product_constant_nat,election_ring_phi_ENTIRE_actual_rotation_true_ORBIT_roster_length_IS_GCD]

theorem election_ring_phi_ENTIRE_original_boundary_PHASE_FALLING_IS_exact_order_only_factor
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (power : Fin (n+2)) :
    electionRMTNumericBoundaryPhaseFallingFactor vertices permutation n (power,false)=
      electionSPFallingPhysicalChoices (PermutationOrbitInventory vertices permutation (electionRMTRingRotationOrder (n+2) power))
        ((n+2)/electionRMTRingRotationOrder (n+2) power)*
      (electionRMTRingRotationOrder (n+2) power)^((n+2)/electionRMTRingRotationOrder (n+2) power) := by
  let period:=electionRMTRingRotationOrder (n+2) power
  let quotient:=Nat.gcd (n+2) power.val
  have bounds:=election_ring_phi_ENTIRE_EVERY_actual_rotation_order_positive_bounded_divides_degree (n+2) (by omega) power
  let selected : Fin (n+3):=⟨period,by omega⟩
  have rows : (((finListing (n+3)).elements.map (fun k=>electionSPFallingPhysicalChoices (PermutationOrbitInventory vertices permutation k.val)
      (PermutationOrbitInventory (finListing (n+2)) (electionRMTBoundaryCompensatedIndexLabels n (power,false)) k.val))).prod)=
      (((finListing (n+3)).elements.map (fun k=>if k=selected then electionSPFallingPhysicalChoices
        (PermutationOrbitInventory vertices permutation period) quotient else 1)).prod) := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro k _
    rw [election_ring_phi_ENTIRE_actual_boundary_rotation_inventory_IS_exact_order_quotient_multiplicity]
    change electionSPFallingPhysicalChoices (PermutationOrbitInventory vertices permutation k.val)
      (if k.val=period then quotient else 0)=(if k=selected then electionSPFallingPhysicalChoices
        (PermutationOrbitInventory vertices permutation period) quotient else 1)
    by_cases same : k=selected
    · subst k;simp only [selected,ite_true]
    · have different : k.val≠period := fun equal=>same (Fin.ext equal)
      simp only [ite_eq_right same,ite_eq_right different,electionSPFallingPhysicalChoices]
  unfold electionRMTNumericBoundaryPhaseFallingFactor
  rw [rows,product_map_single (finListing (n+3)).nodup selected ((finListing (n+3)).complete selected),
    election_ring_phi_ENTIRE_actual_boundary_rotation_PHASE_product_IS_exact_order_power_quotient,
    election_ring_phi_ENTIRE_actual_rotation_GCD_IS_degree_div_exact_order (n+2) (by omega) power]
  dsimp only [period,quotient]
  rw [election_ring_phi_ENTIRE_actual_rotation_GCD_IS_degree_div_exact_order (n+2) (by omega) power]

noncomputable def electionRMTRingOrderRemainingInventoryNumericProfile {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (degree period : Nat) : NumericCycleProfile where
  bound:=vertices.elements.length
  multiplicity length:=PermutationOrbitInventory vertices permutation length-(if length=period then degree/period else 0)
  zero:=by rw [permutation_orbit_inventory_zero];exact Nat.zero_sub _
  outside length above:=by
    have zero : PermutationOrbitInventory vertices permutation length=0 := (actualPermutationNumericProfile vertices permutation).outside length above
    rw [zero];exact Nat.zero_sub _

theorem election_ring_phi_ENTIRE_original_remaining_PRIVATE_inventory_IS_exact_order_only_profile
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (power : Fin (n+2)) :
    electionRMTRemainingInventoryNumericProfile vertices permutation n (power,false)=
      electionRMTRingOrderRemainingInventoryNumericProfile vertices permutation (n+2) (electionRMTRingRotationOrder (n+2) power) := by
  unfold electionRMTRemainingInventoryNumericProfile electionRMTRingOrderRemainingInventoryNumericProfile
  congr 1
  funext length
  rw [election_ring_phi_ENTIRE_actual_boundary_rotation_inventory_IS_exact_order_quotient_multiplicity,
    election_ring_phi_ENTIRE_actual_rotation_GCD_IS_degree_div_exact_order (n+2) (by omega) power]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_phi_ENTIRE_original_rotation_SOURCE_period_parameter_IS_exact_order_minus_one
    (n : Nat) (power : Fin (n+2)) :
    electionRMTRingFiniteCommonReturnPeriodMinusOne n power=electionRMTRingRotationOrder (n+2) power-1 := by
  have same:=election_ring_phi_ENTIRE_original_rotation_common_positive_period_IS_degree_div_GCD n power
  change electionRMTRingFiniteCommonReturnPeriodMinusOne n power+1=electionRMTRingRotationOrder (n+2) power at same
  omega

theorem election_ring_phi_ENTIRE_original_rotation_SOURCE_power_length_parameter_IS_exact_quotient_minus_one
    (n : Nat) (power : Fin (n+2)) :
    electionRMTRingFiniteReturnCycleLastIndex n power=(n+2)/electionRMTRingRotationOrder (n+2) power-1 := by
  have same:=(election_ring_phi_ENTIRE_original_rotation_quotient_cycle_length_IS_actual_GCD n power).trans
    (election_ring_phi_ENTIRE_actual_rotation_GCD_IS_degree_div_exact_order (n+2) (by omega) power)
  omega

noncomputable def electionRMTRingNumericOrderSourcePowerTraceCount (profile : NumericCycleProfile) (degree period : Nat) : Nat :=
  (electionRationalCycleGet (electionRMTRingUniformBodySourcePowerTrace (numericCycleProfileVertexListing profile).elements.length
    (degree+(numericCycleProfileVertexListing profile).elements.length) (period-1) (degree/period-1)) (unrestrictedCycleProfileWord profile)*
      (electionSourceCycleCentralizer (unrestrictedCycleProfileWord profile) : Rat)).floor.toNat

theorem election_ring_phi_ENTIRE_original_rotation_SOURCE_native_count_depends_ONLY_on_exact_order
    (profile : NumericCycleProfile) (n : Nat) (power : Fin (n+2)) :
    electionRMTRingNumericUniformSourcePowerTraceCount profile n power=
      electionRMTRingNumericOrderSourcePowerTraceCount profile (n+2) (electionRMTRingRotationOrder (n+2) power) := by
  unfold electionRMTRingNumericUniformSourcePowerTraceCount electionRMTRingNumericOrderSourcePowerTraceCount
  rw [election_ring_phi_ENTIRE_original_rotation_SOURCE_period_parameter_IS_exact_order_minus_one,
    election_ring_phi_ENTIRE_original_rotation_SOURCE_power_length_parameter_IS_exact_quotient_minus_one]

noncomputable def electionRMTRingOriginalOrderGraphSourceTerm {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (degree period : Nat) : Nat :=
  electionSPFallingPhysicalChoices (PermutationOrbitInventory vertices permutation period) (degree/period)*
    period^(degree/period)*electionRMTRingNumericOrderSourcePowerTraceCount
      (electionRMTRingOrderRemainingInventoryNumericProfile vertices permutation degree period) degree period

theorem election_ring_phi_ENTIRE_SAME_original_GRAPH_boundary_PRIVATE_and_SOURCE_phase_summand_depends_ONLY_on_actual_order
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (power : Fin (n+2)) :
    electionRMTNumericBoundaryPhaseFallingFactor vertices permutation n (power,false)*
      electionRMTRingNumericUniformSourcePowerTraceCount (electionRMTRemainingInventoryNumericProfile vertices permutation n (power,false)) n power=
      electionRMTRingOriginalOrderGraphSourceTerm vertices permutation (n+2) (electionRMTRingRotationOrder (n+2) power) := by
  rw [election_ring_phi_ENTIRE_original_boundary_PHASE_FALLING_IS_exact_order_only_factor,
    election_ring_phi_ENTIRE_original_remaining_PRIVATE_inventory_IS_exact_order_only_profile,
    election_ring_phi_ENTIRE_original_rotation_SOURCE_native_count_depends_ONLY_on_exact_order]
  rfl

/-- ALL-order SAME original fixed-R GRAPH count, regrouped by the DERIVED
actual rotation orders. Source Phi is PROVED to count the actual phase fibre;
all original boundary choices/private inventories/Cauchy trace counts survive. -/
theorem election_ring_phi_ENTIRE_original_FIXED_R_GRAPH_degree_count_IS_complete_actual_PHI_divisor_SOURCE_POWER_TRACE_sum
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n) :
    (n+2)*finiteCardinality ⟨electionRMTOriginalFixedMarkedRDegreeListing vertices permutation (n+2)⟩=
      ((finListing (n+2)).elements.map (fun index=>if index.val+1∣n+2 then electionAVBlockPhi (index.val+1)*
        electionRMTRingOriginalOrderGraphSourceTerm vertices permutation (n+2) (index.val+1) else 0)).sum := by
  refine (election_ring_power_ENTIRE_original_FIXED_R_GRAPH_degree_count_IS_boundary_PHASE_FALLING_actual_uniform_SOURCE_TRANSFER_POWER_TRACE_sum
    vertices permutation n positive).trans ?_
  have same : ((finListing (n+2)).elements.map (fun power=>electionRMTNumericBoundaryPhaseFallingFactor vertices permutation n (power,false)*
      electionRMTRingNumericUniformSourcePowerTraceCount (electionRMTRemainingInventoryNumericProfile vertices permutation n (power,false)) n power)).sum=
      ((finListing (n+2)).elements.map (fun power=>electionRMTRingOriginalOrderGraphSourceTerm vertices permutation (n+2)
        (electionRMTRingRotationOrder (n+2) power))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro power _
    exact election_ring_phi_ENTIRE_SAME_original_GRAPH_boundary_PRIVATE_and_SOURCE_phase_summand_depends_ONLY_on_actual_order vertices permutation n power
  exact same.trans (election_ring_phi_ENTIRE_ALL_actual_rotation_PHASE_weight_sum_IS_complete_SOURCE_PHI_divisor_sum (n+2) (by omega)
    (electionRMTRingOriginalOrderGraphSourceTerm vertices permutation (n+2)))

/-- FULL normalized original graph coefficient has the literal source weight
phi(period)/(period*quotientLength), DERIVED from the entire rotation fibre and
exact rational cancellation. No Nat division/floor of the graph sum is used. -/
theorem election_ring_phi_ENTIRE_original_FIXED_R_GRAPH_FULL_normalized_degree_coefficient_HAS_actual_PHI_over_period_times_quotient_SOURCE_power_trace_sum
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n) :
    mkRat (finiteCardinality ⟨electionRMTOriginalFixedMarkedRDegreeListing vertices permutation (n+2)⟩ : Int)
      (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation))=
      ((finListing (n+2)).elements.map (fun index=>if index.val+1∣n+2 then
        mkRat (electionAVBlockPhi (index.val+1) : Int) ((index.val+1)*((n+2)/(index.val+1)))*
          mkRat (electionRMTRingOriginalOrderGraphSourceTerm vertices permutation (n+2) (index.val+1) : Int)
            (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) else 0)).sum := by
  let degree:=n+2
  let z:=numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)
  let rows:=(finListing degree).elements
  let term:=fun (index : Fin degree)=>if index.val+1∣degree then electionAVBlockPhi (index.val+1)*
    electionRMTRingOriginalOrderGraphSourceTerm vertices permutation degree (index.val+1) else 0
  have degreePositive : 0<degree:=by omega
  have zPositive : 0<z:=numeric_cycle_centralizer_factor_positive _
  have original:=election_ring_phi_ENTIRE_original_FIXED_R_GRAPH_degree_count_IS_complete_actual_PHI_divisor_SOURCE_POWER_TRACE_sum vertices permutation n positive
  symm
  have common : (rows.map (fun index=>if index.val+1∣degree then
        mkRat (electionAVBlockPhi (index.val+1) : Int) ((index.val+1)*(degree/(index.val+1)))*
          mkRat (electionRMTRingOriginalOrderGraphSourceTerm vertices permutation degree (index.val+1) : Int) z else 0)).sum=
      (rows.map (fun index=>mkRat (term index : Int) (degree*z))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro index _
    by_cases divides : index.val+1∣degree
    · have factor : (index.val+1)*(degree/(index.val+1))=degree := (Nat.mul_comm _ _).trans (Nat.div_mul_cancel divides)
      simp only [ite_eq_left divides,term,Rat.mkRat_mul_mkRat,factor,Int.natCast_mul]
    · simp only [ite_eq_right divides,term,Int.natCast_zero,Rat.zero_mkRat]
  refine common.trans ?_
  rw [←sum_mk_rat_common_den _ _ _ (Nat.ne_of_gt (Nat.mul_pos degreePositive zPositive)),sum_map_nat_cast]
  change mkRat ((rows.map term).sum : Int) (degree*z)=_
  rw [←original,Int.natCast_mul]
  exact Rat.mkRat_mul_left (Nat.ne_of_gt degreePositive)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_boundary_X_ENTIRE_ordered_FALLING_times_remainder_factorial
    (available selected : Nat) (enough : selected≤available) :
    electionSPFallingPhysicalChoices available selected*Factorial (available-selected)=Factorial available := by
  induction selected generalizing available with
  | zero=>simp only [electionSPFallingPhysicalChoices,Nat.sub_zero,Nat.one_mul]
  | succ selected ih=>
    cases available with
    | zero=>omega
    | succ available=>
      have tail:=ih available (by omega)
      have before : available+1-1=available:=by omega
      have remaining : available+1-(selected+1)=available-selected:=by omega
      rw [electionSPFallingPhysicalChoices,before,remaining,Nat.mul_assoc,tail]
      rfl

theorem election_ring_boundary_X_ENTIRE_ordered_FALLING_IS_binomial_times_selected_factorial
    (available selected : Nat) (enough : selected≤available) :
    electionSPFallingPhysicalChoices available selected=Binomial available selected*Factorial selected := by
  apply Nat.eq_of_mul_eq_mul_right (factorial_positive (available-selected))
  exact (election_ring_boundary_X_ENTIRE_ordered_FALLING_times_remainder_factorial available selected enough).trans
    (binomial_factorial_identity available selected enough).symm

theorem election_ring_boundary_X_ENTIRE_impossible_ordered_BOUNDARY_choices_are_ZERO
    (available selected : Nat) (impossible : available<selected) : electionSPFallingPhysicalChoices available selected=0 := by
  induction available generalizing selected with
  | zero=>cases selected with
    | zero=>omega
    | succ _=>simp only [electionSPFallingPhysicalChoices,Nat.zero_mul]
  | succ available ih=>cases selected with
    | zero=>omega
    | succ selected=>
      change (available+1)*electionSPFallingPhysicalChoices available selected=0
      rw [ih selected (by omega),Nat.mul_zero]

def electionRMTRingBoundaryCycleSelection (profile : NumericCycleProfile) (period quotient : Nat)
    (enough : quotient≤profile.multiplicity period) : NumericCycleSelectionVector profile :=
  fun length=>⟨if length.val=period then quotient else 0,by
    by_cases same : length.val=period
    · rw [ite_eq_left same,same];omega
    · rw [ite_eq_right same];omega⟩

def electionRMTRingBoundaryCycleRemainderProfile (profile : NumericCycleProfile) (period quotient : Nat) : NumericCycleProfile where
  bound:=profile.bound
  multiplicity length:=profile.multiplicity length-(if length=period then quotient else 0)
  zero:=by rw [profile.zero];exact Nat.zero_sub _
  outside length above:=by rw [profile.outside length above];exact Nat.zero_sub _

theorem election_ring_boundary_X_ENTIRE_nonempty_feasible_boundary_period_IS_inside_original_profile
    (profile : NumericCycleProfile) (period quotient : Nat) (positive : 0<quotient)
    (enough : quotient≤profile.multiplicity period) : period≤profile.bound := by
  apply Nat.le_of_not_gt
  intro outside
  have zero:=profile.outside period outside
  omega

theorem election_ring_boundary_X_ENTIRE_actual_selected_boundary_profile_HAS_exact_single_period_inventory
    (profile : NumericCycleProfile) (period quotient : Nat) (positive : 0<quotient)
    (enough : quotient≤profile.multiplicity period) (length : Nat) :
    (numericCycleSelectedProfile profile (electionRMTRingBoundaryCycleSelection profile period quotient enough)).multiplicity length=
      if length=period then quotient else 0 := by
  have periodInside:=election_ring_boundary_X_ENTIRE_nonempty_feasible_boundary_period_IS_inside_original_profile profile period quotient positive enough
  change numericCycleSelectionMultiplicity profile (electionRMTRingBoundaryCycleSelection profile period quotient enough) length=_
  by_cases inside : length≤profile.bound
  · unfold numericCycleSelectionMultiplicity
    rw [dite_eq_left inside]
    rfl
  · have above : profile.bound<length:=by omega
    have different : length≠period:=by omega
    rw [numeric_cycle_selection_multiplicity_outside _ _ _ above,ite_eq_right different]

theorem election_ring_boundary_X_ENTIRE_actual_complement_profile_IS_original_minus_exact_boundary_inventory
    (profile : NumericCycleProfile) (period quotient : Nat) (positive : 0<quotient)
    (enough : quotient≤profile.multiplicity period) :
    numericCycleRemainderProfile profile (electionRMTRingBoundaryCycleSelection profile period quotient enough)=
      electionRMTRingBoundaryCycleRemainderProfile profile period quotient := by
  unfold numericCycleRemainderProfile electionRMTRingBoundaryCycleRemainderProfile
  congr 1
  funext length
  rw [←election_ring_boundary_X_ENTIRE_actual_selected_boundary_profile_HAS_exact_single_period_inventory profile period quotient positive enough length]
  rfl

theorem election_ring_boundary_X_ENTIRE_actual_selected_boundary_WORD_IS_complete_period_monomial
    (profile : NumericCycleProfile) (period quotient : Nat) (positive : 0<quotient)
    (enough : quotient≤profile.multiplicity period) :
    unrestrictedCycleProfileWord (numericCycleSelectedProfile profile (electionRMTRingBoundaryCycleSelection profile period quotient enough))=
      List.replicate quotient period := by
  apply election_sorted_words_ENTIRE_count_injective _ _ (ggf_profile_word_ordered _) (List.pairwise_replicate.mpr (Or.inr (Nat.le_refl _)))
  funext length
  rw [unrestricted_profile_word_multiplicity,
    election_ring_boundary_X_ENTIRE_actual_selected_boundary_profile_HAS_exact_single_period_inventory profile period quotient positive enough length]
  by_cases same : length=period
  · subst length;simp only [ite_true,List.count_replicate_self]
  · simp [List.count_replicate,same,Ne.symm same]

theorem election_ring_boundary_X_ENTIRE_actual_selected_boundary_mass_IS_period_times_quotient
    (profile : NumericCycleProfile) (period quotient : Nat) (positive : 0<quotient)
    (enough : quotient≤profile.multiplicity period) :
    numericCycleProfileWeight (numericCycleSelectedProfile profile (electionRMTRingBoundaryCycleSelection profile period quotient enough))=period*quotient := by
  have replicateSum (q : Nat) : (List.replicate q period).sum=period*q := by
    induction q with
    | zero=>rfl
    | succ q ih=>simp only [List.replicate_succ,List.sum_cons,ih,Nat.mul_succ,Nat.add_comm]
  rw [←unrestricted_profile_word_weight,
    election_ring_boundary_X_ENTIRE_actual_selected_boundary_WORD_IS_complete_period_monomial profile period quotient positive enough,replicateSum]

theorem election_ring_boundary_X_ENTIRE_full_original_mass_IS_boundary_PLUS_actual_private_mass
    (profile : NumericCycleProfile) (period quotient : Nat) (positive : 0<quotient)
    (enough : quotient≤profile.multiplicity period) :
    period*quotient+numericCycleProfileWeight (electionRMTRingBoundaryCycleRemainderProfile profile period quotient)=numericCycleProfileWeight profile := by
  have split:=numeric_selection_profile_weight_split profile (electionRMTRingBoundaryCycleSelection profile period quotient enough)
  rw [election_ring_boundary_X_ENTIRE_actual_selected_boundary_mass_IS_period_times_quotient profile period quotient positive enough,
    election_ring_boundary_X_ENTIRE_actual_complement_profile_IS_original_minus_exact_boundary_inventory profile period quotient positive enough] at split
  exact split

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_boundary_X_ENTIRE_one_period_supported_finite_product
    (bound period : Nat) (inside : period≤bound) (weight : Fin (bound+1)→Nat)
    (neutral : ∀ length,length.val≠period→weight length=1) :
    ((finListing (bound+1)).elements.map weight).prod=weight ⟨period,Nat.lt_succ_of_le inside⟩ := by
  let selected : Fin (bound+1):=⟨period,Nat.lt_succ_of_le inside⟩
  have terms : ((finListing (bound+1)).elements.map weight).prod=
      ((finListing (bound+1)).elements.map (fun length=>if length=selected then weight selected else 1)).prod := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro length _
    by_cases same : length=selected
    · subst length;simp only [ite_true]
    · rw [ite_eq_right same,neutral length (fun equal=>same (Fin.ext equal))]
  exact terms.trans (product_map_single (finListing (bound+1)).nodup selected ((finListing (bound+1)).complete selected) _)

theorem election_ring_boundary_X_ENTIRE_actual_single_period_cycle_selection_binomial
    (profile : NumericCycleProfile) (period quotient : Nat) (positive : 0<quotient)
    (enough : quotient≤profile.multiplicity period) :
    electionRMTSupportCycleBinomial profile (electionRMTRingBoundaryCycleSelection profile period quotient enough)=
      Binomial (profile.multiplicity period) quotient := by
  have inside:=election_ring_boundary_X_ENTIRE_nonempty_feasible_boundary_period_IS_inside_original_profile profile period quotient positive enough
  let vector:=electionRMTRingBoundaryCycleSelection profile period quotient enough
  have product:=election_ring_boundary_X_ENTIRE_one_period_supported_finite_product profile.bound period inside
    (fun length=>Binomial (profile.multiplicity length.val) (vector length).val) (by
      intro length different
      change Binomial (profile.multiplicity length.val) (if length.val=period then quotient else 0)=1
      rw [ite_eq_right different,binomial_zero_column])
  refine product.trans ?_
  change Binomial (profile.multiplicity period) (if period=period then quotient else 0)=_
  simp only [ite_true]

theorem election_ring_boundary_X_ENTIRE_actual_selected_cycle_FULL_centralizer
    (profile : NumericCycleProfile) (period quotient : Nat) (positive : 0<quotient)
    (enough : quotient≤profile.multiplicity period) :
    numericCycleCentralizerFactor (numericCycleSelectedProfile profile (electionRMTRingBoundaryCycleSelection profile period quotient enough))=
      Factorial quotient*period^quotient := by
  have inside:=election_ring_boundary_X_ENTIRE_nonempty_feasible_boundary_period_IS_inside_original_profile profile period quotient positive enough
  let selected:=numericCycleSelectedProfile profile (electionRMTRingBoundaryCycleSelection profile period quotient enough)
  have inventory:=election_ring_boundary_X_ENTIRE_actual_selected_boundary_profile_HAS_exact_single_period_inventory profile period quotient positive enough
  have atPeriod : selected.multiplicity period=quotient := by rw [inventory];simp only [ite_true]
  have factorials:=election_ring_boundary_X_ENTIRE_one_period_supported_finite_product profile.bound period inside
    (fun length=>Factorial (selected.multiplicity length.val)) (by intro length different;rw [inventory,ite_eq_right different];rfl)
  have phases:=election_ring_boundary_X_ENTIRE_one_period_supported_finite_product profile.bound period inside
    (fun length=>length.val^(selected.multiplicity length.val)) (by intro length different;rw [inventory,ite_eq_right different,Nat.pow_zero])
  change (((finListing (profile.bound+1)).elements.map (fun length=>Factorial (selected.multiplicity length.val))).prod)*
    (((finListing (profile.bound+1)).elements.map (fun length=>length.val^(selected.multiplicity length.val))).prod)=_
  rw [factorials,phases]
  change Factorial (selected.multiplicity period)*period^(selected.multiplicity period)=_
  rw [atPeriod]

theorem election_ring_boundary_X_ENTIRE_original_FULL_centralizer_IS_boundary_FALLING_PHASE_times_private_centralizer
    (profile : NumericCycleProfile) (period quotient : Nat) (positive : 0<quotient)
    (enough : quotient≤profile.multiplicity period) :
    (electionSPFallingPhysicalChoices (profile.multiplicity period) quotient*period^quotient)*
      numericCycleCentralizerFactor (electionRMTRingBoundaryCycleRemainderProfile profile period quotient)=
      numericCycleCentralizerFactor profile := by
  have full:=election_focus_SET_ENTIRE_cycle_binomial_centralizer_scale profile (electionRMTRingBoundaryCycleSelection profile period quotient enough)
  change (electionRMTSupportCycleBinomial profile (electionRMTRingBoundaryCycleSelection profile period quotient enough)*
      numericCycleCentralizerFactor (numericCycleSelectedProfile profile (electionRMTRingBoundaryCycleSelection profile period quotient enough)))*
      numericCycleCentralizerFactor (numericCycleRemainderProfile profile (electionRMTRingBoundaryCycleSelection profile period quotient enough))=_ at full
  rw [election_ring_boundary_X_ENTIRE_actual_single_period_cycle_selection_binomial profile period quotient positive enough,
    election_ring_boundary_X_ENTIRE_actual_selected_cycle_FULL_centralizer profile period quotient positive enough,
    election_ring_boundary_X_ENTIRE_actual_complement_profile_IS_original_minus_exact_boundary_inventory profile period quotient positive enough,
    ←Nat.mul_assoc (Binomial (profile.multiplicity period) quotient) (Factorial quotient) (period^quotient),
    ←election_ring_boundary_X_ENTIRE_ordered_FALLING_IS_binomial_times_selected_factorial _ _ enough] at full
  exact full

theorem election_ring_boundary_X_ENTIRE_complete_boundary_PRIVATE_rational_normalization_cancels_exactly
    (profile : NumericCycleProfile) (period quotient : Nat) (positive : 0<quotient)
    (enough : quotient≤profile.multiplicity period) (privateMass : Int) :
    mkRat (((electionSPFallingPhysicalChoices (profile.multiplicity period) quotient*period^quotient : Nat) : Int)*privateMass)
      (numericCycleCentralizerFactor profile)=
      mkRat privateMass (numericCycleCentralizerFactor (electionRMTRingBoundaryCycleRemainderProfile profile period quotient)) := by
  have full:=election_ring_boundary_X_ENTIRE_original_FULL_centralizer_IS_boundary_FALLING_PHASE_times_private_centralizer profile period quotient positive enough
  have nonzero : electionSPFallingPhysicalChoices (profile.multiplicity period) quotient*period^quotient≠0 := by
    intro zero
    have impossible : numericCycleCentralizerFactor profile=0 := full.symm.trans (by rw [zero,Nat.zero_mul])
    exact Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive profile) impossible
  rw [←full]
  exact Rat.mkRat_mul_left nonzero

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

def electionRMTRingRawBoundaryMonomial (period quotient : Nat) : ElectionRationalCycleTable := [(List.replicate quotient period,1)]

theorem election_ring_boundary_X_ENTIRE_actual_boundary_monomial_unique_ordered
    (period quotient : Nat) : electionRationalCycleUnique (electionRMTRingRawBoundaryMonomial period quotient) ∧
      ElectionRationalCycleOrdered (electionRMTRingRawBoundaryMonomial period quotient) := by
  constructor
  · simp [electionRationalCycleUnique,electionRMTRingRawBoundaryMonomial]
  · intro entry member
    have same:=List.mem_singleton.mp member
    subst entry
    exact List.pairwise_replicate.mpr (Or.inr (Nat.le_refl _))

theorem election_ring_boundary_X_ENTIRE_monomial_selected_profile_WORD_DERIVES_unique_actual_cycle_vector
    (profile : NumericCycleProfile) (period quotient : Nat) (positive : 0<quotient)
    (enough : quotient≤profile.multiplicity period) (vector : NumericCycleSelectionVector profile)
    (same : List.replicate quotient period=unrestrictedCycleProfileWord (numericCycleSelectedProfile profile vector)) :
    vector=electionRMTRingBoundaryCycleSelection profile period quotient enough := by
  have words:=same.symm.trans (election_ring_boundary_X_ENTIRE_actual_selected_boundary_WORD_IS_complete_period_monomial profile period quotient positive enough).symm
  funext length
  apply Fin.ext
  have counts:=congrArg (fun word=>word.count length.val) words
  rw [unrestricted_profile_word_multiplicity,unrestricted_profile_word_multiplicity] at counts
  exact (numeric_selected_profile_multiplicity_at profile vector length).symm.trans
    (counts.trans (numeric_selected_profile_multiplicity_at profile _ length))

theorem election_ring_boundary_X_ENTIRE_actual_boundary_monomial_getter_selects_exactly_one_complete_cycle_vector
    (profile : NumericCycleProfile) (period quotient : Nat) (positive : 0<quotient)
    (enough : quotient≤profile.multiplicity period) (vector : NumericCycleSelectionVector profile) :
    electionRationalCycleGet (electionRMTRingRawBoundaryMonomial period quotient)
      (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile vector))=
      if vector=electionRMTRingBoundaryCycleSelection profile period quotient enough then 1 else 0 := by
  by_cases same : vector=electionRMTRingBoundaryCycleSelection profile period quotient enough
  · subst vector
    rw [election_ring_boundary_X_ENTIRE_actual_selected_boundary_WORD_IS_complete_period_monomial profile period quotient positive enough]
    simp only [electionRMTRingRawBoundaryMonomial,electionRationalCycleGet,ite_true]
  · have different : List.replicate quotient period≠unrestrictedCycleProfileWord (numericCycleSelectedProfile profile vector) :=
      fun words=>same (election_ring_boundary_X_ENTIRE_monomial_selected_profile_WORD_DERIVES_unique_actual_cycle_vector profile period quotient positive enough vector words)
    simp only [electionRMTRingRawBoundaryMonomial,electionRationalCycleGet,ite_eq_right different,ite_eq_right same]

theorem election_ring_boundary_X_ENTIRE_impossible_boundary_monomial_getter_ZERO_on_EVERY_actual_cycle_vector
    (profile : NumericCycleProfile) (period quotient : Nat) (impossible : profile.multiplicity period<quotient)
    (vector : NumericCycleSelectionVector profile) :
    electionRationalCycleGet (electionRMTRingRawBoundaryMonomial period quotient)
      (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile vector))=0 := by
  have different : List.replicate quotient period≠unrestrictedCycleProfileWord (numericCycleSelectedProfile profile vector) := by
    intro same
    have count:=congrArg (fun word=>word.count period) same
    rw [List.count_replicate_self,unrestricted_profile_word_multiplicity] at count
    have bounded:=numeric_cycle_selection_multiplicity_bound profile vector period
    change (numericCycleSelectedProfile profile vector).multiplicity period≤profile.multiplicity period at bounded
    omega
  simp only [electionRMTRingRawBoundaryMonomial,electionRationalCycleGet,ite_eq_right different]

/-- ENTIRE actual sparse Cauchy coefficient for the physical boundary
monomial. ALL subset vectors occur, with exactly one feasible vector, and
impossible boundaries vanish without any population/decomposition premise. -/
theorem election_ring_boundary_X_ENTIRE_actual_SOURCE_monomial_CAUCHY_getter_IS_exact_boundary_PRIVATE_coefficient
    (bound : Nat) (profile : NumericCycleProfile) (period quotient : Nat) (positive : 0<quotient)
    (table : ElectionRationalCycleTable) (ordered : ElectionRationalCycleOrdered table) (unique : electionRationalCycleUnique table)
    (within : numericCycleProfileWeight profile≤bound) :
    electionRationalCycleGet (electionRationalCycleMul bound (electionRMTRingRawBoundaryMonomial period quotient) table)
      (unrestrictedCycleProfileWord profile)=
      if quotient≤profile.multiplicity period then
        electionRationalCycleGet table (unrestrictedCycleProfileWord (electionRMTRingBoundaryCycleRemainderProfile profile period quotient)) else 0 := by
  have atom:=election_ring_boundary_X_ENTIRE_actual_boundary_monomial_unique_ordered period quotient
  rw [election_rational_cycle_ENTIRE_mul_FULL_cycle_inventory_get bound _ table atom.2 ordered atom.1 unique profile within]
  by_cases enough : quotient≤profile.multiplicity period
  · rw [ite_eq_left enough]
    let selected:=electionRMTRingBoundaryCycleSelection profile period quotient enough
    let vectors:=numericCycleVectorArithmeticListing profile
    have terms : (vectors.elements.map (fun vector=>electionRationalCycleGet (electionRMTRingRawBoundaryMonomial period quotient)
        (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile vector))*
        electionRationalCycleGet table (unrestrictedCycleProfileWord (numericCycleRemainderProfile profile vector)))).sum=
        (vectors.elements.map (fun vector=>if vector=selected then
          electionRationalCycleGet table (unrestrictedCycleProfileWord (numericCycleRemainderProfile profile selected)) else 0)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro vector _
      rw [election_ring_boundary_X_ENTIRE_actual_boundary_monomial_getter_selects_exactly_one_complete_cycle_vector profile period quotient positive enough vector]
      change (if vector=selected then (1 : Rat) else 0)*
        electionRationalCycleGet table (unrestrictedCycleProfileWord (numericCycleRemainderProfile profile vector))=
        (if vector=selected then electionRationalCycleGet table (unrestrictedCycleProfileWord (numericCycleRemainderProfile profile selected)) else 0)
      by_cases same : vector=selected
      · subst vector;simp only [ite_true,Rat.one_mul]
      · simp only [ite_eq_right same,Rat.zero_mul]
    refine terms.trans ((election_sparse_rational_ENTIRE_sum_single vectors.elements vectors.nodup selected (vectors.complete selected) _).trans ?_)
    rw [election_ring_boundary_X_ENTIRE_actual_complement_profile_IS_original_minus_exact_boundary_inventory profile period quotient positive enough]
  · rw [ite_eq_right enough]
    apply election_sparse_rational_ENTIRE_sum_zero
    intro vector _
    rw [election_ring_boundary_X_ENTIRE_impossible_boundary_monomial_getter_ZERO_on_EVERY_actual_cycle_vector profile period quotient (by omega),Rat.zero_mul]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionRMTRingCanonicalActualOrderPhase (n period : Nat) (positive : 0<period) (divides : period∣n+2) :
    {power : Fin (n+2) // electionRMTRingRotationOrder (n+2) power=period} := by
  let unit : ElectionRMTRingPrimitivePhaseResidue period:=⟨finiteResidue period positive 1,by
    change Nat.gcd period (1%period)=1
    exact (Nat.gcd_comm _ _).trans ((Nat.gcd_rec period 1).symm.trans (Nat.gcd_one_right period))⟩
  exact (electionRMTRingActualOrderPrimitiveResidueLabels (n+2) period (by omega) positive divides).backward unit

theorem election_ring_boundary_X_ENTIRE_original_BODY_GRAPH_source_operator_independent_of_containing_cutoffs
    {U : Type} (vertices : FiniteListing U) (source : LabelIso U U) (n : Nat) {degree : Nat} (power : Fin degree)
    (first last : Nat) (firstContains : vertices.elements.length≤first) (lastContains : vertices.elements.length≤last) :
    electionRMTRingFiniteHistogramOriginalSourceOperator vertices source n power first=
      electionRMTRingFiniteHistogramOriginalSourceOperator vertices source n power last :=
  (election_ring_allocation_ENTIRE_original_R_pure_guarded_SOURCE_operator_IS_ALL_actual_WORD_BODY_GRAPH_allocation_count
    vertices source n power first firstContains).trans
    (election_ring_allocation_ENTIRE_original_R_pure_guarded_SOURCE_operator_IS_ALL_actual_WORD_BODY_GRAPH_allocation_count
      vertices source n power last lastContains).symm

theorem election_ring_boundary_X_ENTIRE_numeric_profile_realization_HAS_same_complete_original_WORD
    (profile : NumericCycleProfile) :
    unrestrictedCycleProfileWord (actualPermutationNumericProfile (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile))=
      unrestrictedCycleProfileWord profile := by
  apply election_sorted_words_ENTIRE_count_injective _ _ (ggf_profile_word_ordered _) (ggf_profile_word_ordered _)
  funext length
  rw [unrestricted_profile_word_multiplicity,unrestricted_profile_word_multiplicity]
  exact congrFun (numeric_cycle_profile_permutation_inventory profile) length

/-- Genuine original POWER TRACE getter at EVERY containing source/BODY
cutoff, with exact original native integer count. Actual phase existence is
DERIVED from primitive residues; no source/count model is a premise. -/
theorem election_ring_boundary_X_ENTIRE_genuine_order_SOURCE_POWER_TRACE_getter_IS_exact_normalized_native_GRAPH_count_at_ALL_containing_cutoffs
    (profile : NumericCycleProfile) (n period : Nat) (positive : 0<period) (divides : period∣n+2)
    (productBound bodyBound : Nat) (productWithinBody : productBound≤bodyBound) (within : numericCycleProfileWeight profile≤productBound) :
    electionRationalCycleGet (electionRMTRingUniformBodySourcePowerTrace productBound bodyBound (period-1) ((n+2)/period-1))
      (unrestrictedCycleProfileWord profile)=
      mkRat (electionRMTRingNumericOrderSourcePowerTraceCount profile (n+2) period : Int) (numericCycleCentralizerFactor profile) := by
  let phase:=electionRMTRingCanonicalActualOrderPhase n period positive divides
  let vertices:=numericCycleProfileVertexListing profile
  let source:=numericCycleProfilePermutation profile
  have contains : vertices.elements.length≤productBound := by
    rw [numeric_cycle_profile_vertex_weight]
    exact within
  have native:=(election_ring_power_ENTIRE_original_R_numeric_SOURCE_operator_IS_actual_uniform_TRANSFER_POWER_TRACE_native_count profile n phase.val).trans
    (election_ring_phi_ENTIRE_original_rotation_SOURCE_native_count_depends_ONLY_on_exact_order profile n phase.val)
  rw [phase.property] at native
  change electionRMTRingFiniteHistogramOriginalSourceOperator vertices source n phase.val (n+2+vertices.elements.length)=_ at native
  have result:=election_ring_power_ENTIRE_actual_uniform_SOURCE_TRANSFER_POWER_TRACE_FULL_normalized_original_R_getter
    vertices source n phase.val productBound bodyBound productWithinBody contains
  rw [election_ring_phi_ENTIRE_original_rotation_SOURCE_period_parameter_IS_exact_order_minus_one,
    election_ring_phi_ENTIRE_original_rotation_SOURCE_power_length_parameter_IS_exact_quotient_minus_one,phase.property] at result
  have same:=election_ring_boundary_X_ENTIRE_original_BODY_GRAPH_source_operator_independent_of_containing_cutoffs vertices source n phase.val
    bodyBound (n+2+vertices.elements.length) (Nat.le_trans contains productWithinBody) (by omega)
  rw [same,native,election_ring_boundary_X_ENTIRE_numeric_profile_realization_HAS_same_complete_original_WORD profile,
    numeric_centralizer_factor_profile_invariant _ _ (numeric_cycle_profile_permutation_inventory profile)] at result
  exact result

theorem election_ring_boundary_X_ENTIRE_actual_SOURCE_MATRIX_POWER_every_cell_ordered
    (bound : Nat) (transfer : ElectionAVBlockMatrix ElectionRationalCycleTable) (steps : Nat) (i j : Fin 2) :
    ElectionRationalCycleOrdered (electionRMTRingBodySourceMatrixPower bound transfer steps i j) := by
  cases steps with
  | zero=>by_cases same : i=j
          · simpa only [electionRMTRingBodySourceMatrixPower,electionAVBlockDualMatOne,ite_eq_left same,electionRMTRingBodySourceTableOps] using
              election_rational_cycle_ENTIRE_one_ordered
          · simp only [electionRMTRingBodySourceMatrixPower,electionAVBlockDualMatOne,ite_eq_right same,electionRMTRingBodySourceTableOps]
            intro entry absent;cases absent
  | succ steps=>
    apply election_rational_cycle_ENTIRE_add_ordered
    intro table member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl
    all_goals exact election_rational_cycle_ENTIRE_mul_ordered _ _ _

theorem election_ring_boundary_X_ENTIRE_actual_uniform_SOURCE_POWER_TRACE_unique_ordered
    (productBound bodyBound periodMinusOne cycleLast : Nat) :
    electionRationalCycleUnique (electionRMTRingUniformBodySourcePowerTrace productBound bodyBound periodMinusOne cycleLast) ∧
      ElectionRationalCycleOrdered (electionRMTRingUniformBodySourcePowerTrace productBound bodyBound periodMinusOne cycleLast) := by
  refine ⟨election_rational_cycle_ENTIRE_add_unique _ _,election_rational_cycle_ENTIRE_add_ordered _ _ ?_⟩
  intro table member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl
  all_goals exact election_ring_boundary_X_ENTIRE_actual_SOURCE_MATRIX_POWER_every_cell_ordered _ _ _ _ _

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionRMTRingRawBoundarySourcePowerTrace (productBound bodyBound degree period : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleMul productBound (electionRMTRingRawBoundaryMonomial period (degree/period))
    (electionRMTRingUniformBodySourcePowerTrace productBound bodyBound (period-1) (degree/period-1))

/-- FULL original profile getter of the actual boundary-monomial/Cauchy
source product. Every original ordered boundary choice/phase and actual private
BODY trace is retained; impossible boundary populations contribute exactly zero. -/
theorem election_ring_boundary_X_ENTIRE_actual_raw_boundary_CAUCHY_SOURCE_getter_IS_FULL_normalized_original_GRAPH_order_term
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (n period : Nat)
    (periodPositive : 0<period) (divides : period∣n+2) (productBound bodyBound : Nat)
    (productWithinBody : productBound≤bodyBound) (within : vertices.elements.length≤productBound) :
    electionRationalCycleGet (electionRMTRingRawBoundarySourcePowerTrace productBound bodyBound (n+2) period)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
      mkRat (electionRMTRingOriginalOrderGraphSourceTerm vertices permutation (n+2) period : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) := by
  let profile:=actualPermutationNumericProfile vertices permutation
  let quotient:=(n+2)/period
  have positive : 0<quotient:=Nat.div_pos (Nat.le_of_dvd (show 0<n+2 by omega) divides) periodPositive
  have profileWithin : numericCycleProfileWeight profile≤productBound := by
    rw [actual_permutation_numeric_profile_weight]
    exact within
  have properties:=election_ring_boundary_X_ENTIRE_actual_uniform_SOURCE_POWER_TRACE_unique_ordered productBound bodyBound (period-1) (quotient-1)
  rw [electionRMTRingRawBoundarySourcePowerTrace,
    election_ring_boundary_X_ENTIRE_actual_SOURCE_monomial_CAUCHY_getter_IS_exact_boundary_PRIVATE_coefficient
      productBound profile period quotient positive _ properties.2 properties.1 profileWithin]
  by_cases enough : quotient≤profile.multiplicity period
  · rw [ite_eq_left enough]
    have privateWithin:=numeric_remainder_profile_weight_le profile (electionRMTRingBoundaryCycleSelection profile period quotient enough)
    rw [election_ring_boundary_X_ENTIRE_actual_complement_profile_IS_original_minus_exact_boundary_inventory profile period quotient positive enough] at privateWithin
    rw [election_ring_boundary_X_ENTIRE_genuine_order_SOURCE_POWER_TRACE_getter_IS_exact_normalized_native_GRAPH_count_at_ALL_containing_cutoffs
      (electionRMTRingBoundaryCycleRemainderProfile profile period quotient) n period periodPositive divides productBound bodyBound productWithinBody
      (Nat.le_trans privateWithin profileWithin)]
    have normalized:=election_ring_boundary_X_ENTIRE_complete_boundary_PRIVATE_rational_normalization_cancels_exactly profile period quotient positive enough
      (electionRMTRingNumericOrderSourcePowerTraceCount (electionRMTRingBoundaryCycleRemainderProfile profile period quotient) (n+2) period : Int)
    have complement : electionRMTRingBoundaryCycleRemainderProfile profile period quotient=
        electionRMTRingOrderRemainingInventoryNumericProfile vertices permutation (n+2) period := rfl
    change mkRat (electionRMTRingNumericOrderSourcePowerTraceCount (electionRMTRingBoundaryCycleRemainderProfile profile period quotient) (n+2) period : Int)
      (numericCycleCentralizerFactor (electionRMTRingBoundaryCycleRemainderProfile profile period quotient))=_
    refine normalized.symm.trans ?_
    unfold electionRMTRingOriginalOrderGraphSourceTerm
    rw [←complement,Int.natCast_mul]
    rfl
  · rw [ite_eq_right enough]
    unfold electionRMTRingOriginalOrderGraphSourceTerm
    rw [election_ring_boundary_X_ENTIRE_impossible_ordered_BOUNDARY_choices_are_ZERO _ quotient (by
      change profile.multiplicity period<quotient
      omega),Nat.zero_mul,Nat.zero_mul,Int.natCast_zero,Rat.zero_mkRat]

theorem election_ring_boundary_X_ENTIRE_original_FIXED_R_GRAPH_FULL_normalized_degree_coefficient_IS_actual_PHI_raw_boundary_CAUCHY_SOURCE_sum
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n)
    (productBound bodyBound : Nat) (productWithinBody : productBound≤bodyBound) (within : vertices.elements.length≤productBound) :
    mkRat (finiteCardinality ⟨electionRMTOriginalFixedMarkedRDegreeListing vertices permutation (n+2)⟩ : Int)
      (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation))=
      ((finListing (n+2)).elements.map (fun index=>if index.val+1∣n+2 then
        mkRat (electionAVBlockPhi (index.val+1) : Int) ((index.val+1)*((n+2)/(index.val+1)))*
          electionRationalCycleGet (electionRMTRingRawBoundarySourcePowerTrace productBound bodyBound (n+2) (index.val+1))
            (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)) else 0)).sum := by
  refine (election_ring_phi_ENTIRE_original_FIXED_R_GRAPH_FULL_normalized_degree_coefficient_HAS_actual_PHI_over_period_times_quotient_SOURCE_power_trace_sum
    vertices permutation n positive).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro index _
  by_cases divides : index.val+1∣n+2
  · rw [ite_eq_left divides,ite_eq_left divides,
      election_ring_boundary_X_ENTIRE_actual_raw_boundary_CAUCHY_SOURCE_getter_IS_FULL_normalized_original_GRAPH_order_term
        vertices permutation n (index.val+1) (Nat.zero_lt_succ _) divides productBound bodyBound productWithinBody within]
  · rw [ite_eq_right divides,ite_eq_right divides]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Actual sparse ADD/SCALE/Cauchy/Adams two-by-two POWER TRACE expression
for one ORIGINAL raw fixed-R degree. Phi and the complete physical boundary
monomial are retained; rooted WHOLE-network substitution is a separate join. -/
noncomputable def electionRMTRingOriginalDegreeRawSourceTable (productBound bodyBound n : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleAdd productBound ((finListing (n+2)).elements.map (fun index=>if index.val+1∣n+2 then
    electionRationalCycleScale productBound (electionRMTRingRawBoundarySourcePowerTrace productBound bodyBound (n+2) (index.val+1))
      (mkRat (electionAVBlockPhi (index.val+1) : Int) ((index.val+1)*((n+2)/(index.val+1)))) else []))

theorem election_ring_boundary_X_ENTIRE_actual_original_degree_raw_SOURCE_table_unique_ordered
    (productBound bodyBound n : Nat) :
    electionRationalCycleUnique (electionRMTRingOriginalDegreeRawSourceTable productBound bodyBound n) ∧
      ElectionRationalCycleOrdered (electionRMTRingOriginalDegreeRawSourceTable productBound bodyBound n) := by
  refine ⟨election_rational_cycle_ENTIRE_add_unique _ _,election_rational_cycle_ENTIRE_add_ordered _ _ ?_⟩
  intro table member
  obtain ⟨index,_,rfl⟩:=List.mem_map.mp member
  split
  · exact election_rational_cycle_ENTIRE_scale_ordered _ _ (election_rational_cycle_ENTIRE_mul_ordered _ _ _) _
  · intro entry absent;cases absent

/-- ALL-order source getter for the SAME complete original fixed-R graph
population at EVERY containing cutoff. Full original centralizer, boundary
choices, actual private inventories and all Phi/POWER/Cauchy joins are proved. -/
theorem election_ring_boundary_X_ENTIRE_actual_original_degree_raw_SOURCE_TABLE_getter_IS_FULL_normalized_original_FIXED_R_GRAPH_count
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n)
    (productBound bodyBound : Nat) (productWithinBody : productBound≤bodyBound) (within : vertices.elements.length≤productBound) :
    electionRationalCycleGet (electionRMTRingOriginalDegreeRawSourceTable productBound bodyBound n)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
      mkRat (finiteCardinality ⟨electionRMTOriginalFixedMarkedRDegreeListing vertices permutation (n+2)⟩ : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) := by
  let key:=unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)
  have keyWithin : key.sum≤productBound := by
    rw [unrestricted_profile_word_weight,actual_permutation_numeric_profile_weight]
    exact within
  have unique (table : ElectionRationalCycleTable) (member : table∈((finListing (n+2)).elements.map (fun index=>if index.val+1∣n+2 then
      electionRationalCycleScale productBound (electionRMTRingRawBoundarySourcePowerTrace productBound bodyBound (n+2) (index.val+1))
        (mkRat (electionAVBlockPhi (index.val+1) : Int) ((index.val+1)*((n+2)/(index.val+1)))) else []))) :
      electionRationalCycleUnique table := by
    obtain ⟨index,_,rfl⟩:=List.mem_map.mp member
    split
    · exact election_rational_cycle_ENTIRE_scale_unique _ _ _ (election_rational_cycle_ENTIRE_mul_unique _ _ _)
    · exact List.nodup_nil
  have original:=election_ring_boundary_X_ENTIRE_original_FIXED_R_GRAPH_FULL_normalized_degree_coefficient_IS_actual_PHI_raw_boundary_CAUCHY_SOURCE_sum
    vertices permutation n positive productBound bodyBound productWithinBody within
  refine Eq.trans ?_ original.symm
  rw [electionRMTRingOriginalDegreeRawSourceTable,election_rational_cycle_ENTIRE_add_get _ _ unique,ite_eq_left keyWithin]
  simp only [List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro index _
  by_cases divides : index.val+1∣n+2
  · have rawUnique : electionRationalCycleUnique (electionRMTRingRawBoundarySourcePowerTrace productBound bodyBound (n+2) (index.val+1)) :=
      election_rational_cycle_ENTIRE_mul_unique _ _ _
    rw [ite_eq_left divides,ite_eq_left divides,
      election_rational_cycle_ENTIRE_scale_get _ _ _ rawUnique,ite_eq_left keyWithin]
  · rw [ite_eq_right divides,ite_eq_right divides]
    rfl

/-- The actual source Counter centralizer and rational native integer
extraction recover the ENTIRE original graph count, at ALL orders and
containing cutoffs. This raw-degree table is not the rooted public caller. -/
theorem election_ring_boundary_X_ENTIRE_actual_original_degree_raw_SOURCE_TABLE_native_INTEGER_IS_ENTIRE_original_FIXED_R_GRAPH_count
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n)
    (productBound bodyBound : Nat) (productWithinBody : productBound≤bodyBound) (within : vertices.elements.length≤productBound) :
    (electionRationalCycleGet (electionRMTRingOriginalDegreeRawSourceTable productBound bodyBound n)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))*
      (electionSourceCycleCentralizer (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)) : Rat)).floor.toNat=
      finiteCardinality ⟨electionRMTOriginalFixedMarkedRDegreeListing vertices permutation (n+2)⟩ := by
  rw [election_ring_boundary_X_ENTIRE_actual_original_degree_raw_SOURCE_TABLE_getter_IS_FULL_normalized_original_FIXED_R_GRAPH_count
    vertices permutation n positive productBound bodyBound productWithinBody within,
    election_source_cycle_centralizer_ENTIRE_numeric_profile,
    election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),
    Rat.floor_intCast,Int.toNat_natCast]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_raw_transfer_ENTIRE_complete_boundary_repeated_period_WORD_is_sorted
    (period quotient : Nat) : sortedMassList (List.replicate quotient period)=List.replicate quotient period := by
  apply election_sorted_words_ENTIRE_count_injective _ _ (sorted_mass_list_ordered _) (List.pairwise_replicate.mpr (Or.inr (Nat.le_refl _)))
  funext length
  exact (sorted_mass_list_permutation _).count_eq length

theorem election_ring_raw_transfer_ENTIRE_actual_boundary_monomial_observation
    (period quotient : Nat) (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionRMTRingRawBoundaryMonomial period quotient) observe=
      observe (List.replicate quotient period) := by
  simp only [electionRMTRingRawBoundaryMonomial,electionRationalCycleObservation,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Rat.one_mul,Rat.add_zero]

/-- ENTIRE actual sparse product of two raw boundary prefixes. All source
mass guards are kept, then proved redundant under the final total-mass guard. -/
theorem election_ring_raw_transfer_ENTIRE_actual_monomial_CAUCHY_prefixes_merge_ALL_WORDS
    (bound period first last : Nat) (table : ElectionRationalCycleTable) :
    ElectionAVNetworkWordSame (electionRationalCycleMul bound (electionRMTRingRawBoundaryMonomial period first)
      (electionRationalCycleMul bound (electionRMTRingRawBoundaryMonomial period last) table))
      (electionRationalCycleMul bound (electionRMTRingRawBoundaryMonomial period (first+last)) table) := by
  intro observe
  simp only [election_rational_cycle_ENTIRE_mul_observation,
    election_ring_raw_transfer_ENTIRE_actual_boundary_monomial_observation]
  change electionRationalCycleObservation table (fun rest=>if (List.replicate last period).sum+rest.sum≤bound then
      if (List.replicate first period).sum+(sortedMassList (List.replicate last period++rest)).sum≤bound then
        observe (sortedMassList (List.replicate first period++sortedMassList (List.replicate last period++rest))) else 0 else 0)=
    electionRationalCycleObservation table (fun rest=>if (List.replicate (first+last) period).sum+rest.sum≤bound then
      observe (sortedMassList (List.replicate (first+last) period++rest)) else 0)
  apply congrArg (electionRationalCycleObservation table)
  funext rest
  rw [sorted_mass_list_total,List.sum_append,←election_sorted_cycle_ENTIRE_concat_assoc,
    List.replicate_append_replicate,election_ring_raw_transfer_ENTIRE_complete_boundary_repeated_period_WORD_is_sorted]
  have mass : (List.replicate (first+last) period).sum=(List.replicate first period).sum+(List.replicate last period).sum := by
    rw [←(List.replicate_append_replicate (n:=first) (m:=last) (a:=period)),List.sum_append]
  rw [mass]
  by_cases fits : (List.replicate first period).sum+(List.replicate last period).sum+rest.sum≤bound
  · have tail : (List.replicate last period).sum+rest.sum≤bound:=by omega
    have total : (List.replicate first period).sum+((List.replicate last period).sum+rest.sum)≤bound:=by omega
    rw [ite_eq_left fits,ite_eq_left tail,ite_eq_left total]
  · have total : ¬(List.replicate first period).sum+((List.replicate last period).sum+rest.sum)≤bound:=by omega
    simp only [ite_eq_right fits,ite_eq_right total,ite_self]

theorem election_ring_raw_transfer_ENTIRE_actual_CAUCHY_middle_factors_exchange_ALL_WORDS
    (bound : Nat) (a b c : ElectionRationalCycleTable) :
    ElectionAVNetworkWordSame (electionRationalCycleMul bound a (electionRationalCycleMul bound b c))
      (electionRationalCycleMul bound b (electionRationalCycleMul bound a c)) := by
  intro observe
  rw [←election_rational_cycle_ENTIRE_mul_assoc_observation,←election_rational_cycle_ENTIRE_mul_assoc_observation]
  exact election_rational_cycle_ENTIRE_mul_left_observation_congr bound _ _ c
    (election_rational_cycle_ENTIRE_mul_comm_observation bound a b) observe

theorem election_ring_raw_transfer_ENTIRE_actual_two_boundary_factored_CAUCHY_cells_merge
    (bound period quotient : Nat) (a b : ElectionRationalCycleTable) :
    ElectionAVNetworkWordSame
      (electionRationalCycleMul bound (electionRationalCycleMul bound (electionRMTRingRawBoundaryMonomial period 1) a)
        (electionRationalCycleMul bound (electionRMTRingRawBoundaryMonomial period quotient) b))
      (electionRationalCycleMul bound (electionRMTRingRawBoundaryMonomial period (quotient+1)) (electionRationalCycleMul bound a b)) := by
  have outer:=election_rational_cycle_ENTIRE_mul_assoc_observation bound (electionRMTRingRawBoundaryMonomial period 1) a
    (electionRationalCycleMul bound (electionRMTRingRawBoundaryMonomial period quotient) b)
  have middle:=election_rational_cycle_ENTIRE_mul_right_observation_congr bound
    (electionRMTRingRawBoundaryMonomial period 1)
    (electionRationalCycleMul bound a (electionRationalCycleMul bound (electionRMTRingRawBoundaryMonomial period quotient) b))
    (electionRationalCycleMul bound (electionRMTRingRawBoundaryMonomial period quotient) (electionRationalCycleMul bound a b))
    (election_ring_raw_transfer_ENTIRE_actual_CAUCHY_middle_factors_exchange_ALL_WORDS bound a (electionRMTRingRawBoundaryMonomial period quotient) b)
  have merged:=election_ring_raw_transfer_ENTIRE_actual_monomial_CAUCHY_prefixes_merge_ALL_WORDS bound period 1 quotient (electionRationalCycleMul bound a b)
  rw [Nat.add_comm 1 quotient] at merged
  intro observe
  exact (outer observe).trans ((middle observe).trans (merged observe))

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionRMTRingBoundaryFactoredLiteralTransfer (bound period : Nat)
    (empty occupied : ElectionRationalCycleTable) : ElectionAVBlockMatrix ElectionRationalCycleTable :=
  electionAVBlockRingTransfer (electionRMTRingBodySourceTableOps bound)
    (electionRationalCycleMul bound (electionRMTRingRawBoundaryMonomial period 1) empty)
    (electionRationalCycleMul bound (electionRMTRingRawBoundaryMonomial period 1) occupied)

theorem election_ring_raw_transfer_ENTIRE_literal_TRANSFER_has_one_actual_boundary_factor_in_EVERY_cell
    (bound period : Nat) (empty occupied : ElectionRationalCycleTable) :
    ∀ i j,ElectionAVNetworkWordSame (electionRMTRingBoundaryFactoredLiteralTransfer bound period empty occupied i j)
      (electionRationalCycleMul bound (electionRMTRingRawBoundaryMonomial period 1)
        (electionAVBlockRingTransfer (electionRMTRingBodySourceTableOps bound) empty occupied i j)) := by
  intro i j
  rcases election_mso_series_ENTIRE_two_pole_cases i with rfl|rfl
  · rcases election_mso_series_ENTIRE_two_pole_cases j with rfl|rfl
    · intro _;rfl
    · intro _;rfl
  · rcases election_mso_series_ENTIRE_two_pole_cases j with rfl|rfl
    · intro _;rfl
    · intro observe
      exact (election_ring_power_ENTIRE_actual_SOURCE_CAUCHY_ZERO_RIGHT bound _ observe).symm

/-- EVERY actual matrix-power cell factors its complete physical boundary
monomial. This includes the real identity base and does not assume any graph
character/grammar or a value-wise source multiplication model. -/
theorem election_ring_raw_transfer_ENTIRE_literal_SOURCE_MATRIX_POWER_factors_complete_boundary_monomial_ALL_WORDS
    (bound period : Nat) (raw body : ElectionAVBlockMatrix ElectionRationalCycleTable)
    (factor : ∀ i j,ElectionAVNetworkWordSame (raw i j) (electionRationalCycleMul bound (electionRMTRingRawBoundaryMonomial period 1) (body i j)))
    (quotient : Nat) :
    ∀ i j,ElectionAVNetworkWordSame (electionRMTRingBodySourceMatrixPower bound raw quotient i j)
      (electionRationalCycleMul bound (electionRMTRingRawBoundaryMonomial period quotient)
        (electionRMTRingBodySourceMatrixPower bound body quotient i j)) := by
  induction quotient with
  | zero=>
    intro i j observe
    have unit:=election_rational_cycle_ENTIRE_mul_one_bounded_ordered_observation bound
      (electionRMTRingBodySourceMatrixPower bound body 0 i j)
      (election_ring_power_ENTIRE_actual_SOURCE_MATRIX_POWER_bounded_EVERY_cell bound body 0 i j)
      (election_ring_boundary_X_ENTIRE_actual_SOURCE_MATRIX_POWER_every_cell_ordered bound body 0 i j) observe
    exact ((election_rational_cycle_ENTIRE_mul_comm_observation bound (electionRMTRingRawBoundaryMonomial period 0)
      (electionRMTRingBodySourceMatrixPower bound body 0 i j) observe).trans unit).symm
  | succ quotient ih=>
    intro i j observe
    have cell (k : Fin 2) :
        electionRationalCycleObservation (electionRationalCycleMul bound (raw i k)
          (electionRMTRingBodySourceMatrixPower bound raw quotient k j)) observe=
        electionRationalCycleObservation (electionRationalCycleMul bound (electionRMTRingRawBoundaryMonomial period (quotient+1))
          (electionRationalCycleMul bound (body i k) (electionRMTRingBodySourceMatrixPower bound body quotient k j))) observe := by
      have changed:=election_AV_word_identification_ENTIRE_MUL_preserves_ALL_WORD_observations bound _ _ _ _ (factor i k) (ih k j)
      exact (changed observe).trans
        (election_ring_raw_transfer_ENTIRE_actual_two_boundary_factored_CAUCHY_cells_merge bound period quotient _ _ observe)
    change electionRationalCycleObservation (electionAVBlockDualMatMul (electionRMTRingBodySourceTableOps bound) raw
        (electionRMTRingBodySourceMatrixPower bound raw quotient) i j) observe=
      electionRationalCycleObservation (electionRationalCycleMul bound (electionRMTRingRawBoundaryMonomial period (quotient+1))
        (electionRationalCycleAdd bound
          [electionRationalCycleMul bound (body i 0) (electionRMTRingBodySourceMatrixPower bound body quotient 0 j),
           electionRationalCycleMul bound (body i 1) (electionRMTRingBodySourceMatrixPower bound body quotient 1 j)])) observe
    rw [election_ring_power_ENTIRE_actual_SOURCE_MATRIX_MUL_cell_observation,
      election_ring_power_ENTIRE_actual_SOURCE_CAUCHY_distributes_RIGHT_over_complete_ADD]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
    exact (congrArg (fun value=>value+_) (cell 0)).trans (congrArg (fun value=>_+value) (cell 1))

theorem election_ring_raw_transfer_ENTIRE_literal_SOURCE_POWER_TRACE_factors_complete_boundary_monomial_ALL_WORDS
    (bound period : Nat) (raw body : ElectionAVBlockMatrix ElectionRationalCycleTable)
    (factor : ∀ i j,ElectionAVNetworkWordSame (raw i j) (electionRationalCycleMul bound (electionRMTRingRawBoundaryMonomial period 1) (body i j)))
    (quotient : Nat) :
    ElectionAVNetworkWordSame (electionRationalCycleAdd bound
      [electionRMTRingBodySourceMatrixPower bound raw quotient 0 0,electionRMTRingBodySourceMatrixPower bound raw quotient 1 1])
      (electionRationalCycleMul bound (electionRMTRingRawBoundaryMonomial period quotient) (electionRationalCycleAdd bound
        [electionRMTRingBodySourceMatrixPower bound body quotient 0 0,electionRMTRingBodySourceMatrixPower bound body quotient 1 1])) := by
  have cells:=election_ring_raw_transfer_ENTIRE_literal_SOURCE_MATRIX_POWER_factors_complete_boundary_monomial_ALL_WORDS bound period raw body factor quotient
  have trace:=election_AV_word_identification_ENTIRE_ADD_preserves_ALL_WORD_observations bound _ _
    (.cons (cells 0 0) (.cons (cells 1 1) .nil))
  intro observe
  have right:=election_ring_power_ENTIRE_actual_SOURCE_CAUCHY_distributes_RIGHT_over_complete_ADD bound
    (electionRMTRingRawBoundaryMonomial period quotient)
    [electionRMTRingBodySourceMatrixPower bound body quotient 0 0,electionRMTRingBodySourceMatrixPower bound body quotient 1 1] observe
  have sum:=election_rational_cycle_ENTIRE_add_bounded_observation bound
    [electionRationalCycleMul bound (electionRMTRingRawBoundaryMonomial period quotient) (electionRMTRingBodySourceMatrixPower bound body quotient 0 0),
     electionRationalCycleMul bound (electionRMTRingRawBoundaryMonomial period quotient) (electionRMTRingBodySourceMatrixPower bound body quotient 1 1)] (by
    intro table member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl
    all_goals exact election_rational_cycle_ENTIRE_clean_bounded bound _) observe
  exact (trace observe).trans (sum.trans right.symm)

noncomputable def electionRMTRingRawVertexLiteralSourceTransfer (productBound bodyBound period : Nat) :
    ElectionAVBlockMatrix ElectionRationalCycleTable :=
  let body:=electionRMTRingUniformBodySourceTransfer productBound bodyBound (period-1)
  electionRMTRingBoundaryFactoredLiteralTransfer productBound period (body 0 0) (body 0 1)

noncomputable def electionRMTRingRawVertexLiteralSourcePowerTrace (productBound bodyBound degree period : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleAdd productBound
    [electionRMTRingBodySourceMatrixPower productBound (electionRMTRingRawVertexLiteralSourceTransfer productBound bodyBound period) (degree/period) 0 0,
     electionRMTRingBodySourceMatrixPower productBound (electionRMTRingRawVertexLiteralSourceTransfer productBound bodyBound period) (degree/period) 1 1]

/-- COMPLETE genuine raw SOURCE POWER TRACE with boundary factors INSIDE the
literal transfer, at EVERY original positive period divisor and every WORD. -/
theorem election_ring_raw_transfer_ENTIRE_actual_raw_VERTEX_TRANSFER_POWER_TRACE_IS_complete_original_boundary_CAUCHY_SOURCE
    (productBound bodyBound degree period : Nat) (degreePositive : 0<degree) (periodPositive : 0<period) (divides : period∣degree) :
    ElectionAVNetworkWordSame (electionRMTRingRawVertexLiteralSourcePowerTrace productBound bodyBound degree period)
      (electionRMTRingRawBoundarySourcePowerTrace productBound bodyBound degree period) := by
  let body:=electionRMTRingUniformBodySourceTransfer productBound bodyBound (period-1)
  have quotientPositive : 0<degree/period:=Nat.div_pos (Nat.le_of_dvd degreePositive divides) periodPositive
  have factor : ∀ i j,ElectionAVNetworkWordSame (electionRMTRingRawVertexLiteralSourceTransfer productBound bodyBound period i j)
      (electionRationalCycleMul productBound (electionRMTRingRawBoundaryMonomial period 1) (body i j)) :=
    election_ring_raw_transfer_ENTIRE_literal_TRANSFER_has_one_actual_boundary_factor_in_EVERY_cell productBound period (body 0 0) (body 0 1)
  have trace:=election_ring_raw_transfer_ENTIRE_literal_SOURCE_POWER_TRACE_factors_complete_boundary_monomial_ALL_WORDS
    productBound period _ body factor (degree/period)
  have count : degree/period-1+1=degree/period:=by omega
  simpa only [electionRMTRingRawBoundarySourcePowerTrace,electionRMTRingUniformBodySourcePowerTrace,electionRMTRingRawVertexLiteralSourcePowerTrace,body,count] using trace

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionRMTRingRawVertexActualDualTransfer (productBound bodyBound period : Nat)
    (emptyPointed occupiedPointed : ElectionRationalCycleTable) : ElectionAVBlockMatrix ElectionAVSourceCycleDual :=
  let scalar:=electionRMTRingRawVertexLiteralSourceTransfer productBound bodyBound period
  electionAVBlockRingTransfer (electionAVNetworkCycleDualOps productBound) (scalar 0 0,emptyPointed) (scalar 0 1,occupiedPointed)

noncomputable def electionRMTRingRawVertexActualInnerOrdinaryTrace (productBound bodyBound degree period : Nat)
    (emptyPointed occupiedPointed : ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  let run:=electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps productBound)
    (electionRMTRingRawVertexActualDualTransfer productBound bodyBound period emptyPointed occupiedPointed)
    period ([],[]) (degree/period)
  (electionAVSourceCycleDualAdd productBound (run.fst 0 0) [run.fst 1 1]).fst

/-- The ACTUAL source dual INNER loop, with one genuine raw vertex factor
inside EVERY real transfer position. Every partial power is the protected
RIGHT multiplication, and arbitrary pointed inputs remain unaltered. -/
theorem election_ring_raw_transfer_ENTIRE_actual_RAW_VERTEX_DUAL_INNER_ordinary_TRACE_IS_real_complete_boundary_CAUCHY_SOURCE
    (productBound bodyBound degree period : Nat) (degreePositive : 0<degree) (periodPositive : 0<period) (divides : period∣degree)
    (emptyPointed occupiedPointed : ElectionRationalCycleTable) :
    ElectionAVNetworkWordSame (electionRMTRingRawVertexActualInnerOrdinaryTrace productBound bodyBound degree period emptyPointed occupiedPointed)
      (electionRMTRingRawBoundarySourcePowerTrace productBound bodyBound degree period) := by
  let dual:=electionRMTRingRawVertexActualDualTransfer productBound bodyBound period emptyPointed occupiedPointed
  let scalar:=electionRMTRingRawVertexLiteralSourceTransfer productBound bodyBound period
  have projected : (fun i j=>(dual i j).fst)=scalar := by
    funext i j
    exact election_AV_ring_matrix_ENTIRE_actual_TRANSFER_models_EVERY_cell_BOTH_columns
      (election_ring_power_ENTIRE_actual_SOURCE_DUAL_ops_project_EXACTLY_to_ordinary_CAUCHY_tables productBound)
      _ _ _ _ rfl rfl i j
  have cell (i j : Fin 2) : ElectionAVNetworkWordSame
      ((electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps productBound) dual period ([],[]) (degree/period)).fst i j).fst
      (electionRMTRingBodySourceMatrixPower productBound scalar (degree/period) i j) := by
    have same:=election_ring_power_ENTIRE_actual_SOURCE_DUAL_INNER_EVERY_partial_ordinary_POWER_IS_real_CAUCHY_TRANSFER_POWER
      productBound dual period ([],[]) (degree/period) i j
    rw [projected] at same
    exact same
  have trace:=election_AV_word_identification_ENTIRE_ADD_preserves_ALL_WORD_observations productBound _ _
    (.cons (cell 0 0) (.cons (cell 1 1) .nil))
  have factored:=election_ring_raw_transfer_ENTIRE_actual_raw_VERTEX_TRANSFER_POWER_TRACE_IS_complete_original_boundary_CAUCHY_SOURCE
    productBound bodyBound degree period degreePositive periodPositive divides
  intro observe
  exact (trace observe).trans (factored observe)

theorem election_ring_raw_transfer_ENTIRE_actual_RAW_VERTEX_DUAL_INNER_trace_getters_ARE_same_full_boundary_SOURCE_getters
    (productBound bodyBound degree period : Nat) (degreePositive : 0<degree) (periodPositive : 0<period) (divides : period∣degree)
    (emptyPointed occupiedPointed : ElectionRationalCycleTable) (key : List Nat) :
    electionRationalCycleGet (electionRMTRingRawVertexActualInnerOrdinaryTrace productBound bodyBound degree period emptyPointed occupiedPointed) key=
      electionRationalCycleGet (electionRMTRingRawBoundarySourcePowerTrace productBound bodyBound degree period) key := by
  have same:=election_ring_raw_transfer_ENTIRE_actual_RAW_VERTEX_DUAL_INNER_ordinary_TRACE_IS_real_complete_boundary_CAUCHY_SOURCE
    productBound bodyBound degree period degreePositive periodPositive divides emptyPointed occupiedPointed (fun candidate=>if candidate=key then 1 else 0)
  have actualUnique : electionRationalCycleUnique (electionRMTRingRawVertexActualInnerOrdinaryTrace productBound bodyBound degree period emptyPointed occupiedPointed) :=
    election_rational_cycle_ENTIRE_add_unique _ _
  have boundaryUnique : electionRationalCycleUnique (electionRMTRingRawBoundarySourcePowerTrace productBound bodyBound degree period) :=
    election_rational_cycle_ENTIRE_mul_unique _ _ _
  rw [election_rational_cycle_ENTIRE_observation_actual_get _ actualUnique,
    election_rational_cycle_ENTIRE_observation_actual_get _ boundaryUnique] at same
  exact same

theorem election_ring_raw_transfer_ENTIRE_actual_RAW_VERTEX_SOURCE_DUAL_INNER_getter_IS_FULL_normalized_original_GRAPH_order_count
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (n period : Nat)
    (periodPositive : 0<period) (divides : period∣n+2) (productBound bodyBound : Nat)
    (productWithinBody : productBound≤bodyBound) (within : vertices.elements.length≤productBound)
    (emptyPointed occupiedPointed : ElectionRationalCycleTable) :
    electionRationalCycleGet (electionRMTRingRawVertexActualInnerOrdinaryTrace productBound bodyBound (n+2) period emptyPointed occupiedPointed)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
      mkRat (electionRMTRingOriginalOrderGraphSourceTerm vertices permutation (n+2) period : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) := by
  rw [election_ring_raw_transfer_ENTIRE_actual_RAW_VERTEX_DUAL_INNER_trace_getters_ARE_same_full_boundary_SOURCE_getters
    productBound bodyBound (n+2) period (by omega) periodPositive divides emptyPointed occupiedPointed]
  exact election_ring_boundary_X_ENTIRE_actual_raw_boundary_CAUCHY_SOURCE_getter_IS_FULL_normalized_original_GRAPH_order_term
    vertices permutation n period periodPositive divides productBound bodyBound productWithinBody within

/-- ALL-order SAME original fixed-R graph coefficient is now the actual dual
SOURCE INNER trace with raw vertices inside its REAL literal transfers,
weighted by the DERIVED complete Phi census and physical full normalization. -/
theorem election_ring_raw_transfer_ENTIRE_original_FIXED_R_GRAPH_FULL_normalized_degree_coefficient_IS_actual_RAW_VERTEX_DUAL_INNER_PHI_trace_sum
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n)
    (productBound bodyBound : Nat) (productWithinBody : productBound≤bodyBound) (within : vertices.elements.length≤productBound)
    (emptyPointed occupiedPointed : Nat→ElectionRationalCycleTable) :
    mkRat (finiteCardinality ⟨electionRMTOriginalFixedMarkedRDegreeListing vertices permutation (n+2)⟩ : Int)
      (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation))=
      ((finListing (n+2)).elements.map (fun index=>if index.val+1∣n+2 then
        mkRat (electionAVBlockPhi (index.val+1) : Int) ((index.val+1)*((n+2)/(index.val+1)))*
          electionRationalCycleGet (electionRMTRingRawVertexActualInnerOrdinaryTrace productBound bodyBound (n+2) (index.val+1)
            (emptyPointed (index.val+1)) (occupiedPointed (index.val+1)))
            (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)) else 0)).sum := by
  refine (election_ring_boundary_X_ENTIRE_original_FIXED_R_GRAPH_FULL_normalized_degree_coefficient_IS_actual_PHI_raw_boundary_CAUCHY_SOURCE_sum
    vertices permutation n positive productBound bodyBound productWithinBody within).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro index _
  by_cases divides : index.val+1∣n+2
  · rw [ite_eq_left divides,ite_eq_left divides,
      election_ring_raw_transfer_ENTIRE_actual_RAW_VERTEX_DUAL_INNER_trace_getters_ARE_same_full_boundary_SOURCE_getters productBound bodyBound (n+2) (index.val+1)
        (by omega) (Nat.zero_lt_succ _) divides]
  · rw [ite_eq_right divides,ite_eq_right divides]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionRMTRingRawBoundaryGraphTraceAccumulator (bound bodyBound period : Nat)
    (initial : ElectionRationalCycleTable) : Nat→ElectionRationalCycleTable
  | 0=>initial
  | k+1=>if 3≤period*(k+1) then electionRationalCycleAdd bound
      [electionRMTRingRawBoundaryGraphTraceAccumulator bound bodyBound period initial k,
       electionRationalCycleScale bound (electionRMTRingRawBoundarySourcePowerTrace bound bodyBound (period*(k+1)) period)
         (mkRat (electionAVBlockPhi period : Int) (period*(k+1)))] else
       electionRMTRingRawBoundaryGraphTraceAccumulator bound bodyBound period initial k

theorem election_ring_raw_transfer_ENTIRE_EVERY_positive_actual_RAW_VERTEX_power_TRACE_IS_complete_boundary_SOURCE
    (bound bodyBound period : Nat) (positive : 0<period) (k : Nat) :
    ElectionAVNetworkWordSame (electionRationalCycleAdd bound
      [electionRMTRingBodySourceMatrixPower bound (electionRMTRingRawVertexLiteralSourceTransfer bound bodyBound period) (k+1) 0 0,
       electionRMTRingBodySourceMatrixPower bound (electionRMTRingRawVertexLiteralSourceTransfer bound bodyBound period) (k+1) 1 1])
      (electionRMTRingRawBoundarySourcePowerTrace bound bodyBound (period*(k+1)) period) := by
  have trace:=election_ring_raw_transfer_ENTIRE_actual_raw_VERTEX_TRANSFER_POWER_TRACE_IS_complete_original_boundary_CAUCHY_SOURCE
    bound bodyBound (period*(k+1)) period (Nat.mul_pos positive (Nat.zero_lt_succ _)) positive (Nat.dvd_mul_right _ _)
  simpa only [electionRMTRingRawVertexLiteralSourcePowerTrace,Nat.mul_div_cancel_left _ positive] using trace

theorem election_ring_raw_transfer_ENTIRE_complete_literal_weighted_RAW_VERTEX_POWER_accumulator_IS_complete_original_GRAPH_SOURCE_accumulator
    (bound bodyBound period : Nat) (positive : 0<period) (initial : ElectionRationalCycleTable) (steps : Nat) :
    ElectionAVNetworkWordSame (electionRMTRingBodySourceWeightedPowerTraceAccumulator bound
      (electionRMTRingRawVertexLiteralSourceTransfer bound bodyBound period) period initial steps)
      (electionRMTRingRawBoundaryGraphTraceAccumulator bound bodyBound period initial steps) := by
  induction steps with
  | zero=>intro _;rfl
  | succ steps ih=>
    by_cases eligible : 3≤period*(steps+1)
    · have trace:=election_ring_raw_transfer_ENTIRE_EVERY_positive_actual_RAW_VERTEX_power_TRACE_IS_complete_boundary_SOURCE bound bodyBound period positive steps
      have weighted:=election_AV_word_identification_ENTIRE_SCALE_preserves_ALL_WORD_observations bound _ _ trace
        (mkRat (electionAVBlockPhi period : Int) (period*(steps+1)))
      have out:=election_AV_word_identification_ENTIRE_ADD_preserves_ALL_WORD_observations bound _ _ (.cons ih (.cons weighted .nil))
      simpa only [electionRMTRingBodySourceWeightedPowerTraceAccumulator,electionRMTRingRawBoundaryGraphTraceAccumulator,ite_eq_left eligible] using out
    · simpa only [electionRMTRingBodySourceWeightedPowerTraceAccumulator,electionRMTRingRawBoundaryGraphTraceAccumulator,ite_eq_right eligible] using ih

/-- ENTIRE ACTUAL source dual inner ordinary output, with raw vertex factors
inside literal transfer entries, equals the complete original boundary/body
GRAPH-source trace accumulation at EVERY partial iteration. The source's
multiply FIRST, degree>=3, Phi/(period*length), arbitrary initial and pointed
data are retained. This does not identify the general rooted/derivative caller. -/
theorem election_ring_raw_transfer_ENTIRE_actual_RAW_VERTEX_DUAL_INNER_ordinary_OUTPUT_IS_complete_original_GRAPH_SOURCE_trace_accumulation
    (bound bodyBound period : Nat) (positive : 0<period) (emptyPointed occupiedPointed : ElectionRationalCycleTable)
    (initial : ElectionAVSourceCycleDual) (steps : Nat) :
    ElectionAVNetworkWordSame (electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps bound)
      (electionRMTRingRawVertexActualDualTransfer bound bodyBound period emptyPointed occupiedPointed) period initial steps).snd.fst
      (electionRMTRingRawBoundaryGraphTraceAccumulator bound bodyBound period initial.fst steps) := by
  let dual:=electionRMTRingRawVertexActualDualTransfer bound bodyBound period emptyPointed occupiedPointed
  let scalar:=electionRMTRingRawVertexLiteralSourceTransfer bound bodyBound period
  have projected : (fun i j=>(dual i j).fst)=scalar := by
    funext i j
    exact election_AV_ring_matrix_ENTIRE_actual_TRANSFER_models_EVERY_cell_BOTH_columns
      (election_ring_power_ENTIRE_actual_SOURCE_DUAL_ops_project_EXACTLY_to_ordinary_CAUCHY_tables bound) _ _ _ _ rfl rfl i j
  have output:=election_ring_power_ENTIRE_actual_SOURCE_DUAL_INNER_ordinary_OUTPUT_IS_complete_literal_weighted_SOURCE_POWER_TRACE_accumulation
    bound dual period initial steps
  rw [projected] at output
  have graph:=election_ring_raw_transfer_ENTIRE_complete_literal_weighted_RAW_VERTEX_POWER_accumulator_IS_complete_original_GRAPH_SOURCE_accumulator
    bound bodyBound period positive initial.fst steps
  intro observe
  exact (output observe).trans (graph observe)

theorem election_ring_raw_transfer_ENTIRE_complete_original_GRAPH_trace_accumulator_unique
    (bound bodyBound period : Nat) (initial : ElectionRationalCycleTable) (unique : electionRationalCycleUnique initial) (steps : Nat) :
    electionRationalCycleUnique (electionRMTRingRawBoundaryGraphTraceAccumulator bound bodyBound period initial steps) := by
  induction steps with
  | zero=>exact unique
  | succ steps ih=>
    unfold electionRMTRingRawBoundaryGraphTraceAccumulator
    split
    · exact election_rational_cycle_ENTIRE_add_unique _ _
    · exact ih

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_raw_transfer_ENTIRE_actual_SOURCE_DUAL_INNER_ordinary_output_preserves_dictionary_UNIQUENESS
    (bound : Nat) (transfer : ElectionAVBlockMatrix ElectionAVSourceCycleDual) (period : Nat)
    (initial : ElectionAVSourceCycleDual) (unique : electionRationalCycleUnique initial.fst) (steps : Nat) :
    electionRationalCycleUnique (electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps bound) transfer period initial steps).snd.fst := by
  induction steps with
  | zero=>exact unique
  | succ steps ih=>
    rw [election_AV_ring_matrix_ENTIRE_actual_INNER_loop_successor]
    by_cases eligible : 3≤period*(steps+1)
    · simp only [electionAVBlockRingInnerStep,ite_eq_left eligible]
      exact election_rational_cycle_ENTIRE_add_unique _ _
    · simpa only [electionAVBlockRingInnerStep,ite_eq_right eligible] using ih

/-- Full actual original graph coefficients for EVERY partial source
trace accumulation. Counts remain rational until the COMPLETE period sum;
no floor distribution or partial weighted-population cardinality is assumed. -/
theorem election_ring_raw_transfer_ENTIRE_complete_original_GRAPH_trace_accumulator_getter_IS_ALL_eligible_original_order_count_coefficients
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (bound bodyBound period : Nat)
    (positive : 0<period) (productWithinBody : bound≤bodyBound) (within : vertices.elements.length≤bound)
    (initial : ElectionRationalCycleTable) (unique : electionRationalCycleUnique initial) (steps : Nat) :
    electionRationalCycleGet (electionRMTRingRawBoundaryGraphTraceAccumulator bound bodyBound period initial steps)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
      electionRationalCycleGet initial (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))+
      ((List.range steps).map (fun index=>if 3≤period*(index+1) then
        mkRat (electionAVBlockPhi period : Int) (period*(index+1))*
          mkRat (electionRMTRingOriginalOrderGraphSourceTerm vertices permutation (period*(index+1)) period : Int)
            (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) else 0)).sum := by
  let key:=unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)
  have keyWithin : key.sum≤bound := by
    rw [unrestricted_profile_word_weight,actual_permutation_numeric_profile_weight]
    exact within
  have addGet (a b : ElectionRationalCycleTable) (first : electionRationalCycleUnique a) (last : electionRationalCycleUnique b) :
      electionRationalCycleGet (electionRationalCycleAdd bound [a,b]) key=electionRationalCycleGet a key+electionRationalCycleGet b key := by
    rw [election_rational_cycle_ENTIRE_add_get bound [a,b] (by
      intro table member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl
      · exact first
      · exact last),ite_eq_left keyWithin]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
  have sourceGet (k : Nat) (eligible : 3≤period*(k+1)) :
      electionRationalCycleGet (electionRMTRingRawBoundarySourcePowerTrace bound bodyBound (period*(k+1)) period) key=
      mkRat (electionRMTRingOriginalOrderGraphSourceTerm vertices permutation (period*(k+1)) period : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) := by
    have degree : (period*(k+1)-2)+2=period*(k+1):=by omega
    have divides : period∣(period*(k+1)-2)+2 := by rw [degree];exact Nat.dvd_mul_right _ _
    have counted:=election_ring_boundary_X_ENTIRE_actual_raw_boundary_CAUCHY_SOURCE_getter_IS_FULL_normalized_original_GRAPH_order_term
      vertices permutation (period*(k+1)-2) period positive divides bound bodyBound productWithinBody within
    rw [degree] at counted
    exact counted
  induction steps with
  | zero=>simp only [electionRMTRingRawBoundaryGraphTraceAccumulator,List.range_zero,List.map_nil,List.sum_nil,Rat.add_zero]
  | succ steps ih=>
    by_cases eligible : 3≤period*(steps+1)
    · have rawUnique : electionRationalCycleUnique (electionRMTRingRawBoundarySourcePowerTrace bound bodyBound (period*(steps+1)) period) :=
        election_rational_cycle_ENTIRE_mul_unique _ _ _
      have previousUnique:=election_ring_raw_transfer_ENTIRE_complete_original_GRAPH_trace_accumulator_unique bound bodyBound period initial unique steps
      rw [electionRMTRingRawBoundaryGraphTraceAccumulator,ite_eq_left eligible,
        addGet _ _ previousUnique (election_rational_cycle_ENTIRE_scale_unique _ _ _ rawUnique),
        election_rational_cycle_ENTIRE_scale_get _ _ _ rawUnique,ite_eq_left keyWithin,sourceGet steps eligible,ih]
      simp only [List.range_succ,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        Rat.add_zero,ite_eq_left eligible]
      exact Rat.add_assoc _ _ _
    · simpa only [electionRMTRingRawBoundaryGraphTraceAccumulator,ite_eq_right eligible,List.range_succ,List.map_append,List.sum_append,
        List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero] using ih

/-- ENTIRE REAL source dual INNER ordinary output at EVERY partial loop has
exact original physical boundary/private/Phi count coefficients. The actual
pointed inputs and source initial state are retained, and all degree guards,
full original centralizers and rational weights are proved. -/
theorem election_ring_raw_transfer_ENTIRE_actual_RAW_VERTEX_SOURCE_DUAL_INNER_ordinary_OUTPUT_getter_IS_complete_original_PHYSICAL_GRAPH_weighted_count_coefficients
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (bound bodyBound period : Nat)
    (positive : 0<period) (productWithinBody : bound≤bodyBound) (within : vertices.elements.length≤bound)
    (emptyPointed occupiedPointed : ElectionRationalCycleTable) (initial : ElectionAVSourceCycleDual)
    (unique : electionRationalCycleUnique initial.fst) (steps : Nat) :
    electionRationalCycleGet (electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps bound)
      (electionRMTRingRawVertexActualDualTransfer bound bodyBound period emptyPointed occupiedPointed) period initial steps).snd.fst
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
      electionRationalCycleGet initial.fst (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))+
      ((List.range steps).map (fun index=>if 3≤period*(index+1) then
        mkRat (electionAVBlockPhi period : Int) (period*(index+1))*
          mkRat (electionRMTRingOriginalOrderGraphSourceTerm vertices permutation (period*(index+1)) period : Int)
            (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) else 0)).sum := by
  let key:=unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)
  have same:=election_ring_raw_transfer_ENTIRE_actual_RAW_VERTEX_DUAL_INNER_ordinary_OUTPUT_IS_complete_original_GRAPH_SOURCE_trace_accumulation
    bound bodyBound period positive emptyPointed occupiedPointed initial steps (fun candidate=>if candidate=key then 1 else 0)
  have actualUnique:=election_ring_raw_transfer_ENTIRE_actual_SOURCE_DUAL_INNER_ordinary_output_preserves_dictionary_UNIQUENESS bound
    (electionRMTRingRawVertexActualDualTransfer bound bodyBound period emptyPointed occupiedPointed) period initial unique steps
  have graphUnique:=election_ring_raw_transfer_ENTIRE_complete_original_GRAPH_trace_accumulator_unique bound bodyBound period initial.fst unique steps
  rw [election_rational_cycle_ENTIRE_observation_actual_get _ actualUnique,election_rational_cycle_ENTIRE_observation_actual_get _ graphUnique] at same
  exact same.trans (election_ring_raw_transfer_ENTIRE_complete_original_GRAPH_trace_accumulator_getter_IS_ALL_eligible_original_order_count_coefficients
    vertices permutation bound bodyBound period positive productWithinBody within initial.fst unique steps)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionRMTRingRawVertexActualInnerDegreeSourceTable (productBound bodyBound n : Nat)
    (emptyPointed occupiedPointed : Nat→ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  electionRationalCycleAdd productBound ((finListing (n+2)).elements.map (fun index=>if index.val+1∣n+2 then
    electionRationalCycleScale productBound (electionRMTRingRawVertexActualInnerOrdinaryTrace productBound bodyBound (n+2) (index.val+1)
      (emptyPointed (index.val+1)) (occupiedPointed (index.val+1)))
      (mkRat (electionAVBlockPhi (index.val+1) : Int) ((index.val+1)*((n+2)/(index.val+1)))) else []))

/-- ENTIRE sparse degree table, at EVERY WORD and cutoff, built from REAL
source dual INNER executions with raw boundary factors INSIDE the literal
transfer. It equals the already derived full original raw graph source table;
no interpretation of arbitrary pointed data is inferred. -/
theorem election_ring_raw_transfer_ENTIRE_actual_RAW_VERTEX_DUAL_INNER_degree_TABLE_IS_complete_original_raw_GRAPH_SOURCE_TABLE_ALL_WORDS
    (productBound bodyBound n : Nat) (emptyPointed occupiedPointed : Nat→ElectionRationalCycleTable) :
    ElectionAVNetworkWordSame (electionRMTRingRawVertexActualInnerDegreeSourceTable productBound bodyBound n emptyPointed occupiedPointed)
      (electionRMTRingOriginalDegreeRawSourceTable productBound bodyBound n) := by
  let first:=fun (index : Fin (n+2))=>if index.val+1∣n+2 then electionRationalCycleScale productBound
    (electionRMTRingRawVertexActualInnerOrdinaryTrace productBound bodyBound (n+2) (index.val+1)
      (emptyPointed (index.val+1)) (occupiedPointed (index.val+1)))
      (mkRat (electionAVBlockPhi (index.val+1) : Int) ((index.val+1)*((n+2)/(index.val+1)))) else []
  let last:=fun (index : Fin (n+2))=>if index.val+1∣n+2 then electionRationalCycleScale productBound
    (electionRMTRingRawBoundarySourcePowerTrace productBound bodyBound (n+2) (index.val+1))
      (mkRat (electionAVBlockPhi (index.val+1) : Int) ((index.val+1)*((n+2)/(index.val+1)))) else []
  have terms (index : Fin (n+2)) : ElectionAVNetworkWordSame (first index) (last index) := by
    by_cases divides : index.val+1∣n+2
    · have trace:=election_ring_raw_transfer_ENTIRE_actual_RAW_VERTEX_DUAL_INNER_ordinary_TRACE_IS_real_complete_boundary_CAUCHY_SOURCE
        productBound bodyBound (n+2) (index.val+1) (by omega) (Nat.zero_lt_succ _) divides
        (emptyPointed (index.val+1)) (occupiedPointed (index.val+1))
      simpa only [first,last,ite_eq_left divides] using
        election_AV_word_identification_ENTIRE_SCALE_preserves_ALL_WORD_observations productBound _ _ trace
          (mkRat (electionAVBlockPhi (index.val+1) : Int) ((index.val+1)*((n+2)/(index.val+1))))
    · intro observe
      simp only [first,last,ite_eq_right divides]
  have related (rows : List (Fin (n+2))) : ElectionAVNetworkRelatedLists ElectionAVNetworkWordSame (rows.map first) (rows.map last) := by
    induction rows with
    | nil=>exact .nil
    | cons index rows ih=>exact .cons (terms index) ih
  exact election_AV_word_identification_ENTIRE_ADD_preserves_ALL_WORD_observations productBound _ _ (related _)

theorem election_ring_raw_transfer_ENTIRE_actual_RAW_VERTEX_DUAL_INNER_degree_TABLE_getter_IS_FULL_normalized_original_FIXED_R_GRAPH_count
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n)
    (productBound bodyBound : Nat) (productWithinBody : productBound≤bodyBound) (within : vertices.elements.length≤productBound)
    (emptyPointed occupiedPointed : Nat→ElectionRationalCycleTable) :
    electionRationalCycleGet (electionRMTRingRawVertexActualInnerDegreeSourceTable productBound bodyBound n emptyPointed occupiedPointed)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
      mkRat (finiteCardinality ⟨electionRMTOriginalFixedMarkedRDegreeListing vertices permutation (n+2)⟩ : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) := by
  let key:=unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)
  have same:=election_ring_raw_transfer_ENTIRE_actual_RAW_VERTEX_DUAL_INNER_degree_TABLE_IS_complete_original_raw_GRAPH_SOURCE_TABLE_ALL_WORDS
    productBound bodyBound n emptyPointed occupiedPointed (fun candidate=>if candidate=key then 1 else 0)
  have actualUnique : electionRationalCycleUnique (electionRMTRingRawVertexActualInnerDegreeSourceTable productBound bodyBound n emptyPointed occupiedPointed) :=
    election_rational_cycle_ENTIRE_add_unique _ _
  rw [election_rational_cycle_ENTIRE_observation_actual_get _ actualUnique,
    election_rational_cycle_ENTIRE_observation_actual_get _ (election_ring_boundary_X_ENTIRE_actual_original_degree_raw_SOURCE_table_unique_ordered productBound bodyBound n).1] at same
  exact same.trans (election_ring_boundary_X_ENTIRE_actual_original_degree_raw_SOURCE_TABLE_getter_IS_FULL_normalized_original_FIXED_R_GRAPH_count
    vertices permutation n positive productBound bodyBound productWithinBody within)

/-- Actual Counter/native integer extraction recovers the ENTIRE original
fixed-R graph degree stock from the COMPLETE Phi sum of REAL source INNER
traces. No partial rational trace is presented as a separate cardinality. -/
theorem election_ring_raw_transfer_ENTIRE_actual_RAW_VERTEX_DUAL_INNER_degree_TABLE_native_INTEGER_IS_ENTIRE_original_FIXED_R_GRAPH_count
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n)
    (productBound bodyBound : Nat) (productWithinBody : productBound≤bodyBound) (within : vertices.elements.length≤productBound)
    (emptyPointed occupiedPointed : Nat→ElectionRationalCycleTable) :
    (electionRationalCycleGet (electionRMTRingRawVertexActualInnerDegreeSourceTable productBound bodyBound n emptyPointed occupiedPointed)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))*
      (electionSourceCycleCentralizer (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)) : Rat)).floor.toNat=
      finiteCardinality ⟨electionRMTOriginalFixedMarkedRDegreeListing vertices permutation (n+2)⟩ := by
  rw [election_ring_raw_transfer_ENTIRE_actual_RAW_VERTEX_DUAL_INNER_degree_TABLE_getter_IS_FULL_normalized_original_FIXED_R_GRAPH_count
    vertices permutation n positive productBound bodyBound productWithinBody within emptyPointed occupiedPointed,
    election_source_cycle_centralizer_ENTIRE_numeric_profile,
    election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),
    Rat.floor_intCast,Int.toNat_natCast]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_raw_outer_ENTIRE_actual_RAW_VERTEX_TRANSFER_ordinary_MINIMUM
    (bound bodyBound period : Nat) (emptyPointed occupiedPointed : ElectionRationalCycleTable) :
    ∀ i j,ElectionAVRingDualMinimum period 0
      (electionRMTRingRawVertexActualDualTransfer bound bodyBound period emptyPointed occupiedPointed i j) := by
  have atom : ElectionRationalCycleMinimumDegree period (electionRMTRingRawBoundaryMonomial period 1) := by
    intro entry member
    have same:=List.mem_singleton.mp member
    subst entry
    simp only [List.replicate_one,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.le_refl]
  have factor (table : ElectionRationalCycleTable) : ElectionRationalCycleMinimumDegree period
      (electionRationalCycleMul bound (electionRMTRingRawBoundaryMonomial period 1) table) := by
    simpa only [Nat.add_zero] using election_rational_cycle_ENTIRE_mul_minimum_degree bound period 0 _ table atom (fun _ _=>Nat.zero_le _)
  apply election_AV_ring_cutoff_ENTIRE_TRANSFER_MINIMUM bound period 0
  · exact ⟨factor _,fun _ _=>Nat.zero_le _⟩
  · exact ⟨factor _,fun _ _=>Nat.zero_le _⟩

theorem election_ring_raw_outer_ENTIRE_actual_RAW_VERTEX_INNER_EVERY_ordinary_power_above_source_quotient_is_EMPTY
    (bound bodyBound period : Nat) (positive : 0<period)
    (emptyPointed occupiedPointed : ElectionRationalCycleTable) (initial : ElectionAVSourceCycleDual)
    (steps : Nat) (above : bound/period<steps) :
    ∀ i j,((electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps bound)
      (electionRMTRingRawVertexActualDualTransfer bound bodyBound period emptyPointed occupiedPointed)
      period initial steps).fst i j).fst=[] := by
  let transfer:=electionRMTRingRawVertexActualDualTransfer bound bodyBound period emptyPointed occupiedPointed
  have minimum:=election_AV_ring_cutoff_ENTIRE_actual_K_ONE_power_MINIMUM_BOTH_columns bound period transfer
    (election_ring_raw_outer_ENTIRE_actual_RAW_VERTEX_TRANSFER_ordinary_MINIMUM bound bodyBound period emptyPointed occupiedPointed) period initial steps
  have bounded:=election_AV_ring_cutoff_ENTIRE_actual_power_BOUNDED_BOTH_columns bound transfer period initial steps
  intro i j
  exact election_AV_ring_cutoff_ENTIRE_BOUNDED_above_MINIMUM_is_EMPTY bound (steps*period) _
    (bounded i j).1 (minimum i j).1 ((Nat.div_lt_iff_lt_mul positive).mp above)

theorem election_ring_raw_outer_ENTIRE_actual_SOURCE_DUAL_INNER_output_preserves_BOUNDED_dictionary
    (bound : Nat) (transfer : ElectionAVBlockMatrix ElectionAVSourceCycleDual) (period : Nat)
    (initial : ElectionAVSourceCycleDual) (bounded : ElectionRationalCycleBounded bound initial.fst) (steps : Nat) :
    ElectionRationalCycleBounded bound (electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps bound) transfer period initial steps).snd.fst := by
  induction steps with
  | zero=>exact bounded
  | succ steps ih=>
    rw [election_AV_ring_matrix_ENTIRE_actual_INNER_loop_successor]
    by_cases eligible : 3≤period*(steps+1)
    · simp only [electionAVBlockRingInnerStep,ite_eq_left eligible]
      exact election_rational_cycle_ENTIRE_clean_bounded bound _
    · simpa only [electionAVBlockRingInnerStep,ite_eq_right eligible] using ih

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_raw_outer_ENTIRE_rat_prefix_IS_literal_range_sum (n : Nat) (weight : Nat→Rat) :
    RatPrefixSum n weight=((List.range n).map weight).sum := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [rat_prefix_sum_succ,ih,List.range_succ,List.map_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]

theorem election_ring_raw_outer_ENTIRE_rat_prefix_positive_shift (n : Nat) (weight : Nat→Rat) (zero : weight 0=0) :
    RatPrefixSum n (fun i=>weight (i+1))=RatPrefixSum (n+1) weight := by
  induction n with
  | zero=>
    rw [rat_prefix_sum_succ]
    change 0=0+weight 0
    rw [zero,Rat.zero_add]
  | succ n ih=>rw [rat_prefix_sum_succ n (fun i=>weight (i+1)),ih,rat_prefix_sum_succ (n+1) weight]

noncomputable def electionRMTRingOriginalPhysicalRawPeriodCoefficient {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (period quotient : Nat) : Rat :=
  if 3≤period*quotient then mkRat (electionAVBlockPhi period : Int) (period*quotient)*
    mkRat (electionRMTRingOriginalOrderGraphSourceTerm vertices permutation (period*quotient) period : Int)
      (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) else 0

theorem election_ring_raw_outer_ENTIRE_complete_PERIOD_QUOTIENT_sum_IS_FULL_normalized_original_GLOBAL_R_GRAPH_stock
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (bound : Nat)
    (within : vertices.elements.length≤bound) :
    RatPrefixSum bound (fun periodIndex=>RatPrefixSum (bound/(periodIndex+1))
      (fun quotientIndex=>electionRMTRingOriginalPhysicalRawPeriodCoefficient vertices permutation (periodIndex+1) (quotientIndex+1)))=
      mkRat (finiteCardinality ⟨electionRMTOriginalGlobalFixedMarkedRListing vertices permutation⟩ : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) := by
  let z:=numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)
  let count:=fun degree=>finiteCardinality ⟨electionRMTOriginalFixedMarkedRDegreeListing vertices permutation degree⟩
  have degreeRow (degree : Nat) :
      RatPrefixSum (degree+1) (fun divisor=>if divisor+1∣degree+1 then
        electionRMTRingOriginalPhysicalRawPeriodCoefficient vertices permutation (divisor+1) ((degree+1)/(divisor+1)) else 0)=
      mkRat (count (degree+1) : Int) z := by
    by_cases eligible : 3≤degree+1
    · have nPositive : 0<degree+1-2:=by omega
      have arity : (degree+1-2)+2=degree+1:=by omega
      have original:=election_ring_phi_ENTIRE_original_FIXED_R_GRAPH_FULL_normalized_degree_coefficient_HAS_actual_PHI_over_period_times_quotient_SOURCE_power_trace_sum
        vertices permutation (degree+1-2) nPositive
      rw [arity] at original
      refine Eq.trans ?_ original.symm
      apply congrArg List.sum
      apply List.map_congr_left
      intro index _
      by_cases divides : index.val+1∣degree+1
      · have factor : (index.val+1)*((degree+1)/(index.val+1))=degree+1:=
          (Nat.mul_comm _ _).trans (Nat.div_mul_cancel divides)
        simp only [ite_eq_left divides,electionRMTRingOriginalPhysicalRawPeriodCoefficient,factor,ite_eq_left eligible]
      · simp only [ite_eq_right divides]
    · have absent:=election_rmt_signed_graph_word_ENTIRE_original_fixed_R_outside_actual_degree_range_ZERO vertices permutation (degree+1) (Or.inl (by omega))
      rw [show count (degree+1)=0 from absent,Int.natCast_zero,Rat.zero_mkRat]
      apply Eq.trans (rat_prefix_sum_congr _ _ (fun _=>0) ?_) (sum_map_zero_rational _)
      intro index _
      by_cases divides : index+1∣degree+1
      · have factor : (index+1)*((degree+1)/(index+1))=degree+1:=
          (Nat.mul_comm _ _).trans (Nat.div_mul_cancel divides)
        simp only [ite_eq_left divides,electionRMTRingOriginalPhysicalRawPeriodCoefficient,factor,ite_eq_right eligible]
      · simp only [ite_eq_right divides]
  have degreeZero : count 0=0:=election_rmt_signed_graph_word_ENTIRE_original_fixed_R_outside_actual_degree_range_ZERO vertices permutation 0 (Or.inl (by omega))
  have zPositive : 0<z:=numeric_cycle_centralizer_factor_positive _
  have reindex:=positive_product_divisor_whole_rational_reindex bound (electionRMTRingOriginalPhysicalRawPeriodCoefficient vertices permutation)
  refine reindex.trans ?_
  rw [rat_prefix_sum_congr bound _ _ (fun degree _=>degreeRow degree),
    election_ring_raw_outer_ENTIRE_rat_prefix_positive_shift bound (fun degree=>mkRat (count degree : Int) z) (by rw [degreeZero,Int.natCast_zero,Rat.zero_mkRat])]
  rw [rat_prefix_sum_truncate _ (vertices.elements.length+1) (bound+1) (by omega) (by
    intro degree above _
    have absent:=election_rmt_signed_graph_word_ENTIRE_original_fixed_R_outside_actual_degree_range_ZERO vertices permutation degree (Or.inr (by omega))
    change mkRat (count degree : Int) z=0
    rw [show count degree=0 from absent,Int.natCast_zero,Rat.zero_mkRat])]
  change (((finListing (vertices.elements.length+1)).elements.map (fun degree=>mkRat (count degree.val : Int) z)).sum)=_
  rw [←sum_mk_rat_common_den _ _ _ (Nat.ne_of_gt zPositive),sum_map_nat_cast]
  apply congrArg (fun total : Nat=>mkRat (total : Int) z)
  let degrees:=finListing (vertices.elements.length+1)
  let stocks:=fun degree : Fin (vertices.elements.length+1)=>electionRMTOriginalFixedMarkedRDegreeListing vertices permutation degree.val
  let labels:=electionRMTOriginalGlobalFixedRDegreeSigmaLabels vertices permutation
  have all:=cardinality_bijection ⟨electionRMTOriginalGlobalFixedMarkedRListing vertices permutation⟩ ⟨sigmaListing degrees stocks⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact ((cardinality_sigma degrees (fun degree=>⟨stocks degree⟩) ⟨sigmaListing degrees stocks⟩).symm.trans all.symm)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionRMTRingRawBodySourcePromoted (bound bodyBound period : Nat)
    (residual : ElectionOriginalElevenResidual) : ElectionAVSourceCycleDual :=
  let weight:=fun letter=>electionRationalCycleAdams bound (electionRMTRingOriginalForwardBodyCharacterSource letter bodyBound) period
  (if residual=.c then weight electionRMTRingForwardCLetter
   else if residual=.rap then weight electionRMTRingForwardRALetter
   else if residual=.e then weight electionRMTRingForwardELetter else [],[])

/-- Independent raw-X specialization: the promoted fields are the genuine
original bare BODY Adams sources. Other NETWORK fields are explicit zeros;
this is not asserted to be a completed general rooted NETWORK run. -/
noncomputable def electionRMTRingRawBodySourceFields (bound bodyBound period : Nat) :
    ElectionAVNetworkInnerRunResult ElectionAVSourceCycleDual where
  series:=fun _=>([],[])
  primitive:=fun _=>([],[])
  promoted:=electionRMTRingRawBodySourcePromoted bound bodyBound period
  iterations:=0
  stable:=false

def electionRMTRingRawVertexSourceStock (bound : Nat) : List (Option ElectionRationalCycleTable) :=
  List.ofFn (fun index : Fin (bound+1)=>if 0<index.val then some (electionRMTRingRawBoundaryMonomial index.val 1) else none)

noncomputable def electionRMTRingRawBodySourceStore (bound bodyBound : Nat) : ElectionAVNetworkLevelStore ElectionAVSourceCycleDual :=
  fun period=>if 0<period ∧ period≤bound then some (electionRMTRingRawBodySourceFields bound bodyBound period) else none

theorem election_ring_raw_outer_ENTIRE_actual_RAW_X_and_BODY_stock_reads_have_exact_positive_domain
    (bound bodyBound period : Nat) :
    ((electionRMTRingRawVertexSourceStock bound)[period]?).join=
      (if 0<period ∧ period≤bound then some (electionRMTRingRawBoundaryMonomial period 1) else none) ∧
    electionRMTRingRawBodySourceStore bound bodyBound period=
      (if 0<period ∧ period≤bound then some (electionRMTRingRawBodySourceFields bound bodyBound period) else none) := by
  constructor
  · by_cases within : period≤bound
    · have index : period<bound+1:=by omega
      rw [electionRMTRingRawVertexSourceStock,List.getElem?_ofFn,dite_eq_left index]
      by_cases positive : 0<period
      · have fits : 0<period ∧ period≤bound:=⟨positive,within⟩
        simp only [ite_eq_left positive,Option.join_some,ite_eq_left fits]
      · have absent : ¬ (0<period ∧ period≤bound):=fun fits=>positive fits.1
        simp only [ite_eq_right positive,Option.join_some,ite_eq_right absent]
    · have outside : ¬ period<bound+1:=by omega
      have absent : ¬ (0<period ∧ period≤bound):=fun fits=>within fits.2
      rw [electionRMTRingRawVertexSourceStock,List.getElem?_ofFn,dite_eq_right outside]
      simp only [Option.join_none,ite_eq_right absent]
  · rfl

theorem election_ring_raw_outer_ENTIRE_actual_RAW_SOURCE_factor_reads_succeed_with_same_literal_TRANSFER_ordinary_entries
    (bound bodyBound period : Nat) (positive : 0<period) (within : period≤bound) :
    ∃ factors,electionAVSourceBlockRingFactors bound 1 period (electionRMTRingRawBoundaryMonomial 1 1,electionRationalCycleOne)
      (electionRMTRingRawBodySourcePromoted bound bodyBound 1) (electionRMTRingRawVertexSourceStock bound)
      (electionRMTRingRawBodySourceStore bound bodyBound)=some factors ∧
      factors.fst.fst=electionRMTRingRawVertexLiteralSourceTransfer bound bodyBound period 0 0 ∧
      factors.snd.fst=electionRMTRingRawVertexLiteralSourceTransfer bound bodyBound period 0 1 := by
  have arity : period-1+1=period:=by omega
  by_cases one : period=1
  · subst period
    refine ⟨_,rfl,?_,?_⟩
    all_goals simp [electionRMTRingRawVertexLiteralSourceTransfer,electionRMTRingBoundaryFactoredLiteralTransfer,
      electionRMTRingUniformBodySourceTransfer,electionRMTRingLiteralBodySourceTransfer,electionAVBlockRingTransfer,
      electionRMTRingBodySourceTableOps,electionAVSourceCycleDualMul,electionAVSourceCycleDualAdd,electionRMTRingRawBodySourcePromoted]
  · have reads:=election_ring_raw_outer_ENTIRE_actual_RAW_X_and_BODY_stock_reads_have_exact_positive_domain bound bodyBound period
    simp only [ite_eq_left (And.intro positive within)] at reads
    let a:=electionRMTRingRawBodySourcePromoted bound bodyBound period
    let x:=electionRMTRingRawBoundaryMonomial period 1
    let f : ElectionAVSourceCycleDual×ElectionAVSourceCycleDual:=
      ((electionRationalCycleMul bound x (a .c).fst,[]),
       (electionRationalCycleMul bound x (electionRationalCycleAdd bound [(a .rap).fst,(a .e).fst]),[]))
    refine ⟨f,?_,?_,?_⟩
    · rw [electionAVSourceBlockRingFactors,ite_eq_right one,Nat.one_mul,reads.1,reads.2]
      rfl
    all_goals simp [electionRMTRingRawVertexLiteralSourceTransfer,electionRMTRingBoundaryFactoredLiteralTransfer,
      electionRMTRingUniformBodySourceTransfer,electionRMTRingLiteralBodySourceTransfer,electionAVBlockRingTransfer,
      electionRMTRingBodySourceTableOps,electionRMTRingRawBodySourcePromoted,arity,f,a,x]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_ring_raw_outer_ENTIRE_original_PHYSICAL_order_coefficient_above_source_cutoff_ZERO
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (bound bodyBound period quotient : Nat)
    (positive : 0<period) (quotientPositive : 0<quotient) (productWithinBody : bound≤bodyBound)
    (within : vertices.elements.length≤bound) (above : bound/period<quotient) :
    electionRMTRingOriginalPhysicalRawPeriodCoefficient vertices permutation period quotient=0 := by
  by_cases eligible : 3≤period*quotient
  · have arity : (period*quotient-2)+2=period*quotient:=by omega
    have divides : period∣(period*quotient-2)+2:=by rw [arity];exact Nat.dvd_mul_right _ _
    have counted:=election_ring_raw_transfer_ENTIRE_actual_RAW_VERTEX_SOURCE_DUAL_INNER_getter_IS_FULL_normalized_original_GRAPH_order_count
      vertices permutation (period*quotient-2) period positive divides bound bodyBound productWithinBody within [] []
    rw [arity] at counted
    have empty:=election_ring_raw_outer_ENTIRE_actual_RAW_VERTEX_INNER_EVERY_ordinary_power_above_source_quotient_is_EMPTY
      bound bodyBound period positive [] [] ([],[]) quotient above
    have trace : electionRMTRingRawVertexActualInnerOrdinaryTrace bound bodyBound (period*quotient) period [] []=[] := by
      change electionRationalCycleAdd bound
        [((electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps bound) (electionRMTRingRawVertexActualDualTransfer bound bodyBound period [] [])
          period ([],[]) ((period*quotient)/period)).fst 0 0).fst,
         ((electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps bound) (electionRMTRingRawVertexActualDualTransfer bound bodyBound period [] [])
          period ([],[]) ((period*quotient)/period)).fst 1 1).fst]=[]
      rw [Nat.mul_div_cancel_left _ positive,empty 0 0,empty 1 1]
      rfl
    rw [trace] at counted
    change 0=mkRat _ _ at counted
    rw [electionRMTRingOriginalPhysicalRawPeriodCoefficient,ite_eq_left eligible,←counted,Rat.mul_zero]
  · simp only [electionRMTRingOriginalPhysicalRawPeriodCoefficient,ite_eq_right eligible]

theorem election_ring_raw_outer_ENTIRE_actual_RAW_VERTEX_SOURCE_INNER_derivative_top_getter_IS_full_ordinary_period_coefficient_sum
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (bound bodyBound period : Nat)
    (positive : 0<period) (productWithinBody : bound≤bodyBound) (within : vertices.elements.length≤bound)
    (emptyPointed occupiedPointed : ElectionRationalCycleTable) (initial : ElectionAVSourceCycleDual)
    (unique : electionRationalCycleUnique initial.fst) :
    electionRationalCycleGet (electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps bound)
      (electionRMTRingRawVertexActualDualTransfer bound bodyBound period emptyPointed occupiedPointed) period initial
      (electionAVBlockRingTop bound 1 period)).snd.fst
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
      electionRationalCycleGet initial.fst (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))+
      RatPrefixSum (bound/period) (fun index=>electionRMTRingOriginalPhysicalRawPeriodCoefficient vertices permutation period (index+1)) := by
  rw [election_ring_raw_transfer_ENTIRE_actual_RAW_VERTEX_SOURCE_DUAL_INNER_ordinary_OUTPUT_getter_IS_complete_original_PHYSICAL_GRAPH_weighted_count_coefficients
    vertices permutation bound bodyBound period positive productWithinBody within emptyPointed occupiedPointed initial unique]
  change _+((List.range (electionAVBlockRingTop bound 1 period)).map
    (fun index=>electionRMTRingOriginalPhysicalRawPeriodCoefficient vertices permutation period (index+1))).sum=_
  rw [←election_ring_raw_outer_ENTIRE_rat_prefix_IS_literal_range_sum]
  apply congrArg (fun value=>electionRationalCycleGet initial.fst (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))+value)
  apply rat_prefix_sum_truncate
  · simp only [electionAVBlockRingTop,Nat.one_mul]
    omega
  · intro index above _
    exact election_ring_raw_outer_ENTIRE_original_PHYSICAL_order_coefficient_above_source_cutoff_ZERO vertices permutation bound bodyBound period (index+1)
      positive (Nat.zero_lt_succ _) productWithinBody within (by omega)

theorem election_ring_raw_outer_ENTIRE_actual_RAW_SOURCE_TRANSFER_IS_same_RAW_VERTEX_transfer
    (bound bodyBound period : Nat) (factors : ElectionAVSourceCycleDual×ElectionAVSourceCycleDual)
    (empty : factors.fst.fst=electionRMTRingRawVertexLiteralSourceTransfer bound bodyBound period 0 0)
    (occupied : factors.snd.fst=electionRMTRingRawVertexLiteralSourceTransfer bound bodyBound period 0 1) :
    electionAVBlockRingTransfer (electionAVNetworkCycleDualOps bound) factors.fst factors.snd=
      electionRMTRingRawVertexActualDualTransfer bound bodyBound period factors.fst.snd factors.snd.snd := by
  have left : factors.fst=(electionRMTRingRawVertexLiteralSourceTransfer bound bodyBound period 0 0,factors.fst.snd):=Prod.ext empty rfl
  have right : factors.snd=(electionRMTRingRawVertexLiteralSourceTransfer bound bodyBound period 0 1,factors.snd.snd):=Prod.ext occupied rfl
  exact (congrArg (fun first=>electionAVBlockRingTransfer (electionAVNetworkCycleDualOps bound) first factors.snd) left).trans
    (congrArg (fun last=>electionAVBlockRingTransfer (electionAVNetworkCycleDualOps bound)
      (electionRMTRingRawVertexLiteralSourceTransfer bound bodyBound period 0 0,factors.fst.snd) last) right)

/-- EVERY actual partial OUTER execution over the independently constructed
raw-X stock and genuine original bare BODY Adams fields. The real source
reads, matrix resets, retained BR and extra pointed position all execute. -/
theorem election_ring_raw_outer_ENTIRE_actual_RAW_SOURCE_OUTER_executes_EVERY_partial_period_with_complete_original_GRAPH_coefficient_sum
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (bound bodyBound : Nat)
    (productWithinBody : bound≤bodyBound) (within : vertices.elements.length≤bound)
    (initial : ElectionAVSourceCycleDual) (unique : electionRationalCycleUnique initial.fst) :
    ∀ steps,steps≤bound→∃ result,
      electionAVSourceBlockRingOuterRun bound 1 (electionRMTRingRawBoundaryMonomial 1 1,electionRationalCycleOne)
        (electionRMTRingRawBodySourcePromoted bound bodyBound 1) (electionRMTRingRawVertexSourceStock bound)
        (electionRMTRingRawBodySourceStore bound bodyBound) steps initial=some result ∧
      electionRationalCycleUnique result.fst ∧
      electionRationalCycleGet result.fst (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
        electionRationalCycleGet initial.fst (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))+
        RatPrefixSum steps (fun periodIndex=>RatPrefixSum (bound/(periodIndex+1))
          (fun quotientIndex=>electionRMTRingOriginalPhysicalRawPeriodCoefficient vertices permutation (periodIndex+1) (quotientIndex+1))) := by
  intro steps
  induction steps with
  | zero=>
    intro _
    exact ⟨initial,rfl,unique,(Rat.add_zero _).symm⟩
  | succ steps ih=>
    intro before
    obtain ⟨previous,done,previousUnique,previousCount⟩:=ih (by omega)
    obtain ⟨factors,read,empty,occupied⟩:=election_ring_raw_outer_ENTIRE_actual_RAW_SOURCE_factor_reads_succeed_with_same_literal_TRANSFER_ordinary_entries
      bound bodyBound (steps+1) (Nat.zero_lt_succ _) before
    have transfer:=election_ring_raw_outer_ENTIRE_actual_RAW_SOURCE_TRANSFER_IS_same_RAW_VERTEX_transfer bound bodyBound (steps+1) factors empty occupied
    let result:=(electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps bound)
      (electionAVBlockRingTransfer (electionAVNetworkCycleDualOps bound) factors.fst factors.snd) (steps+1) previous
      (electionAVBlockRingTop bound 1 (steps+1))).snd
    have count:=election_ring_raw_outer_ENTIRE_actual_RAW_VERTEX_SOURCE_INNER_derivative_top_getter_IS_full_ordinary_period_coefficient_sum
      vertices permutation bound bodyBound (steps+1) (Nat.zero_lt_succ _) productWithinBody within factors.fst.snd factors.snd.snd previous previousUnique
    rw [←transfer] at count
    refine ⟨result,?_,?_,?_⟩
    · rw [electionAVSourceBlockRingOuterRun,done,read]
      rfl
    · exact election_ring_raw_transfer_ENTIRE_actual_SOURCE_DUAL_INNER_ordinary_output_preserves_dictionary_UNIQUENESS bound _ _ previous previousUnique _
    · change electionRationalCycleGet result.fst _=_
      rw [show electionRationalCycleGet result.fst _=_ from count,previousCount,rat_prefix_sum_succ]
      exact Rat.add_assoc _ _ _

/-- The complete REAL source CALLER, including its stock/current-field reads
and all actual OUTER/INNER loops, returns the ENTIRE original global fixed-R
GRAPH coefficient at every physical permutation and containing cutoff.
This raw X=p1 specialization does not assert the signed rooted caller. -/
theorem election_ring_raw_outer_ENTIRE_actual_RAW_SOURCE_CALLER_getter_IS_FULL_normalized_original_GLOBAL_R_GRAPH_count
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (bound bodyBound : Nat)
    (positive : 0<bound) (productWithinBody : bound≤bodyBound) (within : vertices.elements.length≤bound) :
    ∃ result,electionAVSourceBlockRingCaller bound 1 (electionRMTRingRawVertexSourceStock bound)
      (electionRMTRingRawBodySourceStore bound bodyBound)=some result ∧
      electionRationalCycleUnique result.fst ∧
      electionRationalCycleGet result.fst (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
        mkRat (finiteCardinality ⟨electionRMTOriginalGlobalFixedMarkedRListing vertices permutation⟩ : Int)
          (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) := by
  obtain ⟨result,done,unique,count⟩:=election_ring_raw_outer_ENTIRE_actual_RAW_SOURCE_OUTER_executes_EVERY_partial_period_with_complete_original_GRAPH_coefficient_sum
    vertices permutation bound bodyBound productWithinBody within ([],[]) List.nodup_nil bound (Nat.le_refl _)
  have reads:=election_ring_raw_outer_ENTIRE_actual_RAW_X_and_BODY_stock_reads_have_exact_positive_domain bound bodyBound 1
  have fits : 0<1 ∧ 1≤bound:=by omega
  simp only [ite_eq_left fits] at reads
  refine ⟨result,?_,unique,?_⟩
  · rw [electionAVSourceBlockRingCaller,reads.1,reads.2,Nat.div_one]
    exact done
  · simpa only [electionRationalCycleGet,Rat.zero_add,
      election_ring_raw_outer_ENTIRE_complete_PERIOD_QUOTIENT_sum_IS_FULL_normalized_original_GLOBAL_R_GRAPH_stock vertices permutation bound within] using count

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Complete native extraction is performed only AFTER every rational period
and quotient contribution has been accumulated by the REAL source caller. -/
theorem election_ring_raw_outer_ENTIRE_actual_RAW_SOURCE_CALLER_native_INTEGER_IS_ENTIRE_original_GLOBAL_R_GRAPH_count
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (bound bodyBound : Nat)
    (positive : 0<bound) (productWithinBody : bound≤bodyBound) (within : vertices.elements.length≤bound) :
    ∃ result,electionAVSourceBlockRingCaller bound 1 (electionRMTRingRawVertexSourceStock bound)
      (electionRMTRingRawBodySourceStore bound bodyBound)=some result ∧
      electionRationalCycleUnique result.fst ∧
      (electionRationalCycleGet result.fst (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))*
        (electionSourceCycleCentralizer (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)) : Rat)).floor.toNat=
        finiteCardinality ⟨electionRMTOriginalGlobalFixedMarkedRListing vertices permutation⟩ := by
  obtain ⟨result,done,unique,count⟩:=election_ring_raw_outer_ENTIRE_actual_RAW_SOURCE_CALLER_getter_IS_FULL_normalized_original_GLOBAL_R_GRAPH_count
    vertices permutation bound bodyBound positive productWithinBody within
  refine ⟨result,done,unique,?_⟩
  rw [count,election_source_cycle_centralizer_ENTIRE_numeric_profile,
    election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),
    Rat.floor_intCast,Int.toNat_natCast]

/-- Exact reached-read domain of the real raw source caller, including its
empty-cutoff error. No missing-key default is inserted into the source. -/
theorem election_ring_raw_outer_ENTIRE_actual_RAW_SOURCE_CALLER_success_IFF_positive_cutoff
    (bound bodyBound : Nat) :
    (∃ result,electionAVSourceBlockRingCaller bound 1 (electionRMTRingRawVertexSourceStock bound)
      (electionRMTRingRawBodySourceStore bound bodyBound)=some result) ↔ 0<bound := by
  constructor
  · intro success
    by_cases positive : 0<bound
    · exact positive
    · have zero : bound=0:=by omega
      subst bound
      rcases success with ⟨result,done⟩
      have reads:=election_ring_raw_outer_ENTIRE_actual_RAW_X_and_BODY_stock_reads_have_exact_positive_domain 0 bodyBound 1
      have absent : ¬(0<1 ∧ 1≤0):=by omega
      simp only [ite_eq_right absent] at reads
      rw [electionAVSourceBlockRingCaller,reads.1] at done
      cases done
  · intro positive
    have run : ∀ steps,steps≤bound→∃ result,
        electionAVSourceBlockRingOuterRun bound 1 (electionRMTRingRawBoundaryMonomial 1 1,electionRationalCycleOne)
          (electionRMTRingRawBodySourcePromoted bound bodyBound 1) (electionRMTRingRawVertexSourceStock bound)
          (electionRMTRingRawBodySourceStore bound bodyBound) steps ([],[])=some result := by
      intro steps
      induction steps with
      | zero=>intro _;exact ⟨_,rfl⟩
      | succ steps ih=>
        intro within
        obtain ⟨previous,done⟩:=ih (by omega)
        obtain ⟨factors,read,_,_⟩:=election_ring_raw_outer_ENTIRE_actual_RAW_SOURCE_factor_reads_succeed_with_same_literal_TRANSFER_ordinary_entries
          bound bodyBound (steps+1) (Nat.zero_lt_succ _) within
        rw [electionAVSourceBlockRingOuterRun,done,read]
        exact ⟨_,rfl⟩
    have reads:=election_ring_raw_outer_ENTIRE_actual_RAW_X_and_BODY_stock_reads_have_exact_positive_domain bound bodyBound 1
    have fits : 0<1 ∧ 1≤bound:=by omega
    simp only [ite_eq_left fits] at reads
    rw [electionAVSourceBlockRingCaller,reads.1,reads.2,Nat.div_one]
    exact run bound (Nat.le_refl _)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The base is the literal induced graph of the original whole graph on
its actual marked support block. All base premises follow from that graph. -/
noncomputable def electionRMTRootedOriginalInducedBaseFixedGraph {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V)
    (graph : ElectionBlockTreeOriginalFixedMarkedGraph permutation) :
    ElectionRMTOriginalPhysicalFixedGraph (invariantSubsetPermutation permutation ⟨graph.val.snd.val,graph.property.2⟩) :=
  ⟨⟨inducedRelation graph.val.fst.val graph.val.snd.val,
    election_block_tree_ENTIRE_original_marked_block_IS_original_RMT_base vertices graph.val.fst.property.1
      graph.val.fst.property.2.1 graph.val.fst.property.2.2 graph.val.snd.property.1 graph.val.snd.property.2⟩,
    (election_sp_section_ENTIRE_transport_fixed_IFF_covariance _ _).mpr (fun a b=>graph.property.1 a.val b.val)⟩

abbrev ElectionRMTRootedOriginalFixedBlockR {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V)
    (graph : ElectionBlockTreeOriginalFixedMarkedGraph permutation) :=
  ElectionRMTActualFixedR (electionRMTOriginalPhysicalFixedGraphIso _ (electionRMTRootedOriginalInducedBaseFixedGraph vertices permutation graph))

/-- Independently specified target: whole all-valid strong graph, actual
invariant proper block, and a fixed actual internal R of its induced graph. -/
abbrev ElectionRMTRootedOriginalFixedMarkedGraphR {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :=
  Sigma (ElectionRMTRootedOriginalFixedBlockR vertices permutation)

noncomputable def electionRMTRootedIndependentBaseFixedGraph {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (source : ElectionBlockTreeIndependentFixedPhysicalSource permutation) :
    ElectionRMTOriginalPhysicalFixedGraph (electionBlockTreeFixedBasePermutation permutation source.fst) :=
  (electionBlockTreeFixedGraftBaseChildSectionLabels vertices permutation source.fst).forward source.snd |>.fst

abbrev ElectionRMTRootedIndependentFixedBlockR {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V)
    (source : ElectionBlockTreeIndependentFixedPhysicalSource permutation) :=
  ElectionRMTActualFixedR (electionRMTOriginalPhysicalFixedGraphIso _ (electionRMTRootedIndependentBaseFixedGraph vertices permutation source))

abbrev ElectionRMTRootedIndependentFixedMarkedRSource {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :=
  Sigma (ElectionRMTRootedIndependentFixedBlockR vertices permutation)

theorem election_ring_rooted_graft_ENTIRE_independent_base_IS_same_original_induced_fixed_GRAPH
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V)
    (source : ElectionBlockTreeIndependentFixedPhysicalSource permutation) :
    electionRMTRootedIndependentBaseFixedGraph vertices permutation source=
      electionRMTRootedOriginalInducedBaseFixedGraph vertices permutation (electionBlockTreeFixedPhysicalCompile vertices permutation source) := by
  apply Subtype.ext
  apply Subtype.ext
  funext a b
  exact propext (election_block_tree_ENTIRE_independent_graft_BASE_restriction source.fst.physical source.snd.val a b).symm

noncomputable def electionRMTRootedGraftFixedBlockRLabels {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (source : ElectionBlockTreeIndependentFixedPhysicalSource permutation) :
    LabelIso (ElectionRMTRootedIndependentFixedBlockR vertices permutation source)
      (ElectionRMTRootedOriginalFixedBlockR vertices permutation (electionBlockTreeFixedPhysicalCompile vertices permutation source)) :=
  fiberEqualityLabels (fun graph=>ElectionRMTActualFixedR (electionRMTOriginalPhysicalFixedGraphIso _ graph))
    (election_ring_rooted_graft_ENTIRE_independent_base_IS_same_original_induced_fixed_GRAPH vertices permutation source)

/-- BOTH independent physical graft / original marked whole-graph maps,
now retaining the SAME actual internal R, with no added representative. -/
noncomputable def electionRMTRootedWholeOriginalFixedMarkedRSourceLabels {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    LabelIso (ElectionRMTRootedIndependentFixedMarkedRSource vertices permutation)
      (ElectionRMTRootedOriginalFixedMarkedGraphR vertices permutation) :=
  (sigmaFiberwiseLabels (ElectionRMTRootedIndependentFixedBlockR vertices permutation)
    (fun source=>ElectionRMTRootedOriginalFixedBlockR vertices permutation (electionBlockTreeFixedPhysicalCompile vertices permutation source))
    (electionRMTRootedGraftFixedBlockRLabels vertices permutation)).trans
      (dependentSigmaReindexLabels (electionBlockTreeWholeOriginalFixedMarkedSourceLabels vertices permutation)
        (ElectionRMTRootedOriginalFixedBlockR vertices permutation))

theorem election_ring_rooted_graft_ENTIRE_fixed_GRAPH_equality_keeps_EVERY_R_member
    {V : Type} (permutation : LabelIso V V) {first second : ElectionRMTOriginalPhysicalFixedGraph permutation}
    (same : first=second) (R : ElectionRMTActualFixedR (electionRMTOriginalPhysicalFixedGraphIso permutation first)) (v : V) :
    ElectionRMTActualRingHasVertex (electionRMTIntrinsicPortGraph second.val.val)
      ((fiberEqualityLabels (fun graph=>ElectionRMTActualFixedR (electionRMTOriginalPhysicalFixedGraphIso permutation graph)) same).forward R).val v ↔
      ElectionRMTActualRingHasVertex (electionRMTIntrinsicPortGraph first.val.val) R.val v := by
  cases same
  exact Iff.rfl

theorem election_ring_rooted_graft_ENTIRE_original_FORWARD_preserves_SAME_physical_R_membership
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V)
    (source : ElectionRMTRootedIndependentFixedMarkedRSource vertices permutation)
    (v : {v : V // source.fst.fst.physical.base v}) :
    ElectionRMTActualRingHasVertex
      (electionRMTIntrinsicPortGraph (electionRMTRootedOriginalInducedBaseFixedGraph vertices permutation
        ((electionRMTRootedWholeOriginalFixedMarkedRSourceLabels vertices permutation).forward source).fst).val.val)
      ((electionRMTRootedWholeOriginalFixedMarkedRSourceLabels vertices permutation).forward source).snd.val v ↔
    ElectionRMTActualRingHasVertex
      (electionRMTIntrinsicPortGraph (electionRMTRootedIndependentBaseFixedGraph vertices permutation source.fst).val.val) source.snd.val v := by
  exact election_ring_rooted_graft_ENTIRE_fixed_GRAPH_equality_keeps_EVERY_R_member _
    (election_ring_rooted_graft_ENTIRE_independent_base_IS_same_original_induced_fixed_GRAPH vertices permutation source.fst) source.snd v

theorem election_ring_rooted_graft_ENTIRE_original_FORWARD_preserves_ENTIRE_original_GRAPH_and_actual_BLOCK
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V)
    (source : ElectionRMTRootedIndependentFixedMarkedRSource vertices permutation) :
    ((electionRMTRootedWholeOriginalFixedMarkedRSourceLabels vertices permutation).forward source).fst.val.fst.val=
      electionBlockTreePhysicalGraftGraph source.fst.fst.physical source.fst.snd.val ∧
    ((electionRMTRootedWholeOriginalFixedMarkedRSourceLabels vertices permutation).forward source).fst.val.snd.val=source.fst.fst.physical.base :=
  ⟨rfl,rfl⟩

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

abbrev ElectionRMTRootedFixedFrameGraftR {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation) :=
  Sigma (fun graft : {data : ElectionBlockTreePhysicalGraft frame.physical // ElectionBlockTreeGraftCovariant permutation frame data}=>
    ElectionRMTRootedIndependentFixedBlockR vertices permutation ⟨frame,graft⟩)

/-- Exact regrouping only: the graph and its actual fixed R remain together;
complete covariant children stay an independent factor. -/
def electionRMTRootedGraphRChildPairLabels {A C : Type} (B : A→Type) :
    LabelIso (Sigma (fun pair : A×C=>B pair.fst)) ((Sigma B)×C) where
  forward data:=(⟨data.fst.fst,data.snd⟩,data.fst.snd)
  backward data:=⟨(data.fst.fst,data.snd),data.fst.snd⟩
  left_inverse:=fun ⟨⟨_,_⟩,_⟩=>rfl
  right_inverse:=fun ⟨⟨_,_⟩,_⟩=>rfl

noncomputable def electionRMTRootedFixedFrameGraftRBaseChildLabels {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation) :
    LabelIso (ElectionRMTRootedFixedFrameGraftR vertices permutation frame)
      ((ElectionRMTOriginalGlobalFixedMarkedR (subtypeListing vertices frame.physical.base)
        (electionBlockTreeFixedBasePermutation permutation frame))×(ElectionBlockTreeFixedWholeChildSection vertices permutation frame)) :=
  (dependentSigmaReindexLabels (electionBlockTreeFixedGraftBaseChildSectionLabels vertices permutation frame)
    (fun pair=>ElectionRMTActualFixedR (electionRMTOriginalPhysicalFixedGraphIso _ pair.fst))).trans
      ((electionRMTRootedGraphRChildPairLabels _).trans (productTransportLabels
        (electionRMTOriginalGlobalFixedRByGraphLabels (subtypeListing vertices frame.physical.base)
          (electionBlockTreeFixedBasePermutation permutation frame)).symm
        (LabelIso.identity (ElectionBlockTreeFixedWholeChildSection vertices permutation frame))))

noncomputable def electionRMTRootedFixedFrameGraftRListing {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation) :
    FiniteListing (ElectionRMTRootedFixedFrameGraftR vertices permutation frame) :=
  sigmaListing (electionBlockTreeFixedGraftListing vertices permutation frame) (fun graft=>
    electionRMTActualGraphOnlyFixedRListing (subtypeListing vertices frame.physical.base)
      (electionRMTOriginalPhysicalFixedGraphIso _ (electionRMTRootedIndependentBaseFixedGraph vertices permutation ⟨frame,graft⟩)))

noncomputable def electionRMTRootedOriginalFixedMarkedGraphRListing {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) : FiniteListing (ElectionRMTRootedOriginalFixedMarkedGraphR vertices permutation) :=
  sigmaListing (electionBlockTreeOriginalFixedMarkedGraphListing vertices permutation) (fun graph=>
    electionRMTActualGraphOnlyFixedRListing (subtypeListing vertices graph.val.snd.val)
      (electionRMTOriginalPhysicalFixedGraphIso _ (electionRMTRootedOriginalInducedBaseFixedGraph vertices permutation graph)))

noncomputable def electionRMTRootedIndependentFixedMarkedRSourceListing {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) : FiniteListing (ElectionRMTRootedIndependentFixedMarkedRSource vertices permutation) :=
  sigmaListing (electionBlockTreeIndependentFixedPhysicalSourceListing vertices permutation) (fun source=>
    electionRMTActualGraphOnlyFixedRListing (subtypeListing vertices source.fst.physical.base)
      (electionRMTOriginalPhysicalFixedGraphIso _ (electionRMTRootedIndependentBaseFixedGraph vertices permutation source)))

noncomputable def electionRMTRootedIndependentFixedMarkedRFrameLabels {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    LabelIso (ElectionRMTRootedIndependentFixedMarkedRSource vertices permutation)
      (Sigma (ElectionRMTRootedFixedFrameGraftR vertices permutation)) where
  forward data:=⟨data.fst.fst,⟨data.fst.snd,data.snd⟩⟩
  backward data:=⟨⟨data.fst,data.snd.fst⟩,data.snd.snd⟩
  left_inverse:=fun ⟨⟨_,_⟩,_⟩=>rfl
  right_inverse:=fun ⟨_,⟨_,_⟩⟩=>rfl

theorem election_ring_rooted_graft_ENTIRE_EACH_independent_frame_R_count_IS_original_GLOBAL_R_times_ALL_actual_child_returns
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V)
    (frame : ElectionBlockTreeFixedPhysicalFrame permutation) :
    finiteCardinality ⟨electionRMTRootedFixedFrameGraftRListing vertices permutation frame⟩=
      electionRMTNumericGlobalOriginalRCount (actualPermutationNumericProfile (subtypeListing vertices frame.physical.base)
        (electionBlockTreeFixedBasePermutation permutation frame))*
      ((permutationOrbitListing (subtypeListing vertices frame.physical.base)
        (electionBlockTreeFixedBasePermutation permutation frame)).elements.map (fun orbit=>
          finiteCardinality ⟨electionBlockTreeActualFixedReturnedChildListing vertices permutation frame orbit⟩)).prod := by
  let base:=electionRMTOriginalGlobalFixedMarkedRListing (subtypeListing vertices frame.physical.base)
    (electionBlockTreeFixedBasePermutation permutation frame)
  let children:=electionBlockTreeFixedWholeChildSectionListing vertices permutation frame
  let labels:=electionRMTRootedFixedFrameGraftRBaseChildLabels vertices permutation frame
  have count:=cardinality_bijection ⟨electionRMTRootedFixedFrameGraftRListing vertices permutation frame⟩ ⟨productListing base children⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact count.trans ((cardinality_product ⟨base⟩ ⟨children⟩ ⟨productListing base children⟩).trans (by
    rw [election_rmt_original_R_ENTIRE_original_GLOBAL_GRAPH_R_count_IS_explicit_numeric_R_evaluator,
      election_block_tree_fixed_count_ENTIRE_child_SECTION_IS_actual_return_GRAPH_PRODUCT]))

/-- ENTIRE original rooted central-block/R population: ALL actual physical
frames, WHOLE original base/R stock and every genuine returned whole child.
Both independent graph/graft inverses, not a desired grammar, justify the sum. -/
theorem election_ring_rooted_graft_ENTIRE_original_WHOLE_GRAPH_with_actual_BLOCK_R_count_IS_complete_physical_frame_SUM
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    finiteCardinality ⟨electionRMTRootedOriginalFixedMarkedGraphRListing vertices permutation⟩=
      ((electionBlockTreeFixedPhysicalFrameListing vertices permutation).elements.map (fun frame=>
        electionRMTNumericGlobalOriginalRCount (actualPermutationNumericProfile (subtypeListing vertices frame.physical.base)
          (electionBlockTreeFixedBasePermutation permutation frame))*
        ((permutationOrbitListing (subtypeListing vertices frame.physical.base)
          (electionBlockTreeFixedBasePermutation permutation frame)).elements.map (fun orbit=>
            finiteCardinality ⟨electionBlockTreeActualFixedReturnedChildListing vertices permutation frame orbit⟩)).prod)).sum := by
  let original:=electionRMTRootedOriginalFixedMarkedGraphRListing vertices permutation
  let sources:=electionRMTRootedIndependentFixedMarkedRSourceListing vertices permutation
  let frames:=electionBlockTreeFixedPhysicalFrameListing vertices permutation
  let stocks:=electionRMTRootedFixedFrameGraftRListing vertices permutation
  let graphLabels:=electionRMTRootedWholeOriginalFixedMarkedRSourceLabels vertices permutation
  let frameLabels:=electionRMTRootedIndependentFixedMarkedRFrameLabels vertices permutation
  have originalCount:=cardinality_bijection ⟨sources⟩ ⟨original⟩
    graphLabels.forward graphLabels.backward graphLabels.left_inverse graphLabels.right_inverse
  have frameCount:=cardinality_bijection ⟨sources⟩ ⟨sigmaListing frames stocks⟩
    frameLabels.forward frameLabels.backward frameLabels.left_inverse frameLabels.right_inverse
  refine originalCount.symm.trans (frameCount.trans ((cardinality_sigma frames (fun frame=>⟨stocks frame⟩) ⟨sigmaListing frames stocks⟩).trans ?_))
  apply congrArg List.sum
  apply List.map_congr_left
  intro frame _
  exact election_ring_rooted_graft_ENTIRE_EACH_independent_frame_R_count_IS_original_GLOBAL_R_times_ALL_actual_child_returns vertices permutation frame

end ReducibleFlow.Formal


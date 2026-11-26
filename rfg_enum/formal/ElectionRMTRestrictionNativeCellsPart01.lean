module
public import EquivariantElectionSCCAssembly

@[expose] public section

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

universe fr897u

/-- Typed stock transport preserves ALL code data. When its carrier
maps are the actual same-stock restriction, literal HEq fixedness is
EXACTLY ordinary equality under that restriction, for ANY code action. -/
theorem election_rmt_same_stock_ENTIRE_typed_code_action_fixed_IFF {U : Type}
    (family : Type→Type fr897u)
    (action : {A B : Type}→LabelIso A B→family A→family B)
    (P Q : U→Prop) (same : Q=P) (labels : LabelIso {v : U // P v} {v : U // Q v})
    (inside : LabelIso {v : U // P v} {v : U // P v})
    (coordinates : ∀ v,(fiberEqualityLabels (fun P : U→Prop => {v : U // P v}) same).forward (labels.forward v)=inside.forward v)
    (code : family {v : U // P v}) :
    HEq (action labels code) code↔action inside code=code := by
  cases same
  have equality : labels=inside := label_iso_ext (fun v => by
    have coordinate := coordinates v
    change labels.forward v=inside.forward v at coordinate
    exact coordinate)
  rw [equality]
  exact ⟨eq_of_heq,heq_of_eq⟩

def electionRMTNativeSelectedInvariantPredicate {U : Type} (permutation : LabelIso U U)
    (selected : ElectionRMTCyclicInvariantMSelected permutation) : InvariantPredicate permutation :=
  ⟨selected.val.val,election_rmt_native_cells_ENTIRE_selected_fixed_ALL_physical_vertices permutation selected⟩

def electionRMTNativeSelectedPermutation {U : Type} (permutation : LabelIso U U)
    (selected : ElectionRMTCyclicInvariantMSelected permutation) : LabelIso {v : U // selected.val.val v} {v : U // selected.val.val v} :=
  invariantSubsetPermutation permutation (electionRMTNativeSelectedInvariantPredicate permutation selected)

def electionRMTNativeComplementPermutation {U : Type} (permutation : LabelIso U U)
    (selected : ElectionRMTCyclicInvariantMSelected permutation) : LabelIso {v : U // ¬selected.val.val v} {v : U // ¬selected.val.val v} :=
  invariantSubsetPermutation permutation (complementInvariantPredicate permutation (electionRMTNativeSelectedInvariantPredicate permutation selected))

theorem election_rmt_same_stock_ENTIRE_selected_RAW_ring_fixed_IFF_actual_restriction {U : Type}
    (permutation : LabelIso U U) (exchange : Bool) (selected : ElectionRMTCyclicInvariantMSelected permutation)
    (ring : ElectionRMTRingCode {v : U // selected.val.val v}) :
    HEq (electionRMTRingCodeAction exchange (electionRMTCyclicPredicateFiberLabels permutation selected.val.val) ring) ring↔
      electionRMTRingCodeAction exchange (electionRMTNativeSelectedPermutation permutation selected) ring=ring := by
  let same : (fun v => selected.val.val (permutation.backward v))=selected.val.val := congrArg Subtype.val selected.property.1
  apply election_rmt_same_stock_ENTIRE_typed_code_action_fixed_IFF ElectionRMTRingCode
    (fun {A B} labels code => electionRMTRingCodeAction exchange labels code)
    selected.val.val (fun v => selected.val.val (permutation.backward v)) same
    (electionRMTCyclicPredicateFiberLabels permutation selected.val.val)
    (electionRMTNativeSelectedPermutation permutation selected) _ ring
  intro v
  apply Subtype.ext
  exact predicate_fiber_equality_value (fun v (P : U→Prop) => P v) same _

theorem election_rmt_same_stock_ENTIRE_complement_RAW_Gamma_fixed_IFF_actual_restriction {U : Type}
    (permutation : LabelIso U U) (exchange : Bool) (selected : ElectionRMTCyclicInvariantMSelected permutation)
    (gamma : ElectionRMTParallelCode {v : U // ¬selected.val.val v}) :
    HEq (electionRMTParallelCodeAction exchange (electionRMTCyclicPredicateFiberLabels permutation (fun v => ¬selected.val.val v)) gamma) gamma↔
      electionRMTParallelCodeAction exchange (electionRMTNativeComplementPermutation permutation selected) gamma=gamma := by
  let same : (fun v => ¬selected.val.val (permutation.backward v))=(fun v => ¬selected.val.val v) :=
    congrArg (fun P : U→Prop => fun v => ¬P v) (congrArg Subtype.val selected.property.1)
  apply election_rmt_same_stock_ENTIRE_typed_code_action_fixed_IFF ElectionRMTParallelCode
    (fun {A B} labels code => electionRMTParallelCodeAction exchange labels code)
    (fun v => ¬selected.val.val v) (fun v => ¬selected.val.val (permutation.backward v)) same
    (electionRMTCyclicPredicateFiberLabels permutation (fun v => ¬selected.val.val v))
    (electionRMTNativeComplementPermutation permutation selected) _ gamma
  intro v
  apply Subtype.ext
  exact predicate_fiber_equality_value (fun v (P : U→Prop) => P v) same _

/-- Full fixed R-word code on its SAME actual selected stock. -/
abbrev ElectionRMTSameStockNativeRingCell {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) (degree : Nat)
    (selected : ElectionRMTCyclicInvariantMSelected permutation) (state : ElectionOriginalBlockFiniteState) :=
  {ring : ElectionRMTRingCode {v : U // selected.val.val v} //
    (electionRMTRingBoundaryWord ring).length=degree ∧
    electionRMTRingCodeAction exchange (electionRMTNativeSelectedPermutation permutation selected) ring=ring ∧
    electionRMTRingCodeNative (subtypeListing vertices selected.val.val) ring=state}

/-- Full fixed closing Gamma code on its SAME actual complement stock. -/
abbrev ElectionRMTSameStockNativeGammaCell {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool)
    (selected : ElectionRMTCyclicInvariantMSelected permutation) (state : ElectionOriginalBlockFiniteState) :=
  {gamma : ElectionRMTParallelCode {v : U // ¬selected.val.val v} //
    electionRMTParallelCodeAction exchange (electionRMTNativeComplementPermutation permutation selected) gamma=gamma ∧
    electionRMTParallelCodeNative (subtypeListing vertices (fun v => ¬selected.val.val v)) gamma=state}

def electionRMTNativeRingSameStockCellLabels {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) (degree : Nat)
    (selected : ElectionRMTCyclicInvariantMSelected permutation) (state : ElectionOriginalBlockFiniteState) :
    LabelIso (ElectionRMTNativeFixedRingCell vertices permutation exchange degree selected state)
      (ElectionRMTSameStockNativeRingCell vertices permutation exchange degree selected state) where
  forward ring := ⟨ring.val,ring.property.1,
    (election_rmt_same_stock_ENTIRE_selected_RAW_ring_fixed_IFF_actual_restriction permutation exchange selected ring.val).mp ring.property.2.1,ring.property.2.2⟩
  backward ring := ⟨ring.val,ring.property.1,
    (election_rmt_same_stock_ENTIRE_selected_RAW_ring_fixed_IFF_actual_restriction permutation exchange selected ring.val).mpr ring.property.2.1,ring.property.2.2⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

def electionRMTNativeGammaSameStockCellLabels {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool)
    (selected : ElectionRMTCyclicInvariantMSelected permutation) (state : ElectionOriginalBlockFiniteState) :
    LabelIso (ElectionRMTNativeFixedClosingGammaCell vertices permutation exchange selected state)
      (ElectionRMTSameStockNativeGammaCell vertices permutation exchange selected state) where
  forward gamma := ⟨gamma.val,
    (election_rmt_same_stock_ENTIRE_complement_RAW_Gamma_fixed_IFF_actual_restriction permutation exchange selected gamma.val).mp gamma.property.1,gamma.property.2⟩
  backward gamma := ⟨gamma.val,
    (election_rmt_same_stock_ENTIRE_complement_RAW_Gamma_fixed_IFF_actual_restriction permutation exchange selected gamma.val).mpr gamma.property.1,gamma.property.2⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

noncomputable def electionRMTSameStockNativeRingCellListing {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) (degree : Nat)
    (selected : ElectionRMTCyclicInvariantMSelected permutation) (state : ElectionOriginalBlockFiniteState) :
    FiniteListing (ElectionRMTSameStockNativeRingCell vertices permutation exchange degree selected state) :=
  subtypeListing (electionRMTAllRawRingCodeListing (subtypeListing vertices selected.val.val)) _

noncomputable def electionRMTSameStockNativeGammaCellListing {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool)
    (selected : ElectionRMTCyclicInvariantMSelected permutation) (state : ElectionOriginalBlockFiniteState) :
    FiniteListing (ElectionRMTSameStockNativeGammaCell vertices permutation exchange selected state) :=
  subtypeListing (electionRMTAllRawParallelCodeListing (subtypeListing vertices (fun v => ¬selected.val.val v))) _

theorem election_rmt_same_stock_ENTIRE_ring_native_cell_count {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) (degree : Nat)
    (selected : ElectionRMTCyclicInvariantMSelected permutation) (state : ElectionOriginalBlockFiniteState) :
    (electionRMTNativeFixedRingCellListing vertices permutation exchange degree selected state).elements.length=
      (electionRMTSameStockNativeRingCellListing vertices permutation exchange degree selected state).elements.length := by
  let labels := electionRMTNativeRingSameStockCellLabels vertices permutation exchange degree selected state
  exact bijection_listing_length _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

theorem election_rmt_same_stock_ENTIRE_Gamma_native_cell_count {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool)
    (selected : ElectionRMTCyclicInvariantMSelected permutation) (state : ElectionOriginalBlockFiniteState) :
    (electionRMTNativeFixedClosingGammaCellListing vertices permutation exchange selected state).elements.length=
      (electionRMTSameStockNativeGammaCellListing vertices permutation exchange selected state).elements.length := by
  let labels := electionRMTNativeGammaSameStockCellLabels vertices permutation exchange selected state
  exact bijection_listing_length _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

abbrev ElectionRMTSameStockNativeConvolutionStock {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) (degree : Nat) :=
  Sigma (fun selected : ElectionRMTCyclicInvariantMSelected permutation =>
    Sigma (fun states : ElectionRMTClosingNativeAcceptedPair =>
      (ElectionRMTSameStockNativeRingCell vertices permutation exchange degree selected states.val.fst)×
      (ElectionRMTSameStockNativeGammaCell vertices permutation exchange selected states.val.snd)))

/-- BOTH independent convolution-cell maps use the ACTUAL selected and
complement restriction permutations and preserve every complete code. -/
def electionRMTNativeConvolutionSameStockLabels {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) (degree : Nat) :
    LabelIso (ElectionRMTNativeClosingConvolutionStock vertices permutation exchange degree)
      (ElectionRMTSameStockNativeConvolutionStock vertices permutation exchange degree) :=
  fiberwiseLabelIso (fun selected => fiberwiseLabelIso (fun states =>
    electionSectorProductLabels (electionRMTNativeRingSameStockCellLabels vertices permutation exchange degree selected states.val.fst)
      (electionRMTNativeGammaSameStockCellLabels vertices permutation exchange selected states.val.snd)))

noncomputable def electionRMTSameStockNativeConvolutionCount {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) (degree : Nat) : Nat :=
  ((electionRMTCyclicInvariantMSelectedListing vertices permutation).elements.map (fun selected =>
    (electionRMTClosingNativeAcceptedPairListing.elements.map (fun states =>
      (electionRMTSameStockNativeRingCellListing vertices permutation exchange degree selected states.val.fst).elements.length*
      (electionRMTSameStockNativeGammaCellListing vertices permutation exchange selected states.val.snd).elements.length)).sum)).sum

theorem election_rmt_same_stock_ENTIRE_NATIVE_convolution_count_EXACT {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) (degree : Nat) :
    electionRMTNativeClosingConvolutionCount vertices permutation exchange degree=
      electionRMTSameStockNativeConvolutionCount vertices permutation exchange degree := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  apply congrArg List.sum
  apply List.map_congr_left
  intro states _
  rw [election_rmt_same_stock_ENTIRE_ring_native_cell_count,election_rmt_same_stock_ENTIRE_Gamma_native_cell_count]

/-- Complete actual irreducible graph/native fiber, including ALL flags
and native states. The final parent acceptance is kept at the caller. -/
abbrev ElectionRMTActualFixedGammaNativeGraphCell {U : Type} (permutation : LabelIso U U)
    (exchange : Bool) (state : ElectionOriginalBlockFiniteState) :=
  {factor : ElectionSPTerminalIrreducibleFactor U //
    transportedRelation (electionSPPhysicalPoleActionLabels exchange permutation) factor.val=factor.val ∧
    electionOriginalBlockFiniteCode factor.val (Sum.inl 0) (Sum.inl 1)=state}

noncomputable def electionRMTActualFixedGammaNativeGraphCellListing {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) (state : ElectionOriginalBlockFiniteState) :
    FiniteListing (ElectionRMTActualFixedGammaNativeGraphCell permutation exchange state) :=
  subtypeListing (electionSPSeriesIrreducibleFactorListing vertices) _

/-- BOTH same-stock COMPLETE Gamma / actual irreducible-graph native
cell maps. Fixedness is of the WHOLE object, not only its native state. -/
noncomputable def electionRMTSameStockGammaActualNativeGraphLabels {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) (state : ElectionOriginalBlockFiniteState) :
    LabelIso {code : ElectionRMTParallelCode U // electionRMTParallelCodeAction exchange permutation code=code ∧
      electionRMTParallelCodeNative vertices code=state}
      (ElectionRMTActualFixedGammaNativeGraphCell permutation exchange state) :=
  restrictedLabelIso (electionRMTWholeParallelFactorCodeLabels vertices).symm _ _ (fun code =>
    and_congr (election_rmt_action_ENTIRE_parallel_code_fixed_IFF_actual_GRAPH vertices permutation exchange code)
      (Iff.of_eq (congrArg (fun native => native=state)
        (election_rmt_recursive_ENTIRE_parallel_code_native_SAME_actual_graph vertices code))))

/-- Exact native closing-Gamma cell count on its actual complement;
all physical graphs and real flags are retained by BOTH maps. -/
theorem election_rmt_same_stock_ENTIRE_closing_Gamma_count_IS_actual_NATIVE_graph_cell {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (exchange : Bool)
    (selected : ElectionRMTCyclicInvariantMSelected permutation) (state : ElectionOriginalBlockFiniteState) :
    (electionRMTSameStockNativeGammaCellListing vertices permutation exchange selected state).elements.length=
      (electionRMTActualFixedGammaNativeGraphCellListing (subtypeListing vertices (fun v => ¬selected.val.val v))
        (electionRMTNativeComplementPermutation permutation selected) exchange state).elements.length := by
  let labels := electionRMTSameStockGammaActualNativeGraphLabels (subtypeListing vertices (fun v => ¬selected.val.val v))
    (electionRMTNativeComplementPermutation permutation selected) exchange state
  exact bijection_listing_length _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

noncomputable def electionRMTActualRMSameStockNativeFrameSum {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (exchange : Bool) (degree : Nat) : Nat :=
  ((electionRMTPhysicalFixedMPoleFrameListing vertices permutation exchange).elements.map (fun frame =>
    electionRMTSameStockNativeConvolutionCount (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd)
      (electionRMTPhysicalFixedMSurvivorPermutation permutation exchange frame) exchange degree)).sum

theorem election_rmt_same_stock_ENTIRE_actual_NATIVE_FRAME_SUM_EXACT {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (exchange : Bool) (degree : Nat) :
    electionRMTActualRMNativeConvolutionFrameSum vertices permutation exchange degree=
      electionRMTActualRMSameStockNativeFrameSum vertices permutation exchange degree := by
  exact congrArg List.sum (List.map_congr_left (fun frame _ =>
    election_rmt_same_stock_ENTIRE_NATIVE_convolution_count_EXACT (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd)
      (electionRMTPhysicalFixedMSurvivorPermutation permutation exchange frame) exchange degree)
    (l := (electionRMTPhysicalFixedMPoleFrameListing vertices permutation exchange).elements))

/-- Exact ALL-order ORIGINAL Euler RM native convolution using the
ACTUAL same-stock restriction permutations in EVERY factor. -/
theorem election_rmt_same_stock_ENTIRE_BOTH_NATIVE_FRAME_SUMS_IS_TWO_original_GRAPH_EULER_RM {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) :
    electionRMTActualRMSameStockNativeFrameSum vertices permutation false degree+
      electionRMTActualRMSameStockNativeFrameSum vertices permutation true degree=
      2*finiteCardinality ⟨electionRMTOriginalGlobalFixedRMDegreeListing vertices permutation degree⟩ := by
  rw [←election_rmt_same_stock_ENTIRE_actual_NATIVE_FRAME_SUM_EXACT vertices permutation false degree,
    ←election_rmt_same_stock_ENTIRE_actual_NATIVE_FRAME_SUM_EXACT vertices permutation true degree]
  exact election_rmt_native_cells_ENTIRE_BOTH_NATIVE_CONVOLUTION_FRAME_SUMS_IS_TWO_original_GRAPH_EULER_RM vertices permutation degree

/-- BOTH original graph/RM/orientation maps to complete native code
cells fixed on their SAME actual stocks by the DERIVED restrictions. -/
noncomputable def electionRMTGlobalActualRMSameStockNativeCellLabels {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (degree : Nat) :
    LabelIso ((ElectionRMTOriginalGlobalFixedRMDegree vertices permutation degree)×Bool)
      (Sigma (fun exchange : Bool => Sigma (fun frame : ElectionRMTPhysicalFixedMPoleFrame permutation exchange =>
        ElectionRMTSameStockNativeConvolutionStock (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd)
          (electionRMTPhysicalFixedMSurvivorPermutation permutation exchange frame) exchange degree))) :=
  (electionRMTGlobalActualRMNativeCellLabels vertices permutation degree).trans
    (fiberwiseLabelIso (fun exchange => fiberwiseLabelIso (fun frame =>
      electionRMTNativeConvolutionSameStockLabels (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd)
        (electionRMTPhysicalFixedMSurvivorPermutation permutation exchange frame) exchange degree)))

theorem election_rmt_same_stock_ENTIRE_FINAL_original_actual_RM_BACKWARD_FULL_native {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat)
    (factors : Sigma (fun exchange : Bool => Sigma (fun frame : ElectionRMTPhysicalFixedMPoleFrame permutation exchange =>
      ElectionRMTSameStockNativeConvolutionStock (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd)
        (electionRMTPhysicalFixedMSurvivorPermutation permutation exchange frame) exchange degree))) :
    let data := (electionRMTGlobalActualRMSameStockNativeCellLabels vertices permutation degree).backward factors
    electionOriginalBlockFiniteCode data.fst.fst.val.val factors.snd.fst.val.val.fst factors.snd.fst.val.val.snd=
      electionOriginalExecutableGlueState false factors.snd.snd.snd.fst.val.fst factors.snd.snd.snd.fst.val.snd := by
  let previous := (fiberwiseLabelIso (fun exchange => fiberwiseLabelIso (fun frame =>
    electionRMTNativeConvolutionSameStockLabels (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd)
      (electionRMTPhysicalFixedMSurvivorPermutation permutation exchange frame) exchange degree))).backward factors
  have caller : (electionRMTGlobalActualRMSameStockNativeCellLabels vertices permutation degree).backward factors=
      (electionRMTGlobalActualRMNativeCellLabels vertices permutation degree).backward previous := rfl
  have pins : previous.snd.fst.val.val=factors.snd.fst.val.val := rfl
  have states : previous.snd.snd.snd.fst.val=factors.snd.snd.snd.fst.val := rfl
  have native := election_rmt_native_cells_ENTIRE_FINAL_original_actual_RM_BACKWARD_FULL_native vertices permutation degree previous
  have graph := congrArg (fun data : (ElectionRMTOriginalGlobalFixedRMDegree vertices permutation degree)×Bool =>
    electionOriginalBlockFiniteCode data.fst.fst.val.val factors.snd.fst.val.val.fst factors.snd.fst.val.val.snd) caller
  have atPins := congrArg (fun pair : V×V => electionOriginalBlockFiniteCode
    ((electionRMTGlobalActualRMNativeCellLabels vertices permutation degree).backward previous).fst.fst.val.val pair.fst pair.snd) pins.symm
  have atStates := congrArg (fun pair : ElectionOriginalBlockFiniteState×ElectionOriginalBlockFiniteState =>
    electionOriginalExecutableGlueState false pair.fst pair.snd) states
  exact graph.trans (atPins.trans (native.trans atStates))

theorem election_rmt_same_stock_ENTIRE_FINAL_original_actual_RM_FORWARD_FULL_native {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat)
    (data : (ElectionRMTOriginalGlobalFixedRMDegree vertices permutation degree)×Bool) :
    let factors := (electionRMTGlobalActualRMSameStockNativeCellLabels vertices permutation degree).forward data
    electionOriginalBlockFiniteCode data.fst.fst.val.val factors.snd.fst.val.val.fst factors.snd.fst.val.val.snd=
      electionOriginalExecutableGlueState false factors.snd.snd.snd.fst.val.fst factors.snd.snd.snd.fst.val.snd := by
  have native := election_rmt_same_stock_ENTIRE_FINAL_original_actual_RM_BACKWARD_FULL_native vertices permutation degree
    ((electionRMTGlobalActualRMSameStockNativeCellLabels vertices permutation degree).forward data)
  dsimp only at native ⊢
  rw [(electionRMTGlobalActualRMSameStockNativeCellLabels vertices permutation degree).left_inverse data] at native
  exact native

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

abbrev ElectionRMTOpenFixedRingNative {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) (state : ElectionOriginalBlockFiniteState) :=
  {ring : ElectionRMTRingCode U // electionRMTRingCodeAction exchange permutation ring=ring ∧
    electionRMTRingCodeNative vertices ring=state}

abbrev ElectionRMTOpenActualFixedBranchNative {U : Type} (permutation : LabelIso U U)
    (exchange : Bool) (state : ElectionOriginalBlockFiniteState) :=
  {graph : {graph : {G : Sum (Fin 2) U→Sum (Fin 2) U→Prop // ElectionSPActualNonemptyParallelBranch G} //
      transportedRelation (electionSPPhysicalPoleActionLabels exchange permutation) graph.val=graph.val} //
    electionOriginalBlockFiniteCode graph.val.val (Sum.inl 0) (Sum.inl 1)=state}

/-- BOTH entire fixed R-code/actual branch GRAPH native-fiber maps.
No local acceptance, reference edge or desired grammar is assumed. -/
noncomputable def electionRMTOpenRingActualBranchNativeLabels {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) (state : ElectionOriginalBlockFiniteState) :
    LabelIso (ElectionRMTOpenFixedRingNative vertices permutation exchange state)
      (ElectionRMTOpenActualFixedBranchNative permutation exchange state) :=
  (restrictedLabelIso (electionRMTWholeActualBranchGraphRingCodeLabels vertices).symm
    (fun ring => electionRMTRingCodeAction exchange permutation ring=ring ∧ electionRMTRingCodeNative vertices ring=state)
    (fun graph => transportedRelation (electionSPPhysicalPoleActionLabels exchange permutation) graph.val=graph.val ∧
      electionOriginalBlockFiniteCode graph.val (Sum.inl 0) (Sum.inl 1)=state)
    (fun ring => and_congr (election_rmt_action_ENTIRE_ring_code_fixed_IFF_actual_GRAPH vertices permutation exchange ring)
      (Iff.of_eq (congrArg (fun native => native=state)
        ((election_rmt_recursive_ENTIRE_ring_code_native_SAME_actual_spine vertices ring).trans
          (election_sp_concat_ENTIRE_ALL_raw_spine_native_SAME_graph _)))))).trans
    (show LabelIso
      {graph : {G : Sum (Fin 2) U→Sum (Fin 2) U→Prop // ElectionSPActualNonemptyParallelBranch G} //
        transportedRelation (electionSPPhysicalPoleActionLabels exchange permutation) graph.val=graph.val ∧
        electionOriginalBlockFiniteCode graph.val (Sum.inl 0) (Sum.inl 1)=state}
      (ElectionRMTOpenActualFixedBranchNative permutation exchange state) from
      {forward graph := ⟨⟨graph.val,graph.property.1⟩,graph.property.2⟩
       backward graph := ⟨graph.val.val,graph.val.property,graph.property⟩
       left_inverse _ := rfl
       right_inverse _ := rfl})

theorem election_rmt_open_Gamma_ENTIRE_R_degree_IS_ALL_open_slots_PLUS_ONE {U : Type}
    (vertices : FiniteListing U) (ring : ElectionRMTRingCode U) :
    (electionRMTRingBoundaryWord ring).length=(electionRMTRingCodeNativeWord vertices ring).length+1 := by
  cases ring with
  | node allocation positive children =>
    have slots := election_sp_allocation_ENTIRE_factor_count_is_joint_count_PLUS_ONE allocation
    change (electionSPSeriesAllocationIndexWord allocation).length=(electionSPSeriesAllocationJointWord allocation).length+1 at slots
    simp only [electionRMTRingBoundaryWord,electionRMTRingCodeNativeWord,List.length_map]
    rw [election_rmt_port_ENTIRE_boundary_word_exact_original_joint_word]
    simp only [List.length_cons,List.length_append,List.length_map,List.length_nil]
    omega

theorem election_rmt_open_Gamma_ENTIRE_R_degree_IS_actual_spine_slot_count {U : Type}
    (vertices : FiniteListing U) (ring : ElectionRMTRingCode U) :
    (electionRMTRingBoundaryWord ring).length=
      (electionSPSeriesSpineFactorWord (electionRMTRingCodeSpine vertices ring).val).length+1 := by
  rw [election_rmt_open_Gamma_ENTIRE_R_degree_IS_ALL_open_slots_PLUS_ONE,
    election_rmt_action_ENTIRE_ring_code_COMPLETE_native_word_IS_actual]

/-- Actual whole graph equality fixes the ENTIRE raw spine, so slot
count is read from the actual allocation, never from a native-state key. -/
theorem election_rmt_open_Gamma_ENTIRE_graph_allocation_DERIVES_genuine_R_degree {U : Type}
    (vertices : FiniteListing U)
    (graph : {G : Sum (Fin 2) U→Sum (Fin 2) U→Prop // ElectionSPActualNonemptyParallelBranch G})
    (allocation : ElectionSPOrderedSeriesAllocation U) (factors : ElectionSPSeriesAllocationFactors allocation)
    (same : graph.val=electionSPPhysicalSeriesSpineEvaluate (electionSPSeriesAllocationBuild allocation factors)) :
    (electionRMTRingBoundaryWord ((electionRMTWholeActualBranchGraphRingCodeLabels vertices).forward graph)).length=
      (electionSPSeriesAllocationIndexWord allocation).length+1 := by
  let code := (electionRMTWholeActualBranchGraphRingCodeLabels vertices).forward graph
  have recovered : electionSPPhysicalSeriesSpineEvaluate (electionRMTRingCodeSpine vertices code).val=graph.val :=
    congrArg Subtype.val ((electionRMTWholeActualBranchGraphRingCodeLabels vertices).left_inverse graph)
  have spines : (electionRMTRingCodeSpine vertices code).val=electionSPSeriesAllocationBuild allocation factors :=
    label_iso_backward_injective (electionSPRawPhysicalSeriesSpineLabels vertices) (Subtype.ext (recovered.trans same))
  have word := congrArg List.length (election_sp_allocation_ENTIRE_actual_ALL_factor_native_word allocation factors)
  change (electionSPSeriesSpineFactorWord (electionSPSeriesAllocationBuild allocation factors)).length=
    (List.map (fun i => electionOriginalBlockFiniteCode (factors i).val (Sum.inl 0) (Sum.inl 1)) (electionSPSeriesAllocationIndexWord allocation)).length at word
  rw [List.length_map] at word
  exact (election_rmt_open_Gamma_ENTIRE_R_degree_IS_actual_spine_slot_count vertices code).trans
    ((congrArg (fun spine => (electionSPSeriesSpineFactorWord spine).length+1) spines).trans (congrArg (fun size => size+1) word))

noncomputable def electionRMTOpenOrdinaryNativeProductLabels {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (state : ElectionOriginalBlockFiniteState) :
    LabelIso (ElectionRMTOpenFixedRingNative vertices permutation false state)
      (ElectionSPIndependentFixedFactorNativeData vertices permutation state) :=
  (electionRMTOpenRingActualBranchNativeLabels vertices permutation false state).trans
    (electionSPActualFixedBranchNativeFactorProductLabels vertices permutation state)

noncomputable def electionRMTOpenReversingNativeProductLabels {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (state : ElectionOriginalBlockFiniteState) :
    LabelIso (ElectionRMTOpenFixedRingNative vertices permutation true state)
      (ElectionSPReversingReturnedNativeInventoryData vertices permutation state) :=
  (electionRMTOpenRingActualBranchNativeLabels vertices permutation true state).trans
    (electionSPActualReversedNativeReturnFactorProductLabels vertices permutation state)

theorem election_rmt_open_Gamma_ENTIRE_ordinary_product_inverse_retains_actual_allocation {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (state : ElectionOriginalBlockFiniteState)
    (data : ElectionSPIndependentFixedFactorNativeData vertices permutation state) :
    ∃ factors : ElectionSPSeriesAllocationFactors data.fst.val.val,
      ((electionSPActualFixedBranchNativeFactorProductLabels vertices permutation state).backward data).val.val.val=
        electionSPPhysicalSeriesSpineEvaluate (electionSPSeriesAllocationBuild data.fst.val.val factors) := by
  exact ⟨_,rfl⟩

theorem election_rmt_open_Gamma_ENTIRE_reversing_return_product_inverse_retains_actual_allocation {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (state : ElectionOriginalBlockFiniteState)
    (data : ElectionSPReversingReturnedNativeInventoryData vertices permutation state) :
    ∃ factors : ElectionSPSeriesAllocationFactors data.fst.val.val,
      ((electionSPActualReversedNativeReturnFactorProductLabels vertices permutation state).backward data).val.val.val=
        electionSPPhysicalSeriesSpineEvaluate (electionSPSeriesAllocationBuild data.fst.val.val factors) := by
  exact ⟨_,rfl⟩

theorem election_rmt_open_Gamma_ENTIRE_ordinary_product_inverse_GENUINE_degree {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (state : ElectionOriginalBlockFiniteState)
    (data : ElectionSPIndependentFixedFactorNativeData vertices permutation state) :
    (electionRMTRingBoundaryWord ((electionRMTOpenOrdinaryNativeProductLabels vertices permutation state).backward data).val).length=
      (electionSPSeriesAllocationIndexWord data.fst.val.val).length+1 := by
  obtain ⟨factors,same⟩ := election_rmt_open_Gamma_ENTIRE_ordinary_product_inverse_retains_actual_allocation vertices permutation state data
  exact election_rmt_open_Gamma_ENTIRE_graph_allocation_DERIVES_genuine_R_degree vertices
    ((electionSPActualFixedBranchNativeFactorProductLabels vertices permutation state).backward data).val.val
    data.fst.val.val factors same

theorem election_rmt_open_Gamma_ENTIRE_reversing_return_product_inverse_GENUINE_degree {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (state : ElectionOriginalBlockFiniteState)
    (data : ElectionSPReversingReturnedNativeInventoryData vertices permutation state) :
    (electionRMTRingBoundaryWord ((electionRMTOpenReversingNativeProductLabels vertices permutation state).backward data).val).length=
      (electionSPSeriesAllocationIndexWord data.fst.val.val).length+1 := by
  obtain ⟨factors,same⟩ := election_rmt_open_Gamma_ENTIRE_reversing_return_product_inverse_retains_actual_allocation vertices permutation state data
  exact election_rmt_open_Gamma_ENTIRE_graph_allocation_DERIVES_genuine_R_degree vertices
    ((electionSPActualReversedNativeReturnFactorProductLabels vertices permutation state).backward data).val.val
    data.fst.val.val factors same


abbrev ElectionRMTOpenFixedRingDegreeNative {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) (degree : Nat) (state : ElectionOriginalBlockFiniteState) :=
  {ring : ElectionRMTRingCode U // (electionRMTRingBoundaryWord ring).length=degree ∧
    electionRMTRingCodeAction exchange permutation ring=ring ∧ electionRMTRingCodeNative vertices ring=state}

universe fr898u fr898v

def electionRMTOpenDegreeSigmaLabels {A : Type fr898u} {B : A→Type fr898v} (predicate : A→Prop) :
    LabelIso {data : Sigma B // predicate data.fst} (Sigma (fun a : {a : A // predicate a} => B a.val)) where
  forward data := ⟨⟨data.val.fst,data.property⟩,data.val.snd⟩
  backward data := ⟨⟨data.fst.val,data.snd⟩,data.fst.property⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

def electionRMTOpenRingDegreeFiberLabels {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) (degree : Nat) (state : ElectionOriginalBlockFiniteState) :
    LabelIso (ElectionRMTOpenFixedRingDegreeNative vertices permutation exchange degree state)
      {ring : ElectionRMTOpenFixedRingNative vertices permutation exchange state //
        (electionRMTRingBoundaryWord ring.val).length=degree} where
  forward ring := ⟨⟨ring.val,ring.property.2⟩,ring.property.1⟩
  backward ring := ⟨ring.val.val,ring.property,ring.val.property⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

abbrev ElectionRMTOpenOrdinaryDegreeAllocation {U : Type} (permutation : LabelIso U U) (degree : Nat) :=
  {allocation : ElectionSPInvariantNonemptySeriesAllocation permutation //
    (electionSPSeriesAllocationIndexWord allocation.val.val).length+1=degree}

abbrev ElectionRMTOpenReversingDegreeAllocation {U : Type} (permutation : LabelIso U U) (degree : Nat) :=
  {allocation : ElectionSPReversingNonemptyAllocation permutation //
    (electionSPSeriesAllocationIndexWord allocation.val.val).length+1=degree}

abbrev ElectionRMTOpenOrdinaryDegreeNativeData {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (degree : Nat) (state : ElectionOriginalBlockFiniteState) :=
  Sigma (fun allocation : ElectionRMTOpenOrdinaryDegreeAllocation permutation degree =>
    Sigma (fun codes : ElectionSPSeriesAllocationNativeCodes allocation.val.val.val state =>
      (i : ElectionSPSeriesAllocationIndex allocation.val.val.val)→
        {factor : ElectionSPInvariantAllocationFixedFactor permutation allocation.val.val i //
          electionSPInvariantFixedFactorFiniteNative vertices permutation allocation.val.val i factor=codes.val i}))

abbrev ElectionRMTOpenReversingDegreeNativeData {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (degree : Nat) (state : ElectionOriginalBlockFiniteState) :=
  Sigma (fun allocation : ElectionRMTOpenReversingDegreeAllocation permutation degree =>
    Sigma (fun codes : ElectionSPReversingReturnNativeCodes permutation allocation.val.val state =>
      (orbit : ElectionSPReversingFactorOrbit permutation allocation.val.val)→
        {graph : ElectionSPReversingReturnedFactorGraph permutation allocation.val.val orbit //
          electionSPReversingReturnedFactorFiniteNative vertices permutation allocation.val.val orbit graph=codes.val orbit}))

/-- BOTH ordinary-pole R-code/actual allocation/ALL-slot GRAPH native
maps at the genuine original R degree. -/
noncomputable def electionRMTOpenOrdinaryDegreeNativeProductLabels {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (degree : Nat) (state : ElectionOriginalBlockFiniteState) :
    LabelIso (ElectionRMTOpenFixedRingDegreeNative vertices permutation false degree state)
      (ElectionRMTOpenOrdinaryDegreeNativeData vertices permutation degree state) := by
  let iso := electionRMTOpenOrdinaryNativeProductLabels vertices permutation state
  let restricted := restrictedLabelIso iso
    (fun ring => (electionRMTRingBoundaryWord ring.val).length=degree)
    (fun data => (electionSPSeriesAllocationIndexWord data.fst.val.val).length+1=degree) (by
      intro ring
      have genuine := election_rmt_open_Gamma_ENTIRE_ordinary_product_inverse_GENUINE_degree vertices permutation state (iso.forward ring)
      change (electionRMTRingBoundaryWord (iso.backward (iso.forward ring)).val).length=_ at genuine
      rw [iso.left_inverse] at genuine
      exact Iff.of_eq (congrArg (fun n => n=degree) genuine))
  exact (electionRMTOpenRingDegreeFiberLabels vertices permutation false degree state).trans
    (restricted.trans (electionRMTOpenDegreeSigmaLabels
      (B := fun allocation : ElectionSPInvariantNonemptySeriesAllocation permutation =>
        Sigma (fun codes : ElectionSPSeriesAllocationNativeCodes allocation.val.val state =>
          (i : ElectionSPSeriesAllocationIndex allocation.val.val)→
            {factor : ElectionSPInvariantAllocationFixedFactor permutation allocation.val i //
              electionSPInvariantFixedFactorFiniteNative vertices permutation allocation.val i factor=codes.val i}))
      (fun allocation => (electionSPSeriesAllocationIndexWord allocation.val.val).length+1=degree)))

/-- BOTH pole-exchanged R-code/actual reversing allocation/ALL SINGLE
returned GRAPH native maps at the genuine original R degree. -/
noncomputable def electionRMTOpenReversingDegreeNativeProductLabels {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (degree : Nat) (state : ElectionOriginalBlockFiniteState) :
    LabelIso (ElectionRMTOpenFixedRingDegreeNative vertices permutation true degree state)
      (ElectionRMTOpenReversingDegreeNativeData vertices permutation degree state) := by
  let iso := electionRMTOpenReversingNativeProductLabels vertices permutation state
  let restricted := restrictedLabelIso iso
    (fun ring => (electionRMTRingBoundaryWord ring.val).length=degree)
    (fun data => (electionSPSeriesAllocationIndexWord data.fst.val.val).length+1=degree) (by
      intro ring
      have genuine := election_rmt_open_Gamma_ENTIRE_reversing_return_product_inverse_GENUINE_degree vertices permutation state (iso.forward ring)
      change (electionRMTRingBoundaryWord (iso.backward (iso.forward ring)).val).length=_ at genuine
      rw [iso.left_inverse] at genuine
      exact Iff.of_eq (congrArg (fun n => n=degree) genuine))
  exact (electionRMTOpenRingDegreeFiberLabels vertices permutation true degree state).trans
    (restricted.trans (electionRMTOpenDegreeSigmaLabels
      (B := fun allocation : ElectionSPReversingNonemptyAllocation permutation =>
        Sigma (fun codes : ElectionSPReversingReturnNativeCodes permutation allocation.val state =>
          (orbit : ElectionSPReversingFactorOrbit permutation allocation.val)→
            {graph : ElectionSPReversingReturnedFactorGraph permutation allocation.val orbit //
              electionSPReversingReturnedFactorFiniteNative vertices permutation allocation.val orbit graph=codes.val orbit}))
      (fun allocation => (electionSPSeriesAllocationIndexWord allocation.val.val).length+1=degree)))

noncomputable def electionRMTOpenOrdinaryDegreeAllocationListing {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (degree : Nat) : FiniteListing (ElectionRMTOpenOrdinaryDegreeAllocation permutation degree) :=
  subtypeListing (electionSPInvariantNonemptySeriesAllocationListing vertices permutation) _

noncomputable def electionRMTOpenReversingDegreeAllocationListing {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (degree : Nat) : FiniteListing (ElectionRMTOpenReversingDegreeAllocation permutation degree) :=
  subtypeListing (electionSPReversingNonemptyAllocationListing vertices permutation) _

noncomputable def electionRMTOpenOrdinaryDegreeNativeListing {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (degree : Nat) (state : ElectionOriginalBlockFiniteState) :
    FiniteListing (ElectionRMTOpenOrdinaryDegreeNativeData vertices permutation degree state) :=
  sigmaListing (electionRMTOpenOrdinaryDegreeAllocationListing vertices permutation degree) (fun allocation =>
    sigmaListing (electionSPSeriesAllocationNativeCodesListing allocation.val.val.val state) (fun codes =>
      generalPiListing (electionSPSeriesAllocationIndexListing allocation.val.val.val) (fun i =>
        electionSPInvariantFixedFactorNativeInventoryListing vertices permutation allocation.val.val i (codes.val i))))

noncomputable def electionRMTOpenReversingDegreeNativeListing {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (degree : Nat) (state : ElectionOriginalBlockFiniteState) :
    FiniteListing (ElectionRMTOpenReversingDegreeNativeData vertices permutation degree state) :=
  sigmaListing (electionRMTOpenReversingDegreeAllocationListing vertices permutation degree) (fun allocation =>
    sigmaListing (electionSPReversingReturnNativeCodesListing permutation allocation.val.val state) (fun codes =>
      generalPiListing (electionSPReversingFactorOrbitListing permutation allocation.val.val) (fun orbit =>
        electionSPReversingReturnedFactorNativeInventoryListing vertices permutation allocation.val.val orbit (codes.val orbit))))

noncomputable def electionRMTOpenOrdinaryDegreeNativeSumProduct {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (degree : Nat) (state : ElectionOriginalBlockFiniteState) : Nat :=
  ((electionRMTOpenOrdinaryDegreeAllocationListing vertices permutation degree).elements.map (fun allocation =>
    ((electionSPSeriesAllocationNativeCodesListing allocation.val.val.val state).elements.map (fun codes =>
      ((electionSPSeriesAllocationIndexListing allocation.val.val.val).elements.map (fun i =>
        finiteCardinality ⟨electionSPInvariantFixedFactorNativeInventoryListing vertices permutation allocation.val.val i (codes.val i)⟩)).prod)).sum)).sum

noncomputable def electionRMTOpenReversingDegreeNativeSumProduct {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (degree : Nat) (state : ElectionOriginalBlockFiniteState) : Nat :=
  ((electionRMTOpenReversingDegreeAllocationListing vertices permutation degree).elements.map (fun allocation =>
    ((electionSPReversingReturnNativeCodesListing permutation allocation.val.val state).elements.map (fun codes =>
      ((electionSPReversingFactorOrbitListing permutation allocation.val.val).elements.map (fun orbit =>
        finiteCardinality ⟨electionSPReversingReturnedFactorNativeInventoryListing vertices permutation allocation.val.val orbit (codes.val orbit)⟩)).prod)).sum)).sum

theorem election_rmt_open_Gamma_ENTIRE_ordinary_GENUINE_degree_native_SUM_GRAPH_PRODUCT {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (degree : Nat) (state : ElectionOriginalBlockFiniteState) :
    finiteCardinality ⟨electionRMTOpenOrdinaryDegreeNativeListing vertices permutation degree state⟩=
      electionRMTOpenOrdinaryDegreeNativeSumProduct vertices permutation degree state := by
  rw [cardinality_sigma (electionRMTOpenOrdinaryDegreeAllocationListing vertices permutation degree) (fun allocation =>
    ⟨sigmaListing (electionSPSeriesAllocationNativeCodesListing allocation.val.val.val state) (fun codes =>
      generalPiListing (electionSPSeriesAllocationIndexListing allocation.val.val.val) (fun i =>
        electionSPInvariantFixedFactorNativeInventoryListing vertices permutation allocation.val.val i (codes.val i)))⟩)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro allocation _
  rw [cardinality_sigma (electionSPSeriesAllocationNativeCodesListing allocation.val.val.val state) (fun codes =>
    ⟨generalPiListing (electionSPSeriesAllocationIndexListing allocation.val.val.val) (fun i =>
      electionSPInvariantFixedFactorNativeInventoryListing vertices permutation allocation.val.val i (codes.val i))⟩)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro codes _
  exact cardinality_pi_general (electionSPSeriesAllocationIndexListing allocation.val.val.val)
    (fun i => ⟨electionSPInvariantFixedFactorNativeInventoryListing vertices permutation allocation.val.val i (codes.val i)⟩) _

theorem election_rmt_open_Gamma_ENTIRE_reversing_GENUINE_degree_native_SUM_RETURNED_GRAPH_PRODUCT {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (degree : Nat) (state : ElectionOriginalBlockFiniteState) :
    finiteCardinality ⟨electionRMTOpenReversingDegreeNativeListing vertices permutation degree state⟩=
      electionRMTOpenReversingDegreeNativeSumProduct vertices permutation degree state := by
  rw [cardinality_sigma (electionRMTOpenReversingDegreeAllocationListing vertices permutation degree) (fun allocation =>
    ⟨sigmaListing (electionSPReversingReturnNativeCodesListing permutation allocation.val.val state) (fun codes =>
      generalPiListing (electionSPReversingFactorOrbitListing permutation allocation.val.val) (fun orbit =>
        electionSPReversingReturnedFactorNativeInventoryListing vertices permutation allocation.val.val orbit (codes.val orbit)))⟩)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro allocation _
  rw [cardinality_sigma (electionSPReversingReturnNativeCodesListing permutation allocation.val.val state) (fun codes =>
    ⟨generalPiListing (electionSPReversingFactorOrbitListing permutation allocation.val.val) (fun orbit =>
      electionSPReversingReturnedFactorNativeInventoryListing vertices permutation allocation.val.val orbit (codes.val orbit))⟩)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro codes _
  exact cardinality_pi_general (electionSPReversingFactorOrbitListing permutation allocation.val.val)
    (fun orbit => ⟨electionSPReversingReturnedFactorNativeInventoryListing vertices permutation allocation.val.val orbit (codes.val orbit)⟩) _


/-- Actual ALL-slot inventory for ordinary poles; actual SINGLE returned
GRAPH inventory per derived orbit for exchanged poles. -/
abbrev ElectionRMTOpenGammaDegreeNativeData {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) (degree : Nat) (state : ElectionOriginalBlockFiniteState) :=
  match exchange with
  | false => ElectionRMTOpenOrdinaryDegreeNativeData vertices permutation degree state
  | true => ElectionRMTOpenReversingDegreeNativeData vertices permutation degree state

noncomputable def electionRMTOpenGammaDegreeNativeProductLabels {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) (degree : Nat) (state : ElectionOriginalBlockFiniteState) :
    LabelIso (ElectionRMTOpenFixedRingDegreeNative vertices permutation exchange degree state)
      (ElectionRMTOpenGammaDegreeNativeData vertices permutation exchange degree state) := by
  cases exchange with
  | false => exact electionRMTOpenOrdinaryDegreeNativeProductLabels vertices permutation degree state
  | true => exact electionRMTOpenReversingDegreeNativeProductLabels vertices permutation degree state

noncomputable def electionRMTOpenGammaDegreeNativeListing {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) (degree : Nat) (state : ElectionOriginalBlockFiniteState) :
    FiniteListing (ElectionRMTOpenGammaDegreeNativeData vertices permutation exchange degree state) := by
  cases exchange with
  | false => exact electionRMTOpenOrdinaryDegreeNativeListing vertices permutation degree state
  | true => exact electionRMTOpenReversingDegreeNativeListing vertices permutation degree state

noncomputable def electionRMTOpenGammaDegreeNativeSumProduct {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) (degree : Nat) (state : ElectionOriginalBlockFiniteState) : Nat :=
  match exchange with
  | false => electionRMTOpenOrdinaryDegreeNativeSumProduct vertices permutation degree state
  | true => electionRMTOpenReversingDegreeNativeSumProduct vertices permutation degree state

/-- ALL-order native fixed R-code count is a sum over ACTUAL allocations
at its genuine degree, COMPLETE native words, and independent actual
irreducible GRAPH cells at EVERY slot/derived returned orbit. -/
theorem election_rmt_open_Gamma_ENTIRE_BOTH_modes_GENUINE_degree_native_SUM_GRAPH_PRODUCT {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (exchange : Bool) (degree : Nat)
    (state : ElectionOriginalBlockFiniteState)
    (rings : FiniteListing (ElectionRMTOpenFixedRingDegreeNative vertices permutation exchange degree state)) :
    rings.elements.length=electionRMTOpenGammaDegreeNativeSumProduct vertices permutation exchange degree state := by
  let labels := electionRMTOpenGammaDegreeNativeProductLabels vertices permutation exchange degree state
  let inventory := electionRMTOpenGammaDegreeNativeListing vertices permutation exchange degree state
  have count := bijection_listing_length rings inventory labels.forward labels.backward labels.left_inverse labels.right_inverse
  refine count.trans ((cardinality_from_listing ⟨inventory⟩ inventory).symm.trans ?_)
  cases exchange with
  | false => exact election_rmt_open_Gamma_ENTIRE_ordinary_GENUINE_degree_native_SUM_GRAPH_PRODUCT vertices permutation degree state
  | true => exact election_rmt_open_Gamma_ENTIRE_reversing_GENUINE_degree_native_SUM_RETURNED_GRAPH_PRODUCT vertices permutation degree state

abbrev ElectionRMTOpenGammaNativeConvolutionStock {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) (degree : Nat) :=
  Sigma (fun selected : ElectionRMTCyclicInvariantMSelected permutation =>
    Sigma (fun states : ElectionRMTClosingNativeAcceptedPair =>
      (ElectionRMTOpenGammaDegreeNativeData (subtypeListing vertices selected.val.val)
        (electionRMTNativeSelectedPermutation permutation selected) exchange degree states.val.fst)×
      (ElectionRMTActualFixedGammaNativeGraphCell (electionRMTNativeComplementPermutation permutation selected) exchange states.val.snd)))

/-- BOTH complete parent convolution maps, retaining its SAME physical
stocks, ALL native states and FINAL parent-only acceptance. -/
noncomputable def electionRMTOpenGammaNativeConvolutionLabels {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) (degree : Nat) :
    LabelIso (ElectionRMTSameStockNativeConvolutionStock vertices permutation exchange degree)
      (ElectionRMTOpenGammaNativeConvolutionStock vertices permutation exchange degree) :=
  fiberwiseLabelIso (fun selected => fiberwiseLabelIso (fun states => by
    let ring := electionRMTOpenGammaDegreeNativeProductLabels (subtypeListing vertices selected.val.val)
      (electionRMTNativeSelectedPermutation permutation selected) exchange degree states.val.fst
    let gamma := electionRMTSameStockGammaActualNativeGraphLabels (subtypeListing vertices (fun v => ¬selected.val.val v))
      (electionRMTNativeComplementPermutation permutation selected) exchange states.val.snd
    exact {forward data := (ring.forward data.fst,gamma.forward data.snd)
           backward data := (ring.backward data.fst,gamma.backward data.snd)
           left_inverse data := Prod.ext (ring.left_inverse data.fst) (gamma.left_inverse data.snd)
           right_inverse data := Prod.ext (ring.right_inverse data.fst) (gamma.right_inverse data.snd)}))

noncomputable def electionRMTOpenGammaNativeConvolutionCount {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) (degree : Nat) : Nat :=
  ((electionRMTCyclicInvariantMSelectedListing vertices permutation).elements.map (fun selected =>
    (electionRMTClosingNativeAcceptedPairListing.elements.map (fun states =>
      electionRMTOpenGammaDegreeNativeSumProduct (subtypeListing vertices selected.val.val)
        (electionRMTNativeSelectedPermutation permutation selected) exchange degree states.val.fst*
      (electionRMTActualFixedGammaNativeGraphCellListing (subtypeListing vertices (fun v => ¬selected.val.val v))
        (electionRMTNativeComplementPermutation permutation selected) exchange states.val.snd).elements.length)).sum)).sum

theorem election_rmt_open_Gamma_ENTIRE_NATIVE_parent_convolution_SUM_GRAPH_PRODUCT {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (exchange : Bool) (degree : Nat) :
    electionRMTSameStockNativeConvolutionCount vertices permutation exchange degree=
      electionRMTOpenGammaNativeConvolutionCount vertices permutation exchange degree := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  apply congrArg List.sum
  apply List.map_congr_left
  intro states _
  have openCount := election_rmt_open_Gamma_ENTIRE_BOTH_modes_GENUINE_degree_native_SUM_GRAPH_PRODUCT
    (subtypeListing vertices selected.val.val) (electionRMTNativeSelectedPermutation permutation selected) exchange degree states.val.fst
    (electionRMTSameStockNativeRingCellListing vertices permutation exchange degree selected states.val.fst)
  have closeCount := election_rmt_same_stock_ENTIRE_closing_Gamma_count_IS_actual_NATIVE_graph_cell vertices permutation exchange selected states.val.snd
  exact (congrArg (fun size : Nat => size*(electionRMTSameStockNativeGammaCellListing vertices permutation exchange selected states.val.snd).elements.length) openCount).trans
    (congrArg (fun size : Nat => electionRMTOpenGammaDegreeNativeSumProduct (subtypeListing vertices selected.val.val)
      (electionRMTNativeSelectedPermutation permutation selected) exchange degree states.val.fst*size) closeCount)

noncomputable def electionRMTActualRMOpenGammaNativeFrameSum {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (exchange : Bool) (degree : Nat) : Nat :=
  ((electionRMTPhysicalFixedMPoleFrameListing vertices permutation exchange).elements.map (fun frame =>
    electionRMTOpenGammaNativeConvolutionCount (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd)
      (electionRMTPhysicalFixedMSurvivorPermutation permutation exchange frame) exchange degree)).sum

theorem election_rmt_open_Gamma_ENTIRE_actual_NATIVE_FRAME_SUM_GRAPH_PRODUCT {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (exchange : Bool) (degree : Nat) :
    electionRMTActualRMSameStockNativeFrameSum vertices permutation exchange degree=
      electionRMTActualRMOpenGammaNativeFrameSum vertices permutation exchange degree := by
  exact congrArg List.sum (List.map_congr_left (fun frame _ =>
    election_rmt_open_Gamma_ENTIRE_NATIVE_parent_convolution_SUM_GRAPH_PRODUCT (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd)
      (electionRMTPhysicalFixedMSurvivorPermutation permutation exchange frame) exchange degree)
    (l := (electionRMTPhysicalFixedMPoleFrameListing vertices permutation exchange).elements))

/-- ALL actual physical frames and SAME original graph-only Euler RM.
Each R factor uses independent actual open-Gamma slot/returned-orbit
GRAPH products at genuine degree; the complete closing Gamma keeps
its real flags, all states and the FINAL original parent gate. -/
theorem election_rmt_open_Gamma_ENTIRE_BOTH_GRAPH_PRODUCT_FRAME_SUMS_IS_TWO_original_GRAPH_EULER_RM {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) :
    electionRMTActualRMOpenGammaNativeFrameSum vertices permutation false degree+
      electionRMTActualRMOpenGammaNativeFrameSum vertices permutation true degree=
      2*finiteCardinality ⟨electionRMTOriginalGlobalFixedRMDegreeListing vertices permutation degree⟩ := by
  rw [←election_rmt_open_Gamma_ENTIRE_actual_NATIVE_FRAME_SUM_GRAPH_PRODUCT vertices permutation false degree,
    ←election_rmt_open_Gamma_ENTIRE_actual_NATIVE_FRAME_SUM_GRAPH_PRODUCT vertices permutation true degree]
  exact election_rmt_same_stock_ENTIRE_BOTH_NATIVE_FRAME_SUMS_IS_TWO_original_GRAPH_EULER_RM vertices permutation degree

/-- BOTH original Euler RM/orientation and independent actual physical
allocation/open-Gamma GRAPH products/closing-Gamma GRAPH native maps. -/
noncomputable def electionRMTGlobalActualRMOpenGammaNativeLabels {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (degree : Nat) :
    LabelIso ((ElectionRMTOriginalGlobalFixedRMDegree vertices permutation degree)×Bool)
      (Sigma (fun exchange : Bool => Sigma (fun frame : ElectionRMTPhysicalFixedMPoleFrame permutation exchange =>
        ElectionRMTOpenGammaNativeConvolutionStock (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd)
          (electionRMTPhysicalFixedMSurvivorPermutation permutation exchange frame) exchange degree))) :=
  (electionRMTGlobalActualRMSameStockNativeCellLabels vertices permutation degree).trans
    (fiberwiseLabelIso (fun exchange => fiberwiseLabelIso (fun frame =>
      electionRMTOpenGammaNativeConvolutionLabels (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd)
        (electionRMTPhysicalFixedMSurvivorPermutation permutation exchange frame) exchange degree)))

theorem election_rmt_open_Gamma_ENTIRE_FINAL_original_actual_RM_BACKWARD_FULL_native {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat)
    (factors : Sigma (fun exchange : Bool => Sigma (fun frame : ElectionRMTPhysicalFixedMPoleFrame permutation exchange =>
      ElectionRMTOpenGammaNativeConvolutionStock (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd)
        (electionRMTPhysicalFixedMSurvivorPermutation permutation exchange frame) exchange degree))) :
    let data := (electionRMTGlobalActualRMOpenGammaNativeLabels vertices permutation degree).backward factors
    electionOriginalBlockFiniteCode data.fst.fst.val.val factors.snd.fst.val.val.fst factors.snd.fst.val.val.snd=
      electionOriginalExecutableGlueState false factors.snd.snd.snd.fst.val.fst factors.snd.snd.snd.fst.val.snd := by
  let previous := (fiberwiseLabelIso (fun exchange => fiberwiseLabelIso (fun frame =>
    electionRMTOpenGammaNativeConvolutionLabels (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd)
      (electionRMTPhysicalFixedMSurvivorPermutation permutation exchange frame) exchange degree))).backward factors
  have caller : (electionRMTGlobalActualRMOpenGammaNativeLabels vertices permutation degree).backward factors=
      (electionRMTGlobalActualRMSameStockNativeCellLabels vertices permutation degree).backward previous := rfl
  have pins : previous.snd.fst.val.val=factors.snd.fst.val.val := rfl
  have states : previous.snd.snd.snd.fst.val=factors.snd.snd.snd.fst.val := rfl
  have native := election_rmt_same_stock_ENTIRE_FINAL_original_actual_RM_BACKWARD_FULL_native vertices permutation degree previous
  have graph := congrArg (fun data : (ElectionRMTOriginalGlobalFixedRMDegree vertices permutation degree)×Bool =>
    electionOriginalBlockFiniteCode data.fst.fst.val.val factors.snd.fst.val.val.fst factors.snd.fst.val.val.snd) caller
  have atPins := congrArg (fun pair : V×V => electionOriginalBlockFiniteCode
    ((electionRMTGlobalActualRMSameStockNativeCellLabels vertices permutation degree).backward previous).fst.fst.val.val pair.fst pair.snd) pins.symm
  have atStates := congrArg (fun pair : ElectionOriginalBlockFiniteState×ElectionOriginalBlockFiniteState =>
    electionOriginalExecutableGlueState false pair.fst pair.snd) states
  exact graph.trans (atPins.trans (native.trans atStates))

theorem election_rmt_open_Gamma_ENTIRE_FINAL_original_actual_RM_FORWARD_FULL_native {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat)
    (data : (ElectionRMTOriginalGlobalFixedRMDegree vertices permutation degree)×Bool) :
    let factors := (electionRMTGlobalActualRMOpenGammaNativeLabels vertices permutation degree).forward data
    electionOriginalBlockFiniteCode data.fst.fst.val.val factors.snd.fst.val.val.fst factors.snd.fst.val.val.snd=
      electionOriginalExecutableGlueState false factors.snd.snd.snd.fst.val.fst factors.snd.snd.snd.fst.val.snd := by
  have native := election_rmt_open_Gamma_ENTIRE_FINAL_original_actual_RM_BACKWARD_FULL_native vertices permutation degree
    ((electionRMTGlobalActualRMOpenGammaNativeLabels vertices permutation degree).forward data)
  dsimp only at native ⊢
  rw [(electionRMTGlobalActualRMOpenGammaNativeLabels vertices permutation degree).left_inverse data] at native
  exact native

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionRMTOpenOrdinaryOwnerNativeLabels {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (state : ElectionOriginalBlockFiniteState) :=
  (electionRMTOpenRingActualBranchNativeLabels vertices permutation false state).trans
    (electionSPActualFixedNativeOrdinaryCycleOwnerLabels vertices permutation state)

noncomputable def electionRMTOpenReversingLiteralNativeLabels {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (state : ElectionOriginalBlockFiniteState) :=
  (electionRMTOpenRingActualBranchNativeLabels vertices permutation true state).trans
    (electionSPActualReversedNativeLiteralSectionLabels vertices permutation state)

/-- The older physical joint/cycle-owner maps retain the actual WHOLE
allocation: its genuine R degree is the physical joint order plus TWO. -/
theorem election_rmt_histogram_ENTIRE_ordinary_inverse_actual_joint_order_GENUINE_degree {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (state : ElectionOriginalBlockFiniteState)
    (data : ElectionSPOrdinaryCycleOwnerNativeData vertices permutation state) :
    (electionRMTRingBoundaryWord ((electionRMTOpenOrdinaryOwnerNativeLabels vertices permutation state).backward data).val).length=
      data.fst.val.fst+2 := by
  let allocation := (electionSPOrdinaryNonemptyCycleOwnerLabels permutation).backward data.fst
  have actual : ∃ factors : ElectionSPSeriesAllocationFactors allocation.val.val,
      ((electionSPActualFixedNativeOrdinaryCycleOwnerLabels vertices permutation state).backward data).val.val.val=
        electionSPPhysicalSeriesSpineEvaluate (electionSPSeriesAllocationBuild allocation.val.val factors) := ⟨_,rfl⟩
  obtain ⟨factors,same⟩ := actual
  have genuine := election_rmt_open_Gamma_ENTIRE_graph_allocation_DERIVES_genuine_R_degree vertices
    ((electionSPActualFixedNativeOrdinaryCycleOwnerLabels vertices permutation state).backward data).val.val
    allocation.val.val factors same
  have count := election_sp_flat_allocation_ENTIRE_factor_count_literal_positions allocation.val.val
  have joints := congrArg (fun owners => owners.val.fst)
    ((electionSPOrdinaryNonemptyCycleOwnerLabels permutation).right_inverse data.fst)
  change (electionSPSeriesAllocationFlat allocation.val.val).fst=data.fst.val.fst at joints
  change (electionSPSeriesAllocationIndexWord allocation.val.val).length=(electionSPSeriesAllocationFlat allocation.val.val).fst+1 at count
  change (electionRMTRingBoundaryWord ((electionRMTOpenOrdinaryOwnerNativeLabels vertices permutation state).backward data).val).length=_ at genuine
  omega

theorem election_rmt_histogram_ENTIRE_reversing_inverse_actual_joint_order_GENUINE_degree {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (state : ElectionOriginalBlockFiniteState)
    (data : ElectionSPReversingLiteralNativeInventoryData permutation state) :
    (electionRMTRingBoundaryWord ((electionRMTOpenReversingLiteralNativeLabels vertices permutation state).backward data).val).length=
      (electionSPSeriesAllocationFlat data.fst.val.val).fst+2 := by
  have actual : ∃ factors : ElectionSPSeriesAllocationFactors data.fst.val.val,
      ((electionSPActualReversedNativeLiteralSectionLabels vertices permutation state).backward data).val.val.val=
        electionSPPhysicalSeriesSpineEvaluate (electionSPSeriesAllocationBuild data.fst.val.val factors) := ⟨_,rfl⟩
  obtain ⟨factors,same⟩ := actual
  have genuine := election_rmt_open_Gamma_ENTIRE_graph_allocation_DERIVES_genuine_R_degree vertices
    ((electionSPActualReversedNativeLiteralSectionLabels vertices permutation state).backward data).val.val
    data.fst.val.val factors same
  have count := election_sp_flat_allocation_ENTIRE_factor_count_literal_positions data.fst.val.val
  change (electionSPSeriesAllocationIndexWord data.fst.val.val).length=(electionSPSeriesAllocationFlat data.fst.val.val).fst+1 at count
  change (electionRMTRingBoundaryWord ((electionRMTOpenReversingLiteralNativeLabels vertices permutation state).backward data).val).length=_ at genuine
  omega

noncomputable def electionRMTOpenOrdinaryDegreeOwnerNativeLabels {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (degree : Nat) (state : ElectionOriginalBlockFiniteState) :
    LabelIso (ElectionRMTOpenFixedRingDegreeNative vertices permutation false degree state)
      {data : ElectionSPOrdinaryCycleOwnerNativeData vertices permutation state // data.fst.val.fst+2=degree} := by
  let iso := electionRMTOpenOrdinaryOwnerNativeLabels vertices permutation state
  let restricted := restrictedLabelIso iso (fun ring => (electionRMTRingBoundaryWord ring.val).length=degree)
    (fun data => data.fst.val.fst+2=degree) (by
      intro ring
      have genuine := election_rmt_histogram_ENTIRE_ordinary_inverse_actual_joint_order_GENUINE_degree vertices permutation state (iso.forward ring)
      change (electionRMTRingBoundaryWord (iso.backward (iso.forward ring)).val).length=_ at genuine
      rw [iso.left_inverse] at genuine
      exact Iff.of_eq (congrArg (fun n => n=degree) genuine))
  exact (electionRMTOpenRingDegreeFiberLabels vertices permutation false degree state).trans restricted

noncomputable def electionRMTOpenReversingDegreeLiteralNativeLabels {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (degree : Nat) (state : ElectionOriginalBlockFiniteState) :
    LabelIso (ElectionRMTOpenFixedRingDegreeNative vertices permutation true degree state)
      {data : ElectionSPReversingLiteralNativeInventoryData permutation state //
        (electionSPSeriesAllocationFlat data.fst.val.val).fst+2=degree} := by
  let iso := electionRMTOpenReversingLiteralNativeLabels vertices permutation state
  let restricted := restrictedLabelIso iso (fun ring => (electionRMTRingBoundaryWord ring.val).length=degree)
    (fun data => (electionSPSeriesAllocationFlat data.fst.val.val).fst+2=degree) (by
      intro ring
      have genuine := election_rmt_histogram_ENTIRE_reversing_inverse_actual_joint_order_GENUINE_degree vertices permutation state (iso.forward ring)
      change (electionRMTRingBoundaryWord (iso.backward (iso.forward ring)).val).length=_ at genuine
      rw [iso.left_inverse] at genuine
      exact Iff.of_eq (congrArg (fun n => n=degree) genuine))
  exact (electionRMTOpenRingDegreeFiberLabels vertices permutation true degree state).trans restricted


universe fr899u fr899v fr899w

theorem election_rmt_histogram_ENTIRE_filtered_native_SIGMA_SUM {A : Type fr899u} {B : A→Type fr899v}
    {C : Type fr899w} (base : FiniteListing A) (fibers : ∀ a,FiniteListing (B a))
    (predicate : A→Prop) [DecidablePred predicate] (source : FiniteListing C)
    (labels : LabelIso C {data : Sigma B // predicate data.fst}) :
    source.elements.length=(base.elements.map (fun a => if predicate a then finiteCardinality ⟨fibers a⟩ else 0)).sum := by
  let split := labels.trans (electionRMTOpenDegreeSigmaLabels predicate)
  let target := sigmaListing (subtypeListing base predicate) (fun a => fibers a.val)
  have count := bijection_listing_length source target split.forward split.backward split.left_inverse split.right_inverse
  exact count.trans ((cardinality_from_listing ⟨target⟩ target).symm.trans
    ((cardinality_sigma (subtypeListing base predicate) (fun a => ⟨fibers a.val⟩) ⟨target⟩).trans
      (weighted_subtype_sum base predicate (fun a => finiteCardinality ⟨fibers a⟩))))

theorem election_rmt_histogram_ENTIRE_ordinary_owner_fiber_IS_complete_GRAPH_product {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U)
    (owners : {owners : ElectionSPOrdinaryAllCycleOwners permutation // 0<owners.fst})
    (state : ElectionOriginalBlockFiniteState) :
    finiteCardinality ⟨electionSPOrdinaryCycleOwnerNativeFiberListing vertices permutation owners state⟩=
      electionSPOrdinaryCycleOwnerNativeWeight vertices permutation owners state := by
  let a := (electionSPOrdinaryNonemptyCycleOwnerLabels permutation).backward owners
  change finiteCardinality ⟨sigmaListing (electionSPSeriesAllocationNativeCodesListing a.val.val state) (fun codes =>
    generalPiListing (electionSPSeriesAllocationIndexListing a.val.val) (fun i =>
      electionSPInvariantFixedFactorNativeInventoryListing vertices permutation a.val i (codes.val i)))⟩=_
  rw [cardinality_sigma (electionSPSeriesAllocationNativeCodesListing a.val.val state) (fun codes =>
    ⟨generalPiListing (electionSPSeriesAllocationIndexListing a.val.val) (fun i =>
      electionSPInvariantFixedFactorNativeInventoryListing vertices permutation a.val i (codes.val i))⟩)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro codes _
  exact cardinality_pi_general (electionSPSeriesAllocationIndexListing a.val.val)
    (fun i => ⟨electionSPInvariantFixedFactorNativeInventoryListing vertices permutation a.val i (codes.val i)⟩) _

/-- The genuine-degree filter acts only on the independently recovered
physical joint order; EVERY owner cell and complete native word remain. -/
theorem election_rmt_histogram_ENTIRE_ordinary_GENUINE_degree_actual_owner_GRAPH_SUM {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (degree : Nat) (state : ElectionOriginalBlockFiniteState)
    (rings : FiniteListing (ElectionRMTOpenFixedRingDegreeNative vertices permutation false degree state)) :
    rings.elements.length=
      ((electionSPOrdinaryNonemptyCycleOwnerListing vertices permutation).elements.map (fun owners =>
        if owners.val.fst+2=degree then electionSPOrdinaryLiteralOwnerNativeWeight vertices permutation owners.val state else 0)).sum := by
  have count := election_rmt_histogram_ENTIRE_filtered_native_SIGMA_SUM
    (electionSPOrdinaryNonemptyCycleOwnerListing vertices permutation)
    (fun owners => electionSPOrdinaryCycleOwnerNativeFiberListing vertices permutation owners state)
    (fun owners => owners.val.fst+2=degree) rings
    (electionRMTOpenOrdinaryDegreeOwnerNativeLabels vertices permutation degree state)
  refine count.trans (congrArg List.sum (List.map_congr_left (fun owners _ => ?_)))
  by_cases allowed : owners.val.fst+2=degree
  · simp only [ite_eq_left allowed]
    exact (election_rmt_histogram_ENTIRE_ordinary_owner_fiber_IS_complete_GRAPH_product vertices permutation owners state).trans
      (election_sp_owner_histogram_ENTIRE_protected_SOURCE_weight_EQUALS_literal_owner_cells vertices permutation owners state)
  · simp only [ite_eq_right allowed]

noncomputable def electionRMTOpenReversingLiteralNativeFiberListing {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (allocation : ElectionSPReversingNonemptyAllocation permutation)
    (state : ElectionOriginalBlockFiniteState) :
    FiniteListing {family : ElectionSPReflectedOwnerFactorSection (electionSPReversingAllocationRemainingPermutation permutation allocation.val)
      ((electionSPSeriesAllocationFlat allocation.val.val).fst+1) (electionSPReversingAllocationPhysicalOwner permutation allocation.val) //
      electionSPNativeSeriesWord (electionSPReversingLiteralSectionDataNativeWord permutation ⟨allocation,family⟩)=some state} :=
  subtypeListing (electionSPReflectedOwnerFactorSectionListing
    (electionSPReversingRemainingListing vertices ((electionSPReversingInvariantAllocationJointOwnerLabels permutation).forward allocation.val).snd.fst)
    (electionSPReversingAllocationRemainingPermutation permutation allocation.val) ((electionSPSeriesAllocationFlat allocation.val.val).fst+1)
    (electionSPReversingAllocationPhysicalOwner permutation allocation.val)) _

theorem election_rmt_histogram_ENTIRE_reversing_GENUINE_degree_actual_owner_GRAPH_SUM {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (degree : Nat) (state : ElectionOriginalBlockFiniteState)
    (rings : FiniteListing (ElectionRMTOpenFixedRingDegreeNative vertices permutation true degree state)) :
    rings.elements.length=
      ((electionSPReversingNonemptyJointOwnerListing vertices permutation).elements.map (fun owners =>
        if owners.val.fst+2=degree then electionSPReversingActualJointOwnerNativeWeight vertices permutation owners.val state else 0)).sum := by
  have count := election_rmt_histogram_ENTIRE_filtered_native_SIGMA_SUM
    (electionSPReversingNonemptyAllocationListing vertices permutation)
    (fun allocation => electionRMTOpenReversingLiteralNativeFiberListing vertices permutation allocation state)
    (fun allocation => (electionSPSeriesAllocationFlat allocation.val.val).fst+2=degree) rings
    (electionRMTOpenReversingDegreeLiteralNativeLabels vertices permutation degree state)
  refine count.trans (weighted_sum_relabel (electionSPReversingNonemptyAllocationListing vertices permutation)
    (electionSPReversingNonemptyJointOwnerListing vertices permutation) (electionSPReversingNonemptyJointOwnerLabels permutation)
    (fun allocation => if (electionSPSeriesAllocationFlat allocation.val.val).fst+2=degree then
      finiteCardinality ⟨electionRMTOpenReversingLiteralNativeFiberListing vertices permutation allocation state⟩ else 0)
    (fun owners => if owners.val.fst+2=degree then electionSPReversingActualJointOwnerNativeWeight vertices permutation owners.val state else 0)
    (fun _ => rfl))


theorem election_rmt_histogram_ENTIRE_Gamma_callback_IS_unfuelled_evaluator :
    electionSPActualNumericGammaGetter=electionSPNumericGammaEvaluator := by
  funext profile exchange code
  exact (election_sp_unfuelled_ENTIRE_BOTH_pole_Gamma_evaluator_IS_actual_count profile exchange code).symm

/-- Ordinary physical joint falling factor, exact private-cycle histogram
multinomials and ALL native GRAPH columns, at the ORIGINAL R degree. -/
noncomputable def electionRMTOpenOrdinaryDegreeNumericHistogram {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (degree : Nat) (state : ElectionOriginalBlockFiniteState) : Nat :=
  ((electionSPOrdinaryPositiveJointOrderListing vertices permutation).elements.map (fun order =>
    if order.val.val+2=degree then
      electionSPFallingPhysicalChoices (permutationFixedPointListing vertices permutation).elements.length order.val.val *
        electionSPNumericOrdinaryHistogramCoefficient electionSPNumericGammaEvaluator
          (electionSPAfterOrdinaryJointsProfile vertices permutation order.val.val) order.val.val state
    else 0)).sum

/-- Reflected physical joint cycle/phase/center factor, exact owner histogram
multinomials/phases and SINGLE returned native GRAPH columns, at ORIGINAL degree. -/
noncomputable def electionRMTOpenReversingDegreeNumericHistogram {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (degree : Nat) (state : ElectionOriginalBlockFiniteState) : Nat :=
  ((electionSPReversingPositiveJointOrderListing vertices).elements.map (fun order =>
    if order.val.val+2=degree then
      (2^(order.val.val/2) * electionSPFallingPhysicalChoices (PermutationOrbitInventory vertices permutation 2) (order.val.val/2) *
        (if order.val.val%2=1 then (permutationFixedPointListing vertices permutation).elements.length else 1)) *
      electionSPNumericReflectedHistogramCoefficient electionSPNumericGammaEvaluator
        (electionSPAfterReversingJointsProfile vertices permutation order.val.val) (order.val.val+1) state
    else 0)).sum

theorem election_rmt_histogram_ENTIRE_ordinary_GENUINE_degree_FALLING_native_GRAPH_MULTINOMIAL {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (degree : Nat) (state : ElectionOriginalBlockFiniteState)
    (rings : FiniteListing (ElectionRMTOpenFixedRingDegreeNative vertices permutation false degree state)) :
    rings.elements.length=electionRMTOpenOrdinaryDegreeNumericHistogram vertices permutation degree state := by
  unfold electionRMTOpenOrdinaryDegreeNumericHistogram
  rw [←election_rmt_histogram_ENTIRE_Gamma_callback_IS_unfuelled_evaluator]
  have source := election_rmt_histogram_ENTIRE_ordinary_GENUINE_degree_actual_owner_GRAPH_SUM vertices permutation degree state rings
  have reindex := weighted_sum_relabel (electionSPOrdinaryNonemptyCycleOwnerListing vertices permutation)
    (electionSPOrdinaryExplicitCycleChoiceListing vertices permutation) (electionSPOrdinaryExplicitCycleChoiceLabels vertices permutation)
    (fun owners => if owners.val.fst+2=degree then electionSPOrdinaryLiteralOwnerNativeWeight vertices permutation owners.val state else 0)
    (fun choice => if choice.fst.val.val+2=degree then electionSPOrdinaryLiteralOwnerNativeWeight vertices permutation ⟨choice.fst.val.val,choice.snd⟩ state else 0)
    (fun _ => rfl)
  refine source.trans (reindex.trans ?_)
  unfold electionSPOrdinaryExplicitCycleChoiceListing
  rw [weighted_sigma_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro order _
  change _=(if order.val.val+2=degree then _ else 0)
  by_cases allowed : order.val.val+2=degree
  · simp only [ite_eq_left allowed]
    rw [weighted_sigma_sum]
    change ((electionSPInjectivePhysicalTupleListing (permutationFixedPointListing vertices permutation) order.val.val).elements.map
      (fun joints => electionSPOrdinarySelectedJointNativeCoefficient vertices permutation joints state)).sum=_
    exact (election_sp_joint_independence_ENTIRE_actual_joint_SUM_is_FALLING_numeric_coefficient vertices permutation order.val.val state).trans
      (congrArg (fun value => electionSPFallingPhysicalChoices (permutationFixedPointListing vertices permutation).elements.length order.val.val*value)
        ((election_sp_joint_independence_ENTIRE_numeric_owner_SUM_EQUALS_canonical_MULTINOMIAL
          (electionSPAfterOrdinaryJointsProfile vertices permutation order.val.val) order.val.val state).trans
          (election_sp_numeric_series_ENTIRE_actual_ordinary_histogram_IS_numeric
            (electionSPAfterOrdinaryJointsProfile vertices permutation order.val.val) order.val.val state)))
  · simp only [ite_eq_right allowed]
    exact (sum_map_constant _ 0).trans (Nat.mul_zero _)

theorem election_rmt_histogram_ENTIRE_reversing_GENUINE_degree_PHASE_FALLING_native_RETURN_GRAPH_MULTINOMIAL {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (degree : Nat) (state : ElectionOriginalBlockFiniteState)
    (rings : FiniteListing (ElectionRMTOpenFixedRingDegreeNative vertices permutation true degree state)) :
    rings.elements.length=electionRMTOpenReversingDegreeNumericHistogram vertices permutation degree state := by
  unfold electionRMTOpenReversingDegreeNumericHistogram
  rw [←election_rmt_histogram_ENTIRE_Gamma_callback_IS_unfuelled_evaluator]
  have source := election_rmt_histogram_ENTIRE_reversing_GENUINE_degree_actual_owner_GRAPH_SUM vertices permutation degree state rings
  have reindex := weighted_sum_relabel (electionSPReversingNonemptyJointOwnerListing vertices permutation)
    (electionSPReversingExplicitJointOwnerChoiceListing vertices permutation) (electionSPReversingExplicitJointOwnerChoiceLabels vertices permutation)
    (fun owners => if owners.val.fst+2=degree then electionSPReversingActualJointOwnerNativeWeight vertices permutation owners.val state else 0)
    (fun choice => if choice.fst.val.val+2=degree then electionSPReversingActualJointOwnerNativeWeight vertices permutation ⟨choice.fst.val.val,choice.snd⟩ state else 0)
    (fun _ => rfl)
  refine source.trans (reindex.trans ?_)
  unfold electionSPReversingExplicitJointOwnerChoiceListing
  rw [weighted_sigma_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro order _
  change _=(if order.val.val+2=degree then _ else 0)
  by_cases allowed : order.val.val+2=degree
  · simp only [ite_eq_left allowed]
    rw [weighted_sigma_sum]
    change ((electionSPReversingPhysicalJointTupleListing vertices permutation order.val.val).elements.map
      (fun joints => electionSPReversingSelectedJointNativeCoefficient vertices permutation joints state)).sum=_
    exact (election_sp_reflected_cells_ENTIRE_weighted_actual_joint_SUM_IS_PHASE_FALLING_canonical vertices permutation order.val.val state).trans
      (congrArg (fun value =>
        (2^(order.val.val/2) * electionSPFallingPhysicalChoices (PermutationOrbitInventory vertices permutation 2) (order.val.val/2) *
          (if order.val.val%2=1 then (permutationFixedPointListing vertices permutation).elements.length else 1))*value)
        ((election_sp_histogram_conjugacy_ENTIRE_canonical_GRAPH_native_coefficient_IS_histogram
          (electionSPAfterReversingJointsProfile vertices permutation order.val.val) (order.val.val+1) state).trans
          ((election_sp_literal_return_ENTIRE_canonical_histogram_native_IS_single_RETURN_PRODUCT
            (electionSPAfterReversingJointsProfile vertices permutation order.val.val) (order.val.val+1) state).trans
            ((election_sp_matrix_columns_ENTIRE_canonical_return_coefficient_IS_literal_matrix
              (electionSPAfterReversingJointsProfile vertices permutation order.val.val) (order.val.val+1) state).trans
              (election_sp_numeric_series_ENTIRE_actual_reflected_histogram_IS_numeric
                (electionSPAfterReversingJointsProfile vertices permutation order.val.val) (order.val.val+1) state)))))
  · simp only [ite_eq_right allowed]
    exact (sum_map_constant _ 0).trans (Nat.mul_zero _)


/-- Total native-state extension of the proved unfuelled Gamma evaluator.
Only genuinely generated states can occur in an actual irreducible graph;
all other states have a proved empty graph fiber. -/
noncomputable def electionRMTCompleteNumericGammaNativeGetter (profile : NumericCycleProfile)
    (exchange : Bool) (state : ElectionOriginalBlockFiniteState) : Nat :=
  if generated : ElectionSPGeneratedState state then electionSPNumericGammaEvaluator profile exchange ⟨state,generated⟩ else 0

/-- COMPLETE closing-Gamma graph/native fibers use the true unfuelled
numeric evaluator for ALL states, with impossible fibers exactly ZERO. -/
theorem election_rmt_histogram_ENTIRE_complete_closing_Gamma_GRAPH_count_IS_unfuelled_numeric {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (exchange : Bool)
    (state : ElectionOriginalBlockFiniteState) :
    (electionRMTActualFixedGammaNativeGraphCellListing vertices permutation exchange state).elements.length=
      electionRMTCompleteNumericGammaNativeGetter (actualPermutationNumericProfile vertices permutation) exchange state := by
  by_cases generated : ElectionSPGeneratedState state
  · rw [electionRMTCompleteNumericGammaNativeGetter,dite_eq_left generated]
    let graphs := subtypeListing (electionSPActualGammaFixedGraphListing vertices permutation exchange)
      (fun factor => electionOriginalBlockFiniteCode factor.val.val (Sum.inl 0) (Sum.inl 1)=state)
    let labels : LabelIso (ElectionRMTActualFixedGammaNativeGraphCell permutation exchange state)
        {factor : ElectionSPActualReturnedIrreducibleFactor permutation exchange //
          electionOriginalBlockFiniteCode factor.val.val (Sum.inl 0) (Sum.inl 1)=state} := {
      forward cell := ⟨⟨cell.val,cell.property.1⟩,cell.property.2⟩
      backward cell := ⟨cell.val.val,cell.val.property,cell.property⟩
      left_inverse _ := rfl
      right_inverse _ := rfl }
    have count := bijection_listing_length (electionRMTActualFixedGammaNativeGraphCellListing vertices permutation exchange state)
      graphs labels.forward labels.backward labels.left_inverse labels.right_inverse
    exact count.trans ((cardinality_from_listing ⟨graphs⟩ graphs).symm.trans
      (election_sp_unfuelled_ENTIRE_original_physical_Gamma_count vertices permutation exchange ⟨state,generated⟩))
  · rw [electionRMTCompleteNumericGammaNativeGetter,dite_eq_right generated]
    have empty : (electionRMTActualFixedGammaNativeGraphCellListing vertices permutation exchange state).elements=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro cell _
      have native := election_sp_physical_ENTIRE_original_domain_native_generated vertices cell.val.val cell.val.property.1
      exact generated (cell.property.2 ▸ native)
    exact congrArg List.length empty

noncomputable def electionRMTOpenGammaDegreeNumericHistogram {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) (degree : Nat) (state : ElectionOriginalBlockFiniteState) : Nat :=
  match exchange with
  | false => electionRMTOpenOrdinaryDegreeNumericHistogram vertices permutation degree state
  | true => electionRMTOpenReversingDegreeNumericHistogram vertices permutation degree state

theorem election_rmt_histogram_ENTIRE_BOTH_modes_GENUINE_degree_native_GRAPH_numeric {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (exchange : Bool) (degree : Nat)
    (state : ElectionOriginalBlockFiniteState)
    (rings : FiniteListing (ElectionRMTOpenFixedRingDegreeNative vertices permutation exchange degree state)) :
    rings.elements.length=electionRMTOpenGammaDegreeNumericHistogram vertices permutation exchange degree state := by
  cases exchange with
  | false => exact election_rmt_histogram_ENTIRE_ordinary_GENUINE_degree_FALLING_native_GRAPH_MULTINOMIAL vertices permutation degree state rings
  | true => exact election_rmt_histogram_ENTIRE_reversing_GENUINE_degree_PHASE_FALLING_native_RETURN_GRAPH_MULTINOMIAL vertices permutation degree state rings


/-- ALL original parent native pairs and actual selected/complement stocks.
Every R factor is the genuine-degree numeric histogram/GRAPH-return product;
the complete closing Gamma is the proved total unfuelled native evaluator. -/
noncomputable def electionRMTNativeHistogramConvolutionCount {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) (degree : Nat) : Nat :=
  ((electionRMTCyclicInvariantMSelectedListing vertices permutation).elements.map (fun selected =>
    (electionRMTClosingNativeAcceptedPairListing.elements.map (fun states =>
      electionRMTOpenGammaDegreeNumericHistogram (subtypeListing vertices selected.val.val)
        (electionRMTNativeSelectedPermutation permutation selected) exchange degree states.val.fst*
      electionRMTCompleteNumericGammaNativeGetter
        (actualPermutationNumericProfile (subtypeListing vertices (fun v => ¬selected.val.val v))
          (electionRMTNativeComplementPermutation permutation selected)) exchange states.val.snd)).sum)).sum

theorem election_rmt_histogram_ENTIRE_NATIVE_parent_convolution_IS_unfuelled_numeric {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (exchange : Bool) (degree : Nat) :
    electionRMTSameStockNativeConvolutionCount vertices permutation exchange degree=
      electionRMTNativeHistogramConvolutionCount vertices permutation exchange degree := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  apply congrArg List.sum
  apply List.map_congr_left
  intro states _
  have openCount := election_rmt_histogram_ENTIRE_BOTH_modes_GENUINE_degree_native_GRAPH_numeric
    (subtypeListing vertices selected.val.val) (electionRMTNativeSelectedPermutation permutation selected) exchange degree states.val.fst
    (electionRMTSameStockNativeRingCellListing vertices permutation exchange degree selected states.val.fst)
  have closeCount := (election_rmt_same_stock_ENTIRE_closing_Gamma_count_IS_actual_NATIVE_graph_cell vertices permutation exchange selected states.val.snd).trans
    (election_rmt_histogram_ENTIRE_complete_closing_Gamma_GRAPH_count_IS_unfuelled_numeric
      (subtypeListing vertices (fun v => ¬selected.val.val v)) (electionRMTNativeComplementPermutation permutation selected) exchange states.val.snd)
  exact (congrArg (fun size : Nat => size*(electionRMTSameStockNativeGammaCellListing vertices permutation exchange selected states.val.snd).elements.length) openCount).trans
    (congrArg (fun size : Nat => electionRMTOpenGammaDegreeNumericHistogram (subtypeListing vertices selected.val.val)
      (electionRMTNativeSelectedPermutation permutation selected) exchange degree states.val.fst*size) closeCount)

theorem election_rmt_histogram_ENTIRE_independent_GRAPH_product_parent_count_IS_numeric {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (exchange : Bool) (degree : Nat) :
    electionRMTOpenGammaNativeConvolutionCount vertices permutation exchange degree=
      electionRMTNativeHistogramConvolutionCount vertices permutation exchange degree :=
  (election_rmt_open_Gamma_ENTIRE_NATIVE_parent_convolution_SUM_GRAPH_PRODUCT vertices permutation exchange degree).symm.trans
    (election_rmt_histogram_ENTIRE_NATIVE_parent_convolution_IS_unfuelled_numeric vertices permutation exchange degree)

noncomputable def electionRMTActualRMNativeHistogramFrameSum {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (exchange : Bool) (degree : Nat) : Nat :=
  ((electionRMTPhysicalFixedMPoleFrameListing vertices permutation exchange).elements.map (fun frame =>
    electionRMTNativeHistogramConvolutionCount (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd)
      (electionRMTPhysicalFixedMSurvivorPermutation permutation exchange frame) exchange degree)).sum

theorem election_rmt_histogram_ENTIRE_actual_NATIVE_FRAME_SUM_IS_unfuelled_numeric {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (exchange : Bool) (degree : Nat) :
    electionRMTActualRMSameStockNativeFrameSum vertices permutation exchange degree=
      electionRMTActualRMNativeHistogramFrameSum vertices permutation exchange degree := by
  exact congrArg List.sum (List.map_congr_left (fun frame _ =>
    election_rmt_histogram_ENTIRE_NATIVE_parent_convolution_IS_unfuelled_numeric
      (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd)
      (electionRMTPhysicalFixedMSurvivorPermutation permutation exchange frame) exchange degree)
    (l := (electionRMTPhysicalFixedMPoleFrameListing vertices permutation exchange).elements))

/-- ENTIRE genuine-degree original graph-only Euler RM identity with numeric
joint falling/phase and private-cycle histogram/returned-GRAPH products.
ALL actual frames/supports/flags/FULL native states and FINAL parent gate remain.
Every Gamma factor uses the already proved unfuelled numerical evaluator. -/
theorem election_rmt_histogram_ENTIRE_BOTH_unfuelled_native_FRAME_SUMS_IS_TWO_original_GRAPH_EULER_RM {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) :
    electionRMTActualRMNativeHistogramFrameSum vertices permutation false degree+
      electionRMTActualRMNativeHistogramFrameSum vertices permutation true degree=
      2*finiteCardinality ⟨electionRMTOriginalGlobalFixedRMDegreeListing vertices permutation degree⟩ := by
  rw [←election_rmt_histogram_ENTIRE_actual_NATIVE_FRAME_SUM_IS_unfuelled_numeric vertices permutation false degree,
    ←election_rmt_histogram_ENTIRE_actual_NATIVE_FRAME_SUM_IS_unfuelled_numeric vertices permutation true degree]
  exact election_rmt_same_stock_ENTIRE_BOTH_NATIVE_FRAME_SUMS_IS_TWO_original_GRAPH_EULER_RM vertices permutation degree

/-- Exact natural two-orientation division for the SAME original Euler RM
population, with the zero-remainder assertion required by a literal evaluator. -/
theorem election_rmt_histogram_ENTIRE_original_GRAPH_EULER_RM_exact_DIV_TWO_and_remainder_ZERO {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) :
    (electionRMTActualRMNativeHistogramFrameSum vertices permutation false degree+
      electionRMTActualRMNativeHistogramFrameSum vertices permutation true degree)/2=
      finiteCardinality ⟨electionRMTOriginalGlobalFixedRMDegreeListing vertices permutation degree⟩ ∧
    (electionRMTActualRMNativeHistogramFrameSum vertices permutation false degree+
      electionRMTActualRMNativeHistogramFrameSum vertices permutation true degree)%2=0 := by
  have count := election_rmt_histogram_ENTIRE_BOTH_unfuelled_native_FRAME_SUMS_IS_TWO_original_GRAPH_EULER_RM vertices permutation degree
  constructor <;> omega

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- BOTH actual ordered pointwise-fixed physical pole pairs and the
independent injective TWO fixed joints. No graph or reference edge is read. -/
def electionRMTPoleFrameOrdinaryJointLabels {V : Type} (permutation : LabelIso V V) :
    LabelIso (ElectionRMTPhysicalFixedMPoleFrame permutation false) (ElectionSPOrdinaryFixedJointTuple permutation 2) where
  forward frame := by
    have pins := election_rmt_global_M_ENTIRE_fixed_frame_actual_pole_images permutation false frame
    refine ⟨(fun j => if j=0 then ⟨frame.val.val.fst,pins.1⟩ else ⟨frame.val.val.snd,pins.2⟩),?_⟩
    intro i j same
    rcases election_mso_series_ENTIRE_two_pole_cases i with rfl | rfl <;>
      rcases election_mso_series_ENTIRE_two_pole_cases j with rfl | rfl
    · rfl
    · exact False.elim (frame.val.property (congrArg Subtype.val same))
    · exact False.elim (frame.val.property (congrArg Subtype.val same).symm)
    · rfl
  backward joints := ⟨⟨((joints.val 0).val,(joints.val 1).val),by
    intro same
    have indices := joints.property 0 1 (Subtype.ext same)
    exact (by decide : (0 : Fin 2)≠1) indices⟩,Prod.ext (joints.val 0).property (joints.val 1).property⟩
  left_inverse _ := rfl
  right_inverse joints := by
    apply Subtype.ext
    funext j
    rcases election_mso_series_ENTIRE_two_pole_cases j with rfl | rfl <;> rfl

/-- BOTH actual exchanged physical pole pairs and the independent TWO
reflected joints under the actual original permutation. -/
def electionRMTPoleFrameReversingJointLabels {V : Type} (permutation : LabelIso V V) :
    LabelIso (ElectionRMTPhysicalFixedMPoleFrame permutation true) (ElectionSPReversingPhysicalJointTuple permutation 2) where
  forward frame := by
    have pins := election_rmt_global_M_ENTIRE_fixed_frame_actual_pole_images permutation true frame
    refine ⟨⟨(fun j => if j=0 then frame.val.val.fst else frame.val.val.snd),?_⟩,?_⟩
    · intro i j same
      rcases election_mso_series_ENTIRE_two_pole_cases i with rfl | rfl <;>
        rcases election_mso_series_ENTIRE_two_pole_cases j with rfl | rfl
      · rfl
      · exact False.elim (frame.val.property same)
      · exact False.elim (frame.val.property same.symm)
      · rfl
    · intro j
      rcases election_mso_series_ENTIRE_two_pole_cases j with rfl | rfl
      · exact pins.1
      · exact pins.2
  backward joints := ⟨⟨(joints.val.val 0,joints.val.val 1),by
    intro same
    exact (by decide : (0 : Fin 2)≠1) (joints.val.property 0 1 same)⟩,
    Prod.ext (joints.property 1) (joints.property 0)⟩
  left_inverse _ := rfl
  right_inverse joints := by
    apply Subtype.ext
    apply Subtype.ext
    funext j
    rcases election_mso_series_ENTIRE_two_pole_cases j with rfl | rfl <;> rfl

theorem election_rmt_pole_frames_ENTIRE_ordinary_count_IS_actual_fixed_point_FALLING_TWO {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) :
    (electionRMTPhysicalFixedMPoleFrameListing vertices permutation false).elements.length=
      PermutationOrbitInventory vertices permutation 1*(PermutationOrbitInventory vertices permutation 1-1) := by
  let labels := electionRMTPoleFrameOrdinaryJointLabels permutation
  let joints := electionSPInjectivePhysicalTupleListing (permutationFixedPointListing vertices permutation) 2
  have count := bijection_listing_length (electionRMTPhysicalFixedMPoleFrameListing vertices permutation false)
    joints labels.forward labels.backward labels.left_inverse labels.right_inverse
  have falling := election_sp_cycle_owner_ENTIRE_injective_actual_joint_FALLING_count (permutationFixedPointListing vertices permutation) 2
  rw [cardinality_from_listing _ joints] at falling
  exact count.trans (falling.trans (by rw [permutation_fixed_point_inventory];simp [electionSPFallingPhysicalChoices]))

theorem election_rmt_pole_frames_ENTIRE_exchanged_count_IS_TWO_actual_two_cycles {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) :
    (electionRMTPhysicalFixedMPoleFrameListing vertices permutation true).elements.length=
      2*PermutationOrbitInventory vertices permutation 2 := by
  let labels := electionRMTPoleFrameReversingJointLabels permutation
  let joints := electionSPReversingPhysicalJointTupleListing vertices permutation 2
  have count := bijection_listing_length (electionRMTPhysicalFixedMPoleFrameListing vertices permutation true)
    joints labels.forward labels.backward labels.left_inverse labels.right_inverse
  have falling := election_sp_reversing_joints_ENTIRE_ALL_original_joint_orders_PHASE_FALLING_count vertices permutation 2
  rw [cardinality_from_listing _ joints] at falling
  exact count.trans (falling.trans (by simp [electionSPFallingPhysicalChoices]))


/-- ALL actual surviving physical labels, with literal value-preserving
maps into the older independent TWO-fixed-joint complement. -/
def electionRMTPoleFrameOrdinarySurvivorLabels {V : Type} (permutation : LabelIso V V)
    (frame : ElectionRMTPhysicalFixedMPoleFrame permutation false) :
    LabelIso (OrdinaryTwoMark frame.val.val.fst frame.val.val.snd)
      (ElectionSPOrdinaryJointRemaining ((electionRMTPoleFrameOrdinaryJointLabels permutation).forward frame)) where
  forward v := ⟨v.val,by
    intro j
    rcases election_mso_series_ENTIRE_two_pole_cases j with rfl | rfl
    · exact v.property.1
    · exact v.property.2⟩
  backward v := ⟨v.val,v.property 0,v.property 1⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

def electionRMTPoleFrameReversingSurvivorLabels {V : Type} (permutation : LabelIso V V)
    (frame : ElectionRMTPhysicalFixedMPoleFrame permutation true) :
    LabelIso (OrdinaryTwoMark frame.val.val.fst frame.val.val.snd)
      (ElectionSPReversingJointRemaining ((electionRMTPoleFrameReversingJointLabels permutation).forward frame)) where
  forward v := ⟨v.val,by
    intro j
    rcases election_mso_series_ENTIRE_two_pole_cases j with rfl | rfl
    · exact v.property.1
    · exact v.property.2⟩
  backward v := ⟨v.val,v.property 0,v.property 1⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

/-- Remove the TWO actual fixed poles or ONE actual two-cycle. This is
an arithmetic profile on all inputs; existence of a frame is DERIVED. -/
def electionRMTPoleRemovalProfile (profile : NumericCycleProfile) (exchange : Bool) : NumericCycleProfile where
  bound := profile.bound
  multiplicity length := profile.multiplicity length-(if exchange then (if length=2 then 1 else 0) else (if length=1 then 2 else 0))
  zero := by rw [profile.zero];exact Nat.zero_sub _
  outside length above := by rw [profile.outside length above];exact Nat.zero_sub _

/-- EVERY actual survivor cycle multiplicity is derived from the original
physical permutation, in BOTH pole modes. Unrelated longer cycles survive. -/
theorem election_rmt_pole_frames_ENTIRE_actual_survivor_EACH_cycle_IS_removed_pole_profile {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (exchange : Bool)
    (frame : ElectionRMTPhysicalFixedMPoleFrame permutation exchange) :
    (actualPermutationNumericProfile (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd)
      (electionRMTPhysicalFixedMSurvivorPermutation permutation exchange frame)).multiplicity=
      (electionRMTPoleRemovalProfile (actualPermutationNumericProfile vertices permutation) exchange).multiplicity := by
  cases exchange with
  | false =>
    let joints := (electionRMTPoleFrameOrdinaryJointLabels permutation).forward frame
    let labels := electionRMTPoleFrameOrdinarySurvivorLabels permutation frame
    have moved := permutation_orbit_inventory_relabel (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd)
      (electionSPOrdinaryRemainingListing vertices joints) labels
      (electionRMTPhysicalFixedMSurvivorPermutation permutation false frame) (electionSPOrdinaryRemainingPermutation permutation joints)
      (fun _ => Subtype.ext rfl)
    refine moved.trans ((election_sp_owner_profile_ENTIRE_actual_remaining_profile_after_joints vertices permutation joints).trans ?_)
    rfl
  | true =>
    let joints := (electionRMTPoleFrameReversingJointLabels permutation).forward frame
    let labels := electionRMTPoleFrameReversingSurvivorLabels permutation frame
    have moved := permutation_orbit_inventory_relabel (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd)
      (electionSPReversingRemainingListing vertices joints) labels
      (electionRMTPhysicalFixedMSurvivorPermutation permutation true frame) (electionSPReversingRemainingPermutation permutation joints)
      (fun _ => Subtype.ext rfl)
    refine moved.trans ((election_sp_remainder_ENTIRE_actual_remaining_profile_after_reflected_joints vertices permutation joints).trans ?_)
    funext length
    simp only [electionSPAfterReversingJointsProfile,electionRMTPoleRemovalProfile]
    simp
    rfl

/-- Arbitrary canonical marked-M native coefficient is independent of the
profile's unused bound and cycle names, by genuine full GRAPH conjugacy. -/
theorem election_rmt_pole_frames_ENTIRE_marked_M_native_evaluator_inventory_invariant
    (first last : NumericCycleProfile) (same : first.multiplicity=last.multiplicity)
    (exchange : Bool) (state : ElectionOriginalBlockFiniteState) :
    electionRMTMarkedMNumericNativeEvaluator first exchange state=
      electionRMTMarkedMNumericNativeEvaluator last exchange state := by
  let source := numericCycleProfileVertexListing first
  let target := numericCycleProfileVertexListing last
  let initial := numericCycleProfilePermutation first
  let final := numericCycleProfilePermutation last
  let inventory := (numeric_cycle_profile_permutation_inventory first).trans same
  let labels := numericCycleProfileSourceLabels source initial last inventory
  have count := election_rmt_marked_SET_ENTIRE_original_M_fixed_native_count_CONJUGACY source target initial final labels
    (numeric_cycle_profile_source_labels_commutes source initial last inventory) exchange state
  exact (election_rmt_marked_SET_ENTIRE_original_M_fixed_native_count_IS_numeric source initial exchange state).symm.trans
    (count.trans (election_rmt_marked_SET_ENTIRE_original_M_fixed_native_count_IS_numeric target final exchange state))

theorem election_rmt_pole_frames_ENTIRE_marked_M_count_inventory_invariant
    (first last : NumericCycleProfile) (same : first.multiplicity=last.multiplicity) (exchange : Bool) :
    electionRMTMarkedMNumericFixedCount first exchange=electionRMTMarkedMNumericFixedCount last exchange := by
  exact congrArg List.sum (List.map_congr_left (fun state _ =>
    election_rmt_pole_frames_ENTIRE_marked_M_native_evaluator_inventory_invariant first last same exchange state.val)
    (l := electionSPFiniteGeneratedStateListing.elements))

def electionRMTPoleFrameMultiplicity (profile : NumericCycleProfile) (exchange : Bool) : Nat :=
  if exchange then 2*profile.multiplicity 2 else profile.multiplicity 1*(profile.multiplicity 1-1)

/-- ALL actual pole frames with ANY inventory-invariant survivor kernel.
The exact physical multiplicities are counted, never supplied as a premise. -/
theorem election_rmt_pole_frames_ENTIRE_weighted_survivor_SUM_IS_exact_numeric_multiplicity {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (exchange : Bool)
    (kernel : NumericCycleProfile→Nat)
    (invariant : ∀ first last,first.multiplicity=last.multiplicity→kernel first=kernel last) :
    ((electionRMTPhysicalFixedMPoleFrameListing vertices permutation exchange).elements.map (fun frame =>
      kernel (actualPermutationNumericProfile (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd)
        (electionRMTPhysicalFixedMSurvivorPermutation permutation exchange frame)))).sum=
      electionRMTPoleFrameMultiplicity (actualPermutationNumericProfile vertices permutation) exchange*
        kernel (electionRMTPoleRemovalProfile (actualPermutationNumericProfile vertices permutation) exchange) := by
  have constant := congrArg List.sum (List.map_congr_left (fun frame _ =>
    invariant _ _ (election_rmt_pole_frames_ENTIRE_actual_survivor_EACH_cycle_IS_removed_pole_profile vertices permutation exchange frame))
    (l := (electionRMTPhysicalFixedMPoleFrameListing vertices permutation exchange).elements))
  refine constant.trans ((sum_map_constant _ _).trans ?_)
  apply congrArg (fun size => size*kernel (electionRMTPoleRemovalProfile (actualPermutationNumericProfile vertices permutation) exchange))
  cases exchange with
  | false => exact election_rmt_pole_frames_ENTIRE_ordinary_count_IS_actual_fixed_point_FALLING_TWO vertices permutation
  | true => exact election_rmt_pole_frames_ENTIRE_exchanged_count_IS_TWO_actual_two_cycles vertices permutation

/-- ENTIRE ordered original M/native SOURCE frame sum now has exact
numeric fixed-pole/two-cycle multiplicity and its DERIVED survivor profile. -/
theorem election_rmt_pole_frames_ENTIRE_original_M_FRAME_SUM_IS_exact_numeric_factor {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (exchange : Bool) :
    electionRMTGlobalMarkedMNumericFrameSum vertices permutation exchange=
      electionRMTPoleFrameMultiplicity (actualPermutationNumericProfile vertices permutation) exchange*
        electionRMTMarkedMNumericFixedCount
          (electionRMTPoleRemovalProfile (actualPermutationNumericProfile vertices permutation) exchange) exchange :=
  election_rmt_pole_frames_ENTIRE_weighted_survivor_SUM_IS_exact_numeric_multiplicity vertices permutation exchange
    (fun profile => electionRMTMarkedMNumericFixedCount profile exchange)
    (fun first last same => election_rmt_pole_frames_ENTIRE_marked_M_count_inventory_invariant first last same exchange)

theorem election_rmt_pole_frames_ENTIRE_literal_GLOBAL_fixed_M_SOURCE_IS_exact_numeric_factor {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (exchange : Bool) :
    finiteCardinality ⟨electionRMTGlobalMarkedMFixedRawSourceListing vertices permutation exchange⟩=
      electionRMTPoleFrameMultiplicity (actualPermutationNumericProfile vertices permutation) exchange*
        electionRMTMarkedMNumericFixedCount
          (electionRMTPoleRemovalProfile (actualPermutationNumericProfile vertices permutation) exchange) exchange :=
  (election_rmt_global_M_ENTIRE_ALL_literal_fixed_SOURCE_IS_numeric_frame_sum vertices permutation exchange).trans
    (election_rmt_pole_frames_ENTIRE_original_M_FRAME_SUM_IS_exact_numeric_factor vertices permutation exchange)

theorem election_rmt_pole_frames_ENTIRE_original_GLOBAL_ordered_M_GRAPH_IS_exact_numeric_factor {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (exchange : Bool) :
    finiteCardinality ⟨electionRMTOriginalGlobalFixedOrderedMListing vertices permutation exchange⟩=
      electionRMTPoleFrameMultiplicity (actualPermutationNumericProfile vertices permutation) exchange*
        electionRMTMarkedMNumericFixedCount
          (electionRMTPoleRemovalProfile (actualPermutationNumericProfile vertices permutation) exchange) exchange :=
  (election_rmt_global_M_ENTIRE_ALL_ordered_fixed_original_graphs_IS_physical_frame_sum vertices permutation exchange).trans
    (election_rmt_pole_frames_ENTIRE_original_M_FRAME_SUM_IS_exact_numeric_factor vertices permutation exchange)

/-- Genuine all-order graph-only unordered M contribution, with NO physical
frame enumeration left. The original two-orientation quotient is exact. -/
noncomputable def electionRMTGlobalMExplicitPoleProfileCount (profile : NumericCycleProfile) : Nat :=
  (electionRMTPoleFrameMultiplicity profile false*
      electionRMTMarkedMNumericFixedCount (electionRMTPoleRemovalProfile profile false) false+
    electionRMTPoleFrameMultiplicity profile true*
      electionRMTMarkedMNumericFixedCount (electionRMTPoleRemovalProfile profile true) true)/2

theorem election_rmt_pole_frames_ENTIRE_original_GLOBAL_EULER_M_IS_explicit_numeric_profile {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) :
    finiteCardinality ⟨electionRMTOriginalGlobalFixedUnorderedMListing vertices permutation⟩=
      electionRMTGlobalMExplicitPoleProfileCount (actualPermutationNumericProfile vertices permutation) := by
  have twice := election_rmt_global_M_ENTIRE_TWO_times_unordered_fixed_IS_numeric_pole_frame_sums vertices permutation
  rw [election_rmt_pole_frames_ENTIRE_original_M_FRAME_SUM_IS_exact_numeric_factor,
    election_rmt_pole_frames_ENTIRE_original_M_FRAME_SUM_IS_exact_numeric_factor] at twice
  unfold electionRMTGlobalMExplicitPoleProfileCount
  omega

theorem election_rmt_pole_frames_ENTIRE_original_GLOBAL_M_numeric_DIV_TWO_remainder_ZERO {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) :
    (electionRMTPoleFrameMultiplicity (actualPermutationNumericProfile vertices permutation) false*
      electionRMTMarkedMNumericFixedCount (electionRMTPoleRemovalProfile (actualPermutationNumericProfile vertices permutation) false) false+
    electionRMTPoleFrameMultiplicity (actualPermutationNumericProfile vertices permutation) true*
      electionRMTMarkedMNumericFixedCount (electionRMTPoleRemovalProfile (actualPermutationNumericProfile vertices permutation) true) true)%2=0 := by
  have twice := election_rmt_global_M_ENTIRE_TWO_times_unordered_fixed_IS_numeric_pole_frame_sums vertices permutation
  rw [election_rmt_pole_frames_ENTIRE_original_M_FRAME_SUM_IS_exact_numeric_factor,
    election_rmt_pole_frames_ENTIRE_original_M_FRAME_SUM_IS_exact_numeric_factor] at twice
  omega

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- An actual population conjugacy retains the COMPLETE raw R-code,
genuine R degree, WHOLE object fixedness and EVERY full native state. -/
theorem election_rmt_native_profile_ENTIRE_R_transport_GENUINE_degree_fixed_FULL_native {U W : Type}
    (source : FiniteListing U) (target : FiniteListing W) (first : LabelIso U U) (last : LabelIso W W)
    (labels : LabelIso U W) (commutes : ∀ v,labels.forward (first.forward v)=last.forward (labels.forward v))
    (exchange : Bool) (degree : Nat) (state : ElectionOriginalBlockFiniteState) (code : ElectionRMTRingCode U)
    (genuine : (electionRMTRingBoundaryWord code).length=degree)
    (fixed : electionRMTRingCodeAction exchange first code=code) (native : electionRMTRingCodeNative source code=state) :
    (electionRMTRingBoundaryWord (electionRMTRingCodeAction false labels code)).length=degree ∧
    electionRMTRingCodeAction exchange last (electionRMTRingCodeAction false labels code)=electionRMTRingCodeAction false labels code ∧
    electionRMTRingCodeNative target (electionRMTRingCodeAction false labels code)=state := by
  have word := election_rmt_action_ENTIRE_ring_code_ALL_ordered_native_slots false labels source target code
  change electionRMTRingCodeNativeWord target (electionRMTRingCodeAction false labels code)=electionRMTRingCodeNativeWord source code at word
  have degreePreserved := (election_rmt_open_Gamma_ENTIRE_R_degree_IS_ALL_open_slots_PLUS_ONE target
    (electionRMTRingCodeAction false labels code)).trans
    ((congrArg (fun states => states.length+1) word).trans
      (election_rmt_open_Gamma_ENTIRE_R_degree_IS_ALL_open_slots_PLUS_ONE source code).symm)
  refine ⟨degreePreserved.trans genuine,?_,(election_rmt_action_ENTIRE_ring_code_FULL_native false labels source target code).trans native⟩
  apply (election_rmt_action_ENTIRE_ring_code_fixed_IFF_actual_GRAPH target last exchange _).mpr
  rw [election_rmt_action_ENTIRE_ring_code_GRAPH]
  exact (election_relation_ENTIRE_invariant_iff_transport_fixed _ _).mp
    (transported_permutation_invariant (electionPhysicalParallelInteriorLabels labels) _ _
      (election_sp_actual_return_ENTIRE_full_pole_action_conjugacy first last labels commutes exchange)
      ((election_relation_ENTIRE_invariant_iff_transport_fixed _ _).mpr
        ((election_rmt_action_ENTIRE_ring_code_fixed_IFF_actual_GRAPH source first exchange code).mp fixed)))

noncomputable def electionRMTOpenDegreeNativePopulationConjugacyLabels {U W : Type}
    (source : FiniteListing U) (target : FiniteListing W) (first : LabelIso U U) (last : LabelIso W W)
    (labels : LabelIso U W) (commutes : ∀ v,labels.forward (first.forward v)=last.forward (labels.forward v))
    (exchange : Bool) (degree : Nat) (state : ElectionOriginalBlockFiniteState) :
    LabelIso (ElectionRMTOpenFixedRingDegreeNative source first exchange degree state)
      (ElectionRMTOpenFixedRingDegreeNative target last exchange degree state) where
  forward code := ⟨electionRMTRingCodeAction false labels code.val,
    election_rmt_native_profile_ENTIRE_R_transport_GENUINE_degree_fixed_FULL_native source target first last labels commutes exchange degree state
      code.val code.property.1 code.property.2.1 code.property.2.2⟩
  backward code := ⟨electionRMTRingCodeAction false labels.symm code.val,
    election_rmt_native_profile_ENTIRE_R_transport_GENUINE_degree_fixed_FULL_native target source last first labels.symm
      (conjugate_backward_commutes labels first last commutes) exchange degree state
      code.val code.property.1 code.property.2.1 code.property.2.2⟩
  left_inverse code := Subtype.ext ((electionRMTRingCodeActionLabels false labels source target).left_inverse code.val)
  right_inverse code := Subtype.ext ((electionRMTRingCodeActionLabels false labels source target).right_inverse code.val)

noncomputable def electionRMTOpenDegreeNativeRingListing {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) (degree : Nat) (state : ElectionOriginalBlockFiniteState) :
    FiniteListing (ElectionRMTOpenFixedRingDegreeNative vertices permutation exchange degree state) :=
  subtypeListing (electionRMTAllRawRingCodeListing vertices) _

/-- Exact complete native GRAPH/histogram count is unchanged under a real
population conjugacy; no degree is inferred from a native-state key. -/
theorem election_rmt_native_profile_ENTIRE_R_histogram_count_CONJUGACY {U W : Type}
    (source : FiniteListing U) (target : FiniteListing W) (first : LabelIso U U) (last : LabelIso W W)
    (labels : LabelIso U W) (commutes : ∀ v,labels.forward (first.forward v)=last.forward (labels.forward v))
    (exchange : Bool) (degree : Nat) (state : ElectionOriginalBlockFiniteState) :
    electionRMTOpenGammaDegreeNumericHistogram source first exchange degree state=
      electionRMTOpenGammaDegreeNumericHistogram target last exchange degree state := by
  let initial := electionRMTOpenDegreeNativeRingListing source first exchange degree state
  let final := electionRMTOpenDegreeNativeRingListing target last exchange degree state
  let maps := electionRMTOpenDegreeNativePopulationConjugacyLabels source target first last labels commutes exchange degree state
  have count := bijection_listing_length initial final maps.forward maps.backward maps.left_inverse maps.right_inverse
  exact (election_rmt_histogram_ENTIRE_BOTH_modes_GENUINE_degree_native_GRAPH_numeric source first exchange degree state initial).symm.trans
    (count.trans (election_rmt_histogram_ENTIRE_BOTH_modes_GENUINE_degree_native_GRAPH_numeric target last exchange degree state final))

/-- Pure numeric-profile R factor. Its histogram columns use the proved
unfuelled Gamma evaluator and retain the genuine original R degree. -/
noncomputable def electionRMTOpenDegreeNumericProfileCount (profile : NumericCycleProfile)
    (exchange : Bool) (degree : Nat) (state : ElectionOriginalBlockFiniteState) : Nat :=
  electionRMTOpenGammaDegreeNumericHistogram (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) exchange degree state

theorem election_rmt_native_profile_ENTIRE_R_histogram_IS_numeric_profile {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (exchange : Bool) (degree : Nat)
    (state : ElectionOriginalBlockFiniteState) :
    electionRMTOpenGammaDegreeNumericHistogram vertices permutation exchange degree state=
      electionRMTOpenDegreeNumericProfileCount (actualPermutationNumericProfile vertices permutation) exchange degree state :=
  let profile := actualPermutationNumericProfile vertices permutation
  let labels := numericCycleProfileSourceLabels vertices permutation profile rfl
  election_rmt_native_profile_ENTIRE_R_histogram_count_CONJUGACY vertices (numericCycleProfileVertexListing profile)
    permutation (numericCycleProfilePermutation profile) labels (numeric_cycle_profile_source_labels_commutes _ _ _ _) exchange degree state

theorem election_rmt_native_profile_ENTIRE_R_count_inventory_invariant (first last : NumericCycleProfile)
    (same : first.multiplicity=last.multiplicity) (exchange : Bool) (degree : Nat) (state : ElectionOriginalBlockFiniteState) :
    electionRMTOpenDegreeNumericProfileCount first exchange degree state=electionRMTOpenDegreeNumericProfileCount last exchange degree state :=
  let source := numericCycleProfileVertexListing first
  let initial := numericCycleProfilePermutation first
  let inventory := (numeric_cycle_profile_permutation_inventory first).trans same
  let labels := numericCycleProfileSourceLabels source initial last inventory
  election_rmt_native_profile_ENTIRE_R_histogram_count_CONJUGACY source (numericCycleProfileVertexListing last)
    initial (numericCycleProfilePermutation last) labels (numeric_cycle_profile_source_labels_commutes _ _ _ _) exchange degree state

/-- Actual complete irreducible GRAPH/native fibers conjugate for ALL states,
including states with empty fibers; actual pole-exchanged fixedness is retained. -/
theorem election_rmt_native_profile_ENTIRE_complete_Gamma_GRAPH_count_CONJUGACY {U W : Type}
    (source : FiniteListing U) (target : FiniteListing W) (first : LabelIso U U) (last : LabelIso W W)
    (labels : LabelIso U W) (commutes : ∀ v,labels.forward (first.forward v)=last.forward (labels.forward v))
    (exchange : Bool) (state : ElectionOriginalBlockFiniteState) :
    electionSPActualGammaNativeCount source first exchange state=electionSPActualGammaNativeCount target last exchange state := by
  let maps := restrictedLabelIso (electionSPActualReturnedIrreducibleConjugacyLabels first last labels commutes exchange)
    (fun factor => electionOriginalBlockFiniteCode factor.val.val (Sum.inl 0) (Sum.inl 1)=state)
    (fun factor => electionOriginalBlockFiniteCode factor.val.val (Sum.inl 0) (Sum.inl 1)=state)
    (fun factor => Iff.of_eq (congrArg (fun native => native=state)
      (election_sp_concat_ENTIRE_factor_original_code_invariant labels factor.val)).symm)
  exact cardinality_bijection _ _ maps.forward maps.backward maps.left_inverse maps.right_inverse

theorem election_rmt_native_profile_ENTIRE_complete_Gamma_getter_inventory_invariant
    (first last : NumericCycleProfile) (same : first.multiplicity=last.multiplicity)
    (exchange : Bool) (state : ElectionOriginalBlockFiniteState) :
    electionRMTCompleteNumericGammaNativeGetter first exchange state=electionRMTCompleteNumericGammaNativeGetter last exchange state := by
  by_cases generated : ElectionSPGeneratedState state
  · simp only [electionRMTCompleteNumericGammaNativeGetter,dite_eq_left generated]
    let source := numericCycleProfileVertexListing first
    let target := numericCycleProfileVertexListing last
    let initial := numericCycleProfilePermutation first
    let final := numericCycleProfilePermutation last
    let inventory := (numeric_cycle_profile_permutation_inventory first).trans same
    let labels := numericCycleProfileSourceLabels source initial last inventory
    let code : ElectionSPFiniteNetworkState := ⟨state,generated⟩
    exact (election_sp_unfuelled_ENTIRE_BOTH_pole_Gamma_evaluator_IS_actual_count first exchange code).trans
      ((election_sp_gamma_SET_ENTIRE_actual_Gamma_getter_IS_raw_native_count first exchange code).trans
        ((election_rmt_native_profile_ENTIRE_complete_Gamma_GRAPH_count_CONJUGACY source target initial final labels
          (numeric_cycle_profile_source_labels_commutes _ _ _ _) exchange state).trans
          ((election_sp_gamma_SET_ENTIRE_actual_Gamma_getter_IS_raw_native_count last exchange code).symm.trans
            (election_sp_unfuelled_ENTIRE_BOTH_pole_Gamma_evaluator_IS_actual_count last exchange code).symm)))
  · simp only [electionRMTCompleteNumericGammaNativeGetter,dite_eq_right generated]


abbrev ElectionRMTInvariantSplitSupport {U : Type} (permutation : LabelIso U U) :=
  {selected : InvariantPredicate permutation // Nonempty {v : U // selected.val v} ∧ Nonempty {v : U // ¬selected.val v}}

/-- BOTH literal fixed selected-stock / actual invariant two-nonempty-stock
maps. The inverse derives the literal pullback equality from invariance. -/
def electionRMTActualInvariantSplitSupportLabels {U : Type} (permutation : LabelIso U U) :
    LabelIso (ElectionRMTCyclicInvariantMSelected permutation) (ElectionRMTInvariantSplitSupport permutation) where
  forward selected := ⟨electionRMTNativeSelectedInvariantPredicate permutation selected,
    (by obtain ⟨v,inside⟩ := selected.val.property;exact ⟨⟨v,inside⟩⟩),selected.property.2⟩
  backward selected := ⟨⟨selected.val.val,by obtain ⟨v⟩ := selected.property.1;exact ⟨v.val,v.property⟩⟩,
    (by
      apply Subtype.ext
      funext v
      apply propext
      exact (selected.val.property (permutation.backward v)).trans (by rw [permutation.right_inverse])),selected.property.2⟩
  left_inverse _ := Subtype.ext (Subtype.ext rfl)
  right_inverse _ := Subtype.ext (Subtype.ext rfl)

noncomputable def electionRMTActualInvariantSplitSupportListing {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) : FiniteListing (ElectionRMTInvariantSplitSupport permutation) :=
  subtypeListing (invariantPredicateListing vertices permutation) _

/-- ALL complete original native pairs, with exact two-nonempty support guard.
There is no child or prefix acceptance test; the original FINAL pair gate is
retained in its entire finite pair stock. -/
noncomputable def electionRMTNativePairProfileWeight (selected remainder : NumericCycleProfile)
    (exchange : Bool) (degree : Nat) : Nat :=
  if 0<numericCycleProfileWeight selected ∧ 0<numericCycleProfileWeight remainder then
    (electionRMTClosingNativeAcceptedPairListing.elements.map (fun states =>
      electionRMTOpenDegreeNumericProfileCount selected exchange degree states.val.fst*
        electionRMTCompleteNumericGammaNativeGetter remainder exchange states.val.snd)).sum
  else 0

theorem election_rmt_native_profile_ENTIRE_pair_weight_inventory_invariant
    (selected next remainder rest : NumericCycleProfile) (first : selected.multiplicity=next.multiplicity)
    (last : remainder.multiplicity=rest.multiplicity) (exchange : Bool) (degree : Nat) :
    electionRMTNativePairProfileWeight selected remainder exchange degree=electionRMTNativePairProfileWeight next rest exchange degree := by
  unfold electionRMTNativePairProfileWeight
  rw [numeric_cycle_profile_weight_invariant selected next first,numeric_cycle_profile_weight_invariant remainder rest last]
  split
  · apply congrArg List.sum
    apply List.map_congr_left
    intro states _
    exact (congrArg (fun size : Nat => size*electionRMTCompleteNumericGammaNativeGetter remainder exchange states.val.snd)
      (election_rmt_native_profile_ENTIRE_R_count_inventory_invariant selected next first exchange degree states.val.fst)).trans
        (congrArg (fun size : Nat => electionRMTOpenDegreeNumericProfileCount next exchange degree states.val.fst*size)
          (election_rmt_native_profile_ENTIRE_complete_Gamma_getter_inventory_invariant remainder rest last exchange states.val.snd))
  · rfl

theorem election_rmt_native_profile_ENTIRE_actual_support_nonempty_IFF_numeric_mass {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (selected : InvariantPredicate permutation) :
    (Nonempty {v : U // selected.val v} ∧ Nonempty {v : U // ¬selected.val v})↔
      (0<numericCycleProfileWeight (actualMarkedNumericProfile vertices permutation selected) ∧
        0<numericCycleProfileWeight (actualUnmarkedNumericProfile vertices permutation selected)) := by
  let inside := subtypeListing vertices selected.val
  let outside := subtypeListing vertices (complementInvariantPredicate permutation selected).val
  have first := actual_permutation_numeric_profile_weight inside (invariantSubsetPermutation permutation selected)
  have last := actual_permutation_numeric_profile_weight outside
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
  exact and_congr
    ((election_finite_listing_ENTIRE_nonempty_positive inside).trans (Iff.of_eq (congrArg (fun n => 0<n) first.symm)))
    ((election_finite_listing_ENTIRE_nonempty_positive outside).trans (Iff.of_eq (congrArg (fun n => 0<n) last.symm)))

/-- The full original physical parent convolution is now an independent
ALL-invariant-support sum, depending ONLY on genuine selected/complement
cycle profiles and retaining the FULL native pair gate. -/
theorem election_rmt_native_profile_ENTIRE_parent_convolution_IS_actual_invariant_support_SUM {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (exchange : Bool) (degree : Nat) :
    electionRMTNativeHistogramConvolutionCount vertices permutation exchange degree=
      ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
        electionRMTNativePairProfileWeight (actualMarkedNumericProfile vertices permutation selected)
          (actualUnmarkedNumericProfile vertices permutation selected) exchange degree)).sum := by
  let weight := fun selected : InvariantPredicate permutation => electionRMTNativePairProfileWeight
    (actualMarkedNumericProfile vertices permutation selected) (actualUnmarkedNumericProfile vertices permutation selected) exchange degree
  have normalize : electionRMTNativeHistogramConvolutionCount vertices permutation exchange degree=
      ((electionRMTCyclicInvariantMSelectedListing vertices permutation).elements.map (fun selected =>
        weight (electionRMTNativeSelectedInvariantPredicate permutation selected))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro selected _
    have filled : Nonempty {v : U // selected.val.val v} := by
      obtain ⟨v,inside⟩ := selected.val.property
      exact ⟨⟨v,inside⟩⟩
    have positive := (election_rmt_native_profile_ENTIRE_actual_support_nonempty_IFF_numeric_mass vertices permutation
      (electionRMTNativeSelectedInvariantPredicate permutation selected)).mp ⟨filled,selected.property.2⟩
    change _=electionRMTNativePairProfileWeight _ _ exchange degree
    unfold electionRMTNativePairProfileWeight
    rw [ite_eq_left positive]
    apply congrArg List.sum
    apply List.map_congr_left
    intro states _
    exact congrArg (fun size : Nat => size*electionRMTCompleteNumericGammaNativeGetter
      (actualPermutationNumericProfile (subtypeListing vertices (fun v => ¬selected.val.val v))
        (electionRMTNativeComplementPermutation permutation selected)) exchange states.val.snd)
      (election_rmt_native_profile_ENTIRE_R_histogram_IS_numeric_profile (subtypeListing vertices selected.val.val)
        (electionRMTNativeSelectedPermutation permutation selected) exchange degree states.val.fst)
  have reindex := weighted_sum_relabel (electionRMTCyclicInvariantMSelectedListing vertices permutation)
    (electionRMTActualInvariantSplitSupportListing vertices permutation) (electionRMTActualInvariantSplitSupportLabels permutation)
    (fun selected => weight (electionRMTNativeSelectedInvariantPredicate permutation selected)) (fun selected => weight selected.val) (fun _ => rfl)
  have filtered := weighted_subtype_sum (invariantPredicateListing vertices permutation)
    (fun selected => Nonempty {v : U // selected.val v} ∧ Nonempty {v : U // ¬selected.val v}) weight
  refine normalize.trans (reindex.trans (filtered.trans (congrArg List.sum (List.map_congr_left (fun selected _ => ?_)))))
  by_cases nonempty : Nonempty {v : U // selected.val v} ∧ Nonempty {v : U // ¬selected.val v}
  · exact ite_eq_left nonempty
  · rw [ite_eq_right nonempty]
    have missing := mt (election_rmt_native_profile_ENTIRE_actual_support_nonempty_IFF_numeric_mass vertices permutation selected).mpr nonempty
    exact (ite_eq_right missing).symm

def electionRMTSupportCycleBinomial (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) : Nat :=
  ((finListing (profile.bound+1)).elements.map (fun length => Binomial (profile.multiplicity length.val) (selected length).val)).prod

/-- Natural-valued form of the protected actual cycle-vector grouping.
The exact binomial multiplicity is inherited from the full physical selection
bijection, including empty and unsupported boundary populations. -/
theorem election_rmt_native_profile_ENTIRE_actual_invariant_selection_NAT_binomial_SUM {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (weight : NumericCycleProfile→NumericCycleProfile→Nat)
    (invariant : ∀ a b c d,a.multiplicity=b.multiplicity→c.multiplicity=d.multiplicity→weight a c=weight b d) :
    ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
      weight (actualMarkedNumericProfile vertices permutation selected) (actualUnmarkedNumericProfile vertices permutation selected))).sum=
    ((numericCycleSelectionVectorListing (actualPermutationNumericProfile vertices permutation)).elements.map (fun selected =>
      electionRMTSupportCycleBinomial (actualPermutationNumericProfile vertices permutation) selected*
        weight (numericCycleSelectedProfile (actualPermutationNumericProfile vertices permutation) selected)
          (numericCycleRemainderProfile (actualPermutationNumericProfile vertices permutation) selected))).sum := by
  apply Int.ofNat_inj.mp
  have grouped := actual_invariant_selection_numeric_profile_sum vertices permutation
    (fun first last => (weight first last : Int))
    (fun a b c d first last => congrArg Int.ofNat (invariant a b c d first last))
  have left := sum_map_nat_cast (invariantPredicateListing vertices permutation).elements (fun selected =>
    weight (actualMarkedNumericProfile vertices permutation selected) (actualUnmarkedNumericProfile vertices permutation selected))
  have right := sum_map_nat_cast (numericCycleSelectionVectorListing (actualPermutationNumericProfile vertices permutation)).elements (fun selected =>
    electionRMTSupportCycleBinomial (actualPermutationNumericProfile vertices permutation) selected*
      weight (numericCycleSelectedProfile (actualPermutationNumericProfile vertices permutation) selected)
        (numericCycleRemainderProfile (actualPermutationNumericProfile vertices permutation) selected))
  refine left.symm.trans (grouped.trans (Eq.trans ?_ right))
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  rw [election_focus_SET_ENTIRE_binomial_nat_cast]
  exact (Int.natCast_mul _ _).symm

/-- Numerical selected/support cycle-vector convolution. BOTH stock sizes,
genuine R degree and FULL final native acceptance remain explicit. -/
noncomputable def electionRMTNativeCycleProfileConvolutionCount (profile : NumericCycleProfile) (exchange : Bool) (degree : Nat) : Nat :=
  ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
    electionRMTSupportCycleBinomial profile selected*
      electionRMTNativePairProfileWeight (numericCycleSelectedProfile profile selected)
        (numericCycleRemainderProfile profile selected) exchange degree)).sum

theorem election_rmt_native_profile_ENTIRE_parent_convolution_IS_exact_cycle_BINOMIAL {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) (exchange : Bool) (degree : Nat) :
    electionRMTNativeHistogramConvolutionCount vertices permutation exchange degree=
      electionRMTNativeCycleProfileConvolutionCount (actualPermutationNumericProfile vertices permutation) exchange degree :=
  (election_rmt_native_profile_ENTIRE_parent_convolution_IS_actual_invariant_support_SUM vertices permutation exchange degree).trans
    (election_rmt_native_profile_ENTIRE_actual_invariant_selection_NAT_binomial_SUM vertices permutation
      (fun first last => electionRMTNativePairProfileWeight first last exchange degree)
      (fun a b c d first last => election_rmt_native_profile_ENTIRE_pair_weight_inventory_invariant a b c d first last exchange degree))


theorem election_rmt_native_profile_ENTIRE_canonical_selection_NAT_binomial_SUM
    (profile : NumericCycleProfile) (weight : NumericCycleProfile→NumericCycleProfile→Nat)
    (invariant : ∀ a b c d,a.multiplicity=b.multiplicity→c.multiplicity=d.multiplicity→weight a c=weight b d) :
    ((invariantPredicateListing (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)).elements.map (fun selected =>
      weight (actualMarkedNumericProfile (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) selected)
        (actualUnmarkedNumericProfile (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) selected))).sum=
    ((numericCycleSelectionVectorListing profile).elements.map (fun selected => electionRMTSupportCycleBinomial profile selected*
      weight (numericCycleSelectedProfile profile selected) (numericCycleRemainderProfile profile selected))).sum := by
  apply Int.ofNat_inj.mp
  have grouped := numeric_invariant_selection_profile_sum profile (fun first last => (weight first last : Int))
    (fun a b c d first last => congrArg Int.ofNat (invariant a b c d first last))
  have left := sum_map_nat_cast
    (invariantPredicateListing (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)).elements (fun selected =>
      weight (actualMarkedNumericProfile (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) selected)
        (actualUnmarkedNumericProfile (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) selected))
  have right := sum_map_nat_cast (numericCycleSelectionVectorListing profile).elements (fun selected => electionRMTSupportCycleBinomial profile selected*
    weight (numericCycleSelectedProfile profile selected) (numericCycleRemainderProfile profile selected))
  refine left.symm.trans (grouped.trans (Eq.trans ?_ right))
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  rw [election_focus_SET_ENTIRE_binomial_nat_cast]
  exact (Int.natCast_mul _ _).symm

/-- Numeric RM convolution depends on the actual cycle inventory, never on
its presentation/bound. The proof transports ALL invariant physical stocks. -/
theorem election_rmt_native_profile_ENTIRE_RM_convolution_inventory_invariant
    (first last : NumericCycleProfile) (same : first.multiplicity=last.multiplicity) (exchange : Bool) (degree : Nat) :
    electionRMTNativeCycleProfileConvolutionCount first exchange degree=electionRMTNativeCycleProfileConvolutionCount last exchange degree := by
  let source := numericCycleProfileVertexListing first
  let target := numericCycleProfileVertexListing last
  let initial := numericCycleProfilePermutation first
  let final := numericCycleProfilePermutation last
  let inventory := (numeric_cycle_profile_permutation_inventory first).trans same
  let labels := numericCycleProfileSourceLabels source initial last inventory
  let commutes := numeric_cycle_profile_source_labels_commutes source initial last inventory
  let marks := invariantPredicateRelabelLabels labels initial final commutes
  let weight := fun selected remainder => electionRMTNativePairProfileWeight selected remainder exchange degree
  have invariant : ∀ a b c d,a.multiplicity=b.multiplicity→c.multiplicity=d.multiplicity→weight a c=weight b d :=
    fun a b c d f l => election_rmt_native_profile_ENTIRE_pair_weight_inventory_invariant a b c d f l exchange degree
  have moved := weighted_sum_relabel (invariantPredicateListing source initial) (invariantPredicateListing target final) marks
    (fun selected => weight (actualMarkedNumericProfile source initial selected) (actualUnmarkedNumericProfile source initial selected))
    (fun selected => weight (actualMarkedNumericProfile target final selected) (actualUnmarkedNumericProfile target final selected)) (by
      intro selected
      have compatible : ∀ v,selected.val v↔(marks.forward selected).val (labels.forward v) := by
        intro v
        change selected.val v↔selected.val (labels.backward (labels.forward v))
        rw [labels.left_inverse]
      exact invariant _ _ _ _
        (actual_marked_numeric_profile_relabel source target labels initial final commutes selected (marks.forward selected) compatible)
        (actual_unmarked_numeric_profile_relabel source target labels initial final commutes selected (marks.forward selected) compatible))
  exact (election_rmt_native_profile_ENTIRE_canonical_selection_NAT_binomial_SUM first weight invariant).symm.trans
    (moved.trans (election_rmt_native_profile_ENTIRE_canonical_selection_NAT_binomial_SUM last weight invariant))

/-- Both outer physical enumerations disappear: actual pole frames supply
their exact c1(c1-1)/TWO*c2 factor; actual selected/complement stocks supply
the exact cycle-binomial convolution on the DERIVED survivor profile. -/
theorem election_rmt_native_profile_ENTIRE_RM_FRAME_SUM_IS_exact_pole_factor_and_cycle_BINOMIAL {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (exchange : Bool) (degree : Nat) :
    electionRMTActualRMNativeHistogramFrameSum vertices permutation exchange degree=
      electionRMTPoleFrameMultiplicity (actualPermutationNumericProfile vertices permutation) exchange*
        electionRMTNativeCycleProfileConvolutionCount
          (electionRMTPoleRemovalProfile (actualPermutationNumericProfile vertices permutation) exchange) exchange degree := by
  have normalize := congrArg List.sum (List.map_congr_left (fun frame _ =>
    election_rmt_native_profile_ENTIRE_parent_convolution_IS_exact_cycle_BINOMIAL
      (ordinaryTwoMarkListing vertices frame.val.val.fst frame.val.val.snd)
      (electionRMTPhysicalFixedMSurvivorPermutation permutation exchange frame) exchange degree)
    (l := (electionRMTPhysicalFixedMPoleFrameListing vertices permutation exchange).elements))
  exact normalize.trans (election_rmt_pole_frames_ENTIRE_weighted_survivor_SUM_IS_exact_numeric_multiplicity vertices permutation exchange
    (fun profile => electionRMTNativeCycleProfileConvolutionCount profile exchange degree)
    (fun first last same => election_rmt_native_profile_ENTIRE_RM_convolution_inventory_invariant first last same exchange degree))

/-- ENTIRE literal GLOBAL fixed RM SOURCE, EITHER actual pole mode, equals
the exact numeric pole-factor/cycle-binomial/native-word histogram formula.
ALL full native outputs and the FINAL original pair gate remain present. -/
theorem election_rmt_native_profile_ENTIRE_literal_GLOBAL_RM_SOURCE_IS_exact_numeric_pole_cycle_formula {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (exchange : Bool) (degree : Nat) :
    finiteCardinality ⟨electionRMTLiteralPoleFixedRMSourceListing vertices permutation degree exchange⟩=
      electionRMTPoleFrameMultiplicity (actualPermutationNumericProfile vertices permutation) exchange*
        electionRMTNativeCycleProfileConvolutionCount
          (electionRMTPoleRemovalProfile (actualPermutationNumericProfile vertices permutation) exchange) exchange degree :=
  (election_rmt_frame_RM_ENTIRE_ALL_FINITE_literal_SOURCE_IS_actual_FRAME_SUM vertices permutation exchange degree).trans
    ((election_rmt_native_cells_ENTIRE_actual_NATIVE_FRAME_SUM_IS_complete_SOURCE_FRAME_SUM vertices permutation exchange degree).symm.trans
      ((election_rmt_same_stock_ENTIRE_actual_NATIVE_FRAME_SUM_EXACT vertices permutation exchange degree).trans
        ((election_rmt_histogram_ENTIRE_actual_NATIVE_FRAME_SUM_IS_unfuelled_numeric vertices permutation exchange degree).trans
          (election_rmt_native_profile_ENTIRE_RM_FRAME_SUM_IS_exact_pole_factor_and_cycle_BINOMIAL vertices permutation exchange degree))))

/-- Genuine original graph-only Euler RM count. ALL labels/physical stocks
have been counted by derived pole and support-cycle multiplicities; every
native R-word/Gamma factor uses its proved unfuelled histogram evaluator. -/
noncomputable def electionRMTGlobalRMExplicitPoleCycleProfileCount (profile : NumericCycleProfile) (degree : Nat) : Nat :=
  (electionRMTPoleFrameMultiplicity profile false*
      electionRMTNativeCycleProfileConvolutionCount (electionRMTPoleRemovalProfile profile false) false degree+
    electionRMTPoleFrameMultiplicity profile true*
      electionRMTNativeCycleProfileConvolutionCount (electionRMTPoleRemovalProfile profile true) true degree)/2

theorem election_rmt_native_profile_ENTIRE_original_GLOBAL_EULER_RM_IS_explicit_numeric_profile {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) :
    finiteCardinality ⟨electionRMTOriginalGlobalFixedRMDegreeListing vertices permutation degree⟩=
      electionRMTGlobalRMExplicitPoleCycleProfileCount (actualPermutationNumericProfile vertices permutation) degree := by
  have twice := election_rmt_histogram_ENTIRE_BOTH_unfuelled_native_FRAME_SUMS_IS_TWO_original_GRAPH_EULER_RM vertices permutation degree
  rw [election_rmt_native_profile_ENTIRE_RM_FRAME_SUM_IS_exact_pole_factor_and_cycle_BINOMIAL,
    election_rmt_native_profile_ENTIRE_RM_FRAME_SUM_IS_exact_pole_factor_and_cycle_BINOMIAL] at twice
  unfold electionRMTGlobalRMExplicitPoleCycleProfileCount
  omega

theorem election_rmt_native_profile_ENTIRE_original_GLOBAL_EULER_RM_numeric_DIV_TWO_remainder_ZERO {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) :
    (electionRMTPoleFrameMultiplicity (actualPermutationNumericProfile vertices permutation) false*
      electionRMTNativeCycleProfileConvolutionCount (electionRMTPoleRemovalProfile (actualPermutationNumericProfile vertices permutation) false) false degree+
    electionRMTPoleFrameMultiplicity (actualPermutationNumericProfile vertices permutation) true*
      electionRMTNativeCycleProfileConvolutionCount (electionRMTPoleRemovalProfile (actualPermutationNumericProfile vertices permutation) true) true degree)%2=0 := by
  have twice := election_rmt_histogram_ENTIRE_BOTH_unfuelled_native_FRAME_SUMS_IS_TWO_original_GRAPH_EULER_RM vertices permutation degree
  rw [election_rmt_native_profile_ENTIRE_RM_FRAME_SUM_IS_exact_pole_factor_and_cycle_BINOMIAL,
    election_rmt_native_profile_ENTIRE_RM_FRAME_SUM_IS_exact_pole_factor_and_cycle_BINOMIAL] at twice
  omega

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The complete actual physical degree-source population, in BOTH
external directions, with all allocation/Gamma payloads retained. -/
noncomputable def electionRMTDegreeSourcePopulationLabels {V W : Type}
    (source : FiniteListing V) (target : FiniteListing W) (labels : LabelIso V W) (degree : Nat) :
    LabelIso (ElectionRMTPhysicalCyclicDegreeSource source degree) (ElectionRMTPhysicalCyclicDegreeSource target degree) where
  forward := electionRMTPhysicalDegreeExternalAction source target labels
  backward := electionRMTPhysicalDegreeExternalAction target source labels.symm
  left_inverse point := Subtype.ext (election_rmt_phase_ENTIRE_external_LEFT_inverse source target labels point.val)
  right_inverse point := Subtype.ext (election_rmt_phase_ENTIRE_external_RIGHT_inverse source target labels point.val)

theorem election_rmt_signed_graph_word_ENTIRE_degree_external_COMPOSITION {V W X : Type}
    (source : FiniteListing V) (middle : FiniteListing W) (target : FiniteListing X)
    (first : LabelIso V W) (last : LabelIso W X) {degree : Nat} (point : ElectionRMTPhysicalCyclicDegreeSource source degree) :
    electionRMTPhysicalDegreeExternalAction middle target last (electionRMTPhysicalDegreeExternalAction source middle first point)=
      electionRMTPhysicalDegreeExternalAction source target (first.trans last) point :=
  Subtype.ext (election_rmt_phase_ENTIRE_external_COMPOSITION source middle target first last point.val)

theorem election_rmt_signed_graph_word_ENTIRE_degree_external_CONJUGACY {V W : Type}
    (source : FiniteListing V) (target : FiniteListing W) (first : LabelIso V V) (last : LabelIso W W)
    (labels : LabelIso V W) (commutes : ∀ v,labels.forward (first.forward v)=last.forward (labels.forward v))
    {degree : Nat} (point : ElectionRMTPhysicalCyclicDegreeSource source degree) :
    electionRMTPhysicalDegreeExternalAction source target labels (electionRMTPhysicalDegreeExternalAction source source first point)=
      electionRMTPhysicalDegreeExternalAction target target last (electionRMTPhysicalDegreeExternalAction source target labels point) := by
  have natural : first.trans labels=labels.trans last := label_iso_ext commutes
  rw [election_rmt_signed_graph_word_ENTIRE_degree_external_COMPOSITION,
    election_rmt_signed_graph_word_ENTIRE_degree_external_COMPOSITION,natural]

/-- BOTH compensated-source maps for EACH actual signed phase. Neither
whole-object fixedness nor raw Gamma payloads are replaced by native keys. -/
noncomputable def electionRMTSignedPhasePopulationConjugacyLabels {V W : Type}
    (source : FiniteListing V) (target : FiniteListing W) (first : LabelIso V V) (last : LabelIso W W)
    (labels : LabelIso V W) (commutes : ∀ v,labels.forward (first.forward v)=last.forward (labels.forward v))
    (degree : Nat) (phase : Fin degree×Bool) :
    LabelIso (ElectionRMTCompensatedFixedRSource source first degree phase)
      (ElectionRMTCompensatedFixedRSource target last degree phase) where
  forward point := ⟨electionRMTPhysicalDegreeExternalAction source target labels point.val,
    (election_rmt_signed_graph_word_ENTIRE_degree_external_CONJUGACY source target first last labels commutes point.val).symm.trans
      ((congrArg (electionRMTPhysicalDegreeExternalAction source target labels) point.property).trans
        (election_rmt_phase_ENTIRE_external_COMMUTES_ALL_FINITE_dihedral_phases source target labels phase point.val))⟩
  backward point := ⟨electionRMTPhysicalDegreeExternalAction target source labels.symm point.val,
    (election_rmt_signed_graph_word_ENTIRE_degree_external_CONJUGACY target source last first labels.symm
      (conjugate_backward_commutes labels first last commutes) point.val).symm.trans
      ((congrArg (electionRMTPhysicalDegreeExternalAction target source labels.symm) point.property).trans
        (election_rmt_phase_ENTIRE_external_COMMUTES_ALL_FINITE_dihedral_phases target source labels.symm phase point.val))⟩
  left_inverse point := Subtype.ext ((electionRMTDegreeSourcePopulationLabels source target labels degree).left_inverse point.val)
  right_inverse point := Subtype.ext ((electionRMTDegreeSourcePopulationLabels source target labels degree).right_inverse point.val)

/-- EXACT phase-fiber criterion. Whole original graph fixedness and the
literal COMPLETE physical boundary-word covariance suffice to recover ALL
raw source payloads. The private permutation has no extra period premise. -/
theorem election_rmt_signed_graph_word_ENTIRE_compensated_SOURCE_IFF_WHOLE_graph_and_literal_WORD {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (point : ElectionRMTPhysicalCyclicDegreeSource vertices degree) :
    electionRMTPhysicalDegreeExternalAction vertices vertices permutation point=electionRMTPhysicalDihedralPhaseAction vertices phase point↔
      transportedRelation permutation (electionRMTPhysicalCyclicSourceGraph vertices point.val)=electionRMTPhysicalCyclicSourceGraph vertices point.val ∧
      (electionRMTPhysicalCyclicBoundaryWord vertices point.val).map permutation.forward=
        electionRMTCyclicIterate electionRMTCyclicWordRight phase.fst.val
          (if phase.snd then (electionRMTPhysicalCyclicBoundaryWord vertices point.val).reverse else electionRMTPhysicalCyclicBoundaryWord vertices point.val) := by
  constructor
  · intro fixed
    have graphs := congrArg (fun value : ElectionRMTPhysicalCyclicDegreeSource vertices degree => electionRMTPhysicalCyclicSourceGraph vertices value.val) fixed
    have words := congrArg (fun value : ElectionRMTPhysicalCyclicDegreeSource vertices degree => electionRMTPhysicalCyclicBoundaryWord vertices value.val) fixed
    exact ⟨(election_rmt_phase_ENTIRE_external_WHOLE_original_physical_graph vertices vertices permutation point.val).symm.trans
      (graphs.trans (election_rmt_phase_ENTIRE_FINITE_dihedral_SAME_WHOLE_graph vertices phase point)),
      (election_rmt_phase_ENTIRE_external_COMPLETE_physical_WORD vertices vertices permutation point.val).symm.trans
        (words.trans (election_rmt_phase_ENTIRE_FINITE_dihedral_COMPLETE_physical_WORD vertices phase point))⟩
  · rintro ⟨graphs,words⟩
    have sameWord : electionRMTPhysicalCyclicBoundaryWord vertices (electionRMTPhysicalDegreeExternalAction vertices vertices permutation point).val=
        electionRMTPhysicalCyclicBoundaryWord vertices (electionRMTPhysicalDihedralPhaseAction vertices phase point).val :=
      (election_rmt_phase_ENTIRE_external_COMPLETE_physical_WORD vertices vertices permutation point.val).trans
        (words.trans (election_rmt_phase_ENTIRE_FINITE_dihedral_COMPLETE_physical_WORD vertices phase point).symm)
    apply Subtype.ext
    apply election_rmt_cyclic_rotation_ENTIRE_physical_SOURCE_ext vertices
    · exact election_rmt_cyclic_rotation_ENTIRE_physical_SOURCE_WORD_determines_actual_pair vertices _ _ sameWord
    · exact (election_rmt_phase_ENTIRE_external_WHOLE_original_physical_graph vertices vertices permutation point.val).trans
        (graphs.trans (election_rmt_phase_ENTIRE_FINITE_dihedral_SAME_WHOLE_graph vertices phase point).symm)
    · intro v
      rw [election_rmt_cyclic_rotation_ENTIRE_physical_SOURCE_actual_R_ALL_physical_WORD,
        election_rmt_cyclic_rotation_ENTIRE_physical_SOURCE_actual_R_ALL_physical_WORD,sameWord]

abbrev ElectionRMTSignedGraphWordSource {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (degree : Nat) (phase : Fin degree×Bool) :=
  {point : ElectionRMTPhysicalCyclicDegreeSource vertices degree //
    transportedRelation permutation (electionRMTPhysicalCyclicSourceGraph vertices point.val)=electionRMTPhysicalCyclicSourceGraph vertices point.val ∧
    (electionRMTPhysicalCyclicBoundaryWord vertices point.val).map permutation.forward=
      electionRMTCyclicIterate electionRMTCyclicWordRight phase.fst.val
        (if phase.snd then (electionRMTPhysicalCyclicBoundaryWord vertices point.val).reverse else electionRMTPhysicalCyclicBoundaryWord vertices point.val)}

/-- BOTH complete direct-source/action and original WHOLE-graph/literal-word
fiber maps are identity on EVERY raw physical source coordinate. -/
def electionRMTSignedPhaseGraphWordLabels {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (degree : Nat) (phase : Fin degree×Bool) :
    LabelIso (ElectionRMTCompensatedFixedRSource vertices permutation degree phase)
      (ElectionRMTSignedGraphWordSource vertices permutation degree phase) where
  forward point := ⟨point.val,(election_rmt_signed_graph_word_ENTIRE_compensated_SOURCE_IFF_WHOLE_graph_and_literal_WORD vertices permutation phase point.val).mp point.property⟩
  backward point := ⟨point.val,(election_rmt_signed_graph_word_ENTIRE_compensated_SOURCE_IFF_WHOLE_graph_and_literal_WORD vertices permutation phase point.val).mpr point.property⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

noncomputable def electionRMTSignedGraphWordSourceListing {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (degree : Nat) (phase : Fin degree×Bool) :
    FiniteListing (ElectionRMTSignedGraphWordSource vertices permutation degree phase) := by
  let sources := electionRMTCompensatedFixedRSourceListing vertices permutation degree phase
  let labels := electionRMTSignedPhaseGraphWordLabels vertices permutation degree phase
  exact listingFromCover (sources.elements.map labels.forward) (fun point => List.mem_map.mpr
    ⟨labels.backward point,sources.complete _,labels.right_inverse point⟩)

/-- ALL genuine signed phases, ALL physical boundary words and ALL private
Gamma payloads, counted against the SAME independent ORIGINAL fixed R stock.
This is the exact graph/word interface; native return-cell products remain to count. -/
theorem election_rmt_signed_graph_word_ENTIRE_ALL_phase_GRAPH_WORD_SUM_IS_original_FIXED_R {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) :
    (((productListing (finListing degree) boolListing).elements.map (fun phase =>
      finiteCardinality ⟨electionRMTSignedGraphWordSourceListing vertices permutation degree phase⟩)).sum)=
      (2*degree)*finiteCardinality ⟨electionRMTOriginalFixedMarkedRDegreeListing vertices permutation degree⟩ := by
  refine Eq.trans ?_ (election_rmt_fixed_count_ENTIRE_ALL_signed_PHASE_fixed_SOURCE_SUM_IS_original_FIXED_R vertices permutation degree)
  apply congrArg List.sum
  apply List.map_congr_left
  intro phase _
  let labels := electionRMTSignedPhaseGraphWordLabels vertices permutation degree phase
  exact cardinality_bijection _ _ labels.backward labels.forward labels.right_inverse labels.left_inverse


noncomputable def electionRMTSignedDegreeSourceWholeNative {V : Type} (vertices : FiniteListing V) {degree : Nat}
    (point : ElectionRMTPhysicalCyclicDegreeSource vertices degree) : ElectionOriginalBlockFiniteState :=
  electionRMTCompleteCyclicPortNative (ordinaryTwoMarkListing vertices point.val.fst.val.fst point.val.fst.val.snd) point.val.snd.val

/-- Whole original native value at the ACTUAL moved physical pins is retained
by the phase-fiber conjugacy. All Gamma flags and inner fields remain present. -/
theorem election_rmt_signed_graph_word_ENTIRE_population_forward_FULL_native {V W : Type}
    (source : FiniteListing V) (target : FiniteListing W) (first : LabelIso V V) (last : LabelIso W W)
    (labels : LabelIso V W) (commutes : ∀ v,labels.forward (first.forward v)=last.forward (labels.forward v))
    (degree : Nat) (phase : Fin degree×Bool) (point : ElectionRMTCompensatedFixedRSource source first degree phase) :
    electionRMTSignedDegreeSourceWholeNative target
      ((electionRMTSignedPhasePopulationConjugacyLabels source target first last labels commutes degree phase).forward point).val=
      electionRMTSignedDegreeSourceWholeNative source point.val :=
  election_rmt_phase_ENTIRE_external_FULL_native_at_moved_actual_pins source target labels point.val.val

theorem election_rmt_signed_graph_word_ENTIRE_population_backward_FULL_native {V W : Type}
    (source : FiniteListing V) (target : FiniteListing W) (first : LabelIso V V) (last : LabelIso W W)
    (labels : LabelIso V W) (commutes : ∀ v,labels.forward (first.forward v)=last.forward (labels.forward v))
    (degree : Nat) (phase : Fin degree×Bool) (point : ElectionRMTCompensatedFixedRSource target last degree phase) :
    electionRMTSignedDegreeSourceWholeNative source
      ((electionRMTSignedPhasePopulationConjugacyLabels source target first last labels commutes degree phase).backward point).val=
      electionRMTSignedDegreeSourceWholeNative target point.val :=
  election_rmt_phase_ENTIRE_external_FULL_native_at_moved_actual_pins target source labels.symm point.val.val

noncomputable def electionRMTSignedPhaseNativePopulationLabels {V W : Type}
    (source : FiniteListing V) (target : FiniteListing W) (first : LabelIso V V) (last : LabelIso W W)
    (labels : LabelIso V W) (commutes : ∀ v,labels.forward (first.forward v)=last.forward (labels.forward v))
    (degree : Nat) (phase : Fin degree×Bool) (state : ElectionOriginalBlockFiniteState) :
    LabelIso {point : ElectionRMTCompensatedFixedRSource source first degree phase // electionRMTSignedDegreeSourceWholeNative source point.val=state}
      {point : ElectionRMTCompensatedFixedRSource target last degree phase // electionRMTSignedDegreeSourceWholeNative target point.val=state} :=
  restrictedLabelIso (electionRMTSignedPhasePopulationConjugacyLabels source target first last labels commutes degree phase) _ _
    (fun point => Iff.of_eq (congrArg (fun value => value=state)
      (election_rmt_signed_graph_word_ENTIRE_population_forward_FULL_native source target first last labels commutes degree phase point)).symm)

theorem election_rmt_signed_graph_word_ENTIRE_EACH_signed_SOURCE_count_CONJUGACY {V W : Type}
    (source : FiniteListing V) (target : FiniteListing W) (first : LabelIso V V) (last : LabelIso W W)
    (labels : LabelIso V W) (commutes : ∀ v,labels.forward (first.forward v)=last.forward (labels.forward v))
    (degree : Nat) (phase : Fin degree×Bool) :
    finiteCardinality ⟨electionRMTCompensatedFixedRSourceListing source first degree phase⟩=
      finiteCardinality ⟨electionRMTCompensatedFixedRSourceListing target last degree phase⟩ := by
  let maps := electionRMTSignedPhasePopulationConjugacyLabels source target first last labels commutes degree phase
  exact cardinality_bijection _ _ maps.forward maps.backward maps.left_inverse maps.right_inverse

theorem election_rmt_signed_graph_word_ENTIRE_EACH_signed_FULL_native_fiber_count_CONJUGACY {V W : Type}
    (source : FiniteListing V) (target : FiniteListing W) (first : LabelIso V V) (last : LabelIso W W)
    (labels : LabelIso V W) (commutes : ∀ v,labels.forward (first.forward v)=last.forward (labels.forward v))
    (degree : Nat) (phase : Fin degree×Bool) (state : ElectionOriginalBlockFiniteState) :
    finiteCardinality ⟨subtypeListing (electionRMTCompensatedFixedRSourceListing source first degree phase)
      (fun point => electionRMTSignedDegreeSourceWholeNative source point.val=state)⟩=
      finiteCardinality ⟨subtypeListing (electionRMTCompensatedFixedRSourceListing target last degree phase)
        (fun point => electionRMTSignedDegreeSourceWholeNative target point.val=state)⟩ := by
  let maps := electionRMTSignedPhaseNativePopulationLabels source target first last labels commutes degree phase state
  exact cardinality_bijection _ _ maps.forward maps.backward maps.left_inverse maps.right_inverse

/-- The signed boundary is the literal independent distinct physical roster.
Its size bounds are DERIVED from the original source, not imposed as cutoffs. -/
theorem election_rmt_signed_graph_word_ENTIRE_EVERY_source_degree_bounds {V : Type}
    (vertices : FiniteListing V) {degree : Nat} (point : ElectionRMTPhysicalCyclicDegreeSource vertices degree) :
    3≤degree ∧ degree≤vertices.elements.length := by
  have upper := (election_rmt_actual_period_ENTIRE_physical_SOURCE_boundary_WORD_nodup vertices point.val).length_le_of_subset
    (fun v _ => vertices.complete v)
  exact ⟨election_rmt_signed_port_ENTIRE_actual_degree_at_least_THREE vertices point,point.property ▸ upper⟩

theorem election_rmt_signed_graph_word_ENTIRE_EVERY_arbitrary_original_fixed_R_degree_bounds {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat)
    (data : ElectionRMTOriginalFixedMarkedRDegree vertices permutation degree) : 3≤degree ∧ degree≤vertices.elements.length := by
  let source := electionRMTOriginalWholeMarkedRBaseSource vertices data.val
  have represents := election_rmt_global_source_ENTIRE_EVERY_original_unpointed_R_HAS_source vertices data.val
  have size := election_rmt_fixed_count_ENTIRE_represented_original_degree_source_degree vertices degree data.val source represents data.property.1
  exact election_rmt_signed_graph_word_ENTIRE_EVERY_source_degree_bounds vertices ⟨source,size⟩

theorem election_rmt_signed_graph_word_ENTIRE_original_fixed_R_outside_actual_degree_range_ZERO {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat)
    (outside : degree<3 ∨ vertices.elements.length<degree) :
    finiteCardinality ⟨electionRMTOriginalFixedMarkedRDegreeListing vertices permutation degree⟩=0 := by
  have empty : (electionRMTOriginalFixedMarkedRDegreeListing vertices permutation degree).elements=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro data _
    have bounds := election_rmt_signed_graph_word_ENTIRE_EVERY_arbitrary_original_fixed_R_degree_bounds vertices permutation degree data
    rcases outside with low | high <;> omega
  exact (cardinality_from_listing _ (electionRMTOriginalFixedMarkedRDegreeListing vertices permutation degree)).trans (congrArg List.length empty)

/-- The ENTIRE original fixed R population is conjugacy-invariant at every
genuine degree; degree ZERO is proved empty before the 2*n cancellation. -/
theorem election_rmt_signed_graph_word_ENTIRE_original_fixed_R_count_CONJUGACY {V W : Type}
    (source : FiniteListing V) (target : FiniteListing W) (first : LabelIso V V) (last : LabelIso W W)
    (labels : LabelIso V W) (commutes : ∀ v,labels.forward (first.forward v)=last.forward (labels.forward v)) (degree : Nat) :
    finiteCardinality ⟨electionRMTOriginalFixedMarkedRDegreeListing source first degree⟩=
      finiteCardinality ⟨electionRMTOriginalFixedMarkedRDegreeListing target last degree⟩ := by
  by_cases positive : 0<degree
  · have equal := congrArg List.sum (List.map_congr_left (fun phase _ =>
      election_rmt_signed_graph_word_ENTIRE_EACH_signed_SOURCE_count_CONJUGACY source target first last labels commutes degree phase)
      (l := (productListing (finListing degree) boolListing).elements))
    have firstCount := election_rmt_fixed_count_ENTIRE_ALL_signed_PHASE_fixed_SOURCE_SUM_IS_original_FIXED_R source first degree
    have lastCount := election_rmt_fixed_count_ENTIRE_ALL_signed_PHASE_fixed_SOURCE_SUM_IS_original_FIXED_R target last degree
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide) positive) (firstCount.symm.trans (equal.trans lastCount))
  · have low : degree<3 := by omega
    exact (election_rmt_signed_graph_word_ENTIRE_original_fixed_R_outside_actual_degree_range_ZERO source first degree (Or.inl low)).trans
      (election_rmt_signed_graph_word_ENTIRE_original_fixed_R_outside_actual_degree_range_ZERO target last degree (Or.inl low)).symm

/-- Exact profile normalization on the SAME independent ORIGINAL graph/R
stock. The canonical side is still an original graph stock, not a new
arithmetic evaluator: full native Gamma return products remain mandatory. -/
theorem election_rmt_signed_graph_word_ENTIRE_original_fixed_R_count_numeric_profile_normalization {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) :
    finiteCardinality ⟨electionRMTOriginalFixedMarkedRDegreeListing vertices permutation degree⟩=
      finiteCardinality ⟨electionRMTOriginalFixedMarkedRDegreeListing
        (numericCycleProfileVertexListing (actualPermutationNumericProfile vertices permutation))
        (numericCycleProfilePermutation (actualPermutationNumericProfile vertices permutation)) degree⟩ :=
  let profile := actualPermutationNumericProfile vertices permutation
  let labels := numericCycleProfileSourceLabels vertices permutation profile rfl
  election_rmt_signed_graph_word_ENTIRE_original_fixed_R_count_CONJUGACY vertices (numericCycleProfileVertexListing profile)
    permutation (numericCycleProfilePermutation profile) labels (numeric_cycle_profile_source_labels_commutes _ _ _ _) degree

/-- Map equality with a word retains EACH physical occurrence, not just
its support. This elementary interface reads actual period coordinates. -/
theorem election_rmt_signed_graph_word_ENTIRE_map_same_word_EACH_vertex {V : Type}
    (map : V→V) (word : List V) (same : word.map map=word) : ∀ v,v∈word→map v=v := by
  induction word with
  | nil => intro v member;cases member
  | cons head tail ih =>
    intro v member
    have parts := List.cons.inj same
    rcases List.mem_cons.mp member with rfl | later
    · exact parts.1
    · exact ih parts.2 v later

/-- A compensated reflection forces sigma^TWO on EVERY actual R boundary
vertex. No such condition is imposed on the independent private stocks. -/
theorem election_rmt_signed_graph_word_ENTIRE_reflection_EVERY_actual_R_vertex_return_TWO {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree)
    (point : ElectionRMTCompensatedFixedRSource vertices permutation degree (phase,true)) (v : V)
    (member : ElectionRMTActualRingHasVertex (electionRMTIntrinsicPortGraph (electionRMTPhysicalCyclicSourceGraph vertices point.val.val))
      (electionRMTPhysicalCyclicSourceActualR vertices point.val.val) v) : permutation.forward (permutation.forward v)=v := by
  let outside := electionRMTPhysicalDegreeExternalAction vertices vertices permutation (degree:=degree)
  let reflect := electionRMTPhysicalDihedralPhaseAction vertices (phase,true)
  have twice : outside (outside point.val)=point.val :=
    (congrArg outside point.property).trans
      ((election_rmt_phase_ENTIRE_external_COMMUTES_ALL_FINITE_dihedral_phases vertices vertices permutation (phase,true) point.val).trans
        ((congrArg reflect point.property).trans (election_rmt_phase_ENTIRE_FINITE_dihedral_LEFT_inverse vertices (phase,true) point.val)))
  have words := congrArg (fun value : ElectionRMTPhysicalCyclicDegreeSource vertices degree => electionRMTPhysicalCyclicBoundaryWord vertices value.val) twice
  change electionRMTPhysicalCyclicBoundaryWord vertices
    (electionRMTPhysicalCyclicExternalAction vertices vertices permutation
      (electionRMTPhysicalCyclicExternalAction vertices vertices permutation point.val.val))=_ at words
  rw [election_rmt_phase_ENTIRE_external_COMPLETE_physical_WORD,election_rmt_phase_ENTIRE_external_COMPLETE_physical_WORD,List.map_map] at words
  exact election_rmt_signed_graph_word_ENTIRE_map_same_word_EACH_vertex _ _ words v
    ((election_rmt_cyclic_rotation_ENTIRE_physical_SOURCE_actual_R_ALL_physical_WORD vertices point.val.val v).mp member)


/-- EACH literal signed-phase/native fiber uses the SAME canonical cycle
profile key while retaining its genuine degree and FULL native observation.
This is normalization of the true source fiber, not its arithmetic evaluation. -/
theorem election_rmt_signed_graph_word_ENTIRE_EACH_phase_FULL_native_count_profile_normalization {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) (phase : Fin degree×Bool)
    (state : ElectionOriginalBlockFiniteState) :
    finiteCardinality ⟨subtypeListing (electionRMTCompensatedFixedRSourceListing vertices permutation degree phase)
      (fun point => electionRMTSignedDegreeSourceWholeNative vertices point.val=state)⟩=
      finiteCardinality ⟨subtypeListing (electionRMTCompensatedFixedRSourceListing
        (numericCycleProfileVertexListing (actualPermutationNumericProfile vertices permutation))
        (numericCycleProfilePermutation (actualPermutationNumericProfile vertices permutation)) degree phase)
        (fun point => electionRMTSignedDegreeSourceWholeNative
          (numericCycleProfileVertexListing (actualPermutationNumericProfile vertices permutation)) point.val=state)⟩ :=
  let profile := actualPermutationNumericProfile vertices permutation
  let labels := numericCycleProfileSourceLabels vertices permutation profile rfl
  election_rmt_signed_graph_word_ENTIRE_EACH_signed_FULL_native_fiber_count_CONJUGACY vertices (numericCycleProfileVertexListing profile)
    permutation (numericCycleProfilePermutation profile) labels (numeric_cycle_profile_source_labels_commutes _ _ _ _) degree phase state

theorem election_rmt_signed_graph_word_ENTIRE_EACH_phase_graph_word_fiber_outside_actual_degree_range_ZERO {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) (phase : Fin degree×Bool)
    (outside : degree<3 ∨ vertices.elements.length<degree) :
    finiteCardinality ⟨electionRMTSignedGraphWordSourceListing vertices permutation degree phase⟩=0 := by
  have empty : (electionRMTSignedGraphWordSourceListing vertices permutation degree phase).elements=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro point _
    have bounds := election_rmt_signed_graph_word_ENTIRE_EVERY_source_degree_bounds vertices point.val
    rcases outside with low | high <;> omega
  exact (cardinality_from_listing _ (electionRMTSignedGraphWordSourceListing vertices permutation degree phase)).trans (congrArg List.length empty)

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Independent physical cyclic allocation BEFORE any Gamma payload or graph.
The positive open allocation is the original at-least-TWO slot condition. -/
abbrev ElectionRMTCyclicGammaFrame (U : Type) :=
  Sigma (fun selected : {P : U→Prop // ∃ v,P v} =>
    {allocation : ElectionSPOrderedSeriesAllocation {v : U // selected.val v} //
      2≤(electionSPSeriesAllocationIndexWord allocation).length})

abbrev ElectionRMTCyclicGammaSlot {U : Type} (frame : ElectionRMTCyclicGammaFrame U) :=
  Sum Unit (ElectionSPSeriesAllocationIndex frame.snd.val)

abbrev ElectionRMTCyclicGammaCell {U : Type} (frame : ElectionRMTCyclicGammaFrame U) : ElectionRMTCyclicGammaSlot frame→Type
  | Sum.inl _ => {v : U // ¬frame.fst.val v}
  | Sum.inr i => ElectionSPSeriesAllocationCell frame.snd.val i

def electionRMTCyclicGammaEmbedding {U : Type} (frame : ElectionRMTCyclicGammaFrame U) :
    (slot : ElectionRMTCyclicGammaSlot frame)→Sum (Fin 2) (ElectionRMTCyclicGammaCell frame slot)→Sum (Fin 2) U
  | Sum.inl _ => electionRMTCyclicSelectedEmbedding (fun v => ¬frame.fst.val v)
  | Sum.inr i => fun v => electionRMTCyclicSelectedEmbedding frame.fst.val (electionRMTSeriesFactorEmbedding frame.snd.val i v)

/-- Each independent local physical vertex keeps its actual label. -/
theorem election_rmt_gamma_cells_ENTIRE_EVERY_slot_embedding_injective {U : Type}
    (frame : ElectionRMTCyclicGammaFrame U) (slot : ElectionRMTCyclicGammaSlot frame)
    (a b : Sum (Fin 2) (ElectionRMTCyclicGammaCell frame slot))
    (same : electionRMTCyclicGammaEmbedding frame slot a=electionRMTCyclicGammaEmbedding frame slot b) : a=b := by
  have selectedInjective (P : U→Prop) : ∀ a b,electionRMTCyclicSelectedEmbedding P a=electionRMTCyclicSelectedEmbedding P b→a=b := by
    intro a b same
    cases a with
    | inl a => cases b with
      | inl b => exact congrArg Sum.inl (Sum.inl.inj same)
      | inr b => cases same
    | inr a => cases b with
      | inl b => cases same
      | inr b => exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj same))
  cases slot with
  | inl _ => exact selectedInjective _ a b same
  | inr i => exact election_rmt_Q_ENTIRE_factor_embedding_injective frame.snd.val i a b (selectedInjective _ _ _ same)

/-- A genuine multi-slot open chain never has ONE factor covering BOTH
root poles. This is geometry of the independent allocation, not a graph premise. -/
theorem election_rmt_gamma_cells_ENTIRE_positive_open_factor_misses_a_root_pole {U : Type}
    (allocation : ElectionSPOrderedSeriesAllocation U) (positive : 2≤(electionSPSeriesAllocationIndexWord allocation).length)
    (i : ElectionSPSeriesAllocationIndex allocation) :
    (∀ a,electionRMTSeriesFactorEmbedding allocation i a≠Sum.inl 0) ∨
      (∀ a,electionRMTSeriesFactorEmbedding allocation i a≠Sum.inl 1) := by
  cases allocation with
  | single => change 2≤1 at positive;omega
  | extend frame initial =>
    cases i with
    | inl i =>
      apply Or.inr
      intro a same
      change electionSPSeriesSpineFirstEmbedding frame (electionRMTSeriesFactorEmbedding initial i a)=Sum.inl 1 at same
      generalize electionRMTSeriesFactorEmbedding initial i a=point at same
      cases point with
      | inr point => cases same
      | inl pole =>
        rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl <;> cases same
    | inr i =>
      apply Or.inl
      intro a same
      change electionSPSeriesSpineLastEmbedding frame a=Sum.inl 0 at same
      cases a with
      | inr point => cases same
      | inl pole =>
        rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl <;> cases same

/-- An overlap between the selected and complementary networks can ONLY
be an actual root pole. No private label is identified across these stocks. -/
theorem election_rmt_gamma_cells_ENTIRE_selected_complement_meet_ONLY_poles {U : Type}
    (P : U→Prop) (a : Sum (Fin 2) {v : U // P v}) (b : Sum (Fin 2) {v : U // ¬P v})
    (same : electionRMTCyclicSelectedEmbedding P a=electionRMTCyclicSelectedEmbedding (fun v => ¬P v) b) :
    ∃ pole : Fin 2,a=Sum.inl pole ∧ b=Sum.inl pole := by
  cases a with
  | inl pole => cases b with
    | inl other => exact ⟨pole,rfl,congrArg Sum.inl (Sum.inl.inj same).symm⟩
    | inr point => cases same
  | inr point => cases b with
    | inl pole => cases same
    | inr other => exact False.elim (other.property ((Sum.inr.inj same) ▸ point.property))

/-- ALL cyclic slots, including COMPLETE closing Gamma: distinct endpoints
of a physical edge determine ONE unique slot, even at shared boundary vertices. -/
theorem election_rmt_gamma_cells_ENTIRE_actual_directed_edge_HAS_UNIQUE_slot {U : Type}
    (frame : ElectionRMTCyclicGammaFrame U) (i j : ElectionRMTCyclicGammaSlot frame)
    (a b : Sum (Fin 2) (ElectionRMTCyclicGammaCell frame i))
    (c d : Sum (Fin 2) (ElectionRMTCyclicGammaCell frame j))
    (different : electionRMTCyclicGammaEmbedding frame i a≠electionRMTCyclicGammaEmbedding frame i b)
    (first : electionRMTCyclicGammaEmbedding frame i a=electionRMTCyclicGammaEmbedding frame j c)
    (last : electionRMTCyclicGammaEmbedding frame i b=electionRMTCyclicGammaEmbedding frame j d) : i=j := by
  have disjoint (j : ElectionSPSeriesAllocationIndex frame.snd.val)
      (a b : Sum (Fin 2) {v : U // ¬frame.fst.val v})
      (c d : Sum (Fin 2) (ElectionSPSeriesAllocationCell frame.snd.val j))
      (different : electionRMTCyclicGammaEmbedding frame (Sum.inl ()) a≠electionRMTCyclicGammaEmbedding frame (Sum.inl ()) b)
      (first : electionRMTCyclicGammaEmbedding frame (Sum.inl ()) a=electionRMTCyclicGammaEmbedding frame (Sum.inr j) c)
      (last : electionRMTCyclicGammaEmbedding frame (Sum.inl ()) b=electionRMTCyclicGammaEmbedding frame (Sum.inr j) d) : False := by
    obtain ⟨p,left,atFirst⟩ := election_rmt_gamma_cells_ENTIRE_selected_complement_meet_ONLY_poles frame.fst.val _ _ first.symm
    obtain ⟨q,right,atLast⟩ := election_rmt_gamma_cells_ENTIRE_selected_complement_meet_ONLY_poles frame.fst.val _ _ last.symm
    have unequal : p≠q := by intro same;apply different;rw [atFirst,atLast,same]
    rcases election_rmt_gamma_cells_ENTIRE_positive_open_factor_misses_a_root_pole frame.snd.val frame.snd.property j with misses | misses
    · rcases election_mso_series_ENTIRE_two_pole_cases p with rfl | rfl
      · exact misses c left
      · rcases election_mso_series_ENTIRE_two_pole_cases q with rfl | rfl
        · exact misses d right
        · exact unequal rfl
    · rcases election_mso_series_ENTIRE_two_pole_cases p with rfl | rfl
      · rcases election_mso_series_ENTIRE_two_pole_cases q with rfl | rfl
        · exact unequal rfl
        · exact misses d right
      · exact misses c left
  cases i with
  | inl point =>
    cases point
    cases j with
    | inl point => cases point;rfl
    | inr j => exact False.elim (disjoint j a b c d different first last)
  | inr i =>
    cases j with
    | inr j =>
      apply congrArg Sum.inr
      have selected (a b : Sum (Fin 2) {v : U // frame.fst.val v})
          (same : electionRMTCyclicSelectedEmbedding frame.fst.val a=electionRMTCyclicSelectedEmbedding frame.fst.val b) : a=b := by
        cases a with
        | inl a => cases b with
          | inl b => exact congrArg Sum.inl (Sum.inl.inj same)
          | inr b => cases same
        | inr a => cases b with
          | inl b => cases same
          | inr b => exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj same))
      exact election_rmt_Q_ENTIRE_factor_edge_determines_unique_cell frame.snd.val i j a b c d
        (fun same => different (congrArg (electionRMTCyclicSelectedEmbedding frame.fst.val) same)) (selected _ _ first) (selected _ _ last)
    | inl point =>
      cases point
      exact False.elim (disjoint i c d a b (fun same => different (first.trans (same.trans last.symm))) first.symm last.symm)


abbrev ElectionRMTCyclicGammaGraphFamily {U : Type} (frame : ElectionRMTCyclicGammaFrame U) :=
  (slot : ElectionRMTCyclicGammaSlot frame)→ElectionSPTerminalIrreducibleFactor (ElectionRMTCyclicGammaCell frame slot)

def electionRMTCyclicGammaGraphEvaluate {U : Type} (frame : ElectionRMTCyclicGammaFrame U)
    (factors : ElectionRMTCyclicGammaGraphFamily frame) (a b : Sum (Fin 2) U) : Prop :=
  ∃ slot,∃ x y,electionRMTCyclicGammaEmbedding frame slot x=a ∧
    electionRMTCyclicGammaEmbedding frame slot y=b ∧ (factors slot).val x y

theorem election_rmt_gamma_cells_ENTIRE_independent_WHOLE_graph_loopless {U : Type}
    (frame : ElectionRMTCyclicGammaFrame U) (factors : ElectionRMTCyclicGammaGraphFamily frame) :
    Loopless (electionRMTCyclicGammaGraphEvaluate frame factors) := by
  rintro a ⟨slot,x,y,first,last,edge⟩
  have same := election_rmt_gamma_cells_ENTIRE_EVERY_slot_embedding_injective frame slot x y (first.trans last.symm)
  subst y
  exact (factors slot).property.1.1 x edge

/-- EVERY irreducible Gamma graph, including the COMPLETE closing graph,
is recovered by literal directed restriction of the independent WHOLE union. -/
theorem election_rmt_gamma_cells_ENTIRE_EVERY_Gamma_IS_actual_induced_directed_GRAPH {U : Type}
    (frame : ElectionRMTCyclicGammaFrame U) (factors : ElectionRMTCyclicGammaGraphFamily frame)
    (slot : ElectionRMTCyclicGammaSlot frame) (a b : Sum (Fin 2) (ElectionRMTCyclicGammaCell frame slot)) :
    electionRMTCyclicGammaGraphEvaluate frame factors (electionRMTCyclicGammaEmbedding frame slot a)
      (electionRMTCyclicGammaEmbedding frame slot b)↔(factors slot).val a b := by
  constructor
  · intro arc
    have different : electionRMTCyclicGammaEmbedding frame slot a≠electionRMTCyclicGammaEmbedding frame slot b := by
      intro same
      exact election_rmt_gamma_cells_ENTIRE_independent_WHOLE_graph_loopless frame factors _ (same ▸ arc)
    obtain ⟨other,x,y,first,last,edge⟩ := arc
    have slots := election_rmt_gamma_cells_ENTIRE_actual_directed_edge_HAS_UNIQUE_slot frame slot other a b x y different first.symm last.symm
    subst other
    have left := election_rmt_gamma_cells_ENTIRE_EVERY_slot_embedding_injective frame slot x a first
    have right := election_rmt_gamma_cells_ENTIRE_EVERY_slot_embedding_injective frame slot y b last
    exact left ▸ right ▸ edge
  · intro edge
    exact ⟨slot,a,b,rfl,rfl,edge⟩

theorem election_rmt_gamma_cells_ENTIRE_WHOLE_graph_determines_ALL_independent_Gamma_payloads {U : Type}
    (frame : ElectionRMTCyclicGammaFrame U) (first last : ElectionRMTCyclicGammaGraphFamily frame)
    (same : electionRMTCyclicGammaGraphEvaluate frame first=electionRMTCyclicGammaGraphEvaluate frame last) : first=last := by
  funext slot
  apply Subtype.ext
  funext a b
  apply propext
  exact (election_rmt_gamma_cells_ENTIRE_EVERY_Gamma_IS_actual_induced_directed_GRAPH frame first slot a b).symm.trans
    ((Iff.of_eq (congrFun (congrFun same (electionRMTCyclicGammaEmbedding frame slot a)) (electionRMTCyclicGammaEmbedding frame slot b))).trans
      (election_rmt_gamma_cells_ENTIRE_EVERY_Gamma_IS_actual_induced_directed_GRAPH frame last slot a b))

abbrev ElectionRMTCyclicGammaRawFamily {U : Type} (frame : ElectionRMTCyclicGammaFrame U) :=
  (slot : ElectionRMTCyclicGammaSlot frame)→ElectionRMTParallelCode (ElectionRMTCyclicGammaCell frame slot)

/-- BOTH literal complete raw SOURCE / independent physical frame and ALL
Gamma-child maps. The actual positivity proof moves to the independent frame. -/
def electionRMTCompleteCyclicGammaRawFamilyLabels (U : Type) :
    LabelIso (ElectionRMTCompleteCyclicPortSource U)
      (Sigma (fun frame : ElectionRMTCyclicGammaFrame U => ElectionRMTCyclicGammaRawFamily frame)) where
  forward source := ⟨⟨source.fst,⟨source.snd.fst,source.snd.snd.property⟩⟩,
    fun slot => match slot with
      | Sum.inl _ => source.snd.snd.val.snd
      | Sum.inr i => source.snd.snd.val.fst i⟩
  backward data := ⟨data.fst.fst,⟨data.fst.snd.val,⟨((fun i => data.snd (Sum.inr i)),data.snd (Sum.inl ())),data.fst.snd.property⟩⟩⟩
  left_inverse _ := rfl
  right_inverse data := by
    rcases data with ⟨⟨selected,⟨allocation,positive⟩⟩,family⟩
    apply congrArg (fun children : ElectionRMTCyclicGammaRawFamily ⟨selected,⟨allocation,positive⟩⟩ =>
      (⟨⟨selected,⟨allocation,positive⟩⟩,children⟩ : Sigma (fun frame : ElectionRMTCyclicGammaFrame U => ElectionRMTCyclicGammaRawFamily frame)))
    funext slot
    cases slot <;> rfl

noncomputable def electionRMTCyclicGammaCellListing {U : Type} (vertices : FiniteListing U)
    (frame : ElectionRMTCyclicGammaFrame U) : (slot : ElectionRMTCyclicGammaSlot frame)→FiniteListing (ElectionRMTCyclicGammaCell frame slot)
  | Sum.inl _ => subtypeListing vertices (fun v => ¬frame.fst.val v)
  | Sum.inr i => electionSPSeriesAllocationCellListing (subtypeListing vertices frame.fst.val) frame.snd.val i

noncomputable def electionRMTCyclicGammaFamilyGraphLabels {U : Type} (vertices : FiniteListing U)
    (frame : ElectionRMTCyclicGammaFrame U) :
    LabelIso (ElectionRMTCyclicGammaRawFamily frame) (ElectionRMTCyclicGammaGraphFamily frame) :=
  dependentPiFiberwiseLabels _ _ (fun slot => (electionRMTWholeParallelFactorCodeLabels (electionRMTCyclicGammaCellListing vertices frame slot)).symm)

/-- BOTH complete raw SOURCE / independent physical-frame and EVERY actual
irreducible GRAPH-cell map. Every pole flag is inside its own complete Gamma. -/
noncomputable def electionRMTCompleteCyclicGammaGraphFamilyLabels {U : Type} (vertices : FiniteListing U) :
    LabelIso (ElectionRMTCompleteCyclicPortSource U)
      (Sigma (fun frame : ElectionRMTCyclicGammaFrame U => ElectionRMTCyclicGammaGraphFamily frame)) :=
  (electionRMTCompleteCyclicGammaRawFamilyLabels U).trans
    (fiberwiseLabelIso (fun frame => electionRMTCyclicGammaFamilyGraphLabels vertices frame))

/-- The independent ALL-Gamma physical union equals the literal complete
SOURCE graph on EVERY directed edge. No SOURCE inverse defines this union. -/
theorem election_rmt_gamma_cells_ENTIRE_COMPLETE_SOURCE_IS_independent_WHOLE_Gamma_GRAPH {U : Type}
    (vertices : FiniteListing U) (source : ElectionRMTCompleteCyclicPortSource U) :
    electionRMTCompleteCyclicPortPhysicalGraph vertices source=
      electionRMTCyclicGammaGraphEvaluate ((electionRMTCompleteCyclicGammaGraphFamilyLabels vertices).forward source).fst
        ((electionRMTCompleteCyclicGammaGraphFamilyLabels vertices).forward source).snd := by
  rcases source with ⟨selected,allocation,⟨⟨children,outside⟩,positive⟩⟩
  let factors : ElectionSPSeriesAllocationFactors allocation := fun i =>
    electionRMTParallelCodeFactor (electionSPSeriesAllocationCellListing (subtypeListing vertices selected.val) allocation i) (children i)
  change electionRMTCyclicPhysicalParallel selected.val
    (electionSPPhysicalSeriesSpineEvaluate (electionSPSeriesAllocationBuild allocation factors))
    (electionRMTParallelCodeFactor (subtypeListing vertices (fun v => ¬selected.val v)) outside).val=_
  funext a b
  apply propext
  constructor
  · rintro (⟨x,y,first,last,arc⟩ | ⟨x,y,first,last,arc⟩)
    · obtain ⟨i,u,v,left,right,edge⟩ := (election_rmt_Q_ENTIRE_series_literal_edge_union allocation factors x y).mp arc
      exact ⟨Sum.inr i,u,v,(congrArg (electionRMTCyclicSelectedEmbedding selected.val) left).trans first,
        (congrArg (electionRMTCyclicSelectedEmbedding selected.val) right).trans last,edge⟩
    · exact ⟨Sum.inl (),x,y,first,last,arc⟩
  · rintro ⟨slot,x,y,first,last,edge⟩
    cases slot with
    | inl point => cases point;exact Or.inr ⟨x,y,first,last,edge⟩
    | inr i => exact Or.inl ⟨electionRMTSeriesFactorEmbedding allocation i x,electionRMTSeriesFactorEmbedding allocation i y,
        first,last,(election_rmt_Q_ENTIRE_series_literal_edge_union allocation factors _ _).mpr ⟨i,x,y,rfl,rfl,edge⟩⟩

theorem election_rmt_gamma_cells_ENTIRE_COMPLETE_SOURCE_FULL_native_IS_independent_WHOLE_GRAPH {U : Type}
    (vertices : FiniteListing U) (source : ElectionRMTCompleteCyclicPortSource U) :
    electionRMTCompleteCyclicPortNative vertices source=
      electionOriginalBlockFiniteCode
        (electionRMTCyclicGammaGraphEvaluate ((electionRMTCompleteCyclicGammaGraphFamilyLabels vertices).forward source).fst
          ((electionRMTCompleteCyclicGammaGraphFamilyLabels vertices).forward source).snd) (Sum.inl 0) (Sum.inl 1) :=
  (election_rmt_cyclic_pivot_ENTIRE_complete_SOURCE_FULL_native_IS_physical_graph vertices source).trans
    (congrArg (fun graph => electionOriginalBlockFiniteCode graph (Sum.inl 0) (Sum.inl 1))
      (election_rmt_gamma_cells_ENTIRE_COMPLETE_SOURCE_IS_independent_WHOLE_Gamma_GRAPH vertices source))


/-- BOTH COMPLETE accepted raw SOURCE / independent physical frame and ALL
actual irreducible Gamma GRAPH maps. The sole gate is the original WHOLE
proper-block condition, with NO child or prefix acceptance inserted. -/
noncomputable def electionRMTCompleteAcceptedCyclicGammaGraphLabels {U : Type} (vertices : FiniteListing U) :
    LabelIso {source : ElectionRMTCompleteCyclicPortSource U //
      electionOriginalExecutableStateAccept (electionRMTCompleteCyclicPortNative vertices source)=true}
      (Sigma (fun frame : ElectionRMTCyclicGammaFrame U =>
        {factors : ElectionRMTCyclicGammaGraphFamily frame // ElectionOriginalProperBlockCondition (electionRMTCyclicGammaGraphEvaluate frame factors)})) :=
  (restrictedLabelIso (electionRMTCompleteCyclicGammaGraphFamilyLabels vertices)
    (fun source => electionOriginalExecutableStateAccept (electionRMTCompleteCyclicPortNative vertices source)=true)
    (fun data => ElectionOriginalProperBlockCondition (electionRMTCyclicGammaGraphEvaluate data.fst data.snd)) (fun source =>
      (election_rmt_cyclic_pivot_ENTIRE_complete_SOURCE_accept_IFF_actual_physical_graph vertices source).trans
        (Iff.of_eq (congrArg ElectionOriginalProperBlockCondition
          (election_rmt_gamma_cells_ENTIRE_COMPLETE_SOURCE_IS_independent_WHOLE_Gamma_GRAPH vertices source))))).trans
    (electionSPSigmaPredicateLabels (fun data : Sigma (fun frame : ElectionRMTCyclicGammaFrame U => ElectionRMTCyclicGammaGraphFamily frame) =>
      ElectionOriginalProperBlockCondition (electionRMTCyclicGammaGraphEvaluate data.fst data.snd)))

/-- The physical matching may move the root pair and exchange local poles.
For ANY compatible actual slot/cell transport, WHOLE graph transport equality
is EQUIVALENT to covariance of EVERY complete Gamma graph, including its flags.
Application to general signed phases must DERIVE this matching separately. -/
theorem election_rmt_gamma_cells_ENTIRE_WHOLE_graph_transport_IFF_EVERY_actual_Gamma_covariance {U W : Type}
    (source : ElectionRMTCyclicGammaFrame U) (target : ElectionRMTCyclicGammaFrame W)
    (first : ElectionRMTCyclicGammaGraphFamily source) (last : ElectionRMTCyclicGammaGraphFamily target)
    (whole : LabelIso (Sum (Fin 2) U) (Sum (Fin 2) W))
    (slots : LabelIso (ElectionRMTCyclicGammaSlot source) (ElectionRMTCyclicGammaSlot target))
    (cells : (i : ElectionRMTCyclicGammaSlot source)→
      LabelIso (Sum (Fin 2) (ElectionRMTCyclicGammaCell source i))
        (Sum (Fin 2) (ElectionRMTCyclicGammaCell target (slots.forward i))))
    (compatible : ∀ i v,whole.forward (electionRMTCyclicGammaEmbedding source i v)=
      electionRMTCyclicGammaEmbedding target (slots.forward i) ((cells i).forward v)) :
    transportedRelation whole (electionRMTCyclicGammaGraphEvaluate source first)=electionRMTCyclicGammaGraphEvaluate target last↔
      ∀ i,transportedRelation (cells i) (first i).val=(last (slots.forward i)).val := by
  constructor
  · intro equal i
    funext a b
    let fiber := cells i
    have one : whole.forward (electionRMTCyclicGammaEmbedding source i (fiber.backward a))=
        electionRMTCyclicGammaEmbedding target (slots.forward i) a :=
      (compatible i (fiber.backward a)).trans (congrArg (electionRMTCyclicGammaEmbedding target (slots.forward i)) (fiber.right_inverse a))
    have two : whole.forward (electionRMTCyclicGammaEmbedding source i (fiber.backward b))=
        electionRMTCyclicGammaEmbedding target (slots.forward i) b :=
      (compatible i (fiber.backward b)).trans (congrArg (electionRMTCyclicGammaEmbedding target (slots.forward i)) (fiber.right_inverse b))
    have arc := congrFun (congrFun equal
      (whole.forward (electionRMTCyclicGammaEmbedding source i (fiber.backward a))))
      (whole.forward (electionRMTCyclicGammaEmbedding source i (fiber.backward b)))
    change electionRMTCyclicGammaGraphEvaluate source first
      (whole.backward (whole.forward (electionRMTCyclicGammaEmbedding source i (fiber.backward a))))
      (whole.backward (whole.forward (electionRMTCyclicGammaEmbedding source i (fiber.backward b))))=_ at arc
    rw [whole.left_inverse,whole.left_inverse,one,two] at arc
    exact propext ((election_rmt_gamma_cells_ENTIRE_EVERY_Gamma_IS_actual_induced_directed_GRAPH source first i (fiber.backward a) (fiber.backward b)).symm.trans
      ((Iff.of_eq arc).trans (election_rmt_gamma_cells_ENTIRE_EVERY_Gamma_IS_actual_induced_directed_GRAPH target last (slots.forward i) a b)))
  · intro covariance
    have backward (i : ElectionRMTCyclicGammaSlot source)
        (v : Sum (Fin 2) (ElectionRMTCyclicGammaCell target (slots.forward i))) :
        electionRMTCyclicGammaEmbedding source i ((cells i).backward v)=
          whole.backward (electionRMTCyclicGammaEmbedding target (slots.forward i) v) := by
      apply label_iso_injective whole
      exact ((compatible i ((cells i).backward v)).trans
        (congrArg (electionRMTCyclicGammaEmbedding target (slots.forward i)) ((cells i).right_inverse v))).trans
          (whole.right_inverse _).symm
    funext a b
    apply propext
    constructor
    · rintro ⟨i,x,y,left,right,edge⟩
      have localArc := congrFun (congrFun (covariance i) ((cells i).forward x)) ((cells i).forward y)
      change (first i).val ((cells i).backward ((cells i).forward x)) ((cells i).backward ((cells i).forward y))=_ at localArc
      rw [(cells i).left_inverse,(cells i).left_inverse] at localArc
      exact ⟨slots.forward i,(cells i).forward x,(cells i).forward y,
        (compatible i x).symm.trans ((congrArg whole.forward left).trans (whole.right_inverse a)),
        (compatible i y).symm.trans ((congrArg whole.forward right).trans (whole.right_inverse b)),Eq.mp localArc edge⟩
    · rintro ⟨j,x,y,left,right,edge⟩
      obtain ⟨i,rfl⟩ : ∃ i,slots.forward i=j := ⟨slots.backward j,slots.right_inverse j⟩
      exact ⟨i,(cells i).backward x,(cells i).backward y,
        (backward i x).trans (congrArg whole.backward left),(backward i y).trans (congrArg whole.backward right),
        Eq.mpr (congrFun (congrFun (covariance i) x) y) edge⟩

/-- Load-bearing COMPLETE raw SOURCE graph fixedness criterion, once the
actual independently compatible slot/cell permutation has been derived.
No conclusion about general signed-phase matching is assumed or hidden. -/
theorem election_rmt_gamma_cells_ENTIRE_COMPLETE_SOURCE_fixed_IFF_ALL_Gamma_GRAPH_covariance {U : Type}
    (vertices : FiniteListing U) (source : ElectionRMTCompleteCyclicPortSource U)
    (whole : LabelIso (Sum (Fin 2) U) (Sum (Fin 2) U))
    (slots : LabelIso (ElectionRMTCyclicGammaSlot ((electionRMTCompleteCyclicGammaGraphFamilyLabels vertices).forward source).fst)
      (ElectionRMTCyclicGammaSlot ((electionRMTCompleteCyclicGammaGraphFamilyLabels vertices).forward source).fst))
    (cells : (i : ElectionRMTCyclicGammaSlot ((electionRMTCompleteCyclicGammaGraphFamilyLabels vertices).forward source).fst)→
      LabelIso (Sum (Fin 2) (ElectionRMTCyclicGammaCell ((electionRMTCompleteCyclicGammaGraphFamilyLabels vertices).forward source).fst i))
        (Sum (Fin 2) (ElectionRMTCyclicGammaCell ((electionRMTCompleteCyclicGammaGraphFamilyLabels vertices).forward source).fst (slots.forward i))))
    (compatible : ∀ i v,whole.forward (electionRMTCyclicGammaEmbedding ((electionRMTCompleteCyclicGammaGraphFamilyLabels vertices).forward source).fst i v)=
      electionRMTCyclicGammaEmbedding ((electionRMTCompleteCyclicGammaGraphFamilyLabels vertices).forward source).fst (slots.forward i) ((cells i).forward v)) :
    transportedRelation whole (electionRMTCompleteCyclicPortPhysicalGraph vertices source)=electionRMTCompleteCyclicPortPhysicalGraph vertices source↔
      ∀ i,transportedRelation (cells i) (((electionRMTCompleteCyclicGammaGraphFamilyLabels vertices).forward source).snd i).val=
        (((electionRMTCompleteCyclicGammaGraphFamilyLabels vertices).forward source).snd (slots.forward i)).val := by
  rw [election_rmt_gamma_cells_ENTIRE_COMPLETE_SOURCE_IS_independent_WHOLE_Gamma_GRAPH]
  exact election_rmt_gamma_cells_ENTIRE_WHOLE_graph_transport_IFF_EVERY_actual_Gamma_covariance _ _ _ _ whole slots cells compatible


theorem election_rmt_gamma_cells_ENTIRE_independent_union_IS_ALL_open_plus_COMPLETE_closing {U : Type}
    (frame : ElectionRMTCyclicGammaFrame U) (factors : ElectionRMTCyclicGammaGraphFamily frame) :
    electionRMTCyclicPhysicalParallel frame.fst.val
      (electionSPPhysicalSeriesSpineEvaluate (electionSPSeriesAllocationBuild frame.snd.val (fun i => factors (Sum.inr i))))
      (factors (Sum.inl ())).val=electionRMTCyclicGammaGraphEvaluate frame factors := by
  funext a b
  apply propext
  constructor
  · rintro (⟨x,y,first,last,arc⟩ | ⟨x,y,first,last,arc⟩)
    · obtain ⟨i,u,v,left,right,edge⟩ := (election_rmt_Q_ENTIRE_series_literal_edge_union frame.snd.val (fun i => factors (Sum.inr i)) x y).mp arc
      exact ⟨Sum.inr i,u,v,(congrArg (electionRMTCyclicSelectedEmbedding frame.fst.val) left).trans first,
        (congrArg (electionRMTCyclicSelectedEmbedding frame.fst.val) right).trans last,edge⟩
    · exact ⟨Sum.inl (),x,y,first,last,arc⟩
  · rintro ⟨slot,x,y,first,last,edge⟩
    cases slot with
    | inl point => cases point;exact Or.inr ⟨x,y,first,last,edge⟩
    | inr i => exact Or.inl ⟨electionRMTSeriesFactorEmbedding frame.snd.val i x,electionRMTSeriesFactorEmbedding frame.snd.val i y,
      first,last,(election_rmt_Q_ENTIRE_series_literal_edge_union frame.snd.val (fun i => factors (Sum.inr i)) _ _).mpr ⟨i,x,y,rfl,rfl,edge⟩⟩

noncomputable def electionRMTCyclicGammaFamilyFiniteNative {U : Type} (vertices : FiniteListing U)
    (frame : ElectionRMTCyclicGammaFrame U) (factors : ElectionRMTCyclicGammaGraphFamily frame) :
    ElectionRMTCyclicGammaSlot frame→ElectionSPFiniteNetworkState :=
  fun slot => electionSPSeriesFactorFiniteNative (electionRMTCyclicGammaCellListing vertices frame slot) (factors slot)

/-- Graph-free COMPLETE native fold: ALL ordered open Gamma states, then
COMPLETE closing Gamma ONCE. No child or prefix acceptance is tested. -/
def electionRMTCyclicGammaNativeWordResult {U : Type} (frame : ElectionRMTCyclicGammaFrame U)
    (codes : ElectionRMTCyclicGammaSlot frame→ElectionSPFiniteNetworkState) : Option ElectionOriginalBlockFiniteState :=
  (electionSPNativeSeriesWord ((electionSPSeriesAllocationIndexWord frame.snd.val).map (fun i => (codes (Sum.inr i)).val))).map
    (fun openState => electionOriginalExecutableGlueState false openState (codes (Sum.inl ())).val)

theorem election_rmt_gamma_cells_ENTIRE_ALL_Gamma_native_fold_IS_SOME_original_WHOLE_graph {U : Type}
    (vertices : FiniteListing U) (frame : ElectionRMTCyclicGammaFrame U) (factors : ElectionRMTCyclicGammaGraphFamily frame) :
    electionRMTCyclicGammaNativeWordResult frame (electionRMTCyclicGammaFamilyFiniteNative vertices frame factors)=
      some (electionOriginalBlockFiniteCode (electionRMTCyclicGammaGraphEvaluate frame factors) (Sum.inl 0) (Sum.inl 1)) := by
  let openFactors : ElectionSPSeriesAllocationFactors frame.snd.val := fun i => factors (Sum.inr i)
  let spine := electionSPSeriesAllocationBuild frame.snd.val openFactors
  have word := (congrArg electionSPNativeSeriesWord
    (election_sp_allocation_ENTIRE_actual_ALL_factor_native_word frame.snd.val openFactors)).symm.trans
      (election_sp_spine_ENTIRE_actual_ordered_factor_word spine)
  change electionSPNativeSeriesWord ((electionSPSeriesAllocationIndexWord frame.snd.val).map
    (fun i => (electionRMTCyclicGammaFamilyFiniteNative vertices frame factors (Sum.inr i)).val))=some (electionSPSeriesSpineNative spine) at word
  unfold electionRMTCyclicGammaNativeWordResult
  rw [word]
  change some (electionOriginalExecutableGlueState false (electionSPSeriesSpineNative spine)
    (electionOriginalBlockFiniteCode (factors (Sum.inl ())).val (Sum.inl 0) (Sum.inl 1)))=_
  apply congrArg some
  exact (congrArg (fun state => electionOriginalExecutableGlueState false state
    (electionOriginalBlockFiniteCode (factors (Sum.inl ())).val (Sum.inl 0) (Sum.inl 1)))
      (election_sp_concat_ENTIRE_ALL_raw_spine_native_SAME_graph spine)).trans
    ((election_rmt_cyclic_pivot_ENTIRE_physical_parallel_FULL_native frame.fst.val _ _).trans
      (congrArg (fun graph => electionOriginalBlockFiniteCode graph (Sum.inl 0) (Sum.inl 1))
        (election_rmt_gamma_cells_ENTIRE_independent_union_IS_ALL_open_plus_COMPLETE_closing frame factors)))

def ElectionRMTCyclicGammaNativeWordAccepted {U : Type} (frame : ElectionRMTCyclicGammaFrame U)
    (codes : ElectionRMTCyclicGammaSlot frame→ElectionSPFiniteNetworkState) : Prop :=
  ∃ output,electionRMTCyclicGammaNativeWordResult frame codes=some output ∧ electionOriginalExecutableStateAccept output=true

theorem election_rmt_gamma_cells_ENTIRE_FINAL_original_graph_gate_IFF_COMPLETE_native_word_ONLY {U : Type}
    (vertices : FiniteListing U) (frame : ElectionRMTCyclicGammaFrame U) (factors : ElectionRMTCyclicGammaGraphFamily frame) :
    ElectionOriginalProperBlockCondition (electionRMTCyclicGammaGraphEvaluate frame factors)↔
      ElectionRMTCyclicGammaNativeWordAccepted frame (electionRMTCyclicGammaFamilyFiniteNative vertices frame factors) := by
  have result := election_rmt_gamma_cells_ENTIRE_ALL_Gamma_native_fold_IS_SOME_original_WHOLE_graph vertices frame factors
  have native := election_mso_native_poles_ENTIRE_ALL_original_state_acceptance (sumListing (finListing 2) vertices)
    (electionRMTCyclicGammaGraphEvaluate frame factors) (Sum.inl 0) (Sum.inl 1)
  constructor
  · intro accepted
    exact ⟨_,result,native.mpr accepted⟩
  · rintro ⟨output,actual,accepted⟩
    have same := Option.some.inj (actual.symm.trans result)
    exact native.mp (same ▸ accepted)

noncomputable def electionRMTCyclicGammaSlotListing {U : Type} (frame : ElectionRMTCyclicGammaFrame U) :
    FiniteListing (ElectionRMTCyclicGammaSlot frame) :=
  sumListing ⟨[()],by simp,fun point => by cases point;exact List.mem_cons_self⟩ (electionSPSeriesAllocationIndexListing frame.snd.val)

noncomputable def electionRMTCyclicGammaGraphFamilyListing {U : Type} (vertices : FiniteListing U)
    (frame : ElectionRMTCyclicGammaFrame U) : FiniteListing (ElectionRMTCyclicGammaGraphFamily frame) :=
  generalPiListing (electionRMTCyclicGammaSlotListing frame) (fun slot => electionSPSeriesIrreducibleFactorListing (electionRMTCyclicGammaCellListing vertices frame slot))

noncomputable def electionRMTCyclicGammaAcceptedNativeWordListing {U : Type} (frame : ElectionRMTCyclicGammaFrame U) :=
  subtypeListing (generalPiListing (electionRMTCyclicGammaSlotListing frame) (fun _ => electionSPFiniteGeneratedStateListing))
    (ElectionRMTCyclicGammaNativeWordAccepted frame)

noncomputable def electionRMTCyclicGammaGraphNativeCellListing {U : Type} (vertices : FiniteListing U)
    (frame : ElectionRMTCyclicGammaFrame U) (slot : ElectionRMTCyclicGammaSlot frame) (state : ElectionSPFiniteNetworkState) :=
  subtypeListing (electionSPSeriesIrreducibleFactorListing (electionRMTCyclicGammaCellListing vertices frame slot))
    (fun graph => electionSPSeriesFactorFiniteNative (electionRMTCyclicGammaCellListing vertices frame slot) graph=state)

abbrev ElectionRMTCyclicGammaIndependentNativeGraphData {U : Type} (vertices : FiniteListing U) (frame : ElectionRMTCyclicGammaFrame U) :=
  Sigma (fun codes : {codes : ElectionRMTCyclicGammaSlot frame→ElectionSPFiniteNetworkState // ElectionRMTCyclicGammaNativeWordAccepted frame codes} =>
    (slot : ElectionRMTCyclicGammaSlot frame)→{graph : ElectionSPTerminalIrreducibleFactor (ElectionRMTCyclicGammaCell frame slot) //
      electionSPSeriesFactorFiniteNative (electionRMTCyclicGammaCellListing vertices frame slot) graph=codes.val slot})

/-- BOTH original WHOLE accepted graph-family maps to independent COMPLETE
native words and EVERY actual Gamma GRAPH/native cell. No state is discarded. -/
noncomputable def electionRMTCyclicGammaWholeGraphNativeProductLabels {U : Type} (vertices : FiniteListing U)
    (frame : ElectionRMTCyclicGammaFrame U) :
    LabelIso {factors : ElectionRMTCyclicGammaGraphFamily frame // ElectionOriginalProperBlockCondition (electionRMTCyclicGammaGraphEvaluate frame factors)}
      (ElectionRMTCyclicGammaIndependentNativeGraphData vertices frame) :=
  (markedSubtypeLabels (LabelIso.identity (ElectionRMTCyclicGammaGraphFamily frame))
    (fun factors => ElectionOriginalProperBlockCondition (electionRMTCyclicGammaGraphEvaluate frame factors))
    (fun factors => ElectionRMTCyclicGammaNativeWordAccepted frame (electionRMTCyclicGammaFamilyFiniteNative vertices frame factors))
    (fun factors => (election_rmt_gamma_cells_ENTIRE_FINAL_original_graph_gate_IFF_COMPLETE_native_word_ONLY vertices frame factors).symm)).trans
      (electionSPFamilyNativeObservationLabels
        (fun slot => electionSPSeriesFactorFiniteNative (electionRMTCyclicGammaCellListing vertices frame slot))
        (ElectionRMTCyclicGammaNativeWordAccepted frame))

/-- Exact ALL-order fixed-physical-frame census for COMPLETE accepted cyclic
sources: FULL native-word sum and independent GRAPH/native product at EVERY
Gamma slot, including COMPLETE closing Gamma and ALL real flags. This is
before imposing a signed phase; orbit-return matching remains to derive. -/
theorem election_rmt_gamma_cells_ENTIRE_original_WHOLE_graph_FINAL_native_WORD_SUM_ALL_Gamma_GRAPH_PRODUCT {U : Type}
    (vertices : FiniteListing U) (frame : ElectionRMTCyclicGammaFrame U) :
    finiteCardinality ⟨subtypeListing (electionRMTCyclicGammaGraphFamilyListing vertices frame)
      (fun factors => ElectionOriginalProperBlockCondition (electionRMTCyclicGammaGraphEvaluate frame factors))⟩=
    ((electionRMTCyclicGammaAcceptedNativeWordListing frame).elements.map (fun codes =>
      ((electionRMTCyclicGammaSlotListing frame).elements.map (fun slot =>
        finiteCardinality ⟨electionRMTCyclicGammaGraphNativeCellListing vertices frame slot (codes.val slot)⟩)).prod)).sum := by
  let target := sigmaListing (electionRMTCyclicGammaAcceptedNativeWordListing frame) (fun codes =>
    generalPiListing (electionRMTCyclicGammaSlotListing frame) (fun slot => electionRMTCyclicGammaGraphNativeCellListing vertices frame slot (codes.val slot)))
  let labels := electionRMTCyclicGammaWholeGraphNativeProductLabels vertices frame
  refine (cardinality_bijection _ ⟨target⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse).trans ?_
  rw [cardinality_sigma (electionRMTCyclicGammaAcceptedNativeWordListing frame) (fun codes =>
    ⟨generalPiListing (electionRMTCyclicGammaSlotListing frame) (fun slot => electionRMTCyclicGammaGraphNativeCellListing vertices frame slot (codes.val slot))⟩)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro codes _
  exact cardinality_pi_general (electionRMTCyclicGammaSlotListing frame)
    (fun slot => ⟨electionRMTCyclicGammaGraphNativeCellListing vertices frame slot (codes.val slot)⟩) _


/-- BOTH actual COMPLETE accepted raw SOURCE and independent physical frame,
FULL native word and EVERY irreducible Gamma GRAPH/native cell inverse maps. -/
noncomputable def electionRMTCompleteAcceptedCyclicGammaNativeProductLabels {U : Type} (vertices : FiniteListing U) :
    LabelIso {source : ElectionRMTCompleteCyclicPortSource U //
      electionOriginalExecutableStateAccept (electionRMTCompleteCyclicPortNative vertices source)=true}
      (Sigma (fun frame : ElectionRMTCyclicGammaFrame U => ElectionRMTCyclicGammaIndependentNativeGraphData vertices frame)) :=
  (electionRMTCompleteAcceptedCyclicGammaGraphLabels vertices).trans
    (fiberwiseLabelIso (fun frame => electionRMTCyclicGammaWholeGraphNativeProductLabels vertices frame))

theorem election_rmt_gamma_cells_ENTIRE_COMPLETE_accepted_SOURCE_FORWARD_FULL_native_word {U : Type}
    (vertices : FiniteListing U)
    (source : {source : ElectionRMTCompleteCyclicPortSource U //
      electionOriginalExecutableStateAccept (electionRMTCompleteCyclicPortNative vertices source)=true}) :
    let data := (electionRMTCompleteAcceptedCyclicGammaNativeProductLabels vertices).forward source
    electionRMTCyclicGammaNativeWordResult data.fst data.snd.fst.val=some (electionRMTCompleteCyclicPortNative vertices source.val) := by
  let graphs := (electionRMTCompleteCyclicGammaGraphFamilyLabels vertices).forward source.val
  have result := election_rmt_gamma_cells_ENTIRE_ALL_Gamma_native_fold_IS_SOME_original_WHOLE_graph vertices graphs.fst graphs.snd
  have native := election_rmt_gamma_cells_ENTIRE_COMPLETE_SOURCE_FULL_native_IS_independent_WHOLE_GRAPH vertices source.val
  exact result.trans (congrArg some native.symm)

theorem election_rmt_gamma_cells_ENTIRE_COMPLETE_accepted_SOURCE_BACKWARD_FULL_native_word {U : Type}
    (vertices : FiniteListing U)
    (data : Sigma (fun frame : ElectionRMTCyclicGammaFrame U => ElectionRMTCyclicGammaIndependentNativeGraphData vertices frame)) :
    let source := (electionRMTCompleteAcceptedCyclicGammaNativeProductLabels vertices).backward data
    electionRMTCyclicGammaNativeWordResult data.fst data.snd.fst.val=some (electionRMTCompleteCyclicPortNative vertices source.val) := by
  have forward := election_rmt_gamma_cells_ENTIRE_COMPLETE_accepted_SOURCE_FORWARD_FULL_native_word vertices
    ((electionRMTCompleteAcceptedCyclicGammaNativeProductLabels vertices).backward data)
  dsimp only at forward ⊢
  rw [(electionRMTCompleteAcceptedCyclicGammaNativeProductLabels vertices).right_inverse data] at forward
  exact forward

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_rmt_actual_matching_ENTIRE_local_pole_action_then_relabel {U W Z : Type}
    (exchange : Bool) (left : LabelIso U W) (right : LabelIso W Z)
    (v : Sum (Fin 2) U) :
    (electionSPPhysicalPoleActionLabels exchange (left.trans right)).forward v=
      (electionSPPhysicalPoleActionLabels false right).forward
        ((electionSPPhysicalPoleActionLabels exchange left).forward v) := by
  cases exchange with
  | false =>
    exact congrArg (fun labels : LabelIso (Sum (Fin 2) U) (Sum (Fin 2) Z) => labels.forward v)
      (election_sp_monodromy_ENTIRE_pole_action_comp false false left right).symm
  | true =>
    exact congrArg (fun labels : LabelIso (Sum (Fin 2) U) (Sum (Fin 2) Z) => labels.forward v)
      (election_sp_monodromy_ENTIRE_pole_action_comp true false left right).symm

theorem election_rmt_actual_matching_ENTIRE_parallel_relabel_comp {U W Z : Type}
    (left : LabelIso U W) (right : LabelIso W Z) (v : Sum (Fin 2) U) :
    (electionPhysicalParallelInteriorLabels (left.trans right)).forward v=
      (electionPhysicalParallelInteriorLabels right).forward
        ((electionPhysicalParallelInteriorLabels left).forward v) := by
  cases v <;> rfl

/-- The protected private-cell relabeling extends to EVERY physical local
vertex, including BOTH actual poles of each original factor. -/
theorem election_rmt_actual_matching_ENTIRE_series_relabel_ALL_local_vertices {U W : Type}
    (allocation : ElectionSPOrderedSeriesAllocation U) (labels : LabelIso U W)
    (i : ElectionSPSeriesAllocationIndex allocation) (v : Sum (Fin 2) (ElectionSPSeriesAllocationCell allocation i)) :
    electionRMTSeriesFactorEmbedding (electionSPSeriesAllocationRelabel allocation labels)
      ((electionSPSeriesAllocationRelabelIndexLabels allocation labels).forward i)
      ((electionSPPhysicalPoleActionLabels false (electionSPSeriesAllocationRelabelCellLabels allocation labels i)).forward v)=
      (electionSPPhysicalPoleActionLabels false labels).forward (electionRMTSeriesFactorEmbedding allocation i v) := by
  induction allocation generalizing W with
  | single => rfl
  | extend frame initial ih =>
    cases i with
    | inl i =>
      exact (congrArg (electionSPSeriesSpineFirstEmbedding (electionSPSeriesFrameRelabel labels frame))
        (ih (electionSPSeriesFirstProfileLabels labels frame) i v)).trans
          (election_sp_concat_ENTIRE_first_profile_embedding labels frame (electionRMTSeriesFactorEmbedding initial i v))
    | inr point =>
      cases point
      exact election_sp_concat_ENTIRE_last_profile_embedding labels frame v

def electionRMTConcatFactorPhysicalEmbedding {A B U : Type}
    (suffix : ElectionSPOrderedSeriesAllocation B) (frame : ElectionSPSeriesSpineFrame U)
    (initial : ElectionSPOrderedSeriesAllocation A)
    (firstLabels : LabelIso A (ElectionSPSeriesSpinePrefixInterior frame))
    (lastLabels : LabelIso B (ElectionSPSeriesSpineFinalInterior frame)) :
    (i : Sum (ElectionSPSeriesAllocationIndex initial) (ElectionSPSeriesAllocationIndex suffix))→
      Sum (Fin 2) (ElectionSPAllocationConcatSourceCell initial suffix i)→Sum (Fin 2) U
  | Sum.inl i => fun v => electionSPSeriesSpineFirstEmbedding frame
      ((electionSPPhysicalPoleActionLabels false firstLabels).forward (electionRMTSeriesFactorEmbedding initial i v))
  | Sum.inr i => fun v => electionSPSeriesSpineLastEmbedding frame
      ((electionSPPhysicalPoleActionLabels false lastLabels).forward (electionRMTSeriesFactorEmbedding suffix i v))

/-- Concatenation retains the ENTIRE actual factor embedding, including
all original boundary/joint poles and every private physical label. -/
theorem election_rmt_actual_matching_ENTIRE_series_concat_ALL_local_vertices {A B U : Type}
    (suffix : ElectionSPOrderedSeriesAllocation B) (frame : ElectionSPSeriesSpineFrame U)
    (initial : ElectionSPOrderedSeriesAllocation A)
    (firstLabels : LabelIso A (ElectionSPSeriesSpinePrefixInterior frame))
    (lastLabels : LabelIso B (ElectionSPSeriesSpineFinalInterior frame))
    (i : Sum (ElectionSPSeriesAllocationIndex initial) (ElectionSPSeriesAllocationIndex suffix))
    (v : Sum (Fin 2) (ElectionSPAllocationConcatSourceCell initial suffix i)) :
    electionRMTSeriesFactorEmbedding (electionSPSeriesAllocationConcat suffix frame initial firstLabels lastLabels)
      ((electionSPSeriesAllocationConcatIndexLabels suffix frame initial firstLabels lastLabels).forward i)
      ((electionSPPhysicalPoleActionLabels false (electionSPSeriesAllocationConcatCellLabels suffix frame initial firstLabels lastLabels i)).forward v)=
      electionRMTConcatFactorPhysicalEmbedding suffix frame initial firstLabels lastLabels i v := by
  induction suffix generalizing A U with
  | single =>
    cases i with
    | inl i =>
      exact congrArg (electionSPSeriesSpineFirstEmbedding frame)
        (election_rmt_actual_matching_ENTIRE_series_relabel_ALL_local_vertices initial firstLabels i v)
    | inr i => rfl
  | extend inside before ih =>
    let moved := electionSPSeriesFrameRelabel lastLabels inside
    rcases i with i | (i | point)
    · refine (congrArg (electionSPSeriesSpineFirstEmbedding (electionSPSeriesRotateOuter frame moved))
        (ih (electionSPSeriesRotateInner frame moved) initial
          (firstLabels.trans (electionSPSeriesRotateFirstLabels frame moved))
          ((electionSPSeriesFirstProfileLabels lastLabels inside).trans (electionSPSeriesRotateMiddleLabels frame moved)) (Sum.inl i) v)).trans ?_
      simpa only [electionRMTConcatFactorPhysicalEmbedding,
        electionSPPhysicalPoleActionLabels, election_rmt_actual_matching_ENTIRE_parallel_relabel_comp] using
        election_sp_concat_ENTIRE_rotated_first_coordinates frame moved
          ((electionSPPhysicalPoleActionLabels false firstLabels).forward (electionRMTSeriesFactorEmbedding initial i v))
    · refine (congrArg (electionSPSeriesSpineFirstEmbedding (electionSPSeriesRotateOuter frame moved))
        (ih (electionSPSeriesRotateInner frame moved) initial
          (firstLabels.trans (electionSPSeriesRotateFirstLabels frame moved))
          ((electionSPSeriesFirstProfileLabels lastLabels inside).trans (electionSPSeriesRotateMiddleLabels frame moved)) (Sum.inr i) v)).trans ?_
      simpa only [electionRMTConcatFactorPhysicalEmbedding, electionRMTSeriesFactorEmbedding,
        electionSPPhysicalPoleActionLabels, election_rmt_actual_matching_ENTIRE_parallel_relabel_comp] using
        (election_sp_concat_ENTIRE_rotated_middle_coordinates frame moved
        ((electionSPPhysicalPoleActionLabels false (electionSPSeriesFirstProfileLabels lastLabels inside)).forward
          (electionRMTSeriesFactorEmbedding before i v))).trans
            (congrArg (electionSPSeriesSpineLastEmbedding frame)
              (election_sp_concat_ENTIRE_first_profile_embedding lastLabels inside (electionRMTSeriesFactorEmbedding before i v)))
    · cases point
      change electionSPSeriesSpineLastEmbedding (electionSPSeriesRotateOuter frame moved)
        ((electionSPPhysicalPoleActionLabels false ((electionSPSeriesLastProfileLabels lastLabels inside).trans
          (electionSPSeriesRotateLastLabels frame moved))).forward v)=_
      rw [election_rmt_actual_matching_ENTIRE_local_pole_action_then_relabel]
      exact (election_sp_concat_ENTIRE_rotated_last_coordinates frame moved
        ((electionSPPhysicalPoleActionLabels false (electionSPSeriesLastProfileLabels lastLabels inside)).forward v)).trans
          (congrArg (electionSPSeriesSpineLastEmbedding frame) (election_sp_concat_ENTIRE_last_profile_embedding lastLabels inside v))

/-- Reversal transports EVERY original factor vertex and exchanges the two
physical local poles, rather than merely permuting the private populations. -/
theorem election_rmt_actual_matching_ENTIRE_series_reverse_ALL_local_vertices {U : Type}
    (allocation : ElectionSPOrderedSeriesAllocation U)
    (i : ElectionSPSeriesAllocationIndex allocation)
    (v : Sum (Fin 2) (ElectionSPSeriesAllocationCell allocation i)) :
    electionRMTSeriesFactorEmbedding (electionSPSeriesAllocationReverse allocation)
      ((electionSPSeriesAllocationReverseIndexLabels allocation).forward i)
      ((electionSPPhysicalPoleActionLabels true (electionSPSeriesAllocationReverseCellLabels allocation i)).forward v)=
      (electionSPPoleSwapLabels U).forward (electionRMTSeriesFactorEmbedding allocation i v) := by
  induction allocation with
  | single =>
    cases v with
    | inl pole => rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl <;> rfl
    | inr _ => rfl
  | extend frame initial ih =>
    let suffix := electionSPSeriesAllocationReverse initial
    let reversed := electionSPSeriesReverseFrame frame
    let first := electionSPSeriesReverseFirstLabels frame
    let last := electionSPSeriesReverseLastLabels frame
    let atom : ElectionSPOrderedSeriesAllocation (ElectionSPSeriesSpineFinalInterior frame) := .single
    cases i with
    | inl i =>
      change electionRMTSeriesFactorEmbedding (electionSPSeriesAllocationConcat suffix reversed atom first last)
        ((electionSPSeriesAllocationConcatIndexLabels suffix reversed atom first last).forward
          (Sum.inr ((electionSPSeriesAllocationReverseIndexLabels initial).forward i)))
        ((electionSPPhysicalPoleActionLabels true
          ((electionSPSeriesAllocationReverseCellLabels initial i).trans
            (electionSPSeriesAllocationConcatCellLabels suffix reversed atom first last
              (Sum.inr ((electionSPSeriesAllocationReverseIndexLabels initial).forward i))))).forward v)=_
      rw [election_rmt_actual_matching_ENTIRE_local_pole_action_then_relabel,
        election_rmt_actual_matching_ENTIRE_series_concat_ALL_local_vertices]
      change electionSPSeriesSpineLastEmbedding reversed
        ((electionSPPhysicalPoleActionLabels false last).forward
          (electionRMTSeriesFactorEmbedding suffix ((electionSPSeriesAllocationReverseIndexLabels initial).forward i)
            ((electionSPPhysicalPoleActionLabels true (electionSPSeriesAllocationReverseCellLabels initial i)).forward v)))=_
      rw [ih i v]
      exact election_sp_reverse_ENTIRE_last_profile_coordinates frame (electionRMTSeriesFactorEmbedding initial i v)
    | inr point =>
      cases point
      change electionRMTSeriesFactorEmbedding (electionSPSeriesAllocationConcat suffix reversed atom first last)
        ((electionSPSeriesAllocationConcatIndexLabels suffix reversed atom first last).forward (Sum.inl ()))
        ((electionSPPhysicalPoleActionLabels false
          (electionSPSeriesAllocationConcatCellLabels suffix reversed atom first last (Sum.inl ()))).forward
            ((electionSPPoleSwapLabels _).forward v))=_
      rw [election_rmt_actual_matching_ENTIRE_series_concat_ALL_local_vertices]
      exact election_sp_reverse_ENTIRE_first_profile_coordinates frame v

/-- The actual signed allocation action carries EVERY factor endpoint and
private vertex along the SAME global pole/private-label map. -/
theorem election_rmt_actual_matching_ENTIRE_allocation_action_ALL_local_vertices {U W : Type}
    (exchange : Bool) (labels : LabelIso U W)
    (allocation : ElectionSPOrderedSeriesAllocation U)
    (i : ElectionSPSeriesAllocationIndex allocation)
    (v : Sum (Fin 2) (ElectionSPSeriesAllocationCell allocation i)) :
    electionRMTSeriesFactorEmbedding (electionRMTAllocationAction exchange labels allocation)
      ((electionRMTAllocationIndexLabels exchange labels allocation).forward i)
      ((electionSPPhysicalPoleActionLabels exchange (electionRMTAllocationForwardCellLabels exchange labels allocation i)).forward v)=
      (electionSPPhysicalPoleActionLabels exchange labels).forward (electionRMTSeriesFactorEmbedding allocation i v) := by
  cases exchange with
  | false => exact election_rmt_actual_matching_ENTIRE_series_relabel_ALL_local_vertices allocation labels i v
  | true =>
    change electionRMTSeriesFactorEmbedding (electionSPSeriesAllocationRelabel (electionSPSeriesAllocationReverse allocation) labels)
      ((electionSPSeriesAllocationRelabelIndexLabels (electionSPSeriesAllocationReverse allocation) labels).forward
        ((electionSPSeriesAllocationReverseIndexLabels allocation).forward i))
      ((electionSPPhysicalPoleActionLabels true
        ((electionSPSeriesAllocationReverseCellLabels allocation i).trans
          (electionSPSeriesAllocationRelabelCellLabels (electionSPSeriesAllocationReverse allocation) labels
            ((electionSPSeriesAllocationReverseIndexLabels allocation).forward i)))).forward v)=_
    rw [election_rmt_actual_matching_ENTIRE_local_pole_action_then_relabel,
      election_rmt_actual_matching_ENTIRE_series_relabel_ALL_local_vertices,
      election_rmt_actual_matching_ENTIRE_series_reverse_ALL_local_vertices]
    rfl

/-- Matching records actual physical slot coordinates, local pole parity and
private-label bijections. It contains no graph, code, acceptance or count. -/
structure ElectionRMTCyclicGammaPhysicalMatching {U W : Type}
    (source : ElectionRMTCyclicGammaFrame U) (target : ElectionRMTCyclicGammaFrame W)
    (whole : LabelIso (Sum (Fin 2) U) (Sum (Fin 2) W)) where
  slots : LabelIso (ElectionRMTCyclicGammaSlot source) (ElectionRMTCyclicGammaSlot target)
  exchange : ElectionRMTCyclicGammaSlot source→Bool
  privateLabels : (i : ElectionRMTCyclicGammaSlot source)→
    LabelIso (ElectionRMTCyclicGammaCell source i) (ElectionRMTCyclicGammaCell target (slots.forward i))
  compatible : ∀ i v,whole.forward (electionRMTCyclicGammaEmbedding source i v)=
    electionRMTCyclicGammaEmbedding target (slots.forward i)
      ((electionSPPhysicalPoleActionLabels (exchange i) (privateLabels i)).forward v)

/-- Actual independent frame action; Gamma payloads are never inspected. -/
noncomputable def electionRMTCyclicGammaFrameAction {U W : Type}
    (exchange : Bool) (labels : LabelIso U W) (frame : ElectionRMTCyclicGammaFrame U) :
    ElectionRMTCyclicGammaFrame W :=
  ⟨electionRMTCyclicSelectedAction labels frame.fst,
    ⟨electionRMTAllocationAction exchange (electionRMTCyclicPredicateFiberLabels labels frame.fst.val) frame.snd.val,
      by
        exact (election_rmt_action_ENTIRE_frame_word_length exchange
          (electionRMTCyclicPredicateFiberLabels labels frame.fst.val) frame.snd.val).symm ▸ frame.snd.property⟩⟩

noncomputable def electionRMTCyclicGammaFrameActionSlots {U W : Type}
    (exchange : Bool) (labels : LabelIso U W) (frame : ElectionRMTCyclicGammaFrame U) :
    LabelIso (ElectionRMTCyclicGammaSlot frame)
      (ElectionRMTCyclicGammaSlot (electionRMTCyclicGammaFrameAction exchange labels frame)) :=
  sumLabelIso (LabelIso.identity Unit)
    (electionRMTAllocationIndexLabels exchange (electionRMTCyclicPredicateFiberLabels labels frame.fst.val) frame.snd.val)

noncomputable def electionRMTCyclicGammaFrameActionPrivateLabels {U W : Type}
    (exchange : Bool) (labels : LabelIso U W) (frame : ElectionRMTCyclicGammaFrame U) :
    (i : ElectionRMTCyclicGammaSlot frame)→
      LabelIso (ElectionRMTCyclicGammaCell frame i)
        (ElectionRMTCyclicGammaCell (electionRMTCyclicGammaFrameAction exchange labels frame)
          ((electionRMTCyclicGammaFrameActionSlots exchange labels frame).forward i))
  | Sum.inl _ => electionRMTCyclicPredicateFiberLabels labels (fun v => ¬frame.fst.val v)
  | Sum.inr i => electionRMTAllocationForwardCellLabels exchange
      (electionRMTCyclicPredicateFiberLabels labels frame.fst.val) frame.snd.val i

/-- DERIVED physical matching for every actual pole/private relabeling.
The coordinate law covers all vertices of COMPLETE closing and every open Gamma. -/
noncomputable def electionRMTCyclicGammaFrameActionMatching {U W : Type}
    (exchange : Bool) (labels : LabelIso U W) (frame : ElectionRMTCyclicGammaFrame U) :
    ElectionRMTCyclicGammaPhysicalMatching frame (electionRMTCyclicGammaFrameAction exchange labels frame)
      (electionSPPhysicalPoleActionLabels exchange labels) where
  slots := electionRMTCyclicGammaFrameActionSlots exchange labels frame
  exchange _ := exchange
  privateLabels := electionRMTCyclicGammaFrameActionPrivateLabels exchange labels frame
  compatible i v := by
    cases i with
    | inl _ => exact (election_rmt_cyclic_frame_ENTIRE_selected_embedding_pole_action exchange labels
        (fun v => ¬frame.fst.val v) v).symm
    | inr i =>
      exact (election_rmt_cyclic_frame_ENTIRE_selected_embedding_pole_action exchange labels frame.fst.val
        (electionRMTSeriesFactorEmbedding frame.snd.val i v)).symm.trans
          (congrArg (electionRMTCyclicSelectedEmbedding (fun w => frame.fst.val (labels.backward w)))
            (election_rmt_actual_matching_ENTIRE_allocation_action_ALL_local_vertices exchange
              (electionRMTCyclicPredicateFiberLabels labels frame.fst.val) frame.snd.val i v).symm)

/-- The actual SOURCE action uses exactly the independently constructed
frame action, with no dependency on Gamma codes. -/
theorem election_rmt_actual_matching_ENTIRE_SOURCE_action_frame_IS_independent {U W : Type}
    (exchange : Bool) (labels : LabelIso U W) (source : ElectionRMTCompleteCyclicPortSource U) :
    ((electionRMTCompleteCyclicGammaRawFamilyLabels W).forward
      (electionRMTCompleteCyclicSourceAction exchange labels source)).fst=
      electionRMTCyclicGammaFrameAction exchange labels ((electionRMTCompleteCyclicGammaRawFamilyLabels U).forward source).fst := by
  rcases source with ⟨selected,allocation,⟨⟨children,outside⟩,positive⟩⟩
  rfl

/-- Independent graphless pivot frame, defined solely from the original
selected stock, joints and allocation, including empty closing private stock. -/
noncomputable def electionRMTCyclicGammaPivotFrame {U : Type}
    (frame : ElectionRMTCyclicGammaFrame U) : ElectionRMTCyclicGammaFrame U := by
  rcases frame with ⟨selected,⟨allocation,positive⟩⟩
  cases allocation with
  | single => exact False.elim (by change 2≤1 at positive;omega)
  | extend node initial =>
    exact ⟨electionRMTCyclicPivotSelected selected node,
      ⟨.extend (electionRMTCyclicPivotFrame selected node)
        (electionRMTAllocationAction true (electionRMTCyclicPivotPrefixLabels selected node) initial),by
          simpa only [electionSPSeriesAllocationIndexWord,List.length_append,List.length_map,List.length_cons,List.length_nil,
            election_rmt_action_ENTIRE_frame_word_length] using positive⟩⟩

noncomputable def electionRMTCyclicGammaPivotWholeLabels {U : Type}
    (frame : ElectionRMTCyclicGammaFrame U) : LabelIso (Sum (Fin 2) U) (Sum (Fin 2) U) := by
  rcases frame with ⟨selected,⟨allocation,positive⟩⟩
  cases allocation with
  | single => exact False.elim (by change 2≤1 at positive;omega)
  | extend node initial => exact electionRMTCyclicPivotPoleLabels selected node

noncomputable def electionRMTCyclicGammaPivotSlots {U : Type}
    (frame : ElectionRMTCyclicGammaFrame U) :
    LabelIso (ElectionRMTCyclicGammaSlot frame) (ElectionRMTCyclicGammaSlot (electionRMTCyclicGammaPivotFrame frame)) := by
  rcases frame with ⟨selected,⟨allocation,positive⟩⟩
  cases allocation with
  | single => exact False.elim (by change 2≤1 at positive;omega)
  | extend node initial =>
    let labels := electionRMTAllocationIndexLabels true (electionRMTCyclicPivotPrefixLabels selected node) initial
    exact {
      forward := fun port => match port with
        | Sum.inl _ => Sum.inr (Sum.inr ())
        | Sum.inr (Sum.inl i) => Sum.inr (Sum.inl (labels.forward i))
        | Sum.inr (Sum.inr _) => Sum.inl ()
      backward := fun port => match port with
        | Sum.inl _ => Sum.inr (Sum.inr ())
        | Sum.inr (Sum.inl i) => Sum.inr (Sum.inl (labels.backward i))
        | Sum.inr (Sum.inr _) => Sum.inl ()
      left_inverse := by
        intro port
        rcases port with point | (i | point)
        · cases point;rfl
        · exact congrArg (fun i => Sum.inr (Sum.inl i)) (labels.left_inverse i)
        · cases point;rfl
      right_inverse := by
        intro port
        rcases port with point | (i | point)
        · cases point;rfl
        · exact congrArg (fun i => Sum.inr (Sum.inl i)) (labels.right_inverse i)
        · cases point;rfl }

/-- The prefix reverses its poles; the old closing/final Gamma retain
both directed poles when they exchange their two roles. -/
def electionRMTCyclicGammaPivotExchange {U : Type} (frame : ElectionRMTCyclicGammaFrame U) :
    ElectionRMTCyclicGammaSlot frame→Bool := by
  rcases frame with ⟨selected,⟨allocation,positive⟩⟩
  cases allocation with
  | single => exact False.elim (by change 2≤1 at positive;omega)
  | extend node initial =>
    exact fun port => match port with
      | Sum.inl _ => false
      | Sum.inr (Sum.inl _) => true
      | Sum.inr (Sum.inr _) => false

noncomputable def electionRMTCyclicGammaPivotPrivateLabels {U : Type} (frame : ElectionRMTCyclicGammaFrame U) :
    (i : ElectionRMTCyclicGammaSlot frame)→
      LabelIso (ElectionRMTCyclicGammaCell frame i)
        (ElectionRMTCyclicGammaCell (electionRMTCyclicGammaPivotFrame frame)
          ((electionRMTCyclicGammaPivotSlots frame).forward i)) := by
  rcases frame with ⟨selected,⟨allocation,positive⟩⟩
  cases allocation with
  | single => exact False.elim (by change 2≤1 at positive;omega)
  | extend node initial =>
    intro port
    rcases port with point | (i | point)
    · exact electionRMTCyclicPivotLastLabels selected node
    · exact electionRMTAllocationForwardCellLabels true (electionRMTCyclicPivotPrefixLabels selected node) initial i
    · exact electionRMTCyclicPivotOutsideLabels selected node

/-- Actual pivot matching is DERIVED for every original directed Gamma,
with the precise slot permutation, pole parity and physical private labels. -/
noncomputable def electionRMTCyclicGammaPivotMatching {U : Type} (frame : ElectionRMTCyclicGammaFrame U) :
    ElectionRMTCyclicGammaPhysicalMatching frame (electionRMTCyclicGammaPivotFrame frame)
      (electionRMTCyclicGammaPivotWholeLabels frame) where
  slots := electionRMTCyclicGammaPivotSlots frame
  exchange := electionRMTCyclicGammaPivotExchange frame
  privateLabels := electionRMTCyclicGammaPivotPrivateLabels frame
  compatible := by
    rcases frame with ⟨selected,⟨allocation,positive⟩⟩
    cases allocation with
    | single => exact False.elim (by change 2≤1 at positive;omega)
    | extend node initial =>
      intro port v
      rcases port with point | (i | point)
      · exact (election_rmt_cyclic_pivot_ENTIRE_former_closing_embedding_physical_pins selected node v).symm
      · exact (election_rmt_cyclic_pivot_ENTIRE_prefix_embedding_physical_pins selected node
          (electionRMTSeriesFactorEmbedding initial i v)).symm.trans
            (congrArg (fun v => electionRMTCyclicSelectedEmbedding (electionRMTCyclicPivotSelected selected node).val
              (electionSPSeriesSpineFirstEmbedding (electionRMTCyclicPivotFrame selected node) v))
              (election_rmt_actual_matching_ENTIRE_allocation_action_ALL_local_vertices true
                (electionRMTCyclicPivotPrefixLabels selected node) initial i v).symm)
      · exact (election_rmt_cyclic_pivot_ENTIRE_former_last_embedding_physical_pins selected node v).symm

/-- A complete raw SOURCE has its literal independent frame. -/
def electionRMTCyclicGammaSourceFrame {U : Type} (source : ElectionRMTCompleteCyclicPortSource U) :
    ElectionRMTCyclicGammaFrame U :=
  ((electionRMTCompleteCyclicGammaRawFamilyLabels U).forward source).fst

theorem election_rmt_actual_matching_ENTIRE_SOURCE_pivot_frame_IS_independent {U : Type}
    (source : ElectionRMTCompleteCyclicPortSource U) :
    electionRMTCyclicGammaSourceFrame (electionRMTCyclicClosingPivot source)=
      electionRMTCyclicGammaPivotFrame (electionRMTCyclicGammaSourceFrame source) := by
  rcases source with ⟨selected,allocation,⟨⟨children,outside⟩,positive⟩⟩
  cases allocation with
  | single => exact False.elim (by change 2≤1 at positive;omega)
  | extend node initial => rfl

/-- Matching composes with the literal private return permutation and XOR
of the actual local pole parities. No Gamma graph is used in composition. -/
noncomputable def ElectionRMTCyclicGammaPhysicalMatching.trans {U W Z : Type}
    {source : ElectionRMTCyclicGammaFrame U} {middle : ElectionRMTCyclicGammaFrame W} {target : ElectionRMTCyclicGammaFrame Z}
    {whole : LabelIso (Sum (Fin 2) U) (Sum (Fin 2) W)} {next : LabelIso (Sum (Fin 2) W) (Sum (Fin 2) Z)}
    (first : ElectionRMTCyclicGammaPhysicalMatching source middle whole)
    (second : ElectionRMTCyclicGammaPhysicalMatching middle target next) :
    ElectionRMTCyclicGammaPhysicalMatching source target (whole.trans next) where
  slots := first.slots.trans second.slots
  exchange i := Bool.xor (first.exchange i) (second.exchange (first.slots.forward i))
  privateLabels i := (first.privateLabels i).trans (second.privateLabels (first.slots.forward i))
  compatible i v := by
    have compose := congrArg (fun labels : LabelIso (Sum (Fin 2) (ElectionRMTCyclicGammaCell source i))
      (Sum (Fin 2) (ElectionRMTCyclicGammaCell target (second.slots.forward (first.slots.forward i)))) => labels.forward v)
      (election_sp_monodromy_ENTIRE_pole_action_comp (first.exchange i) (second.exchange (first.slots.forward i))
        (first.privateLabels i) (second.privateLabels (first.slots.forward i)))
    exact (congrArg next.forward (first.compatible i v)).trans
      ((second.compatible (first.slots.forward i)
        ((electionSPPhysicalPoleActionLabels (first.exchange i) (first.privateLabels i)).forward v)).trans
        (congrArg (electionRMTCyclicGammaEmbedding target (second.slots.forward (first.slots.forward i))) compose))

/-- The independent physical matcher discharges the full WHOLE graph/Gamma
covariance interface, with the actual local pole parity visible at every slot. -/
theorem election_rmt_actual_matching_ENTIRE_WHOLE_graph_IFF_ALL_Gamma {U W : Type}
    (source : ElectionRMTCyclicGammaFrame U) (target : ElectionRMTCyclicGammaFrame W)
    (whole : LabelIso (Sum (Fin 2) U) (Sum (Fin 2) W))
    (matching : ElectionRMTCyclicGammaPhysicalMatching source target whole)
    (first : ElectionRMTCyclicGammaGraphFamily source) (last : ElectionRMTCyclicGammaGraphFamily target) :
    transportedRelation whole (electionRMTCyclicGammaGraphEvaluate source first)=electionRMTCyclicGammaGraphEvaluate target last ↔
      ∀ i,transportedRelation (electionSPPhysicalPoleActionLabels (matching.exchange i) (matching.privateLabels i))
        (first i).val=(last (matching.slots.forward i)).val :=
  election_rmt_gamma_cells_ENTIRE_WHOLE_graph_transport_IFF_EVERY_actual_Gamma_covariance source target first last whole
    matching.slots (fun i => electionSPPhysicalPoleActionLabels (matching.exchange i) (matching.privateLabels i)) matching.compatible

noncomputable def electionRMTCyclicGammaSourceActionMatching {U W : Type}
    (exchange : Bool) (labels : LabelIso U W) (source : ElectionRMTCompleteCyclicPortSource U) :
    ElectionRMTCyclicGammaPhysicalMatching (electionRMTCyclicGammaSourceFrame source)
      (electionRMTCyclicGammaSourceFrame (electionRMTCompleteCyclicSourceAction exchange labels source))
      (electionSPPhysicalPoleActionLabels exchange labels) := by
  rcases source with ⟨selected,allocation,⟨⟨children,outside⟩,positive⟩⟩
  exact electionRMTCyclicGammaFrameActionMatching exchange labels ⟨selected,⟨allocation,positive⟩⟩

noncomputable def electionRMTCyclicGammaSourcePivotMatching {U : Type}
    (source : ElectionRMTCompleteCyclicPortSource U) :
    ElectionRMTCyclicGammaPhysicalMatching (electionRMTCyclicGammaSourceFrame source)
      (electionRMTCyclicGammaSourceFrame (electionRMTCyclicClosingPivot source))
      (electionRMTCyclicClosingPivotPoleLabels source) := by
  rcases source with ⟨selected,allocation,⟨⟨children,outside⟩,positive⟩⟩
  cases allocation with
  | single => exact False.elim (by change 2≤1 at positive;omega)
  | extend node initial => exact electionRMTCyclicGammaPivotMatching ⟨selected,⟨.extend node initial,positive⟩⟩

/-- Gamma embedding on the ORIGINAL physical vertex stock, via the
actual pole/survivor frame. Every private cell remains a separate population. -/
noncomputable def electionRMTPhysicalCyclicGammaEmbedding {V : Type} (vertices : FiniteListing V)
    (source : ElectionRMTPhysicalCyclicSource vertices)
    (i : ElectionRMTCyclicGammaSlot (electionRMTCyclicGammaSourceFrame source.snd.val))
    (v : Sum (Fin 2) (ElectionRMTCyclicGammaCell (electionRMTCyclicGammaSourceFrame source.snd.val) i)) : V :=
  (electionPhysicalReferenceLabels source.fst.val.fst source.fst.val.snd source.fst.property).backward
    (electionRMTCyclicGammaEmbedding (electionRMTCyclicGammaSourceFrame source.snd.val) i v)

/-- Actual physical matching on the original stocks. The payload-free
coordinate equation records the WHOLE vertex action, not a graph assumption. -/
structure ElectionRMTPhysicalCyclicGammaMatching {V W : Type}
    (vertices : FiniteListing V) (targetVertices : FiniteListing W)
    (source : ElectionRMTPhysicalCyclicSource vertices) (target : ElectionRMTPhysicalCyclicSource targetVertices)
    (whole : LabelIso V W) where
  slots : LabelIso (ElectionRMTCyclicGammaSlot (electionRMTCyclicGammaSourceFrame source.snd.val))
    (ElectionRMTCyclicGammaSlot (electionRMTCyclicGammaSourceFrame target.snd.val))
  exchange : ElectionRMTCyclicGammaSlot (electionRMTCyclicGammaSourceFrame source.snd.val)→Bool
  privateLabels : (i : ElectionRMTCyclicGammaSlot (electionRMTCyclicGammaSourceFrame source.snd.val))→
    LabelIso (ElectionRMTCyclicGammaCell (electionRMTCyclicGammaSourceFrame source.snd.val) i)
      (ElectionRMTCyclicGammaCell (electionRMTCyclicGammaSourceFrame target.snd.val) (slots.forward i))
  compatible : ∀ i v,whole.forward (electionRMTPhysicalCyclicGammaEmbedding vertices source i v)=
    electionRMTPhysicalCyclicGammaEmbedding targetVertices target (slots.forward i)
      ((electionSPPhysicalPoleActionLabels (exchange i) (privateLabels i)).forward v)

/-- Reframe a DERIVED normalized matching using a proved input coordinate
law. This adapter never reads or transports a Gamma graph. -/
noncomputable def electionRMTPhysicalCyclicGammaMatchingFromNormalized {V W : Type}
    (vertices : FiniteListing V) (targetVertices : FiniteListing W)
    (source : ElectionRMTPhysicalCyclicSource vertices) (target : ElectionRMTPhysicalCyclicSource targetVertices)
    (whole : LabelIso V W)
    (normalized : LabelIso (Sum (Fin 2) (OrdinaryTwoMark source.fst.val.fst source.fst.val.snd))
      (Sum (Fin 2) (OrdinaryTwoMark target.fst.val.fst target.fst.val.snd)))
    (matching : ElectionRMTCyclicGammaPhysicalMatching (electionRMTCyclicGammaSourceFrame source.snd.val)
      (electionRMTCyclicGammaSourceFrame target.snd.val) normalized)
    (coordinates : ∀ w,normalized.backward
      ((electionPhysicalReferenceLabels target.fst.val.fst target.fst.val.snd target.fst.property).forward w)=
      (electionPhysicalReferenceLabels source.fst.val.fst source.fst.val.snd source.fst.property).forward (whole.backward w)) :
    ElectionRMTPhysicalCyclicGammaMatching vertices targetVertices source target whole where
  slots := matching.slots
  exchange := matching.exchange
  privateLabels := matching.privateLabels
  compatible i v := by
    let old := electionPhysicalReferenceLabels source.fst.val.fst source.fst.val.snd source.fst.property
    let new := electionPhysicalReferenceLabels target.fst.val.fst target.fst.val.snd target.fst.property
    let point := electionRMTCyclicGammaEmbedding (electionRMTCyclicGammaSourceFrame source.snd.val) i v
    have step := coordinates (whole.forward (old.backward point))
    change normalized.backward (new.forward (whole.forward (old.backward point)))=
      old.forward (whole.backward (whole.forward (old.backward point))) at step
    rw [whole.left_inverse,old.right_inverse] at step
    have mapped := congrArg normalized.forward step
    rw [normalized.right_inverse] at mapped
    have physical := congrArg new.backward mapped
    rw [new.left_inverse] at physical
    exact physical.trans (congrArg new.backward (matching.compatible i v))

/-- DIRECT physical pivot: the actual pole pair changes while the WHOLE
physical vertex map is identity. Every Gamma slot has its derived local parity. -/
noncomputable def electionRMTPhysicalCyclicGammaClosingPivotMatching {V : Type} (vertices : FiniteListing V)
    (source : ElectionRMTPhysicalCyclicSource vertices) :
    ElectionRMTPhysicalCyclicGammaMatching vertices vertices source (electionRMTPhysicalCyclicClosingPivot vertices source)
      (LabelIso.identity V) :=
  electionRMTPhysicalCyclicGammaMatchingFromNormalized vertices vertices source
    (electionRMTPhysicalCyclicClosingPivot vertices source) (LabelIso.identity V) _
    ((electionRMTCyclicGammaSourcePivotMatching source.snd.val).trans
      (electionRMTCyclicGammaSourceActionMatching false (electionRMTCyclicPhysicalPivotPrivateLabels vertices source)
        (electionRMTCyclicClosingPivot source.snd.val)))
    (election_rmt_cyclic_frame_ENTIRE_physical_pivot_ALL_frame_coordinates vertices source)

/-- DIRECT physical reflection: both actual root poles and ALL Gamma
cells move by the protected raw action while every original vertex stays fixed. -/
noncomputable def electionRMTPhysicalCyclicGammaReflectionMatching {V : Type} (vertices : FiniteListing V)
    (source : ElectionRMTPhysicalCyclicSource vertices) :
    ElectionRMTPhysicalCyclicGammaMatching vertices vertices source (electionRMTPhysicalCyclicReflection vertices source)
      (LabelIso.identity V) :=
  electionRMTPhysicalCyclicGammaMatchingFromNormalized vertices vertices source
    (electionRMTPhysicalCyclicReflection vertices source) (LabelIso.identity V) _
    (electionRMTCyclicGammaSourceActionMatching true
      (electionRMTCyclicPhysicalReflectionPrivateLabels source.fst.val.fst source.fst.val.snd) source.snd.val)
    (election_rmt_cyclic_rotation_ENTIRE_reflection_ALL_input_frame_coordinates vertices source)

/-- DIRECT whole-population relabeling derives the exact matching of all
Gamma cells, including their physical pole and private-label action. -/
noncomputable def electionRMTPhysicalCyclicGammaExternalMatching {V W : Type}
    (vertices : FiniteListing V) (targetVertices : FiniteListing W) (whole : LabelIso V W)
    (source : ElectionRMTPhysicalCyclicSource vertices) :
    ElectionRMTPhysicalCyclicGammaMatching vertices targetVertices source
      (electionRMTPhysicalCyclicExternalAction vertices targetVertices whole source) whole :=
  electionRMTPhysicalCyclicGammaMatchingFromNormalized vertices targetVertices source
    (electionRMTPhysicalCyclicExternalAction vertices targetVertices whole source) whole _
    (electionRMTCyclicGammaSourceActionMatching false
      (electionRMTCyclicPhysicalSurvivorLabels whole source.fst.val.fst source.fst.val.snd) source.snd.val)
    (election_rmt_phase_ENTIRE_external_ALL_input_frame_coordinates vertices targetVertices whole source)

/-- Matchings compose on the actual original vertex stocks; the resulting
private maps are literal compositions and pole parities are their XORs. -/
noncomputable def ElectionRMTPhysicalCyclicGammaMatching.trans {V W Z : Type}
    {vertices : FiniteListing V} {middleVertices : FiniteListing W} {targetVertices : FiniteListing Z}
    {source : ElectionRMTPhysicalCyclicSource vertices} {middle : ElectionRMTPhysicalCyclicSource middleVertices}
    {target : ElectionRMTPhysicalCyclicSource targetVertices} {whole : LabelIso V W} {next : LabelIso W Z}
    (first : ElectionRMTPhysicalCyclicGammaMatching vertices middleVertices source middle whole)
    (second : ElectionRMTPhysicalCyclicGammaMatching middleVertices targetVertices middle target next) :
    ElectionRMTPhysicalCyclicGammaMatching vertices targetVertices source target (whole.trans next) where
  slots := first.slots.trans second.slots
  exchange i := Bool.xor (first.exchange i) (second.exchange (first.slots.forward i))
  privateLabels i := (first.privateLabels i).trans (second.privateLabels (first.slots.forward i))
  compatible i v := by
    have compose := congrArg (fun labels : LabelIso (Sum (Fin 2) (ElectionRMTCyclicGammaCell
      (electionRMTCyclicGammaSourceFrame source.snd.val) i))
      (Sum (Fin 2) (ElectionRMTCyclicGammaCell (electionRMTCyclicGammaSourceFrame target.snd.val)
        (second.slots.forward (first.slots.forward i)))) => labels.forward v)
      (election_sp_monodromy_ENTIRE_pole_action_comp (first.exchange i) (second.exchange (first.slots.forward i))
        (first.privateLabels i) (second.privateLabels (first.slots.forward i)))
    exact (congrArg next.forward (first.compatible i v)).trans
      ((second.compatible (first.slots.forward i)
        ((electionSPPhysicalPoleActionLabels (first.exchange i) (first.privateLabels i)).forward v)).trans
        (congrArg (electionRMTPhysicalCyclicGammaEmbedding targetVertices target
          (second.slots.forward (first.slots.forward i))) compose))

noncomputable def electionRMTPhysicalCyclicGammaIdentityMatching {V : Type} (vertices : FiniteListing V)
    (source : ElectionRMTPhysicalCyclicSource vertices) :
    ElectionRMTPhysicalCyclicGammaMatching vertices vertices source source (LabelIso.identity V) where
  slots := LabelIso.identity _
  exchange _ := false
  privateLabels _ := LabelIso.identity _
  compatible i v := by
    have same : (electionSPPhysicalPoleActionLabels false (LabelIso.identity
      (ElectionRMTCyclicGammaCell (electionRMTCyclicGammaSourceFrame source.snd.val) i))).forward v=v := by cases v <;> rfl
    exact congrArg (electionRMTPhysicalCyclicGammaEmbedding vertices source i) same.symm

noncomputable def electionRMTPhysicalCyclicGammaRotationMatching {V : Type} (vertices : FiniteListing V)
    (source : ElectionRMTPhysicalCyclicSource vertices) :
    ElectionRMTPhysicalCyclicGammaMatching vertices vertices source (electionRMTPhysicalCyclicRotation vertices source)
      (LabelIso.identity V) :=
  (electionRMTPhysicalCyclicGammaClosingPivotMatching vertices source).trans
    (electionRMTPhysicalCyclicGammaReflectionMatching vertices (electionRMTPhysicalCyclicClosingPivot vertices source))

/-- Every finite rotation power has a DERIVED actual Gamma matching,
retaining its complete private return maps and local pole parity. -/
noncomputable def electionRMTPhysicalCyclicGammaRotationPowerMatching {V : Type} (vertices : FiniteListing V)
    (n : Nat) (source : ElectionRMTPhysicalCyclicSource vertices) :
    ElectionRMTPhysicalCyclicGammaMatching vertices vertices source (electionRMTPhysicalCyclicRotationPower vertices n source)
      (LabelIso.identity V) := by
  induction n generalizing source with
  | zero => exact electionRMTPhysicalCyclicGammaIdentityMatching vertices source
  | succ n ih =>
    exact (electionRMTPhysicalCyclicGammaRotationMatching vertices source).trans
      (ih (electionRMTPhysicalCyclicRotation vertices source))

/-- The ACTUAL finite dihedral phase has a derived all-cell matching at
EVERY genuine degree, including the complete closing Gamma and all pole parities. -/
noncomputable def electionRMTPhysicalCyclicGammaSignedPhaseMatching {V : Type} (vertices : FiniteListing V)
    {degree : Nat} (phase : Fin degree×Bool) (source : ElectionRMTPhysicalCyclicDegreeSource vertices degree) :
    ElectionRMTPhysicalCyclicGammaMatching vertices vertices source.val
      (electionRMTPhysicalDihedralPhaseAction vertices phase source).val (LabelIso.identity V) := by
  rcases phase with ⟨power,exchange⟩
  cases exchange with
  | false => exact electionRMTPhysicalCyclicGammaRotationPowerMatching vertices power.val source.val
  | true =>
    exact (electionRMTPhysicalCyclicGammaReflectionMatching vertices source.val).trans
      (electionRMTPhysicalCyclicGammaRotationPowerMatching vertices power.val (electionRMTPhysicalCyclicReflection vertices source.val))

/-- Match the literal compensated return (external permutation followed
by the inverse signed phase) using ONLY the actual raw physical actions. -/
noncomputable def electionRMTPhysicalCyclicGammaCompensatedReturnMatching {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (source : ElectionRMTPhysicalCyclicDegreeSource vertices degree) :
    ElectionRMTPhysicalCyclicGammaMatching vertices vertices source.val
      (electionRMTPhysicalDihedralPhaseAction vertices (electionRMTPhysicalDihedralPhaseInverse phase)
        (electionRMTPhysicalDegreeExternalAction vertices vertices permutation source)).val permutation :=
  (electionRMTPhysicalCyclicGammaExternalMatching vertices vertices permutation source.val).trans
    (electionRMTPhysicalCyclicGammaSignedPhaseMatching vertices (electionRMTPhysicalDihedralPhaseInverse phase)
      (electionRMTPhysicalDegreeExternalAction vertices vertices permutation source))

/-- Bring an actual physical matching into the two normalized pole frames.
The coordinate law is DERIVED from its physical one, with no graph assumption. -/
noncomputable def electionRMTPhysicalCyclicGammaMatchingNormalized {V W : Type}
    (vertices : FiniteListing V) (targetVertices : FiniteListing W)
    (source : ElectionRMTPhysicalCyclicSource vertices) (target : ElectionRMTPhysicalCyclicSource targetVertices)
    (whole : LabelIso V W) (matching : ElectionRMTPhysicalCyclicGammaMatching vertices targetVertices source target whole) :
    ElectionRMTCyclicGammaPhysicalMatching (electionRMTCyclicGammaSourceFrame source.snd.val)
      (electionRMTCyclicGammaSourceFrame target.snd.val)
      ((electionPhysicalReferenceLabels source.fst.val.fst source.fst.val.snd source.fst.property).symm.trans
        (whole.trans (electionPhysicalReferenceLabels target.fst.val.fst target.fst.val.snd target.fst.property))) where
  slots := matching.slots
  exchange := matching.exchange
  privateLabels := matching.privateLabels
  compatible i v := by
    let new := electionPhysicalReferenceLabels target.fst.val.fst target.fst.val.snd target.fst.property
    have coordinates := congrArg new.forward (matching.compatible i v)
    change _=new.forward (new.backward _) at coordinates
    rw [new.right_inverse] at coordinates
    exact coordinates

/-- ENTIRE physical WHOLE graph equality IFF covariance of EVERY actual
Gamma graph, for a proved physical matching. Both independent populations and
ALL directed poles/flags are retained; the COMPLETE closing cell is included. -/
theorem election_rmt_actual_matching_ENTIRE_physical_WHOLE_graph_IFF_ALL_Gamma {V W : Type}
    (vertices : FiniteListing V) (targetVertices : FiniteListing W)
    (source : ElectionRMTPhysicalCyclicSource vertices) (target : ElectionRMTPhysicalCyclicSource targetVertices)
    (whole : LabelIso V W) (matching : ElectionRMTPhysicalCyclicGammaMatching vertices targetVertices source target whole) :
    transportedRelation whole (electionRMTPhysicalCyclicSourceGraph vertices source)=electionRMTPhysicalCyclicSourceGraph targetVertices target ↔
      ∀ i,transportedRelation (electionSPPhysicalPoleActionLabels (matching.exchange i) (matching.privateLabels i))
        ((((electionRMTCompleteCyclicGammaGraphFamilyLabels
          (ordinaryTwoMarkListing vertices source.fst.val.fst source.fst.val.snd)).forward source.snd.val).snd i).val)=
        ((((electionRMTCompleteCyclicGammaGraphFamilyLabels
          (ordinaryTwoMarkListing targetVertices target.fst.val.fst target.fst.val.snd)).forward target.snd.val).snd
            (matching.slots.forward i)).val) := by
  let old := electionPhysicalReferenceLabels source.fst.val.fst source.fst.val.snd source.fst.property
  let new := electionPhysicalReferenceLabels target.fst.val.fst target.fst.val.snd target.fst.property
  let normalized := old.symm.trans (whole.trans new)
  let first := (electionRMTCompleteCyclicGammaGraphFamilyLabels
    (ordinaryTwoMarkListing vertices source.fst.val.fst source.fst.val.snd)).forward source.snd.val
  let last := (electionRMTCompleteCyclicGammaGraphFamilyLabels
    (ordinaryTwoMarkListing targetVertices target.fst.val.fst target.fst.val.snd)).forward target.snd.val
  have coordinate : transportedRelation whole (electionRMTPhysicalCyclicSourceGraph vertices source)=electionRMTPhysicalCyclicSourceGraph targetVertices target ↔
      transportedRelation normalized (electionRMTCyclicGammaGraphEvaluate first.fst first.snd)=
        electionRMTCyclicGammaGraphEvaluate last.fst last.snd := by
    simp only [electionRMTPhysicalCyclicSourceGraph,
      election_rmt_gamma_cells_ENTIRE_COMPLETE_SOURCE_IS_independent_WHOLE_Gamma_GRAPH]
    constructor
    · intro same
      funext a b
      have edge := congrFun (congrFun same (new.backward a)) (new.backward b)
      change electionRMTCyclicGammaGraphEvaluate first.fst first.snd
        (old.forward (whole.backward (new.backward a))) (old.forward (whole.backward (new.backward b)))=
        electionRMTCyclicGammaGraphEvaluate last.fst last.snd (new.forward (new.backward a)) (new.forward (new.backward b)) at edge
      rw [new.right_inverse,new.right_inverse] at edge
      exact edge
    · intro same
      funext a b
      have edge := congrFun (congrFun same (new.forward a)) (new.forward b)
      change electionRMTCyclicGammaGraphEvaluate first.fst first.snd
        (old.forward (whole.backward (new.backward (new.forward a))))
        (old.forward (whole.backward (new.backward (new.forward b))))=
        electionRMTCyclicGammaGraphEvaluate last.fst last.snd (new.forward a) (new.forward b) at edge
      rw [new.left_inverse,new.left_inverse] at edge
      exact edge
  exact coordinate.trans
    (election_rmt_actual_matching_ENTIRE_WHOLE_graph_IFF_ALL_Gamma first.fst last.fst normalized
      (electionRMTPhysicalCyclicGammaMatchingNormalized vertices targetVertices source target whole matching) first.snd last.snd)

/-- Any actual compensated fixed source has its exact compensated return.
This uses the proved finite signed inverse, not a decoder or graph equality. -/
theorem election_rmt_actual_matching_ENTIRE_fixed_SOURCE_compensated_RETURN {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (source : ElectionRMTCompensatedFixedRSource vertices permutation degree phase) :
    electionRMTPhysicalDihedralPhaseAction vertices (electionRMTPhysicalDihedralPhaseInverse phase)
      (electionRMTPhysicalDegreeExternalAction vertices vertices permutation source.val)=source.val := by
  rw [source.property]
  exact election_rmt_phase_ENTIRE_FINITE_dihedral_LEFT_inverse vertices phase source.val

/-- Actual signed fixed sources induce a SELF matching of the ORIGINAL
physical frame, with the genuine private return permutations and pole parity.
Compatibility is proved for EVERY vertex; none is assumed from the grammar. -/
noncomputable def electionRMTPhysicalCyclicGammaFixedSourceReturnMatching {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (source : ElectionRMTCompensatedFixedRSource vertices permutation degree phase) :
    ElectionRMTPhysicalCyclicGammaMatching vertices vertices source.val.val source.val.val permutation := by
  have matching := electionRMTPhysicalCyclicGammaCompensatedReturnMatching vertices permutation phase source.val
  have same := congrArg Subtype.val (election_rmt_actual_matching_ENTIRE_fixed_SOURCE_compensated_RETURN vertices permutation phase source)
  exact same ▸ matching

/-- EVERY actual signed fixed source satisfies EVERY Gamma covariance
under its DERIVED self matching, including the FULL closing Gamma. -/
theorem election_rmt_actual_matching_ENTIRE_fixed_SOURCE_ALL_actual_Gamma_covariance {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (source : ElectionRMTCompensatedFixedRSource vertices permutation degree phase) :
    let matching := electionRMTPhysicalCyclicGammaFixedSourceReturnMatching vertices permutation phase source
    let family := ((electionRMTCompleteCyclicGammaGraphFamilyLabels
      (ordinaryTwoMarkListing vertices source.val.val.fst.val.fst source.val.val.fst.val.snd)).forward source.val.val.snd.val).snd
    ∀ i,transportedRelation (electionSPPhysicalPoleActionLabels (matching.exchange i) (matching.privateLabels i))
      (family i).val=(family (matching.slots.forward i)).val := by
  exact (election_rmt_actual_matching_ENTIRE_physical_WHOLE_graph_IFF_ALL_Gamma vertices vertices source.val.val source.val.val permutation
    (electionRMTPhysicalCyclicGammaFixedSourceReturnMatching vertices permutation phase source)).mp
      ((election_rmt_signed_graph_word_ENTIRE_compensated_SOURCE_IFF_WHOLE_graph_and_literal_WORD vertices permutation phase source.val).mp source.property).1

/-- The two physical pole images uniquely determine each target slot.
There is no auxiliary choice of slot permutation hidden in a matching. -/
theorem election_rmt_actual_matching_ENTIRE_slots_ARE_UNIQUE {U W : Type}
    {source : ElectionRMTCyclicGammaFrame U} {target : ElectionRMTCyclicGammaFrame W}
    {whole : LabelIso (Sum (Fin 2) U) (Sum (Fin 2) W)}
    (first second : ElectionRMTCyclicGammaPhysicalMatching source target whole) : first.slots=second.slots := by
  apply label_iso_ext
  intro i
  let a : Sum (Fin 2) (ElectionRMTCyclicGammaCell source i) := Sum.inl 0
  let b : Sum (Fin 2) (ElectionRMTCyclicGammaCell source i) := Sum.inl 1
  let localMap := electionSPPhysicalPoleActionLabels (first.exchange i) (first.privateLabels i)
  have different : electionRMTCyclicGammaEmbedding target (first.slots.forward i) (localMap.forward a)≠
      electionRMTCyclicGammaEmbedding target (first.slots.forward i) (localMap.forward b) := by
    intro same
    have bad := label_iso_injective localMap (election_rmt_gamma_cells_ENTIRE_EVERY_slot_embedding_injective target _ _ _ same)
    have poles : (0 : Fin 2)=1 := Sum.inl.inj bad
    have values := congrArg Fin.val poles
    omega
  exact election_rmt_gamma_cells_ENTIRE_actual_directed_edge_HAS_UNIQUE_slot target _ _ _ _ _ _ different
    ((first.compatible i a).symm.trans (second.compatible i a))
    ((first.compatible i b).symm.trans (second.compatible i b))

/-- A full local pole/private map uniquely determines its pole exchange
and private bijection. Directed endpoint parity cannot be silently discarded. -/
theorem election_rmt_actual_matching_ENTIRE_local_action_IS_UNIQUE {U W : Type}
    (first second : Bool) (left right : LabelIso U W)
    (same : electionSPPhysicalPoleActionLabels first left=electionSPPhysicalPoleActionLabels second right) :
    first=second ∧ left=right := by
  have parity : first=second := by
    have poles := congrArg (fun labels : LabelIso (Sum (Fin 2) U) (Sum (Fin 2) W) => labels.forward (Sum.inl 0)) same
    cases first <;> cases second
    · rfl
    · have bad : (0 : Fin 2)=1 := Sum.inl.inj poles
      have values := congrArg Fin.val bad
      omega
    · have bad : (1 : Fin 2)=0 := Sum.inl.inj poles
      have values := congrArg Fin.val bad
      omega
    · rfl
  refine ⟨parity,?_⟩
  apply label_iso_ext
  intro v
  have privateCoordinate := congrArg (fun labels : LabelIso (Sum (Fin 2) U) (Sum (Fin 2) W) => labels.forward (Sum.inr v)) same
  cases first <;> cases second <;> exact Sum.inr.inj privateCoordinate

/-- Physical coordinate matching is UNIQUE, including ALL local private
return maps and pole parities. Its presence contributes no extra multiplicity. -/
theorem election_rmt_actual_matching_ENTIRE_matcher_IS_UNIQUE {U W : Type}
    {source : ElectionRMTCyclicGammaFrame U} {target : ElectionRMTCyclicGammaFrame W}
    {whole : LabelIso (Sum (Fin 2) U) (Sum (Fin 2) W)}
    (first second : ElectionRMTCyclicGammaPhysicalMatching source target whole) : first=second := by
  have slotsEqual := election_rmt_actual_matching_ENTIRE_slots_ARE_UNIQUE first second
  rcases first with ⟨slots,exchange,privateLabels,compatible⟩
  rcases second with ⟨otherSlots,otherExchange,otherPrivate,otherCompatible⟩
  change slots=otherSlots at slotsEqual
  cases slotsEqual
  have localEqual : ∀ i,electionSPPhysicalPoleActionLabels (exchange i) (privateLabels i)=
      electionSPPhysicalPoleActionLabels (otherExchange i) (otherPrivate i) := by
    intro i
    apply label_iso_ext
    intro v
    exact election_rmt_gamma_cells_ENTIRE_EVERY_slot_embedding_injective target _ _ _
      ((compatible i v).symm.trans (otherCompatible i v))
  have exchangeEqual : exchange=otherExchange := funext (fun i =>
    (election_rmt_actual_matching_ENTIRE_local_action_IS_UNIQUE _ _ _ _ (localEqual i)).1)
  have privateEqual : privateLabels=otherPrivate := funext (fun i =>
    (election_rmt_actual_matching_ENTIRE_local_action_IS_UNIQUE _ _ _ _ (localEqual i)).2)
  cases exchangeEqual
  cases privateEqual
  rfl

/-- Uniqueness also holds on the actual ORIGINAL physical vertex stock. -/
theorem election_rmt_actual_matching_ENTIRE_physical_matcher_IS_UNIQUE {V W : Type}
    (vertices : FiniteListing V) (targetVertices : FiniteListing W)
    (source : ElectionRMTPhysicalCyclicSource vertices) (target : ElectionRMTPhysicalCyclicSource targetVertices)
    (whole : LabelIso V W)
    (first second : ElectionRMTPhysicalCyclicGammaMatching vertices targetVertices source target whole) : first=second := by
  have equal := election_rmt_actual_matching_ENTIRE_matcher_IS_UNIQUE
    (electionRMTPhysicalCyclicGammaMatchingNormalized vertices targetVertices source target whole first)
    (electionRMTPhysicalCyclicGammaMatchingNormalized vertices targetVertices source target whole second)
  rcases first with ⟨slots,exchange,privateLabels,compatible⟩
  rcases second with ⟨otherSlots,otherExchange,otherPrivate,otherCompatible⟩
  have slotsEqual : slots=otherSlots := congrArg ElectionRMTCyclicGammaPhysicalMatching.slots equal
  cases slotsEqual
  have exchangeEqual : exchange=otherExchange := congrArg ElectionRMTCyclicGammaPhysicalMatching.exchange equal
  cases exchangeEqual
  have privateEqual : privateLabels=otherPrivate := by
    have mapped := congrArg (fun m => (⟨m.slots,m.privateLabels⟩ :
      Sigma (fun slots : LabelIso (ElectionRMTCyclicGammaSlot (electionRMTCyclicGammaSourceFrame source.snd.val))
        (ElectionRMTCyclicGammaSlot (electionRMTCyclicGammaSourceFrame target.snd.val)) =>
          (i : ElectionRMTCyclicGammaSlot (electionRMTCyclicGammaSourceFrame source.snd.val))→
            LabelIso (ElectionRMTCyclicGammaCell (electionRMTCyclicGammaSourceFrame source.snd.val) i)
              (ElectionRMTCyclicGammaCell (electionRMTCyclicGammaSourceFrame target.snd.val) (slots.forward i))))) equal
    exact eq_of_heq (Sigma.mk.inj mapped).2
  cases privateEqual
  rfl

/-- FULL original finite code under an actual local physical map. Pole
exchange uses the literal executable swap; private relabeling adds no change. -/
theorem election_rmt_actual_matching_ENTIRE_local_GRAPH_transport_FULL_native {U W : Type}
    (exchange : Bool) (labels : LabelIso U W) (edges : Sum (Fin 2) U→Sum (Fin 2) U→Prop) :
    electionOriginalBlockFiniteCode (transportedRelation (electionSPPhysicalPoleActionLabels exchange labels) edges) (Sum.inl 0) (Sum.inl 1)=
      if exchange then electionOriginalExecutablePoleSwap (electionOriginalBlockFiniteCode edges (Sum.inl 0) (Sum.inl 1))
      else electionOriginalBlockFiniteCode edges (Sum.inl 0) (Sum.inl 1) := by
  cases exchange with
  | false => exact (election_mso_type_ENTIRE_actual_pole_code_relabel (electionSPPhysicalPoleActionLabels false labels) edges (Sum.inl 0) (Sum.inl 1)).symm
  | true =>
    exact (election_mso_type_ENTIRE_actual_pole_code_relabel (electionSPPhysicalPoleActionLabels true labels) edges (Sum.inl 1) (Sum.inl 0)).symm.trans
      (election_mso_native_poles_ENTIRE_original_swap_code edges (Sum.inl 0) (Sum.inl 1)).symm

/-- Every actual fixed signed SOURCE transports the FULL finite native
of EVERY Gamma along its genuine slot permutation and local pole parity.
This includes both real flags of the COMPLETE closing Gamma. -/
theorem election_rmt_actual_matching_ENTIRE_fixed_SOURCE_ALL_Gamma_FULL_native_covariance {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (source : ElectionRMTCompensatedFixedRSource vertices permutation degree phase) :
    let matching := electionRMTPhysicalCyclicGammaFixedSourceReturnMatching vertices permutation phase source
    let ordinary := ordinaryTwoMarkListing vertices source.val.val.fst.val.fst source.val.val.fst.val.snd
    let data := (electionRMTCompleteCyclicGammaGraphFamilyLabels ordinary).forward source.val.val.snd.val
    let native := electionRMTCyclicGammaFamilyFiniteNative ordinary data.fst data.snd
    ∀ i,(native (matching.slots.forward i)).val=
      if matching.exchange i then electionOriginalExecutablePoleSwap (native i).val else (native i).val := by
  dsimp only
  intro i
  let matching := electionRMTPhysicalCyclicGammaFixedSourceReturnMatching vertices permutation phase source
  let ordinary := ordinaryTwoMarkListing vertices source.val.val.fst.val.fst source.val.val.fst.val.snd
  let data := (electionRMTCompleteCyclicGammaGraphFamilyLabels ordinary).forward source.val.val.snd.val
  have covariance := election_rmt_actual_matching_ENTIRE_fixed_SOURCE_ALL_actual_Gamma_covariance vertices permutation phase source i
  change electionOriginalBlockFiniteCode (data.snd (matching.slots.forward i)).val (Sum.inl 0) (Sum.inl 1)=
    if matching.exchange i then electionOriginalExecutablePoleSwap (electionOriginalBlockFiniteCode (data.snd i).val (Sum.inl 0) (Sum.inl 1))
    else electionOriginalBlockFiniteCode (data.snd i).val (Sum.inl 0) (Sum.inl 1)
  exact (congrArg (fun edges => electionOriginalBlockFiniteCode edges (Sum.inl 0) (Sum.inl 1)) covariance.symm).trans
    (election_rmt_actual_matching_ENTIRE_local_GRAPH_transport_FULL_native (matching.exchange i) (matching.privateLabels i) (data.snd i).val)

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Independent physical frame, BEFORE any Gamma graph or raw child.
Its original pole pair determines the exact surviving private stock. -/
abbrev ElectionRMTIndependentPhysicalGammaFrame (V : Type) :=
  Sigma (fun pair : {pair : V×V // pair.fst≠pair.snd} =>
    ElectionRMTCyclicGammaFrame (OrdinaryTwoMark pair.val.fst pair.val.snd))

def electionRMTIndependentPhysicalGammaSourceFrame {V : Type} (vertices : FiniteListing V)
    (source : ElectionRMTPhysicalCyclicSource vertices) : ElectionRMTIndependentPhysicalGammaFrame V :=
  ⟨source.fst,electionRMTCyclicGammaSourceFrame source.snd.val⟩

/-- Original WHOLE acceptance is the only graph-family gate. No Gamma
child or prefix receives an extra acceptance condition. -/
abbrev ElectionRMTIndependentPhysicalGammaAcceptedFamily {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) :=
  {factors : ElectionRMTCyclicGammaGraphFamily frame.snd //
    ElectionOriginalProperBlockCondition (electionRMTCyclicGammaGraphEvaluate frame.snd factors)}

/-- BOTH complete physical SOURCE/independent physical frame and ALL
actual Gamma GRAPH-family maps, retaining the original final gate. -/
noncomputable def electionRMTIndependentPhysicalGammaSourceLabels {V : Type} (vertices : FiniteListing V) :
    LabelIso (ElectionRMTPhysicalCyclicSource vertices)
      (Sigma (fun frame : ElectionRMTIndependentPhysicalGammaFrame V => ElectionRMTIndependentPhysicalGammaAcceptedFamily frame)) where
  forward source :=
    let data := (electionRMTCompleteAcceptedCyclicGammaGraphLabels
      (ordinaryTwoMarkListing vertices source.fst.val.fst source.fst.val.snd)).forward source.snd
    ⟨⟨source.fst,data.fst⟩,data.snd⟩
  backward data := ⟨data.fst.fst,(electionRMTCompleteAcceptedCyclicGammaGraphLabels
    (ordinaryTwoMarkListing vertices data.fst.fst.val.fst data.fst.fst.val.snd)).backward ⟨data.fst.snd,data.snd⟩⟩
  left_inverse source := by
    exact congrArg (fun child => (⟨source.fst,child⟩ : ElectionRMTPhysicalCyclicSource vertices))
      ((electionRMTCompleteAcceptedCyclicGammaGraphLabels
        (ordinaryTwoMarkListing vertices source.fst.val.fst source.fst.val.snd)).left_inverse source.snd)
  right_inverse data := by
    rcases data with ⟨⟨pair,frame⟩,factors⟩
    exact congrArg (fun data => (⟨⟨pair,data.fst⟩,data.snd⟩ :
      Sigma (fun frame : ElectionRMTIndependentPhysicalGammaFrame V => ElectionRMTIndependentPhysicalGammaAcceptedFamily frame)))
      ((electionRMTCompleteAcceptedCyclicGammaGraphLabels
        (ordinaryTwoMarkListing vertices pair.val.fst pair.val.snd)).right_inverse ⟨frame,factors⟩)

noncomputable def electionRMTIndependentPhysicalGammaBoundaryWord {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) : List V :=
  (Sum.inl 0::((electionSPSeriesAllocationJointWord frame.snd.snd.val).map (fun v => Sum.inr v.val)++[Sum.inl 1])).map
    (electionPhysicalReferenceLabels frame.fst.val.fst frame.fst.val.snd frame.fst.property).backward

theorem election_rmt_signed_frame_ENTIRE_SOURCE_boundary_WORD_IS_independent {V : Type}
    (vertices : FiniteListing V) (source : ElectionRMTPhysicalCyclicSource vertices) :
    electionRMTPhysicalCyclicBoundaryWord vertices source=
      electionRMTIndependentPhysicalGammaBoundaryWord (electionRMTIndependentPhysicalGammaSourceFrame vertices source) := rfl

noncomputable def electionRMTIndependentPhysicalGammaReflection {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) : ElectionRMTIndependentPhysicalGammaFrame V :=
  ⟨⟨(frame.fst.val.snd,frame.fst.val.fst),Ne.symm frame.fst.property⟩,
    electionRMTCyclicGammaFrameAction true
      (electionRMTCyclicPhysicalReflectionPrivateLabels frame.fst.val.fst frame.fst.val.snd) frame.snd⟩

noncomputable def electionRMTIndependentPhysicalGammaExternal {V W : Type}
    (labels : LabelIso V W) (frame : ElectionRMTIndependentPhysicalGammaFrame V) : ElectionRMTIndependentPhysicalGammaFrame W :=
  ⟨⟨(labels.forward frame.fst.val.fst,labels.forward frame.fst.val.snd),
      fun same => frame.fst.property (label_iso_injective labels same)⟩,
    electionRMTCyclicGammaFrameAction false
      (electionRMTCyclicPhysicalSurvivorLabels labels frame.fst.val.fst frame.fst.val.snd) frame.snd⟩

/-- New physical poles are computed directly from the graphless pivot
and the original reference coordinates. No Gamma payload is supplied. -/
noncomputable def electionRMTIndependentPhysicalGammaPivotPair {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) : {pair : V×V // pair.fst≠pair.snd} :=
  let old := (electionPhysicalReferenceLabels frame.fst.val.fst frame.fst.val.snd frame.fst.property).symm
  let step := electionRMTCyclicGammaPivotWholeLabels frame.snd
  ⟨(old.forward (step.backward (Sum.inl 0)),old.forward (step.backward (Sum.inl 1))),by
    intro same
    have bad := label_iso_backward_injective step (label_iso_injective old same)
    cases bad⟩

noncomputable def electionRMTIndependentPhysicalGammaPivotFullLabels {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) :
    LabelIso (Sum (Fin 2) (OrdinaryTwoMark frame.fst.val.fst frame.fst.val.snd))
      (Sum (Fin 2) (OrdinaryTwoMark (electionRMTIndependentPhysicalGammaPivotPair frame).val.fst
        (electionRMTIndependentPhysicalGammaPivotPair frame).val.snd)) :=
  (electionRMTCyclicGammaPivotWholeLabels frame.snd).symm.trans
    ((electionPhysicalReferenceLabels frame.fst.val.fst frame.fst.val.snd frame.fst.property).symm.trans
      (electionPhysicalReferenceLabels (electionRMTIndependentPhysicalGammaPivotPair frame).val.fst
        (electionRMTIndependentPhysicalGammaPivotPair frame).val.snd (electionRMTIndependentPhysicalGammaPivotPair frame).property))

theorem election_rmt_signed_frame_ENTIRE_pivot_full_map_FIXES_both_pins {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) :
    (electionRMTIndependentPhysicalGammaPivotFullLabels frame).forward (Sum.inl 0)=Sum.inl 0 ∧
    (electionRMTIndependentPhysicalGammaPivotFullLabels frame).forward (Sum.inl 1)=Sum.inl 1 :=
  election_physical_child_ENTIRE_reference_physical_pins (electionRMTIndependentPhysicalGammaPivotPair frame).val.fst
    (electionRMTIndependentPhysicalGammaPivotPair frame).val.snd (electionRMTIndependentPhysicalGammaPivotPair frame).property

noncomputable def electionRMTIndependentPhysicalGammaPivotPrivateLabels {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) :
    LabelIso (OrdinaryTwoMark frame.fst.val.fst frame.fst.val.snd)
      (OrdinaryTwoMark (electionRMTIndependentPhysicalGammaPivotPair frame).val.fst
        (electionRMTIndependentPhysicalGammaPivotPair frame).val.snd) :=
  electionRMTCyclicPinnedPrivateLabels (electionRMTIndependentPhysicalGammaPivotFullLabels frame)
    (election_rmt_signed_frame_ENTIRE_pivot_full_map_FIXES_both_pins frame).1
    (election_rmt_signed_frame_ENTIRE_pivot_full_map_FIXES_both_pins frame).2

noncomputable def electionRMTIndependentPhysicalGammaPivot {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) : ElectionRMTIndependentPhysicalGammaFrame V :=
  ⟨electionRMTIndependentPhysicalGammaPivotPair frame,
    electionRMTCyclicGammaFrameAction false (electionRMTIndependentPhysicalGammaPivotPrivateLabels frame)
      (electionRMTCyclicGammaPivotFrame frame.snd)⟩

noncomputable def electionRMTIndependentPhysicalGammaRotation {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) : ElectionRMTIndependentPhysicalGammaFrame V :=
  electionRMTIndependentPhysicalGammaReflection (electionRMTIndependentPhysicalGammaPivot frame)

noncomputable def electionRMTIndependentPhysicalGammaRotationPower {V : Type}
    (n : Nat) (frame : ElectionRMTIndependentPhysicalGammaFrame V) : ElectionRMTIndependentPhysicalGammaFrame V :=
  electionRMTCyclicIterate electionRMTIndependentPhysicalGammaRotation n frame

noncomputable def electionRMTIndependentPhysicalGammaSignedPhase {V : Type} {degree : Nat}
    (phase : Fin degree×Bool) (frame : ElectionRMTIndependentPhysicalGammaFrame V) : ElectionRMTIndependentPhysicalGammaFrame V :=
  electionRMTIndependentPhysicalGammaRotationPower phase.fst.val
    (if phase.snd then electionRMTIndependentPhysicalGammaReflection frame else frame)

noncomputable def electionRMTIndependentPhysicalGammaCompensated {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) : ElectionRMTIndependentPhysicalGammaFrame V :=
  electionRMTIndependentPhysicalGammaSignedPhase (electionRMTPhysicalDihedralPhaseInverse phase)
    (electionRMTIndependentPhysicalGammaExternal permutation frame)

/-- The actual raw physical reflection uses precisely the independent
frame action, BEFORE any Gamma graph or native acceptance is inspected. -/
theorem election_rmt_signed_frame_ENTIRE_SOURCE_reflection_IS_independent {V : Type}
    (vertices : FiniteListing V) (source : ElectionRMTPhysicalCyclicSource vertices) :
    electionRMTIndependentPhysicalGammaSourceFrame vertices (electionRMTPhysicalCyclicReflection vertices source)=
      electionRMTIndependentPhysicalGammaReflection (electionRMTIndependentPhysicalGammaSourceFrame vertices source) := by
  rcases source with ⟨pair,⟨⟨selected,allocation,⟨⟨children,outside⟩,positive⟩⟩,accepted⟩⟩
  rfl

theorem election_rmt_signed_frame_ENTIRE_SOURCE_external_IS_independent {V W : Type}
    (vertices : FiniteListing V) (target : FiniteListing W) (labels : LabelIso V W)
    (source : ElectionRMTPhysicalCyclicSource vertices) :
    electionRMTIndependentPhysicalGammaSourceFrame target (electionRMTPhysicalCyclicExternalAction vertices target labels source)=
      electionRMTIndependentPhysicalGammaExternal labels (electionRMTIndependentPhysicalGammaSourceFrame vertices source) := by
  rcases source with ⟨pair,⟨⟨selected,allocation,⟨⟨children,outside⟩,positive⟩⟩,accepted⟩⟩
  rfl

theorem election_rmt_signed_frame_ENTIRE_SOURCE_pivot_IS_independent {V : Type}
    (vertices : FiniteListing V) (source : ElectionRMTPhysicalCyclicSource vertices) :
    electionRMTIndependentPhysicalGammaSourceFrame vertices (electionRMTPhysicalCyclicClosingPivot vertices source)=
      electionRMTIndependentPhysicalGammaPivot (electionRMTIndependentPhysicalGammaSourceFrame vertices source) := by
  rcases source with ⟨pair,⟨⟨selected,allocation,⟨⟨children,outside⟩,positive⟩⟩,accepted⟩⟩
  cases allocation with
  | single => exact False.elim (by change 2≤1 at positive;omega)
  | extend node initial => rfl

theorem election_rmt_signed_frame_ENTIRE_SOURCE_rotation_IS_independent {V : Type}
    (vertices : FiniteListing V) (source : ElectionRMTPhysicalCyclicSource vertices) :
    electionRMTIndependentPhysicalGammaSourceFrame vertices (electionRMTPhysicalCyclicRotation vertices source)=
      electionRMTIndependentPhysicalGammaRotation (electionRMTIndependentPhysicalGammaSourceFrame vertices source) := by
  unfold electionRMTPhysicalCyclicRotation electionRMTIndependentPhysicalGammaRotation
  rw [election_rmt_signed_frame_ENTIRE_SOURCE_reflection_IS_independent,
    election_rmt_signed_frame_ENTIRE_SOURCE_pivot_IS_independent]

theorem election_rmt_signed_frame_ENTIRE_SOURCE_rotation_POWER_IS_independent {V : Type}
    (vertices : FiniteListing V) (n : Nat) (source : ElectionRMTPhysicalCyclicSource vertices) :
    electionRMTIndependentPhysicalGammaSourceFrame vertices (electionRMTPhysicalCyclicRotationPower vertices n source)=
      electionRMTIndependentPhysicalGammaRotationPower n (electionRMTIndependentPhysicalGammaSourceFrame vertices source) := by
  induction n generalizing source with
  | zero => rfl
  | succ n ih =>
    change electionRMTIndependentPhysicalGammaSourceFrame vertices
      (electionRMTPhysicalCyclicRotationPower vertices n (electionRMTPhysicalCyclicRotation vertices source))=_
    rw [ih,election_rmt_signed_frame_ENTIRE_SOURCE_rotation_IS_independent]
    rfl

theorem election_rmt_signed_frame_ENTIRE_SOURCE_signed_PHASE_IS_independent {V : Type}
    (vertices : FiniteListing V) {degree : Nat} (phase : Fin degree×Bool)
    (source : ElectionRMTPhysicalCyclicDegreeSource vertices degree) :
    electionRMTIndependentPhysicalGammaSourceFrame vertices (electionRMTPhysicalDihedralPhaseAction vertices phase source).val=
      electionRMTIndependentPhysicalGammaSignedPhase phase (electionRMTIndependentPhysicalGammaSourceFrame vertices source.val) := by
  rcases phase with ⟨power,exchange⟩
  cases exchange with
  | false => exact election_rmt_signed_frame_ENTIRE_SOURCE_rotation_POWER_IS_independent vertices power.val source.val
  | true =>
    exact (election_rmt_signed_frame_ENTIRE_SOURCE_rotation_POWER_IS_independent vertices power.val
      (electionRMTPhysicalCyclicReflection vertices source.val)).trans
      (congrArg (electionRMTIndependentPhysicalGammaRotationPower power.val)
        (election_rmt_signed_frame_ENTIRE_SOURCE_reflection_IS_independent vertices source.val))

/-- The complete compensated SOURCE return has exactly the independent
physical frame return. This holds for ALL sources, not only fixed ones. -/
theorem election_rmt_signed_frame_ENTIRE_SOURCE_compensated_RETURN_IS_independent {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (source : ElectionRMTPhysicalCyclicDegreeSource vertices degree) :
    electionRMTIndependentPhysicalGammaSourceFrame vertices
      (electionRMTPhysicalDihedralPhaseAction vertices (electionRMTPhysicalDihedralPhaseInverse phase)
        (electionRMTPhysicalDegreeExternalAction vertices vertices permutation source)).val=
      electionRMTIndependentPhysicalGammaCompensated permutation phase (electionRMTIndependentPhysicalGammaSourceFrame vertices source.val) := by
  rw [election_rmt_signed_frame_ENTIRE_SOURCE_signed_PHASE_IS_independent]
  exact congrArg (electionRMTIndependentPhysicalGammaSignedPhase (electionRMTPhysicalDihedralPhaseInverse phase))
    (election_rmt_signed_frame_ENTIRE_SOURCE_external_IS_independent vertices vertices permutation source.val)

/-- Canonical normalized coordinates of a WHOLE physical map between
independent frames; both pole pairs and survivor stocks are actual. -/
noncomputable def electionRMTIndependentPhysicalGammaWholeLabels {V W : Type}
    (source : ElectionRMTIndependentPhysicalGammaFrame V) (target : ElectionRMTIndependentPhysicalGammaFrame W)
    (whole : LabelIso V W) :
    LabelIso (Sum (Fin 2) (OrdinaryTwoMark source.fst.val.fst source.fst.val.snd))
      (Sum (Fin 2) (OrdinaryTwoMark target.fst.val.fst target.fst.val.snd)) :=
  (electionPhysicalReferenceLabels source.fst.val.fst source.fst.val.snd source.fst.property).symm.trans
    (whole.trans (electionPhysicalReferenceLabels target.fst.val.fst target.fst.val.snd target.fst.property))

abbrev ElectionRMTIndependentPhysicalGammaMatching {V W : Type}
    (source : ElectionRMTIndependentPhysicalGammaFrame V) (target : ElectionRMTIndependentPhysicalGammaFrame W)
    (whole : LabelIso V W) :=
  ElectionRMTCyclicGammaPhysicalMatching source.snd target.snd
    (electionRMTIndependentPhysicalGammaWholeLabels source target whole)

/-- Reframing uses proved coordinates only; no source or graph is chosen. -/
noncomputable def electionRMTIndependentPhysicalGammaMatchingFromNormalized {V W : Type}
    (source : ElectionRMTIndependentPhysicalGammaFrame V) (target : ElectionRMTIndependentPhysicalGammaFrame W)
    (whole : LabelIso V W)
    (normalized : LabelIso (Sum (Fin 2) (OrdinaryTwoMark source.fst.val.fst source.fst.val.snd))
      (Sum (Fin 2) (OrdinaryTwoMark target.fst.val.fst target.fst.val.snd)))
    (matching : ElectionRMTCyclicGammaPhysicalMatching source.snd target.snd normalized)
    (coordinates : ∀ v,(electionPhysicalReferenceLabels target.fst.val.fst target.fst.val.snd target.fst.property).backward
      (normalized.forward v)=whole.forward
        ((electionPhysicalReferenceLabels source.fst.val.fst source.fst.val.snd source.fst.property).backward v)) :
    ElectionRMTIndependentPhysicalGammaMatching source target whole := by
  have equal : normalized=electionRMTIndependentPhysicalGammaWholeLabels source target whole := by
    apply label_iso_ext
    intro v
    let new := electionPhysicalReferenceLabels target.fst.val.fst target.fst.val.snd target.fst.property
    exact (new.right_inverse (normalized.forward v)).symm.trans (congrArg new.forward (coordinates v))
  exact Eq.mp (congrArg (fun labels => ElectionRMTCyclicGammaPhysicalMatching source.snd target.snd labels) equal) matching

noncomputable def electionRMTIndependentPhysicalGammaExternalMatching {V W : Type}
    (whole : LabelIso V W) (frame : ElectionRMTIndependentPhysicalGammaFrame V) :
    ElectionRMTIndependentPhysicalGammaMatching frame (electionRMTIndependentPhysicalGammaExternal whole frame) whole :=
  electionRMTIndependentPhysicalGammaMatchingFromNormalized frame (electionRMTIndependentPhysicalGammaExternal whole frame) whole _
    (electionRMTCyclicGammaFrameActionMatching false
      (electionRMTCyclicPhysicalSurvivorLabels whole frame.fst.val.fst frame.fst.val.snd) frame.snd) (by
        intro v
        cases v with
        | inl pole => rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl <;> rfl
        | inr _ => rfl)

noncomputable def electionRMTIndependentPhysicalGammaReflectionMatching {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) :
    ElectionRMTIndependentPhysicalGammaMatching frame (electionRMTIndependentPhysicalGammaReflection frame) (LabelIso.identity V) :=
  electionRMTIndependentPhysicalGammaMatchingFromNormalized frame (electionRMTIndependentPhysicalGammaReflection frame) (LabelIso.identity V) _
    (electionRMTCyclicGammaFrameActionMatching true
      (electionRMTCyclicPhysicalReflectionPrivateLabels frame.fst.val.fst frame.fst.val.snd) frame.snd) (by
        intro v
        cases v with
        | inl pole => rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl <;> rfl
        | inr _ => rfl)

noncomputable def electionRMTIndependentPhysicalGammaPivotMatching {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) :
    ElectionRMTIndependentPhysicalGammaMatching frame (electionRMTIndependentPhysicalGammaPivot frame) (LabelIso.identity V) :=
  electionRMTIndependentPhysicalGammaMatchingFromNormalized frame (electionRMTIndependentPhysicalGammaPivot frame) (LabelIso.identity V) _
    ((electionRMTCyclicGammaPivotMatching frame.snd).trans
      (electionRMTCyclicGammaFrameActionMatching false (electionRMTIndependentPhysicalGammaPivotPrivateLabels frame)
        (electionRMTCyclicGammaPivotFrame frame.snd))) (by
          intro v
          change (electionPhysicalReferenceLabels (electionRMTIndependentPhysicalGammaPivotPair frame).val.fst
            (electionRMTIndependentPhysicalGammaPivotPair frame).val.snd
            (electionRMTIndependentPhysicalGammaPivotPair frame).property).backward
            ((electionSPPhysicalPoleActionLabels false (electionRMTIndependentPhysicalGammaPivotPrivateLabels frame)).forward
              ((electionRMTCyclicGammaPivotWholeLabels frame.snd).forward v))=_
          unfold electionRMTIndependentPhysicalGammaPivotPrivateLabels
          rw [election_rmt_cyclic_frame_ENTIRE_pinned_private_extension_ALL_forward_coordinates]
          let old := electionPhysicalReferenceLabels frame.fst.val.fst frame.fst.val.snd frame.fst.property
          let new := electionPhysicalReferenceLabels (electionRMTIndependentPhysicalGammaPivotPair frame).val.fst
            (electionRMTIndependentPhysicalGammaPivotPair frame).val.snd (electionRMTIndependentPhysicalGammaPivotPair frame).property
          let step := electionRMTCyclicGammaPivotWholeLabels frame.snd
          change new.backward (new.forward (old.backward (step.backward (step.forward v))))=old.backward v
          rw [step.left_inverse,new.left_inverse])

noncomputable def electionRMTIndependentPhysicalGammaMatchingCompose {V W Z : Type}
    {source : ElectionRMTIndependentPhysicalGammaFrame V} {middle : ElectionRMTIndependentPhysicalGammaFrame W}
    {target : ElectionRMTIndependentPhysicalGammaFrame Z} {whole : LabelIso V W} {next : LabelIso W Z}
    (first : ElectionRMTIndependentPhysicalGammaMatching source middle whole)
    (second : ElectionRMTIndependentPhysicalGammaMatching middle target next) :
    ElectionRMTIndependentPhysicalGammaMatching source target (whole.trans next) := by
  have equal : (electionRMTIndependentPhysicalGammaWholeLabels source middle whole).trans
      (electionRMTIndependentPhysicalGammaWholeLabels middle target next)=
      electionRMTIndependentPhysicalGammaWholeLabels source target (whole.trans next) := by
    apply label_iso_ext
    intro v
    let old := electionPhysicalReferenceLabels source.fst.val.fst source.fst.val.snd source.fst.property
    let mid := electionPhysicalReferenceLabels middle.fst.val.fst middle.fst.val.snd middle.fst.property
    let new := electionPhysicalReferenceLabels target.fst.val.fst target.fst.val.snd target.fst.property
    change new.forward (next.forward (mid.backward (mid.forward (whole.forward (old.backward v)))))=
      new.forward (next.forward (whole.forward (old.backward v)))
    rw [mid.left_inverse]
  exact Eq.mp (congrArg (fun labels => ElectionRMTCyclicGammaPhysicalMatching source.snd target.snd labels) equal) (first.trans second)

noncomputable def electionRMTIndependentPhysicalGammaIdentityMatching {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) :
    ElectionRMTIndependentPhysicalGammaMatching frame frame (LabelIso.identity V) :=
  electionRMTIndependentPhysicalGammaMatchingFromNormalized frame frame (LabelIso.identity V) (LabelIso.identity _) {
    slots := LabelIso.identity _
    exchange _ := false
    privateLabels _ := LabelIso.identity _
    compatible := by
      intro i v
      have same : (electionSPPhysicalPoleActionLabels false (LabelIso.identity (ElectionRMTCyclicGammaCell frame.snd i))).forward v=v := by cases v <;> rfl
      exact congrArg (electionRMTCyclicGammaEmbedding frame.snd i) same.symm } (fun _ => rfl)

noncomputable def electionRMTIndependentPhysicalGammaRotationMatching {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) :
    ElectionRMTIndependentPhysicalGammaMatching frame (electionRMTIndependentPhysicalGammaRotation frame) (LabelIso.identity V) :=
  electionRMTIndependentPhysicalGammaMatchingCompose (electionRMTIndependentPhysicalGammaPivotMatching frame)
    (electionRMTIndependentPhysicalGammaReflectionMatching (electionRMTIndependentPhysicalGammaPivot frame))

noncomputable def electionRMTIndependentPhysicalGammaRotationPowerMatching {V : Type}
    (n : Nat) (frame : ElectionRMTIndependentPhysicalGammaFrame V) :
    ElectionRMTIndependentPhysicalGammaMatching frame (electionRMTIndependentPhysicalGammaRotationPower n frame) (LabelIso.identity V) := by
  induction n generalizing frame with
  | zero => exact electionRMTIndependentPhysicalGammaIdentityMatching frame
  | succ n ih =>
    exact electionRMTIndependentPhysicalGammaMatchingCompose (electionRMTIndependentPhysicalGammaRotationMatching frame)
      (ih (electionRMTIndependentPhysicalGammaRotation frame))

/-- EVERY finite signed matching is now defined on independent physical
frames before ANY Gamma graph, code, acceptance or SOURCE is present. -/
noncomputable def electionRMTIndependentPhysicalGammaSignedPhaseMatching {V : Type} {degree : Nat}
    (phase : Fin degree×Bool) (frame : ElectionRMTIndependentPhysicalGammaFrame V) :
    ElectionRMTIndependentPhysicalGammaMatching frame (electionRMTIndependentPhysicalGammaSignedPhase phase frame) (LabelIso.identity V) := by
  rcases phase with ⟨power,exchange⟩
  cases exchange with
  | false => exact electionRMTIndependentPhysicalGammaRotationPowerMatching power.val frame
  | true =>
    exact electionRMTIndependentPhysicalGammaMatchingCompose (electionRMTIndependentPhysicalGammaReflectionMatching frame)
      (electionRMTIndependentPhysicalGammaRotationPowerMatching power.val (electionRMTIndependentPhysicalGammaReflection frame))

noncomputable def electionRMTIndependentPhysicalGammaCompensatedMatching {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) :
    ElectionRMTIndependentPhysicalGammaMatching frame (electionRMTIndependentPhysicalGammaCompensated permutation phase frame) permutation :=
  electionRMTIndependentPhysicalGammaMatchingCompose (electionRMTIndependentPhysicalGammaExternalMatching permutation frame)
    (electionRMTIndependentPhysicalGammaSignedPhaseMatching (electionRMTPhysicalDihedralPhaseInverse phase)
      (electionRMTIndependentPhysicalGammaExternal permutation frame))

noncomputable def electionRMTIndependentPhysicalGammaSelfMatching {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentPhysicalGammaFrame V)
    (fixed : electionRMTIndependentPhysicalGammaCompensated permutation phase frame=frame) :
    ElectionRMTIndependentPhysicalGammaMatching frame frame permutation :=
  Eq.mp (congrArg (fun target => ElectionRMTIndependentPhysicalGammaMatching frame target permutation) fixed)
    (electionRMTIndependentPhysicalGammaCompensatedMatching permutation phase frame)

/-- Independent WHOLE physical graph, with ALL Gamma cells, including
COMPLETE closing Gamma. Its original vertex stock is unchanged. -/
noncomputable def electionRMTIndependentPhysicalGammaGraph {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) (factors : ElectionRMTCyclicGammaGraphFamily frame.snd) : V→V→Prop :=
  transportedRelation (electionPhysicalReferenceLabels frame.fst.val.fst frame.fst.val.snd frame.fst.property).symm
    (electionRMTCyclicGammaGraphEvaluate frame.snd factors)

/-- Whole-graph fixedness IFF EVERY Gamma covariance on the independent
frame, for the actually derived compensated physical matching. -/
theorem election_rmt_signed_frame_ENTIRE_WHOLE_graph_fixed_IFF_ALL_Gamma_covariance {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentPhysicalGammaFrame V)
    (fixed : electionRMTIndependentPhysicalGammaCompensated permutation phase frame=frame)
    (factors : ElectionRMTCyclicGammaGraphFamily frame.snd) :
    let matching := electionRMTIndependentPhysicalGammaSelfMatching permutation phase frame fixed
    transportedRelation permutation (electionRMTIndependentPhysicalGammaGraph frame factors)=electionRMTIndependentPhysicalGammaGraph frame factors ↔
      ∀ i,transportedRelation (electionSPPhysicalPoleActionLabels (matching.exchange i) (matching.privateLabels i))
        (factors i).val=(factors (matching.slots.forward i)).val := by
  dsimp only
  let labels := electionPhysicalReferenceLabels frame.fst.val.fst frame.fst.val.snd frame.fst.property
  have coordinate : transportedRelation permutation (electionRMTIndependentPhysicalGammaGraph frame factors)=electionRMTIndependentPhysicalGammaGraph frame factors ↔
      transportedRelation (electionRMTIndependentPhysicalGammaWholeLabels frame frame permutation)
        (electionRMTCyclicGammaGraphEvaluate frame.snd factors)=electionRMTCyclicGammaGraphEvaluate frame.snd factors := by
    constructor
    · intro equal
      funext a b
      have edges := congrFun (congrFun equal (labels.backward a)) (labels.backward b)
      change electionRMTCyclicGammaGraphEvaluate frame.snd factors
        (labels.forward (permutation.backward (labels.backward a))) (labels.forward (permutation.backward (labels.backward b)))=
        electionRMTCyclicGammaGraphEvaluate frame.snd factors (labels.forward (labels.backward a)) (labels.forward (labels.backward b)) at edges
      rw [labels.right_inverse,labels.right_inverse] at edges
      exact edges
    · intro equal
      funext a b
      have edges := congrFun (congrFun equal (labels.forward a)) (labels.forward b)
      change electionRMTCyclicGammaGraphEvaluate frame.snd factors
        (labels.forward (permutation.backward (labels.backward (labels.forward a))))
        (labels.forward (permutation.backward (labels.backward (labels.forward b))))=
        electionRMTCyclicGammaGraphEvaluate frame.snd factors (labels.forward a) (labels.forward b) at edges
      rw [labels.left_inverse,labels.left_inverse] at edges
      exact edges
  exact coordinate.trans (election_rmt_actual_matching_ENTIRE_WHOLE_graph_IFF_ALL_Gamma frame.snd frame.snd _
    (electionRMTIndependentPhysicalGammaSelfMatching permutation phase frame fixed) factors factors)

/-- Equivariance on ALL actual Gamma graphs of an independently fixed
physical frame, using its uniquely derived compensated matching. -/
def ElectionRMTIndependentPhysicalGammaCovariance {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentPhysicalGammaFrame V)
    (fixed : electionRMTIndependentPhysicalGammaCompensated permutation phase frame=frame)
    (factors : ElectionRMTCyclicGammaGraphFamily frame.snd) : Prop :=
  let matching := electionRMTIndependentPhysicalGammaSelfMatching permutation phase frame fixed
  ∀ i,transportedRelation (electionSPPhysicalPoleActionLabels (matching.exchange i) (matching.privateLabels i))
    (factors i).val=(factors (matching.slots.forward i)).val

theorem election_rmt_signed_frame_ENTIRE_SOURCE_FORWARD_frame {V : Type}
    (vertices : FiniteListing V) (source : ElectionRMTPhysicalCyclicSource vertices) :
    ((electionRMTIndependentPhysicalGammaSourceLabels vertices).forward source).fst=
      electionRMTIndependentPhysicalGammaSourceFrame vertices source := rfl

theorem election_rmt_signed_frame_ENTIRE_SOURCE_BACKWARD_frame {V : Type}
    (vertices : FiniteListing V)
    (data : Sigma (fun frame : ElectionRMTIndependentPhysicalGammaFrame V => ElectionRMTIndependentPhysicalGammaAcceptedFamily frame)) :
    electionRMTIndependentPhysicalGammaSourceFrame vertices ((electionRMTIndependentPhysicalGammaSourceLabels vertices).backward data)=data.fst := by
  have equal := congrArg (fun data : Sigma (fun frame : ElectionRMTIndependentPhysicalGammaFrame V =>
    ElectionRMTIndependentPhysicalGammaAcceptedFamily frame) => data.fst)
      ((electionRMTIndependentPhysicalGammaSourceLabels vertices).right_inverse data)
  exact equal

theorem election_rmt_signed_frame_ENTIRE_SOURCE_WHOLE_graph_IS_independent {V : Type}
    (vertices : FiniteListing V) (source : ElectionRMTPhysicalCyclicSource vertices) :
    electionRMTPhysicalCyclicSourceGraph vertices source=
      electionRMTIndependentPhysicalGammaGraph
        ((electionRMTIndependentPhysicalGammaSourceLabels vertices).forward source).fst
        ((electionRMTIndependentPhysicalGammaSourceLabels vertices).forward source).snd.val := by
  exact congrArg (transportedRelation
    (electionPhysicalReferenceLabels source.fst.val.fst source.fst.val.snd source.fst.property).symm)
      (election_rmt_gamma_cells_ENTIRE_COMPLETE_SOURCE_IS_independent_WHOLE_Gamma_GRAPH
        (ordinaryTwoMarkListing vertices source.fst.val.fst source.fst.val.snd) source.snd.val)

/-- Actual signed fixedness implies independent frame fixedness, with
no graph/factor assumptions added to the frame population. -/
theorem election_rmt_signed_frame_ENTIRE_fixed_SOURCE_frame_returns {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (source : ElectionRMTPhysicalCyclicDegreeSource vertices degree)
    (fixed : electionRMTPhysicalDegreeExternalAction vertices vertices permutation source=
      electionRMTPhysicalDihedralPhaseAction vertices phase source) :
    electionRMTIndependentPhysicalGammaCompensated permutation phase
      (electionRMTIndependentPhysicalGammaSourceFrame vertices source.val)=
      electionRMTIndependentPhysicalGammaSourceFrame vertices source.val := by
  have returned := election_rmt_actual_matching_ENTIRE_fixed_SOURCE_compensated_RETURN vertices permutation phase ⟨source,fixed⟩
  exact (election_rmt_signed_frame_ENTIRE_SOURCE_compensated_RETURN_IS_independent vertices permutation phase source).symm.trans
    (congrArg (fun point : ElectionRMTPhysicalCyclicDegreeSource vertices degree =>
      electionRMTIndependentPhysicalGammaSourceFrame vertices point.val) returned)

/-- At an independently returning frame, ALL Gamma covariance is BOTH
necessary and sufficient for ENTIRE signed raw SOURCE fixedness. This is the
converse missing from factor-only covariance: the physical WHOLE graph and
actual frame recover every original raw/native payload. -/
theorem election_rmt_signed_frame_ENTIRE_SOURCE_fixed_IFF_independent_ALL_Gamma {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (source : ElectionRMTPhysicalCyclicDegreeSource vertices degree)
    (frameReturns : electionRMTIndependentPhysicalGammaCompensated permutation phase
      (electionRMTIndependentPhysicalGammaSourceFrame vertices source.val)=
      electionRMTIndependentPhysicalGammaSourceFrame vertices source.val) :
    electionRMTPhysicalDegreeExternalAction vertices vertices permutation source=electionRMTPhysicalDihedralPhaseAction vertices phase source ↔
      ElectionRMTIndependentPhysicalGammaCovariance permutation phase
        ((electionRMTIndependentPhysicalGammaSourceLabels vertices).forward source.val).fst frameReturns
        ((electionRMTIndependentPhysicalGammaSourceLabels vertices).forward source.val).snd.val := by
  have graphCriterion : transportedRelation permutation (electionRMTPhysicalCyclicSourceGraph vertices source.val)=
      electionRMTPhysicalCyclicSourceGraph vertices source.val ↔
      ElectionRMTIndependentPhysicalGammaCovariance permutation phase
        ((electionRMTIndependentPhysicalGammaSourceLabels vertices).forward source.val).fst frameReturns
        ((electionRMTIndependentPhysicalGammaSourceLabels vertices).forward source.val).snd.val := by
    rw [election_rmt_signed_frame_ENTIRE_SOURCE_WHOLE_graph_IS_independent]
    exact election_rmt_signed_frame_ENTIRE_WHOLE_graph_fixed_IFF_ALL_Gamma_covariance permutation phase _ frameReturns _
  constructor
  · intro fixed
    exact graphCriterion.mp
      ((election_rmt_signed_graph_word_ENTIRE_compensated_SOURCE_IFF_WHOLE_graph_and_literal_WORD vertices permutation phase source).mp fixed).1
  · intro covariance
    have graphs := graphCriterion.mpr covariance
    let returned := electionRMTPhysicalDihedralPhaseAction vertices (electionRMTPhysicalDihedralPhaseInverse phase)
      (electionRMTPhysicalDegreeExternalAction vertices vertices permutation source)
    have sameFrame : electionRMTIndependentPhysicalGammaSourceFrame vertices returned.val=
        electionRMTIndependentPhysicalGammaSourceFrame vertices source.val :=
      (election_rmt_signed_frame_ENTIRE_SOURCE_compensated_RETURN_IS_independent vertices permutation phase source).trans frameReturns
    have sameWord : electionRMTPhysicalCyclicBoundaryWord vertices returned.val=electionRMTPhysicalCyclicBoundaryWord vertices source.val := by
      rw [election_rmt_signed_frame_ENTIRE_SOURCE_boundary_WORD_IS_independent,
        election_rmt_signed_frame_ENTIRE_SOURCE_boundary_WORD_IS_independent,sameFrame]
    have sameGraph : electionRMTPhysicalCyclicSourceGraph vertices returned.val=electionRMTPhysicalCyclicSourceGraph vertices source.val :=
      (election_rmt_phase_ENTIRE_FINITE_dihedral_SAME_WHOLE_graph vertices (electionRMTPhysicalDihedralPhaseInverse phase)
        (electionRMTPhysicalDegreeExternalAction vertices vertices permutation source)).trans
        ((election_rmt_phase_ENTIRE_external_WHOLE_original_physical_graph vertices vertices permutation source.val).trans graphs)
    have returnedEqual : returned=source := by
      apply Subtype.ext
      apply election_rmt_cyclic_rotation_ENTIRE_physical_SOURCE_ext vertices
      · exact congrArg (fun frame : ElectionRMTIndependentPhysicalGammaFrame V => frame.fst) sameFrame
      · exact sameGraph
      · intro v
        rw [election_rmt_cyclic_rotation_ENTIRE_physical_SOURCE_actual_R_ALL_physical_WORD,
          election_rmt_cyclic_rotation_ENTIRE_physical_SOURCE_actual_R_ALL_physical_WORD,sameWord]
    exact (election_rmt_phase_ENTIRE_FINITE_dihedral_RIGHT_inverse vertices phase
      (electionRMTPhysicalDegreeExternalAction vertices vertices permutation source)).symm.trans
      (congrArg (electionRMTPhysicalDihedralPhaseAction vertices phase) returnedEqual)

/-- Exact signed SOURCE criterion: independent frame return AND all
Gamma GRAPH covariance. Frame return is derived on the forward direction;
it is neither a global hypothesis nor a desired grammar assumption. -/
theorem election_rmt_signed_frame_ENTIRE_SOURCE_fixed_IFF_frame_AND_ALL_Gamma {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (source : ElectionRMTPhysicalCyclicDegreeSource vertices degree) :
    electionRMTPhysicalDegreeExternalAction vertices vertices permutation source=electionRMTPhysicalDihedralPhaseAction vertices phase source ↔
      ∃ frameReturns : electionRMTIndependentPhysicalGammaCompensated permutation phase
        (electionRMTIndependentPhysicalGammaSourceFrame vertices source.val)=
        electionRMTIndependentPhysicalGammaSourceFrame vertices source.val,
        ElectionRMTIndependentPhysicalGammaCovariance permutation phase
          ((electionRMTIndependentPhysicalGammaSourceLabels vertices).forward source.val).fst frameReturns
          ((electionRMTIndependentPhysicalGammaSourceLabels vertices).forward source.val).snd.val := by
  constructor
  · intro fixed
    let frameReturns := election_rmt_signed_frame_ENTIRE_fixed_SOURCE_frame_returns vertices permutation phase source fixed
    exact ⟨frameReturns,(election_rmt_signed_frame_ENTIRE_SOURCE_fixed_IFF_independent_ALL_Gamma vertices permutation phase source frameReturns).mp fixed⟩
  · rintro ⟨frameReturns,covariance⟩
    exact (election_rmt_signed_frame_ENTIRE_SOURCE_fixed_IFF_independent_ALL_Gamma vertices permutation phase source frameReturns).mpr covariance

/-- Move an independent frame predicate through its accepted-family
Sigma. Only proof fields move; all actual graph coordinates are identities. -/
def electionRMTIndependentPhysicalGammaFramePredicateLabels {V : Type}
    (predicate : ElectionRMTIndependentPhysicalGammaFrame V→Prop) :
    LabelIso {data : Sigma (fun frame : ElectionRMTIndependentPhysicalGammaFrame V => ElectionRMTIndependentPhysicalGammaAcceptedFamily frame) // predicate data.fst}
      (Sigma (fun frame : {frame : ElectionRMTIndependentPhysicalGammaFrame V // predicate frame} =>
        ElectionRMTIndependentPhysicalGammaAcceptedFamily frame.val)) where
  forward data := ⟨⟨data.val.fst,data.property⟩,data.val.snd⟩
  backward data := ⟨⟨data.fst.val,data.snd⟩,data.fst.property⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

abbrev ElectionRMTIndependentPhysicalGammaDegreeFrame (V : Type) (degree : Nat) :=
  {frame : ElectionRMTIndependentPhysicalGammaFrame V // (electionRMTIndependentPhysicalGammaBoundaryWord frame).length=degree}

noncomputable def electionRMTIndependentPhysicalGammaDegreeSourceLabels {V : Type} (vertices : FiniteListing V) (degree : Nat) :
    LabelIso (ElectionRMTPhysicalCyclicDegreeSource vertices degree)
      (Sigma (fun frame : ElectionRMTIndependentPhysicalGammaDegreeFrame V degree => ElectionRMTIndependentPhysicalGammaAcceptedFamily frame.val)) :=
  (restrictedLabelIso (electionRMTIndependentPhysicalGammaSourceLabels vertices)
    (fun source => (electionRMTPhysicalCyclicBoundaryWord vertices source).length=degree)
    (fun data => (electionRMTIndependentPhysicalGammaBoundaryWord data.fst).length=degree) (fun _ => Iff.rfl)).trans
      (electionRMTIndependentPhysicalGammaFramePredicateLabels (fun frame => (electionRMTIndependentPhysicalGammaBoundaryWord frame).length=degree))

abbrev ElectionRMTIndependentSignedPhysicalGammaFrame {V : Type}
    (permutation : LabelIso V V) (degree : Nat) (phase : Fin degree×Bool) :=
  {frame : ElectionRMTIndependentPhysicalGammaFrame V //
    (electionRMTIndependentPhysicalGammaBoundaryWord frame).length=degree ∧
    electionRMTIndependentPhysicalGammaCompensated permutation phase frame=frame}

/-- Independent equivariant ALL-Gamma GRAPH sections on the actual fixed
frame. The original final WHOLE proper-block gate remains present. -/
abbrev ElectionRMTIndependentSignedPhysicalGammaSection {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase) :=
  {factors : ElectionRMTCyclicGammaGraphFamily frame.val.snd //
    ElectionOriginalProperBlockCondition (electionRMTCyclicGammaGraphEvaluate frame.val.snd factors) ∧
    ElectionRMTIndependentPhysicalGammaCovariance permutation phase frame.val frame.property.2 factors}

def ElectionRMTIndependentPhysicalGammaDegreeDataFixed {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (data : Sigma (fun frame : ElectionRMTIndependentPhysicalGammaDegreeFrame V degree => ElectionRMTIndependentPhysicalGammaAcceptedFamily frame.val)) : Prop :=
  ∃ frameReturns : electionRMTIndependentPhysicalGammaCompensated permutation phase data.fst.val=data.fst.val,
    ElectionRMTIndependentPhysicalGammaCovariance permutation phase data.fst.val frameReturns data.snd.val

/-- Regroup the actual fixed frame and equivariant family. The existence
of the equality proof creates no extra mathematical choices. -/
noncomputable def electionRMTIndependentSignedPhysicalGammaRegroupLabels {V : Type}
    (permutation : LabelIso V V) (degree : Nat) (phase : Fin degree×Bool) :
    LabelIso {data : Sigma (fun frame : ElectionRMTIndependentPhysicalGammaDegreeFrame V degree => ElectionRMTIndependentPhysicalGammaAcceptedFamily frame.val) //
        ElectionRMTIndependentPhysicalGammaDegreeDataFixed permutation phase data}
      (Sigma (fun frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase =>
        ElectionRMTIndependentSignedPhysicalGammaSection permutation phase frame)) where
  forward data :=
    ⟨⟨data.val.fst.val,⟨data.val.fst.property,Classical.choose data.property⟩⟩,
      ⟨data.val.snd.val,⟨data.val.snd.property,Classical.choose_spec data.property⟩⟩⟩
  backward data :=
    ⟨⟨⟨data.fst.val,data.fst.property.1⟩,⟨data.snd.val,data.snd.property.1⟩⟩,
      ⟨data.fst.property.2,data.snd.property.2⟩⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

/-- BOTH ENTIRE signed fixed SOURCE / independently fixed physical frame
and equivariant ALL-Gamma GRAPH-section inverses. Every stock, complete closing
Gamma, real pole flag and original WHOLE acceptance gate is retained. -/
noncomputable def electionRMTIndependentSignedPhysicalGammaSourceSectionLabels {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) (phase : Fin degree×Bool) :
    LabelIso (ElectionRMTCompensatedFixedRSource vertices permutation degree phase)
      (Sigma (fun frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase =>
        ElectionRMTIndependentSignedPhysicalGammaSection permutation phase frame)) :=
  (restrictedLabelIso (electionRMTIndependentPhysicalGammaDegreeSourceLabels vertices degree)
    (fun source => electionRMTPhysicalDegreeExternalAction vertices vertices permutation source=electionRMTPhysicalDihedralPhaseAction vertices phase source)
    (ElectionRMTIndependentPhysicalGammaDegreeDataFixed permutation phase)
    (election_rmt_signed_frame_ENTIRE_SOURCE_fixed_IFF_frame_AND_ALL_Gamma vertices permutation phase)).trans
      (electionRMTIndependentSignedPhysicalGammaRegroupLabels permutation degree phase)

noncomputable def electionRMTIndependentPhysicalGammaNativeWordResult {V : Type}
    (vertices : FiniteListing V) (frame : ElectionRMTIndependentPhysicalGammaFrame V)
    (factors : ElectionRMTCyclicGammaGraphFamily frame.snd) : Option ElectionOriginalBlockFiniteState :=
  electionRMTCyclicGammaNativeWordResult frame.snd
    (electionRMTCyclicGammaFamilyFiniteNative (ordinaryTwoMarkListing vertices frame.fst.val.fst frame.fst.val.snd) frame.snd factors)

theorem election_rmt_signed_frame_ENTIRE_SOURCE_FORWARD_FULL_native_word {V : Type}
    (vertices : FiniteListing V) (source : ElectionRMTPhysicalCyclicSource vertices) :
    let data := (electionRMTIndependentPhysicalGammaSourceLabels vertices).forward source
    electionRMTIndependentPhysicalGammaNativeWordResult vertices data.fst data.snd.val=
      some (electionRMTCompleteCyclicPortNative
        (ordinaryTwoMarkListing vertices source.fst.val.fst source.fst.val.snd) source.snd.val) := by
  dsimp only
  exact (election_rmt_gamma_cells_ENTIRE_ALL_Gamma_native_fold_IS_SOME_original_WHOLE_graph
    (ordinaryTwoMarkListing vertices source.fst.val.fst source.fst.val.snd) _ _).trans
    (congrArg some (election_rmt_gamma_cells_ENTIRE_COMPLETE_SOURCE_FULL_native_IS_independent_WHOLE_GRAPH
      (ordinaryTwoMarkListing vertices source.fst.val.fst source.fst.val.snd) source.snd.val).symm)

/-- The new BOTH signed stock maps preserve the literal COMPLETE native
word: all open states in order, then WHOLE closing Gamma ONCE. -/
theorem election_rmt_signed_frame_ENTIRE_fixed_SOURCE_FORWARD_FULL_native_word {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (source : ElectionRMTCompensatedFixedRSource vertices permutation degree phase) :
    let data := (electionRMTIndependentSignedPhysicalGammaSourceSectionLabels vertices permutation degree phase).forward source
    electionRMTIndependentPhysicalGammaNativeWordResult vertices data.fst.val data.snd.val=
      some (electionRMTSignedDegreeSourceWholeNative vertices source.val) :=
  election_rmt_signed_frame_ENTIRE_SOURCE_FORWARD_FULL_native_word vertices source.val.val

theorem election_rmt_signed_frame_ENTIRE_fixed_SOURCE_BACKWARD_FULL_native_word {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (data : Sigma (fun frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase =>
      ElectionRMTIndependentSignedPhysicalGammaSection permutation phase frame)) :
    electionRMTIndependentPhysicalGammaNativeWordResult vertices data.fst.val data.snd.val=
      some (electionRMTSignedDegreeSourceWholeNative vertices
        ((electionRMTIndependentSignedPhysicalGammaSourceSectionLabels vertices permutation degree phase).backward data).val) := by
  have forward := election_rmt_signed_frame_ENTIRE_fixed_SOURCE_FORWARD_FULL_native_word vertices permutation phase
    ((electionRMTIndependentSignedPhysicalGammaSourceSectionLabels vertices permutation degree phase).backward data)
  dsimp only at forward ⊢
  rw [(electionRMTIndependentSignedPhysicalGammaSourceSectionLabels vertices permutation degree phase).right_inverse data] at forward
  exact forward

/-- Original final acceptance follows the COMPLETE word and preserves
all actual Gamma states; no child/prefix acceptance is introduced. -/
theorem election_rmt_signed_frame_ENTIRE_EVERY_section_FINAL_native_word_accepted {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (factorSection : ElectionRMTIndependentSignedPhysicalGammaSection permutation phase frame) :
    ElectionRMTCyclicGammaNativeWordAccepted frame.val.snd
      (electionRMTCyclicGammaFamilyFiniteNative
        (ordinaryTwoMarkListing vertices frame.val.fst.val.fst frame.val.fst.val.snd) frame.val.snd factorSection.val) :=
  (election_rmt_gamma_cells_ENTIRE_FINAL_original_graph_gate_IFF_COMPLETE_native_word_ONLY
    (ordinaryTwoMarkListing vertices frame.val.fst.val.fst frame.val.fst.val.snd) frame.val.snd factorSection.val).mp factorSection.property.1

/-- The independent frame population is finite at EVERY order: enumerate
actual ordered poles, all selected stocks and all original physical allocations.
The protected joint bound supplies the latter's all-order completeness. -/
noncomputable def electionRMTIndependentPhysicalGammaFrameListing {V : Type} (vertices : FiniteListing V) :
    FiniteListing (ElectionRMTIndependentPhysicalGammaFrame V) :=
  sigmaListing (subtypeListing (productListing vertices vertices) (fun pair => pair.fst≠pair.snd)) (fun pair =>
    let ordinary := ordinaryTwoMarkListing vertices pair.val.fst pair.val.snd
    sigmaListing (subtypeListing (predicateListing ordinary.elements ordinary.complete) (fun P => ∃ v,P v))
      (fun selected => subtypeListing (electionSPSeriesAllocationListing (subtypeListing ordinary selected.val))
        (fun allocation => 2≤(electionSPSeriesAllocationIndexWord allocation).length)))

noncomputable def electionRMTIndependentSignedPhysicalGammaFrameListing {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) (phase : Fin degree×Bool) :
    FiniteListing (ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase) :=
  subtypeListing (electionRMTIndependentPhysicalGammaFrameListing vertices) (fun frame =>
    (electionRMTIndependentPhysicalGammaBoundaryWord frame).length=degree ∧
    electionRMTIndependentPhysicalGammaCompensated permutation phase frame=frame)

noncomputable def electionRMTIndependentSignedPhysicalGammaSectionListing {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase) :
    FiniteListing (ElectionRMTIndependentSignedPhysicalGammaSection permutation phase frame) :=
  subtypeListing (electionRMTCyclicGammaGraphFamilyListing
    (ordinaryTwoMarkListing vertices frame.val.fst.val.fst frame.val.fst.val.snd) frame.val.snd) (fun factors =>
      ElectionOriginalProperBlockCondition (electionRMTCyclicGammaGraphEvaluate frame.val.snd factors) ∧
      ElectionRMTIndependentPhysicalGammaCovariance permutation phase frame.val frame.property.2 factors)

/-- EXACT ALL-order count of the ENTIRE actual signed fixed SOURCE stock
as a SUM over independently fixed physical frames and equivariant ALL-Gamma
GRAPH sections. There is no assumed compatibility, child acceptance or grammar. -/
theorem election_rmt_signed_frame_ENTIRE_original_SIGNED_SOURCE_IS_independent_FRAME_SECTION_SUM {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) (phase : Fin degree×Bool) :
    finiteCardinality ⟨electionRMTCompensatedFixedRSourceListing vertices permutation degree phase⟩=
      ((electionRMTIndependentSignedPhysicalGammaFrameListing vertices permutation degree phase).elements.map (fun frame =>
        finiteCardinality ⟨electionRMTIndependentSignedPhysicalGammaSectionListing vertices permutation phase frame⟩)).sum := by
  let frames := electionRMTIndependentSignedPhysicalGammaFrameListing vertices permutation degree phase
  let sections := electionRMTIndependentSignedPhysicalGammaSectionListing vertices permutation phase
  let target := sigmaListing frames sections
  let labels := electionRMTIndependentSignedPhysicalGammaSourceSectionLabels vertices permutation degree phase
  exact (cardinality_bijection _ ⟨target⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
    (cardinality_sigma frames (fun frame => ⟨sections frame⟩) ⟨target⟩)

/-- BOTH FULL native-fiber inverses for the ENTIRE signed SOURCE and the
independent fixed-frame/equivariant GRAPH sections, with the COMPLETE word. -/
noncomputable def electionRMTIndependentSignedPhysicalGammaNativeFiberLabels {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) (phase : Fin degree×Bool)
    (state : ElectionOriginalBlockFiniteState) :
    LabelIso {source : ElectionRMTCompensatedFixedRSource vertices permutation degree phase //
        electionRMTSignedDegreeSourceWholeNative vertices source.val=state}
      (Sigma (fun frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase =>
        {factorSection : ElectionRMTIndependentSignedPhysicalGammaSection permutation phase frame //
          electionRMTIndependentPhysicalGammaNativeWordResult vertices frame.val factorSection.val=some state})) :=
  (restrictedLabelIso (electionRMTIndependentSignedPhysicalGammaSourceSectionLabels vertices permutation degree phase)
    (fun source => electionRMTSignedDegreeSourceWholeNative vertices source.val=state)
    (fun data => electionRMTIndependentPhysicalGammaNativeWordResult vertices data.fst.val data.snd.val=some state)
    (fun source => by
      rw [election_rmt_signed_frame_ENTIRE_fixed_SOURCE_FORWARD_FULL_native_word]
      simp only [Option.some.injEq])).trans
        (electionSPSigmaPredicateLabels (fun data : Sigma (fun frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase =>
          ElectionRMTIndependentSignedPhysicalGammaSection permutation phase frame) =>
            electionRMTIndependentPhysicalGammaNativeWordResult vertices data.fst.val data.snd.val=some state))

noncomputable def electionRMTIndependentSignedPhysicalGammaNativeSectionListing {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (state : ElectionOriginalBlockFiniteState) :
    FiniteListing {factorSection : ElectionRMTIndependentSignedPhysicalGammaSection permutation phase frame //
      electionRMTIndependentPhysicalGammaNativeWordResult vertices frame.val factorSection.val=some state} :=
  subtypeListing (electionRMTIndependentSignedPhysicalGammaSectionListing vertices permutation phase frame)
    (fun factorSection => electionRMTIndependentPhysicalGammaNativeWordResult vertices frame.val factorSection.val=some state)

/-- EVERY original FULL native state, including impossible-state ZERO
fibers, has the exact same independent fixed-frame/all-Gamma section SUM. -/
theorem election_rmt_signed_frame_ENTIRE_EVERY_FULL_native_fiber_IS_FRAME_SECTION_SUM {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) (phase : Fin degree×Bool)
    (state : ElectionOriginalBlockFiniteState) :
    finiteCardinality ⟨subtypeListing (electionRMTCompensatedFixedRSourceListing vertices permutation degree phase)
      (fun source => electionRMTSignedDegreeSourceWholeNative vertices source.val=state)⟩=
      ((electionRMTIndependentSignedPhysicalGammaFrameListing vertices permutation degree phase).elements.map (fun frame =>
        finiteCardinality ⟨electionRMTIndependentSignedPhysicalGammaNativeSectionListing vertices permutation phase frame state⟩)).sum := by
  let frames := electionRMTIndependentSignedPhysicalGammaFrameListing vertices permutation degree phase
  let sections := fun frame => electionRMTIndependentSignedPhysicalGammaNativeSectionListing vertices permutation phase frame state
  let target := sigmaListing frames sections
  let labels := electionRMTIndependentSignedPhysicalGammaNativeFiberLabels vertices permutation degree phase state
  exact (cardinality_bijection _ ⟨target⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
    (cardinality_sigma frames (fun frame => ⟨sections frame⟩) ⟨target⟩)

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Actual irreducible GRAPH action is functorial with variable local
pole exchanges; the returned private permutation is literal composition. -/
theorem election_rmt_return_product_ENTIRE_factor_action_comp {U W Z : Type}
    (first second : Bool) (left : LabelIso U W) (right : LabelIso W Z)
    (factor : ElectionSPTerminalIrreducibleFactor U) :
    electionRMTFactorAction second right (electionRMTFactorAction first left factor)=
      electionRMTFactorAction (Bool.xor first second) (left.trans right) factor := by
  apply Subtype.ext
  rw [election_rmt_action_ENTIRE_factor_actual_graph,election_rmt_action_ENTIRE_factor_actual_graph,
    election_rmt_action_ENTIRE_factor_actual_graph,←election_sp_monodromy_ENTIRE_pole_action_comp]
  rfl

def electionRMTGammaFactorActionLabels {U W : Type} (exchange : Bool) (labels : LabelIso U W) :
    LabelIso (ElectionSPTerminalIrreducibleFactor U) (ElectionSPTerminalIrreducibleFactor W) where
  forward := electionRMTFactorAction exchange labels
  backward := electionRMTFactorAction exchange labels.symm
  left_inverse := election_rmt_action_ENTIRE_factor_inverse exchange labels
  right_inverse := by
    intro factor
    exact election_rmt_action_ENTIRE_factor_inverse exchange labels.symm factor

theorem election_rmt_return_product_ENTIRE_factor_action_identity {U : Type}
    (factor : ElectionSPTerminalIrreducibleFactor U) :
    electionRMTFactorAction false (LabelIso.identity U) factor=factor :=
  election_sp_fixed_factors_ENTIRE_factor_relabel_identity factor

theorem election_rmt_return_product_ENTIRE_factor_equality_HEq {I : Type} (cells : I→Type)
    {i j : I} (same : i=j) (factor : ElectionSPTerminalIrreducibleFactor (cells i)) :
    HEq (electionRMTFactorAction false (fiberEqualityLabels cells same) factor) factor := by
  cases same
  exact heq_of_eq (election_rmt_return_product_ENTIRE_factor_action_identity factor)

/-- Literal accumulated private transport along an arbitrary actual
slot permutation; no period or private involution is presumed. -/
def electionRMTGammaPowerPrivateLabels {I : Type} (slots : LabelIso I I)
    (cells : I→Type) (labels : ∀ i,LabelIso (cells i) (cells (slots.forward i))) :
    (n : Nat)→(i : I)→LabelIso (cells i) (cells ((slots.power n).forward i))
  | 0,_ => LabelIso.identity _
  | n+1,i => (electionRMTGammaPowerPrivateLabels slots cells labels n i).trans (labels ((slots.power n).forward i))

def electionRMTGammaPowerPoleParity {I : Type} (slots : LabelIso I I) (exchange : I→Bool) : Nat→I→Bool
  | 0,_ => false
  | n+1,i => Bool.xor (electionRMTGammaPowerPoleParity slots exchange n i) (exchange ((slots.power n).forward i))

/-- Full graph chart along a slot orbit, with the exact prefix private
bijection and actual prefix pole parity. -/
def electionRMTGammaPowerFactor {I : Type} (slots : LabelIso I I) (cells : I→Type)
    (exchange : I→Bool) (labels : ∀ i,LabelIso (cells i) (cells (slots.forward i)))
    (n : Nat) (i : I) (factor : ElectionSPTerminalIrreducibleFactor (cells i)) :
    ElectionSPTerminalIrreducibleFactor (cells ((slots.power n).forward i)) :=
  electionRMTFactorAction (electionRMTGammaPowerPoleParity slots exchange n i)
    (electionRMTGammaPowerPrivateLabels slots cells labels n i) factor

theorem election_rmt_return_product_ENTIRE_power_factor_successor {I : Type} (slots : LabelIso I I) (cells : I→Type)
    (exchange : I→Bool) (labels : ∀ i,LabelIso (cells i) (cells (slots.forward i)))
    (n : Nat) (i : I) (factor : ElectionSPTerminalIrreducibleFactor (cells i)) :
    electionRMTFactorAction (exchange ((slots.power n).forward i)) (labels ((slots.power n).forward i))
      (electionRMTGammaPowerFactor slots cells exchange labels n i factor)=
      electionRMTGammaPowerFactor slots cells exchange labels (n+1) i factor :=
  election_rmt_return_product_ENTIRE_factor_action_comp _ _ _ _ factor

/-- Generic cyclic constant/return normal form, used below with one
ACTUAL returned irreducible GRAPH, never with a native-only surrogate. -/
abbrev ElectionRMTGammaCyclicSequence {A : Type} (returnMap : LabelIso A A) (period : Nat) (positive : 0<period) :=
  {values : Fin period→A //
    (∀ k,k.val+1<period→values ((cyclicPermutation period positive).forward k)=values k) ∧
    (∀ k,k.val+1=period→values ((cyclicPermutation period positive).forward k)=returnMap.forward (values k))}

theorem election_rmt_return_product_ENTIRE_cyclic_sequence_constant {A : Type} (returnMap : LabelIso A A)
    (period : Nat) (positive : 0<period) (sequence : ElectionRMTGammaCyclicSequence returnMap period positive) (k : Fin period) :
    sequence.val k=sequence.val ⟨0,positive⟩ := by
  have all : ∀ n,∀ bound : n<period,sequence.val ⟨n,bound⟩=sequence.val ⟨0,positive⟩ := by
    intro n
    induction n with
    | zero => intro bound;rfl
    | succ n ih =>
      intro bound
      let previous : Fin period := ⟨n,by omega⟩
      have next : (cyclicPermutation period positive).forward previous=(⟨n+1,bound⟩ : Fin period) := by
        apply Fin.ext
        rw [cyclic_permutation_value,Nat.mod_eq_of_lt bound]
      have same := sequence.property.1 previous bound
      rw [next] at same
      exact same.trans (ih previous.isLt)
  exact all k.val k.isLt

def electionRMTGammaCyclicSequenceReturnLabels {A : Type} (returnMap : LabelIso A A)
    (period : Nat) (positive : 0<period) :
    LabelIso (ElectionRMTGammaCyclicSequence returnMap period positive) {a : A // returnMap.forward a=a} where
  forward sequence := ⟨sequence.val ⟨0,positive⟩,by
    let last : Fin period := ⟨period-1,by omega⟩
    have final : last.val+1=period := by dsimp [last];omega
    have next : (cyclicPermutation period positive).forward last=(⟨0,positive⟩ : Fin period) := by
      apply Fin.ext
      rw [cyclic_permutation_value,final,Nat.mod_self]
    have wrap := sequence.property.2 last final
    rw [next,election_rmt_return_product_ENTIRE_cyclic_sequence_constant returnMap period positive sequence last] at wrap
    exact wrap.symm⟩
  backward point := ⟨fun _ => point.val,(fun _ _ => rfl),(fun _ _ => point.property.symm)⟩
  left_inverse sequence := Subtype.ext (funext (fun k =>
    (election_rmt_return_product_ENTIRE_cyclic_sequence_constant returnMap period positive sequence k).symm))
  right_inverse _ := Subtype.ext rfl

/-- Given proved graph charts, the full cyclic section is BOTH ways
one returned graph. The actual variable-parity charts are supplied below. -/
noncomputable def electionRMTGammaCyclicChartReturnLabels {A : Type} (period : Nat) (positive : 0<period)
    (fiber : Fin period→Type) (step : ∀ k,fiber k→fiber ((cyclicPermutation period positive).forward k))
    (chart : ∀ k,LabelIso A (fiber k)) (returnMap : LabelIso A A)
    (advance : ∀ k,k.val+1<period→∀ a,step k ((chart k).forward a)=(chart ((cyclicPermutation period positive).forward k)).forward a)
    (wrap : ∀ k,k.val+1=period→∀ a,step k ((chart k).forward a)=
      (chart ((cyclicPermutation period positive).forward k)).forward (returnMap.forward a)) :
    LabelIso (EquivariantSection (cyclicPermutation period positive) fiber step) {a : A // returnMap.forward a=a} := by
  let toSequence := fun (family : EquivariantSection (cyclicPermutation period positive) fiber step) =>
    (⟨fun k => (chart k).backward (family.val k),by
      constructor
      · intro k before
        apply label_iso_injective (chart ((cyclicPermutation period positive).forward k))
        rw [(chart _).right_inverse]
        exact (family.property k).symm.trans
          ((congrArg (step k) ((chart k).right_inverse (family.val k)).symm).trans (advance k before _))
      · intro k last
        apply label_iso_injective (chart ((cyclicPermutation period positive).forward k))
        rw [(chart _).right_inverse]
        exact (family.property k).symm.trans
          ((congrArg (step k) ((chart k).right_inverse (family.val k)).symm).trans (wrap k last _))⟩ : ElectionRMTGammaCyclicSequence returnMap period positive)
  let fromSequence := fun (sequence : ElectionRMTGammaCyclicSequence returnMap period positive) =>
    (⟨fun k => (chart k).forward (sequence.val k),by
      intro k
      by_cases before : k.val+1<period
      · exact (advance k before _).trans (congrArg (chart ((cyclicPermutation period positive).forward k)).forward (sequence.property.1 k before).symm)
      · have last : k.val+1=period := by have bound := k.isLt;omega
        exact (wrap k last _).trans (congrArg (chart ((cyclicPermutation period positive).forward k)).forward (sequence.property.2 k last).symm)⟩ :
        EquivariantSection (cyclicPermutation period positive) fiber step)
  let sequenceLabels : LabelIso (EquivariantSection (cyclicPermutation period positive) fiber step)
      (ElectionRMTGammaCyclicSequence returnMap period positive) := {
    forward := toSequence
    backward := fromSequence
    left_inverse family := Subtype.ext (funext (fun k => (chart k).right_inverse (family.val k)))
    right_inverse sequence := Subtype.ext (funext (fun k => (chart k).left_inverse (sequence.val k))) }
  exact sequenceLabels.trans (electionRMTGammaCyclicSequenceReturnLabels returnMap period positive)

noncomputable def electionRMTGammaSlotCycleLabels {I : Type} (indices : FiniteListing I) (slots : LabelIso I I) :=
  (finitePermutationCycleLabels indices slots).symm

noncomputable abbrev ElectionRMTGammaSlotCyclePeriod {I : Type} (indices : FiniteListing I) (slots : LabelIso I I) :=
  finiteOrbitPeriod indices slots

noncomputable def electionRMTGammaOrbitReturnPrivateLabels {I : Type}
    (indices : FiniteListing I) (slots : LabelIso I I) (cells : I→Type)
    (labels : ∀ i,LabelIso (cells i) (cells (slots.forward i))) (orbit : PermutationOrbit slots) :
    LabelIso (cells (permutationOrbitRepresentative slots orbit)) (cells (permutationOrbitRepresentative slots orbit)) :=
  (electionRMTGammaPowerPrivateLabels slots cells labels (finiteOrbitPeriod indices slots orbit)
    (permutationOrbitRepresentative slots orbit)).trans
    (fiberEqualityLabels cells (finite_orbit_period_exact indices slots orbit).2.1)

noncomputable def electionRMTGammaOrbitReturnPoleParity {I : Type}
    (indices : FiniteListing I) (slots : LabelIso I I) (exchange : I→Bool) (orbit : PermutationOrbit slots) : Bool :=
  electionRMTGammaPowerPoleParity slots exchange (finiteOrbitPeriod indices slots orbit)
    (permutationOrbitRepresentative slots orbit)

abbrev ElectionRMTGammaOrbitFactorFiber {I : Type} (indices : FiniteListing I) (slots : LabelIso I I)
    (cells : I→Type) (point : CyclicAtlasVertex (finiteOrbitPeriod indices slots)) :=
  ElectionSPTerminalIrreducibleFactor (cells ((electionRMTGammaSlotCycleLabels indices slots).forward point))

noncomputable def electionRMTGammaOrbitFactorStep {I : Type} (indices : FiniteListing I) (slots : LabelIso I I)
    (cells : I→Type) (exchange : I→Bool) (labels : ∀ i,LabelIso (cells i) (cells (slots.forward i))) :=
  reindexedSectionStep (electionRMTGammaSlotCycleLabels indices slots)
    (cyclicAtlasPermutation (finiteOrbitPeriod indices slots) (finite_orbit_period_positive indices slots)) slots
    (finite_orbit_coordinates_vertex_commutes indices slots)
    (fun i => ElectionSPTerminalIrreducibleFactor (cells i))
    (fun i => electionRMTFactorAction (exchange i) (labels i))

noncomputable def electionRMTGammaOrbitFactorChart {I : Type} (indices : FiniteListing I) (slots : LabelIso I I)
    (cells : I→Type) (exchange : I→Bool) (labels : ∀ i,LabelIso (cells i) (cells (slots.forward i)))
    (orbit : PermutationOrbit slots) (k : Fin (finiteOrbitPeriod indices slots orbit)) :
    LabelIso (ElectionSPTerminalIrreducibleFactor (cells (permutationOrbitRepresentative slots orbit)))
      (ElectionRMTGammaOrbitFactorFiber indices slots cells ⟨orbit,k⟩) :=
  electionRMTGammaFactorActionLabels
    (electionRMTGammaPowerPoleParity slots exchange k.val (permutationOrbitRepresentative slots orbit))
    (electionRMTGammaPowerPrivateLabels slots cells labels k.val (permutationOrbitRepresentative slots orbit))

noncomputable def electionRMTGammaOrbitReturnFactorLabels {I : Type} (indices : FiniteListing I) (slots : LabelIso I I)
    (cells : I→Type) (exchange : I→Bool) (labels : ∀ i,LabelIso (cells i) (cells (slots.forward i)))
    (orbit : PermutationOrbit slots) :=
  electionRMTGammaFactorActionLabels (electionRMTGammaOrbitReturnPoleParity indices slots exchange orbit)
    (electionRMTGammaOrbitReturnPrivateLabels indices slots cells labels orbit)

theorem election_rmt_return_product_ENTIRE_orbit_step_chart_HEq {I : Type}
    (indices : FiniteListing I) (slots : LabelIso I I) (cells : I→Type)
    (exchange : I→Bool) (labels : ∀ i,LabelIso (cells i) (cells (slots.forward i)))
    (orbit : PermutationOrbit slots) (k : Fin (finiteOrbitPeriod indices slots orbit))
    (factor : ElectionSPTerminalIrreducibleFactor (cells (permutationOrbitRepresentative slots orbit))) :
    HEq (electionRMTGammaOrbitFactorStep indices slots cells exchange labels ⟨orbit,k⟩
      ((electionRMTGammaOrbitFactorChart indices slots cells exchange labels orbit k).forward factor))
      (electionRMTGammaPowerFactor slots cells exchange labels (k.val+1) (permutationOrbitRepresentative slots orbit) factor) := by
  have cast : HEq (electionRMTGammaOrbitFactorStep indices slots cells exchange labels ⟨orbit,k⟩
      ((electionRMTGammaOrbitFactorChart indices slots cells exchange labels orbit k).forward factor))
      (electionRMTFactorAction (exchange ((slots.power k.val).forward (permutationOrbitRepresentative slots orbit)))
        (labels ((slots.power k.val).forward (permutationOrbitRepresentative slots orbit)))
        (electionRMTGammaPowerFactor slots cells exchange labels k.val (permutationOrbitRepresentative slots orbit) factor)) := by
    unfold electionRMTGammaOrbitFactorStep reindexedSectionStep
    exact eqRec_heq (φ := fun i => ElectionSPTerminalIrreducibleFactor (cells i))
      (finite_orbit_coordinates_vertex_commutes indices slots ⟨orbit,k⟩).symm
      (electionRMTFactorAction (exchange ((slots.power k.val).forward (permutationOrbitRepresentative slots orbit)))
        (labels ((slots.power k.val).forward (permutationOrbitRepresentative slots orbit)))
        (electionRMTGammaPowerFactor slots cells exchange labels k.val (permutationOrbitRepresentative slots orbit) factor))
  exact cast.trans (heq_of_eq (election_rmt_return_product_ENTIRE_power_factor_successor slots cells exchange labels k.val
    (permutationOrbitRepresentative slots orbit) factor))

theorem election_rmt_return_product_ENTIRE_orbit_return_action_HEq {I : Type}
    (indices : FiniteListing I) (slots : LabelIso I I) (cells : I→Type)
    (exchange : I→Bool) (labels : ∀ i,LabelIso (cells i) (cells (slots.forward i)))
    (orbit : PermutationOrbit slots)
    (factor : ElectionSPTerminalIrreducibleFactor (cells (permutationOrbitRepresentative slots orbit))) :
    HEq ((electionRMTGammaOrbitReturnFactorLabels indices slots cells exchange labels orbit).forward factor)
      (electionRMTGammaPowerFactor slots cells exchange labels (finiteOrbitPeriod indices slots orbit)
        (permutationOrbitRepresentative slots orbit) factor) := by
  let parity := electionRMTGammaOrbitReturnPoleParity indices slots exchange orbit
  let power := electionRMTGammaPowerPrivateLabels slots cells labels (finiteOrbitPeriod indices slots orbit)
    (permutationOrbitRepresentative slots orbit)
  let correction := fiberEqualityLabels cells (finite_orbit_period_exact indices slots orbit).2.1
  have composed := election_rmt_return_product_ENTIRE_factor_action_comp parity false power correction factor
  have xor : Bool.xor parity false=parity := by cases parity <;> rfl
  rw [xor] at composed
  exact (heq_of_eq composed.symm).trans
    (election_rmt_return_product_ENTIRE_factor_equality_HEq cells (finite_orbit_period_exact indices slots orbit).2.1
      (electionRMTGammaPowerFactor slots cells exchange labels (finiteOrbitPeriod indices slots orbit)
        (permutationOrbitRepresentative slots orbit) factor))

theorem election_rmt_return_product_ENTIRE_orbit_chart_zero_HEq {I : Type}
    (indices : FiniteListing I) (slots : LabelIso I I) (cells : I→Type)
    (exchange : I→Bool) (labels : ∀ i,LabelIso (cells i) (cells (slots.forward i)))
    (orbit : PermutationOrbit slots) (k : Fin (finiteOrbitPeriod indices slots orbit)) (zero : k.val=0)
    (factor : ElectionSPTerminalIrreducibleFactor (cells (permutationOrbitRepresentative slots orbit))) :
    HEq ((electionRMTGammaOrbitFactorChart indices slots cells exchange labels orbit k).forward factor) factor := by
  exact (dependent_values_heq (fun n => electionRMTGammaPowerFactor slots cells exchange labels n
    (permutationOrbitRepresentative slots orbit) factor) zero).trans
    (heq_of_eq (election_rmt_return_product_ENTIRE_factor_action_identity factor))

theorem election_rmt_return_product_ENTIRE_orbit_chart_advance {I : Type}
    (indices : FiniteListing I) (slots : LabelIso I I) (cells : I→Type)
    (exchange : I→Bool) (labels : ∀ i,LabelIso (cells i) (cells (slots.forward i)))
    (orbit : PermutationOrbit slots) (k : Fin (finiteOrbitPeriod indices slots orbit))
    (before : k.val+1<finiteOrbitPeriod indices slots orbit)
    (factor : ElectionSPTerminalIrreducibleFactor (cells (permutationOrbitRepresentative slots orbit))) :
    electionRMTGammaOrbitFactorStep indices slots cells exchange labels ⟨orbit,k⟩
      ((electionRMTGammaOrbitFactorChart indices slots cells exchange labels orbit k).forward factor)=
      (electionRMTGammaOrbitFactorChart indices slots cells exchange labels orbit
        ((cyclicPermutation (finiteOrbitPeriod indices slots orbit) (finite_orbit_period_positive indices slots orbit)).forward k)).forward factor := by
  have next : ((cyclicPermutation (finiteOrbitPeriod indices slots orbit) (finite_orbit_period_positive indices slots orbit)).forward k).val=k.val+1 := by
    rw [cyclic_permutation_value,Nat.mod_eq_of_lt before]
  exact eq_of_heq ((election_rmt_return_product_ENTIRE_orbit_step_chart_HEq indices slots cells exchange labels orbit k factor).trans
    (dependent_values_heq (fun n => electionRMTGammaPowerFactor slots cells exchange labels n
      (permutationOrbitRepresentative slots orbit) factor) next.symm))

theorem election_rmt_return_product_ENTIRE_orbit_chart_wrap {I : Type}
    (indices : FiniteListing I) (slots : LabelIso I I) (cells : I→Type)
    (exchange : I→Bool) (labels : ∀ i,LabelIso (cells i) (cells (slots.forward i)))
    (orbit : PermutationOrbit slots) (k : Fin (finiteOrbitPeriod indices slots orbit))
    (last : k.val+1=finiteOrbitPeriod indices slots orbit)
    (factor : ElectionSPTerminalIrreducibleFactor (cells (permutationOrbitRepresentative slots orbit))) :
    electionRMTGammaOrbitFactorStep indices slots cells exchange labels ⟨orbit,k⟩
      ((electionRMTGammaOrbitFactorChart indices slots cells exchange labels orbit k).forward factor)=
      (electionRMTGammaOrbitFactorChart indices slots cells exchange labels orbit
        ((cyclicPermutation (finiteOrbitPeriod indices slots orbit) (finite_orbit_period_positive indices slots orbit)).forward k)).forward
        ((electionRMTGammaOrbitReturnFactorLabels indices slots cells exchange labels orbit).forward factor) := by
  have next : ((cyclicPermutation (finiteOrbitPeriod indices slots orbit) (finite_orbit_period_positive indices slots orbit)).forward k).val=0 := by
    rw [cyclic_permutation_value,last,Nat.mod_self]
  exact eq_of_heq ((election_rmt_return_product_ENTIRE_orbit_step_chart_HEq indices slots cells exchange labels orbit k factor).trans
    ((dependent_values_heq (fun n => electionRMTGammaPowerFactor slots cells exchange labels n
      (permutationOrbitRepresentative slots orbit) factor) last).trans
      ((election_rmt_return_product_ENTIRE_orbit_return_action_HEq indices slots cells exchange labels orbit factor).symm.trans
        (election_rmt_return_product_ENTIRE_orbit_chart_zero_HEq indices slots cells exchange labels orbit _ next
          ((electionRMTGammaOrbitReturnFactorLabels indices slots cells exchange labels orbit).forward factor)).symm)))

abbrev ElectionRMTGammaOrbitFactorSection {I : Type} (indices : FiniteListing I) (slots : LabelIso I I)
    (cells : I→Type) (exchange : I→Bool) (labels : ∀ i,LabelIso (cells i) (cells (slots.forward i)))
    (orbit : PermutationOrbit slots) :=
  EquivariantSection (cyclicPermutation (finiteOrbitPeriod indices slots orbit) (finite_orbit_period_positive indices slots orbit))
    (fun k => ElectionRMTGammaOrbitFactorFiber indices slots cells ⟨orbit,k⟩)
    (fun k => electionRMTGammaOrbitFactorStep indices slots cells exchange labels ⟨orbit,k⟩)

/-- ONE actual irreducible GRAPH fixed by the genuine accumulated return
on its private stock and both poles. No native-only fixedness condition. -/
abbrev ElectionRMTGammaActualReturnedGraph {I : Type} (indices : FiniteListing I) (slots : LabelIso I I)
    (cells : I→Type) (exchange : I→Bool) (labels : ∀ i,LabelIso (cells i) (cells (slots.forward i)))
    (orbit : PermutationOrbit slots) :=
  {factor : ElectionSPTerminalIrreducibleFactor (cells (permutationOrbitRepresentative slots orbit)) //
    transportedRelation (electionSPPhysicalPoleActionLabels (electionRMTGammaOrbitReturnPoleParity indices slots exchange orbit)
      (electionRMTGammaOrbitReturnPrivateLabels indices slots cells labels orbit)) factor.val=factor.val}

/-- BOTH one-orbit Gamma section / ONE actual returned irreducible GRAPH
maps, with the precise accumulated private permutation and XOR pole parity. -/
noncomputable def electionRMTGammaOrbitActualReturnGraphLabels {I : Type}
    (indices : FiniteListing I) (slots : LabelIso I I) (cells : I→Type)
    (exchange : I→Bool) (labels : ∀ i,LabelIso (cells i) (cells (slots.forward i))) (orbit : PermutationOrbit slots) :
    LabelIso (ElectionRMTGammaOrbitFactorSection indices slots cells exchange labels orbit)
      (ElectionRMTGammaActualReturnedGraph indices slots cells exchange labels orbit) :=
  (electionRMTGammaCyclicChartReturnLabels (finiteOrbitPeriod indices slots orbit) (finite_orbit_period_positive indices slots orbit)
    (fun k => ElectionRMTGammaOrbitFactorFiber indices slots cells ⟨orbit,k⟩)
    (fun k => electionRMTGammaOrbitFactorStep indices slots cells exchange labels ⟨orbit,k⟩)
    (electionRMTGammaOrbitFactorChart indices slots cells exchange labels orbit)
    (electionRMTGammaOrbitReturnFactorLabels indices slots cells exchange labels orbit)
    (election_rmt_return_product_ENTIRE_orbit_chart_advance indices slots cells exchange labels orbit)
    (election_rmt_return_product_ENTIRE_orbit_chart_wrap indices slots cells exchange labels orbit)).trans {
      forward := fun point => ⟨point.val,by
        have equal := congrArg Subtype.val point.property
        exact (election_rmt_action_ENTIRE_factor_actual_graph _ _ point.val).symm.trans equal⟩
      backward := fun point => ⟨point.val,Subtype.ext ((election_rmt_action_ENTIRE_factor_actual_graph _ _ point.val).trans point.property)⟩
      left_inverse := fun _ => Subtype.ext rfl
      right_inverse := fun _ => Subtype.ext rfl }

/-- BOTH global equivariant factor-family / actual orbit-family maps. -/
noncomputable def electionRMTGammaEquivariantOrbitFamilyLabels {I : Type}
    (indices : FiniteListing I) (slots : LabelIso I I) (cells : I→Type)
    (exchange : I→Bool) (labels : ∀ i,LabelIso (cells i) (cells (slots.forward i))) :
    LabelIso (EquivariantSection slots (fun i => ElectionSPTerminalIrreducibleFactor (cells i))
      (fun i => electionRMTFactorAction (exchange i) (labels i)))
      ((orbit : PermutationOrbit slots)→ElectionRMTGammaOrbitFactorSection indices slots cells exchange labels orbit) :=
  (equivariantSectionReindexLabels (electionRMTGammaSlotCycleLabels indices slots)
    (cyclicAtlasPermutation (finiteOrbitPeriod indices slots) (finite_orbit_period_positive indices slots)) slots
    (finite_orbit_coordinates_vertex_commutes indices slots)
    (fun i => ElectionSPTerminalIrreducibleFactor (cells i))
    (fun i => electionRMTFactorAction (exchange i) (labels i))).trans {
      forward := fun family orbit => ⟨fun k => family.val ⟨orbit,k⟩,fun k => family.property ⟨orbit,k⟩⟩
      backward := fun families => ⟨fun point => (families point.fst).val point.snd,fun point => (families point.fst).property point.snd⟩
      left_inverse := fun _ => Subtype.ext rfl
      right_inverse := fun _ => funext (fun _ => Subtype.ext rfl) }

abbrev ElectionRMTGammaCovariantGraphFamily {I : Type} (slots : LabelIso I I) (cells : I→Type)
    (exchange : I→Bool) (labels : ∀ i,LabelIso (cells i) (cells (slots.forward i))) :=
  {factors : (i : I)→ElectionSPTerminalIrreducibleFactor (cells i) //
    ∀ i,transportedRelation (electionSPPhysicalPoleActionLabels (exchange i) (labels i)) (factors i).val=
      (factors (slots.forward i)).val}

/-- BOTH EVERY-Gamma covariant GRAPH-family / ONE returned actual GRAPH
per slot-orbit maps. The maps retain every original directed graph payload. -/
noncomputable def electionRMTGammaWholeActualReturnGraphLabels {I : Type}
    (indices : FiniteListing I) (slots : LabelIso I I) (cells : I→Type)
    (exchange : I→Bool) (labels : ∀ i,LabelIso (cells i) (cells (slots.forward i))) :
    LabelIso (ElectionRMTGammaCovariantGraphFamily slots cells exchange labels)
      ((orbit : PermutationOrbit slots)→ElectionRMTGammaActualReturnedGraph indices slots cells exchange labels orbit) :=
  (({
    forward := fun family => ⟨family.val,fun i => Subtype.ext ((election_rmt_action_ENTIRE_factor_actual_graph _ _ (family.val i)).trans (family.property i))⟩
    backward := fun family => ⟨family.val,fun i => (election_rmt_action_ENTIRE_factor_actual_graph _ _ (family.val i)).symm.trans (congrArg Subtype.val (family.property i))⟩
    left_inverse := fun _ => Subtype.ext rfl
    right_inverse := fun _ => Subtype.ext rfl } :
      LabelIso (ElectionRMTGammaCovariantGraphFamily slots cells exchange labels)
        (EquivariantSection slots (fun i => ElectionSPTerminalIrreducibleFactor (cells i))
          (fun i => electionRMTFactorAction (exchange i) (labels i)))).trans
    (electionRMTGammaEquivariantOrbitFamilyLabels indices slots cells exchange labels)).trans
      (dependentPiFiberwiseLabels _ _ (electionRMTGammaOrbitActualReturnGraphLabels indices slots cells exchange labels))

/-- The inverse product map restores EVERY physical slot by its actual
prefix graph chart. No cell or pole flag is inferred from a native state. -/
theorem election_rmt_return_product_ENTIRE_BACKWARD_EVERY_actual_slot {I : Type}
    (indices : FiniteListing I) (slots : LabelIso I I) (cells : I→Type)
    (exchange : I→Bool) (labels : ∀ i,LabelIso (cells i) (cells (slots.forward i)))
    (graphs : (orbit : PermutationOrbit slots)→ElectionRMTGammaActualReturnedGraph indices slots cells exchange labels orbit)
    (orbit : PermutationOrbit slots) (k : Fin (finiteOrbitPeriod indices slots orbit)) :
    ((electionRMTGammaWholeActualReturnGraphLabels indices slots cells exchange labels).backward graphs).val
      ((electionRMTGammaSlotCycleLabels indices slots).forward ⟨orbit,k⟩)=
      (electionRMTGammaOrbitFactorChart indices slots cells exchange labels orbit k).forward (graphs orbit).val := by
  exact dependent_pi_pushforward_at_forward (electionRMTGammaSlotCycleLabels indices slots)
    (fun i => ElectionSPTerminalIrreducibleFactor (cells i)) _ ⟨orbit,k⟩

/-- FULL native codes of actual Gamma graphs follow only the accumulated
pole parity; their actual private return graph remains in its own fiber. -/
theorem election_rmt_return_product_ENTIRE_factor_action_FULL_finite_native {U W : Type}
    (source : FiniteListing U) (target : FiniteListing W) (exchange : Bool) (labels : LabelIso U W)
    (factor : ElectionSPTerminalIrreducibleFactor U) :
    electionSPSeriesFactorFiniteNative target (electionRMTFactorAction exchange labels factor)=
      electionSPFinitePoleAction exchange (electionSPSeriesFactorFiniteNative source factor) := by
  apply Subtype.ext
  change electionOriginalBlockFiniteCode (electionRMTFactorAction exchange labels factor).val (Sum.inl 0) (Sum.inl 1)=_
  rw [election_rmt_action_ENTIRE_factor_actual_graph]
  cases exchange with
  | false => exact election_rmt_actual_matching_ENTIRE_local_GRAPH_transport_FULL_native false labels factor.val
  | true => exact election_rmt_actual_matching_ENTIRE_local_GRAPH_transport_FULL_native true labels factor.val

/-- Graph-free expansion of returned Gamma native states along the
actual slot orbits. Pole parity is the literal XOR of the local exchanges. -/
noncomputable def electionRMTGammaReturnedNativeExpansion {I : Type}
    (indices : FiniteListing I) (slots : LabelIso I I) (exchange : I→Bool)
    (codes : PermutationOrbit slots→ElectionSPFiniteNetworkState) : I→ElectionSPFiniteNetworkState :=
  fun i =>
    let point := (electionRMTGammaSlotCycleLabels indices slots).backward i
    electionSPFinitePoleAction
      (electionRMTGammaPowerPoleParity slots exchange point.snd.val (permutationOrbitRepresentative slots point.fst)) (codes point.fst)

/-- The COMPLETE Gamma native family equals expansion of ONE returned
actual graph native per slot orbit, at EVERY physical slot. -/
theorem election_rmt_return_product_ENTIRE_BACKWARD_ALL_slots_FULL_native {I : Type}
    (indices : FiniteListing I) (slots : LabelIso I I) (cells : I→Type)
    (exchange : I→Bool) (labels : ∀ i,LabelIso (cells i) (cells (slots.forward i)))
    (listings : ∀ i,FiniteListing (cells i))
    (graphs : (orbit : PermutationOrbit slots)→ElectionRMTGammaActualReturnedGraph indices slots cells exchange labels orbit) :
    (fun i => electionSPSeriesFactorFiniteNative (listings i)
      (((electionRMTGammaWholeActualReturnGraphLabels indices slots cells exchange labels).backward graphs).val i))=
      electionRMTGammaReturnedNativeExpansion indices slots exchange
        (fun orbit => electionSPSeriesFactorFiniteNative (listings (permutationOrbitRepresentative slots orbit)) (graphs orbit).val) := by
  funext i
  obtain ⟨point,rfl⟩ : ∃ point,(electionRMTGammaSlotCycleLabels indices slots).forward point=i :=
    ⟨(electionRMTGammaSlotCycleLabels indices slots).backward i,(electionRMTGammaSlotCycleLabels indices slots).right_inverse i⟩
  rcases point with ⟨orbit,k⟩
  rw [election_rmt_return_product_ENTIRE_BACKWARD_EVERY_actual_slot]
  have coordinates := (electionRMTGammaSlotCycleLabels indices slots).left_inverse (⟨orbit,k⟩ : CyclicAtlasVertex (finiteOrbitPeriod indices slots))
  change electionSPSeriesFactorFiniteNative _ ((electionRMTGammaOrbitFactorChart indices slots cells exchange labels orbit k).forward (graphs orbit).val)=_
  unfold electionRMTGammaReturnedNativeExpansion
  rw [coordinates]
  exact election_rmt_return_product_ENTIRE_factor_action_FULL_finite_native _ _ _ _ _

/-- Actual singleton-return GRAPH listing, at every finite order. -/
noncomputable def electionRMTGammaActualReturnedGraphListing {I : Type}
    (indices : FiniteListing I) (slots : LabelIso I I) (cells : I→Type)
    (exchange : I→Bool) (labels : ∀ i,LabelIso (cells i) (cells (slots.forward i)))
    (listings : ∀ i,FiniteListing (cells i)) (orbit : PermutationOrbit slots) :
    FiniteListing (ElectionRMTGammaActualReturnedGraph indices slots cells exchange labels orbit) :=
  subtypeListing (electionSPSeriesIrreducibleFactorListing (listings (permutationOrbitRepresentative slots orbit)))
    (fun factor => transportedRelation
      (electionSPPhysicalPoleActionLabels (electionRMTGammaOrbitReturnPoleParity indices slots exchange orbit)
        (electionRMTGammaOrbitReturnPrivateLabels indices slots cells labels orbit)) factor.val=factor.val)

/-- Exact all-order product of ONE actual returned GRAPH per slot orbit,
BEFORE the final WHOLE native-word acceptance filter. -/
theorem election_rmt_return_product_ENTIRE_covariant_GRAPH_family_IS_SINGLE_return_PRODUCT {I : Type}
    (indices : FiniteListing I) (slots : LabelIso I I) (cells : I→Type)
    (exchange : I→Bool) (labels : ∀ i,LabelIso (cells i) (cells (slots.forward i))) (listings : ∀ i,FiniteListing (cells i)) :
    finiteCardinality ⟨subtypeListing (generalPiListing indices (fun i => electionSPSeriesIrreducibleFactorListing (listings i)))
      (fun factors => ∀ i,transportedRelation (electionSPPhysicalPoleActionLabels (exchange i) (labels i)) (factors i).val=(factors (slots.forward i)).val)⟩=
      ((permutationOrbitListing indices slots).elements.map (fun orbit =>
        finiteCardinality ⟨electionRMTGammaActualReturnedGraphListing indices slots cells exchange labels listings orbit⟩)).prod := by
  let orbits := permutationOrbitListing indices slots
  let fibers := electionRMTGammaActualReturnedGraphListing indices slots cells exchange labels listings
  let product := generalPiListing orbits fibers
  let codec := electionRMTGammaWholeActualReturnGraphLabels indices slots cells exchange labels
  exact (cardinality_bijection _ ⟨product⟩ codec.forward codec.backward codec.left_inverse codec.right_inverse).trans
    (cardinality_pi_general orbits (fun orbit => ⟨fibers orbit⟩) ⟨product⟩)

noncomputable def electionRMTSignedGammaReturnMatching {V : Type} (permutation : LabelIso V V)
    {degree : Nat} (phase : Fin degree×Bool) (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase) :=
  electionRMTIndependentPhysicalGammaSelfMatching permutation phase frame.val frame.property.2

abbrev ElectionRMTSignedGammaReturnOrbit {V : Type} (permutation : LabelIso V V)
    {degree : Nat} (phase : Fin degree×Bool) (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase) :=
  PermutationOrbit (electionRMTSignedGammaReturnMatching permutation phase frame).slots

abbrev ElectionRMTSignedGammaReturnedGraph {V : Type} (permutation : LabelIso V V)
    {degree : Nat} (phase : Fin degree×Bool) (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation phase frame) :=
  ElectionRMTGammaActualReturnedGraph (electionRMTCyclicGammaSlotListing frame.val.snd)
    (electionRMTSignedGammaReturnMatching permutation phase frame).slots (ElectionRMTCyclicGammaCell frame.val.snd)
    (electionRMTSignedGammaReturnMatching permutation phase frame).exchange
    (electionRMTSignedGammaReturnMatching permutation phase frame).privateLabels orbit

noncomputable def electionRMTSignedGammaReturnedGraphFamilyLabels {V : Type} (permutation : LabelIso V V)
    {degree : Nat} (phase : Fin degree×Bool) (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase) :
    LabelIso {factors : ElectionRMTCyclicGammaGraphFamily frame.val.snd //
        ElectionRMTIndependentPhysicalGammaCovariance permutation phase frame.val frame.property.2 factors}
      ((orbit : ElectionRMTSignedGammaReturnOrbit permutation phase frame)→ElectionRMTSignedGammaReturnedGraph permutation phase frame orbit) :=
  electionRMTGammaWholeActualReturnGraphLabels (electionRMTCyclicGammaSlotListing frame.val.snd)
    (electionRMTSignedGammaReturnMatching permutation phase frame).slots (ElectionRMTCyclicGammaCell frame.val.snd)
    (electionRMTSignedGammaReturnMatching permutation phase frame).exchange
    (electionRMTSignedGammaReturnMatching permutation phase frame).privateLabels

noncomputable def electionRMTSignedGammaReturnedGraphNative {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V)
    {degree : Nat} (phase : Fin degree×Bool) (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation phase frame)
    (graph : ElectionRMTSignedGammaReturnedGraph permutation phase frame orbit) : ElectionSPFiniteNetworkState :=
  electionSPSeriesFactorFiniteNative (electionRMTCyclicGammaCellListing
    (ordinaryTwoMarkListing vertices frame.val.fst.val.fst frame.val.fst.val.snd) frame.val.snd
    (permutationOrbitRepresentative (electionRMTSignedGammaReturnMatching permutation phase frame).slots orbit)) graph.val

noncomputable def electionRMTSignedGammaReturnedNativeExpansion {V : Type} (permutation : LabelIso V V)
    {degree : Nat} (phase : Fin degree×Bool) (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (codes : ElectionRMTSignedGammaReturnOrbit permutation phase frame→ElectionSPFiniteNetworkState) :=
  electionRMTGammaReturnedNativeExpansion (electionRMTCyclicGammaSlotListing frame.val.snd)
    (electionRMTSignedGammaReturnMatching permutation phase frame).slots
    (electionRMTSignedGammaReturnMatching permutation phase frame).exchange codes

def ElectionRMTSignedGammaReturnedNativeAccepted {V : Type} (permutation : LabelIso V V)
    {degree : Nat} (phase : Fin degree×Bool) (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (codes : ElectionRMTSignedGammaReturnOrbit permutation phase frame→ElectionSPFiniteNetworkState) : Prop :=
  ElectionRMTCyclicGammaNativeWordAccepted frame.val.snd (electionRMTSignedGammaReturnedNativeExpansion permutation phase frame codes)

/-- For EVERY equivariant physical Gamma family, ALL actual native slots
are the graph-free orbit expansion of the ONE returned GRAPH natives. -/
theorem election_rmt_return_product_ENTIRE_actual_signed_family_ALL_native_slots {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (family : {factors : ElectionRMTCyclicGammaGraphFamily frame.val.snd //
      ElectionRMTIndependentPhysicalGammaCovariance permutation phase frame.val frame.property.2 factors}) :
    electionRMTCyclicGammaFamilyFiniteNative
      (ordinaryTwoMarkListing vertices frame.val.fst.val.fst frame.val.fst.val.snd) frame.val.snd family.val=
      electionRMTSignedGammaReturnedNativeExpansion permutation phase frame
        (fun orbit => electionRMTSignedGammaReturnedGraphNative vertices permutation phase frame orbit
          ((electionRMTSignedGammaReturnedGraphFamilyLabels permutation phase frame).forward family orbit)) := by
  have expanded := election_rmt_return_product_ENTIRE_BACKWARD_ALL_slots_FULL_native
    (electionRMTCyclicGammaSlotListing frame.val.snd) (electionRMTSignedGammaReturnMatching permutation phase frame).slots
    (ElectionRMTCyclicGammaCell frame.val.snd) (electionRMTSignedGammaReturnMatching permutation phase frame).exchange
    (electionRMTSignedGammaReturnMatching permutation phase frame).privateLabels
    (electionRMTCyclicGammaCellListing (ordinaryTwoMarkListing vertices frame.val.fst.val.fst frame.val.fst.val.snd) frame.val.snd)
    ((electionRMTSignedGammaReturnedGraphFamilyLabels permutation phase frame).forward family)
  change electionRMTCyclicGammaFamilyFiniteNative _ frame.val.snd
    ((electionRMTSignedGammaReturnedGraphFamilyLabels permutation phase frame).backward
      ((electionRMTSignedGammaReturnedGraphFamilyLabels permutation phase frame).forward family)).val=_ at expanded
  rw [(electionRMTSignedGammaReturnedGraphFamilyLabels permutation phase frame).left_inverse family] at expanded
  exact expanded

/-- BOTH accepted physical signed-frame section / returned GRAPH product
maps. The only gate is acceptance of the COMPLETE expanded native word. -/
noncomputable def electionRMTSignedGammaAcceptedReturnedGraphLabels {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase) :
    LabelIso (ElectionRMTIndependentSignedPhysicalGammaSection permutation phase frame)
      {graphs : (orbit : ElectionRMTSignedGammaReturnOrbit permutation phase frame)→ElectionRMTSignedGammaReturnedGraph permutation phase frame orbit //
        ElectionRMTSignedGammaReturnedNativeAccepted permutation phase frame
          (fun orbit => electionRMTSignedGammaReturnedGraphNative vertices permutation phase frame orbit (graphs orbit))} :=
  (({
    forward := fun factorSection => ⟨⟨factorSection.val,factorSection.property.2⟩,factorSection.property.1⟩
    backward := fun family => ⟨family.val.val,⟨family.property,family.val.property⟩⟩
    left_inverse := fun _ => Subtype.ext rfl
    right_inverse := fun _ => Subtype.ext (Subtype.ext rfl) } :
      LabelIso (ElectionRMTIndependentSignedPhysicalGammaSection permutation phase frame)
        {family : {factors : ElectionRMTCyclicGammaGraphFamily frame.val.snd //
            ElectionRMTIndependentPhysicalGammaCovariance permutation phase frame.val frame.property.2 factors} //
          ElectionOriginalProperBlockCondition (electionRMTCyclicGammaGraphEvaluate frame.val.snd family.val)})).trans
    (restrictedLabelIso (electionRMTSignedGammaReturnedGraphFamilyLabels permutation phase frame)
      (fun family => ElectionOriginalProperBlockCondition (electionRMTCyclicGammaGraphEvaluate frame.val.snd family.val))
      (fun graphs => ElectionRMTSignedGammaReturnedNativeAccepted permutation phase frame
        (fun orbit => electionRMTSignedGammaReturnedGraphNative vertices permutation phase frame orbit (graphs orbit))) (fun family => by
          have finalGate := election_rmt_gamma_cells_ENTIRE_FINAL_original_graph_gate_IFF_COMPLETE_native_word_ONLY
            (ordinaryTwoMarkListing vertices frame.val.fst.val.fst frame.val.fst.val.snd) frame.val.snd family.val
          exact finalGate.trans (Iff.of_eq (congrArg (ElectionRMTCyclicGammaNativeWordAccepted frame.val.snd)
            (election_rmt_return_product_ENTIRE_actual_signed_family_ALL_native_slots vertices permutation phase frame family)))))

abbrev ElectionRMTSignedGammaReturnedNativeGraphProduct {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V)
    {degree : Nat} (phase : Fin degree×Bool) (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase) :=
  Sigma (fun codes : {codes : ElectionRMTSignedGammaReturnOrbit permutation phase frame→ElectionSPFiniteNetworkState //
      ElectionRMTSignedGammaReturnedNativeAccepted permutation phase frame codes} =>
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation phase frame)→
      {graph : ElectionRMTSignedGammaReturnedGraph permutation phase frame orbit //
        electionRMTSignedGammaReturnedGraphNative vertices permutation phase frame orbit graph=codes.val orbit})

/-- BOTH actual equivariant Gamma-section / COMPLETE native word SUM of
ONE independently returned irreducible GRAPH/native cell per slot-orbit maps.
No acceptance is applied to an individual returned graph or a word prefix. -/
noncomputable def electionRMTSignedGammaReturnedNativeGraphProductLabels {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase) :
    LabelIso (ElectionRMTIndependentSignedPhysicalGammaSection permutation phase frame)
      (ElectionRMTSignedGammaReturnedNativeGraphProduct vertices permutation phase frame) :=
  (electionRMTSignedGammaAcceptedReturnedGraphLabels vertices permutation phase frame).trans
    (electionSPFamilyNativeObservationLabels (electionRMTSignedGammaReturnedGraphNative vertices permutation phase frame)
      (ElectionRMTSignedGammaReturnedNativeAccepted permutation phase frame))

/-- FULL expanded native word is preserved by the forward returned
GRAPH/native product map, including COMPLETE closing Gamma ONCE. -/
theorem election_rmt_return_product_ENTIRE_SECTION_FORWARD_FULL_native_word {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (factorSection : ElectionRMTIndependentSignedPhysicalGammaSection permutation phase frame) :
    let data := (electionRMTSignedGammaReturnedNativeGraphProductLabels vertices permutation phase frame).forward factorSection
    electionRMTCyclicGammaNativeWordResult frame.val.snd
      (electionRMTSignedGammaReturnedNativeExpansion permutation phase frame data.fst.val)=
      electionRMTIndependentPhysicalGammaNativeWordResult vertices frame.val factorSection.val := by
  exact (congrArg (electionRMTCyclicGammaNativeWordResult frame.val.snd)
    (election_rmt_return_product_ENTIRE_actual_signed_family_ALL_native_slots vertices permutation phase frame
      ⟨factorSection.val,factorSection.property.2⟩)).symm

/-- BOTH ENTIRE original signed fixed SOURCE / independent physical frame
and returned actual GRAPH/native product maps at every genuine degree. -/
noncomputable def electionRMTSignedSourceReturnedNativeGraphProductLabels {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) (phase : Fin degree×Bool) :
    LabelIso (ElectionRMTCompensatedFixedRSource vertices permutation degree phase)
      (Sigma (fun frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase =>
        ElectionRMTSignedGammaReturnedNativeGraphProduct vertices permutation phase frame)) :=
  (electionRMTIndependentSignedPhysicalGammaSourceSectionLabels vertices permutation degree phase).trans
    (fiberwiseLabelIso (electionRMTSignedGammaReturnedNativeGraphProductLabels vertices permutation phase))

theorem election_rmt_return_product_ENTIRE_SOURCE_FORWARD_FULL_native_word {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (source : ElectionRMTCompensatedFixedRSource vertices permutation degree phase) :
    let data := (electionRMTSignedSourceReturnedNativeGraphProductLabels vertices permutation degree phase).forward source
    electionRMTCyclicGammaNativeWordResult data.fst.val.snd
      (electionRMTSignedGammaReturnedNativeExpansion permutation phase data.fst data.snd.fst.val)=
      some (electionRMTSignedDegreeSourceWholeNative vertices source.val) := by
  exact (election_rmt_return_product_ENTIRE_SECTION_FORWARD_FULL_native_word vertices permutation phase _ _).trans
    (election_rmt_signed_frame_ENTIRE_fixed_SOURCE_FORWARD_FULL_native_word vertices permutation phase source)

theorem election_rmt_return_product_ENTIRE_SOURCE_BACKWARD_FULL_native_word {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (data : Sigma (fun frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase =>
      ElectionRMTSignedGammaReturnedNativeGraphProduct vertices permutation phase frame)) :
    electionRMTCyclicGammaNativeWordResult data.fst.val.snd
      (electionRMTSignedGammaReturnedNativeExpansion permutation phase data.fst data.snd.fst.val)=
      some (electionRMTSignedDegreeSourceWholeNative vertices
        ((electionRMTSignedSourceReturnedNativeGraphProductLabels vertices permutation degree phase).backward data).val) := by
  have forward := election_rmt_return_product_ENTIRE_SOURCE_FORWARD_FULL_native_word vertices permutation phase
    ((electionRMTSignedSourceReturnedNativeGraphProductLabels vertices permutation degree phase).backward data)
  dsimp only at forward ⊢
  rw [(electionRMTSignedSourceReturnedNativeGraphProductLabels vertices permutation degree phase).right_inverse data] at forward
  exact forward

noncomputable def electionRMTSignedGammaReturnOrbitListing {V : Type} (permutation : LabelIso V V)
    {degree : Nat} (phase : Fin degree×Bool) (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase) :
    FiniteListing (ElectionRMTSignedGammaReturnOrbit permutation phase frame) :=
  permutationOrbitListing (electionRMTCyclicGammaSlotListing frame.val.snd) (electionRMTSignedGammaReturnMatching permutation phase frame).slots

noncomputable def electionRMTSignedGammaReturnedGraphListing {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V)
    {degree : Nat} (phase : Fin degree×Bool) (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation phase frame) : FiniteListing (ElectionRMTSignedGammaReturnedGraph permutation phase frame orbit) :=
  electionRMTGammaActualReturnedGraphListing (electionRMTCyclicGammaSlotListing frame.val.snd)
    (electionRMTSignedGammaReturnMatching permutation phase frame).slots (ElectionRMTCyclicGammaCell frame.val.snd)
    (electionRMTSignedGammaReturnMatching permutation phase frame).exchange
    (electionRMTSignedGammaReturnMatching permutation phase frame).privateLabels
    (electionRMTCyclicGammaCellListing (ordinaryTwoMarkListing vertices frame.val.fst.val.fst frame.val.fst.val.snd) frame.val.snd) orbit

noncomputable def electionRMTSignedGammaAcceptedReturnedNativeListing {V : Type} (permutation : LabelIso V V)
    {degree : Nat} (phase : Fin degree×Bool) (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase) :
    FiniteListing {codes : ElectionRMTSignedGammaReturnOrbit permutation phase frame→ElectionSPFiniteNetworkState //
      ElectionRMTSignedGammaReturnedNativeAccepted permutation phase frame codes} :=
  subtypeListing (generalPiListing (electionRMTSignedGammaReturnOrbitListing permutation phase frame)
    (fun _ => electionSPFiniteGeneratedStateListing)) (ElectionRMTSignedGammaReturnedNativeAccepted permutation phase frame)

noncomputable def electionRMTSignedGammaReturnedGraphNativeCellListing {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V)
    {degree : Nat} (phase : Fin degree×Bool) (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation phase frame) (state : ElectionSPFiniteNetworkState) :
    FiniteListing {graph : ElectionRMTSignedGammaReturnedGraph permutation phase frame orbit //
      electionRMTSignedGammaReturnedGraphNative vertices permutation phase frame orbit graph=state} :=
  subtypeListing (electionRMTSignedGammaReturnedGraphListing vertices permutation phase frame orbit)
    (fun graph => electionRMTSignedGammaReturnedGraphNative vertices permutation phase frame orbit graph=state)

/-- EACH independently fixed signed frame has the exact COMPLETE native
word SUM of ONE actual returned irreducible GRAPH/native cell PRODUCT. -/
theorem election_rmt_return_product_ENTIRE_signed_FRAME_IS_native_WORD_SUM_SINGLE_return_GRAPH_PRODUCT {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase) :
    finiteCardinality ⟨electionRMTIndependentSignedPhysicalGammaSectionListing vertices permutation phase frame⟩=
      ((electionRMTSignedGammaAcceptedReturnedNativeListing permutation phase frame).elements.map (fun codes =>
        ((electionRMTSignedGammaReturnOrbitListing permutation phase frame).elements.map (fun orbit =>
          finiteCardinality ⟨electionRMTSignedGammaReturnedGraphNativeCellListing vertices permutation phase frame orbit (codes.val orbit)⟩)).prod)).sum := by
  let target := sigmaListing (electionRMTSignedGammaAcceptedReturnedNativeListing permutation phase frame) (fun codes =>
    generalPiListing (electionRMTSignedGammaReturnOrbitListing permutation phase frame)
      (fun orbit => electionRMTSignedGammaReturnedGraphNativeCellListing vertices permutation phase frame orbit (codes.val orbit)))
  let labels := electionRMTSignedGammaReturnedNativeGraphProductLabels vertices permutation phase frame
  refine (cardinality_bijection _ ⟨target⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse).trans ?_
  rw [cardinality_sigma (electionRMTSignedGammaAcceptedReturnedNativeListing permutation phase frame) (fun codes =>
    ⟨generalPiListing (electionRMTSignedGammaReturnOrbitListing permutation phase frame)
      (fun orbit => electionRMTSignedGammaReturnedGraphNativeCellListing vertices permutation phase frame orbit (codes.val orbit))⟩)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro codes _
  exact cardinality_pi_general (electionRMTSignedGammaReturnOrbitListing permutation phase frame)
    (fun orbit => ⟨electionRMTSignedGammaReturnedGraphNativeCellListing vertices permutation phase frame orbit (codes.val orbit)⟩) _

/-- ENTIRE original signed fixed SOURCE count, at ALL actual orders,
independent physical frames/COMPLETE native words/SINGLE returned GRAPH cells.
Closing Gamma/empty Q/private populations/real flags/sole final gate all remain. -/
theorem election_rmt_return_product_ENTIRE_original_SIGNED_SOURCE_IS_FRAME_WORD_SUM_SINGLE_GRAPH_PRODUCT {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) (phase : Fin degree×Bool) :
    finiteCardinality ⟨electionRMTCompensatedFixedRSourceListing vertices permutation degree phase⟩=
      ((electionRMTIndependentSignedPhysicalGammaFrameListing vertices permutation degree phase).elements.map (fun frame =>
        ((electionRMTSignedGammaAcceptedReturnedNativeListing permutation phase frame).elements.map (fun codes =>
          ((electionRMTSignedGammaReturnOrbitListing permutation phase frame).elements.map (fun orbit =>
            finiteCardinality ⟨electionRMTSignedGammaReturnedGraphNativeCellListing vertices permutation phase frame orbit (codes.val orbit)⟩)).prod)).sum)).sum := by
  exact (election_rmt_signed_frame_ENTIRE_original_SIGNED_SOURCE_IS_independent_FRAME_SECTION_SUM vertices permutation degree phase).trans
    (congrArg List.sum (List.map_congr_left (fun frame _ =>
      election_rmt_return_product_ENTIRE_signed_FRAME_IS_native_WORD_SUM_SINGLE_return_GRAPH_PRODUCT vertices permutation phase frame)))

theorem election_rmt_return_product_ENTIRE_embedding_index_equality {U : Type}
    (frame : ElectionRMTCyclicGammaFrame U) {i j : ElectionRMTCyclicGammaSlot frame} (same : i=j)
    (v : Sum (Fin 2) (ElectionRMTCyclicGammaCell frame i)) :
    electionRMTCyclicGammaEmbedding frame j
      ((electionSPPhysicalPoleActionLabels false (fiberEqualityLabels (ElectionRMTCyclicGammaCell frame) same)).forward v)=
      electionRMTCyclicGammaEmbedding frame i v := by
  cases same
  cases v <;> rfl

/-- Accumulated signed cell coordinates follow the ORIGINAL whole map
at EVERY step and EVERY vertex, including both local poles. -/
theorem election_rmt_return_product_ENTIRE_ALL_power_physical_coordinates {U : Type}
    (frame : ElectionRMTCyclicGammaFrame U) (whole : LabelIso (Sum (Fin 2) U) (Sum (Fin 2) U))
    (matching : ElectionRMTCyclicGammaPhysicalMatching frame frame whole) (n : Nat)
    (i : ElectionRMTCyclicGammaSlot frame) (v : Sum (Fin 2) (ElectionRMTCyclicGammaCell frame i)) :
    (whole.power n).forward (electionRMTCyclicGammaEmbedding frame i v)=
      electionRMTCyclicGammaEmbedding frame ((matching.slots.power n).forward i)
        ((electionSPPhysicalPoleActionLabels (electionRMTGammaPowerPoleParity matching.slots matching.exchange n i)
          (electionRMTGammaPowerPrivateLabels matching.slots (ElectionRMTCyclicGammaCell frame) matching.privateLabels n i)).forward v) := by
  induction n with
  | zero =>
    have same : (electionSPPhysicalPoleActionLabels false (LabelIso.identity (ElectionRMTCyclicGammaCell frame i))).forward v=v := by cases v <;> rfl
    exact congrArg (electionRMTCyclicGammaEmbedding frame i) same.symm
  | succ n ih =>
    change whole.forward ((whole.power n).forward (electionRMTCyclicGammaEmbedding frame i v))=_
    rw [ih]
    exact (matching.compatible ((matching.slots.power n).forward i) _).trans
      (congrArg (electionRMTCyclicGammaEmbedding frame ((matching.slots.power (n+1)).forward i))
        (congrArg (fun labels => labels.forward v)
          (election_sp_monodromy_ENTIRE_pole_action_comp (electionRMTGammaPowerPoleParity matching.slots matching.exchange n i)
            (matching.exchange ((matching.slots.power n).forward i))
            (electionRMTGammaPowerPrivateLabels matching.slots (ElectionRMTCyclicGammaCell frame) matching.privateLabels n i)
            (matching.privateLabels ((matching.slots.power n).forward i)))))

/-- The actual orbit return, with its accumulated private map and pole
parity, is the WHOLE original map raised to the actual slot period. -/
theorem election_rmt_return_product_ENTIRE_return_IS_actual_WHOLE_power {U : Type}
    (frame : ElectionRMTCyclicGammaFrame U) (whole : LabelIso (Sum (Fin 2) U) (Sum (Fin 2) U))
    (matching : ElectionRMTCyclicGammaPhysicalMatching frame frame whole)
    (orbit : PermutationOrbit matching.slots)
    (v : Sum (Fin 2) (ElectionRMTCyclicGammaCell frame (permutationOrbitRepresentative matching.slots orbit))) :
    (whole.power (finiteOrbitPeriod (electionRMTCyclicGammaSlotListing frame) matching.slots orbit)).forward
      (electionRMTCyclicGammaEmbedding frame (permutationOrbitRepresentative matching.slots orbit) v)=
      electionRMTCyclicGammaEmbedding frame (permutationOrbitRepresentative matching.slots orbit)
        ((electionSPPhysicalPoleActionLabels
          (electionRMTGammaOrbitReturnPoleParity (electionRMTCyclicGammaSlotListing frame) matching.slots matching.exchange orbit)
          (electionRMTGammaOrbitReturnPrivateLabels (electionRMTCyclicGammaSlotListing frame) matching.slots
            (ElectionRMTCyclicGammaCell frame) matching.privateLabels orbit)).forward v) := by
  have power := election_rmt_return_product_ENTIRE_ALL_power_physical_coordinates frame whole matching
    (finiteOrbitPeriod (electionRMTCyclicGammaSlotListing frame) matching.slots orbit) (permutationOrbitRepresentative matching.slots orbit) v
  refine power.trans ?_
  rw [electionRMTGammaOrbitReturnPrivateLabels,election_rmt_actual_matching_ENTIRE_local_pole_action_then_relabel]
  exact (election_rmt_return_product_ENTIRE_embedding_index_equality frame
    (finite_orbit_period_exact (electionRMTCyclicGammaSlotListing frame) matching.slots orbit).2.1 _).symm

/-- Genuine return on EVERY ORIGINAL physical vertex of each returned
Gamma, including its poles: it is literally sigma to the actual orbit period. -/
theorem election_rmt_return_product_ENTIRE_signed_return_IS_original_physical_sigma_POWER {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation phase frame)
    (v : Sum (Fin 2) (ElectionRMTCyclicGammaCell frame.val.snd
      (permutationOrbitRepresentative (electionRMTSignedGammaReturnMatching permutation phase frame).slots orbit))) :
    let matching := electionRMTSignedGammaReturnMatching permutation phase frame
    let period := finiteOrbitPeriod (electionRMTCyclicGammaSlotListing frame.val.snd) matching.slots orbit
    let reference := (electionPhysicalReferenceLabels frame.val.fst.val.fst frame.val.fst.val.snd frame.val.fst.property).symm
    (permutation.power period).forward
      (reference.forward (electionRMTCyclicGammaEmbedding frame.val.snd (permutationOrbitRepresentative matching.slots orbit) v))=
      reference.forward (electionRMTCyclicGammaEmbedding frame.val.snd (permutationOrbitRepresentative matching.slots orbit)
        ((electionSPPhysicalPoleActionLabels
          (electionRMTGammaOrbitReturnPoleParity (electionRMTCyclicGammaSlotListing frame.val.snd) matching.slots matching.exchange orbit)
          (electionRMTGammaOrbitReturnPrivateLabels (electionRMTCyclicGammaSlotListing frame.val.snd) matching.slots
            (ElectionRMTCyclicGammaCell frame.val.snd) matching.privateLabels orbit)).forward v)) := by
  dsimp only
  let matching := electionRMTSignedGammaReturnMatching permutation phase frame
  let reference := electionPhysicalReferenceLabels frame.val.fst.val.fst frame.val.fst.val.snd frame.val.fst.property
  let whole := electionRMTIndependentPhysicalGammaWholeLabels frame.val frame.val permutation
  have commutes : ∀ x,reference.symm.forward (whole.forward x)=permutation.forward (reference.symm.forward x) := by
    intro x
    change reference.backward (reference.forward (permutation.forward (reference.backward x)))=_
    rw [reference.left_inverse]
    rfl
  exact (election_conjugacy_ENTIRE_original_vertex_power reference.symm whole permutation commutes _ _).symm.trans
    (congrArg reference.backward (election_rmt_return_product_ENTIRE_return_IS_actual_WHOLE_power frame.val.snd whole matching orbit v))

/-- Genuine unfuelled Gamma column on the ACTUAL returned private
permutation and accumulated pole parity of one physical slot orbit. -/
noncomputable def electionRMTSignedReturnedGammaNumericCellCount {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation phase frame) (state : ElectionSPFiniteNetworkState) : Nat :=
  let matching := electionRMTSignedGammaReturnMatching permutation phase frame
  let indices := electionRMTCyclicGammaSlotListing frame.val.snd
  let points := electionRMTCyclicGammaCellListing
    (ordinaryTwoMarkListing vertices frame.val.fst.val.fst frame.val.fst.val.snd) frame.val.snd
    (permutationOrbitRepresentative matching.slots orbit)
  electionSPNumericGammaEvaluator
    (actualPermutationNumericProfile points (electionRMTGammaOrbitReturnPrivateLabels indices matching.slots
      (ElectionRMTCyclicGammaCell frame.val.snd) matching.privateLabels orbit))
    (electionRMTGammaOrbitReturnPoleParity indices matching.slots matching.exchange orbit) state

/-- Every SINGLE returned irreducible GRAPH/native cell is exactly the
protected unfuelled numeric Gamma evaluator, on its genuine return profile.
Real pole flags/empty Q cases and actual graph-fixedness remain in the stock. -/
theorem election_rmt_return_product_ENTIRE_actual_return_GRAPH_native_cell_IS_unfuelled_Gamma {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation phase frame) (state : ElectionSPFiniteNetworkState) :
    finiteCardinality ⟨electionRMTSignedGammaReturnedGraphNativeCellListing vertices permutation phase frame orbit state⟩=
      electionRMTSignedReturnedGammaNumericCellCount vertices permutation phase frame orbit state := by
  let matching := electionRMTSignedGammaReturnMatching permutation phase frame
  let indices := electionRMTCyclicGammaSlotListing frame.val.snd
  let points := electionRMTCyclicGammaCellListing
    (ordinaryTwoMarkListing vertices frame.val.fst.val.fst frame.val.fst.val.snd) frame.val.snd
    (permutationOrbitRepresentative matching.slots orbit)
  let returnMap := electionRMTGammaOrbitReturnPrivateLabels indices matching.slots (ElectionRMTCyclicGammaCell frame.val.snd) matching.privateLabels orbit
  let parity := electionRMTGammaOrbitReturnPoleParity indices matching.slots matching.exchange orbit
  let target := subtypeListing (electionSPActualGammaFixedGraphListing points returnMap parity)
    (fun factor => electionOriginalBlockFiniteCode factor.val.val (Sum.inl 0) (Sum.inl 1)=state.val)
  let codec : LabelIso {graph : ElectionRMTSignedGammaReturnedGraph permutation phase frame orbit //
      electionRMTSignedGammaReturnedGraphNative vertices permutation phase frame orbit graph=state}
      {graph : ElectionSPActualReturnedIrreducibleFactor returnMap parity //
        electionOriginalBlockFiniteCode graph.val.val (Sum.inl 0) (Sum.inl 1)=state.val} := {
    forward := fun point => ⟨point.val,congrArg Subtype.val point.property⟩
    backward := fun point => ⟨point.val,Subtype.ext point.property⟩
    left_inverse := fun _ => Subtype.ext rfl
    right_inverse := fun _ => Subtype.ext rfl }
  exact (cardinality_bijection _ ⟨target⟩ codec.forward codec.backward codec.left_inverse codec.right_inverse).trans
    (election_sp_unfuelled_ENTIRE_original_physical_Gamma_count points returnMap parity state)

/-- ALL-order original signed SOURCE count with genuine unfuelled Gamma
columns: independent physical fixed frames, COMPLETE final native word,
ONE numeric column at each actual returned private profile/pole parity. -/
theorem election_rmt_return_product_ENTIRE_original_SIGNED_SOURCE_IS_actual_FRAME_WORD_SUM_unfuelled_Gamma_PRODUCT {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) (phase : Fin degree×Bool) :
    finiteCardinality ⟨electionRMTCompensatedFixedRSourceListing vertices permutation degree phase⟩=
      ((electionRMTIndependentSignedPhysicalGammaFrameListing vertices permutation degree phase).elements.map (fun frame =>
        ((electionRMTSignedGammaAcceptedReturnedNativeListing permutation phase frame).elements.map (fun codes =>
          ((electionRMTSignedGammaReturnOrbitListing permutation phase frame).elements.map (fun orbit =>
            electionRMTSignedReturnedGammaNumericCellCount vertices permutation phase frame orbit (codes.val orbit))).prod)).sum)).sum := by
  refine (election_rmt_return_product_ENTIRE_original_SIGNED_SOURCE_IS_FRAME_WORD_SUM_SINGLE_GRAPH_PRODUCT vertices permutation degree phase).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro frame _
  apply congrArg List.sum
  apply List.map_congr_left
  intro codes _
  apply congrArg List.prod
  apply List.map_congr_left
  intro orbit _
  exact election_rmt_return_product_ENTIRE_actual_return_GRAPH_native_cell_IS_unfuelled_Gamma vertices permutation phase frame orbit (codes.val orbit)

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- A complete cyclic physical placement includes the closing cell at
position ZERO and the alternating original open cells/joints after it. -/
structure ElectionRMTCyclicWholePlacement (U : Type) (joints : Nat) where
  place : U→Fin (2*joints+2)
  joint : Fin joints→U
  joint_iff : ∀ v j,(place v).val=2*j.val+2 ↔ v=joint j

noncomputable def electionRMTPositiveAllocationFlatLabels (U : Type) :
    LabelIso {allocation : ElectionSPOrderedSeriesAllocation U // 2≤(electionSPSeriesAllocationIndexWord allocation).length}
      (Sigma (fun n : {n : Nat // 0<n} => ElectionSPFlatSeriesPlacement U n.val)) :=
  (restrictedLabelIso (electionSPSeriesAllocationFlatLabels U)
    (fun allocation => 2≤(electionSPSeriesAllocationIndexWord allocation).length)
    (fun p => 0<p.fst) (fun allocation => by
      have count := election_sp_flat_allocation_ENTIRE_factor_count_literal_positions allocation
      change 2≤(electionSPSeriesAllocationIndexWord allocation).length ↔ 0<(electionSPSeriesAllocationFlat allocation).fst
      omega)).trans {
        forward := fun p => ⟨⟨p.val.fst,p.property⟩,p.val.snd⟩
        backward := fun p => ⟨⟨p.fst.val,p.snd⟩,p.fst.property⟩
        left_inverse := fun _ => rfl
        right_inverse := fun _ => rfl }

/-- BOTH original independent cyclic frame/selected flat placement maps.
The positive joint count is DERIVED from the original TWO-open-slot clause. -/
noncomputable def electionRMTCyclicFrameSelectedFlatLabels (U : Type) :
    LabelIso (ElectionRMTCyclicGammaFrame U)
      (Sigma (fun n : {n : Nat // 0<n} =>
        Sigma (fun selected : {P : U→Prop // ∃ v,P v} => ElectionSPFlatSeriesPlacement {v : U // selected.val v} n.val))) where
  forward frame :=
    let flat := (electionRMTPositiveAllocationFlatLabels _).forward frame.snd
    ⟨flat.fst,⟨frame.fst,flat.snd⟩⟩
  backward data := ⟨data.snd.fst,(electionRMTPositiveAllocationFlatLabels _).backward ⟨data.fst,data.snd.snd⟩⟩
  left_inverse frame := by
    exact congrArg (fun allocation => (⟨frame.fst,allocation⟩ : ElectionRMTCyclicGammaFrame U))
      ((electionRMTPositiveAllocationFlatLabels _).left_inverse frame.snd)
  right_inverse data := by
    rcases data with ⟨n,selected,placement⟩
    exact congrArg (fun flat => (⟨flat.fst,⟨selected,flat.snd⟩⟩ :
      Sigma (fun n : {n : Nat // 0<n} =>
        Sigma (fun selected : {P : U→Prop // ∃ v,P v} => ElectionSPFlatSeriesPlacement {v : U // selected.val v} n.val))))
      ((electionRMTPositiveAllocationFlatLabels _).right_inverse ⟨n,placement⟩)

noncomputable def electionRMTCyclicSelectedPlacementWhole {U : Type} {n : Nat}
    (selected : {P : U→Prop // ∃ v,P v}) (p : ElectionSPFlatSeriesPlacement {v : U // selected.val v} n) :
    ElectionRMTCyclicWholePlacement U n where
  place v := if inside : selected.val v then ⟨(p.place ⟨v,inside⟩).val+1,by have bound := (p.place ⟨v,inside⟩).isLt;omega⟩ else ⟨0,by omega⟩
  joint j := (p.joint j).val
  joint_iff v j := by
    by_cases inside : selected.val v
    · simp only [dite_eq_left inside]
      constructor
      · intro coordinate
        have same : (p.place ⟨v,inside⟩).val=2*j.val+1 := by omega
        exact congrArg Subtype.val ((p.joint_iff ⟨v,inside⟩ j).mp same)
      · intro same
        have coordinate := (p.joint_iff ⟨v,inside⟩ j).mpr (Subtype.ext same)
        omega
    · simp only [dite_eq_right inside]
      constructor
      · intro coordinate;omega
      · intro same
        exact False.elim (inside (same ▸ (p.joint j).property))

def electionRMTCyclicWholePlacementSelected {U : Type} {n : Nat} (positive : 0<n)
    (p : ElectionRMTCyclicWholePlacement U n) : {P : U→Prop // ∃ v,P v} :=
  ⟨fun v => (p.place v).val≠0,⟨p.joint ⟨0,positive⟩,by
    have coordinate := (p.joint_iff (p.joint ⟨0,positive⟩) ⟨0,positive⟩).mpr rfl
    change (p.place (p.joint ⟨0,positive⟩)).val=2*0+2 at coordinate
    omega⟩⟩

def electionRMTCyclicWholeSelectedPlacement {U : Type} {n : Nat} (positive : 0<n)
    (p : ElectionRMTCyclicWholePlacement U n) :
    ElectionSPFlatSeriesPlacement {v : U // (electionRMTCyclicWholePlacementSelected positive p).val v} n where
  place v := ⟨(p.place v.val).val-1,by have bound := (p.place v.val).isLt;have nonzero := v.property;change (p.place v.val).val≠0 at nonzero;omega⟩
  joint j := ⟨p.joint j,by have coordinate := (p.joint_iff (p.joint j) j).mpr rfl;change (p.place (p.joint j)).val=2*j.val+2 at coordinate;change (p.place (p.joint j)).val≠0;omega⟩
  joint_iff v j := by
    constructor
    · intro coordinate
      apply Subtype.ext
      apply (p.joint_iff v.val j).mp
      have nonzero := v.property
      change (p.place v.val).val≠0 at nonzero
      change (p.place v.val).val-1=2*j.val+1 at coordinate
      omega
    · intro same
      have coordinate := (p.joint_iff v.val j).mpr (congrArg Subtype.val same)
      change (p.place v.val).val-1=2*j.val+1
      omega

theorem election_rmt_word_owner_ENTIRE_whole_placement_ext {U : Type} {n : Nat}
    (a b : ElectionRMTCyclicWholePlacement U n) (place : a.place=b.place) (joint : a.joint=b.joint) : a=b := by
  cases a
  cases b
  cases place
  cases joint
  rfl

theorem election_rmt_word_owner_ENTIRE_selected_placement_ext {U : Type} {n : Nat}
    (a b : Sigma (fun selected : {P : U→Prop // ∃ v,P v} => ElectionSPFlatSeriesPlacement {v : U // selected.val v} n))
    (selected : a.fst=b.fst)
    (place : ∀ v (first : a.fst.val v) (second : b.fst.val v),(a.snd.place ⟨v,first⟩).val=(b.snd.place ⟨v,second⟩).val)
    (joint : ∀ j,(a.snd.joint j).val=(b.snd.joint j).val) : a=b := by
  rcases a with ⟨selectedA,a⟩
  rcases b with ⟨selectedB,b⟩
  change selectedA=selectedB at selected
  cases selected
  apply congrArg (Sigma.mk selectedA)
  apply election_sp_flat_allocation_ENTIRE_placement_ext
  · funext v
    exact Fin.ext (place v.val v.property v.property)
  · funext j
    exact Subtype.ext (joint j)

/-- BOTH selected/open plus complementary/closing allocation maps join to
ONE full-pool cyclic placement. No graph or desired grammar is supplied. -/
noncomputable def electionRMTCyclicWholePlacementLabels (U : Type) (n : Nat) (positive : 0<n) :
    LabelIso (Sigma (fun selected : {P : U→Prop // ∃ v,P v} => ElectionSPFlatSeriesPlacement {v : U // selected.val v} n))
      (ElectionRMTCyclicWholePlacement U n) where
  forward p := electionRMTCyclicSelectedPlacementWhole p.fst p.snd
  backward p := ⟨electionRMTCyclicWholePlacementSelected positive p,electionRMTCyclicWholeSelectedPlacement positive p⟩
  left_inverse p := by
    apply election_rmt_word_owner_ENTIRE_selected_placement_ext
    · apply Subtype.ext
      funext v
      apply propext
      by_cases inside : p.fst.val v
      · simp [electionRMTCyclicWholePlacementSelected,electionRMTCyclicSelectedPlacementWhole,inside]
      · simp [electionRMTCyclicWholePlacementSelected,electionRMTCyclicSelectedPlacementWhole,inside]
    · intro v first second
      change ((electionRMTCyclicSelectedPlacementWhole p.fst p.snd).place v).val-1=(p.snd.place ⟨v,second⟩).val
      simp only [electionRMTCyclicSelectedPlacementWhole,dite_eq_left second]
      omega
    · intro j
      rfl
  right_inverse p := by
    apply election_rmt_word_owner_ENTIRE_whole_placement_ext
    · funext v
      apply Fin.ext
      dsimp only [electionRMTCyclicSelectedPlacementWhole,electionRMTCyclicWholePlacementSelected,
        electionRMTCyclicWholeSelectedPlacement]
      split <;> dsimp only <;> omega
    · rfl

/-- BOTH independent cyclic frame / full-pool cyclic placement maps. -/
noncomputable def electionRMTCyclicFrameWholePlacementLabels (U : Type) :
    LabelIso (ElectionRMTCyclicGammaFrame U)
      (Sigma (fun n : {n : Nat // 0<n} => ElectionRMTCyclicWholePlacement U n.val)) :=
  (electionRMTCyclicFrameSelectedFlatLabels U).trans
    (fiberwiseLabelIso (fun n => electionRMTCyclicWholePlacementLabels U n.val n.property))

/-- Distinct ordered whole-pool joints and one owner for EVERY other
private vertex. Owner ZERO is COMPLETE closing Gamma, possibly empty. -/
structure ElectionRMTCyclicWholeJointOwner (U : Type) (joints : Nat) where
  joint : Fin joints→U
  joint_injective : ∀ i j,joint i=joint j→i=j
  owner : {v : U // ∀ j,v≠joint j}→Fin (joints+2)

theorem election_rmt_word_owner_ENTIRE_whole_placement_joints_injective {U : Type} {n : Nat}
    (p : ElectionRMTCyclicWholePlacement U n) (i j : Fin n) (same : p.joint i=p.joint j) : i=j := by
  have first := (p.joint_iff (p.joint i) i).mpr rfl
  have second := (p.joint_iff (p.joint j) j).mpr rfl
  have values := congrArg (fun v => (p.place v).val) same
  exact Fin.ext (by omega)

theorem election_rmt_word_owner_ENTIRE_remaining_position_ZERO_or_ODD {U : Type} {n : Nat}
    (p : ElectionRMTCyclicWholePlacement U n) (v : {v : U // ∀ j,v≠p.joint j}) :
    (p.place v.val).val=0 ∨ (p.place v.val).val%2=1 := by
  by_cases zero : (p.place v.val).val=0
  · exact Or.inl zero
  · by_cases odd : (p.place v.val).val%2=1
    · exact Or.inr odd
    · have even : (p.place v.val).val%2=0 := by omega
      let j : Fin n := ⟨(p.place v.val).val/2-1,by have bound := (p.place v.val).isLt;omega⟩
      have coordinate : (p.place v.val).val=2*j.val+2 := by dsimp [j];omega
      exact False.elim (v.property j ((p.joint_iff v.val j).mp coordinate))

def electionRMTCyclicPlacementJointOwner {U : Type} {n : Nat} (p : ElectionRMTCyclicWholePlacement U n) :
    ElectionRMTCyclicWholeJointOwner U n where
  joint := p.joint
  joint_injective := election_rmt_word_owner_ENTIRE_whole_placement_joints_injective p
  owner v := ⟨((p.place v.val).val+1)/2,by have bound := (p.place v.val).isLt;omega⟩

noncomputable def electionRMTCyclicJointOwnerPlace {U : Type} {n : Nat} (data : ElectionRMTCyclicWholeJointOwner U n)
    (v : U) : Fin (2*n+2) :=
  if atJoint : ∃ j,v=data.joint j then ⟨2*(Classical.choose atJoint).val+2,by have bound := (Classical.choose atJoint).isLt;omega⟩
  else
    let owner := data.owner ⟨v,fun j same => atJoint ⟨j,same⟩⟩
    ⟨if owner.val=0 then 0 else 2*owner.val-1,by have bound := owner.isLt;split <;> omega⟩

noncomputable def electionRMTCyclicJointOwnerPlacement {U : Type} {n : Nat} (data : ElectionRMTCyclicWholeJointOwner U n) :
    ElectionRMTCyclicWholePlacement U n where
  place := electionRMTCyclicJointOwnerPlace data
  joint := data.joint
  joint_iff v j := by
    by_cases atJoint : ∃ i,v=data.joint i
    · have chosen := Classical.choose_spec atJoint
      have index : (Classical.choose atJoint)=j ↔ v=data.joint j :=
        ⟨fun same => chosen.trans (congrArg data.joint same),fun same => data.joint_injective _ _ (chosen.symm.trans same)⟩
      simp only [electionRMTCyclicJointOwnerPlace,dite_eq_left atJoint]
      constructor
      · intro coordinate
        exact index.mp (Fin.ext (by omega))
      · intro same
        exact congrArg (fun i : Fin n => 2*i.val+2) (index.mpr same)
    · simp only [electionRMTCyclicJointOwnerPlace,dite_eq_right atJoint]
      constructor
      · intro coordinate
        split at coordinate <;> omega
      · intro same
        exact False.elim (atJoint ⟨j,same⟩)

theorem election_rmt_word_owner_ENTIRE_whole_placement_roundtrip {U : Type} {n : Nat}
    (p : ElectionRMTCyclicWholePlacement U n) :
    electionRMTCyclicJointOwnerPlacement (electionRMTCyclicPlacementJointOwner p)=p := by
  apply election_rmt_word_owner_ENTIRE_whole_placement_ext
  · funext v
    apply Fin.ext
    by_cases atJoint : ∃ j,v=p.joint j
    · have first := ((electionRMTCyclicJointOwnerPlacement (electionRMTCyclicPlacementJointOwner p)).joint_iff
        v (Classical.choose atJoint)).mpr (Classical.choose_spec atJoint)
      have second := (p.joint_iff v (Classical.choose atJoint)).mpr (Classical.choose_spec atJoint)
      exact first.trans second.symm
    · have parity := election_rmt_word_owner_ENTIRE_remaining_position_ZERO_or_ODD p ⟨v,fun j same => atJoint ⟨j,same⟩⟩
      change (electionRMTCyclicJointOwnerPlace (electionRMTCyclicPlacementJointOwner p) v).val=(p.place v).val
      unfold electionRMTCyclicPlacementJointOwner
      simp only [electionRMTCyclicJointOwnerPlace,dite_eq_right atJoint]
      change (if ((p.place v).val+1)/2=0 then 0 else 2*(((p.place v).val+1)/2)-1)=(p.place v).val
      change (p.place v).val=0 ∨ (p.place v).val%2=1 at parity
      split <;> omega
  · rfl

theorem election_rmt_word_owner_ENTIRE_whole_joint_owner_roundtrip {U : Type} {n : Nat}
    (data : ElectionRMTCyclicWholeJointOwner U n) :
    electionRMTCyclicPlacementJointOwner (electionRMTCyclicJointOwnerPlacement data)=data := by
  have ownerEqual : (electionRMTCyclicPlacementJointOwner (electionRMTCyclicJointOwnerPlacement data)).owner=data.owner := by
    funext v
    apply Fin.ext
    have outside : ¬∃ j,v.val=data.joint j := fun ⟨j,same⟩ => v.property j same
    change ((electionRMTCyclicJointOwnerPlace data v.val).val+1)/2=(data.owner v).val
    simp only [electionRMTCyclicJointOwnerPlace,dite_eq_right outside]
    change ((if (data.owner v).val=0 then 0 else 2*(data.owner v).val-1)+1)/2=(data.owner v).val
    split <;> omega
  cases data
  unfold electionRMTCyclicPlacementJointOwner
  congr 1

/-- BOTH full-pool cyclic placement / actual joint and ALL remaining
private-owner maps. All closing/open populations remain independent. -/
noncomputable def electionRMTCyclicWholePlacementJointOwnerLabels (U : Type) (n : Nat) :
    LabelIso (ElectionRMTCyclicWholePlacement U n) (ElectionRMTCyclicWholeJointOwner U n) where
  forward := electionRMTCyclicPlacementJointOwner
  backward := electionRMTCyclicJointOwnerPlacement
  left_inverse := election_rmt_word_owner_ENTIRE_whole_placement_roundtrip
  right_inverse := election_rmt_word_owner_ENTIRE_whole_joint_owner_roundtrip

/-- BOTH original independent cyclic-frame / full-pool joint/owner maps,
with exact owner ZERO for the COMPLETE complementary closing Gamma. -/
noncomputable def electionRMTCyclicFrameWholeJointOwnerLabels (U : Type) :
    LabelIso (ElectionRMTCyclicGammaFrame U)
      (Sigma (fun n : {n : Nat // 0<n} => ElectionRMTCyclicWholeJointOwner U n.val)) :=
  (electionRMTCyclicFrameWholePlacementLabels U).trans
    (fiberwiseLabelIso (fun n => electionRMTCyclicWholePlacementJointOwnerLabels U n.val))

/-- Complete distinct physical boundary WORD: the first and last actual
poles and every ordered joint. Every off-WORD vertex has ONE Gamma owner;
owner ZERO is closing, owners ONE through n+ONE are the open factors. -/
structure ElectionRMTCompleteBoundaryWordOwner (V : Type) (joints : Nat) where
  boundary : Sum (Fin 2) (Fin joints)→V
  boundary_injective : ∀ i j,boundary i=boundary j→i=j
  owner : {v : V // ∀ position,v≠boundary position}→Fin (joints+2)

noncomputable def electionRMTPhysicalWholeOwnerBoundary {V : Type} {n : Nat}
    (pair : {pair : V×V // pair.fst≠pair.snd}) (data : ElectionRMTCyclicWholeJointOwner (OrdinaryTwoMark pair.val.fst pair.val.snd) n) :
    Sum (Fin 2) (Fin n)→V :=
  fun position => (electionPhysicalReferenceLabels pair.val.fst pair.val.snd pair.property).backward
    (match position with
      | Sum.inl pole => Sum.inl pole
      | Sum.inr j => Sum.inr (data.joint j))

noncomputable def electionRMTPhysicalWholeOwnerBoundaryWordOwner {V : Type} {n : Nat}
    (pair : {pair : V×V // pair.fst≠pair.snd}) (data : ElectionRMTCyclicWholeJointOwner (OrdinaryTwoMark pair.val.fst pair.val.snd) n) :
    ElectionRMTCompleteBoundaryWordOwner V n where
  boundary := electionRMTPhysicalWholeOwnerBoundary pair data
  boundary_injective i j same := by
    have norm := label_iso_backward_injective (electionPhysicalReferenceLabels pair.val.fst pair.val.snd pair.property) same
    cases i with
    | inl i => cases j with
      | inl j => exact congrArg Sum.inl (Sum.inl.inj norm)
      | inr j => cases norm
    | inr i => cases j with
      | inl j => cases norm
      | inr j => exact congrArg Sum.inr (data.joint_injective i j (Sum.inr.inj norm))
  owner v := data.owner ⟨⟨v.val,by exact v.property (Sum.inl 0),by exact v.property (Sum.inl 1)⟩,by
    intro j same
    exact v.property (Sum.inr j) (congrArg Subtype.val same)⟩

def electionRMTBoundaryWordOwnerPair {V : Type} {n : Nat} (data : ElectionRMTCompleteBoundaryWordOwner V n) :
    {pair : V×V // pair.fst≠pair.snd} :=
  ⟨(data.boundary (Sum.inl 0),data.boundary (Sum.inl 1)),by
    intro same
    have bad := data.boundary_injective _ _ same
    have values := congrArg (fun p : Fin 2 => p.val) (Sum.inl.inj bad)
    omega⟩

def electionRMTBoundaryWordOwnerWholeOwner {V : Type} {n : Nat} (data : ElectionRMTCompleteBoundaryWordOwner V n) :
    ElectionRMTCyclicWholeJointOwner (OrdinaryTwoMark (electionRMTBoundaryWordOwnerPair data).val.fst
      (electionRMTBoundaryWordOwnerPair data).val.snd) n where
  joint j := ⟨data.boundary (Sum.inr j),by
    constructor
    · intro same
      have bad := data.boundary_injective (Sum.inr j) (Sum.inl 0) same
      cases bad
    · intro same
      have bad := data.boundary_injective (Sum.inr j) (Sum.inl 1) same
      cases bad⟩
  joint_injective i j same := Sum.inr.inj (data.boundary_injective _ _ (congrArg Subtype.val same))
  owner v := data.owner ⟨v.val.val,by
    intro position same
    cases position with
    | inl pole =>
      rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl
      · exact v.val.property.1 same
      · exact v.val.property.2 same
    | inr j => exact v.property j (Subtype.ext same)⟩

theorem election_rmt_word_owner_ENTIRE_boundary_word_owner_ext {V : Type} {n : Nat}
    (a b : ElectionRMTCompleteBoundaryWordOwner V n) (boundary : a.boundary=b.boundary)
    (owner : ∀ v (first : ∀ p,v≠a.boundary p) (second : ∀ p,v≠b.boundary p),a.owner ⟨v,first⟩=b.owner ⟨v,second⟩) : a=b := by
  cases a with
  | mk a ai ao =>
    cases b with
    | mk b bi bo =>
      change a=b at boundary
      cases boundary
      have owners : ao=bo := by funext v;exact owner v.val v.property v.property
      cases owners
      rfl

/-- BOTH whole-pool physical joint/owner / complete distinct boundary-WORD
and ALL off-WORD owner maps. No selected stock or recursive grammar remains
in the independent target, and COMPLETE closing private vertices stay present. -/
noncomputable def electionRMTPhysicalWholeOwnerBoundaryWordLabels (V : Type) (n : Nat) :
    LabelIso (Sigma (fun pair : {pair : V×V // pair.fst≠pair.snd} =>
      ElectionRMTCyclicWholeJointOwner (OrdinaryTwoMark pair.val.fst pair.val.snd) n))
      (ElectionRMTCompleteBoundaryWordOwner V n) where
  forward data := electionRMTPhysicalWholeOwnerBoundaryWordOwner data.fst data.snd
  backward data := ⟨electionRMTBoundaryWordOwnerPair data,electionRMTBoundaryWordOwnerWholeOwner data⟩
  left_inverse data := by
    rcases data with ⟨pair,⟨joint,injective,owner⟩⟩
    rfl
  right_inverse data := by
    apply election_rmt_word_owner_ENTIRE_boundary_word_owner_ext
    · funext position
      cases position with
      | inl pole => rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl <;> rfl
      | inr j => rfl
    · intro v first second
      rfl

/-- BOTH original independent physical frame / exact full-pool joint and
private-owner maps, before any Gamma graph, native state or gate. -/
noncomputable def electionRMTIndependentPhysicalWholeOwnerLabels (V : Type) :
    LabelIso (ElectionRMTIndependentPhysicalGammaFrame V)
      (Sigma (fun n : {n : Nat // 0<n} =>
        Sigma (fun pair : {pair : V×V // pair.fst≠pair.snd} =>
          ElectionRMTCyclicWholeJointOwner (OrdinaryTwoMark pair.val.fst pair.val.snd) n.val))) :=
  ((fiberwiseLabelIso (fun pair : {pair : V×V // pair.fst≠pair.snd} =>
    electionRMTCyclicFrameWholeJointOwnerLabels (OrdinaryTwoMark pair.val.fst pair.val.snd))) :
      LabelIso (ElectionRMTIndependentPhysicalGammaFrame V)
        (Sigma (fun pair : {pair : V×V // pair.fst≠pair.snd} =>
          Sigma (fun n : {n : Nat // 0<n} => ElectionRMTCyclicWholeJointOwner (OrdinaryTwoMark pair.val.fst pair.val.snd) n.val)))).trans {
    forward := fun data => ⟨data.snd.fst,⟨data.fst,data.snd.snd⟩⟩
    backward := fun data => ⟨data.snd.fst,⟨data.fst,data.snd.snd⟩⟩
    left_inverse := fun _ => rfl
    right_inverse := fun _ => rfl }

/-- BOTH ENTIRE original independent physical frame / complete distinct
boundary-WORD and owner of EVERY off-WORD physical vertex maps. Size is
arbitrary and positivity is exactly the original at-least-THREE boundary clause. -/
noncomputable def electionRMTIndependentPhysicalBoundaryWordOwnerLabels (V : Type) :
    LabelIso (ElectionRMTIndependentPhysicalGammaFrame V)
      (Sigma (fun n : {n : Nat // 0<n} => ElectionRMTCompleteBoundaryWordOwner V n.val)) :=
  (electionRMTIndependentPhysicalWholeOwnerLabels V).trans
    (fiberwiseLabelIso (fun n => electionRMTPhysicalWholeOwnerBoundaryWordLabels V n.val))

def electionRMTCompleteBoundaryWord {V : Type} {n : Nat} (data : ElectionRMTCompleteBoundaryWordOwner V n) : List V :=
  data.boundary (Sum.inl 0)::((List.finRange n).map (fun j => data.boundary (Sum.inr j))++[data.boundary (Sum.inl 1)])

theorem election_rmt_word_owner_ENTIRE_COMPLETE_word_length {V : Type} {n : Nat}
    (data : ElectionRMTCompleteBoundaryWordOwner V n) : (electionRMTCompleteBoundaryWord data).length=n+2 := by
  simp only [electionRMTCompleteBoundaryWord,List.length_cons,List.length_append,List.length_map,List.length_finRange,List.length_nil]

theorem election_rmt_word_owner_ENTIRE_EVERY_boundary_vertex_IFF_WORD_member {V : Type} {n : Nat}
    (data : ElectionRMTCompleteBoundaryWordOwner V n) (v : V) :
    v∈electionRMTCompleteBoundaryWord data ↔ ∃ position,v=data.boundary position := by
  constructor
  · intro member
    rcases List.mem_cons.mp member with first | other
    · exact ⟨Sum.inl 0,first⟩
    · rcases List.mem_append.mp other with middle | last
      · obtain ⟨j,_,same⟩ := List.mem_map.mp middle
        exact ⟨Sum.inr j,same.symm⟩
      · exact ⟨Sum.inl 1,List.mem_singleton.mp last⟩
  · rintro ⟨position,rfl⟩
    cases position with
    | inl pole =>
      rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
    | inr j => exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩))

theorem election_rmt_word_owner_ENTIRE_COMPLETE_word_has_NO_repetition {V : Type} {n : Nat}
    (data : ElectionRMTCompleteBoundaryWordOwner V n) : (electionRMTCompleteBoundaryWord data).Nodup := by
  let positions : List (Sum (Fin 2) (Fin n)) := Sum.inl 0::((List.finRange n).map Sum.inr++[Sum.inl 1])
  have middle : ((List.finRange n).map (Sum.inr : Fin n→Sum (Fin 2) (Fin n))).Nodup :=
    List.Pairwise.map Sum.inr (fun _ _ different same => different (Sum.inr.inj same)) (List.nodup_finRange n)
  have nodup : positions.Nodup := by
    apply List.nodup_cons.mpr
    constructor
    · simp only [List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false]
      simp
    · apply List.nodup_append.mpr
      refine ⟨middle,by simp,?_⟩
      intro point first other last equal
      obtain ⟨j,_,same⟩ := List.mem_map.mp first
      have final := List.mem_singleton.mp last
      cases same.trans (equal.trans final)
  have mapped : (positions.map data.boundary).Nodup :=
    List.Pairwise.map data.boundary (fun i j different same => different (data.boundary_injective i j same)) nodup
  simpa only [positions,electionRMTCompleteBoundaryWord,List.map_cons,List.map_append,List.map_map,List.map_nil,Function.comp_def] using mapped

/-- The new complete boundary WORD is literally the original frame word,
in its original pole/joint order, at EVERY original physical frame. -/
theorem election_rmt_word_owner_ENTIRE_original_FRAME_FORWARD_COMPLETE_WORD {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) :
    let data := (electionRMTIndependentPhysicalBoundaryWordOwnerLabels V).forward frame
    electionRMTCompleteBoundaryWord data.snd=electionRMTIndependentPhysicalGammaBoundaryWord frame := by
  dsimp only
  let reference := electionPhysicalReferenceLabels frame.fst.val.fst frame.fst.val.snd frame.fst.property
  let allocation := frame.snd.snd.val
  let flat := electionSPSeriesAllocationFlat allocation
  change reference.backward (Sum.inl 0)::((List.finRange flat.fst).map
    (fun j => reference.backward (Sum.inr (flat.snd.joint j).val))++[reference.backward (Sum.inl 1)])=
    (Sum.inl 0::((electionSPSeriesAllocationJointWord allocation).map (fun v => Sum.inr v.val)++[Sum.inl 1])).map reference.backward
  have words := congrArg (fun word : List {v : OrdinaryTwoMark frame.fst.val.fst frame.fst.val.snd // frame.snd.fst.val v} =>
    reference.backward (Sum.inl 0)::(word.map (fun v => reference.backward (Sum.inr v.val))++[reference.backward (Sum.inl 1)]))
      (election_sp_flat_allocation_ENTIRE_original_joint_word_IN_ORDER allocation)
  simpa only [List.map_cons,List.map_append,List.map_map,List.map_nil,Function.comp_def] using words

theorem election_rmt_word_owner_ENTIRE_original_SOURCE_FORWARD_COMPLETE_WORD {V : Type}
    (vertices : FiniteListing V) (source : ElectionRMTPhysicalCyclicSource vertices) :
    let data := (electionRMTIndependentPhysicalBoundaryWordOwnerLabels V).forward
      (electionRMTIndependentPhysicalGammaSourceFrame vertices source)
    electionRMTCompleteBoundaryWord data.snd=electionRMTPhysicalCyclicBoundaryWord vertices source :=
  (election_rmt_word_owner_ENTIRE_original_FRAME_FORWARD_COMPLETE_WORD _).trans
    (election_rmt_signed_frame_ENTIRE_SOURCE_boundary_WORD_IS_independent vertices source).symm

abbrev ElectionRMTDistinctBoundaryWord (V : Type) (n : Nat) :=
  {boundary : Sum (Fin 2) (Fin n)→V // ∀ i j,boundary i=boundary j→i=j}

/-- Boundary and off-boundary populations are independent BEFORE ownership. -/
def electionRMTCompleteBoundaryWordOwnerDataLabels (V : Type) (n : Nat) :
    LabelIso (ElectionRMTCompleteBoundaryWordOwner V n)
      (Sigma (fun boundary : ElectionRMTDistinctBoundaryWord V n => {v : V // ∀ p,v≠boundary.val p}→Fin (n+2))) where
  forward data := ⟨⟨data.boundary,data.boundary_injective⟩,data.owner⟩
  backward data := ⟨data.fst.val,data.fst.property,data.snd⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

noncomputable def electionRMTDistinctBoundaryWordListing {V : Type} (vertices : FiniteListing V) (n : Nat) :
    FiniteListing (ElectionRMTDistinctBoundaryWord V n) :=
  subtypeListing (generalPiListing (sumListing (finListing 2) (finListing n)) (fun _ => vertices))
    (fun boundary => ∀ i j,boundary i=boundary j→i=j)

noncomputable def electionRMTBoundaryRemainingListing {V : Type} (vertices : FiniteListing V) {n : Nat}
    (boundary : ElectionRMTDistinctBoundaryWord V n) : FiniteListing {v : V // ∀ p,v≠boundary.val p} :=
  subtypeListing vertices (fun v => ∀ p,v≠boundary.val p)

/-- The complete physical word and ALL off-word vertices partition the
original vertex stock. No upper bound or population equality is presumed. -/
noncomputable def electionRMTBoundaryWholePopulationLabels {V : Type} {n : Nat}
    (boundary : ElectionRMTDistinctBoundaryWord V n) :
    LabelIso (Sum (Sum (Fin 2) (Fin n)) {v : V // ∀ p,v≠boundary.val p}) V where
  forward data := match data with
    | Sum.inl p => boundary.val p
    | Sum.inr v => v.val
  backward v := if atBoundary : ∃ p,v=boundary.val p then Sum.inl (Classical.choose atBoundary)
    else Sum.inr ⟨v,fun p same => atBoundary ⟨p,same⟩⟩
  left_inverse data := by
    cases data with
    | inl p =>
      have member : ∃ q,boundary.val p=boundary.val q := ⟨p,rfl⟩
      simp only [dite_eq_left member]
      exact congrArg Sum.inl (boundary.property _ _ (Classical.choose_spec member).symm)
    | inr v =>
      have outside : ¬∃ p,v.val=boundary.val p := fun ⟨p,same⟩ => v.property p same
      simp only [dite_eq_right outside]
  right_inverse v := by
    by_cases atBoundary : ∃ p,v=boundary.val p
    · simp only [dite_eq_left atBoundary]
      exact (Classical.choose_spec atBoundary).symm
    · simp only [dite_eq_right atBoundary]

/-- Derived exact remaining physical size, including oversized requests:
whenever the word exists, its n+TWO boundary vertices are all distinct. -/
theorem election_rmt_word_owner_ENTIRE_remaining_population_exact_size {V : Type} (vertices : FiniteListing V)
    {n : Nat} (boundary : ElectionRMTDistinctBoundaryWord V n) :
    (electionRMTBoundaryRemainingListing vertices boundary).elements.length=vertices.elements.length-(n+2) := by
  let indices := sumListing (finListing 2) (finListing n)
  let remaining := electionRMTBoundaryRemainingListing vertices boundary
  let labels := electionRMTBoundaryWholePopulationLabels boundary
  have indexCount : finiteCardinality ⟨indices⟩=n+2 := by
    rw [cardinality_sum ⟨finListing 2⟩ ⟨finListing n⟩ ⟨indices⟩,
      cardinality_from_listing ⟨finListing 2⟩ (finListing 2),cardinality_from_listing ⟨finListing n⟩ (finListing n)]
    simp only [finListing,List.length_finRange]
    omega
  have count := cardinality_bijection ⟨sumListing indices remaining⟩ ⟨vertices⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [cardinality_sum ⟨indices⟩ ⟨remaining⟩ ⟨sumListing indices remaining⟩,indexCount,
    cardinality_from_listing ⟨remaining⟩ remaining,cardinality_from_listing ⟨vertices⟩ vertices] at count
  change remaining.elements.length=vertices.elements.length-(n+2)
  omega

noncomputable def electionRMTBoundaryPrivateOwnerListing {V : Type} (vertices : FiniteListing V) {n : Nat}
    (boundary : ElectionRMTDistinctBoundaryWord V n) : FiniteListing ({v : V // ∀ p,v≠boundary.val p}→Fin (n+2)) :=
  generalPiListing (electionRMTBoundaryRemainingListing vertices boundary) (fun _ => finListing (n+2))

/-- ALL-order owner factor for EVERY complete physical boundary word:
every remaining original vertex independently chooses ANY complete Gamma cell. -/
theorem election_rmt_word_owner_ENTIRE_ALL_remaining_owner_count {V : Type} (vertices : FiniteListing V)
    {n : Nat} (boundary : ElectionRMTDistinctBoundaryWord V n) :
    finiteCardinality ⟨electionRMTBoundaryPrivateOwnerListing vertices boundary⟩=(n+2)^(vertices.elements.length-(n+2)) := by
  let remaining := electionRMTBoundaryRemainingListing vertices boundary
  have finCount : finiteCardinality ⟨finListing (n+2)⟩=n+2 := by
    rw [cardinality_from_listing ⟨finListing (n+2)⟩ (finListing (n+2))]
    exact List.length_finRange
  have count := cardinality_pi_general remaining (fun _ => ⟨finListing (n+2)⟩)
    ⟨electionRMTBoundaryPrivateOwnerListing vertices boundary⟩
  simp only [finCount] at count
  have product : (remaining.elements.map (fun _ => n+2)).prod=(n+2)^remaining.elements.length := by
    induction remaining.elements with
    | nil => rfl
    | cons head tail ih =>
      simp only [List.map_cons,List.prod_cons,List.length_cons]
      rw [ih,Nat.pow_succ]
      exact Nat.mul_comm _ _
  exact count.trans (product.trans (congrArg (fun size => (n+2)^size)
    (election_rmt_word_owner_ENTIRE_remaining_population_exact_size vertices boundary)))

/-- Standard word positions put first pole at ZERO, ordered joints in
the middle, and the last pole at n+ONE. -/
def electionRMTBoundaryWordPositionLabels (n : Nat) : LabelIso (Sum (Fin 2) (Fin n)) (Fin (n+2)) where
  forward position := match position with
    | Sum.inl pole => if pole.val=0 then ⟨0,by omega⟩ else ⟨n+1,by omega⟩
    | Sum.inr j => ⟨j.val+1,by have bound := j.isLt;omega⟩
  backward i := if zero : i.val=0 then Sum.inl 0 else if last : i.val=n+1 then Sum.inl 1 else Sum.inr ⟨i.val-1,by have bound := i.isLt;omega⟩
  left_inverse position := by
    cases position with
    | inl pole =>
      rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl
      · rfl
      · simp
    | inr j =>
      have nonzero : j.val+1≠0 := by omega
      have notLast : j.val+1≠n+1 := by have bound := j.isLt;omega
      simp only [dite_eq_right nonzero,dite_eq_right notLast]
      exact congrArg Sum.inr (Fin.ext (by change j.val+1-1=j.val;omega))
  right_inverse i := by
    by_cases zero : i.val=0
    · simp only [dite_eq_left zero]
      exact Fin.ext zero.symm
    · by_cases last : i.val=n+1
      · simp only [dite_eq_right zero,dite_eq_left last]
        exact Fin.ext last.symm
      · simp only [dite_eq_right zero,dite_eq_right last]
        exact Fin.ext (by change i.val-1+1=i.val;omega)

def electionRMTBoundaryWordInjectiveTupleLabels (V : Type) (n : Nat) :
    LabelIso (ElectionRMTDistinctBoundaryWord V n) (ElectionSPInjectivePhysicalTuple V (n+2)) where
  forward boundary := ⟨fun i => boundary.val ((electionRMTBoundaryWordPositionLabels n).backward i),by
    intro i j same
    exact label_iso_backward_injective (electionRMTBoundaryWordPositionLabels n) (boundary.property _ _ same)⟩
  backward tuple := ⟨fun i => tuple.val ((electionRMTBoundaryWordPositionLabels n).forward i),by
    intro i j same
    exact label_iso_injective (electionRMTBoundaryWordPositionLabels n) (tuple.property _ _ same)⟩
  left_inverse boundary := Subtype.ext (funext (fun i => congrArg boundary.val ((electionRMTBoundaryWordPositionLabels n).left_inverse i)))
  right_inverse tuple := Subtype.ext (funext (fun i => congrArg tuple.val ((electionRMTBoundaryWordPositionLabels n).right_inverse i)))

theorem election_rmt_word_owner_ENTIRE_COMPLETE_boundary_word_FALLING_count {V : Type}
    (vertices : FiniteListing V) (n : Nat) :
    finiteCardinality ⟨electionRMTDistinctBoundaryWordListing vertices n⟩=
      electionSPFallingPhysicalChoices vertices.elements.length (n+2) := by
  let labels := electionRMTBoundaryWordInjectiveTupleLabels V n
  exact (cardinality_bijection _ ⟨electionSPInjectivePhysicalTupleListing vertices (n+2)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
    (election_sp_cycle_owner_ENTIRE_injective_actual_joint_FALLING_count vertices (n+2))

noncomputable def electionRMTCompleteBoundaryWordOwnerListing {V : Type} (vertices : FiniteListing V) (n : Nat) :
    FiniteListing (ElectionRMTCompleteBoundaryWordOwner V n) :=
  let target := sigmaListing (electionRMTDistinctBoundaryWordListing vertices n) (electionRMTBoundaryPrivateOwnerListing vertices)
  let labels := electionRMTCompleteBoundaryWordOwnerDataLabels V n
  listingFromCover (target.elements.map labels.backward) (fun data => List.mem_map.mpr
    ⟨labels.forward data,target.complete _,labels.left_inverse data⟩)

/-- Exact ALL-order complete physical WORD/owner census: choose the n+TWO
distinct original boundary vertices in order, then an independent Gamma owner
for EVERY off-WORD physical vertex. Oversized boundary requests are ZERO. -/
theorem election_rmt_word_owner_ENTIRE_COMPLETE_WORD_owner_FALLING_times_POWER {V : Type}
    (vertices : FiniteListing V) (n : Nat) :
    finiteCardinality ⟨electionRMTCompleteBoundaryWordOwnerListing vertices n⟩=
      electionSPFallingPhysicalChoices vertices.elements.length (n+2)*(n+2)^(vertices.elements.length-(n+2)) := by
  let words := electionRMTDistinctBoundaryWordListing vertices n
  let owners := electionRMTBoundaryPrivateOwnerListing vertices (n:=n)
  let target := sigmaListing words owners
  let labels := electionRMTCompleteBoundaryWordOwnerDataLabels V n
  refine (cardinality_bijection _ ⟨target⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse).trans ?_
  rw [cardinality_sigma words (fun boundary => ⟨owners boundary⟩) ⟨target⟩]
  change (words.elements.map (fun boundary => finiteCardinality ⟨electionRMTBoundaryPrivateOwnerListing vertices boundary⟩)).sum=_
  have rowCount (boundary : ElectionRMTDistinctBoundaryWord V n) :
      finiteCardinality ⟨electionRMTBoundaryPrivateOwnerListing vertices boundary⟩=(n+2)^(vertices.elements.length-(n+2)) :=
    election_rmt_word_owner_ENTIRE_ALL_remaining_owner_count vertices boundary
  refine (congrArg List.sum (List.map_congr_left (fun boundary _ => rowCount boundary))).trans ?_
  rw [sum_map_constant]
  have wordCount := (cardinality_from_listing ⟨words⟩ words).symm.trans
    (election_rmt_word_owner_ENTIRE_COMPLETE_boundary_word_FALLING_count vertices n)
  exact congrArg (fun count => count*(n+2)^(vertices.elements.length-(n+2))) wordCount

/-- Fixed-size fiber adapter preserves the complete word/owner object;
only its size-equality proof is transported. -/
def electionRMTBoundaryWordSizeFiberLabels (V : Type) (n : Nat) (positive : 0<n) :
    LabelIso {data : Sigma (fun size : {size : Nat // 0<size} => ElectionRMTCompleteBoundaryWordOwner V size.val) // data.fst.val=n}
      (ElectionRMTCompleteBoundaryWordOwner V n) where
  forward data := by
    rcases data with ⟨⟨⟨size,bound⟩,word⟩,same⟩
    change size=n at same
    exact same ▸ word
  backward word := ⟨⟨⟨n,positive⟩,word⟩,rfl⟩
  left_inverse data := by
    rcases data with ⟨⟨⟨size,bound⟩,word⟩,same⟩
    change size=n at same
    cases same
    rfl
  right_inverse _ := rfl

/-- BOTH ENTIRE independent physical frame at original degree n+TWO /
complete distinct boundary-WORD and ALL off-WORD owner maps. -/
noncomputable def electionRMTIndependentDegreeBoundaryWordOwnerLabels (V : Type) (n : Nat) (positive : 0<n) :
    LabelIso (ElectionRMTIndependentPhysicalGammaDegreeFrame V (n+2)) (ElectionRMTCompleteBoundaryWordOwner V n) :=
  (restrictedLabelIso (electionRMTIndependentPhysicalBoundaryWordOwnerLabels V)
    (fun frame => (electionRMTIndependentPhysicalGammaBoundaryWord frame).length=n+2)
    (fun data => data.fst.val=n) (fun frame => by
      have words := congrArg List.length (election_rmt_word_owner_ENTIRE_original_FRAME_FORWARD_COMPLETE_WORD frame)
      have count := election_rmt_word_owner_ENTIRE_COMPLETE_word_length
        ((electionRMTIndependentPhysicalBoundaryWordOwnerLabels V).forward frame).snd
      change (electionRMTIndependentPhysicalGammaBoundaryWord frame).length=n+2 ↔
        ((electionRMTIndependentPhysicalBoundaryWordOwnerLabels V).forward frame).fst.val=n
      omega)).trans (electionRMTBoundaryWordSizeFiberLabels V n positive)

noncomputable def electionRMTIndependentPhysicalGammaDegreeFrameListing {V : Type}
    (vertices : FiniteListing V) (degree : Nat) : FiniteListing (ElectionRMTIndependentPhysicalGammaDegreeFrame V degree) :=
  subtypeListing (electionRMTIndependentPhysicalGammaFrameListing vertices)
    (fun frame => (electionRMTIndependentPhysicalGammaBoundaryWord frame).length=degree)

/-- Exact ORIGINAL independent physical cyclic-frame census at EVERY
admissible degree, DERIVED from the complete allocation/source domain.
Signed fixed-frame constraints are a separate counting obligation. -/
theorem election_rmt_word_owner_ENTIRE_original_degree_FRAME_count_IS_FALLING_times_POWER {V : Type}
    (vertices : FiniteListing V) (n : Nat) (positive : 0<n) :
    finiteCardinality ⟨electionRMTIndependentPhysicalGammaDegreeFrameListing vertices (n+2)⟩=
      electionSPFallingPhysicalChoices vertices.elements.length (n+2)*(n+2)^(vertices.elements.length-(n+2)) := by
  let labels := electionRMTIndependentDegreeBoundaryWordOwnerLabels V n positive
  exact (cardinality_bijection _ ⟨electionRMTCompleteBoundaryWordOwnerListing vertices n⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
    (election_rmt_word_owner_ENTIRE_COMPLETE_WORD_owner_FALLING_times_POWER vertices n)

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Original flat factor endpoints, including the actual TWO poles and
all ordered intermediate physical joints. -/
def electionRMTFlatFactorFirstEndpoint {U : Type} {n : Nat} (p : ElectionSPFlatSeriesPlacement U n)
    (i : Fin (n+1)) : Sum (Fin 2) U :=
  if first : i.val=0 then Sum.inl 0 else Sum.inr (p.joint ⟨i.val-1,by have bound := i.isLt;omega⟩)

def electionRMTFlatFactorLastEndpoint {U : Type} {n : Nat} (p : ElectionSPFlatSeriesPlacement U n)
    (i : Fin (n+1)) : Sum (Fin 2) U :=
  if last : i.val=n then Sum.inl 1 else Sum.inr (p.joint ⟨i.val,by have bound := i.isLt;omega⟩)

theorem election_rmt_word_coordinates_ENTIRE_prefix_first_endpoint {U : Type} {n : Nat}
    (frame : ElectionSPSeriesSpineFrame U) (p : ElectionSPFlatSeriesPlacement (ElectionSPSeriesSpinePrefixInterior frame) n)
    (i : Fin (n+1)) :
    electionSPSeriesSpineFirstEmbedding frame (electionRMTFlatFactorFirstEndpoint p i)=
      electionRMTFlatFactorFirstEndpoint (electionSPFlatPlacementExtend frame p) (Fin.castSucc i) := by
  by_cases first : i.val=0
  · simp only [electionRMTFlatFactorFirstEndpoint,Fin.val_castSucc,dite_eq_left first]
    rfl
  · have before : i.val-1<n := by have bound := i.isLt;omega
    simp only [electionRMTFlatFactorFirstEndpoint,Fin.val_castSucc,dite_eq_right first,
      electionSPFlatPlacementExtend,electionSPFlatPlacementExtendJoint,dite_eq_left before]
    rfl

theorem election_rmt_word_coordinates_ENTIRE_prefix_last_endpoint {U : Type} {n : Nat}
    (frame : ElectionSPSeriesSpineFrame U) (p : ElectionSPFlatSeriesPlacement (ElectionSPSeriesSpinePrefixInterior frame) n)
    (i : Fin (n+1)) :
    electionSPSeriesSpineFirstEmbedding frame (electionRMTFlatFactorLastEndpoint p i)=
      electionRMTFlatFactorLastEndpoint (electionSPFlatPlacementExtend frame p) (Fin.castSucc i) := by
  have notLast : i.val≠n+1 := by have bound := i.isLt;omega
  by_cases last : i.val=n
  · simp [electionRMTFlatFactorLastEndpoint,electionSPFlatPlacementExtend,
      electionSPFlatPlacementExtendJoint,last,electionSPSeriesSpineFirstEmbedding]
  · have before : i.val<n := by have bound := i.isLt;omega
    simp only [electionRMTFlatFactorLastEndpoint,Fin.val_castSucc,dite_eq_right last,dite_eq_right notLast,
      electionSPFlatPlacementExtend,electionSPFlatPlacementExtendJoint,dite_eq_left before]
    rfl

theorem election_rmt_word_coordinates_ENTIRE_final_first_endpoint {U : Type} {n : Nat}
    (frame : ElectionSPSeriesSpineFrame U) (p : ElectionSPFlatSeriesPlacement (ElectionSPSeriesSpinePrefixInterior frame) n) :
    electionSPSeriesSpineLastEmbedding frame (Sum.inl 0)=
      electionRMTFlatFactorFirstEndpoint (electionSPFlatPlacementExtend frame p) (Fin.last (n+1)) := by
  have nonzero : n+1≠0 := by omega
  simp only [electionRMTFlatFactorFirstEndpoint,Fin.val_last,dite_eq_right nonzero,
    electionSPFlatPlacementExtend,electionSPFlatPlacementExtendJoint]
  have equal : n+1-1=n := by omega
  simp only [equal,dite_eq_right (Nat.lt_irrefl n)]
  rfl

theorem election_rmt_word_coordinates_ENTIRE_final_last_endpoint {U : Type} {n : Nat}
    (frame : ElectionSPSeriesSpineFrame U) (p : ElectionSPFlatSeriesPlacement (ElectionSPSeriesSpinePrefixInterior frame) n) :
    electionSPSeriesSpineLastEmbedding frame (Sum.inl 1)=
      electionRMTFlatFactorLastEndpoint (electionSPFlatPlacementExtend frame p) (Fin.last (n+1)) := by
  simp only [electionRMTFlatFactorLastEndpoint,Fin.val_last]
  rfl

/-- EVERY original factor first pole is its literal flat boundary endpoint. -/
theorem election_rmt_word_coordinates_ENTIRE_EVERY_factor_FIRST_pole {U : Type}
    (allocation : ElectionSPOrderedSeriesAllocation U) (i : ElectionSPSeriesAllocationIndex allocation) :
    electionRMTSeriesFactorEmbedding allocation i (Sum.inl 0)=
      electionRMTFlatFactorFirstEndpoint (electionSPSeriesAllocationFlat allocation).snd
        ((electionSPSeriesAllocationFlatIndexLabels allocation).forward i) := by
  induction allocation with
  | single => cases i;rfl
  | extend frame initial ih =>
    cases i with
    | inl i =>
      exact (congrArg (electionSPSeriesSpineFirstEmbedding frame) (ih i)).trans
        (election_rmt_word_coordinates_ENTIRE_prefix_first_endpoint frame _ _)
    | inr point => cases point;exact election_rmt_word_coordinates_ENTIRE_final_first_endpoint frame _

/-- EVERY original factor last pole is its literal flat boundary endpoint. -/
theorem election_rmt_word_coordinates_ENTIRE_EVERY_factor_LAST_pole {U : Type}
    (allocation : ElectionSPOrderedSeriesAllocation U) (i : ElectionSPSeriesAllocationIndex allocation) :
    electionRMTSeriesFactorEmbedding allocation i (Sum.inl 1)=
      electionRMTFlatFactorLastEndpoint (electionSPSeriesAllocationFlat allocation).snd
        ((electionSPSeriesAllocationFlatIndexLabels allocation).forward i) := by
  induction allocation with
  | single => cases i;rfl
  | extend frame initial ih =>
    cases i with
    | inl i =>
      exact (congrArg (electionSPSeriesSpineFirstEmbedding frame) (ih i)).trans
        (election_rmt_word_coordinates_ENTIRE_prefix_last_endpoint frame _ _)
    | inr point => cases point;exact election_rmt_word_coordinates_ENTIRE_final_last_endpoint frame _

/-- Literal closing-FIRST roster: ZERO is COMPLETE closing Gamma; open
original factor positions follow in their actual order. -/
def electionRMTClosingFirstPositionLabels (n : Nat) : LabelIso (Sum Unit (Fin n)) (Fin (n+1)) where
  forward position := match position with
    | Sum.inl _ => ⟨0,by omega⟩
    | Sum.inr i => ⟨i.val+1,by have bound := i.isLt;omega⟩
  backward i := if zero : i.val=0 then Sum.inl () else Sum.inr ⟨i.val-1,by have bound := i.isLt;omega⟩
  left_inverse position := by
    cases position with
    | inl point => cases point;rfl
    | inr i =>
      have nonzero : i.val+1≠0 := by omega
      simp only [dite_eq_right nonzero]
      exact congrArg Sum.inr (Fin.ext (by change i.val+1-1=i.val;omega))
  right_inverse i := by
    by_cases zero : i.val=0
    · simp only [dite_eq_left zero]
      exact Fin.ext zero.symm
    · simp only [dite_eq_right zero]
      exact Fin.ext (by change i.val-1+1=i.val;omega)

noncomputable def electionRMTGammaClosingFirstRoster {U : Type} (frame : ElectionRMTCyclicGammaFrame U) :
    LabelIso (ElectionRMTCyclicGammaSlot frame) (Fin ((electionSPSeriesAllocationFlat frame.snd.val).fst+2)) :=
  (sumLabelIso (LabelIso.identity Unit) (electionSPSeriesAllocationFlatIndexLabels frame.snd.val)).trans
    (electionRMTClosingFirstPositionLabels ((electionSPSeriesAllocationFlat frame.snd.val).fst+1))

/-- Read the complete original boundary word at its standard ordered
position; this is a physical vertex, not a graph-code coordinate. -/
def electionRMTCompleteBoundaryValue {V : Type} {n : Nat} (data : ElectionRMTCompleteBoundaryWordOwner V n)
    (position : Fin (n+2)) : V :=
  data.boundary ((electionRMTBoundaryWordPositionLabels n).backward position)

def electionRMTGammaFirstWordPosition {n : Nat} (cell : Fin (n+2)) : Fin (n+2) :=
  if closing : cell.val=0 then ⟨0,by omega⟩ else ⟨cell.val-1,by have bound := cell.isLt;omega⟩

def electionRMTGammaLastWordPosition {n : Nat} (cell : Fin (n+2)) : Fin (n+2) :=
  if closing : cell.val=0 then ⟨n+1,by omega⟩ else cell

/-- EVERY Gamma first pole is its literal COMPLETE physical word vertex.
The closing cell uses first/last word order, the reverse of cyclic edge order. -/
theorem election_rmt_word_coordinates_ENTIRE_ALL_Gamma_FIRST_poles_are_actual_WORD_vertices {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) (slot : ElectionRMTCyclicGammaSlot frame.snd) :
    let data := (electionRMTIndependentPhysicalBoundaryWordOwnerLabels V).forward frame
    let position := (electionRMTGammaClosingFirstRoster frame.snd).forward slot
    (electionPhysicalReferenceLabels frame.fst.val.fst frame.fst.val.snd frame.fst.property).backward
      (electionRMTCyclicGammaEmbedding frame.snd slot (Sum.inl 0))=
      electionRMTCompleteBoundaryValue data.snd (electionRMTGammaFirstWordPosition position) := by
  dsimp only
  let allocation := frame.snd.snd.val
  let p := (electionSPSeriesAllocationFlat allocation).snd
  let n := (electionSPSeriesAllocationFlat allocation).fst
  let reference := electionPhysicalReferenceLabels frame.fst.val.fst frame.fst.val.snd frame.fst.property
  let word : ElectionRMTCompleteBoundaryWordOwner V n := ((electionRMTIndependentPhysicalBoundaryWordOwnerLabels V).forward frame).snd
  change reference.backward (electionRMTCyclicGammaEmbedding frame.snd slot (Sum.inl 0))=
    electionRMTCompleteBoundaryValue word (electionRMTGammaFirstWordPosition (n:=n) ((electionRMTGammaClosingFirstRoster frame.snd).forward slot))
  cases slot with
  | inl point =>
    cases point
    exact (congrArg word.boundary ((electionRMTBoundaryWordPositionLabels n).left_inverse (Sum.inl 0))).symm
  | inr i =>
    let rank := (electionSPSeriesAllocationFlatIndexLabels allocation).forward i
    have nonzero : rank.val+1≠0 := by omega
    have first := election_rmt_word_coordinates_ENTIRE_EVERY_factor_FIRST_pole allocation i
    change reference.backward (electionRMTCyclicSelectedEmbedding frame.snd.fst.val
      (electionRMTSeriesFactorEmbedding allocation i (Sum.inl 0)))=_
    rw [first]
    by_cases atFirst : rank.val=0
    · have position : electionRMTGammaFirstWordPosition ((electionRMTGammaClosingFirstRoster frame.snd).forward (Sum.inr i))=
          (electionRMTBoundaryWordPositionLabels n).forward (Sum.inl 0) := by
        change electionRMTGammaFirstWordPosition (n:=n) (⟨rank.val+1,by have bound := rank.isLt;omega⟩ : Fin (n+2))=_
        unfold electionRMTGammaFirstWordPosition
        rw [dite_eq_right nonzero]
        exact Fin.ext (by change rank.val+1-1=0;omega)
      rw [position]
      change reference.backward (electionRMTCyclicSelectedEmbedding frame.snd.fst.val (electionRMTFlatFactorFirstEndpoint p rank))=
        word.boundary ((electionRMTBoundaryWordPositionLabels n).backward ((electionRMTBoundaryWordPositionLabels n).forward (Sum.inl 0)))
      rw [(electionRMTBoundaryWordPositionLabels n).left_inverse]
      simp only [electionRMTFlatFactorFirstEndpoint,dite_eq_left atFirst]
      rfl
    · let j : Fin n := ⟨rank.val-1,by have bound := rank.isLt;omega⟩
      have position : electionRMTGammaFirstWordPosition ((electionRMTGammaClosingFirstRoster frame.snd).forward (Sum.inr i))=
          (electionRMTBoundaryWordPositionLabels n).forward (Sum.inr j) := by
        change electionRMTGammaFirstWordPosition (n:=n) (⟨rank.val+1,by have bound := rank.isLt;omega⟩ : Fin (n+2))=_
        unfold electionRMTGammaFirstWordPosition
        rw [dite_eq_right nonzero]
        apply Fin.ext
        change rank.val+1-1=j.val+1
        dsimp [j]
        omega
      rw [position]
      change reference.backward (electionRMTCyclicSelectedEmbedding frame.snd.fst.val (electionRMTFlatFactorFirstEndpoint p rank))=
        word.boundary ((electionRMTBoundaryWordPositionLabels n).backward ((electionRMTBoundaryWordPositionLabels n).forward (Sum.inr j)))
      rw [(electionRMTBoundaryWordPositionLabels n).left_inverse]
      simp only [electionRMTFlatFactorFirstEndpoint,dite_eq_right atFirst]
      rfl

/-- EVERY Gamma last pole is its literal COMPLETE physical word vertex.
ALL original joints/closing endpoint order remain physical and independent. -/
theorem election_rmt_word_coordinates_ENTIRE_ALL_Gamma_LAST_poles_are_actual_WORD_vertices {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) (slot : ElectionRMTCyclicGammaSlot frame.snd) :
    let data := (electionRMTIndependentPhysicalBoundaryWordOwnerLabels V).forward frame
    let position := (electionRMTGammaClosingFirstRoster frame.snd).forward slot
    (electionPhysicalReferenceLabels frame.fst.val.fst frame.fst.val.snd frame.fst.property).backward
      (electionRMTCyclicGammaEmbedding frame.snd slot (Sum.inl 1))=
      electionRMTCompleteBoundaryValue data.snd (electionRMTGammaLastWordPosition position) := by
  dsimp only
  let allocation := frame.snd.snd.val
  let p := (electionSPSeriesAllocationFlat allocation).snd
  let n := (electionSPSeriesAllocationFlat allocation).fst
  let reference := electionPhysicalReferenceLabels frame.fst.val.fst frame.fst.val.snd frame.fst.property
  let word : ElectionRMTCompleteBoundaryWordOwner V n := ((electionRMTIndependentPhysicalBoundaryWordOwnerLabels V).forward frame).snd
  change reference.backward (electionRMTCyclicGammaEmbedding frame.snd slot (Sum.inl 1))=
    electionRMTCompleteBoundaryValue word (electionRMTGammaLastWordPosition (n:=n) ((electionRMTGammaClosingFirstRoster frame.snd).forward slot))
  cases slot with
  | inl point =>
    cases point
    exact (congrArg word.boundary ((electionRMTBoundaryWordPositionLabels n).left_inverse (Sum.inl 1))).symm
  | inr i =>
    let rank := (electionSPSeriesAllocationFlatIndexLabels allocation).forward i
    have nonzero : rank.val+1≠0 := by omega
    have last := election_rmt_word_coordinates_ENTIRE_EVERY_factor_LAST_pole allocation i
    change reference.backward (electionRMTCyclicSelectedEmbedding frame.snd.fst.val
      (electionRMTSeriesFactorEmbedding allocation i (Sum.inl 1)))=_
    rw [last]
    unfold electionRMTGammaLastWordPosition
    change _=electionRMTCompleteBoundaryValue word (if h : rank.val+1=0 then ⟨n+1,_⟩ else ⟨rank.val+1,_⟩)
    rw [dite_eq_right nonzero]
    by_cases atLast : rank.val=n
    · have position : (⟨rank.val+1,by have bound := rank.isLt;omega⟩ : Fin (n+2))=
          (electionRMTBoundaryWordPositionLabels n).forward (Sum.inl 1) := Fin.ext (by change rank.val+1=n+1;omega)
      rw [position]
      change reference.backward (electionRMTCyclicSelectedEmbedding frame.snd.fst.val (electionRMTFlatFactorLastEndpoint p rank))=
        word.boundary ((electionRMTBoundaryWordPositionLabels n).backward ((electionRMTBoundaryWordPositionLabels n).forward (Sum.inl 1)))
      rw [(electionRMTBoundaryWordPositionLabels n).left_inverse]
      have atLastLiteral : rank.val=(electionSPSeriesAllocationFlat allocation).fst := atLast
      simp only [electionRMTFlatFactorLastEndpoint,dite_eq_left atLastLiteral]
      rfl
    · let j : Fin n := ⟨rank.val,by have bound := rank.isLt;omega⟩
      change reference.backward (electionRMTCyclicSelectedEmbedding frame.snd.fst.val (electionRMTFlatFactorLastEndpoint p rank))=
        word.boundary ((electionRMTBoundaryWordPositionLabels n).backward ((electionRMTBoundaryWordPositionLabels n).forward (Sum.inr j)))
      rw [(electionRMTBoundaryWordPositionLabels n).left_inverse]
      have atLastLiteral : rank.val≠(electionSPSeriesAllocationFlat allocation).fst := atLast
      simp only [electionRMTFlatFactorLastEndpoint,dite_eq_right atLastLiteral]
      rfl

/-- Whole cyclic placement rank of a private cell: closing ZERO and
all actual open private positions ODD. -/
def electionRMTGammaPrivateCellPlace {n : Nat} (cell : Fin (n+2)) : Nat :=
  if cell.val=0 then 0 else 2*cell.val-1

abbrev ElectionRMTWholePlacementPrivateCell {U : Type} {n : Nat}
    (p : ElectionRMTCyclicWholePlacement U n) (cell : Fin (n+2)) :=
  {v : U // (p.place v).val=electionRMTGammaPrivateCellPlace cell}

abbrev ElectionRMTCyclicWholeOwnerCell {U : Type} {n : Nat}
    (data : ElectionRMTCyclicWholeJointOwner U n) (cell : Fin (n+2)) :=
  {v : {v : U // ∀ j,v≠data.joint j} // data.owner v=cell}

/-- The ENTIRE complementary closing stock is exactly private owner ZERO. -/
noncomputable def electionRMTClosingPlacementCellLabels {U : Type} {n : Nat}
    (selected : {P : U→Prop // ∃ v,P v}) (p : ElectionSPFlatSeriesPlacement {v : U // selected.val v} n) :
    LabelIso {v : U // ¬selected.val v}
      (ElectionRMTWholePlacementPrivateCell (electionRMTCyclicSelectedPlacementWhole selected p) (⟨0,by omega⟩ : Fin (n+2))) where
  forward v := ⟨v.val,by simp only [electionRMTCyclicSelectedPlacementWhole,dite_eq_right v.property,electionRMTGammaPrivateCellPlace,ite_true]⟩
  backward v := ⟨v.val,by
    intro inside
    have position := v.property
    change ((electionRMTCyclicSelectedPlacementWhole selected p).place v.val).val=0 at position
    simp only [electionRMTCyclicSelectedPlacementWhole,dite_eq_left inside] at position
    omega⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := Subtype.ext rfl

/-- EVERY open flat private cell retains its exact full-pool position. -/
noncomputable def electionRMTOpenPlacementCellLabels {U : Type} {n : Nat}
    (selected : {P : U→Prop // ∃ v,P v}) (p : ElectionSPFlatSeriesPlacement {v : U // selected.val v} n)
    (i : Fin (n+1)) :
    LabelIso (ElectionSPFlatPlacementCell p i)
      (ElectionRMTWholePlacementPrivateCell (electionRMTCyclicSelectedPlacementWhole selected p) (⟨i.val+1,by have bound := i.isLt;omega⟩ : Fin (n+2))) where
  forward v := ⟨v.val.val,by
    have nonzero : i.val+1≠0 := by omega
    change ((electionRMTCyclicSelectedPlacementWhole selected p).place v.val.val).val=
      electionRMTGammaPrivateCellPlace (⟨i.val+1,_⟩ : Fin (n+2))
    simp only [electionRMTCyclicSelectedPlacementWhole,dite_eq_left v.val.property,electionRMTGammaPrivateCellPlace,ite_eq_right nonzero]
    change (p.place v.val).val+1=2*(i.val+1)-1
    have position := v.property
    change (p.place v.val).val=2*i.val at position
    omega⟩
  backward v := by
    have nonzero : i.val+1≠0 := by omega
    have inside : selected.val v.val := by
      apply Classical.byContradiction
      intro outside
      have position := v.property
      change ((electionRMTCyclicSelectedPlacementWhole selected p).place v.val).val=
        electionRMTGammaPrivateCellPlace (⟨i.val+1,_⟩ : Fin (n+2)) at position
      simp only [electionRMTCyclicSelectedPlacementWhole,dite_eq_right outside,electionRMTGammaPrivateCellPlace,ite_eq_right nonzero] at position
      omega
    exact ⟨⟨v.val,inside⟩,by
      have position := v.property
      change ((electionRMTCyclicSelectedPlacementWhole selected p).place v.val).val=
        electionRMTGammaPrivateCellPlace (⟨i.val+1,_⟩ : Fin (n+2)) at position
      simp only [electionRMTCyclicSelectedPlacementWhole,dite_eq_left inside,electionRMTGammaPrivateCellPlace,ite_eq_right nonzero] at position
      change (p.place ⟨v.val,inside⟩).val+1=2*(i.val+1)-1 at position
      change (p.place ⟨v.val,inside⟩).val=2*i.val
      omega⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := Subtype.ext rfl

/-- BOTH original Gamma private-cell / whole-pool physical placement cell
maps, at EVERY closing/open slot, including empty private stocks. -/
noncomputable def electionRMTGammaWholePlacementCellLabels {U : Type} (frame : ElectionRMTCyclicGammaFrame U)
    (slot : ElectionRMTCyclicGammaSlot frame) :
    LabelIso (ElectionRMTCyclicGammaCell frame slot)
      (ElectionRMTWholePlacementPrivateCell ((electionRMTCyclicFrameWholePlacementLabels U).forward frame).snd
        ((electionRMTGammaClosingFirstRoster frame).forward slot)) := by
  cases slot with
  | inl _ => exact electionRMTClosingPlacementCellLabels frame.fst (electionSPSeriesAllocationFlat frame.snd.val).snd
  | inr i =>
    exact (electionSPSeriesAllocationFlatCellLabels frame.snd.val i).trans
      (electionRMTOpenPlacementCellLabels frame.fst (electionSPSeriesAllocationFlat frame.snd.val).snd
        ((electionSPSeriesAllocationFlatIndexLabels frame.snd.val).forward i))

/-- BOTH whole placement / owner-fiber maps for EVERY private cell.
No physical vertex is lost at a boundary or an empty closing slot. -/
def electionRMTWholePlacementOwnerCellLabels {U : Type} {n : Nat}
    (p : ElectionRMTCyclicWholePlacement U n) (cell : Fin (n+2)) :
    LabelIso (ElectionRMTWholePlacementPrivateCell p cell)
      (ElectionRMTCyclicWholeOwnerCell (electionRMTCyclicPlacementJointOwner p) cell) where
  forward v := ⟨⟨v.val,by
    intro j same
    have joint := (p.joint_iff v.val j).mpr same
    have position := v.property
    change (p.place v.val).val=electionRMTGammaPrivateCellPlace cell at position
    by_cases zero : cell.val=0
    · simp only [electionRMTGammaPrivateCellPlace,ite_eq_left zero] at position
      omega
    · simp only [electionRMTGammaPrivateCellPlace,ite_eq_right zero] at position
      omega⟩,by
      apply Fin.ext
      change ((p.place v.val).val+1)/2=cell.val
      have position := v.property
      change (p.place v.val).val=electionRMTGammaPrivateCellPlace cell at position
      by_cases zero : cell.val=0
      · simp only [electionRMTGammaPrivateCellPlace,ite_eq_left zero] at position
        omega
      · simp only [electionRMTGammaPrivateCellPlace,ite_eq_right zero] at position
        omega⟩
  backward v := ⟨v.val.val,by
    have shape := election_rmt_word_owner_ENTIRE_remaining_position_ZERO_or_ODD p v.val
    have owner := congrArg Fin.val v.property
    change ((p.place v.val.val).val+1)/2=cell.val at owner
    change (p.place v.val.val).val=electionRMTGammaPrivateCellPlace cell
    by_cases zero : cell.val=0
    · simp only [electionRMTGammaPrivateCellPlace,ite_eq_left zero]
      omega
    · simp only [electionRMTGammaPrivateCellPlace,ite_eq_right zero]
      omega⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := Subtype.ext rfl

abbrev ElectionRMTCompleteWordOwnerCell {V : Type} {n : Nat}
    (data : ElectionRMTCompleteBoundaryWordOwner V n) (cell : Fin (n+2)) :=
  {v : {v : V // ∀ position,v≠data.boundary position} // data.owner v=cell}

/-- BOTH actual private-stock / physical off-WORD owner-fiber maps.
The forward map is literally the SAME original physical vertex. -/
noncomputable def electionRMTPhysicalWholeWordOwnerCellLabels {V : Type} {n : Nat}
    (pair : {pair : V×V // pair.fst≠pair.snd}) (data : ElectionRMTCyclicWholeJointOwner (OrdinaryTwoMark pair.val.fst pair.val.snd) n)
    (cell : Fin (n+2)) :
    LabelIso (ElectionRMTCyclicWholeOwnerCell data cell)
      (ElectionRMTCompleteWordOwnerCell (electionRMTPhysicalWholeOwnerBoundaryWordOwner pair data) cell) where
  forward v := ⟨⟨v.val.val.val,by
    intro position same
    cases position with
    | inl pole =>
      rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl
      · exact v.val.val.property.1 same
      · exact v.val.val.property.2 same
    | inr j => exact v.val.property j (Subtype.ext same)⟩,v.property⟩
  backward v := ⟨⟨⟨v.val.val,by exact v.val.property (Sum.inl 0),by exact v.val.property (Sum.inl 1)⟩,by
    intro j same
    exact v.val.property (Sum.inr j) (congrArg Subtype.val same)⟩,v.property⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := Subtype.ext rfl

/-- The actual frame word with its original flat joint count explicit. -/
noncomputable def electionRMTPhysicalFrameWordOwner {V : Type} (frame : ElectionRMTIndependentPhysicalGammaFrame V) :
    ElectionRMTCompleteBoundaryWordOwner V (electionSPSeriesAllocationFlat frame.snd.snd.val).fst :=
  ((electionRMTIndependentPhysicalBoundaryWordOwnerLabels V).forward frame).snd

/-- BOTH EVERY original physical Gamma private cell / the corresponding
complete WORD owner fiber maps. All independent private populations,
empty closing Q and all original physical labels remain untouched. -/
noncomputable def electionRMTPhysicalGammaWordOwnerCellLabels {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) (slot : ElectionRMTCyclicGammaSlot frame.snd) :
    LabelIso (ElectionRMTCyclicGammaCell frame.snd slot)
      (ElectionRMTCompleteWordOwnerCell (electionRMTPhysicalFrameWordOwner frame)
        ((electionRMTGammaClosingFirstRoster frame.snd).forward slot)) :=
  ((electionRMTGammaWholePlacementCellLabels frame.snd slot).trans
    (electionRMTWholePlacementOwnerCellLabels ((electionRMTCyclicFrameWholePlacementLabels _).forward frame.snd).snd
      ((electionRMTGammaClosingFirstRoster frame.snd).forward slot))).trans
    (electionRMTPhysicalWholeWordOwnerCellLabels frame.fst
      ((electionRMTCyclicFrameWholeJointOwnerLabels _).forward frame.snd).snd
      ((electionRMTGammaClosingFirstRoster frame.snd).forward slot))

abbrev ElectionRMTCompleteWordGammaGraphFamily {V : Type} {n : Nat} (word : ElectionRMTCompleteBoundaryWordOwner V n) :=
  (cell : Fin (n+2))→ElectionSPTerminalIrreducibleFactor (ElectionRMTCompleteWordOwnerCell word cell)

noncomputable def electionRMTCompleteWordOwnerCellListing {V : Type} (vertices : FiniteListing V) {n : Nat}
    (word : ElectionRMTCompleteBoundaryWordOwner V n) (cell : Fin (n+2)) : FiniteListing (ElectionRMTCompleteWordOwnerCell word cell) :=
  subtypeListing (electionRMTBoundaryRemainingListing vertices ⟨word.boundary,word.boundary_injective⟩) (fun v => word.owner v=cell)

/-- BOTH EVERY original Gamma GRAPH-family / COMPLETE physical WORD-owner
Gamma GRAPH-family maps. Every original graph/pole flag remains in its own cell. -/
noncomputable def electionRMTPhysicalFrameWordGammaGraphLabels {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) :
    LabelIso (ElectionRMTCyclicGammaGraphFamily frame.snd)
      (ElectionRMTCompleteWordGammaGraphFamily (electionRMTPhysicalFrameWordOwner frame)) :=
  (dependentPiFiberwiseLabels _ _ (fun slot => electionSPFlatIrreducibleFactorLabels
    (electionRMTPhysicalGammaWordOwnerCellLabels frame slot))).trans
    (dependentPiReindexLabels (electionRMTGammaClosingFirstRoster frame.snd)
      (fun cell => ElectionSPTerminalIrreducibleFactor (ElectionRMTCompleteWordOwnerCell (electionRMTPhysicalFrameWordOwner frame) cell))).symm

/-- EVERY original Gamma is retained at its literal closing-FIRST word slot. -/
theorem election_rmt_word_coordinates_ENTIRE_GRAPH_family_EVERY_actual_slot {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) (family : ElectionRMTCyclicGammaGraphFamily frame.snd)
    (slot : ElectionRMTCyclicGammaSlot frame.snd) :
    (electionRMTPhysicalFrameWordGammaGraphLabels frame).forward family ((electionRMTGammaClosingFirstRoster frame.snd).forward slot)=
      electionSPSeriesFactorRelabel (electionRMTPhysicalGammaWordOwnerCellLabels frame slot) (family slot) :=
  dependent_pi_pushforward_at_forward (electionRMTGammaClosingFirstRoster frame.snd)
    (fun cell => ElectionSPTerminalIrreducibleFactor (ElectionRMTCompleteWordOwnerCell (electionRMTPhysicalFrameWordOwner frame) cell)) _ slot

noncomputable def electionRMTCompleteWordGammaFamilyFiniteNative {V : Type} (vertices : FiniteListing V) {n : Nat}
    (word : ElectionRMTCompleteBoundaryWordOwner V n) (family : ElectionRMTCompleteWordGammaGraphFamily word) : Fin (n+2)→ElectionSPFiniteNetworkState :=
  fun cell => electionSPSeriesFactorFiniteNative (electionRMTCompleteWordOwnerCellListing vertices word cell) (family cell)

/-- EVERY complete native state follows its physical word-owner GRAPH cell. -/
theorem election_rmt_word_coordinates_ENTIRE_GRAPH_family_EVERY_FULL_native {V : Type}
    (vertices : FiniteListing V) (frame : ElectionRMTIndependentPhysicalGammaFrame V)
    (family : ElectionRMTCyclicGammaGraphFamily frame.snd) (slot : ElectionRMTCyclicGammaSlot frame.snd) :
    electionRMTCompleteWordGammaFamilyFiniteNative vertices (electionRMTPhysicalFrameWordOwner frame)
      ((electionRMTPhysicalFrameWordGammaGraphLabels frame).forward family) ((electionRMTGammaClosingFirstRoster frame.snd).forward slot)=
      electionRMTCyclicGammaFamilyFiniteNative (ordinaryTwoMarkListing vertices frame.fst.val.fst frame.fst.val.snd) frame.snd family slot := by
  unfold electionRMTCompleteWordGammaFamilyFiniteNative
  rw [election_rmt_word_coordinates_ENTIRE_GRAPH_family_EVERY_actual_slot]
  apply Subtype.ext
  exact election_sp_concat_ENTIRE_factor_original_code_invariant (electionRMTPhysicalGammaWordOwnerCellLabels frame slot) (family slot)

/-- Independent graph-free COMPLETE word evaluator: open Gamma states in
positions ONE through n+ONE, then COMPLETE closing Gamma ZERO ONCE. -/
def electionRMTCompleteWordGammaNativeWordResult {n : Nat} (codes : Fin (n+2)→ElectionSPFiniteNetworkState) :
    Option ElectionOriginalBlockFiniteState :=
  (electionSPNativeSeriesWord ((List.finRange (n+1)).map (fun i => (codes ⟨i.val+1,by have bound := i.isLt;omega⟩).val))).map
    (fun inner => electionOriginalExecutableGlueState false inner (codes ⟨0,by omega⟩).val)

/-- COMPLETE original recursive native fold equals the independent
closing-FIRST WORD evaluator for EVERY full native family, without graphs. -/
theorem election_rmt_word_coordinates_ENTIRE_ALL_native_WORD_evaluators_agree {U : Type}
    (frame : ElectionRMTCyclicGammaFrame U) (original : ElectionRMTCyclicGammaSlot frame→ElectionSPFiniteNetworkState)
    (word : Fin ((electionSPSeriesAllocationFlat frame.snd.val).fst+2)→ElectionSPFiniteNetworkState)
    (same : ∀ slot,word ((electionRMTGammaClosingFirstRoster frame).forward slot)=original slot) :
    electionRMTCyclicGammaNativeWordResult frame original=electionRMTCompleteWordGammaNativeWordResult word := by
  have ordered : (electionSPSeriesAllocationIndexWord frame.snd.val).map (fun i => (original (Sum.inr i)).val)=
      (List.finRange ((electionSPSeriesAllocationFlat frame.snd.val).fst+1)).map
        (fun i => (word ⟨i.val+1,by have bound := i.isLt;omega⟩).val) := by
    rw [←election_sp_flat_allocation_ENTIRE_ALL_factor_positions_IN_ORDER frame.snd.val,List.map_map]
    exact List.map_congr_left (fun i _ => congrArg Subtype.val (same (Sum.inr i)).symm)
  have closing := congrArg Subtype.val (same (Sum.inl ()))
  change (word ⟨0,by omega⟩).val=(original (Sum.inl ())).val at closing
  unfold electionRMTCyclicGammaNativeWordResult electionRMTCompleteWordGammaNativeWordResult
  rw [ordered,←closing]

/-- Both original and independent word-owner GRAPH-family folds preserve
the ENTIRE original WHOLE native state and final-only acceptance. -/
theorem election_rmt_word_coordinates_ENTIRE_GRAPH_family_COMPLETE_native_WORD {V : Type}
    (vertices : FiniteListing V) (frame : ElectionRMTIndependentPhysicalGammaFrame V)
    (family : ElectionRMTCyclicGammaGraphFamily frame.snd) :
    electionRMTCompleteWordGammaNativeWordResult (electionRMTCompleteWordGammaFamilyFiniteNative vertices
      (electionRMTPhysicalFrameWordOwner frame) ((electionRMTPhysicalFrameWordGammaGraphLabels frame).forward family))=
      electionRMTIndependentPhysicalGammaNativeWordResult vertices frame family :=
  (election_rmt_word_coordinates_ENTIRE_ALL_native_WORD_evaluators_agree frame.snd _ _
    (election_rmt_word_coordinates_ENTIRE_GRAPH_family_EVERY_FULL_native vertices frame family)).symm

def ElectionRMTCompleteWordGammaNativeAccepted {n : Nat} (codes : Fin (n+2)→ElectionSPFiniteNetworkState) : Prop :=
  ∃ output,electionRMTCompleteWordGammaNativeWordResult codes=some output ∧ electionOriginalExecutableStateAccept output=true

/-- BOTH original accepted physical-frame Gamma family / independent
WORD-owner Gamma family maps; acceptance is ONLY on the COMPLETE word. -/
noncomputable def electionRMTPhysicalFrameAcceptedWordGammaGraphLabels {V : Type}
    (vertices : FiniteListing V) (frame : ElectionRMTIndependentPhysicalGammaFrame V) :
    LabelIso (ElectionRMTIndependentPhysicalGammaAcceptedFamily frame)
      {family : ElectionRMTCompleteWordGammaGraphFamily (electionRMTPhysicalFrameWordOwner frame) //
        ElectionRMTCompleteWordGammaNativeAccepted
          (electionRMTCompleteWordGammaFamilyFiniteNative vertices (electionRMTPhysicalFrameWordOwner frame) family)} :=
  restrictedLabelIso (electionRMTPhysicalFrameWordGammaGraphLabels frame)
    (fun family => ElectionOriginalProperBlockCondition (electionRMTCyclicGammaGraphEvaluate frame.snd family))
    (fun family => ElectionRMTCompleteWordGammaNativeAccepted
      (electionRMTCompleteWordGammaFamilyFiniteNative vertices (electionRMTPhysicalFrameWordOwner frame) family)) (fun family => by
        have gate := election_rmt_gamma_cells_ENTIRE_FINAL_original_graph_gate_IFF_COMPLETE_native_word_ONLY
          (ordinaryTwoMarkListing vertices frame.fst.val.fst frame.fst.val.snd) frame.snd family
        have word := election_rmt_word_coordinates_ENTIRE_GRAPH_family_COMPLETE_native_WORD vertices frame family
        change ElectionOriginalProperBlockCondition (electionRMTCyclicGammaGraphEvaluate frame.snd family) ↔ _
        refine gate.trans ?_
        change (∃ output,electionRMTIndependentPhysicalGammaNativeWordResult vertices frame family=some output ∧ electionOriginalExecutableStateAccept output=true) ↔ _
        rw [←word]
        exact Iff.rfl)

abbrev ElectionRMTCompleteWordGammaAcceptedFamily {V : Type} (vertices : FiniteListing V) {n : Nat}
    (word : ElectionRMTCompleteBoundaryWordOwner V n) :=
  {family : ElectionRMTCompleteWordGammaGraphFamily word //
    ElectionRMTCompleteWordGammaNativeAccepted (electionRMTCompleteWordGammaFamilyFiniteNative vertices word family)}

/-- BOTH ENTIRE original complete physical SOURCE / independent COMPLETE
boundary WORD, ALL off-WORD owners and EVERY actual Gamma GRAPH maps. The
native final gate is literal and retains complete closing/empty-Q/real flags. -/
noncomputable def electionRMTPhysicalSourceCompleteWordGammaGraphLabels {V : Type} (vertices : FiniteListing V) :
    LabelIso (ElectionRMTPhysicalCyclicSource vertices)
      (Sigma (fun data : Sigma (fun n : {n : Nat // 0<n} => ElectionRMTCompleteBoundaryWordOwner V n.val) =>
        ElectionRMTCompleteWordGammaAcceptedFamily vertices data.snd)) :=
  ((electionRMTIndependentPhysicalGammaSourceLabels vertices).trans
    (fiberwiseLabelIso (electionRMTPhysicalFrameAcceptedWordGammaGraphLabels vertices))).trans
      (dependentSigmaReindexLabels (electionRMTIndependentPhysicalBoundaryWordOwnerLabels V)
        (fun data : Sigma (fun n : {n : Nat // 0<n} => ElectionRMTCompleteBoundaryWordOwner V n.val) =>
          ElectionRMTCompleteWordGammaAcceptedFamily vertices data.snd))

/-- Forward WORD/owner/ALL-Gamma map preserves the FULL literal native. -/
theorem election_rmt_word_coordinates_ENTIRE_original_SOURCE_FORWARD_FULL_native {V : Type}
    (vertices : FiniteListing V) (source : ElectionRMTPhysicalCyclicSource vertices) :
    let data := (electionRMTPhysicalSourceCompleteWordGammaGraphLabels vertices).forward source
    electionRMTCompleteWordGammaNativeWordResult (electionRMTCompleteWordGammaFamilyFiniteNative vertices data.fst.snd data.snd.val)=
      some (electionRMTCompleteCyclicPortNative (ordinaryTwoMarkListing vertices source.fst.val.fst source.fst.val.snd) source.snd.val) := by
  exact (election_rmt_word_coordinates_ENTIRE_GRAPH_family_COMPLETE_native_WORD vertices _ _).trans
    (election_rmt_signed_frame_ENTIRE_SOURCE_FORWARD_FULL_native_word vertices source)

/-- Backward WORD/owner/ALL-Gamma map preserves the FULL literal native. -/
theorem election_rmt_word_coordinates_ENTIRE_original_SOURCE_BACKWARD_FULL_native {V : Type}
    (vertices : FiniteListing V)
    (data : Sigma (fun word : Sigma (fun n : {n : Nat // 0<n} => ElectionRMTCompleteBoundaryWordOwner V n.val) =>
      ElectionRMTCompleteWordGammaAcceptedFamily vertices word.snd)) :
    let source := (electionRMTPhysicalSourceCompleteWordGammaGraphLabels vertices).backward data
    electionRMTCompleteWordGammaNativeWordResult (electionRMTCompleteWordGammaFamilyFiniteNative vertices data.fst.snd data.snd.val)=
      some (electionRMTCompleteCyclicPortNative (ordinaryTwoMarkListing vertices source.fst.val.fst source.fst.val.snd) source.snd.val) := by
  have forward := election_rmt_word_coordinates_ENTIRE_original_SOURCE_FORWARD_FULL_native vertices
    ((electionRMTPhysicalSourceCompleteWordGammaGraphLabels vertices).backward data)
  dsimp only at forward ⊢
  rw [(electionRMTPhysicalSourceCompleteWordGammaGraphLabels vertices).right_inverse data] at forward
  exact forward


/-- The original recursive private-factor embedding keeps its actual
physical population inclusion at EVERY depth and factor. -/
theorem election_rmt_word_coordinates_ENTIRE_EVERY_factor_private_embedding {U : Type}
    (allocation : ElectionSPOrderedSeriesAllocation U) (i : ElectionSPSeriesAllocationIndex allocation)
    (v : ElectionSPSeriesAllocationCell allocation i) :
    electionRMTSeriesFactorEmbedding allocation i (Sum.inr v)=
      Sum.inr (electionSPSeriesAllocationCellPhysical allocation i v) := by
  induction allocation with
  | single => cases i;rfl
  | extend frame initial ih =>
    cases i with
    | inl i =>
      change electionSPSeriesSpineFirstEmbedding frame
        (electionRMTSeriesFactorEmbedding initial i (Sum.inr v))=_
      rw [ih i v]
      rfl
    | inr point => cases point;rfl

/-- EVERY new WORD-owner private vertex is literally its original physical
vertex, including COMPLETE closing stock and arbitrarily deep open factors. -/
theorem election_rmt_word_coordinates_ENTIRE_EVERY_private_cell_SAME_physical_vertex {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) (slot : ElectionRMTCyclicGammaSlot frame.snd)
    (v : ElectionRMTCyclicGammaCell frame.snd slot) :
    ((electionRMTPhysicalGammaWordOwnerCellLabels frame slot).forward v).val.val=
      (electionPhysicalReferenceLabels frame.fst.val.fst frame.fst.val.snd frame.fst.property).backward
        (electionRMTCyclicGammaEmbedding frame.snd slot (Sum.inr v)) := by
  cases slot with
  | inl point => cases point;rfl
  | inr i =>
    change (electionSPSeriesAllocationCellPhysical frame.snd.snd.val i v).val.val=
      (electionPhysicalReferenceLabels frame.fst.val.fst frame.fst.val.snd frame.fst.property).backward
        (electionRMTCyclicSelectedEmbedding frame.snd.fst.val
          (electionRMTSeriesFactorEmbedding frame.snd.snd.val i (Sum.inr v)))
    rw [election_rmt_word_coordinates_ENTIRE_EVERY_factor_private_embedding]
    rfl

/-- Independent physical WORD-owner Gamma embedding. Closing ZERO retains
the original first/last pole gauge; every off-WORD vertex keeps its label. -/
def electionRMTCompleteWordGammaEmbedding {V : Type} {n : Nat}
    (word : ElectionRMTCompleteBoundaryWordOwner V n) (cell : Fin (n+2)) :
    Sum (Fin 2) (ElectionRMTCompleteWordOwnerCell word cell)→V
  | Sum.inl pole => if pole.val=0 then
      electionRMTCompleteBoundaryValue word (electionRMTGammaFirstWordPosition cell)
    else electionRMTCompleteBoundaryValue word (electionRMTGammaLastWordPosition cell)
  | Sum.inr v => v.val.val

/-- EVERY vertex of EVERY Gamma, both poles and all private vertices,
embeds into the SAME original physical WHOLE graph vertex. -/
theorem election_rmt_word_coordinates_ENTIRE_ALL_Gamma_embeddings_SAME_physical_vertices {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) (slot : ElectionRMTCyclicGammaSlot frame.snd)
    (v : Sum (Fin 2) (ElectionRMTCyclicGammaCell frame.snd slot)) :
    electionRMTCompleteWordGammaEmbedding (electionRMTPhysicalFrameWordOwner frame)
      ((electionRMTGammaClosingFirstRoster frame.snd).forward slot)
      ((electionPhysicalParallelInteriorLabels (electionRMTPhysicalGammaWordOwnerCellLabels frame slot)).forward v)=
      (electionPhysicalReferenceLabels frame.fst.val.fst frame.fst.val.snd frame.fst.property).backward
        (electionRMTCyclicGammaEmbedding frame.snd slot v) := by
  cases v with
  | inl pole =>
    rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl
    · exact (election_rmt_word_coordinates_ENTIRE_ALL_Gamma_FIRST_poles_are_actual_WORD_vertices frame slot).symm
    · exact (election_rmt_word_coordinates_ENTIRE_ALL_Gamma_LAST_poles_are_actual_WORD_vertices frame slot).symm
  | inr v => exact election_rmt_word_coordinates_ENTIRE_EVERY_private_cell_SAME_physical_vertex frame slot v

/-- Independent WHOLE physical graph as the union of ALL actual WORD-owner
Gamma graphs. No source grammar, graph or reference labels occur here. -/
def electionRMTCompleteWordGammaGraphEvaluate {V : Type} {n : Nat}
    (word : ElectionRMTCompleteBoundaryWordOwner V n) (family : ElectionRMTCompleteWordGammaGraphFamily word)
    (a b : V) : Prop :=
  ∃ cell,∃ x y,electionRMTCompleteWordGammaEmbedding word cell x=a ∧
    electionRMTCompleteWordGammaEmbedding word cell y=b ∧ (family cell).val x y

/-- For EVERY graph family, the independent WORD-owner union equals the
ENTIRE original physical Gamma union, preserving every actual directed edge. -/
theorem election_rmt_word_coordinates_ENTIRE_GRAPH_family_WHOLE_physical_graph {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) (family : ElectionRMTCyclicGammaGraphFamily frame.snd) :
    electionRMTCompleteWordGammaGraphEvaluate (electionRMTPhysicalFrameWordOwner frame)
      ((electionRMTPhysicalFrameWordGammaGraphLabels frame).forward family)=
      electionRMTIndependentPhysicalGammaGraph frame family := by
  let reference := electionPhysicalReferenceLabels frame.fst.val.fst frame.fst.val.snd frame.fst.property
  let roster := electionRMTGammaClosingFirstRoster frame.snd
  let labels := fun slot => electionPhysicalParallelInteriorLabels (electionRMTPhysicalGammaWordOwnerCellLabels frame slot)
  funext a b
  apply propext
  constructor
  · rintro ⟨cell,x,y,first,last,edge⟩
    obtain ⟨slot,rfl⟩ : ∃ slot,roster.forward slot=cell := ⟨roster.backward cell,roster.right_inverse cell⟩
    rw [election_rmt_word_coordinates_ENTIRE_GRAPH_family_EVERY_actual_slot] at edge
    change (family slot).val ((labels slot).backward x) ((labels slot).backward y) at edge
    change ∃ slot,∃ u v,electionRMTCyclicGammaEmbedding frame.snd slot u=reference.forward a ∧
      electionRMTCyclicGammaEmbedding frame.snd slot v=reference.forward b ∧ (family slot).val u v
    refine ⟨slot,(labels slot).backward x,(labels slot).backward y,?_,?_,edge⟩
    · have coordinate := election_rmt_word_coordinates_ENTIRE_ALL_Gamma_embeddings_SAME_physical_vertices frame slot ((labels slot).backward x)
      change electionRMTCompleteWordGammaEmbedding (electionRMTPhysicalFrameWordOwner frame) (roster.forward slot)
        ((labels slot).forward ((labels slot).backward x))=reference.backward _ at coordinate
      rw [(labels slot).right_inverse] at coordinate
      have physical := coordinate.symm.trans first
      exact (reference.right_inverse _).symm.trans (congrArg reference.forward physical)
    · have coordinate := election_rmt_word_coordinates_ENTIRE_ALL_Gamma_embeddings_SAME_physical_vertices frame slot ((labels slot).backward y)
      change electionRMTCompleteWordGammaEmbedding (electionRMTPhysicalFrameWordOwner frame) (roster.forward slot)
        ((labels slot).forward ((labels slot).backward y))=reference.backward _ at coordinate
      rw [(labels slot).right_inverse] at coordinate
      have physical := coordinate.symm.trans last
      exact (reference.right_inverse _).symm.trans (congrArg reference.forward physical)
  · change electionRMTCyclicGammaGraphEvaluate frame.snd family (reference.forward a) (reference.forward b)→_
    rintro ⟨slot,x,y,first,last,edge⟩
    refine ⟨roster.forward slot,(labels slot).forward x,(labels slot).forward y,?_,?_,?_⟩
    · exact (election_rmt_word_coordinates_ENTIRE_ALL_Gamma_embeddings_SAME_physical_vertices frame slot x).trans
        ((congrArg reference.backward first).trans (reference.left_inverse a))
    · exact (election_rmt_word_coordinates_ENTIRE_ALL_Gamma_embeddings_SAME_physical_vertices frame slot y).trans
        ((congrArg reference.backward last).trans (reference.left_inverse b))
    · rw [election_rmt_word_coordinates_ENTIRE_GRAPH_family_EVERY_actual_slot]
      change (family slot).val ((labels slot).backward ((labels slot).forward x)) ((labels slot).backward ((labels slot).forward y))
      rw [(labels slot).left_inverse,(labels slot).left_inverse]
      exact edge

/-- Forward COMPLETE original SOURCE / independent WORD-owner Gamma
map preserves the ENTIRE original physical graph, not only factor/native data. -/
theorem election_rmt_word_coordinates_ENTIRE_original_SOURCE_FORWARD_WHOLE_physical_graph {V : Type}
    (vertices : FiniteListing V) (source : ElectionRMTPhysicalCyclicSource vertices) :
    let data := (electionRMTPhysicalSourceCompleteWordGammaGraphLabels vertices).forward source
    electionRMTCompleteWordGammaGraphEvaluate data.fst.snd data.snd.val=
      electionRMTPhysicalCyclicSourceGraph vertices source := by
  exact (election_rmt_word_coordinates_ENTIRE_GRAPH_family_WHOLE_physical_graph _ _).trans
    (election_rmt_signed_frame_ENTIRE_SOURCE_WHOLE_graph_IS_independent vertices source).symm

/-- Backward independent WORD-owner Gamma / COMPLETE original SOURCE
map preserves the ENTIRE original physical graph as well as the FULL native. -/
theorem election_rmt_word_coordinates_ENTIRE_original_SOURCE_BACKWARD_WHOLE_physical_graph {V : Type}
    (vertices : FiniteListing V)
    (data : Sigma (fun word : Sigma (fun n : {n : Nat // 0<n} => ElectionRMTCompleteBoundaryWordOwner V n.val) =>
      ElectionRMTCompleteWordGammaAcceptedFamily vertices word.snd)) :
    let source := (electionRMTPhysicalSourceCompleteWordGammaGraphLabels vertices).backward data
    electionRMTCompleteWordGammaGraphEvaluate data.fst.snd data.snd.val=
      electionRMTPhysicalCyclicSourceGraph vertices source := by
  have forward := election_rmt_word_coordinates_ENTIRE_original_SOURCE_FORWARD_WHOLE_physical_graph vertices
    ((electionRMTPhysicalSourceCompleteWordGammaGraphLabels vertices).backward data)
  dsimp only at forward ⊢
  rw [(electionRMTPhysicalSourceCompleteWordGammaGraphLabels vertices).right_inverse data] at forward
  exact forward

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Changing only the normalized whole-map coordinate never changes actual
slot data. This is equality transport, not a replacement matching. -/
theorem election_rmt_word_action_ENTIRE_transport_matching_slots {U W : Type}
    {source : ElectionRMTCyclicGammaFrame U} {target : ElectionRMTCyclicGammaFrame W}
    {first last : LabelIso (Sum (Fin 2) U) (Sum (Fin 2) W)} (same : first=last)
    (matching : ElectionRMTCyclicGammaPhysicalMatching source target first) :
    (Eq.mp (congrArg (fun whole => ElectionRMTCyclicGammaPhysicalMatching source target whole) same) matching).slots=matching.slots := by
  cases same;rfl

theorem election_rmt_word_action_ENTIRE_transport_matching_exchange {U W : Type}
    {source : ElectionRMTCyclicGammaFrame U} {target : ElectionRMTCyclicGammaFrame W}
    {first last : LabelIso (Sum (Fin 2) U) (Sum (Fin 2) W)} (same : first=last)
    (matching : ElectionRMTCyclicGammaPhysicalMatching source target first) :
    (Eq.mp (congrArg (fun whole => ElectionRMTCyclicGammaPhysicalMatching source target whole) same) matching).exchange=matching.exchange := by
  cases same;rfl

/-- Physical reframing retains the actual normalized slot permutation. -/
theorem election_rmt_word_action_ENTIRE_physical_reframing_slots {V W : Type}
    (source : ElectionRMTIndependentPhysicalGammaFrame V) (target : ElectionRMTIndependentPhysicalGammaFrame W)
    (whole : LabelIso V W)
    (normalized : LabelIso (Sum (Fin 2) (OrdinaryTwoMark source.fst.val.fst source.fst.val.snd))
      (Sum (Fin 2) (OrdinaryTwoMark target.fst.val.fst target.fst.val.snd)))
    (matching : ElectionRMTCyclicGammaPhysicalMatching source.snd target.snd normalized)
    (coordinates : ∀ v,(electionPhysicalReferenceLabels target.fst.val.fst target.fst.val.snd target.fst.property).backward
      (normalized.forward v)=whole.forward
        ((electionPhysicalReferenceLabels source.fst.val.fst source.fst.val.snd source.fst.property).backward v)) :
    (electionRMTIndependentPhysicalGammaMatchingFromNormalized source target whole normalized matching coordinates).slots=matching.slots := by
  unfold electionRMTIndependentPhysicalGammaMatchingFromNormalized
  exact election_rmt_word_action_ENTIRE_transport_matching_slots (by
    apply label_iso_ext
    intro v
    let new := electionPhysicalReferenceLabels target.fst.val.fst target.fst.val.snd target.fst.property
    exact (new.right_inverse (normalized.forward v)).symm.trans (congrArg new.forward (coordinates v))) matching

theorem election_rmt_word_action_ENTIRE_physical_reframing_exchange {V W : Type}
    (source : ElectionRMTIndependentPhysicalGammaFrame V) (target : ElectionRMTIndependentPhysicalGammaFrame W)
    (whole : LabelIso V W)
    (normalized : LabelIso (Sum (Fin 2) (OrdinaryTwoMark source.fst.val.fst source.fst.val.snd))
      (Sum (Fin 2) (OrdinaryTwoMark target.fst.val.fst target.fst.val.snd)))
    (matching : ElectionRMTCyclicGammaPhysicalMatching source.snd target.snd normalized)
    (coordinates : ∀ v,(electionPhysicalReferenceLabels target.fst.val.fst target.fst.val.snd target.fst.property).backward
      (normalized.forward v)=whole.forward
        ((electionPhysicalReferenceLabels source.fst.val.fst source.fst.val.snd source.fst.property).backward v)) :
    (electionRMTIndependentPhysicalGammaMatchingFromNormalized source target whole normalized matching coordinates).exchange=matching.exchange := by
  unfold electionRMTIndependentPhysicalGammaMatchingFromNormalized
  exact election_rmt_word_action_ENTIRE_transport_matching_exchange (by
    apply label_iso_ext
    intro v
    let new := electionPhysicalReferenceLabels target.fst.val.fst target.fst.val.snd target.fst.property
    exact (new.right_inverse (normalized.forward v)).symm.trans (congrArg new.forward (coordinates v))) matching

/-- The actual graphless allocation action keeps the complete boundary degree. -/
theorem election_rmt_word_action_ENTIRE_normalized_action_joint_count {U W : Type}
    (exchange : Bool) (labels : LabelIso U W) (frame : ElectionRMTCyclicGammaFrame U) :
    (electionSPSeriesAllocationFlat (electionRMTCyclicGammaFrameAction exchange labels frame).snd.val).fst=
      (electionSPSeriesAllocationFlat frame.snd.val).fst := by
  cases exchange with
  | false => exact election_sp_flat_action_ENTIRE_actual_count_preserved false frame.snd.val _
  | true => exact election_sp_flat_action_ENTIRE_actual_count_preserved true frame.snd.val _

/-- EVERY actual normalized reflected/relabelled Gamma slot has the
literal closing-FIRST cyclic edge rank. Closing ZERO is retained. -/
theorem election_rmt_word_action_ENTIRE_normalized_action_ALL_slot_ranks {U W : Type}
    (exchange : Bool) (labels : LabelIso U W) (frame : ElectionRMTCyclicGammaFrame U)
    (slot : ElectionRMTCyclicGammaSlot frame) :
    ((electionRMTGammaClosingFirstRoster (electionRMTCyclicGammaFrameAction exchange labels frame)).forward
      ((electionRMTCyclicGammaFrameActionSlots exchange labels frame).forward slot)).val=
      if exchange then
        if ((electionRMTGammaClosingFirstRoster frame).forward slot).val=0 then 0
        else (electionSPSeriesAllocationFlat frame.snd.val).fst+2-((electionRMTGammaClosingFirstRoster frame).forward slot).val
      else ((electionRMTGammaClosingFirstRoster frame).forward slot).val := by
  cases slot with
  | inl point => cases point;cases exchange <;> rfl
  | inr i =>
    have position :
        ((electionSPSeriesAllocationFlatIndexLabels (electionRMTAllocationAction exchange
          (electionRMTCyclicPredicateFiberLabels labels frame.fst.val) frame.snd.val)).forward
          ((electionRMTAllocationIndexLabels exchange (electionRMTCyclicPredicateFiberLabels labels frame.fst.val) frame.snd.val).forward i)).val=
          if exchange then (electionSPSeriesAllocationFlat frame.snd.val).fst-((electionSPSeriesAllocationFlatIndexLabels frame.snd.val).forward i).val
          else ((electionSPSeriesAllocationFlatIndexLabels frame.snd.val).forward i).val := by
      cases exchange with
      | false => exact election_sp_flat_action_ENTIRE_EVERY_actual_factor_position false frame.snd.val _ i
      | true => exact election_sp_flat_action_ENTIRE_EVERY_actual_factor_position true frame.snd.val _ i
    have bound := ((electionSPSeriesAllocationFlatIndexLabels frame.snd.val).forward i).isLt
    change ((electionSPSeriesAllocationFlatIndexLabels (electionRMTAllocationAction exchange
      (electionRMTCyclicPredicateFiberLabels labels frame.fst.val) frame.snd.val)).forward
      ((electionRMTAllocationIndexLabels exchange (electionRMTCyclicPredicateFiberLabels labels frame.fst.val) frame.snd.val).forward i)).val+1=_
    change _=(if exchange then
      if ((electionSPSeriesAllocationFlatIndexLabels frame.snd.val).forward i).val+1=0 then 0
      else (electionSPSeriesAllocationFlat frame.snd.val).fst+2-(((electionSPSeriesAllocationFlatIndexLabels frame.snd.val).forward i).val+1)
      else ((electionSPSeriesAllocationFlatIndexLabels frame.snd.val).forward i).val+1)
    have nonzero : ((electionSPSeriesAllocationFlatIndexLabels frame.snd.val).forward i).val+1≠0 := by omega
    cases exchange <;> simp only [Bool.false_eq_true,ite_false,ite_true,ite_eq_right nonzero] at position ⊢ <;> omega

/-- The graphless closing pivot keeps the actual joint/boundary count. -/
theorem election_rmt_word_action_ENTIRE_normalized_pivot_joint_count {U : Type}
    (frame : ElectionRMTCyclicGammaFrame U) :
    (electionSPSeriesAllocationFlat (electionRMTCyclicGammaPivotFrame frame).snd.val).fst=
      (electionSPSeriesAllocationFlat frame.snd.val).fst := by
  rcases frame with ⟨selected,⟨allocation,positive⟩⟩
  cases allocation with
  | single => exact False.elim (by change 2≤1 at positive;omega)
  | extend node initial =>
    change (electionSPSeriesAllocationFlat (electionRMTAllocationAction true
      (electionRMTCyclicPivotPrefixLabels selected node) initial)).fst+1=(electionSPSeriesAllocationFlat initial).fst+1
    exact congrArg (fun n => n+1) (election_sp_flat_action_ENTIRE_actual_count_preserved true initial _)

/-- EVERY pivot slot, including the COMPLETE closing/final interchange,
has its derived literal edge rank d-ONE-e. -/
theorem election_rmt_word_action_ENTIRE_normalized_pivot_ALL_slot_ranks {U : Type}
    (frame : ElectionRMTCyclicGammaFrame U) (slot : ElectionRMTCyclicGammaSlot frame) :
    ((electionRMTGammaClosingFirstRoster (electionRMTCyclicGammaPivotFrame frame)).forward
      ((electionRMTCyclicGammaPivotSlots frame).forward slot)).val=
      (electionSPSeriesAllocationFlat frame.snd.val).fst+1-((electionRMTGammaClosingFirstRoster frame).forward slot).val := by
  rcases frame with ⟨selected,⟨allocation,positive⟩⟩
  cases allocation with
  | single => exact False.elim (by change 2≤1 at positive;omega)
  | extend node initial =>
    rcases slot with point | (i | point)
    · have count := election_sp_flat_action_ENTIRE_actual_count_preserved true initial (electionRMTCyclicPivotPrefixLabels selected node)
      change (electionSPSeriesAllocationFlat (electionRMTAllocationAction true
        (electionRMTCyclicPivotPrefixLabels selected node) initial)).fst+2=(electionSPSeriesAllocationFlat initial).fst+1+1-0
      change (electionSPSeriesAllocationFlat (electionRMTAllocationAction true
        (electionRMTCyclicPivotPrefixLabels selected node) initial)).fst=(electionSPSeriesAllocationFlat initial).fst at count
      omega
    · have position := election_sp_flat_action_ENTIRE_EVERY_actual_factor_position true initial (electionRMTCyclicPivotPrefixLabels selected node) i
      have bound := ((electionSPSeriesAllocationFlatIndexLabels initial).forward i).isLt
      change ((electionSPSeriesAllocationFlatIndexLabels (electionRMTAllocationAction true
        (electionRMTCyclicPivotPrefixLabels selected node) initial)).forward
        ((electionRMTAllocationIndexLabels true (electionRMTCyclicPivotPrefixLabels selected node) initial).forward i)).val+1=
        (electionSPSeriesAllocationFlat initial).fst+1+1-(((electionSPSeriesAllocationFlatIndexLabels initial).forward i).val+1)
      change ((electionSPSeriesAllocationFlatIndexLabels (electionRMTAllocationAction true
        (electionRMTCyclicPivotPrefixLabels selected node) initial)).forward
        ((electionRMTAllocationIndexLabels true (electionRMTCyclicPivotPrefixLabels selected node) initial).forward i)).val=
        (electionSPSeriesAllocationFlat initial).fst-((electionSPSeriesAllocationFlatIndexLabels initial).forward i).val at position
      omega
    · change 0=(electionSPSeriesAllocationFlat initial).fst+1+1-((electionSPSeriesAllocationFlat initial).fst+2)
      omega


/-- Actual complete physical boundary degree, derived from the original
independent allocation. It is ALWAYS at least THREE. -/
noncomputable def electionRMTPhysicalGammaWordDegree {V : Type} (frame : ElectionRMTIndependentPhysicalGammaFrame V) : Nat :=
  (electionSPSeriesAllocationFlat frame.snd.snd.val).fst+2

noncomputable def electionRMTPhysicalGammaWordRank {V : Type} (frame : ElectionRMTIndependentPhysicalGammaFrame V)
    (slot : ElectionRMTCyclicGammaSlot frame.snd) : Nat :=
  ((electionRMTGammaClosingFirstRoster frame.snd).forward slot).val

theorem election_rmt_word_action_ENTIRE_actual_degree_at_least_THREE {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) : 3≤electionRMTPhysicalGammaWordDegree frame := by
  have positive := frame.snd.snd.property
  have length := election_sp_flat_allocation_ENTIRE_factor_count_literal_positions frame.snd.snd.val
  unfold electionRMTPhysicalGammaWordDegree
  omega

theorem election_rmt_word_action_ENTIRE_actual_slot_rank_bound {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) (slot : ElectionRMTCyclicGammaSlot frame.snd) :
    electionRMTPhysicalGammaWordRank frame slot<electionRMTPhysicalGammaWordDegree frame :=
  ((electionRMTGammaClosingFirstRoster frame.snd).forward slot).isLt

/-- Actual external physical relabeling fixes all cyclic edge positions. -/
theorem election_rmt_word_action_ENTIRE_external_degree {V W : Type}
    (whole : LabelIso V W) (frame : ElectionRMTIndependentPhysicalGammaFrame V) :
    electionRMTPhysicalGammaWordDegree (electionRMTIndependentPhysicalGammaExternal whole frame)=electionRMTPhysicalGammaWordDegree frame :=
  congrArg (fun n => n+2) (election_rmt_word_action_ENTIRE_normalized_action_joint_count false _ frame.snd)

theorem election_rmt_word_action_ENTIRE_external_ALL_slot_ranks {V W : Type}
    (whole : LabelIso V W) (frame : ElectionRMTIndependentPhysicalGammaFrame V) (slot : ElectionRMTCyclicGammaSlot frame.snd) :
    electionRMTPhysicalGammaWordRank (electionRMTIndependentPhysicalGammaExternal whole frame)
      ((electionRMTIndependentPhysicalGammaExternalMatching whole frame).slots.forward slot)=electionRMTPhysicalGammaWordRank frame slot := by
  have same : (electionRMTIndependentPhysicalGammaExternalMatching whole frame).slots=
      electionRMTCyclicGammaFrameActionSlots false
        (electionRMTCyclicPhysicalSurvivorLabels whole frame.fst.val.fst frame.fst.val.snd) frame.snd := by
    exact election_rmt_word_action_ENTIRE_physical_reframing_slots frame
      (electionRMTIndependentPhysicalGammaExternal whole frame) whole
      (electionSPPhysicalPoleActionLabels false (electionRMTCyclicPhysicalSurvivorLabels whole frame.fst.val.fst frame.fst.val.snd))
      (electionRMTCyclicGammaFrameActionMatching false (electionRMTCyclicPhysicalSurvivorLabels whole frame.fst.val.fst frame.fst.val.snd) frame.snd)
      (by
        intro v
        cases v with
        | inl pole => rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl <;> rfl
        | inr _ => rfl)
  exact (congrArg (fun slots : LabelIso (ElectionRMTCyclicGammaSlot frame.snd)
      (ElectionRMTCyclicGammaSlot (electionRMTIndependentPhysicalGammaExternal whole frame).snd) =>
        electionRMTPhysicalGammaWordRank (electionRMTIndependentPhysicalGammaExternal whole frame) (slots.forward slot)) same).trans
    (election_rmt_word_action_ENTIRE_normalized_action_ALL_slot_ranks false _ frame.snd slot)


/-- Physical reflection has the actual cyclic edge action e -> -e. -/
theorem election_rmt_word_action_ENTIRE_reflection_degree {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) :
    electionRMTPhysicalGammaWordDegree (electionRMTIndependentPhysicalGammaReflection frame)=electionRMTPhysicalGammaWordDegree frame :=
  congrArg (fun n => n+2) (election_rmt_word_action_ENTIRE_normalized_action_joint_count true _ frame.snd)

theorem election_rmt_word_action_ENTIRE_reflection_ALL_slot_ranks {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) (slot : ElectionRMTCyclicGammaSlot frame.snd) :
    electionRMTPhysicalGammaWordRank (electionRMTIndependentPhysicalGammaReflection frame)
      ((electionRMTIndependentPhysicalGammaReflectionMatching frame).slots.forward slot)=
      if electionRMTPhysicalGammaWordRank frame slot=0 then 0
      else electionRMTPhysicalGammaWordDegree frame-electionRMTPhysicalGammaWordRank frame slot := by
  have same : (electionRMTIndependentPhysicalGammaReflectionMatching frame).slots=
      electionRMTCyclicGammaFrameActionSlots true
        (electionRMTCyclicPhysicalReflectionPrivateLabels frame.fst.val.fst frame.fst.val.snd) frame.snd := by
    exact election_rmt_word_action_ENTIRE_physical_reframing_slots frame
      (electionRMTIndependentPhysicalGammaReflection frame) (LabelIso.identity V)
      (electionSPPhysicalPoleActionLabels true (electionRMTCyclicPhysicalReflectionPrivateLabels frame.fst.val.fst frame.fst.val.snd))
      (electionRMTCyclicGammaFrameActionMatching true (electionRMTCyclicPhysicalReflectionPrivateLabels frame.fst.val.fst frame.fst.val.snd) frame.snd)
      (by
        intro v
        cases v with
        | inl pole => rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl <;> rfl
        | inr _ => rfl)
  exact (congrArg (fun slots : LabelIso (ElectionRMTCyclicGammaSlot frame.snd)
      (ElectionRMTCyclicGammaSlot (electionRMTIndependentPhysicalGammaReflection frame).snd) =>
        electionRMTPhysicalGammaWordRank (electionRMTIndependentPhysicalGammaReflection frame) (slots.forward slot)) same).trans
    (election_rmt_word_action_ENTIRE_normalized_action_ALL_slot_ranks true _ frame.snd slot)


/-- Actual physical closing pivot has the derived cyclic edge action
 e -> d-ONE-e, exchanging closing and final with no lost private stock. -/
theorem election_rmt_word_action_ENTIRE_pivot_degree {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) :
    electionRMTPhysicalGammaWordDegree (electionRMTIndependentPhysicalGammaPivot frame)=electionRMTPhysicalGammaWordDegree frame := by
  have outer := election_rmt_word_action_ENTIRE_normalized_action_joint_count false
    (electionRMTIndependentPhysicalGammaPivotPrivateLabels frame) (electionRMTCyclicGammaPivotFrame frame.snd)
  have inner := election_rmt_word_action_ENTIRE_normalized_pivot_joint_count frame.snd
  exact congrArg (fun n => n+2) (outer.trans inner)

theorem election_rmt_word_action_ENTIRE_pivot_ALL_slot_ranks {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) (slot : ElectionRMTCyclicGammaSlot frame.snd) :
    electionRMTPhysicalGammaWordRank (electionRMTIndependentPhysicalGammaPivot frame)
      ((electionRMTIndependentPhysicalGammaPivotMatching frame).slots.forward slot)=
      electionRMTPhysicalGammaWordDegree frame-1-electionRMTPhysicalGammaWordRank frame slot := by
  unfold electionRMTPhysicalGammaWordRank electionRMTIndependentPhysicalGammaPivotMatching
  rw [election_rmt_word_action_ENTIRE_physical_reframing_slots]
  have outer := election_rmt_word_action_ENTIRE_normalized_action_ALL_slot_ranks false
    (electionRMTIndependentPhysicalGammaPivotPrivateLabels frame) (electionRMTCyclicGammaPivotFrame frame.snd)
    ((electionRMTCyclicGammaPivotSlots frame.snd).forward slot)
  have inner := election_rmt_word_action_ENTIRE_normalized_pivot_ALL_slot_ranks frame.snd slot
  change _=(electionSPSeriesAllocationFlat frame.snd.snd.val).fst+2-1-((electionRMTGammaClosingFirstRoster frame.snd).forward slot).val
  have reduce : (electionSPSeriesAllocationFlat frame.snd.snd.val).fst+2-1=(electionSPSeriesAllocationFlat frame.snd.snd.val).fst+1 := by omega
  rw [reduce]
  exact outer.trans inner

/-- Physical matching composition retains the actual composed slot map. -/
theorem election_rmt_word_action_ENTIRE_physical_composition_slots {V W Z : Type}
    {source : ElectionRMTIndependentPhysicalGammaFrame V} {middle : ElectionRMTIndependentPhysicalGammaFrame W}
    {target : ElectionRMTIndependentPhysicalGammaFrame Z} {whole : LabelIso V W} {next : LabelIso W Z}
    (first : ElectionRMTIndependentPhysicalGammaMatching source middle whole)
    (second : ElectionRMTIndependentPhysicalGammaMatching middle target next) :
    (electionRMTIndependentPhysicalGammaMatchingCompose first second).slots=first.slots.trans second.slots := by
  unfold electionRMTIndependentPhysicalGammaMatchingCompose
  exact election_rmt_word_action_ENTIRE_transport_matching_slots (by
    apply label_iso_ext
    intro v
    let mid := electionPhysicalReferenceLabels middle.fst.val.fst middle.fst.val.snd middle.fst.property
    let new := electionPhysicalReferenceLabels target.fst.val.fst target.fst.val.snd target.fst.property
    change new.forward (next.forward (mid.backward (mid.forward (whole.forward
      ((electionPhysicalReferenceLabels source.fst.val.fst source.fst.val.snd source.fst.property).backward v)))))=_
    rw [mid.left_inverse]
    rfl) (first.trans second)

theorem election_rmt_word_action_ENTIRE_physical_composition_exchange {V W Z : Type}
    {source : ElectionRMTIndependentPhysicalGammaFrame V} {middle : ElectionRMTIndependentPhysicalGammaFrame W}
    {target : ElectionRMTIndependentPhysicalGammaFrame Z} {whole : LabelIso V W} {next : LabelIso W Z}
    (first : ElectionRMTIndependentPhysicalGammaMatching source middle whole)
    (second : ElectionRMTIndependentPhysicalGammaMatching middle target next) :
    (electionRMTIndependentPhysicalGammaMatchingCompose first second).exchange=
      fun slot => Bool.xor (first.exchange slot) (second.exchange (first.slots.forward slot)) := by
  unfold electionRMTIndependentPhysicalGammaMatchingCompose
  exact election_rmt_word_action_ENTIRE_transport_matching_exchange (by
    apply label_iso_ext
    intro v
    let mid := electionPhysicalReferenceLabels middle.fst.val.fst middle.fst.val.snd middle.fst.property
    let new := electionPhysicalReferenceLabels target.fst.val.fst target.fst.val.snd target.fst.property
    change new.forward (next.forward (mid.backward (mid.forward (whole.forward
      ((electionPhysicalReferenceLabels source.fst.val.fst source.fst.val.snd source.fst.property).backward v)))))=_
    rw [mid.left_inverse]
    rfl) (first.trans second)

/-- The actual physical rotation advances EVERY cyclic edge one slot. -/
theorem election_rmt_word_action_ENTIRE_rotation_degree {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) :
    electionRMTPhysicalGammaWordDegree (electionRMTIndependentPhysicalGammaRotation frame)=electionRMTPhysicalGammaWordDegree frame :=
  (election_rmt_word_action_ENTIRE_reflection_degree (electionRMTIndependentPhysicalGammaPivot frame)).trans
    (election_rmt_word_action_ENTIRE_pivot_degree frame)

theorem election_rmt_word_action_ENTIRE_rotation_ALL_slot_ranks {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) (slot : ElectionRMTCyclicGammaSlot frame.snd) :
    electionRMTPhysicalGammaWordRank (electionRMTIndependentPhysicalGammaRotation frame)
      ((electionRMTIndependentPhysicalGammaRotationMatching frame).slots.forward slot)=
      (electionRMTPhysicalGammaWordRank frame slot+1)%electionRMTPhysicalGammaWordDegree frame := by
  unfold electionRMTIndependentPhysicalGammaRotationMatching
  rw [election_rmt_word_action_ENTIRE_physical_composition_slots]
  have first := election_rmt_word_action_ENTIRE_pivot_ALL_slot_ranks frame slot
  have second := election_rmt_word_action_ENTIRE_reflection_ALL_slot_ranks (electionRMTIndependentPhysicalGammaPivot frame)
    ((electionRMTIndependentPhysicalGammaPivotMatching frame).slots.forward slot)
  have positive := election_rmt_word_action_ENTIRE_actual_degree_at_least_THREE frame
  have bound := election_rmt_word_action_ENTIRE_actual_slot_rank_bound frame slot
  change electionRMTPhysicalGammaWordRank (electionRMTIndependentPhysicalGammaReflection (electionRMTIndependentPhysicalGammaPivot frame))
    ((electionRMTIndependentPhysicalGammaReflectionMatching (electionRMTIndependentPhysicalGammaPivot frame)).slots.forward
      ((electionRMTIndependentPhysicalGammaPivotMatching frame).slots.forward slot))=_
  rw [second,first,election_rmt_word_action_ENTIRE_pivot_degree]
  split
  · rename_i zero
    have exactLast : electionRMTPhysicalGammaWordRank frame slot+1=electionRMTPhysicalGammaWordDegree frame := by omega
    rw [exactLast,Nat.mod_self]
  · rename_i nonzero
    have short : electionRMTPhysicalGammaWordRank frame slot+1<electionRMTPhysicalGammaWordDegree frame := by omega
    rw [Nat.mod_eq_of_lt short]
    omega

/-- Identity physical matching retains EVERY actual slot. -/
theorem election_rmt_word_action_ENTIRE_identity_slots {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) :
    (electionRMTIndependentPhysicalGammaIdentityMatching frame).slots=LabelIso.identity _ := by
  unfold electionRMTIndependentPhysicalGammaIdentityMatching electionRMTIndependentPhysicalGammaMatchingFromNormalized
  exact election_rmt_word_action_ENTIRE_transport_matching_slots (by
    apply label_iso_ext
    intro v
    let reference := electionPhysicalReferenceLabels frame.fst.val.fst frame.fst.val.snd frame.fst.property
    change v=reference.forward (reference.backward v)
    exact (reference.right_inverse v).symm) _

/-- EVERY finite actual rotation preserves the same complete degree. -/
theorem election_rmt_word_action_ENTIRE_rotation_POWER_degree {V : Type} (power : Nat)
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) :
    electionRMTPhysicalGammaWordDegree (electionRMTIndependentPhysicalGammaRotationPower power frame)=electionRMTPhysicalGammaWordDegree frame := by
  induction power generalizing frame with
  | zero => rfl
  | succ power ih =>
    exact (ih (electionRMTIndependentPhysicalGammaRotation frame)).trans
      (election_rmt_word_action_ENTIRE_rotation_degree frame)

/-- ALL actual rotation powers have the derived modulo-d action e -> e+p. -/
theorem election_rmt_word_action_ENTIRE_rotation_POWER_ALL_slot_ranks {V : Type} (power : Nat)
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) (slot : ElectionRMTCyclicGammaSlot frame.snd) :
    electionRMTPhysicalGammaWordRank (electionRMTIndependentPhysicalGammaRotationPower power frame)
      ((electionRMTIndependentPhysicalGammaRotationPowerMatching power frame).slots.forward slot)=
      (electionRMTPhysicalGammaWordRank frame slot+power)%electionRMTPhysicalGammaWordDegree frame := by
  induction power generalizing frame with
  | zero =>
    change electionRMTPhysicalGammaWordRank frame
      ((electionRMTIndependentPhysicalGammaIdentityMatching frame).slots.forward slot)=_
    rw [election_rmt_word_action_ENTIRE_identity_slots]
    exact (Nat.mod_eq_of_lt (election_rmt_word_action_ENTIRE_actual_slot_rank_bound frame slot)).symm
  | succ power ih =>
    change electionRMTPhysicalGammaWordRank (electionRMTIndependentPhysicalGammaRotationPower power
      (electionRMTIndependentPhysicalGammaRotation frame))
      ((electionRMTIndependentPhysicalGammaMatchingCompose (electionRMTIndependentPhysicalGammaRotationMatching frame)
        (electionRMTIndependentPhysicalGammaRotationPowerMatching power (electionRMTIndependentPhysicalGammaRotation frame))).slots.forward slot)=_
    rw [election_rmt_word_action_ENTIRE_physical_composition_slots]
    change electionRMTPhysicalGammaWordRank (electionRMTIndependentPhysicalGammaRotationPower power
      (electionRMTIndependentPhysicalGammaRotation frame))
      ((electionRMTIndependentPhysicalGammaRotationPowerMatching power (electionRMTIndependentPhysicalGammaRotation frame)).slots.forward
        ((electionRMTIndependentPhysicalGammaRotationMatching frame).slots.forward slot))=_
    rw [ih,election_rmt_word_action_ENTIRE_rotation_ALL_slot_ranks,election_rmt_word_action_ENTIRE_rotation_degree,Nat.mod_add_mod]
    exact congrArg (fun n => n%electionRMTPhysicalGammaWordDegree frame) (by omega)

/-- Reflection edge rank is -e modulo the actual degree, including ZERO. -/
theorem election_rmt_word_action_ENTIRE_reflection_ALL_slot_ranks_MOD {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) (slot : ElectionRMTCyclicGammaSlot frame.snd) :
    electionRMTPhysicalGammaWordRank (electionRMTIndependentPhysicalGammaReflection frame)
      ((electionRMTIndependentPhysicalGammaReflectionMatching frame).slots.forward slot)=
      (electionRMTPhysicalGammaWordDegree frame-electionRMTPhysicalGammaWordRank frame slot)%electionRMTPhysicalGammaWordDegree frame := by
  rw [election_rmt_word_action_ENTIRE_reflection_ALL_slot_ranks]
  have bound := election_rmt_word_action_ENTIRE_actual_slot_rank_bound frame slot
  split
  · rename_i zero
    rw [zero,Nat.sub_zero,Nat.mod_self]
  · rename_i nonzero
    exact (Nat.mod_eq_of_lt (by omega)).symm

/-- ALL original signed phases retain the complete physical degree. -/
theorem election_rmt_word_action_ENTIRE_signed_PHASE_degree {V : Type} {degree : Nat}
    (phase : Fin degree×Bool) (frame : ElectionRMTIndependentPhysicalGammaFrame V) :
    electionRMTPhysicalGammaWordDegree (electionRMTIndependentPhysicalGammaSignedPhase phase frame)=electionRMTPhysicalGammaWordDegree frame := by
  rcases phase with ⟨power,sign⟩
  cases sign with
  | false => exact election_rmt_word_action_ENTIRE_rotation_POWER_degree power.val frame
  | true =>
    exact (election_rmt_word_action_ENTIRE_rotation_POWER_degree power.val _).trans
      (election_rmt_word_action_ENTIRE_reflection_degree frame)

/-- EACH actual Gamma at EVERY original signed phase has the literal
cyclic edge action e -> e+p or p-e, modulo the ACTUAL physical degree. -/
theorem election_rmt_word_action_ENTIRE_signed_PHASE_ALL_slot_ranks {V : Type} {degree : Nat}
    (phase : Fin degree×Bool) (frame : ElectionRMTIndependentPhysicalGammaFrame V)
    (slot : ElectionRMTCyclicGammaSlot frame.snd) :
    electionRMTPhysicalGammaWordRank (electionRMTIndependentPhysicalGammaSignedPhase phase frame)
      ((electionRMTIndependentPhysicalGammaSignedPhaseMatching phase frame).slots.forward slot)=
      ((if phase.snd then electionRMTPhysicalGammaWordDegree frame-electionRMTPhysicalGammaWordRank frame slot
        else electionRMTPhysicalGammaWordRank frame slot)+phase.fst.val)%electionRMTPhysicalGammaWordDegree frame := by
  rcases phase with ⟨power,sign⟩
  cases sign with
  | false => exact election_rmt_word_action_ENTIRE_rotation_POWER_ALL_slot_ranks power.val frame slot
  | true =>
    unfold electionRMTIndependentPhysicalGammaSignedPhaseMatching
    rw [election_rmt_word_action_ENTIRE_physical_composition_slots]
    change electionRMTPhysicalGammaWordRank (electionRMTIndependentPhysicalGammaRotationPower power.val
      (electionRMTIndependentPhysicalGammaReflection frame))
      ((electionRMTIndependentPhysicalGammaRotationPowerMatching power.val (electionRMTIndependentPhysicalGammaReflection frame)).slots.forward
        ((electionRMTIndependentPhysicalGammaReflectionMatching frame).slots.forward slot))=_
    rw [election_rmt_word_action_ENTIRE_rotation_POWER_ALL_slot_ranks,
      election_rmt_word_action_ENTIRE_reflection_ALL_slot_ranks_MOD,election_rmt_word_action_ENTIRE_reflection_degree,Nat.mod_add_mod]
    rfl

/-- Actual compensated return retains the complete degree. -/
theorem election_rmt_word_action_ENTIRE_compensated_degree {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) :
    electionRMTPhysicalGammaWordDegree (electionRMTIndependentPhysicalGammaCompensated permutation phase frame)=electionRMTPhysicalGammaWordDegree frame :=
  (election_rmt_word_action_ENTIRE_signed_PHASE_degree (electionRMTPhysicalDihedralPhaseInverse phase) _).trans
    (election_rmt_word_action_ENTIRE_external_degree permutation frame)

/-- ALL actual compensated slot actions are derived from the original
external relabel and inverse signed phase, with arbitrary physical sigma. -/
theorem election_rmt_word_action_ENTIRE_compensated_ALL_slot_ranks {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) (slot : ElectionRMTCyclicGammaSlot frame.snd) :
    electionRMTPhysicalGammaWordRank (electionRMTIndependentPhysicalGammaCompensated permutation phase frame)
      ((electionRMTIndependentPhysicalGammaCompensatedMatching permutation phase frame).slots.forward slot)=
      ((if (electionRMTPhysicalDihedralPhaseInverse phase).snd then
        electionRMTPhysicalGammaWordDegree frame-electionRMTPhysicalGammaWordRank frame slot
        else electionRMTPhysicalGammaWordRank frame slot)+(electionRMTPhysicalDihedralPhaseInverse phase).fst.val)%electionRMTPhysicalGammaWordDegree frame := by
  unfold electionRMTIndependentPhysicalGammaCompensatedMatching
  rw [election_rmt_word_action_ENTIRE_physical_composition_slots]
  change electionRMTPhysicalGammaWordRank (electionRMTIndependentPhysicalGammaSignedPhase (electionRMTPhysicalDihedralPhaseInverse phase)
    (electionRMTIndependentPhysicalGammaExternal permutation frame))
    ((electionRMTIndependentPhysicalGammaSignedPhaseMatching (electionRMTPhysicalDihedralPhaseInverse phase)
      (electionRMTIndependentPhysicalGammaExternal permutation frame)).slots.forward
      ((electionRMTIndependentPhysicalGammaExternalMatching permutation frame).slots.forward slot))=_
  rw [election_rmt_word_action_ENTIRE_signed_PHASE_ALL_slot_ranks,
    election_rmt_word_action_ENTIRE_external_ALL_slot_ranks,election_rmt_word_action_ENTIRE_external_degree]

/-- Local pole mode is the signed orientation with precisely the original
closing-cell gauge at its TWO ends. This is a property to derive. -/
def ElectionRMTPhysicalGammaClosingGauge {V W : Type}
    {source : ElectionRMTIndependentPhysicalGammaFrame V} {target : ElectionRMTIndependentPhysicalGammaFrame W}
    {whole : LabelIso V W} (matching : ElectionRMTIndependentPhysicalGammaMatching source target whole)
    (sign : Bool) : Prop :=
  ∀ slot,matching.exchange slot=Bool.xor sign
    (Bool.xor (decide (electionRMTPhysicalGammaWordRank source slot=0))
      (decide (electionRMTPhysicalGammaWordRank target (matching.slots.forward slot)=0)))

/-- Closing gauges telescope under the ACTUAL composition; no additional
pole choices or graph multiplicities are introduced. -/
theorem election_rmt_word_action_ENTIRE_closing_gauge_COMPOSITION {V W Z : Type}
    {source : ElectionRMTIndependentPhysicalGammaFrame V} {middle : ElectionRMTIndependentPhysicalGammaFrame W}
    {target : ElectionRMTIndependentPhysicalGammaFrame Z} {whole : LabelIso V W} {next : LabelIso W Z}
    (first : ElectionRMTIndependentPhysicalGammaMatching source middle whole)
    (second : ElectionRMTIndependentPhysicalGammaMatching middle target next) (left right : Bool)
    (firstGauge : ElectionRMTPhysicalGammaClosingGauge first left)
    (secondGauge : ElectionRMTPhysicalGammaClosingGauge second right) :
    ElectionRMTPhysicalGammaClosingGauge (electionRMTIndependentPhysicalGammaMatchingCompose first second) (Bool.xor left right) := by
  intro slot
  rw [election_rmt_word_action_ENTIRE_physical_composition_exchange,
    election_rmt_word_action_ENTIRE_physical_composition_slots]
  change Bool.xor (first.exchange slot) (second.exchange (first.slots.forward slot))=_
  rw [firstGauge slot,secondGauge (first.slots.forward slot)]
  dsimp only [LabelIso.trans]
  have algebra (a b c l r : Bool) :
      Bool.xor (Bool.xor l (Bool.xor a b)) (Bool.xor r (Bool.xor b c))=
        Bool.xor (Bool.xor l r) (Bool.xor a c) := by
    cases a <;> cases b <;> cases c <;> cases l <;> cases r <;> rfl
  exact algebra _ _ _ left right


theorem election_rmt_word_action_ENTIRE_external_closing_gauge {V W : Type}
    (whole : LabelIso V W) (frame : ElectionRMTIndependentPhysicalGammaFrame V) :
    ElectionRMTPhysicalGammaClosingGauge (electionRMTIndependentPhysicalGammaExternalMatching whole frame) false := by
  have same : (electionRMTIndependentPhysicalGammaExternalMatching whole frame).exchange=(fun _ => false) := by
    exact election_rmt_word_action_ENTIRE_physical_reframing_exchange frame
      (electionRMTIndependentPhysicalGammaExternal whole frame) whole
      (electionSPPhysicalPoleActionLabels false (electionRMTCyclicPhysicalSurvivorLabels whole frame.fst.val.fst frame.fst.val.snd))
      (electionRMTCyclicGammaFrameActionMatching false (electionRMTCyclicPhysicalSurvivorLabels whole frame.fst.val.fst frame.fst.val.snd) frame.snd)
      (by
        intro v
        cases v with
        | inl pole => rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl <;> rfl
        | inr _ => rfl)
  intro slot
  unfold ElectionRMTPhysicalGammaClosingGauge at *
  rw [same,election_rmt_word_action_ENTIRE_external_ALL_slot_ranks]
  cases decide (electionRMTPhysicalGammaWordRank frame slot=0) <;> rfl

theorem election_rmt_word_action_ENTIRE_reflection_closing_gauge {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) :
    ElectionRMTPhysicalGammaClosingGauge (electionRMTIndependentPhysicalGammaReflectionMatching frame) true := by
  have same : (electionRMTIndependentPhysicalGammaReflectionMatching frame).exchange=(fun _ => true) := by
    exact election_rmt_word_action_ENTIRE_physical_reframing_exchange frame
      (electionRMTIndependentPhysicalGammaReflection frame) (LabelIso.identity V)
      (electionSPPhysicalPoleActionLabels true (electionRMTCyclicPhysicalReflectionPrivateLabels frame.fst.val.fst frame.fst.val.snd))
      (electionRMTCyclicGammaFrameActionMatching true (electionRMTCyclicPhysicalReflectionPrivateLabels frame.fst.val.fst frame.fst.val.snd) frame.snd)
      (by
        intro v
        cases v with
        | inl pole => rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl <;> rfl
        | inr _ => rfl)
  intro slot
  rw [same,election_rmt_word_action_ENTIRE_reflection_ALL_slot_ranks]
  have positive := election_rmt_word_action_ENTIRE_actual_degree_at_least_THREE frame
  have bound := election_rmt_word_action_ENTIRE_actual_slot_rank_bound frame slot
  by_cases zero : electionRMTPhysicalGammaWordRank frame slot=0
  · simp only [zero,ite_true,decide_true];rfl
  · have nonzero : electionRMTPhysicalGammaWordDegree frame-electionRMTPhysicalGammaWordRank frame slot≠0 := by omega
    simp only [ite_eq_right zero,decide_eq_false_iff_not.mpr zero,decide_eq_false_iff_not.mpr nonzero]
    rfl

/-- The actual closing/final pivot mode, including empty private stocks. -/
theorem election_rmt_word_action_ENTIRE_pivot_original_exchange {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) (slot : ElectionRMTCyclicGammaSlot frame.snd) :
    (electionRMTIndependentPhysicalGammaPivotMatching frame).exchange slot=electionRMTCyclicGammaPivotExchange frame.snd slot := by
  unfold electionRMTIndependentPhysicalGammaPivotMatching
  rw [election_rmt_word_action_ENTIRE_physical_reframing_exchange]
  change Bool.xor (electionRMTCyclicGammaPivotExchange frame.snd slot) false=_
  cases electionRMTCyclicGammaPivotExchange frame.snd slot <;> rfl

theorem election_rmt_word_action_ENTIRE_pivot_closing_gauge {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) :
    ElectionRMTPhysicalGammaClosingGauge (electionRMTIndependentPhysicalGammaPivotMatching frame) true := by
  intro slot
  rw [election_rmt_word_action_ENTIRE_pivot_original_exchange,election_rmt_word_action_ENTIRE_pivot_ALL_slot_ranks]
  rcases frame with ⟨pair,selected,⟨allocation,positive⟩⟩
  cases allocation with
  | single => exact False.elim (by change 2≤1 at positive;omega)
  | extend node initial =>
    rcases slot with point | (i | point)
    · change false=Bool.xor true (Bool.xor (decide ((0 : Nat)=0))
        (decide ((electionSPSeriesAllocationFlat initial).fst+3-1-0=0)))
      have nonzero : (electionSPSeriesAllocationFlat initial).fst+3-1-0≠0 := by omega
      simp only [decide_true,decide_eq_false_iff_not.mpr nonzero];rfl
    · let rank := ((electionSPSeriesAllocationFlatIndexLabels initial).forward i).val
      have bound : rank<(electionSPSeriesAllocationFlat initial).fst+1 := ((electionSPSeriesAllocationFlatIndexLabels initial).forward i).isLt
      change true=Bool.xor true (Bool.xor (decide (rank+1=0))
        (decide ((electionSPSeriesAllocationFlat initial).fst+3-1-(rank+1)=0)))
      have oldNonzero : rank+1≠0 := by omega
      have newNonzero : (electionSPSeriesAllocationFlat initial).fst+3-1-(rank+1)≠0 := by omega
      simp only [decide_eq_false_iff_not.mpr oldNonzero,decide_eq_false_iff_not.mpr newNonzero];rfl
    · change false=Bool.xor true (Bool.xor (decide ((electionSPSeriesAllocationFlat initial).fst+3-1=0))
        (decide ((electionSPSeriesAllocationFlat initial).fst+3-1-((electionSPSeriesAllocationFlat initial).fst+2)=0)))
      have oldNonzero : (electionSPSeriesAllocationFlat initial).fst+3-1≠0 := by omega
      have newZero : (electionSPSeriesAllocationFlat initial).fst+3-1-((electionSPSeriesAllocationFlat initial).fst+2)=0 := by omega
      simp only [decide_eq_false_iff_not.mpr oldNonzero,newZero,decide_true];rfl

theorem election_rmt_word_action_ENTIRE_rotation_closing_gauge {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) :
    ElectionRMTPhysicalGammaClosingGauge (electionRMTIndependentPhysicalGammaRotationMatching frame) false :=
  election_rmt_word_action_ENTIRE_closing_gauge_COMPOSITION _ _ true true
    (election_rmt_word_action_ENTIRE_pivot_closing_gauge frame)
    (election_rmt_word_action_ENTIRE_reflection_closing_gauge (electionRMTIndependentPhysicalGammaPivot frame))

theorem election_rmt_word_action_ENTIRE_identity_closing_gauge {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) :
    ElectionRMTPhysicalGammaClosingGauge (electionRMTIndependentPhysicalGammaIdentityMatching frame) false := by
  have same : (electionRMTIndependentPhysicalGammaIdentityMatching frame).exchange=(fun _ => false) := by
    unfold electionRMTIndependentPhysicalGammaIdentityMatching electionRMTIndependentPhysicalGammaMatchingFromNormalized
    exact election_rmt_word_action_ENTIRE_transport_matching_exchange (by
      apply label_iso_ext
      intro v
      let reference := electionPhysicalReferenceLabels frame.fst.val.fst frame.fst.val.snd frame.fst.property
      change v=reference.forward (reference.backward v)
      exact (reference.right_inverse v).symm) _
  intro slot
  rw [same,election_rmt_word_action_ENTIRE_identity_slots]
  change false=Bool.xor false (Bool.xor (decide (electionRMTPhysicalGammaWordRank frame slot=0)) (decide (electionRMTPhysicalGammaWordRank frame slot=0)))
  cases decide (electionRMTPhysicalGammaWordRank frame slot=0) <;> rfl

theorem election_rmt_word_action_ENTIRE_rotation_POWER_closing_gauge {V : Type} (power : Nat)
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) :
    ElectionRMTPhysicalGammaClosingGauge (electionRMTIndependentPhysicalGammaRotationPowerMatching power frame) false := by
  induction power generalizing frame with
  | zero => exact election_rmt_word_action_ENTIRE_identity_closing_gauge frame
  | succ power ih =>
    exact election_rmt_word_action_ENTIRE_closing_gauge_COMPOSITION _ _ false false
      (election_rmt_word_action_ENTIRE_rotation_closing_gauge frame) (ih (electionRMTIndependentPhysicalGammaRotation frame))

/-- The actual local Gamma pole exchange at EVERY original signed phase
is derived, including the closing edge gauge at BOTH source/target cells. -/
theorem election_rmt_word_action_ENTIRE_signed_PHASE_closing_gauge {V : Type} {degree : Nat}
    (phase : Fin degree×Bool) (frame : ElectionRMTIndependentPhysicalGammaFrame V) :
    ElectionRMTPhysicalGammaClosingGauge (electionRMTIndependentPhysicalGammaSignedPhaseMatching phase frame) phase.snd := by
  rcases phase with ⟨power,sign⟩
  cases sign with
  | false => exact election_rmt_word_action_ENTIRE_rotation_POWER_closing_gauge power.val frame
  | true =>
    exact election_rmt_word_action_ENTIRE_closing_gauge_COMPOSITION _ _ true false
      (election_rmt_word_action_ENTIRE_reflection_closing_gauge frame)
      (election_rmt_word_action_ENTIRE_rotation_POWER_closing_gauge power.val (electionRMTIndependentPhysicalGammaReflection frame))

/-- ENTIRE actual compensated matching obeys the original closing gauge,
with arbitrary external sigma and no involution assumption. -/
theorem election_rmt_word_action_ENTIRE_compensated_closing_gauge {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) :
    ElectionRMTPhysicalGammaClosingGauge (electionRMTIndependentPhysicalGammaCompensatedMatching permutation phase frame) phase.snd := by
  have gauge := election_rmt_word_action_ENTIRE_closing_gauge_COMPOSITION _ _ false (electionRMTPhysicalDihedralPhaseInverse phase).snd
    (election_rmt_word_action_ENTIRE_external_closing_gauge permutation frame)
    (election_rmt_word_action_ENTIRE_signed_PHASE_closing_gauge (electionRMTPhysicalDihedralPhaseInverse phase) (electionRMTIndependentPhysicalGammaExternal permutation frame))
  have sign : Bool.xor false (electionRMTPhysicalDihedralPhaseInverse phase).snd=phase.snd := by
    change Bool.xor false phase.snd=phase.snd
    cases phase.snd <;> rfl
  rw [sign] at gauge
  exact gauge

/-- EVERY actual private transport retains its literal WHOLE physical
sigma coordinate, independently of graph/native payload or local pole mode. -/
theorem election_rmt_word_action_ENTIRE_matching_ALL_private_physical_coordinates {V W : Type}
    {source : ElectionRMTIndependentPhysicalGammaFrame V} {target : ElectionRMTIndependentPhysicalGammaFrame W}
    {whole : LabelIso V W} (matching : ElectionRMTIndependentPhysicalGammaMatching source target whole)
    (slot : ElectionRMTCyclicGammaSlot source.snd) (v : ElectionRMTCyclicGammaCell source.snd slot) :
    ((electionRMTPhysicalGammaWordOwnerCellLabels target (matching.slots.forward slot)).forward
      ((matching.privateLabels slot).forward v)).val.val=
      whole.forward (((electionRMTPhysicalGammaWordOwnerCellLabels source slot).forward v).val.val) := by
  let old := electionPhysicalReferenceLabels source.fst.val.fst source.fst.val.snd source.fst.property
  let new := electionPhysicalReferenceLabels target.fst.val.fst target.fst.val.snd target.fst.property
  have coordinates := congrArg new.backward (matching.compatible slot (Sum.inr v))
  have physical : new.backward (electionRMTCyclicGammaEmbedding target.snd (matching.slots.forward slot)
      (Sum.inr ((matching.privateLabels slot).forward v)))=
      whole.forward (old.backward (electionRMTCyclicGammaEmbedding source.snd slot (Sum.inr v))) := by
    cases mode : matching.exchange slot <;> rw [mode] at coordinates <;>
      change new.backward (new.forward (whole.forward (old.backward (electionRMTCyclicGammaEmbedding source.snd slot (Sum.inr v)))))=
        new.backward (electionRMTCyclicGammaEmbedding target.snd (matching.slots.forward slot)
          (Sum.inr ((matching.privateLabels slot).forward v))) at coordinates <;>
      rw [new.left_inverse] at coordinates <;> exact coordinates.symm
  exact (election_rmt_word_coordinates_ENTIRE_EVERY_private_cell_SAME_physical_vertex target _ _).trans
    (physical.trans (congrArg whole.forward
      (election_rmt_word_coordinates_ENTIRE_EVERY_private_cell_SAME_physical_vertex source slot v).symm))

/-- ALL actual off-WORD physical vertices move to the actual matched
owner cell. The original private stocks and arbitrary sigma are untouched. -/
theorem election_rmt_word_action_ENTIRE_matching_ALL_original_WORD_owners {V W : Type}
    {source : ElectionRMTIndependentPhysicalGammaFrame V} {target : ElectionRMTIndependentPhysicalGammaFrame W}
    {whole : LabelIso V W} (matching : ElectionRMTIndependentPhysicalGammaMatching source target whole)
    (v : {v : V // ∀ position,v≠(electionRMTPhysicalFrameWordOwner source).boundary position}) :
    ∃ w : {v : W // ∀ position,v≠(electionRMTPhysicalFrameWordOwner target).boundary position},
      w.val=whole.forward v.val ∧
      ((electionRMTPhysicalFrameWordOwner target).owner w).val=
        electionRMTPhysicalGammaWordRank target (matching.slots.forward
          ((electionRMTGammaClosingFirstRoster source.snd).backward ((electionRMTPhysicalFrameWordOwner source).owner v))) := by
  let roster := electionRMTGammaClosingFirstRoster source.snd
  let cell := (electionRMTPhysicalFrameWordOwner source).owner v
  let slot := roster.backward cell
  let ownerCell : ElectionRMTCompleteWordOwnerCell (electionRMTPhysicalFrameWordOwner source) (roster.forward slot) :=
    ⟨v,(roster.right_inverse cell).symm⟩
  let original := (electionRMTPhysicalGammaWordOwnerCellLabels source slot).backward ownerCell
  let next := (electionRMTPhysicalGammaWordOwnerCellLabels target (matching.slots.forward slot)).forward
    ((matching.privateLabels slot).forward original)
  have originalSame : ((electionRMTPhysicalGammaWordOwnerCellLabels source slot).forward original).val.val=v.val :=
    congrArg (fun x : ElectionRMTCompleteWordOwnerCell (electionRMTPhysicalFrameWordOwner source) (roster.forward slot) => x.val.val)
      ((electionRMTPhysicalGammaWordOwnerCellLabels source slot).right_inverse ownerCell)
  exact ⟨next.val,(election_rmt_word_action_ENTIRE_matching_ALL_private_physical_coordinates matching slot original).trans
    (congrArg whole.forward originalSame),congrArg Fin.val next.property⟩

/-- At EVERY actual signed phase, EACH independent original off-WORD
owner follows the DERIVED cyclic edge action e+p or p-e. -/
theorem election_rmt_word_action_ENTIRE_signed_PHASE_ALL_physical_WORD_owners {V : Type} {degree : Nat}
    (phase : Fin degree×Bool) (frame : ElectionRMTIndependentPhysicalGammaFrame V)
    (v : {v : V // ∀ position,v≠(electionRMTPhysicalFrameWordOwner frame).boundary position}) :
    ∃ w : {v : V // ∀ position,v≠(electionRMTPhysicalFrameWordOwner (electionRMTIndependentPhysicalGammaSignedPhase phase frame)).boundary position},
      w.val=v.val ∧
      ((electionRMTPhysicalFrameWordOwner (electionRMTIndependentPhysicalGammaSignedPhase phase frame)).owner w).val=
        ((if phase.snd then electionRMTPhysicalGammaWordDegree frame-((electionRMTPhysicalFrameWordOwner frame).owner v).val
          else ((electionRMTPhysicalFrameWordOwner frame).owner v).val)+phase.fst.val)%electionRMTPhysicalGammaWordDegree frame := by
  obtain ⟨w,physical,owner⟩ := election_rmt_word_action_ENTIRE_matching_ALL_original_WORD_owners
    (electionRMTIndependentPhysicalGammaSignedPhaseMatching phase frame) v
  refine ⟨w,physical,owner.trans ?_⟩
  rw [election_rmt_word_action_ENTIRE_signed_PHASE_ALL_slot_ranks]
  have original := congrArg Fin.val ((electionRMTGammaClosingFirstRoster frame.snd).right_inverse ((electionRMTPhysicalFrameWordOwner frame).owner v))
  change electionRMTPhysicalGammaWordRank frame
    ((electionRMTGammaClosingFirstRoster frame.snd).backward ((electionRMTPhysicalFrameWordOwner frame).owner v))=
    ((electionRMTPhysicalFrameWordOwner frame).owner v).val at original
  rw [original]

/-- At EVERY actual compensated return, ALL original off-WORD physical
vertices follow sigma and the DERIVED inverse-phase owner action. -/
theorem election_rmt_word_action_ENTIRE_compensated_ALL_physical_WORD_owners {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentPhysicalGammaFrame V)
    (v : {v : V // ∀ position,v≠(electionRMTPhysicalFrameWordOwner frame).boundary position}) :
    ∃ w : {v : V // ∀ position,v≠(electionRMTPhysicalFrameWordOwner (electionRMTIndependentPhysicalGammaCompensated permutation phase frame)).boundary position},
      w.val=permutation.forward v.val ∧
      ((electionRMTPhysicalFrameWordOwner (electionRMTIndependentPhysicalGammaCompensated permutation phase frame)).owner w).val=
        ((if (electionRMTPhysicalDihedralPhaseInverse phase).snd then
          electionRMTPhysicalGammaWordDegree frame-((electionRMTPhysicalFrameWordOwner frame).owner v).val
          else ((electionRMTPhysicalFrameWordOwner frame).owner v).val)+(electionRMTPhysicalDihedralPhaseInverse phase).fst.val)%electionRMTPhysicalGammaWordDegree frame := by
  obtain ⟨w,physical,owner⟩ := election_rmt_word_action_ENTIRE_matching_ALL_original_WORD_owners
    (electionRMTIndependentPhysicalGammaCompensatedMatching permutation phase frame) v
  refine ⟨w,physical,owner.trans ?_⟩
  rw [election_rmt_word_action_ENTIRE_compensated_ALL_slot_ranks]
  have original := congrArg Fin.val ((electionRMTGammaClosingFirstRoster frame.snd).right_inverse ((electionRMTPhysicalFrameWordOwner frame).owner v))
  change electionRMTPhysicalGammaWordRank frame
    ((electionRMTGammaClosingFirstRoster frame.snd).backward ((electionRMTPhysicalFrameWordOwner frame).owner v))=
    ((electionRMTPhysicalFrameWordOwner frame).owner v).val at original
  rw [original]

/-- The actual phase orientation accumulated over a prefix, as a parity. -/
def electionRMTWordPhasePowerOrientation (sign : Bool) (power : Nat) : Bool :=
  if sign then decide (power%2=1) else false

theorem election_rmt_word_action_ENTIRE_phase_power_orientation_successor (sign : Bool) (power : Nat) :
    electionRMTWordPhasePowerOrientation sign (power+1)=Bool.xor (electionRMTWordPhasePowerOrientation sign power) sign := by
  cases sign with
  | false => rfl
  | true =>
    have cases : power%2=0 ∨ power%2=1 := by omega
    rcases cases with even | odd
    · have next : (power+1)%2=1 := by omega
      simp only [electionRMTWordPhasePowerOrientation,ite_true,even,next,decide_true];rfl
    · have next : (power+1)%2=0 := by omega
      simp only [electionRMTWordPhasePowerOrientation,ite_true,odd,next,decide_true];rfl

/-- At EVERY actual prefix the closing pole gauges cancel internally.
Only the signed phase parity and the TWO endpoint gauges remain. -/
theorem election_rmt_word_action_ENTIRE_closing_gauge_ALL_power_prefixes {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) (whole : LabelIso V V)
    (matching : ElectionRMTIndependentPhysicalGammaMatching frame frame whole) (sign : Bool)
    (gauge : ElectionRMTPhysicalGammaClosingGauge matching sign) (power : Nat) (slot : ElectionRMTCyclicGammaSlot frame.snd) :
    electionRMTGammaPowerPoleParity matching.slots matching.exchange power slot=
      Bool.xor (electionRMTWordPhasePowerOrientation sign power)
        (Bool.xor (decide (electionRMTPhysicalGammaWordRank frame slot=0))
          (decide (electionRMTPhysicalGammaWordRank frame ((matching.slots.power power).forward slot)=0))) := by
  induction power with
  | zero =>
    change false=Bool.xor (electionRMTWordPhasePowerOrientation sign 0)
      (Bool.xor (decide (electionRMTPhysicalGammaWordRank frame slot=0)) (decide (electionRMTPhysicalGammaWordRank frame slot=0)))
    cases sign <;> cases decide (electionRMTPhysicalGammaWordRank frame slot=0) <;> rfl
  | succ power ih =>
    rw [electionRMTGammaPowerPoleParity,ih,gauge ((matching.slots.power power).forward slot),
      election_rmt_word_action_ENTIRE_phase_power_orientation_successor]
    have algebra (a b c l r : Bool) :
        Bool.xor (Bool.xor l (Bool.xor a b)) (Bool.xor r (Bool.xor b c))=
          Bool.xor (Bool.xor l r) (Bool.xor a c) := by
      cases a <;> cases b <;> cases c <;> cases l <;> cases r <;> rfl
    exact algebra _ _ _ (electionRMTWordPhasePowerOrientation sign power) sign

/-- On EVERY actual complete slot orbit, BOTH closing endpoint gauges
cancel: the return mode is exactly sign times the ACTUAL orbit period mod TWO. -/
theorem election_rmt_word_action_ENTIRE_closing_gauge_ALL_orbit_RETURN_modes {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) (whole : LabelIso V V)
    (matching : ElectionRMTIndependentPhysicalGammaMatching frame frame whole) (sign : Bool)
    (gauge : ElectionRMTPhysicalGammaClosingGauge matching sign) (orbit : PermutationOrbit matching.slots) :
    electionRMTGammaOrbitReturnPoleParity (electionRMTCyclicGammaSlotListing frame.snd) matching.slots matching.exchange orbit=
      electionRMTWordPhasePowerOrientation sign (finiteOrbitPeriod (electionRMTCyclicGammaSlotListing frame.snd) matching.slots orbit) := by
  unfold electionRMTGammaOrbitReturnPoleParity
  rw [election_rmt_word_action_ENTIRE_closing_gauge_ALL_power_prefixes frame whole matching sign gauge,
    (finite_orbit_period_exact (electionRMTCyclicGammaSlotListing frame.snd) matching.slots orbit).2.1]
  have algebra (a b : Bool) : Bool.xor a (Bool.xor b b)=a := by cases a <;> cases b <;> rfl
  exact algebra _ _

/-- Recovered target-frame equality retains the DERIVED pole gauge. -/
theorem election_rmt_word_action_ENTIRE_target_transport_closing_gauge {V W : Type}
    {source : ElectionRMTIndependentPhysicalGammaFrame V} {target other : ElectionRMTIndependentPhysicalGammaFrame W}
    {whole : LabelIso V W} (same : target=other) (matching : ElectionRMTIndependentPhysicalGammaMatching source target whole) (sign : Bool) :
    ElectionRMTPhysicalGammaClosingGauge
      (Eq.mp (congrArg (fun frame => ElectionRMTIndependentPhysicalGammaMatching source frame whole) same) matching) sign ↔
      ElectionRMTPhysicalGammaClosingGauge matching sign := by
  cases same;rfl

/-- Original independently fixed physical frames inherit the actual gauge;
no extra geometry, grammar or return-map hypothesis is inserted. -/
theorem election_rmt_word_action_ENTIRE_original_FIXED_FRAME_closing_gauge {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase) :
    ElectionRMTPhysicalGammaClosingGauge (electionRMTSignedGammaReturnMatching permutation phase frame) phase.snd :=
  (election_rmt_word_action_ENTIRE_target_transport_closing_gauge frame.property.2
    (electionRMTIndependentPhysicalGammaCompensatedMatching permutation phase frame.val) phase.snd).mpr
      (election_rmt_word_action_ENTIRE_compensated_closing_gauge permutation phase frame.val)

/-- EVERY actual original returned Gamma has its precise phase/period mode.
Private return permutations remain arbitrary actual powers of physical sigma. -/
theorem election_rmt_word_action_ENTIRE_original_ALL_returned_Gamma_PHASE_PERIOD_mode {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation phase frame) :
    let matching := electionRMTSignedGammaReturnMatching permutation phase frame
    electionRMTGammaOrbitReturnPoleParity (electionRMTCyclicGammaSlotListing frame.val.snd) matching.slots matching.exchange orbit=
      electionRMTWordPhasePowerOrientation phase.snd
        (finiteOrbitPeriod (electionRMTCyclicGammaSlotListing frame.val.snd) matching.slots orbit) :=
  election_rmt_word_action_ENTIRE_closing_gauge_ALL_orbit_RETURN_modes frame.val permutation _ phase.snd
    (election_rmt_word_action_ENTIRE_original_FIXED_FRAME_closing_gauge permutation phase frame) orbit

/-- The GENUINE unfuelled Gamma count on EVERY actual original returned
GRAPH/native cell uses the DERIVED phase/period mode, not an assumed pole action. -/
theorem election_rmt_word_action_ENTIRE_original_RETURNED_GRAPH_native_count_PHASE_PERIOD_Gamma {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation phase frame) (state : ElectionSPFiniteNetworkState) :
    let matching := electionRMTSignedGammaReturnMatching permutation phase frame
    let indices := electionRMTCyclicGammaSlotListing frame.val.snd
    let points := electionRMTCyclicGammaCellListing
      (ordinaryTwoMarkListing vertices frame.val.fst.val.fst frame.val.fst.val.snd) frame.val.snd
      (permutationOrbitRepresentative matching.slots orbit)
    finiteCardinality ⟨electionRMTSignedGammaReturnedGraphNativeCellListing vertices permutation phase frame orbit state⟩=
      electionSPNumericGammaEvaluator (actualPermutationNumericProfile points
        (electionRMTGammaOrbitReturnPrivateLabels indices matching.slots
          (ElectionRMTCyclicGammaCell frame.val.snd) matching.privateLabels orbit))
        (electionRMTWordPhasePowerOrientation phase.snd (finiteOrbitPeriod indices matching.slots orbit)) state := by
  dsimp only
  rw [election_rmt_return_product_ENTIRE_actual_return_GRAPH_native_cell_IS_unfuelled_Gamma]
  unfold electionRMTSignedReturnedGammaNumericCellCount
  dsimp only
  rw [election_rmt_word_action_ENTIRE_original_ALL_returned_Gamma_PHASE_PERIOD_mode permutation phase frame orbit]

/-- Actual physical degree is the original complete frame WORD length. -/
theorem election_rmt_word_action_ENTIRE_actual_degree_IS_original_WORD_length {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) :
    electionRMTPhysicalGammaWordDegree frame=(electionRMTIndependentPhysicalGammaBoundaryWord frame).length :=
  (election_rmt_word_owner_ENTIRE_COMPLETE_word_length (electionRMTPhysicalFrameWordOwner frame)).symm.trans
    (congrArg List.length (election_rmt_word_owner_ENTIRE_original_FRAME_FORWARD_COMPLETE_WORD frame))

/-- Necessary owner constraints on EVERY original fixed physical frame,
with the same independent off-WORD stock and actual arbitrary sigma. -/
theorem election_rmt_word_action_ENTIRE_original_FIXED_FRAME_ALL_physical_OWNER_constraints {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (v : {v : V // ∀ position,v≠(electionRMTPhysicalFrameWordOwner frame.val).boundary position}) :
    ∃ w : {v : V // ∀ position,v≠(electionRMTPhysicalFrameWordOwner frame.val).boundary position},
      w.val=permutation.forward v.val ∧
      ((electionRMTPhysicalFrameWordOwner frame.val).owner w).val=
        ((if (electionRMTPhysicalDihedralPhaseInverse phase).snd then
          degree-((electionRMTPhysicalFrameWordOwner frame.val).owner v).val
          else ((electionRMTPhysicalFrameWordOwner frame.val).owner v).val)+(electionRMTPhysicalDihedralPhaseInverse phase).fst.val)%degree := by
  have owners := election_rmt_word_action_ENTIRE_compensated_ALL_physical_WORD_owners permutation phase frame.val v
  have returned := frame.property.2
  rw [returned] at owners
  have count : electionRMTPhysicalGammaWordDegree frame.val=degree :=
    (election_rmt_word_action_ENTIRE_actual_degree_IS_original_WORD_length frame.val).trans frame.property.1
  rw [count] at owners
  exact owners


/-- Literal original fixed-frame owner equations e-p or p-e modulo d,
DERIVED from actual compensated transport on EVERY physical private vertex. -/
theorem election_rmt_word_action_ENTIRE_original_FIXED_FRAME_OWNER_constraints_literal_PHASE {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (v : {v : V // ∀ position,v≠(electionRMTPhysicalFrameWordOwner frame.val).boundary position}) :
    ∃ w : {v : V // ∀ position,v≠(electionRMTPhysicalFrameWordOwner frame.val).boundary position},
      w.val=permutation.forward v.val ∧
      ((electionRMTPhysicalFrameWordOwner frame.val).owner w).val=
        if phase.snd then (phase.fst.val+degree-((electionRMTPhysicalFrameWordOwner frame.val).owner v).val)%degree
        else (((electionRMTPhysicalFrameWordOwner frame.val).owner v).val+degree-phase.fst.val)%degree := by
  obtain ⟨w,physical,owner⟩ := election_rmt_word_action_ENTIRE_original_FIXED_FRAME_ALL_physical_OWNER_constraints permutation phase frame v
  refine ⟨w,physical,owner.trans ?_⟩
  have count : electionRMTPhysicalGammaWordDegree frame.val=degree :=
    (election_rmt_word_action_ENTIRE_actual_degree_IS_original_WORD_length frame.val).trans frame.property.1
  have bound := ((electionRMTPhysicalFrameWordOwner frame.val).owner v).isLt
  change ((electionRMTPhysicalFrameWordOwner frame.val).owner v).val<electionRMTPhysicalGammaWordDegree frame.val at bound
  rw [count] at bound
  rcases phase with ⟨power,sign⟩
  cases sign with
  | false =>
    change (((electionRMTPhysicalFrameWordOwner frame.val).owner v).val+(degree-power.val)%degree)%degree=
      (((electionRMTPhysicalFrameWordOwner frame.val).owner v).val+degree-power.val)%degree
    rw [Nat.add_comm ((electionRMTPhysicalFrameWordOwner frame.val).owner v).val,Nat.mod_add_mod]
    apply congrArg (fun n => n%degree)
    have short := power.isLt
    omega
  | true =>
    change ((degree-((electionRMTPhysicalFrameWordOwner frame.val).owner v).val)+power.val)%degree=
      (power.val+degree-((electionRMTPhysicalFrameWordOwner frame.val).owner v).val)%degree
    apply congrArg (fun n => n%degree)
    omega

/-- ENTIRE all-order original signed SOURCE count, with EVERY returned
GRAPH/native Gamma column now carrying its DERIVED sign*orbit-period mode.
All actual private return profiles, COMPLETE native words and original
physical fixed frames remain present; numeric frame enumeration is still needed. -/
theorem election_rmt_word_action_ENTIRE_original_SIGNED_SOURCE_actual_FRAME_WORD_SUM_PHASE_PERIOD_Gamma_PRODUCT {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) (phase : Fin degree×Bool) :
    finiteCardinality ⟨electionRMTCompensatedFixedRSourceListing vertices permutation degree phase⟩=
      ((electionRMTIndependentSignedPhysicalGammaFrameListing vertices permutation degree phase).elements.map (fun frame =>
        ((electionRMTSignedGammaAcceptedReturnedNativeListing permutation phase frame).elements.map (fun codes =>
          ((electionRMTSignedGammaReturnOrbitListing permutation phase frame).elements.map (fun orbit =>
            let matching := electionRMTSignedGammaReturnMatching permutation phase frame
            let indices := electionRMTCyclicGammaSlotListing frame.val.snd
            let points := electionRMTCyclicGammaCellListing
              (ordinaryTwoMarkListing vertices frame.val.fst.val.fst frame.val.fst.val.snd) frame.val.snd
              (permutationOrbitRepresentative matching.slots orbit)
            electionSPNumericGammaEvaluator (actualPermutationNumericProfile points
              (electionRMTGammaOrbitReturnPrivateLabels indices matching.slots
                (ElectionRMTCyclicGammaCell frame.val.snd) matching.privateLabels orbit))
              (electionRMTWordPhasePowerOrientation phase.snd (finiteOrbitPeriod indices matching.slots orbit)) (codes.val orbit))).prod)).sum)).sum := by
  refine (election_rmt_return_product_ENTIRE_original_SIGNED_SOURCE_IS_FRAME_WORD_SUM_SINGLE_GRAPH_PRODUCT vertices permutation degree phase).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro frame _
  apply congrArg List.sum
  apply List.map_congr_left
  intro codes _
  apply congrArg List.prod
  apply List.map_congr_left
  intro orbit _
  exact election_rmt_word_action_ENTIRE_original_RETURNED_GRAPH_native_count_PHASE_PERIOD_Gamma vertices permutation phase frame orbit (codes.val orbit)

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Original normalized graphless boundary word, including BOTH poles and
EVERY ordered physical joint. No Gamma payload or graph is supplied. -/
def electionRMTCyclicGammaNormalizedBoundaryWord {U : Type} (frame : ElectionRMTCyclicGammaFrame U) : List (Sum (Fin 2) U) :=
  Sum.inl 0::((electionSPSeriesAllocationJointWord frame.snd.val).map (fun v => Sum.inr v.val)++[Sum.inl 1])

/-- The original normalized word follows the literal signed allocation
operation BEFORE any graph/native/acceptance choice is made. -/
theorem election_rmt_frame_word_ENTIRE_normalized_action_COMPLETE_WORD {U W : Type}
    (exchange : Bool) (labels : LabelIso U W) (frame : ElectionRMTCyclicGammaFrame U) :
    electionRMTCyclicGammaNormalizedBoundaryWord (electionRMTCyclicGammaFrameAction exchange labels frame)=
      (if exchange then (electionRMTCyclicGammaNormalizedBoundaryWord frame).reverse
        else electionRMTCyclicGammaNormalizedBoundaryWord frame).map (electionSPPhysicalPoleActionLabels exchange labels).forward := by
  have joints := election_sp_flat_action_ENTIRE_actual_joint_word exchange
    (electionRMTCyclicPredicateFiberLabels labels frame.fst.val) frame.snd.val
  cases exchange with
  | false =>
    change electionSPSeriesAllocationJointWord (electionRMTAllocationAction false
      (electionRMTCyclicPredicateFiberLabels labels frame.fst.val) frame.snd.val)=_ at joints
    change Sum.inl (0 : Fin 2)::((electionSPSeriesAllocationJointWord (electionRMTAllocationAction false
      (electionRMTCyclicPredicateFiberLabels labels frame.fst.val) frame.snd.val)).map (fun v => Sum.inr v.val)++[Sum.inl 1])=_
    rw [joints]
    simp only [electionRMTCyclicGammaNormalizedBoundaryWord,Bool.false_eq_true,ite_false,List.map_cons,List.map_append,List.map_map,List.map_nil]
    rfl
  | true =>
    change electionSPSeriesAllocationJointWord (electionRMTAllocationAction true
      (electionRMTCyclicPredicateFiberLabels labels frame.fst.val) frame.snd.val)=_ at joints
    change Sum.inl (0 : Fin 2)::((electionSPSeriesAllocationJointWord (electionRMTAllocationAction true
      (electionRMTCyclicPredicateFiberLabels labels frame.fst.val) frame.snd.val)).map (fun v => Sum.inr v.val)++[Sum.inl 1])=_
    rw [joints]
    simp only [electionRMTCyclicGammaNormalizedBoundaryWord,ite_true,List.reverse_cons,List.reverse_append,List.reverse_nil,
      List.map_append,List.map_cons,List.map_nil,List.map_map,List.map_reverse]
    rfl

/-- The graphless physical frame word is its normalized word on its
actual physical reference labels. -/
theorem election_rmt_frame_word_ENTIRE_physical_WORD_IS_normalized_WORD {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) :
    electionRMTIndependentPhysicalGammaBoundaryWord frame=
      (electionRMTCyclicGammaNormalizedBoundaryWord frame.snd).map
        (electionPhysicalReferenceLabels frame.fst.val.fst frame.fst.val.snd frame.fst.property).backward := rfl

/-- Reflection of the independent physical frame reverses the ENTIRE
original WORD, with no source completion or graph witness assumed. -/
theorem election_rmt_frame_word_ENTIRE_physical_reflection_COMPLETE_WORD {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) :
    electionRMTIndependentPhysicalGammaBoundaryWord (electionRMTIndependentPhysicalGammaReflection frame)=
      (electionRMTIndependentPhysicalGammaBoundaryWord frame).reverse := by
  change (electionRMTCyclicGammaNormalizedBoundaryWord (electionRMTCyclicGammaFrameAction true
    (electionRMTCyclicPhysicalReflectionPrivateLabels frame.fst.val.fst frame.fst.val.snd) frame.snd)).map
    (electionPhysicalReferenceLabels frame.fst.val.snd frame.fst.val.fst (Ne.symm frame.fst.property)).backward=_
  rw [election_rmt_frame_word_ENTIRE_normalized_action_COMPLETE_WORD]
  simp only [ite_true,List.map_map,electionRMTIndependentPhysicalGammaBoundaryWord,←List.map_reverse,Function.comp_def]
  apply congrArg (fun f => (electionRMTCyclicGammaNormalizedBoundaryWord frame.snd).reverse.map f)
  funext v
  cases v with
  | inl pole => rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl <;> rfl
  | inr _ => rfl

/-- External physical relabeling carries the ENTIRE independent frame word. -/
theorem election_rmt_frame_word_ENTIRE_physical_external_COMPLETE_WORD {V W : Type}
    (whole : LabelIso V W) (frame : ElectionRMTIndependentPhysicalGammaFrame V) :
    electionRMTIndependentPhysicalGammaBoundaryWord (electionRMTIndependentPhysicalGammaExternal whole frame)=
      (electionRMTIndependentPhysicalGammaBoundaryWord frame).map whole.forward := by
  change (electionRMTCyclicGammaNormalizedBoundaryWord (electionRMTCyclicGammaFrameAction false
    (electionRMTCyclicPhysicalSurvivorLabels whole frame.fst.val.fst frame.fst.val.snd) frame.snd)).map
    (electionPhysicalReferenceLabels (whole.forward frame.fst.val.fst) (whole.forward frame.fst.val.snd) _).backward=_
  rw [election_rmt_frame_word_ENTIRE_normalized_action_COMPLETE_WORD]
  simp only [Bool.false_eq_true,ite_false,List.map_map,electionRMTIndependentPhysicalGammaBoundaryWord,Function.comp_def]
  apply congrArg (fun f => (electionRMTCyclicGammaNormalizedBoundaryWord frame.snd).map f)
  funext v
  cases v with
  | inl pole => rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl <;> rfl
  | inr _ => rfl

/-- Original graphless pivot word in its actual normalized physical pins. -/
theorem election_rmt_frame_word_ENTIRE_extended_pivot_normalized_COMPLETE_WORD {U : Type}
    (selected : {P : U→Prop // ∃ v,P v}) (node : ElectionSPSeriesSpineFrame {v : U // selected.val v})
    (initial : ElectionSPOrderedSeriesAllocation (ElectionSPSeriesSpinePrefixInterior node))
    (positive : 2≤(electionSPSeriesAllocationIndexWord (.extend node initial)).length) :
    electionRMTCyclicGammaNormalizedBoundaryWord (electionRMTCyclicGammaPivotFrame ⟨selected,⟨.extend node initial,positive⟩⟩)=
      Sum.inl 0::((electionSPSeriesAllocationJointWord initial).reverse.map (fun q => Sum.inr q.val.val)++[Sum.inr node.joint.val,Sum.inl 1]) := by
  have joints := election_sp_flat_action_ENTIRE_actual_joint_word true (electionRMTCyclicPivotPrefixLabels selected node) initial
  change electionSPSeriesAllocationJointWord (electionRMTAllocationAction true (electionRMTCyclicPivotPrefixLabels selected node) initial)=
    (electionSPSeriesAllocationJointWord initial).reverse.map (electionRMTCyclicPivotPrefixLabels selected node).forward at joints
  have mapped := congrArg (fun word => Sum.inl (0 : Fin 2)::
    (word.map (fun q : ElectionSPSeriesSpinePrefixInterior (electionRMTCyclicPivotFrame selected node) => Sum.inr q.val.val)++
      [Sum.inr node.joint.val,Sum.inl 1])) joints
  simpa only [electionRMTCyclicGammaNormalizedBoundaryWord,electionRMTCyclicGammaPivotFrame,electionSPSeriesAllocationJointWord,
    List.map_append,List.map_map,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append,
    Function.comp_def,electionRMTCyclicPivotFrame,electionRMTCyclicPivotPrefixLabels] using mapped

/-- EVERY graphless pivot output vertex follows its actual old physical
coordinate; no Gamma/native payload is introduced to justify the frame. -/
theorem election_rmt_frame_word_ENTIRE_physical_pivot_ALL_output_coordinates {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V)
    (v : Sum (Fin 2) (OrdinaryTwoMark frame.fst.val.fst frame.fst.val.snd)) :
    (electionPhysicalReferenceLabels (electionRMTIndependentPhysicalGammaPivotPair frame).val.fst
      (electionRMTIndependentPhysicalGammaPivotPair frame).val.snd (electionRMTIndependentPhysicalGammaPivotPair frame).property).backward
      ((electionSPPhysicalPoleActionLabels false (electionRMTIndependentPhysicalGammaPivotPrivateLabels frame)).forward v)=
      (electionPhysicalReferenceLabels frame.fst.val.fst frame.fst.val.snd frame.fst.property).backward
        ((electionRMTCyclicGammaPivotWholeLabels frame.snd).backward v) := by
  unfold electionRMTIndependentPhysicalGammaPivotPrivateLabels
  rw [election_rmt_cyclic_frame_ENTIRE_pinned_private_extension_ALL_forward_coordinates]
  exact (electionPhysicalReferenceLabels (electionRMTIndependentPhysicalGammaPivotPair frame).val.fst
    (electionRMTIndependentPhysicalGammaPivotPair frame).val.snd (electionRMTIndependentPhysicalGammaPivotPair frame).property).left_inverse _

/-- Actual independent pivot WORD, including all original physical joints. -/
theorem election_rmt_frame_word_ENTIRE_physical_pivot_COMPLETE_WORD {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) :
    electionRMTIndependentPhysicalGammaBoundaryWord (electionRMTIndependentPhysicalGammaPivot frame)=
      (electionRMTCyclicGammaNormalizedBoundaryWord (electionRMTCyclicGammaPivotFrame frame.snd)).map
        (fun v => (electionPhysicalReferenceLabels frame.fst.val.fst frame.fst.val.snd frame.fst.property).backward
          ((electionRMTCyclicGammaPivotWholeLabels frame.snd).backward v)) := by
  change (electionRMTCyclicGammaNormalizedBoundaryWord (electionRMTCyclicGammaFrameAction false
    (electionRMTIndependentPhysicalGammaPivotPrivateLabels frame) (electionRMTCyclicGammaPivotFrame frame.snd))).map
    (electionPhysicalReferenceLabels (electionRMTIndependentPhysicalGammaPivotPair frame).val.fst
      (electionRMTIndependentPhysicalGammaPivotPair frame).val.snd (electionRMTIndependentPhysicalGammaPivotPair frame).property).backward=_
  rw [election_rmt_frame_word_ENTIRE_normalized_action_COMPLETE_WORD]
  simp only [Bool.false_eq_true,ite_false,List.map_map,Function.comp_def]
  exact congrArg (fun f => (electionRMTCyclicGammaNormalizedBoundaryWord (electionRMTCyclicGammaPivotFrame frame.snd)).map f)
    (funext (election_rmt_frame_word_ENTIRE_physical_pivot_ALL_output_coordinates frame))

/-- Actual graphless physical rotation is the literal RIGHT word shift. -/
theorem election_rmt_frame_word_ENTIRE_physical_rotation_COMPLETE_WORD {V : Type}
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) :
    electionRMTIndependentPhysicalGammaBoundaryWord (electionRMTIndependentPhysicalGammaRotation frame)=
      electionRMTCyclicWordRight (electionRMTIndependentPhysicalGammaBoundaryWord frame) := by
  unfold electionRMTIndependentPhysicalGammaRotation
  rw [election_rmt_frame_word_ENTIRE_physical_reflection_COMPLETE_WORD,election_rmt_frame_word_ENTIRE_physical_pivot_COMPLETE_WORD]
  rcases frame with ⟨pair,selected,⟨allocation,positive⟩⟩
  cases allocation with
  | single => change 2≤1 at positive;omega
  | extend node initial =>
    change ((electionRMTCyclicGammaNormalizedBoundaryWord (electionRMTCyclicGammaPivotFrame ⟨selected,⟨.extend node initial,positive⟩⟩)).map
      (fun v => (electionPhysicalReferenceLabels pair.val.fst pair.val.snd pair.property).backward
        ((electionRMTCyclicPivotPoleLabels selected node).backward v))).reverse=_
    rw [election_rmt_frame_word_ENTIRE_extended_pivot_normalized_COMPLETE_WORD]
    have prefixFixed (q : ElectionSPSeriesSpinePrefixInterior node) :
        (electionRMTCyclicPivotPoleLabels selected node).backward (Sum.inr q.val.val)=Sum.inr q.val.val := by
      have different : q.val.val≠node.joint.val := fun same => node.joint_right ((Subtype.ext same) ▸ q.property)
      simp [electionRMTCyclicPivotPoleLabels,swapLabelIso,swapLabels,different]
    have prefixMap := funext (fun q : ElectionSPSeriesSpinePrefixInterior node =>
      congrArg (electionPhysicalReferenceLabels pair.val.fst pair.val.snd pair.property).backward (prefixFixed q))
    simp only [List.map_cons,List.map_append,List.map_nil,List.map_map,Function.comp_def]
    rw [prefixMap,(election_rmt_cyclic_pivot_ENTIRE_actual_repointed_endpoint_coordinates selected node).1,
      (election_rmt_cyclic_pivot_ENTIRE_actual_repointed_endpoint_coordinates selected node).2]
    have joint : (electionRMTCyclicPivotPoleLabels selected node).backward (Sum.inr node.joint.val)=Sum.inl 0 := by
      simp [electionRMTCyclicPivotPoleLabels,swapLabelIso,swapLabels]
    rw [joint]
    simp [electionRMTCyclicWordRight,electionRMTCyclicWordLeft,electionRMTIndependentPhysicalGammaBoundaryWord,electionSPSeriesAllocationJointWord,
      List.map_reverse,List.map_map,Function.comp_def,List.cons_append,List.append_assoc,
      electionPhysicalReferenceLabels,LabelIso.trans,twoMarkLabels,twoMarkBackward,electionPhysicalPoleCoordinates]

/-- Literal graph-free phase evaluator on COMPLETE physical boundary words. -/
def electionRMTBoundaryPhaseWord {V : Type} {degree : Nat} (phase : Fin degree×Bool) (word : List V) : List V :=
  electionRMTCyclicIterate electionRMTCyclicWordRight phase.fst.val (if phase.snd then word.reverse else word)

/-- EVERY original graphless rotation power follows the literal WORD evaluator. -/
theorem election_rmt_frame_word_ENTIRE_physical_rotation_POWER_COMPLETE_WORD {V : Type}
    (power : Nat) (frame : ElectionRMTIndependentPhysicalGammaFrame V) :
    electionRMTIndependentPhysicalGammaBoundaryWord (electionRMTIndependentPhysicalGammaRotationPower power frame)=
      electionRMTCyclicIterate electionRMTCyclicWordRight power (electionRMTIndependentPhysicalGammaBoundaryWord frame) := by
  induction power generalizing frame with
  | zero => rfl
  | succ power ih =>
    exact (ih (electionRMTIndependentPhysicalGammaRotation frame)).trans
      (congrArg (electionRMTCyclicIterate electionRMTCyclicWordRight power)
        (election_rmt_frame_word_ENTIRE_physical_rotation_COMPLETE_WORD frame))

/-- ALL graphless original signed phases evaluate the ENTIRE literal WORD. -/
theorem election_rmt_frame_word_ENTIRE_physical_signed_PHASE_COMPLETE_WORD {V : Type} {degree : Nat}
    (phase : Fin degree×Bool) (frame : ElectionRMTIndependentPhysicalGammaFrame V) :
    electionRMTIndependentPhysicalGammaBoundaryWord (electionRMTIndependentPhysicalGammaSignedPhase phase frame)=
      electionRMTBoundaryPhaseWord phase (electionRMTIndependentPhysicalGammaBoundaryWord frame) := by
  rcases phase with ⟨power,sign⟩
  cases sign with
  | false => exact election_rmt_frame_word_ENTIRE_physical_rotation_POWER_COMPLETE_WORD power.val frame
  | true =>
    exact (election_rmt_frame_word_ENTIRE_physical_rotation_POWER_COMPLETE_WORD power.val _).trans
      (congrArg (electionRMTCyclicIterate electionRMTCyclicWordRight power.val)
        (election_rmt_frame_word_ENTIRE_physical_reflection_COMPLETE_WORD frame))

/-- ENTIRE actual compensated frame WORD has the literal inverse-phase
word on the original physical sigma labels, before any graph is chosen. -/
theorem election_rmt_frame_word_ENTIRE_physical_compensated_COMPLETE_WORD {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) :
    electionRMTIndependentPhysicalGammaBoundaryWord (electionRMTIndependentPhysicalGammaCompensated permutation phase frame)=
      electionRMTBoundaryPhaseWord (electionRMTPhysicalDihedralPhaseInverse phase)
        ((electionRMTIndependentPhysicalGammaBoundaryWord frame).map permutation.forward) := by
  exact (election_rmt_frame_word_ENTIRE_physical_signed_PHASE_COMPLETE_WORD (electionRMTPhysicalDihedralPhaseInverse phase) _).trans
    (congrArg (electionRMTBoundaryPhaseWord (electionRMTPhysicalDihedralPhaseInverse phase))
      (election_rmt_frame_word_ENTIRE_physical_external_COMPLETE_WORD permutation frame))

/-- A physical WORD shift changes order, never boundary membership. -/
theorem election_rmt_frame_word_ENTIRE_WORD_left_membership {V : Type} (word : List V) (v : V) :
    v∈electionRMTCyclicWordLeft word ↔ v∈word := by
  cases word with
  | nil => rfl
  | cons first rest =>
    change v∈rest++[first] ↔ v∈first::rest
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
    exact or_comm

theorem election_rmt_frame_word_ENTIRE_WORD_right_membership {V : Type} (word : List V) (v : V) :
    v∈electionRMTCyclicWordRight word ↔ v∈word :=
  List.mem_reverse.trans ((election_rmt_frame_word_ENTIRE_WORD_left_membership word.reverse v).trans List.mem_reverse)

theorem election_rmt_frame_word_ENTIRE_WORD_right_POWER_membership {V : Type} (power : Nat) (word : List V) (v : V) :
    v∈electionRMTCyclicIterate electionRMTCyclicWordRight power word ↔ v∈word := by
  induction power generalizing word with
  | zero => exact Iff.rfl
  | succ power ih => exact (ih (electionRMTCyclicWordRight word)).trans (election_rmt_frame_word_ENTIRE_WORD_right_membership word v)

theorem election_rmt_frame_word_ENTIRE_PHASE_WORD_membership {V : Type} {degree : Nat}
    (phase : Fin degree×Bool) (word : List V) (v : V) :
    v∈electionRMTBoundaryPhaseWord phase word ↔ v∈word := by
  unfold electionRMTBoundaryPhaseWord
  rw [election_rmt_frame_word_ENTIRE_WORD_right_POWER_membership]
  cases sign : phase.snd
  · exact Iff.rfl
  · exact List.mem_reverse

/-- Actual compensated-frame boundary is EXACTLY the original boundary
on physical sigma labels. Both directions hold on arbitrary physical stocks. -/
theorem election_rmt_frame_word_ENTIRE_compensated_boundary_membership {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) (v : V) :
    v∈electionRMTIndependentPhysicalGammaBoundaryWord (electionRMTIndependentPhysicalGammaCompensated permutation phase frame) ↔
      v∈(electionRMTIndependentPhysicalGammaBoundaryWord frame).map permutation.forward := by
  rw [election_rmt_frame_word_ENTIRE_physical_compensated_COMPLETE_WORD]
  exact election_rmt_frame_word_ENTIRE_PHASE_WORD_membership _ _ _

/-- The ENTIRE ordered boundary word determines EVERY boundary coordinate,
including both poles; membership alone is insufficient for this conclusion. -/
theorem election_rmt_frame_word_ENTIRE_COMPLETE_WORD_determines_ALL_boundary_coordinates {V : Type} {n : Nat}
    (a b : ElectionRMTCompleteBoundaryWordOwner V n) (word : electionRMTCompleteBoundaryWord a=electionRMTCompleteBoundaryWord b) :
    a.boundary=b.boundary := by
  change a.boundary (Sum.inl 0)::((List.finRange n).map (fun j => a.boundary (Sum.inr j))++[a.boundary (Sum.inl 1)])=
    b.boundary (Sum.inl 0)::((List.finRange n).map (fun j => b.boundary (Sum.inr j))++[b.boundary (Sum.inl 1)]) at word
  have first := (List.cons.inj word).1
  have tail := (List.cons.inj word).2
  have split := List.append_inj tail (by simp only [List.length_map,List.length_finRange])
  have last := (List.cons.inj split.2).1
  funext position
  cases position with
  | inl pole => rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl
                · exact first
                · exact last
  | inr j => exact List.map_inj_left.mp split.1 j (List.mem_finRange j)

/-- Full original physical frame equality is recovered from its ENTIRE
ordered word and ALL actual off-WORD owner labels; no grammar is assumed. -/
theorem election_rmt_frame_word_ENTIRE_original_FRAME_determined_BY_WORD_ALL_owners {V : Type}
    (a b : ElectionRMTIndependentPhysicalGammaFrame V)
    (word : electionRMTIndependentPhysicalGammaBoundaryWord a=electionRMTIndependentPhysicalGammaBoundaryWord b)
    (owners : ∀ v (first : ∀ p,v≠(electionRMTPhysicalFrameWordOwner a).boundary p)
      (second : ∀ p,v≠(electionRMTPhysicalFrameWordOwner b).boundary p),
      ((electionRMTPhysicalFrameWordOwner a).owner ⟨v,first⟩).val=((electionRMTPhysicalFrameWordOwner b).owner ⟨v,second⟩).val) : a=b := by
  let labels := electionRMTIndependentPhysicalBoundaryWordOwnerLabels V
  have complete : electionRMTCompleteBoundaryWord (labels.forward a).snd=electionRMTCompleteBoundaryWord (labels.forward b).snd :=
    (election_rmt_word_owner_ENTIRE_original_FRAME_FORWARD_COMPLETE_WORD a).trans
      (word.trans (election_rmt_word_owner_ENTIRE_original_FRAME_FORWARD_COMPLETE_WORD b).symm)
  change ∀ v (first : ∀ p,v≠(labels.forward a).snd.boundary p)
    (second : ∀ p,v≠(labels.forward b).snd.boundary p),
    ((labels.forward a).snd.owner ⟨v,first⟩).val=((labels.forward b).snd.owner ⟨v,second⟩).val at owners
  apply label_iso_injective labels
  generalize ha : labels.forward a=da at complete owners ⊢
  generalize hb : labels.forward b=db at complete owners ⊢
  rcases da with ⟨na,da⟩
  rcases db with ⟨nb,db⟩
  have sizes := congrArg List.length complete
  rw [election_rmt_word_owner_ENTIRE_COMPLETE_word_length,election_rmt_word_owner_ENTIRE_COMPLETE_word_length] at sizes
  change na.val+2=nb.val+2 at sizes
  have same : na=nb := Subtype.ext (by omega)
  cases same
  have data : da=db := election_rmt_word_owner_ENTIRE_boundary_word_owner_ext da db
    (election_rmt_frame_word_ENTIRE_COMPLETE_WORD_determines_ALL_boundary_coordinates da db complete)
    (fun v first second => Fin.ext (owners v first second))
  exact congrArg (fun data => (⟨na,data⟩ : Sigma (fun n : {n : Nat // 0<n} => ElectionRMTCompleteBoundaryWordOwner V n.val))) data

/-- Pure independent WORD-owner return constraint. The complete physical
word uses the original inverse phase. EVERY off-WORD vertex follows sigma
and its exact cyclic owner action. No allocation/SOURCE/graph occurs here. -/
def ElectionRMTCompleteWordOwnerPhaseFixed {V : Type} {n : Nat}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (word : ElectionRMTCompleteBoundaryWordOwner V n) : Prop :=
  electionRMTBoundaryPhaseWord (electionRMTPhysicalDihedralPhaseInverse phase)
      ((electionRMTCompleteBoundaryWord word).map permutation.forward)=electionRMTCompleteBoundaryWord word ∧
    ∀ v : {v : V // ∀ position,v≠word.boundary position},
      ∃ w : {v : V // ∀ position,v≠word.boundary position},w.val=permutation.forward v.val ∧
        (word.owner w).val=((if (electionRMTPhysicalDihedralPhaseInverse phase).snd then n+2-(word.owner v).val
          else (word.owner v).val)+(electionRMTPhysicalDihedralPhaseInverse phase).fst.val)%(n+2)

/-- The ENTIRE original compensated frame is fixed IFF its independent
WORD-owner data obey BOTH complete word and ALL owner constraints. Sufficiency
recovers the actual original allocation/closing stock; no desired grammar is assumed. -/
theorem election_rmt_frame_word_ENTIRE_original_FRAME_FIXED_IFF_independent_WORD_ALL_owners {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentPhysicalGammaFrame V) :
    electionRMTIndependentPhysicalGammaCompensated permutation phase frame=frame ↔
      ElectionRMTCompleteWordOwnerPhaseFixed permutation phase (electionRMTPhysicalFrameWordOwner frame) := by
  have word := election_rmt_word_owner_ENTIRE_original_FRAME_FORWARD_COMPLETE_WORD frame
  change electionRMTCompleteBoundaryWord (electionRMTPhysicalFrameWordOwner frame)=electionRMTIndependentPhysicalGammaBoundaryWord frame at word
  constructor
  · intro fixed
    constructor
    · exact (congrArg (electionRMTBoundaryPhaseWord (electionRMTPhysicalDihedralPhaseInverse phase))
        (congrArg (fun w : List V => w.map permutation.forward) word)).trans
        ((election_rmt_frame_word_ENTIRE_physical_compensated_COMPLETE_WORD permutation phase frame).symm.trans
          ((congrArg electionRMTIndependentPhysicalGammaBoundaryWord fixed).trans word.symm))
    · intro v
      have owners := election_rmt_word_action_ENTIRE_compensated_ALL_physical_WORD_owners permutation phase frame v
      rw [fixed] at owners
      exact owners
  · rintro ⟨wordConstraint,ownerConstraint⟩
    apply election_rmt_frame_word_ENTIRE_original_FRAME_determined_BY_WORD_ALL_owners
    · exact (election_rmt_frame_word_ENTIRE_physical_compensated_COMPLETE_WORD permutation phase frame).trans
        ((congrArg (electionRMTBoundaryPhaseWord (electionRMTPhysicalDihedralPhaseInverse phase))
          (congrArg (fun w : List V => w.map permutation.forward) word.symm)).trans (wordConstraint.trans word))
    · intro v first second
      have absent : v∉electionRMTIndependentPhysicalGammaBoundaryWord (electionRMTIndependentPhysicalGammaCompensated permutation phase frame) := by
        intro member
        have raw := (election_rmt_word_owner_ENTIRE_EVERY_boundary_vertex_IFF_WORD_member
          (electionRMTPhysicalFrameWordOwner (electionRMTIndependentPhysicalGammaCompensated permutation phase frame)) v).mp
          (Eq.mpr (congrArg (fun w : List V => v∈w)
            (election_rmt_word_owner_ENTIRE_original_FRAME_FORWARD_COMPLETE_WORD _)) member)
        obtain ⟨position,same⟩ := raw
        exact first position same
      have oldAbsent : permutation.backward v∉electionRMTIndependentPhysicalGammaBoundaryWord frame := by
        intro member
        apply absent
        exact (election_rmt_frame_word_ENTIRE_compensated_boundary_membership permutation phase frame v).mpr
          (List.mem_map.mpr ⟨permutation.backward v,member,permutation.right_inverse v⟩)
      let previous : {v : V // ∀ position,v≠(electionRMTPhysicalFrameWordOwner frame).boundary position} :=
        ⟨permutation.backward v,by
          intro position same
          apply oldAbsent
          exact Eq.mp (congrArg (fun w : List V => permutation.backward v∈w) word)
            ((election_rmt_word_owner_ENTIRE_EVERY_boundary_vertex_IFF_WORD_member (electionRMTPhysicalFrameWordOwner frame) _).mpr ⟨position,same⟩)⟩
      obtain ⟨next,physical,nextOwner⟩ := election_rmt_word_action_ENTIRE_compensated_ALL_physical_WORD_owners permutation phase frame previous
      obtain ⟨original,oldPhysical,oldOwner⟩ := ownerConstraint previous
      have nextSame : next=(⟨v,first⟩ : {v : V // ∀ position,v≠(electionRMTPhysicalFrameWordOwner (electionRMTIndependentPhysicalGammaCompensated permutation phase frame)).boundary position}) :=
        Subtype.ext (physical.trans (permutation.right_inverse v))
      have oldSame : original=(⟨v,second⟩ : {v : V // ∀ position,v≠(electionRMTPhysicalFrameWordOwner frame).boundary position}) :=
        Subtype.ext (oldPhysical.trans (permutation.right_inverse v))
      rw [nextSame] at nextOwner
      rw [oldSame] at oldOwner
      exact nextOwner.trans oldOwner.symm

/-- Independent original signed-frame population: a COMPLETE distinct
physical WORD, ALL off-WORD owners, actual degree and the DERIVED pure
word/owner return criterion. No original allocation or graph appears. -/
abbrev ElectionRMTIndependentSignedBoundaryWordOwner {V : Type}
    (permutation : LabelIso V V) (degree : Nat) (phase : Fin degree×Bool) :=
  {data : Sigma (fun n : {n : Nat // 0<n} => ElectionRMTCompleteBoundaryWordOwner V n.val) //
    data.fst.val+2=degree ∧ ElectionRMTCompleteWordOwnerPhaseFixed permutation phase data.snd}

/-- BOTH ENTIRE original signed physical fixed-frame / independent
complete WORD-owner return maps, with the SAME actual degree and stocks. -/
noncomputable def electionRMTOriginalSignedFrameBoundaryWordOwnerLabels {V : Type}
    (permutation : LabelIso V V) (degree : Nat) (phase : Fin degree×Bool) :
    LabelIso (ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
      (ElectionRMTIndependentSignedBoundaryWordOwner permutation degree phase) :=
  restrictedLabelIso (electionRMTIndependentPhysicalBoundaryWordOwnerLabels V)
    (fun frame => (electionRMTIndependentPhysicalGammaBoundaryWord frame).length=degree ∧
      electionRMTIndependentPhysicalGammaCompensated permutation phase frame=frame)
    (fun data => data.fst.val+2=degree ∧ ElectionRMTCompleteWordOwnerPhaseFixed permutation phase data.snd)
    (fun frame => by
      have complete := congrArg List.length (election_rmt_word_owner_ENTIRE_original_FRAME_FORWARD_COMPLETE_WORD frame)
      have count := election_rmt_word_owner_ENTIRE_COMPLETE_word_length
        ((electionRMTIndependentPhysicalBoundaryWordOwnerLabels V).forward frame).snd
      have fixed := election_rmt_frame_word_ENTIRE_original_FRAME_FIXED_IFF_independent_WORD_ALL_owners permutation phase frame
      constructor
      · rintro ⟨size,returned⟩
        exact ⟨by omega,fixed.mp returned⟩
      · rintro ⟨size,returned⟩
        exact ⟨by omega,fixed.mpr returned⟩)

/-- Remove ONLY the recovered degree-equality proof. Every boundary label,
private physical owner and the pure signed constraint is retained. -/
def electionRMTIndependentSignedWordOwnerSizeLabels {V : Type}
    (permutation : LabelIso V V) (n : Nat) (positive : 0<n) (phase : Fin (n+2)×Bool) :
    LabelIso (ElectionRMTIndependentSignedBoundaryWordOwner permutation (n+2) phase)
      {word : ElectionRMTCompleteBoundaryWordOwner V n // ElectionRMTCompleteWordOwnerPhaseFixed permutation phase word} where
  forward data := by
    rcases data with ⟨⟨⟨size,bound⟩,word⟩,same,fixed⟩
    change size+2=n+2 at same
    have equal : size=n := by omega
    subst size
    exact ⟨word,fixed⟩
  backward word := ⟨⟨⟨n,positive⟩,word.val⟩,rfl,word.property⟩
  left_inverse data := by
    rcases data with ⟨⟨⟨size,bound⟩,word⟩,same,fixed⟩
    change size+2=n+2 at same
    have equal : size=n := by omega
    subst size
    rfl
  right_inverse _ := rfl

/-- BOTH original signed physical frames at EVERY genuine degree n+TWO /
independent complete physical WORDs and EVERY private owner satisfying the
necessary-and-sufficient derived return criterion. -/
noncomputable def electionRMTOriginalSignedDegreeFrameCompleteWordOwnerLabels {V : Type}
    (permutation : LabelIso V V) (n : Nat) (positive : 0<n) (phase : Fin (n+2)×Bool) :
    LabelIso (ElectionRMTIndependentSignedPhysicalGammaFrame permutation (n+2) phase)
      {word : ElectionRMTCompleteBoundaryWordOwner V n // ElectionRMTCompleteWordOwnerPhaseFixed permutation phase word} :=
  (electionRMTOriginalSignedFrameBoundaryWordOwnerLabels permutation (n+2) phase).trans
    (electionRMTIndependentSignedWordOwnerSizeLabels permutation n positive phase)

/-- Literal independent finite frame listing: all distinct COMPLETE
boundary WORDs and all remaining-owner functions, filtered ONLY by the
DERIVED pure WORD-owner return condition. -/
noncomputable def electionRMTIndependentPhaseFixedWordOwnerListing {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (phase : Fin (n+2)×Bool) :
    FiniteListing {word : ElectionRMTCompleteBoundaryWordOwner V n // ElectionRMTCompleteWordOwnerPhaseFixed permutation phase word} :=
  subtypeListing (electionRMTCompleteBoundaryWordOwnerListing vertices n)
    (ElectionRMTCompleteWordOwnerPhaseFixed permutation phase)

/-- ENTIRE all-order original signed-frame census is the independent
complete distinct WORD/owner enumeration. Both inverses prove sufficiency;
original graph/native Gamma weights are not replaced by this frame count. -/
theorem election_rmt_frame_word_ENTIRE_original_SIGNED_FRAME_count_IS_independent_WORD_owner_return_census {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n) (phase : Fin (n+2)×Bool) :
    finiteCardinality ⟨electionRMTIndependentSignedPhysicalGammaFrameListing vertices permutation (n+2) phase⟩=
      finiteCardinality ⟨electionRMTIndependentPhaseFixedWordOwnerListing vertices permutation n phase⟩ := by
  let labels := electionRMTOriginalSignedDegreeFrameCompleteWordOwnerLabels permutation n positive phase
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse


/-- ENTIRE all-order original signed SOURCE count over the independent
complete WORD/ALL-owner return population. At each reconstructed physical
frame the COMPLETE native WORD and actual returned private profiles carry
precisely the DERIVED phase/period Gamma modes. No numeric phase coefficient
or graph grammar is assumed; weighted frame/profile enumeration remains. -/
theorem election_rmt_frame_word_ENTIRE_original_SIGNED_SOURCE_count_IS_independent_WORD_OWNER_PHASE_Gamma_SUM {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n) (phase : Fin (n+2)×Bool) :
    let labels := electionRMTOriginalSignedDegreeFrameCompleteWordOwnerLabels permutation n positive phase
    let weight := fun frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation (n+2) phase =>
      ((electionRMTSignedGammaAcceptedReturnedNativeListing permutation phase frame).elements.map (fun codes =>
        ((electionRMTSignedGammaReturnOrbitListing permutation phase frame).elements.map (fun orbit =>
          let matching := electionRMTSignedGammaReturnMatching permutation phase frame
          let indices := electionRMTCyclicGammaSlotListing frame.val.snd
          let points := electionRMTCyclicGammaCellListing
            (ordinaryTwoMarkListing vertices frame.val.fst.val.fst frame.val.fst.val.snd) frame.val.snd
            (permutationOrbitRepresentative matching.slots orbit)
          electionSPNumericGammaEvaluator (actualPermutationNumericProfile points
            (electionRMTGammaOrbitReturnPrivateLabels indices matching.slots
              (ElectionRMTCyclicGammaCell frame.val.snd) matching.privateLabels orbit))
            (electionRMTWordPhasePowerOrientation phase.snd (finiteOrbitPeriod indices matching.slots orbit)) (codes.val orbit))).prod)).sum
    finiteCardinality ⟨electionRMTCompensatedFixedRSourceListing vertices permutation (n+2) phase⟩=
      ((electionRMTIndependentPhaseFixedWordOwnerListing vertices permutation n phase).elements.map
        (fun word => weight (labels.backward word))).sum := by
  dsimp only
  refine (election_rmt_word_action_ENTIRE_original_SIGNED_SOURCE_actual_FRAME_WORD_SUM_PHASE_PERIOD_Gamma_PRODUCT
    vertices permutation (n+2) phase).trans ?_
  let labels := electionRMTOriginalSignedDegreeFrameCompleteWordOwnerLabels permutation n positive phase
  let original := electionRMTIndependentSignedPhysicalGammaFrameListing vertices permutation (n+2) phase
  let independent := electionRMTIndependentPhaseFixedWordOwnerListing vertices permutation n phase
  have unique : (independent.elements.map labels.backward).Nodup :=
    List.Pairwise.map labels.backward (fun a b different same => different (label_iso_backward_injective labels same)) independent.nodup
  have order : original.elements.Perm (independent.elements.map labels.backward) :=
    (List.perm_ext_iff_of_nodup original.nodup unique).mpr (by
      intro frame
      constructor
      · intro _
        exact List.mem_map.mpr ⟨labels.forward frame,independent.complete _,labels.left_inverse frame⟩
      · intro _
        exact original.complete frame)
  exact ((order.map _).sum_nat).trans (by rw [List.map_map];rfl)

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Original boundary-value getter at EACH literal word position. -/
theorem election_rmt_phase_coordinates_ENTIRE_boundary_value_at_original_position {V : Type} {n : Nat}
    (word : ElectionRMTCompleteBoundaryWordOwner V n) (position : Sum (Fin 2) (Fin n)) :
    electionRMTCompleteBoundaryValue word ((electionRMTBoundaryWordPositionLabels n).forward position)=word.boundary position := by
  unfold electionRMTCompleteBoundaryValue
  rw [(electionRMTBoundaryWordPositionLabels n).left_inverse]

/-- The ENTIRE original complete WORD is its actual physical finite tuple
in increasing order, preserving BOTH poles and EVERY intermediate joint. -/
theorem election_rmt_phase_coordinates_ENTIRE_original_WORD_IS_actual_ordered_tuple {V : Type} {n : Nat}
    (word : ElectionRMTCompleteBoundaryWordOwner V n) :
    electionRMTCompleteBoundaryWord word=List.ofFn (electionRMTCompleteBoundaryValue word) := by
  have first : electionRMTCompleteBoundaryValue word (0 : Fin (n+2))=word.boundary (Sum.inl 0) :=
    election_rmt_phase_coordinates_ENTIRE_boundary_value_at_original_position word (Sum.inl 0)
  have last : electionRMTCompleteBoundaryValue word (Fin.last (n+1))=word.boundary (Sum.inl 1) :=
    election_rmt_phase_coordinates_ENTIRE_boundary_value_at_original_position word (Sum.inl 1)
  have joint (j : Fin n) : electionRMTCompleteBoundaryValue word j.succ.castSucc=word.boundary (Sum.inr j) :=
    election_rmt_phase_coordinates_ENTIRE_boundary_value_at_original_position word (Sum.inr j)
  have zero : electionRMTCompleteBoundaryValue word (Fin.castSucc (0 : Fin (n+1)))=word.boundary (Sum.inl 0) := first
  rw [List.ofFn_succ_last,List.ofFn_succ,zero,last]
  change word.boundary (Sum.inl 0)::((List.finRange n).map (fun j => word.boundary (Sum.inr j))++[word.boundary (Sum.inl 1)])=_
  rw [List.finRange,List.map_ofFn]
  exact congrArg (fun tail => word.boundary (Sum.inl 0)::(tail++[word.boundary (Sum.inl 1)]))
    (congrArg List.ofFn (funext (fun j => (joint j).symm)))

/-- Physical tuple equality is equivalent to EVERY ordered coordinate. -/
theorem election_rmt_phase_coordinates_ENTIRE_ofFn_equality_IFF_ALL_coordinates {V : Type} {d : Nat}
    (first last : Fin d→V) : List.ofFn first=List.ofFn last ↔ ∀ i,first i=last i := by
  constructor
  · intro same i
    have observed := congrArg (fun word : List V => word[i.val]?) same
    rw [List.getElem?_ofFn,List.getElem?_ofFn,dite_eq_left i.isLt,dite_eq_left i.isLt] at observed
    exact Option.some.inj observed
  · intro same
    exact congrArg List.ofFn (funext same)

/-- Literal backward cyclic step at ZERO is the last physical word index. -/
theorem election_rmt_phase_coordinates_ENTIRE_cyclic_backward_ZERO (n : Nat) :
    (cyclicPermutation (n+1) (by omega)).backward 0=Fin.last n := by
  apply label_iso_injective (cyclicPermutation (n+1) (by omega))
  rw [(cyclicPermutation (n+1) (by omega)).right_inverse]
  apply Fin.ext
  rw [cyclic_permutation_value]
  change 0=(n+1)%(n+1)
  exact (Nat.mod_self (n+1)).symm

theorem election_rmt_phase_coordinates_ENTIRE_cyclic_backward_SUCC (n : Nat) (i : Fin n) :
    (cyclicPermutation (n+1) (by omega)).backward i.succ=i.castSucc := by
  apply label_iso_injective (cyclicPermutation (n+1) (by omega))
  rw [(cyclicPermutation (n+1) (by omega)).right_inverse]
  apply Fin.ext
  rw [cyclic_permutation_value]
  exact (Nat.mod_eq_of_lt (by have bound := i.isLt;change i.val+1<n+1;omega)).symm

/-- ONE actual right WORD shift is pullback by the cyclic index inverse. -/
theorem election_rmt_phase_coordinates_ENTIRE_WORD_right_IS_tuple_cyclic_pullback {V : Type}
    (d : Nat) (positive : 0<d) (tuple : Fin d→V) :
    electionRMTCyclicWordRight (List.ofFn tuple)=
      List.ofFn (fun i => tuple ((cyclicPermutation d positive).backward i)) := by
  cases d with
  | zero => omega
  | succ n =>
    rw [List.ofFn_succ_last,election_rmt_actual_period_ENTIRE_right_WORD_snoc]
    symm
    rw [List.ofFn_succ,election_rmt_phase_coordinates_ENTIRE_cyclic_backward_ZERO]
    apply congrArg (fun tail => tuple (Fin.last n)::tail)
    apply congrArg List.ofFn
    funext i
    rw [election_rmt_phase_coordinates_ENTIRE_cyclic_backward_SUCC]

/-- ALL actual right WORD shifts are pullback by the full cyclic power. -/
theorem election_rmt_phase_coordinates_ENTIRE_WORD_right_POWER_IS_tuple_cyclic_pullback {V : Type}
    (d : Nat) (positive : 0<d) (power : Nat) (tuple : Fin d→V) :
    electionRMTCyclicIterate electionRMTCyclicWordRight power (List.ofFn tuple)=
      List.ofFn (fun i => tuple (((cyclicPermutation d positive).power power).backward i)) := by
  have commute (power : Nat) (word : List V) :
      electionRMTCyclicIterate electionRMTCyclicWordRight power (electionRMTCyclicWordRight word)=
        electionRMTCyclicWordRight (electionRMTCyclicIterate electionRMTCyclicWordRight power word) := by
    induction power generalizing word with
    | zero => rfl
    | succ power ih => exact ih (electionRMTCyclicWordRight word)
  induction power with
  | zero => rfl
  | succ power ih =>
    change electionRMTCyclicIterate electionRMTCyclicWordRight power (electionRMTCyclicWordRight (List.ofFn tuple))=_
    rw [commute,ih,election_rmt_phase_coordinates_ENTIRE_WORD_right_IS_tuple_cyclic_pullback]
    rfl

/-- Actual WORD reflection is exactly pullback by Fin.rev. -/
theorem election_rmt_phase_coordinates_ENTIRE_WORD_reverse_IS_tuple_reflection {V : Type} {d : Nat}
    (tuple : Fin d→V) : (List.ofFn tuple).reverse=List.ofFn (fun i => tuple (Fin.rev i)) := by
  apply List.ext_getElem (by simp only [List.length_reverse,List.length_ofFn])
  intro i first last
  rw [List.getElem_reverse,List.getElem_ofFn,List.getElem_ofFn]
  apply congrArg tuple
  apply Fin.ext
  simp only [List.length_ofFn]
  change d-1-i=d-(i+1)
  omega

/-- Independent complete boundary-index action: reverse first if signed,
then rotate right by the literal phase. Both maps are actual finite inverses. -/
def electionRMTBoundaryIndexPhaseLabels (d : Nat) (positive : 0<d) (phase : Fin d×Bool) : LabelIso (Fin d) (Fin d) :=
  (electionSPFlatPositionAction phase.snd d).trans ((cyclicPermutation d positive).power phase.fst.val)

/-- EACH genuine signed WORD evaluator equals the exact finite-position
pullback, retaining every original physical boundary entry. -/
theorem election_rmt_phase_coordinates_ENTIRE_signed_WORD_IS_boundary_index_pullback {V : Type}
    (d : Nat) (positive : 0<d) (phase : Fin d×Bool) (tuple : Fin d→V) :
    electionRMTBoundaryPhaseWord phase (List.ofFn tuple)=
      List.ofFn (fun i => tuple ((electionRMTBoundaryIndexPhaseLabels d positive phase).backward i)) := by
  rcases phase with ⟨power,sign⟩
  cases sign with
  | false => exact election_rmt_phase_coordinates_ENTIRE_WORD_right_POWER_IS_tuple_cyclic_pullback d positive power.val tuple
  | true =>
    change electionRMTCyclicIterate electionRMTCyclicWordRight power.val ((List.ofFn tuple).reverse)=_
    rw [election_rmt_phase_coordinates_ENTIRE_WORD_reverse_IS_tuple_reflection,
      election_rmt_phase_coordinates_ENTIRE_WORD_right_POWER_IS_tuple_cyclic_pullback]
    rfl

/-- Literal value of EVERY boundary-index action, derived from cyclic
powers and the actual ordered reflection. -/
theorem election_rmt_phase_coordinates_ENTIRE_boundary_index_phase_value (d : Nat) (positive : 0<d)
    (phase : Fin d×Bool) (i : Fin d) :
    ((electionRMTBoundaryIndexPhaseLabels d positive phase).forward i).val=
      ((if phase.snd then d-1-i.val else i.val)+phase.fst.val)%d := by
  change (((cyclicPermutation d positive).power phase.fst.val).forward
    ((electionSPFlatPositionAction phase.snd d).forward i)).val=_
  rw [cyclic_power_value,election_sp_flat_action_ENTIRE_position_value]

/-- The actual compensated boundary permutation on ALL d positions. -/
def electionRMTBoundaryCompensatedIndexLabels (n : Nat) (phase : Fin (n+2)×Bool) : LabelIso (Fin (n+2)) (Fin (n+2)) :=
  electionRMTBoundaryIndexPhaseLabels (n+2) (by omega) (electionRMTPhysicalDihedralPhaseInverse phase)

/-- Complete boundary-WORD return IFF covariance at EVERY actual position.
This derives the physical action; it is not an assumed word grammar. -/
theorem election_rmt_phase_coordinates_ENTIRE_complete_WORD_return_IFF_ALL_boundary_coordinates {V : Type}
    (permutation : LabelIso V V) {n : Nat} (phase : Fin (n+2)×Bool)
    (word : ElectionRMTCompleteBoundaryWordOwner V n) :
    electionRMTBoundaryPhaseWord (electionRMTPhysicalDihedralPhaseInverse phase)
      ((electionRMTCompleteBoundaryWord word).map permutation.forward)=electionRMTCompleteBoundaryWord word ↔
      ∀ i,permutation.forward (electionRMTCompleteBoundaryValue word i)=
        electionRMTCompleteBoundaryValue word ((electionRMTBoundaryCompensatedIndexLabels n phase).forward i) := by
  rw [election_rmt_phase_coordinates_ENTIRE_original_WORD_IS_actual_ordered_tuple,List.map_ofFn,
    election_rmt_phase_coordinates_ENTIRE_signed_WORD_IS_boundary_index_pullback,
    election_rmt_phase_coordinates_ENTIRE_ofFn_equality_IFF_ALL_coordinates]
  let labels := electionRMTBoundaryCompensatedIndexLabels n phase
  constructor
  · intro same i
    have observed := same (labels.forward i)
    change permutation.forward (electionRMTCompleteBoundaryValue word (labels.backward (labels.forward i)))=_ at observed
    rw [labels.left_inverse] at observed
    exact observed
  · intro same i
    exact (same (labels.backward i)).trans (congrArg (electionRMTCompleteBoundaryValue word) (labels.right_inverse i))

/-- EVERY literal compensated boundary index is k-p or p-ONE-k modulo d,
with the original first pole ZERO and last pole d-ONE. -/
theorem election_rmt_phase_coordinates_ENTIRE_compensated_boundary_index_LITERAL_value (n : Nat)
    (phase : Fin (n+2)×Bool) (i : Fin (n+2)) :
    ((electionRMTBoundaryCompensatedIndexLabels n phase).forward i).val=
      if phase.snd then (phase.fst.val+(n+2)-1-i.val)%(n+2)
      else (i.val+(n+2)-phase.fst.val)%(n+2) := by
  unfold electionRMTBoundaryCompensatedIndexLabels
  rw [election_rmt_phase_coordinates_ENTIRE_boundary_index_phase_value]
  rcases phase with ⟨power,sign⟩
  cases sign with
  | false =>
    change (i.val+((n+2)-power.val)%(n+2))%(n+2)=(i.val+(n+2)-power.val)%(n+2)
    rw [Nat.add_comm i.val,Nat.mod_add_mod]
    apply congrArg (fun k => k%(n+2))
    have bound := power.isLt
    omega
  | true =>
    change (((n+2)-1-i.val)+power.val)%(n+2)=(power.val+(n+2)-1-i.val)%(n+2)
    apply congrArg (fun k => k%(n+2))
    have bound := i.isLt
    omega

/-- Independent cyclic OWNER action. Closing ZERO uses edge order, which
has the original ONE-position difference from boundary-vertex reflection. -/
def electionRMTGammaOwnerIndexPhaseLabels (n : Nat) (phase : Fin (n+2)×Bool) : LabelIso (Fin (n+2)) (Fin (n+2)) :=
  (if phase.snd then (electionSPFlatPositionAction true (n+2)).trans (cyclicPermutation (n+2) (by omega))
    else LabelIso.identity _).trans ((cyclicPermutation (n+2) (by omega)).power phase.fst.val)

/-- EVERY actual owner phase is e+p or p-e modulo d. -/
theorem election_rmt_phase_coordinates_ENTIRE_owner_index_phase_value (n : Nat)
    (phase : Fin (n+2)×Bool) (i : Fin (n+2)) :
    ((electionRMTGammaOwnerIndexPhaseLabels n phase).forward i).val=
      ((if phase.snd then n+2-i.val else i.val)+phase.fst.val)%(n+2) := by
  rcases phase with ⟨power,sign⟩
  cases sign with
  | false => exact cyclic_power_value (n+2) (by omega) power.val i
  | true =>
    change (((cyclicPermutation (n+2) (by omega)).power power.val).forward
      ((cyclicPermutation (n+2) (by omega)).forward ((electionSPFlatPositionAction true (n+2)).forward i))).val=_
    rw [cyclic_power_value,cyclic_permutation_value,election_sp_flat_action_ENTIRE_position_value]
    change ((((n+2)-1-i.val)+1)%(n+2)+power.val)%(n+2)=((n+2-i.val)+power.val)%(n+2)
    rw [Nat.mod_add_mod]
    apply congrArg (fun k => k%(n+2))
    have bound := i.isLt
    omega

def electionRMTGammaOwnerCompensatedIndexLabels (n : Nat) (phase : Fin (n+2)×Bool) : LabelIso (Fin (n+2)) (Fin (n+2)) :=
  electionRMTGammaOwnerIndexPhaseLabels n (electionRMTPhysicalDihedralPhaseInverse phase)

/-- Original compensated OWNER index is e-p or p-e; boundary reflection
has p-ONE-k instead. All labels are derived from actual finite inverses. -/
theorem election_rmt_phase_coordinates_ENTIRE_compensated_owner_index_LITERAL_value (n : Nat)
    (phase : Fin (n+2)×Bool) (i : Fin (n+2)) :
    ((electionRMTGammaOwnerCompensatedIndexLabels n phase).forward i).val=
      if phase.snd then (phase.fst.val+(n+2)-i.val)%(n+2)
      else (i.val+(n+2)-phase.fst.val)%(n+2) := by
  unfold electionRMTGammaOwnerCompensatedIndexLabels
  rw [election_rmt_phase_coordinates_ENTIRE_owner_index_phase_value]
  rcases phase with ⟨power,sign⟩
  cases sign with
  | false =>
    change (i.val+((n+2)-power.val)%(n+2))%(n+2)=(i.val+(n+2)-power.val)%(n+2)
    rw [Nat.add_comm i.val,Nat.mod_add_mod]
    apply congrArg (fun k => k%(n+2))
    have bound := power.isLt
    omega
  | true =>
    change (((n+2)-i.val)+power.val)%(n+2)=(power.val+(n+2)-i.val)%(n+2)
    apply congrArg (fun k => k%(n+2))
    have bound := i.isLt
    omega

/-- Independent equivariant complete boundary placement, with literal
physical labels and the DERIVED compensated finite boundary permutation. -/
abbrev ElectionRMTCovariantBoundaryWord {V : Type} (permutation : LabelIso V V)
    (n : Nat) (phase : Fin (n+2)×Bool) :=
  {boundary : ElectionRMTDistinctBoundaryWord V n // ∀ i,
    permutation.forward (boundary.val ((electionRMTBoundaryWordPositionLabels n).backward i))=
      boundary.val ((electionRMTBoundaryWordPositionLabels n).backward
        ((electionRMTBoundaryCompensatedIndexLabels n phase).forward i))}

/-- A covariant boundary implies BOTH directions of preservation of its
physical complement, with arbitrary external sigma and no global involution. -/
theorem election_rmt_phase_coordinates_ENTIRE_boundary_complement_invariant {V : Type}
    (permutation : LabelIso V V) {n : Nat} (phase : Fin (n+2)×Bool)
    (boundary : ElectionRMTCovariantBoundaryWord permutation n phase) (v : V) :
    (∀ p,v≠boundary.val.val p) ↔ (∀ p,permutation.forward v≠boundary.val.val p) := by
  let positions := electionRMTBoundaryWordPositionLabels n
  let action := electionRMTBoundaryCompensatedIndexLabels n phase
  constructor
  · intro outside p same
    let i := action.backward (positions.forward p)
    have moved := boundary.property i
    change permutation.forward (boundary.val.val (positions.backward i))=
      boundary.val.val (positions.backward (action.forward (action.backward (positions.forward p)))) at moved
    rw [action.right_inverse,positions.left_inverse] at moved
    exact outside (positions.backward i) (label_iso_injective permutation (same.trans moved.symm))
  · intro outside p same
    have moved := boundary.property (positions.forward p)
    change permutation.forward (boundary.val.val (positions.backward (positions.forward p)))=
      boundary.val.val (positions.backward (action.forward (positions.forward p))) at moved
    rw [positions.left_inverse] at moved
    exact outside (positions.backward (action.forward (positions.forward p))) ((congrArg permutation.forward same).trans moved)

/-- Actual physical sigma restricted to the independent off-WORD stock. -/
noncomputable def electionRMTBoundaryRemainingPermutation {V : Type}
    (permutation : LabelIso V V) {n : Nat} (phase : Fin (n+2)×Bool)
    (boundary : ElectionRMTCovariantBoundaryWord permutation n phase) :
    LabelIso {v : V // ∀ p,v≠boundary.val.val p} {v : V // ∀ p,v≠boundary.val.val p} :=
  restrictedLabelIso permutation (fun v => ∀ p,v≠boundary.val.val p) (fun v => ∀ p,v≠boundary.val.val p)
    (election_rmt_phase_coordinates_ENTIRE_boundary_complement_invariant permutation phase boundary)

/-- BOTH entire independent complete WORD-owner return / covariant actual
boundary plus arbitrary equivariant OWNER function maps. All private populations,
COMPLETE closing and physical sigma labels remain the SAME. -/
noncomputable def electionRMTPhaseFixedWordOwnerCovariantLabels {V : Type}
    (permutation : LabelIso V V) (n : Nat) (phase : Fin (n+2)×Bool) :
    LabelIso {word : ElectionRMTCompleteBoundaryWordOwner V n // ElectionRMTCompleteWordOwnerPhaseFixed permutation phase word}
      (Sigma (fun boundary : ElectionRMTCovariantBoundaryWord permutation n phase =>
        ElectionSPActualEquivariantFunction (electionRMTBoundaryRemainingPermutation permutation phase boundary)
          (electionRMTGammaOwnerCompensatedIndexLabels n phase))) where
  forward word := by
    let boundary : ElectionRMTCovariantBoundaryWord permutation n phase :=
      ⟨⟨word.val.boundary,word.val.boundary_injective⟩,
        (election_rmt_phase_coordinates_ENTIRE_complete_WORD_return_IFF_ALL_boundary_coordinates permutation phase word.val).mp word.property.1⟩
    refine ⟨boundary,⟨word.val.owner,?_⟩⟩
    intro v
    obtain ⟨w,physical,owner⟩ := word.property.2 v
    have same : (electionRMTBoundaryRemainingPermutation permutation phase boundary).forward v=w := Subtype.ext physical.symm
    rw [same]
    apply Fin.ext
    exact owner.trans (election_rmt_phase_coordinates_ENTIRE_owner_index_phase_value n
      (electionRMTPhysicalDihedralPhaseInverse phase) (word.val.owner v)).symm
  backward data := by
    let word : ElectionRMTCompleteBoundaryWordOwner V n := ⟨data.fst.val.val,data.fst.val.property,data.snd.val⟩
    refine ⟨word,?_,?_⟩
    · exact (election_rmt_phase_coordinates_ENTIRE_complete_WORD_return_IFF_ALL_boundary_coordinates permutation phase word).mpr data.fst.property
    · intro v
      refine ⟨(electionRMTBoundaryRemainingPermutation permutation phase data.fst).forward v,rfl,?_⟩
      exact (congrArg Fin.val (data.snd.property v)).trans
        (election_rmt_phase_coordinates_ENTIRE_owner_index_phase_value n (electionRMTPhysicalDihedralPhaseInverse phase) (data.snd.val v))
  left_inverse word := Subtype.ext rfl
  right_inverse data := by
    rcases data with ⟨⟨⟨boundary,injective⟩,covariant⟩,⟨owner,commutes⟩⟩
    rfl

/-- Every actual remaining physical cycle carries ONE target owner phase
fixed by its ENTIRE genuine cycle return. No period is truncated. -/
abbrev ElectionRMTBoundaryOwnerReturnPhases {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) {n : Nat} (phase : Fin (n+2)×Bool)
    (boundary : ElectionRMTCovariantBoundaryWord permutation n phase) :=
  ElectionSPActualCycleFunctionPhases (electionRMTBoundaryRemainingListing vertices boundary.val)
    (electionRMTBoundaryRemainingPermutation permutation phase boundary) (electionRMTGammaOwnerCompensatedIndexLabels n phase)

/-- BOTH EVERY actual equivariant owner function / independent physical
cycle-return phase maps. The protected general return kernel allows arbitrary
sigma and arbitrary finite owner permutation, including ALL signed phases. -/
noncomputable def electionRMTBoundaryOwnerReturnPhaseLabels {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) {n : Nat} (phase : Fin (n+2)×Bool)
    (boundary : ElectionRMTCovariantBoundaryWord permutation n phase) :
    LabelIso (ElectionSPActualEquivariantFunction (electionRMTBoundaryRemainingPermutation permutation phase boundary)
      (electionRMTGammaOwnerCompensatedIndexLabels n phase))
      (ElectionRMTBoundaryOwnerReturnPhases vertices permutation phase boundary) :=
  electionSPActualCycleFunctionPhaseLabels (electionRMTBoundaryRemainingListing vertices boundary.val)
    (electionRMTBoundaryRemainingPermutation permutation phase boundary) (electionRMTGammaOwnerCompensatedIndexLabels n phase)

/-- Complete original signed fixed-frame data in independent covariant
physical boundary/cycle-owner phases. No Gamma graph or grammar appears. -/
noncomputable def electionRMTOriginalSignedFrameBoundaryOwnerReturnPhaseLabels {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n) (phase : Fin (n+2)×Bool) :
    LabelIso (ElectionRMTIndependentSignedPhysicalGammaFrame permutation (n+2) phase)
      (Sigma (fun boundary : ElectionRMTCovariantBoundaryWord permutation n phase =>
        ElectionRMTBoundaryOwnerReturnPhases vertices permutation phase boundary)) :=
  ((electionRMTOriginalSignedDegreeFrameCompleteWordOwnerLabels permutation n positive phase).trans
    (electionRMTPhaseFixedWordOwnerCovariantLabels permutation n phase)).trans
      (fiberwiseLabelIso (electionRMTBoundaryOwnerReturnPhaseLabels vertices permutation phase))

noncomputable def electionRMTCovariantBoundaryWordListing {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (n : Nat) (phase : Fin (n+2)×Bool) :
    FiniteListing (ElectionRMTCovariantBoundaryWord permutation n phase) :=
  subtypeListing (electionRMTDistinctBoundaryWordListing vertices n) (fun boundary => ∀ i,
    permutation.forward (boundary.val ((electionRMTBoundaryWordPositionLabels n).backward i))=
      boundary.val ((electionRMTBoundaryWordPositionLabels n).backward ((electionRMTBoundaryCompensatedIndexLabels n phase).forward i)))

noncomputable def electionRMTBoundaryOwnerReturnOrbitListing {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) {n : Nat} (phase : Fin (n+2)×Bool)
    (boundary : ElectionRMTCovariantBoundaryWord permutation n phase) :
    FiniteListing (PermutationOrbit (electionRMTBoundaryRemainingPermutation permutation phase boundary)) :=
  permutationOrbitListing (electionRMTBoundaryRemainingListing vertices boundary.val)
    (electionRMTBoundaryRemainingPermutation permutation phase boundary)

/-- Literal owner choices at ONE actual remaining physical orbit: all
owner positions fixed by the original cycle length, with BOTH directions. -/
noncomputable def electionRMTBoundaryOwnerSingleReturnPhaseListing {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) {n : Nat} (phase : Fin (n+2)×Bool)
    (boundary : ElectionRMTCovariantBoundaryWord permutation n phase)
    (orbit : PermutationOrbit (electionRMTBoundaryRemainingPermutation permutation phase boundary)) :=
  subtypeListing (finListing (n+2)) (fun owner =>
    ((electionRMTGammaOwnerCompensatedIndexLabels n phase).power
      (finiteOrbitPeriod (electionRMTBoundaryRemainingListing vertices boundary.val)
        (electionRMTBoundaryRemainingPermutation permutation phase boundary) orbit)).forward owner=owner)

noncomputable def electionRMTBoundaryOwnerReturnPhasesListing {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) {n : Nat} (phase : Fin (n+2)×Bool)
    (boundary : ElectionRMTCovariantBoundaryWord permutation n phase) :
    FiniteListing (ElectionRMTBoundaryOwnerReturnPhases vertices permutation phase boundary) :=
  generalPiListing (electionRMTBoundaryOwnerReturnOrbitListing vertices permutation phase boundary)
    (electionRMTBoundaryOwnerSingleReturnPhaseListing vertices permutation phase boundary)

/-- ALL-order remaining owner factor is the PRODUCT of genuine owner
return fixed-position counts over EVERY actual physical remaining cycle. -/
theorem election_rmt_phase_coordinates_ENTIRE_independent_owner_return_PHASE_PRODUCT {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {n : Nat} (phase : Fin (n+2)×Bool)
    (boundary : ElectionRMTCovariantBoundaryWord permutation n phase) :
    finiteCardinality ⟨electionRMTBoundaryOwnerReturnPhasesListing vertices permutation phase boundary⟩=
      ((electionRMTBoundaryOwnerReturnOrbitListing vertices permutation phase boundary).elements.map (fun orbit =>
        finiteCardinality ⟨electionRMTBoundaryOwnerSingleReturnPhaseListing vertices permutation phase boundary orbit⟩)).prod :=
  cardinality_pi_general (electionRMTBoundaryOwnerReturnOrbitListing vertices permutation phase boundary)
    (fun orbit => ⟨electionRMTBoundaryOwnerSingleReturnPhaseListing vertices permutation phase boundary orbit⟩) _

/-- Independent complete physical boundary/cycle-owner phase enumeration. -/
noncomputable def electionRMTIndependentBoundaryOwnerPhaseFrameListing {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (phase : Fin (n+2)×Bool) :=
  sigmaListing (electionRMTCovariantBoundaryWordListing vertices permutation n phase)
    (electionRMTBoundaryOwnerReturnPhasesListing vertices permutation phase)

/-- ENTIRE original signed-frame count is the independent boundary SUM
of ALL actual physical-cycle owner-return PRODUCTS. The explicit canonical
boundary/owner permutations were DERIVED from the original whole frame. -/
theorem election_rmt_phase_coordinates_ENTIRE_original_SIGNED_FRAME_count_IS_boundary_SUM_actual_OWNER_RETURN_PRODUCT {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n) (phase : Fin (n+2)×Bool) :
    finiteCardinality ⟨electionRMTIndependentSignedPhysicalGammaFrameListing vertices permutation (n+2) phase⟩=
      ((electionRMTCovariantBoundaryWordListing vertices permutation n phase).elements.map (fun boundary =>
        ((electionRMTBoundaryOwnerReturnOrbitListing vertices permutation phase boundary).elements.map (fun orbit =>
          finiteCardinality ⟨electionRMTBoundaryOwnerSingleReturnPhaseListing vertices permutation phase boundary orbit⟩)).prod)).sum := by
  let labels := electionRMTOriginalSignedFrameBoundaryOwnerReturnPhaseLabels vertices permutation n positive phase
  refine (cardinality_bijection _ ⟨electionRMTIndependentBoundaryOwnerPhaseFrameListing vertices permutation n phase⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse).trans ?_
  rw [cardinality_sigma (electionRMTCovariantBoundaryWordListing vertices permutation n phase)
    (fun boundary => ⟨electionRMTBoundaryOwnerReturnPhasesListing vertices permutation phase boundary⟩)]
  exact congrArg List.sum (List.map_congr_left (fun boundary _ =>
    election_rmt_phase_coordinates_ENTIRE_independent_owner_return_PHASE_PRODUCT vertices permutation phase boundary))

/-- EVERY unsigned compensated owner power is its literal modulo-d
translation, at arbitrary original cycle length. -/
theorem election_rmt_phase_coordinates_ENTIRE_rotation_owner_POWER_value (n : Nat)
    (phase : Fin (n+2)) (period : Nat) (i : Fin (n+2)) :
    (((electionRMTGammaOwnerCompensatedIndexLabels n (phase,false)).power period).forward i).val=
      (i.val+(((n+2)-phase.val)%(n+2))*period)%(n+2) := by
  have step (i : Fin (n+2)) :
      ((electionRMTGammaOwnerCompensatedIndexLabels n (phase,false)).forward i).val=
        (i.val+((n+2)-phase.val)%(n+2))%(n+2) :=
    election_rmt_phase_coordinates_ENTIRE_owner_index_phase_value n (electionRMTPhysicalDihedralPhaseInverse (phase,false)) i
  induction period with
  | zero => exact (Nat.mod_eq_of_lt i.isLt).symm
  | succ period ih =>
    rw [label_power_succ_apply,step,ih,Nat.mod_add_mod,Nat.mul_succ,Nat.add_assoc]

/-- Rotation owners fixed by an actual period exist at EVERY owner index
IFF the literal translation returns. No smaller/global physical period is assumed. -/
theorem election_rmt_phase_coordinates_ENTIRE_rotation_owner_RETURN_fixed_IFF (n : Nat)
    (phase : Fin (n+2)) (period : Nat) (i : Fin (n+2)) :
    ((electionRMTGammaOwnerCompensatedIndexLabels n (phase,false)).power period).forward i=i ↔
      ((((n+2)-phase.val)%(n+2))*period)%(n+2)=0 := by
  have same : ((electionRMTGammaOwnerCompensatedIndexLabels n (phase,false)).power period).forward i=
      ((cyclicPermutation (n+2) (by omega)).power ((((n+2)-phase.val)%(n+2))*period)).forward i :=
    Fin.ext ((election_rmt_phase_coordinates_ENTIRE_rotation_owner_POWER_value n phase period i).trans
      (cyclic_power_value (n+2) (by omega) _ i).symm)
  rw [same]
  exact cyclic_power_fixed_iff (n+2) (by omega) _ i

/-- BOTH exact original owner-return position / numeric rotation-factor
maps: d genuine positions when the translation returns, ZERO otherwise. -/
def electionRMTRotationOwnerReturnNumericLabels (n : Nat) (phase : Fin (n+2)) (period : Nat) :
    LabelIso {i : Fin (n+2) // ((electionRMTGammaOwnerCompensatedIndexLabels n (phase,false)).power period).forward i=i}
      (Fin (if ((((n+2)-phase.val)%(n+2))*period)%(n+2)=0 then n+2 else 0)) := by
  by_cases returns : ((((n+2)-phase.val)%(n+2))*period)%(n+2)=0
  · rw [ite_eq_left returns]
    exact {forward i := i.val
           backward i := ⟨i,(election_rmt_phase_coordinates_ENTIRE_rotation_owner_RETURN_fixed_IFF n phase period i).mpr returns⟩
           left_inverse _ := Subtype.ext rfl
           right_inverse _ := rfl}
  · rw [ite_eq_right returns]
    exact {forward i := False.elim (returns ((election_rmt_phase_coordinates_ENTIRE_rotation_owner_RETURN_fixed_IFF n phase period i.val).mp i.property))
           backward i := Fin.elim0 i
           left_inverse i := False.elim (returns ((election_rmt_phase_coordinates_ENTIRE_rotation_owner_RETURN_fixed_IFF n phase period i.val).mp i.property))
           right_inverse i := Fin.elim0 i}

/-- EACH remaining actual physical orbit has the DERIVED numerical
rotation owner factor, for ALL sizes/periods and arbitrary physical sigma. -/
theorem election_rmt_phase_coordinates_ENTIRE_original_rotation_OWNER_RETURN_numeric_factor {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {n : Nat} (phase : Fin (n+2))
    (boundary : ElectionRMTCovariantBoundaryWord permutation n (phase,false))
    (orbit : PermutationOrbit (electionRMTBoundaryRemainingPermutation permutation (phase,false) boundary)) :
    finiteCardinality ⟨electionRMTBoundaryOwnerSingleReturnPhaseListing vertices permutation (phase,false) boundary orbit⟩=
      if ((((n+2)-phase.val)%(n+2))*finiteOrbitPeriod (electionRMTBoundaryRemainingListing vertices boundary.val)
        (electionRMTBoundaryRemainingPermutation permutation (phase,false) boundary) orbit)%(n+2)=0 then n+2 else 0 := by
  let period := finiteOrbitPeriod (electionRMTBoundaryRemainingListing vertices boundary.val)
    (electionRMTBoundaryRemainingPermutation permutation (phase,false) boundary) orbit
  let labels := electionRMTRotationOwnerReturnNumericLabels n phase period
  exact (cardinality_bijection _ ⟨finListing _⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
    (by rw [cardinality_from_listing _ (finListing _)];exact List.length_finRange)

/-- ENTIRE original rotation fixed-frame count is its independent boundary
SUM with explicit numerical owner-return factors over ALL remaining cycles.
Actual Gamma/profile/native weights remain separate mandatory clauses. -/
theorem election_rmt_phase_coordinates_ENTIRE_original_ROTATION_FRAME_count_numeric_OWNER_RETURN_factors {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n) (phase : Fin (n+2)) :
    finiteCardinality ⟨electionRMTIndependentSignedPhysicalGammaFrameListing vertices permutation (n+2) (phase,false)⟩=
      ((electionRMTCovariantBoundaryWordListing vertices permutation n (phase,false)).elements.map (fun boundary =>
        ((electionRMTBoundaryOwnerReturnOrbitListing vertices permutation (phase,false) boundary).elements.map (fun orbit =>
          if ((((n+2)-phase.val)%(n+2))*finiteOrbitPeriod (electionRMTBoundaryRemainingListing vertices boundary.val)
            (electionRMTBoundaryRemainingPermutation permutation (phase,false) boundary) orbit)%(n+2)=0 then n+2 else 0)).prod)).sum := by
  refine (election_rmt_phase_coordinates_ENTIRE_original_SIGNED_FRAME_count_IS_boundary_SUM_actual_OWNER_RETURN_PRODUCT
    vertices permutation n positive (phase,false)).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro boundary _
  apply congrArg List.prod
  apply List.map_congr_left
  intro orbit _
  exact election_rmt_phase_coordinates_ENTIRE_original_rotation_OWNER_RETURN_numeric_factor vertices permutation phase boundary orbit


/-- ENTIRE original signed SOURCE count over the independent covariant
physical boundary and ALL actual remaining-cycle OWNER RETURN PHASES.
Both complete original fixed-frame maps preserve the actual native WORD,
private return profiles and DERIVED Gamma phase-period modes. Boundary
phase/falling and weighted profile regrouping remain mandatory. -/
theorem election_rmt_phase_coordinates_ENTIRE_original_SIGNED_SOURCE_count_IS_boundary_OWNER_RETURN_PHASES_actual_Gamma_SUM {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n) (phase : Fin (n+2)×Bool) :
    let labels := electionRMTOriginalSignedFrameBoundaryOwnerReturnPhaseLabels vertices permutation n positive phase
    let weight := fun frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation (n+2) phase =>
      ((electionRMTSignedGammaAcceptedReturnedNativeListing permutation phase frame).elements.map (fun codes =>
        ((electionRMTSignedGammaReturnOrbitListing permutation phase frame).elements.map (fun orbit =>
          let matching := electionRMTSignedGammaReturnMatching permutation phase frame
          let indices := electionRMTCyclicGammaSlotListing frame.val.snd
          let points := electionRMTCyclicGammaCellListing
            (ordinaryTwoMarkListing vertices frame.val.fst.val.fst frame.val.fst.val.snd) frame.val.snd
            (permutationOrbitRepresentative matching.slots orbit)
          electionSPNumericGammaEvaluator (actualPermutationNumericProfile points
            (electionRMTGammaOrbitReturnPrivateLabels indices matching.slots
              (ElectionRMTCyclicGammaCell frame.val.snd) matching.privateLabels orbit))
            (electionRMTWordPhasePowerOrientation phase.snd (finiteOrbitPeriod indices matching.slots orbit)) (codes.val orbit))).prod)).sum
    finiteCardinality ⟨electionRMTCompensatedFixedRSourceListing vertices permutation (n+2) phase⟩=
      ((electionRMTIndependentBoundaryOwnerPhaseFrameListing vertices permutation n phase).elements.map
        (fun word => weight (labels.backward word))).sum := by
  dsimp only
  refine (election_rmt_word_action_ENTIRE_original_SIGNED_SOURCE_actual_FRAME_WORD_SUM_PHASE_PERIOD_Gamma_PRODUCT
    vertices permutation (n+2) phase).trans ?_
  let labels := electionRMTOriginalSignedFrameBoundaryOwnerReturnPhaseLabels vertices permutation n positive phase
  let original := electionRMTIndependentSignedPhysicalGammaFrameListing vertices permutation (n+2) phase
  let independent := electionRMTIndependentBoundaryOwnerPhaseFrameListing vertices permutation n phase
  have unique : (independent.elements.map labels.backward).Nodup :=
    List.Pairwise.map labels.backward (fun a b different same => different (label_iso_backward_injective labels same)) independent.nodup
  have order : original.elements.Perm (independent.elements.map labels.backward) :=
    (List.perm_ext_iff_of_nodup original.nodup unique).mpr (by
      intro frame
      constructor
      · intro _
        exact List.mem_map.mpr ⟨labels.forward frame,independent.complete _,labels.left_inverse frame⟩
      · intro _
        exact original.complete frame)
  exact ((order.map _).sum_nat).trans (by rw [List.map_map];rfl)

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Finite affine reflection, used ONLY for the derived boundary/owner
index actions. The original physical permutation is never restricted. -/
def electionRMTAffineReflectionLabels {d : Nat} (phase : Fin d) : LabelIso (Fin d) (Fin d) := by
  letI : NeZero d := ⟨by have bound := phase.isLt;omega⟩
  exact {forward i := phase-i
         backward i := phase-i
         left_inverse i := by grind
         right_inverse i := by grind}

/-- ALL actual finite reflection powers have their literal parity. -/
theorem election_rmt_reflection_factors_ENTIRE_affine_POWER_value {d : Nat}
    (phase : Fin d) (period : Nat) (i : Fin d) :
    ((electionRMTAffineReflectionLabels phase).power period).forward i=
      if period%2=0 then i else (electionRMTAffineReflectionLabels phase).forward i := by
  induction period with
  | zero => rfl
  | succ period ih =>
    rw [label_power_succ_apply,ih]
    by_cases even : period%2=0
    · have next : (period+1)%2≠0 := by omega
      rw [ite_eq_left even,ite_eq_right next]
    · have next : (period+1)%2=0 := by omega
      rw [ite_eq_right even,ite_eq_left next]
      exact (electionRMTAffineReflectionLabels phase).left_inverse i

/-- EVERY affine fixed position satisfies exactly one of the TWO literal
doubling equations, with no modular division or assumed roots. -/
theorem election_rmt_reflection_factors_ENTIRE_affine_fixed_IFF_doubling {d : Nat}
    (phase i : Fin d) :
    (electionRMTAffineReflectionLabels phase).forward i=i ↔
      2*i.val=phase.val ∨ 2*i.val=phase.val+d := by
  have phaseBound := phase.isLt
  have indexBound := i.isLt
  change phase-i=i ↔ _
  rw [Fin.ext_iff,Fin.val_sub]
  have sum : (d-i.val)+phase.val=phase.val+d-i.val := by omega
  rw [sum]
  by_cases before : i.val≤phase.val
  · have split : phase.val+d-i.val=d+(phase.val-i.val) := by omega
    have short : phase.val-i.val<d := by omega
    rw [split,Nat.add_mod_left,Nat.mod_eq_of_lt short]
    omega
  · have short : phase.val+d-i.val<d := by omega
    rw [Nat.mod_eq_of_lt short]
    omega

/-- Exact finite affine fixed-position factor: even degree gives TWO or
ZERO according to phase parity; odd degree gives ONE. -/
def electionRMTAffineReflectionFixedPositionCount (d phase : Nat) : Nat :=
  if d%2=0 then if phase%2=0 then 2 else 0 else 1

/-- BOTH exact affine fixed-position / numerical factor maps. All roots
and their uniqueness are derived from the original finite doubling equations. -/
def electionRMTAffineReflectionFixedPositionNumericLabels {d : Nat} (phase : Fin d) :
    LabelIso (PermutationFixedPoint (electionRMTAffineReflectionLabels phase))
      (Fin (electionRMTAffineReflectionFixedPositionCount d phase.val)) := by
  have phaseBound := phase.isLt
  by_cases degreeEven : d%2=0
  · by_cases phaseEven : phase.val%2=0
    · change LabelIso _ (Fin (if d%2=0 then if phase.val%2=0 then 2 else 0 else 1))
      rw [ite_eq_left degreeEven,ite_eq_left phaseEven]
      exact {
        forward v := ⟨if 2*v.val.val=phase.val then 0 else 1,by split <;> omega⟩
        backward i := ⟨⟨if i.val=0 then phase.val/2 else (phase.val+d)/2,by
          split <;> omega⟩,by
          apply (election_rmt_reflection_factors_ENTIRE_affine_fixed_IFF_doubling phase _).mpr
          by_cases zero : i.val=0
          · simp only [ite_eq_left zero];left;omega
          · simp only [ite_eq_right zero];right;omega⟩
        left_inverse v := by
          apply Subtype.ext
          apply Fin.ext
          have roots := (election_rmt_reflection_factors_ENTIRE_affine_fixed_IFF_doubling phase v.val).mp v.property
          change (if (if 2*v.val.val=phase.val then (0 : Nat) else 1)=0 then phase.val/2 else (phase.val+d)/2)=v.val.val
          by_cases first : 2*v.val.val=phase.val
          · rw [ite_eq_left first]
            change phase.val/2=v.val.val
            omega
          · rw [ite_eq_right first]
            change (phase.val+d)/2=v.val.val
            omega
        right_inverse i := by
          apply Fin.ext
          have bound := i.isLt
          change (if 2*(if i.val=0 then phase.val/2 else (phase.val+d)/2)=phase.val then (0 : Nat) else 1)=i.val
          by_cases zero : i.val=0
          · rw [ite_eq_left zero]
            have root : 2*(phase.val/2)=phase.val := by omega
            rw [ite_eq_left root];exact zero.symm
          · rw [ite_eq_right zero]
            have other : 2*((phase.val+d)/2)≠phase.val := by omega
            rw [ite_eq_right other];omega }
    · change LabelIso _ (Fin (if d%2=0 then if phase.val%2=0 then 2 else 0 else 1))
      rw [ite_eq_left degreeEven,ite_eq_right phaseEven]
      have empty (v : PermutationFixedPoint (electionRMTAffineReflectionLabels phase)) : False := by
        have roots := (election_rmt_reflection_factors_ENTIRE_affine_fixed_IFF_doubling phase v.val).mp v.property
        omega
      exact {forward v := False.elim (empty v)
             backward i := Fin.elim0 i
             left_inverse v := False.elim (empty v)
             right_inverse i := Fin.elim0 i}
  · change LabelIso _ (Fin (if d%2=0 then if phase.val%2=0 then 2 else 0 else 1))
    rw [ite_eq_right degreeEven]
    have degreeOdd : d%2=1 := by omega
    exact {
      forward _ := ⟨0,by omega⟩
      backward _ := ⟨⟨if phase.val%2=0 then phase.val/2 else (phase.val+d)/2,by
        split <;> omega⟩,by
        apply (election_rmt_reflection_factors_ENTIRE_affine_fixed_IFF_doubling phase _).mpr
        by_cases phaseEven : phase.val%2=0
        · simp only [ite_eq_left phaseEven];left;omega
        · simp only [ite_eq_right phaseEven];right;omega⟩
      left_inverse v := by
        apply Subtype.ext
        apply Fin.ext
        have roots := (election_rmt_reflection_factors_ENTIRE_affine_fixed_IFF_doubling phase v.val).mp v.property
        change (if phase.val%2=0 then phase.val/2 else (phase.val+d)/2)=v.val.val
        split <;> omega
      right_inverse i := Fin.ext (by have bound := i.isLt;change 0=i.val;omega) }

/-- BOTH affine return-phase / numeric factor maps at EVERY actual period.
Even periods retain all d positions; odd periods retain exactly the derived
ONE/TWO/ZERO fixed positions. -/
def electionRMTAffineReflectionReturnNumericLabels {d : Nat} (phase : Fin d) (period : Nat) :
    LabelIso {i : Fin d // ((electionRMTAffineReflectionLabels phase).power period).forward i=i}
      (Fin (if period%2=0 then d else electionRMTAffineReflectionFixedPositionCount d phase.val)) := by
  by_cases even : period%2=0
  · rw [ite_eq_left even]
    exact {forward i := i.val
           backward i := ⟨i,by rw [election_rmt_reflection_factors_ENTIRE_affine_POWER_value,ite_eq_left even]⟩
           left_inverse _ := Subtype.ext rfl
           right_inverse _ := rfl}
  · rw [ite_eq_right even]
    let labels : LabelIso {i : Fin d // ((electionRMTAffineReflectionLabels phase).power period).forward i=i}
        (PermutationFixedPoint (electionRMTAffineReflectionLabels phase)) := {
      forward i := ⟨i.val,by
        have fixed := i.property
        rw [election_rmt_reflection_factors_ENTIRE_affine_POWER_value,ite_eq_right even] at fixed
        exact fixed⟩
      backward i := ⟨i.val,by
        rw [election_rmt_reflection_factors_ENTIRE_affine_POWER_value,ite_eq_right even]
        exact i.property⟩
      left_inverse _ := Subtype.ext rfl
      right_inverse _ := Subtype.ext rfl }
    exact labels.trans (electionRMTAffineReflectionFixedPositionNumericLabels phase)

/-- The DERIVED original reflected owner permutation IS the finite affine
reflection on actual owner positions. This asserts nothing about physical sigma. -/
theorem election_rmt_reflection_factors_ENTIRE_actual_owner_reflection_IS_affine (n : Nat)
    (phase : Fin (n+2)) :
    electionRMTGammaOwnerCompensatedIndexLabels n (phase,true)=electionRMTAffineReflectionLabels phase := by
  apply label_iso_ext
  intro i
  apply Fin.ext
  rw [election_rmt_phase_coordinates_ENTIRE_compensated_owner_index_LITERAL_value]
  change (phase.val+(n+2)-i.val)%(n+2)=((n+2-i.val)+phase.val)%(n+2)
  apply congrArg (fun k => k%(n+2))
  have bound := i.isLt
  omega

/-- BOTH actual original reflected owner-return / numerical factor maps
for EVERY actual original physical cycle period. -/
def electionRMTReflectionOwnerReturnNumericLabels (n : Nat) (phase : Fin (n+2)) (period : Nat) :
    LabelIso {i : Fin (n+2) // ((electionRMTGammaOwnerCompensatedIndexLabels n (phase,true)).power period).forward i=i}
      (Fin (if period%2=0 then n+2 else electionRMTAffineReflectionFixedPositionCount (n+2) phase.val)) := by
  rw [election_rmt_reflection_factors_ENTIRE_actual_owner_reflection_IS_affine]
  exact electionRMTAffineReflectionReturnNumericLabels phase period

/-- EACH actual remaining physical cycle has its derived reflected-owner
numeric factor: d for an even return, otherwise the precise ONE/TWO/ZERO
finite affine fixed-position count. Physical sigma stays arbitrary. -/
theorem election_rmt_reflection_factors_ENTIRE_original_reflection_OWNER_RETURN_numeric_factor {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {n : Nat} (phase : Fin (n+2))
    (boundary : ElectionRMTCovariantBoundaryWord permutation n (phase,true))
    (orbit : PermutationOrbit (electionRMTBoundaryRemainingPermutation permutation (phase,true) boundary)) :
    finiteCardinality ⟨electionRMTBoundaryOwnerSingleReturnPhaseListing vertices permutation (phase,true) boundary orbit⟩=
      if (finiteOrbitPeriod (electionRMTBoundaryRemainingListing vertices boundary.val)
        (electionRMTBoundaryRemainingPermutation permutation (phase,true) boundary) orbit)%2=0 then n+2
      else electionRMTAffineReflectionFixedPositionCount (n+2) phase.val := by
  let period := finiteOrbitPeriod (electionRMTBoundaryRemainingListing vertices boundary.val)
    (electionRMTBoundaryRemainingPermutation permutation (phase,true) boundary) orbit
  let labels := electionRMTReflectionOwnerReturnNumericLabels n phase period
  exact (cardinality_bijection _ ⟨finListing _⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
    (by rw [cardinality_from_listing _ (finListing _)];exact List.length_finRange)

/-- ALL actual original reflection fixed frames have the independent
boundary SUM with explicit owner-return numeric PRODUCTS at EVERY remaining
physical cycle. Actual Gamma/native weights are not discarded or replaced. -/
theorem election_rmt_reflection_factors_ENTIRE_original_REFLECTION_FRAME_count_numeric_OWNER_RETURN_factors {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n) (phase : Fin (n+2)) :
    finiteCardinality ⟨electionRMTIndependentSignedPhysicalGammaFrameListing vertices permutation (n+2) (phase,true)⟩=
      ((electionRMTCovariantBoundaryWordListing vertices permutation n (phase,true)).elements.map (fun boundary =>
        ((electionRMTBoundaryOwnerReturnOrbitListing vertices permutation (phase,true) boundary).elements.map (fun orbit =>
          if (finiteOrbitPeriod (electionRMTBoundaryRemainingListing vertices boundary.val)
            (electionRMTBoundaryRemainingPermutation permutation (phase,true) boundary) orbit)%2=0 then n+2
          else electionRMTAffineReflectionFixedPositionCount (n+2) phase.val)).prod)).sum := by
  refine (election_rmt_phase_coordinates_ENTIRE_original_SIGNED_FRAME_count_IS_boundary_SUM_actual_OWNER_RETURN_PRODUCT
    vertices permutation n positive (phase,true)).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro boundary _
  apply congrArg List.prod
  apply List.map_congr_left
  intro orbit _
  exact election_rmt_reflection_factors_ENTIRE_original_reflection_OWNER_RETURN_numeric_factor vertices permutation phase boundary orbit

/-- Derived numerical owner-return factor for EVERY original signed phase.
The period is the actual whole remaining physical cycle length. -/
def electionRMTNumericOwnerReturnPhaseCount (n : Nat) (phase : Fin (n+2)×Bool) (period : Nat) : Nat :=
  if phase.snd then
    if period%2=0 then n+2 else electionRMTAffineReflectionFixedPositionCount (n+2) phase.fst.val
  else if ((((n+2)-phase.fst.val)%(n+2))*period)%(n+2)=0 then n+2 else 0

/-- EVERY actual signed owner-return phase cell is its derived numerical
factor, including ALL empty/zero/reflected/rotation cases. -/
theorem election_rmt_reflection_factors_ENTIRE_ALL_original_SIGNED_OWNER_RETURN_numeric_factors {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {n : Nat} (phase : Fin (n+2)×Bool)
    (boundary : ElectionRMTCovariantBoundaryWord permutation n phase)
    (orbit : PermutationOrbit (electionRMTBoundaryRemainingPermutation permutation phase boundary)) :
    finiteCardinality ⟨electionRMTBoundaryOwnerSingleReturnPhaseListing vertices permutation phase boundary orbit⟩=
      electionRMTNumericOwnerReturnPhaseCount n phase
        (finiteOrbitPeriod (electionRMTBoundaryRemainingListing vertices boundary.val)
          (electionRMTBoundaryRemainingPermutation permutation phase boundary) orbit) := by
  rcases phase with ⟨power,sign⟩
  cases sign with
  | false => exact election_rmt_phase_coordinates_ENTIRE_original_rotation_OWNER_RETURN_numeric_factor vertices permutation power boundary orbit
  | true => exact election_rmt_reflection_factors_ENTIRE_original_reflection_OWNER_RETURN_numeric_factor vertices permutation power boundary orbit

/-- ENTIRE original signed-frame census has explicit numeric owner-return
factors at ALL original phases and ALL actual physical remaining cycles.
Boundary falling/profile regrouping and the weighted Gamma sum remain open. -/
theorem election_rmt_reflection_factors_ENTIRE_ALL_original_SIGNED_FRAME_count_numeric_OWNER_RETURN_factors {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n) (phase : Fin (n+2)×Bool) :
    finiteCardinality ⟨electionRMTIndependentSignedPhysicalGammaFrameListing vertices permutation (n+2) phase⟩=
      ((electionRMTCovariantBoundaryWordListing vertices permutation n phase).elements.map (fun boundary =>
        ((electionRMTBoundaryOwnerReturnOrbitListing vertices permutation phase boundary).elements.map (fun orbit =>
          electionRMTNumericOwnerReturnPhaseCount n phase
            (finiteOrbitPeriod (electionRMTBoundaryRemainingListing vertices boundary.val)
              (electionRMTBoundaryRemainingPermutation permutation phase boundary) orbit))).prod)).sum := by
  refine (election_rmt_phase_coordinates_ENTIRE_original_SIGNED_FRAME_count_IS_boundary_SUM_actual_OWNER_RETURN_PRODUCT
    vertices permutation n positive phase).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro boundary _
  apply congrArg List.prod
  apply List.map_congr_left
  intro orbit _
  exact election_rmt_reflection_factors_ENTIRE_ALL_original_SIGNED_OWNER_RETURN_numeric_factors vertices permutation phase boundary orbit

/-- Original reflected boundary phase is p-ONE on the actual finite
boundary positions, distinct from the owner phase p. -/
def electionRMTBoundaryReflectionPhase (n : Nat) (phase : Fin (n+2)) : Fin (n+2) :=
  finiteResidue (n+2) (by omega) (phase.val+(n+2)-1)

/-- DERIVED boundary reflection equals its finite affine reflection at
phase p-ONE. This preserves the original first/last/joint ordering. -/
theorem election_rmt_reflection_factors_ENTIRE_actual_boundary_reflection_IS_affine (n : Nat)
    (phase : Fin (n+2)) :
    electionRMTBoundaryCompensatedIndexLabels n (phase,true)=
      electionRMTAffineReflectionLabels (electionRMTBoundaryReflectionPhase n phase) := by
  apply label_iso_ext
  intro i
  apply Fin.ext
  rw [election_rmt_phase_coordinates_ENTIRE_compensated_boundary_index_LITERAL_value]
  change (phase.val+(n+2)-1-i.val)%(n+2)=
    ((n+2-i.val)+(phase.val+(n+2)-1)%(n+2))%(n+2)
  rw [Nat.add_comm ((n+2)-i.val),Nat.mod_add_mod]
  have split : phase.val+(n+2)-1+((n+2)-i.val)=
      (phase.val+(n+2)-1-i.val)+(n+2) := by have bound := i.isLt;omega
  rw [split,Nat.add_mod_right]

/-- Literal reflected boundary fixed-position count. In even degree its
TWO-fixed and ZERO-fixed phases are the OPPOSITE of the owner phases. -/
theorem election_rmt_reflection_factors_ENTIRE_boundary_affine_phase_numeric_count (n : Nat) (phase : Fin (n+2)) :
    electionRMTAffineReflectionFixedPositionCount (n+2) (electionRMTBoundaryReflectionPhase n phase).val=
      if (n+2)%2=0 then if phase.val%2=0 then 0 else 2 else 1 := by
  have phaseBound := phase.isLt
  have phaseValue : (electionRMTBoundaryReflectionPhase n phase).val=
      if phase.val=0 then n+2-1 else phase.val-1 := by
    change (phase.val+(n+2)-1)%(n+2)=_
    by_cases zero : phase.val=0
    · rw [zero,ite_eq_left (show (0 : Nat)=0 from rfl),Nat.zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    · rw [ite_eq_right zero]
      have split : phase.val+(n+2)-1=(n+2)+(phase.val-1) := by omega
      rw [split,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
  unfold electionRMTAffineReflectionFixedPositionCount
  rw [phaseValue]
  by_cases even : (n+2)%2=0
  · rw [ite_eq_left even,ite_eq_left even]
    by_cases zero : phase.val=0
    · rw [ite_eq_left zero,zero]
      have odd : (n+2-1)%2≠0 := by omega
      rw [ite_eq_right odd]
      rfl
    · rw [ite_eq_right zero]
      by_cases phaseEven : phase.val%2=0
      · have odd : (phase.val-1)%2≠0 := by omega
        rw [ite_eq_right odd,ite_eq_left phaseEven]
      · have first : (phase.val-1)%2=0 := by omega
        rw [ite_eq_left first,ite_eq_right phaseEven]
  · rw [ite_eq_right even,ite_eq_right even]

/-- Genuine numeric affine fixed-position count, from BOTH proved maps. -/
theorem election_rmt_reflection_factors_ENTIRE_affine_FIXED_position_count {d : Nat} (phase : Fin d) :
    finiteCardinality ⟨permutationFixedPointListing (finListing d) (electionRMTAffineReflectionLabels phase)⟩=
      electionRMTAffineReflectionFixedPositionCount d phase.val := by
  let labels := electionRMTAffineReflectionFixedPositionNumericLabels phase
  exact (cardinality_bijection _ ⟨finListing _⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
    (by rw [cardinality_from_listing _ (finListing _)];exact List.length_finRange)

theorem election_rmt_reflection_factors_ENTIRE_affine_UNIT_cycle_inventory {d : Nat} (phase : Fin d) :
    PermutationOrbitInventory (finListing d) (electionRMTAffineReflectionLabels phase) 1=
      electionRMTAffineReflectionFixedPositionCount d phase.val :=
  (permutation_fixed_point_inventory (finListing d) (electionRMTAffineReflectionLabels phase)).symm.trans
    ((cardinality_from_listing _ (permutationFixedPointListing (finListing d) (electionRMTAffineReflectionLabels phase))).symm.trans
      (election_rmt_reflection_factors_ENTIRE_affine_FIXED_position_count phase))

/-- Original boundary reflection has the precise numeric number of UNIT
cycles: ONE in odd degree; ZERO/TWO in even degree according to original phase. -/
theorem election_rmt_reflection_factors_ENTIRE_original_BOUNDARY_reflection_UNIT_cycle_count (n : Nat)
    (phase : Fin (n+2)) :
    PermutationOrbitInventory (finListing (n+2)) (electionRMTBoundaryCompensatedIndexLabels n (phase,true)) 1=
      if (n+2)%2=0 then if phase.val%2=0 then 0 else 2 else 1 := by
  rw [election_rmt_reflection_factors_ENTIRE_actual_boundary_reflection_IS_affine,
    election_rmt_reflection_factors_ENTIRE_affine_UNIT_cycle_inventory,
    election_rmt_reflection_factors_ENTIRE_boundary_affine_phase_numeric_count]

/-- Original owner reflection has the precise numeric number of UNIT
cycles, with its distinct original closing edge gauge. -/
theorem election_rmt_reflection_factors_ENTIRE_original_OWNER_reflection_UNIT_cycle_count (n : Nat)
    (phase : Fin (n+2)) :
    PermutationOrbitInventory (finListing (n+2)) (electionRMTGammaOwnerCompensatedIndexLabels n (phase,true)) 1=
      electionRMTAffineReflectionFixedPositionCount (n+2) phase.val := by
  rw [election_rmt_reflection_factors_ENTIRE_actual_owner_reflection_IS_affine,
    election_rmt_reflection_factors_ENTIRE_affine_UNIT_cycle_inventory]

/-- ONLY the derived finite boundary/owner index reflections have periods
ONE/TWO here. No corresponding restriction is imposed on physical sigma. -/
theorem election_rmt_reflection_factors_ENTIRE_affine_ALL_orbit_periods_ONE_OR_TWO {d : Nat}
    (phase : Fin d) (orbit : PermutationOrbit (electionRMTAffineReflectionLabels phase)) :
    finiteOrbitPeriod (finListing d) (electionRMTAffineReflectionLabels phase) orbit=1 ∨
      finiteOrbitPeriod (finListing d) (electionRMTAffineReflectionLabels phase) orbit=2 := by
  let action := electionRMTAffineReflectionLabels phase
  let point := permutationOrbitRepresentative action orbit
  have exactReturn := finite_orbit_period_exact (finListing d) action orbit
  have returned : (action.power 2).forward point=point := action.left_inverse point
  have divides := exact_period_divides_any_return action point _ 2 exactReturn returned
  have bounded := Nat.le_of_dvd (by decide : 0<2) divides
  have positive := exactReturn.1
  change finiteOrbitPeriod (finListing d) action orbit=1 ∨ finiteOrbitPeriod (finListing d) action orbit=2
  omega


/-- Every actual reflected OWNER index orbit has period ONE or TWO,
while physical sigma remains arbitrary on every original private stock. -/
theorem election_rmt_reflection_factors_ENTIRE_original_OWNER_orbit_periods_ONE_OR_TWO (n : Nat)
    (phase : Fin (n+2)) (orbit : PermutationOrbit (electionRMTGammaOwnerCompensatedIndexLabels n (phase,true))) :
    finiteOrbitPeriod (finListing (n+2)) (electionRMTGammaOwnerCompensatedIndexLabels n (phase,true)) orbit=1 ∨
      finiteOrbitPeriod (finListing (n+2)) (electionRMTGammaOwnerCompensatedIndexLabels n (phase,true)) orbit=2 := by
  let action := electionRMTGammaOwnerCompensatedIndexLabels n (phase,true)
  let point := permutationOrbitRepresentative action orbit
  have exactReturn := finite_orbit_period_exact (finListing (n+2)) action orbit
  have returned : (action.power 2).forward point=point := by
    change ((electionRMTGammaOwnerCompensatedIndexLabels n (phase,true)).power 2).forward point=point
    rw [election_rmt_reflection_factors_ENTIRE_actual_owner_reflection_IS_affine]
    exact (electionRMTAffineReflectionLabels phase).left_inverse point
  have divides := exact_period_divides_any_return action point _ 2 exactReturn returned
  have bounded := Nat.le_of_dvd (by decide : 0<2) divides
  have positive := exactReturn.1
  change finiteOrbitPeriod (finListing (n+2)) action orbit=1 ∨ finiteOrbitPeriod (finListing (n+2)) action orbit=2
  omega

/-- Every actual reflected BOUNDARY index orbit has period ONE or TWO,
with its original p-ONE axis and complete physical pole/joint order. -/
theorem election_rmt_reflection_factors_ENTIRE_original_BOUNDARY_orbit_periods_ONE_OR_TWO (n : Nat)
    (phase : Fin (n+2)) (orbit : PermutationOrbit (electionRMTBoundaryCompensatedIndexLabels n (phase,true))) :
    finiteOrbitPeriod (finListing (n+2)) (electionRMTBoundaryCompensatedIndexLabels n (phase,true)) orbit=1 ∨
      finiteOrbitPeriod (finListing (n+2)) (electionRMTBoundaryCompensatedIndexLabels n (phase,true)) orbit=2 := by
  let action := electionRMTBoundaryCompensatedIndexLabels n (phase,true)
  let point := permutationOrbitRepresentative action orbit
  have exactReturn := finite_orbit_period_exact (finListing (n+2)) action orbit
  have returned : (action.power 2).forward point=point := by
    change ((electionRMTBoundaryCompensatedIndexLabels n (phase,true)).power 2).forward point=point
    rw [election_rmt_reflection_factors_ENTIRE_actual_boundary_reflection_IS_affine]
    exact (electionRMTAffineReflectionLabels (electionRMTBoundaryReflectionPhase n phase)).left_inverse point
  have divides := exact_period_divides_any_return action point _ 2 exactReturn returned
  have bounded := Nat.le_of_dvd (by decide : 0<2) divides
  have positive := exactReturn.1
  change finiteOrbitPeriod (finListing (n+2)) action orbit=1 ∨ finiteOrbitPeriod (finListing (n+2)) action orbit=2
  omega

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Injective physical covariance preserves the exact original period at
EVERY vertex; no shorter target cycle can occur. -/
theorem election_rmt_boundary_cycles_ENTIRE_injective_function_exact_period {U V : Type}
    (first : LabelIso U U) (second : LabelIso V V) (value : ElectionSPActualEquivariantFunction first second)
    (injective : ∀ a b,value.val a=value.val b→a=b) (v : U) (period : Nat)
    (exactReturn : ExactPermutationPeriod first v period) :
    ExactPermutationPeriod second (value.val v) period := by
  refine ⟨exactReturn.1,?_,?_⟩
  · exact (election_sp_owner_phases_ENTIRE_actual_function_power first second value period v).symm.trans
      (congrArg value.val exactReturn.2.1)
  · intro power positive before returned
    exact exactReturn.2.2 power positive before
      (injective _ _ ((election_sp_owner_phases_ENTIRE_actual_function_power first second value power v).trans returned))

/-- Literal orbit map at the actual original representative. -/
theorem election_rmt_boundary_cycles_ENTIRE_equivariant_orbit_map_at_representative {U V : Type}
    (first : LabelIso U U) (second : LabelIso V V) (value : ElectionSPActualEquivariantFunction first second)
    (orbit : PermutationOrbit first) :
    equivariantOrbitMap first second value.val value.property orbit=
      permutationOrbitOf second (value.val (permutationOrbitRepresentative first orbit)) :=
  (congrArg (equivariantOrbitMap first second value.val value.property)
    (permutation_orbit_representative_member first orbit)).symm

/-- EVERY actual cycle phase is recovered as the representative image. -/
theorem election_rmt_boundary_cycles_ENTIRE_phase_assemble_at_representative {U V : Type}
    (vertices : FiniteListing U) (first : LabelIso U U) (second : LabelIso V V)
    (phases : ElectionSPActualCycleFunctionPhases vertices first second) (orbit : PermutationOrbit first) :
    (electionSPActualCycleFunctionAssemble vertices first second phases).val (permutationOrbitRepresentative first orbit)=(phases orbit).val :=
  congrArg (fun data : ElectionSPActualCycleFunctionPhases vertices first second => (data orbit).val)
    ((electionSPActualCycleFunctionPhaseLabels vertices first second).right_inverse phases)

/-- Independent genuine phases for an injective boundary placement:
EVERY selected physical cycle has the exact source period, and different
source cycles occupy different actual physical target cycles. -/
def ElectionRMTInjectiveCyclePhaseCondition {U V : Type}
    (vertices : FiniteListing U) (first : LabelIso U U) (second : LabelIso V V)
    (phases : ElectionSPActualCycleFunctionPhases vertices first second) : Prop :=
  (∀ orbit,ExactPermutationPeriod second (phases orbit).val (finiteOrbitPeriod vertices first orbit)) ∧
    ∀ a b,permutationOrbitOf second (phases a).val=permutationOrbitOf second (phases b).val→a=b

/-- Exact original cycle periods and distinct physical target cycles make
ALL assembled physical phase coordinates injective, including fixed vertices. -/
theorem election_rmt_boundary_cycles_ENTIRE_independent_physical_phase_coordinates_injective {U V : Type}
    (vertices : FiniteListing U) (first : LabelIso U U) (second : LabelIso V V)
    (phases : ElectionSPActualCycleFunctionPhases vertices first second)
    (condition : ElectionRMTInjectiveCyclePhaseCondition vertices first second phases)
    (a b : CyclicAtlasVertex (finiteOrbitPeriod vertices first))
    (same : electionSPActualCycleFunctionPhaseValue vertices first second phases a=
      electionSPActualCycleFunctionPhaseValue vertices first second phases b) : a=b := by
  rcases a with ⟨a,i⟩
  rcases b with ⟨b,j⟩
  change (second.power i.val).forward (phases a).val=(second.power j.val).forward (phases b).val at same
  have sameOrbit : a=b := condition.2 a b
    ((permutation_orbit_eq_iff.mpr (label_power_in_orbit second i.val (phases a).val)).trans
      ((congrArg (permutationOrbitOf second) same).trans
        (permutation_orbit_eq_iff.mpr (label_power_in_orbit second j.val (phases b).val)).symm))
  cases sameOrbit
  exact congrArg (fun position => (⟨a,position⟩ : CyclicAtlasVertex (finiteOrbitPeriod vertices first)))
    (exact_period_positions_injective second (phases a).val _ (condition.1 a) i j same)

/-- BOTH necessary and sufficient independent exact-cycle phase conditions
for the ENTIRE original assembled equivariant function to be injective. -/
theorem election_rmt_boundary_cycles_ENTIRE_assembled_injective_IFF_exact_distinct_physical_cycles {U V : Type}
    (vertices : FiniteListing U) (first : LabelIso U U) (second : LabelIso V V)
    (phases : ElectionSPActualCycleFunctionPhases vertices first second) :
    (∀ a b,(electionSPActualCycleFunctionAssemble vertices first second phases).val a=
      (electionSPActualCycleFunctionAssemble vertices first second phases).val b→a=b) ↔
      ElectionRMTInjectiveCyclePhaseCondition vertices first second phases := by
  let value := electionSPActualCycleFunctionAssemble vertices first second phases
  constructor
  · intro injective
    constructor
    · intro orbit
      have exactReturn := election_rmt_boundary_cycles_ENTIRE_injective_function_exact_period first second value injective
        (permutationOrbitRepresentative first orbit) _ (finite_orbit_period_exact vertices first orbit)
      rw [election_rmt_boundary_cycles_ENTIRE_phase_assemble_at_representative] at exactReturn
      exact exactReturn
    · intro a b same
      apply equivariant_orbit_map_injective first second value.val (fun {_ _} same => injective _ _ same) value.property
      have left := election_rmt_boundary_cycles_ENTIRE_equivariant_orbit_map_at_representative first second value a
      have right := election_rmt_boundary_cycles_ENTIRE_equivariant_orbit_map_at_representative first second value b
      change equivariantOrbitMap first second value.val value.property a=permutationOrbitOf second
        ((electionSPActualCycleFunctionAssemble vertices first second phases).val (permutationOrbitRepresentative first a)) at left
      change equivariantOrbitMap first second value.val value.property b=permutationOrbitOf second
        ((electionSPActualCycleFunctionAssemble vertices first second phases).val (permutationOrbitRepresentative first b)) at right
      rw [election_rmt_boundary_cycles_ENTIRE_phase_assemble_at_representative] at left right
      exact left.trans (same.trans right.symm)
  · intro condition a b same
    apply label_iso_injective (finitePermutationCycleLabels vertices first)
    exact election_rmt_boundary_cycles_ENTIRE_independent_physical_phase_coordinates_injective vertices first second phases condition
      ((finitePermutationCycleLabels vertices first).forward a) ((finitePermutationCycleLabels vertices first).forward b) same

/-- BOTH original injective equivariant functions / independent exact
physical cycle phases maps. The protected full phase decoder is retained. -/
noncomputable def electionRMTInjectiveEquivariantCyclePhaseLabels {U V : Type}
    (vertices : FiniteListing U) (first : LabelIso U U) (second : LabelIso V V) :
    LabelIso {value : ElectionSPActualEquivariantFunction first second // ∀ a b,value.val a=value.val b→a=b}
      {phases : ElectionSPActualCycleFunctionPhases vertices first second // ElectionRMTInjectiveCyclePhaseCondition vertices first second phases} :=
  restrictedLabelIso (electionSPActualCycleFunctionPhaseLabels vertices first second)
    (fun value => ∀ a b,value.val a=value.val b→a=b)
    (ElectionRMTInjectiveCyclePhaseCondition vertices first second) (fun value => by
      have result := election_rmt_boundary_cycles_ENTIRE_assembled_injective_IFF_exact_distinct_physical_cycles
        vertices first second ((electionSPActualCycleFunctionPhaseLabels vertices first second).forward value)
      have original : electionSPActualCycleFunctionAssemble vertices first second
          ((electionSPActualCycleFunctionPhaseLabels vertices first second).forward value)=value :=
        (electionSPActualCycleFunctionPhaseLabels vertices first second).left_inverse value
      rw [original] at result
      exact result)


/-- EVERY physical vertex of an actual target cycle has its entire genuine
exact period. Representative choices never add a premise. -/
theorem election_rmt_boundary_cycles_ENTIRE_actual_cycle_vertex_exact_period {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (orbit : PermutationOrbit permutation)
    (v : OrbitVertexFiber permutation orbit) :
    ExactPermutationPeriod permutation v.val (finiteOrbitPeriod vertices permutation orbit) :=
  (exact_period_constant_on_orbit permutation (permutationOrbitRepresentative permutation orbit) v.val _
    (permutation_orbit_eq_iff.mp ((permutation_orbit_representative_member permutation orbit).trans v.property.symm))).mp
      (finite_orbit_period_exact vertices permutation orbit)

/-- Independent injective assignment of EVERY source boundary cycle to an
actual physical sigma cycle with the SAME exact period. -/
structure ElectionRMTPeriodPreservingCycleSelection {U V : Type}
    (inputs : FiniteListing U) (first : LabelIso U U) (targets : FiniteListing V) (second : LabelIso V V) where
  cycle : PermutationOrbit first→PermutationOrbit second
  injective : ∀ a b,cycle a=cycle b→a=b
  period : ∀ orbit,finiteOrbitPeriod targets second (cycle orbit)=finiteOrbitPeriod inputs first orbit

theorem election_rmt_boundary_cycles_ENTIRE_cycle_selection_ext {U V : Type}
    (inputs : FiniteListing U) (first : LabelIso U U) (targets : FiniteListing V) (second : LabelIso V V)
    (a b : ElectionRMTPeriodPreservingCycleSelection inputs first targets second) (same : a.cycle=b.cycle) : a=b := by
  cases a
  cases b
  cases same
  rfl

abbrev ElectionRMTSelectedCyclePhysicalPhases {U V : Type}
    (inputs : FiniteListing U) (first : LabelIso U U) (targets : FiniteListing V) (second : LabelIso V V) :=
  Sigma (fun selection : ElectionRMTPeriodPreservingCycleSelection inputs first targets second =>
    (orbit : PermutationOrbit first)→OrbitVertexFiber second (selection.cycle orbit))

/-- Selection/phase equality follows from the selected actual cycles and
EVERY actual physical phase vertex. This also checks dependent inverses. -/
theorem election_rmt_boundary_cycles_ENTIRE_selected_physical_phase_data_ext {U V : Type}
    (inputs : FiniteListing U) (first : LabelIso U U) (targets : FiniteListing V) (second : LabelIso V V)
    (a b : ElectionRMTSelectedCyclePhysicalPhases inputs first targets second)
    (cycles : a.fst.cycle=b.fst.cycle) (physical : ∀ orbit,(a.snd orbit).val=(b.snd orbit).val) : a=b := by
  rcases a with ⟨a,ap⟩
  rcases b with ⟨b,bp⟩
  have same : a=b := election_rmt_boundary_cycles_ENTIRE_cycle_selection_ext inputs first targets second a b cycles
  cases same
  exact congrArg (fun phases => (⟨a,phases⟩ : ElectionRMTSelectedCyclePhysicalPhases inputs first targets second))
    (funext (fun orbit => Subtype.ext (physical orbit)))

/-- BOTH independent exact/distinct physical phases / distinct actual
sigma-cycle selection plus EVERY physical phase vertex maps. Fixed physical
vertices are also selected injectively, including the TWO-fixed boundary case. -/
noncomputable def electionRMTInjectivePhasesSelectedPhysicalCycleLabels {U V : Type}
    (inputs : FiniteListing U) (first : LabelIso U U) (targets : FiniteListing V) (second : LabelIso V V) :
    LabelIso {phases : ElectionSPActualCycleFunctionPhases inputs first second //
      ElectionRMTInjectiveCyclePhaseCondition inputs first second phases}
      (ElectionRMTSelectedCyclePhysicalPhases inputs first targets second) where
  forward phases :=
    ⟨{cycle orbit := permutationOrbitOf second (phases.val orbit).val
      injective := phases.property.2
      period orbit := by
        have target := election_rmt_boundary_cycles_ENTIRE_actual_cycle_vertex_exact_period targets second
          (permutationOrbitOf second (phases.val orbit).val) ⟨(phases.val orbit).val,rfl⟩
        have original := phases.property.1 orbit
        exact Nat.dvd_antisymm
          (exact_period_divides_any_return second (phases.val orbit).val _ _ target original.2.1)
          (exact_period_divides_any_return second (phases.val orbit).val _ _ original target.2.1)},
      fun orbit => ⟨(phases.val orbit).val,rfl⟩⟩
  backward data := by
    have exactReturn (orbit : PermutationOrbit first) :
        ExactPermutationPeriod second (data.snd orbit).val (finiteOrbitPeriod inputs first orbit) := by
      have actual := election_rmt_boundary_cycles_ENTIRE_actual_cycle_vertex_exact_period targets second
        (data.fst.cycle orbit) (data.snd orbit)
      rw [data.fst.period orbit] at actual
      exact actual
    refine ⟨(fun orbit => ⟨(data.snd orbit).val,(exactReturn orbit).2.1⟩),?_,?_⟩
    · exact exactReturn
    · intro a b same
      exact data.fst.injective a b ((data.snd a).property.symm.trans (same.trans (data.snd b).property))
  left_inverse phases := Subtype.ext (funext (fun orbit => Subtype.ext rfl))
  right_inverse data :=
    election_rmt_boundary_cycles_ENTIRE_selected_physical_phase_data_ext inputs first targets second _ data
      (funext (fun orbit => (data.snd orbit).property)) (fun _ => rfl)

/-- BOTH entire original injective equivariant placements / independent
period-matched distinct physical cycles and ALL physical phase maps. -/
noncomputable def electionRMTInjectiveEquivariantSelectedCycleLabels {U V : Type}
    (inputs : FiniteListing U) (first : LabelIso U U) (targets : FiniteListing V) (second : LabelIso V V) :
    LabelIso {value : ElectionSPActualEquivariantFunction first second // ∀ a b,value.val a=value.val b→a=b}
      (ElectionRMTSelectedCyclePhysicalPhases inputs first targets second) :=
  (electionRMTInjectiveEquivariantCyclePhaseLabels inputs first second).trans
    (electionRMTInjectivePhasesSelectedPhysicalCycleLabels inputs first targets second)

/-- Reorder only covariance/injectivity proof fields; EVERY physical finite
tuple coordinate is identical in BOTH directions. -/
def electionRMTInjectiveCovariantTupleFunctionLabels {V : Type} (d : Nat) (first : LabelIso (Fin d) (Fin d))
    (second : LabelIso V V) :
    LabelIso {tuple : ElectionSPInjectivePhysicalTuple V d // ∀ i,tuple.val (first.forward i)=second.forward (tuple.val i)}
      {value : ElectionSPActualEquivariantFunction first second // ∀ a b,value.val a=value.val b→a=b} where
  forward tuple := ⟨⟨tuple.val.val,tuple.property⟩,tuple.val.property⟩
  backward value := ⟨⟨value.val.val,value.property⟩,value.val.property⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

end ReducibleFlow.Formal

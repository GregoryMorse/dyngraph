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
public import ElectionRMTCyclicOrientedGraphProductsPart02
import all ElectionRMTCyclicOrientedGraphProductsPart02

@[expose] public section

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Every actual primitive whole-network port is fixed-X Compose of the
true original P body, with no promotion and no child on the physical hole. -/
theorem election_RM_production_ENTIRE_ALL_TRUE_P_WHOLE_ports_ARE_original_BODY_COMPOSE_BOTH_WORDS
    (bound : Nat) (residual : ElectionOriginalElevenResidual) :
    ElectionAVNetworkWordDualSame ((electionAVNetworkGenuineDerived bound).primitive residual)
      (electionRationalCycleCompose bound (electionRMOriginalTruePrimitiveBodyDual bound residual).fst (electionBlockTreeActualRootedArticulationSource bound),
       electionRationalCycleCompose bound (electionRMOriginalTruePrimitiveBodyDual bound residual).snd (electionBlockTreeActualRootedArticulationSource bound)) := by
  have low (pointed : Bool) :
      ElectionAVNetworkWordSame (electionAVSourceDualColumn pointed ((electionAVNetworkGenuineDerived bound).primitive residual))
        (electionRationalCycleCompose bound (if pointed then electionRMOriginalBarePPrivateHoleSource residual bound else electionRMOriginalBarePSource residual bound)
          (electionBlockTreeActualRootedArticulationSource bound)) := by
    intro observe
    rw [election_RM_production_ENTIRE_actual_snapshot_TRUE_P_WHOLE_ports_literal_original_AST]
    cases residual
    case rap=>
      cases pointed with
      | false=>
        change electionRationalCycleObservation (electionAVSourceOriginalPACycleDualCell bound).fst observe=
          electionRationalCycleObservation (electionRationalCycleCompose bound (electionNetworkOriginalPABareSourceIndex false bound) (electionBlockTreeActualRootedArticulationSource bound)) observe
        exact (election_AV_dual_source_ENTIRE_literal_P_RAP_BOTH_columns_IS_original_ROOTED_GRADED_DUAL_observation false bound observe).trans
          (election_network_PA_compose_ENTIRE_BOTH_actual_LITERAL_ROOTED_GRADED_DUAL_substitution_observation false bound observe).symm
      | true=>
        change electionRationalCycleObservation (electionAVSourceOriginalPACycleDualCell bound).snd observe=
          electionRationalCycleObservation (electionRationalCycleCompose bound (electionNetworkOriginalPABareSourceIndex true bound) (electionBlockTreeActualRootedArticulationSource bound)) observe
        exact (election_AV_dual_source_ENTIRE_literal_P_RAP_BOTH_columns_IS_original_ROOTED_GRADED_DUAL_observation true bound observe).trans
          (election_network_PA_compose_ENTIRE_BOTH_actual_LITERAL_ROOTED_GRADED_DUAL_substitution_observation true bound observe).symm
    case rbp=>
      cases pointed with
      | false=>
        change electionRationalCycleObservation (electionAVSourceOriginalPBCycleDualCell bound).fst observe=
          electionRationalCycleObservation (electionRationalCycleCompose bound (electionOriginalPBBareSourceIndex false bound) (electionBlockTreeActualRootedArticulationSource bound)) observe
        have mirror:=election_network_PB_caller_ENTIRE_literal_P_RBP_BOTH_sparse_columns_EQUAL_P_RAP_ALL_observations false bound observe
        have bare:=election_BC_mirror_ENTIRE_BOTH_literal_original_P_B_SOURCE_columns_EQUAL_P_A_ALL_observations false bound
          (fun word=>electionRationalCycleObservation (electionRationalCyclePrefixProduct bound (electionBlockTreeActualRootedArticulationSource bound) word) observe)
        have pa:=(election_AV_dual_source_ENTIRE_literal_P_RAP_BOTH_columns_IS_original_ROOTED_GRADED_DUAL_observation false bound observe).trans
          (election_network_PA_compose_ENTIRE_BOTH_actual_LITERAL_ROOTED_GRADED_DUAL_substitution_observation false bound observe).symm
        rw [←election_rational_cycle_ENTIRE_compose_observation,←election_rational_cycle_ENTIRE_compose_observation] at bare
        exact mirror.trans (pa.trans bare.symm)
      | true=>
        change electionRationalCycleObservation (electionAVSourceOriginalPBCycleDualCell bound).snd observe=
          electionRationalCycleObservation (electionRationalCycleCompose bound (electionOriginalPBBareSourceIndex true bound) (electionBlockTreeActualRootedArticulationSource bound)) observe
        have mirror:=election_network_PB_caller_ENTIRE_literal_P_RBP_BOTH_sparse_columns_EQUAL_P_RAP_ALL_observations true bound observe
        have bare:=election_BC_mirror_ENTIRE_BOTH_literal_original_P_B_SOURCE_columns_EQUAL_P_A_ALL_observations true bound
          (fun word=>electionRationalCycleObservation (electionRationalCyclePrefixProduct bound (electionBlockTreeActualRootedArticulationSource bound) word) observe)
        have pa:=(election_AV_dual_source_ENTIRE_literal_P_RAP_BOTH_columns_IS_original_ROOTED_GRADED_DUAL_observation true bound observe).trans
          (election_network_PA_compose_ENTIRE_BOTH_actual_LITERAL_ROOTED_GRADED_DUAL_substitution_observation true bound observe).symm
        rw [←election_rational_cycle_ENTIRE_compose_observation,←election_rational_cycle_ENTIRE_compose_observation] at bare
        exact mirror.trans (pa.trans bare.symm)
    case c=>
      cases pointed with
      | false=>
        change electionRationalCycleObservation (electionAVSourceOriginalCDECycleDualCell ⟨10,by simp⟩ bound).fst observe=
          electionRationalCycleObservation (electionRationalCycleCompose bound (electionNetworkOriginalCDEBareSourceIndex ⟨10,by simp⟩ false bound) (electionBlockTreeActualRootedArticulationSource bound)) observe
        exact (election_network_CDE_rooted_ENTIRE_BOTH_literal_SOURCE_AST_substitution_observation ⟨10,by simp⟩ false bound observe).symm
      | true=>
        change electionRationalCycleObservation (electionAVSourceOriginalCDECycleDualCell ⟨10,by simp⟩ bound).snd observe=
          electionRationalCycleObservation (electionRationalCycleCompose bound (electionNetworkOriginalCDEBareSourceIndex ⟨10,by simp⟩ true bound) (electionBlockTreeActualRootedArticulationSource bound)) observe
        exact (election_network_CDE_rooted_ENTIRE_BOTH_literal_SOURCE_AST_substitution_observation ⟨10,by simp⟩ true bound observe).symm
    case d=>
      cases pointed with
      | false=>
        change electionRationalCycleObservation (electionAVSourceOriginalCDECycleDualCell ⟨12,by simp⟩ bound).fst observe=
          electionRationalCycleObservation (electionRationalCycleCompose bound (electionNetworkOriginalCDEBareSourceIndex ⟨12,by simp⟩ false bound) (electionBlockTreeActualRootedArticulationSource bound)) observe
        exact (election_network_CDE_rooted_ENTIRE_BOTH_literal_SOURCE_AST_substitution_observation ⟨12,by simp⟩ false bound observe).symm
      | true=>
        change electionRationalCycleObservation (electionAVSourceOriginalCDECycleDualCell ⟨12,by simp⟩ bound).snd observe=
          electionRationalCycleObservation (electionRationalCycleCompose bound (electionNetworkOriginalCDEBareSourceIndex ⟨12,by simp⟩ true bound) (electionBlockTreeActualRootedArticulationSource bound)) observe
        exact (election_network_CDE_rooted_ENTIRE_BOTH_literal_SOURCE_AST_substitution_observation ⟨12,by simp⟩ true bound observe).symm
    case e=>
      cases pointed with
      | false=>
        change electionRationalCycleObservation (electionAVSourceOriginalCDECycleDualCell ⟨14,by simp⟩ bound).fst observe=
          electionRationalCycleObservation (electionRationalCycleCompose bound (electionNetworkOriginalCDEBareSourceIndex ⟨14,by simp⟩ false bound) (electionBlockTreeActualRootedArticulationSource bound)) observe
        exact (election_network_CDE_rooted_ENTIRE_BOTH_literal_SOURCE_AST_substitution_observation ⟨14,by simp⟩ false bound observe).symm
      | true=>
        change electionRationalCycleObservation (electionAVSourceOriginalCDECycleDualCell ⟨14,by simp⟩ bound).snd observe=
          electionRationalCycleObservation (electionRationalCycleCompose bound (electionNetworkOriginalCDEBareSourceIndex ⟨14,by simp⟩ true bound) (electionBlockTreeActualRootedArticulationSource bound)) observe
        exact (election_network_CDE_rooted_ENTIRE_BOTH_literal_SOURCE_AST_substitution_observation ⟨14,by simp⟩ true bound observe).symm
    all_goals cases pointed <;> rfl
  constructor
  · intro observe
    exact (low false observe).trans (by
      rw [election_rational_cycle_ENTIRE_compose_observation,election_rational_cycle_ENTIRE_compose_observation]
      exact election_RM_production_ENTIRE_TRUE_P_BODY_N_plus_ONE_projection_ALL_WORDS bound residual _)
  · exact low true

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Compose equalities pass through the actual Adams-then-p1 producer
at every level, retaining the two independent source columns. -/
theorem election_RM_production_ENTIRE_original_WHOLE_ports_project_to_BOTH_BODY_level_models
    (bound level : Nat) (actual raw : ElectionAVSourceCycleDual)
    (same : ElectionAVNetworkWordDualSame actual
      (electionRationalCycleCompose bound raw.fst (electionBlockTreeActualRootedArticulationSource bound),
       electionRationalCycleCompose bound raw.snd (electionBlockTreeActualRootedArticulationSource bound))) :
    ElectionRMTRingRootedLevelDualModels bound level (electionAVNetworkPoneAdamsDual bound level actual) raw := by
  constructor
  · intro observe
    change electionRationalCycleObservation (electionRMTLiteralFirstInputZero (electionRationalCycleAdams bound actual.fst level)) observe=_
    simp only [electionRMTRingGenuineRootedLevelSource,election_rmt_sparse_ENTIRE_literal_FIRST_input_ZERO_observation,
      election_rational_cycle_ENTIRE_Adams_observation]
    exact same.1 _
  · intro observe
    change electionRationalCycleObservation (electionRMTLiteralFirstInputZero (electionRationalCycleAdams bound actual.snd level)) observe=_
    simp only [electionRMTRingGenuineRootedLevelSource,election_rmt_sparse_ENTIRE_literal_FIRST_input_ZERO_observation,
      election_rational_cycle_ENTIRE_Adams_observation]
    exact same.2 _

/-- Every original S and TRUE primitive P field at an actual source
read has its genuine body-to-whole level model in both columns. -/
theorem election_RM_production_ENTIRE_actual_original_SP_level_inputs_BOTH_BODY_models
    (bound level : Nat) (fields : ElectionAVNetworkInnerRunResult ElectionAVSourceCycleDual)
    (graph : ElectionAVNetworkOriginalProjectedLevelModels bound level fields) :
    (∀ q,ElectionRMTRingRootedLevelDualModels bound level (fields.series q) (electionRMOriginalSeriesBodyDual bound q)) ∧
    (∀ q,ElectionRMTRingRootedLevelDualModels bound level (fields.primitive q) (electionRMOriginalTruePrimitiveBodyDual bound q)) := by
  constructor
  · intro q
    have ports:=election_RM_production_ENTIRE_original_WHOLE_ports_project_to_BOTH_BODY_level_models bound level _ _
      (election_RM_production_ENTIRE_ALL_S_WHOLE_ports_ARE_original_BODY_COMPOSE_BOTH_WORDS bound q)
    exact ⟨fun observe=>((graph.1 q).1 observe).trans (ports.1 observe),
      fun observe=>((graph.1 q).2 observe).trans (ports.2 observe)⟩
  · intro q
    have ports:=election_RM_production_ENTIRE_original_WHOLE_ports_project_to_BOTH_BODY_level_models bound level _ _
      (election_RM_production_ENTIRE_ALL_TRUE_P_WHOLE_ports_ARE_original_BODY_COMPOSE_BOTH_WORDS bound q)
    exact ⟨fun observe=>((graph.2.1 q).1 observe).trans (ports.1 observe),
      fun observe=>((graph.2.1 q).2 observe).trans (ports.2 observe)⟩

/-- A successful COMPLETE source caller has the literal incidence
output of its actual X and NETWORK reads; all other reached loops ran. -/
theorem election_RM_production_ENTIRE_successful_COMPLETE_SOURCE_level_actual_incidence
    (bound level : Nat) (stock : List (Option ElectionRationalCycleTable))
    (store : ElectionAVNetworkLevelStore ElectionAVSourceCycleDual)
    (x : ElectionRationalCycleTable) (fields : ElectionAVNetworkInnerRunResult ElectionAVSourceCycleDual)
    (readX : (stock[level]?).join=some x) (readFields : store level=some fields)
    (result : ElectionAVBlockTermValues ElectionAVSourceCycleDual)
    (done : electionAVSourceBlockLevel bound level stock store=some result) :
    result.incidence=(electionAVBlockLiteralTerms (electionAVNetworkCycleDualOps bound)
      (x,electionRationalCycleOne) ([],[]) ([],[]) ([],[]) ([],[]) fields.series fields.primitive ([],[])).incidence := by
  simp only [electionAVSourceBlockLevel,readX,readFields,Bind.bind,Option.bind] at done
  cases c : electionAVSourceBlockExponentRun bound .cc level store (bound/level) with
  | none=>simp only [c] at done;cases done
  | some hc=>
    simp only [c] at done
    cases d : electionAVSourceBlockExponentRun bound .dd level store (bound/level) with
    | none=>simp only [d] at done;cases done
    | some hd=>
      simp only [d] at done
      cases p : electionAVSourceBlockExponentRun bound .pair level store (bound/(2*level)) with
      | none=>simp only [p] at done;cases done
      | some hp=>
        simp only [p] at done
        cases two : electionAVSourceBlockTwoLevel bound level stock store with
        | none=>simp only [two] at done;cases done
        | some packet=>
          simp only [two] at done
          cases ring : electionAVSourceBlockRingOuterRun bound level (x,electionRationalCycleOne) fields.promoted stock store (bound/level) ([],[]) with
          | none=>simp only [ring] at done;cases done
          | some value=>
            simp only [ring,Pure.pure] at done
            have equation:=congrArg (fun output : ElectionAVBlockTermValues ElectionAVSourceCycleDual=>output.incidence) (Option.some.inj done).symm
            exact equation

/-- BOTH actual complete source incidence columns equal the original
BRM whole-source specification after fixed-X Compose, Adams and p1 mask. -/
theorem election_RM_production_ENTIRE_actual_COMPLETE_SOURCE_level_BOTH_columns_ARE_original_WHOLE_BRM_graph_sources
    (bound level : Nat) (positive : 0<level) (within : level≤bound)
    (source : ElectionAVNetworkLevelStore ElectionAVSourceCycleDual)
    (domain : ElectionAVNetworkLevelStoreDomain bound 0 source)
    (graph : ElectionAVNetworkOriginalProjectedStoreModels bound source)
    (result : ElectionAVBlockTermValues ElectionAVSourceCycleDual)
    (done : electionAVSourceBlockLevel bound level (electionAVSignedXSourceStock bound) source=some result) :
    ElectionAVNetworkWordDualSame result.incidence
      (electionRMOriginalBRMLevelSource false bound level,electionRMOriginalBRMLevelSource true bound level) := by
  obtain ⟨fields,present⟩:=(domain level).mpr ⟨positive,within⟩
  have readX : ((electionAVSignedXSourceStock bound)[level]?).join=some (electionAVSignedXOriginalSource bound level) := by
    rw [(election_AV_mixed_outer_ENTIRE_original_signed_source_stock_exact_all_fields bound).2.2 level positive within];rfl
  have extracted:=election_RM_production_ENTIRE_successful_COMPLETE_SOURCE_level_actual_incidence bound level _ source _ fields readX present result done
  have inputs:=election_RM_production_ENTIRE_actual_original_SP_level_inputs_BOTH_BODY_models bound level fields (graph level fields present).2.2
  have ops:=election_ring_production_POINTED_ENTIRE_actual_BOTH_DUAL_ops_preserve_genuine_LEVEL_SOURCE bound level positive
  have xd:=election_ring_production_POINTED_ENTIRE_actual_XD_BOTH_columns_ARE_genuine_ROOTED_LEVEL_SOURCE bound level positive
  have square:=ops.mul _ _ _ _ xd xd
  have sp:=election_AV_block_ENTIRE_actual_TWELVE_SP_products_ALL_WORD_dual_models ops fields.series fields.primitive
    (electionRMOriginalSeriesBodyDual bound) (electionRMOriginalTruePrimitiveBodyDual bound) inputs.1 inputs.2
  have output:=ops.scale _ _ (ops.mul _ _ _ _ square sp) (mkRat 1 2)
  have actual : ElectionRMTRingRootedLevelDualModels bound level
      (electionAVBlockLiteralTerms (electionAVNetworkCycleDualOps bound)
        (electionAVSignedXOriginalSource bound level,electionRationalCycleOne) ([],[]) ([],[]) ([],[]) ([],[]) fields.series fields.primitive ([],[])).incidence
      (electionRMOriginalBareBRMBodyDual bound) := output
  dsimp only [ElectionAVNetworkWordDualSame,electionRMOriginalBRMLevelSource,electionAVSourceDualColumn]
  change ElectionRMTRingRootedLevelDualModels bound level result.incidence (electionRMOriginalBareBRMBodyDual bound)
  rw [extracted]
  exact actual

/-- The real signed-X constructor and actual NETWORK producer, followed
by the COMPLETE mixed/SYM block caller, give BOTH original BRM graph
source specifications at ALL legal levels and EVERY WORD. -/
theorem election_RM_production_ENTIRE_original_signed_CONSTRUCTOR_NETWORK_actual_NATIVE_BLOCK_BOTH_BRM_original_GRAPH_sources_ALL_levels_WORDS
    (bound : Nat) (positive : 0<bound) (level : Nat) (levelPositive : 0<level) (within : level≤bound) :
    ∃ stock native source result,
      electionAVSignedXStock bound (electionAVSignedXGenuineRootedInput bound)=some stock ∧
      electionAVMixedNetworkOverrideLevels (electionAVMixedSymZeroArray bound) stock=some (stock,native) ∧
      electionAVNetworkCycleWordOverrideLevels bound (electionAVSignedXSourceStock bound)=some (electionAVSignedXSourceStock bound,source) ∧
      electionAVMixedBlockLevel bound level (electionAVMixedSymZeroArray bound) stock native=some result ∧
      ElectionAVMixedArrayModels bound result.incidence.fst (electionRMOriginalBRMLevelSource false bound level) ∧
      ElectionAVMixedArrayModels bound result.incidence.snd (electionRMOriginalBRMLevelSource true bound level) := by
  obtain ⟨stock,native,source,constructed,nDone,sDone,models,support,nDomain,sDomain,_,_,_,_,graph⟩:=
    election_AV_word_identification_ENTIRE_original_signed_X_TO_WHOLE_actual_NETWORK_original_GRAPH_sources_AND_STABILIZATION bound positive
  obtain ⟨actual,actualDone,actualModels⟩:=election_AV_signed_X_ENTIRE_actual_constructor_on_original_rooted_input_DERIVES_complete_SOURCE_stock bound positive
  have stockEq : stock=actual:=Option.some.inj (constructed.symm.trans actualDone)
  have stockModels:=election_AV_mixed_outer_ENTIRE_actual_signed_X_constructor_stock_models_DERIVE_complete_outer_inputs bound stock (stockEq.symm ▸actualModels)
  obtain ⟨result,expected,done,sDoneLevel,output⟩:=
    election_AV_block_ENTIRE_complete_actual_LEVEL_caller_L_R_M_RM_TOTAL_succeeds_ALL_WORDS bound level levelPositive within
      (electionAVMixedSymZeroArray bound) List.length_replicate stock (electionAVSignedXSourceStock bound) stockModels native source models nDomain support
  have counted:=election_RM_production_ENTIRE_actual_COMPLETE_SOURCE_level_BOTH_columns_ARE_original_WHOLE_BRM_graph_sources bound level levelPositive within source sDomain graph expected sDoneLevel
  dsimp only [ElectionAVNetworkWordDualSame] at counted
  have incidence:=output.2.2.2.1
  have ordinary : ElectionAVMixedArrayModels bound result.incidence.fst (electionRMOriginalBRMLevelSource false bound level) :=
    by
      apply election_AV_word_identification_ENTIRE_native_array_models_transport_ALL_original_WORD_observations bound result.incidence.fst expected.incidence.fst
        (electionRMOriginalBRMLevelSource false bound level) incidence.1.1
      exact counted.1
  have pointed : ElectionAVMixedArrayModels bound result.incidence.snd (electionRMOriginalBRMLevelSource true bound level) :=
    by
      apply election_AV_word_identification_ENTIRE_native_array_models_transport_ALL_original_WORD_observations bound result.incidence.snd expected.incidence.snd
        (electionRMOriginalBRMLevelSource true bound level) incidence.1.2
      exact counted.2
  exact ⟨stock,native,source,result,constructed,nDone,sDone,done,ordinary,pointed⟩

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- ALL actual mixed-array degree reads, including default reads past
the stored width, retain every source word coefficient exactly. -/
theorem election_RM_production_ENTIRE_native_WORD_getter_ALL_degrees_including_actual_default_ZERO
    (bound : Nat) (values : ElectionAVMixedArray) (source : ElectionRationalCycleTable)
    (model : ElectionAVMixedArrayModels bound values source) (unique : electionRationalCycleUnique source)
    (degree : Nat) (word : List Nat) :
    electionRationalCycleGet (electionAVRingTerms (electionAVMixedRead values degree)) word=
      if degree≤bound ∧ word.sum=degree then electionRationalCycleGet source word else 0 := by
  by_cases inside : degree≤bound
  · rw [election_AV_mixed_array_ENTIRE_source_model_native_WORD_getter bound values source model unique degree inside word]
    simp only [inside,true_and]
  · have absent : values[degree]?=none:=List.getElem?_eq_none_iff.mpr (by rw [model.1];omega)
    have read : electionAVMixedRead values degree=Sum.inr 0 := by
      unfold electionAVMixedRead List.getD
      rw [absent];rfl
    rw [read,ite_eq_right (show ¬(degree≤bound ∧ word.sum=degree) from fun hit=>inside hit.1)]
    rfl

/-- Real constructor, real NETWORK and COMPLETE mixed/SYM block call:
every coefficient of BOTH incidence columns is the FULL original WHOLE
graph count on its exact quotient inventory, or a genuine default zero. -/
theorem election_RM_production_ENTIRE_original_signed_NETWORK_COMPLETE_NATIVE_BRM_BOTH_columns_ALL_degrees_profile_getters_FULL_original_GRAPH_counts
    (bound : Nat) (positive : 0<bound) (level : Nat) (levelPositive : 0<level) (within : level≤bound) :
    ∃ stock native source result,
      electionAVSignedXStock bound (electionAVSignedXGenuineRootedInput bound)=some stock ∧
      electionAVMixedNetworkOverrideLevels (electionAVMixedSymZeroArray bound) stock=some (stock,native) ∧
      electionAVNetworkCycleWordOverrideLevels bound (electionAVSignedXSourceStock bound)=some (electionAVSignedXSourceStock bound,source) ∧
      electionAVMixedBlockLevel bound level (electionAVMixedSymZeroArray bound) stock native=some result ∧
      ∀ pointed degree profile,
        electionRationalCycleGet (electionAVRingTerms (electionAVMixedRead (electionAVSourceDualColumn pointed result.incidence) degree))
          (unrestrictedCycleProfileWord profile)=
          if degree≤bound ∧ numericCycleProfileWeight profile=degree then
            if 1∈unrestrictedCycleProfileWord profile then 0 else
              if numericCycleProfileWeight profile≤bound ∧ NumericCycleProfileDivisible profile level then
                mkRat (electionRMOriginalWholeBRMNumericSourceCount pointed (numericCycleProfileQuotient profile level levelPositive) : Int)
                  (numericCycleCentralizerFactor (numericCycleProfileQuotient profile level levelPositive)) else 0
          else 0 := by
  obtain ⟨stock,native,source,result,constructed,nDone,sDone,done,ordinary,hole⟩:=
    election_RM_production_ENTIRE_original_signed_CONSTRUCTOR_NETWORK_actual_NATIVE_BLOCK_BOTH_BRM_original_GRAPH_sources_ALL_levels_WORDS bound positive level levelPositive within
  have selected (pointed : Bool) : ElectionAVMixedArrayModels bound (electionAVSourceDualColumn pointed result.incidence) (electionRMOriginalBRMLevelSource pointed bound level) := by
    cases pointed with
    | false=>exact ordinary
    | true=>exact hole
  refine ⟨stock,native,source,result,constructed,nDone,sDone,done,?_⟩
  intro pointed degree profile
  rw [election_RM_production_ENTIRE_native_WORD_getter_ALL_degrees_including_actual_default_ZERO bound _ _ (selected pointed)
    (election_RM_level_ENTIRE_actual_literal_BRM_BOTH_output_dictionaries_unique_bounded pointed bound level levelPositive).1 degree _,unrestricted_profile_word_weight,
    election_RM_level_ENTIRE_actual_literal_BRM_BOTH_columns_ALL_positive_Adams_THEN_p1_getters_ARE_FULL_original_GRAPH_counts pointed bound level levelPositive profile]

/-- At the physical degree, the actual native BRM column getter equals
the proved original level source even when that degree exceeds N. -/
theorem election_RM_production_ENTIRE_actual_native_BRM_physical_WORD_getter_EQUALS_original_SOURCE_WITH_overflow
    (pointed : Bool) (bound level : Nat) (positive : 0<level) (values : ElectionAVMixedArray)
    (model : ElectionAVMixedArrayModels bound values (electionRMOriginalBRMLevelSource pointed bound level))
    (profile : NumericCycleProfile) :
    electionRationalCycleGet (electionAVRingTerms (electionAVMixedRead values (numericCycleProfileWeight profile)))
      (unrestrictedCycleProfileWord profile)=
      electionRationalCycleGet (electionRMOriginalBRMLevelSource pointed bound level) (unrestrictedCycleProfileWord profile) := by
  rw [election_RM_production_ENTIRE_native_WORD_getter_ALL_degrees_including_actual_default_ZERO bound _ _ model
    (election_RM_level_ENTIRE_actual_literal_BRM_BOTH_output_dictionaries_unique_bounded pointed bound level positive).1,
    unrestricted_profile_word_weight]
  by_cases fits : numericCycleProfileWeight profile≤bound
  · rw [ite_eq_left ⟨fits,rfl⟩]
  · rw [ite_eq_right (fun hit=>fits hit.1),
      election_RM_level_ENTIRE_actual_literal_BRM_BOTH_columns_ALL_positive_Adams_THEN_p1_getters_ARE_FULL_original_GRAPH_counts pointed bound level positive profile]
    by_cases unit : 1∈unrestrictedCycleProfileWord profile
    · rw [ite_eq_left unit]
    · rw [ite_eq_right unit,ite_eq_right (fun hit=>fits hit.1)]

/-- ONE final native integer extraction on the COMPLETE real block
production counts BOTH independent original physical WHOLE graph/RM
stocks, retaining the actual p1 mask and every order/cutoff/default. -/
theorem election_RM_production_ENTIRE_original_signed_NETWORK_COMPLETE_NATIVE_BRM_BOTH_columns_final_INTEGER_FULL_original_PHYSICAL_GRAPH_counts_EVERY_positive_N
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (bound : Nat) (positive : 0<bound) :
    ∃ stock native source result,
      electionAVSignedXStock bound (electionAVSignedXGenuineRootedInput bound)=some stock ∧
      electionAVMixedNetworkOverrideLevels (electionAVMixedSymZeroArray bound) stock=some (stock,native) ∧
      electionAVNetworkCycleWordOverrideLevels bound (electionAVSignedXSourceStock bound)=some (electionAVSignedXSourceStock bound,source) ∧
      electionAVMixedBlockLevel bound 1 (electionAVMixedSymZeroArray bound) stock native=some result ∧
      ∀ pointed,
        (electionRationalCycleGet (electionAVRingTerms (electionAVMixedRead (electionAVSourceDualColumn pointed result.incidence) vertices.elements.length))
          (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))*
          (electionSourceCycleCentralizer (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)) : Rat)).floor.toNat=
          if 1∈unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation) then 0 else
            if vertices.elements.length≤bound then
              (if pointed then finiteCardinality ⟨electionRMTRootedOriginalProtectedGraphRMListing unitListing vertices permutation⟩
               else finiteCardinality ⟨electionRMTRootedOriginalFixedMarkedGraphRMListing vertices permutation⟩) else 0 := by
  obtain ⟨stock,native,source,result,constructed,nDone,sDone,done,ordinary,hole⟩:=
    election_RM_production_ENTIRE_original_signed_CONSTRUCTOR_NETWORK_actual_NATIVE_BLOCK_BOTH_BRM_original_GRAPH_sources_ALL_levels_WORDS bound positive 1 (by omega) (by omega)
  have selected (pointed : Bool) : ElectionAVMixedArrayModels bound (electionAVSourceDualColumn pointed result.incidence) (electionRMOriginalBRMLevelSource pointed bound 1) := by
    cases pointed with
    | false=>exact ordinary
    | true=>exact hole
  refine ⟨stock,native,source,result,constructed,nDone,sDone,done,?_⟩
  intro pointed
  have getter:=election_RM_production_ENTIRE_actual_native_BRM_physical_WORD_getter_EQUALS_original_SOURCE_WITH_overflow pointed bound 1 (by omega) _ (selected pointed)
    (actualPermutationNumericProfile vertices permutation)
  rw [actual_permutation_numeric_profile_weight] at getter
  rw [getter,election_source_cycle_centralizer_ENTIRE_numeric_profile]
  exact election_RM_level_ENTIRE_actual_literal_BRM_BOTH_columns_level_ONE_native_INTEGER_FULL_original_PHYSICAL_GRAPH_counts_EVERY_N pointed vertices permutation bound

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Every retained output of the actual descending source loop comes
from its genuine complete level call on the same original NETWORK store. -/
theorem election_RM_production_ENTIRE_actual_descending_SOURCE_retained_outputs_HAVE_same_COMPLETE_level_call
    (bound : Nat) (stock : List (Option ElectionRationalCycleTable))
    (network : ElectionAVNetworkLevelStore ElectionAVSourceCycleDual) (steps : Nat)
    (out : ElectionAVBlockOutputStore ElectionAVSourceCycleDual)
    (done : electionAVSourceBlockLevelsRun bound stock network steps=some out) :
    ∀ level result,out level=some result→electionAVSourceBlockLevel bound level stock network=some result := by
  induction steps generalizing out with
  | zero=>
    have empty : (fun _=>none : ElectionAVBlockOutputStore ElectionAVSourceCycleDual)=out:=Option.some.inj done
    intro level result present
    rw [←empty] at present
    cases present
  | succ steps ih=>
    simp only [electionAVSourceBlockLevelsRun,Bind.bind,Option.bind] at done
    cases prior : electionAVSourceBlockLevelsRun bound stock network steps with
    | none=>simp only [prior] at done;cases done
    | some previous=>
      simp only [prior] at done
      cases current : electionAVSourceBlockLevel bound (bound-steps) stock network with
      | none=>simp only [current] at done;cases done
      | some value=>
        simp only [current,Pure.pure] at done
        have output : electionAVBlockOutputPut previous (bound-steps) value=out:=Option.some.inj done
        intro level result present
        rw [←output,electionAVBlockOutputPut] at present
        by_cases same : level=bound-steps
        · rw [ite_eq_left same] at present
          cases Option.some.inj present
          exact same.symm ▸current
        · rw [ite_eq_right same] at present
          exact ih previous prior level result present

/-- ENTIRE actual constructor, NETWORK and descending block override
produce the exact original one-to-N store. Every retained incidence output
has BOTH full original graph/RM sources at ALL WORDS; no read/grammar or
original count premise is supplied to the real whole producer. -/
theorem election_RM_production_ENTIRE_original_signed_CONSTRUCTOR_NETWORK_WHOLE_NATIVE_BLOCK_override_ALL_levels_BOTH_original_GRAPH_BRM_sources_exact_domain
    (bound : Nat) (positive : 0<bound) :
    ∃ stock native source out expected,
      electionAVSignedXStock bound (electionAVSignedXGenuineRootedInput bound)=some stock ∧
      electionAVMixedNetworkOverrideLevels (electionAVMixedSymZeroArray bound) stock=some (stock,native) ∧
      electionAVNetworkCycleWordOverrideLevels bound (electionAVSignedXSourceStock bound)=some (electionAVSignedXSourceStock bound,source) ∧
      electionAVMixedBlockOverrideLevels (electionAVMixedSymZeroArray bound) stock=some out ∧
      electionAVSourceBlockOverrideLevels bound (electionAVSignedXSourceStock bound)=some expected ∧
      ElectionAVBlockOutputDomain bound 0 out ∧ ElectionAVBlockOutputDomain bound 0 expected ∧
      ∀ level result,out level=some result→
        ElectionAVMixedArrayModels bound result.incidence.fst (electionRMOriginalBRMLevelSource false bound level) ∧
        ElectionAVMixedArrayModels bound result.incidence.snd (electionRMOriginalBRMLevelSource true bound level) := by
  obtain ⟨stock,native,source,constructed,nDone,sDone,models,support,nDomain,sDomain,_,_,_,_,graph⟩:=
    election_AV_word_identification_ENTIRE_original_signed_X_TO_WHOLE_actual_NETWORK_original_GRAPH_sources_AND_STABILIZATION bound positive
  obtain ⟨actual,actualDone,actualModels⟩:=election_AV_signed_X_ENTIRE_actual_constructor_on_original_rooted_input_DERIVES_complete_SOURCE_stock bound positive
  have stockEq : stock=actual:=Option.some.inj (constructed.symm.trans actualDone)
  have stockModels:=election_AV_mixed_outer_ENTIRE_actual_signed_X_constructor_stock_models_DERIVE_complete_outer_inputs bound stock (stockEq.symm ▸actualModels)
  have width : (electionAVMixedSymZeroArray bound).length=bound+1:=List.length_replicate
  obtain ⟨out,expected,nRun,sRun,output,nOut,sOut⟩:=
    election_AV_block_ENTIRE_actual_descending_execution_succeeds_ALL_levels_ALL_WORDS_exact_keys bound (electionAVMixedSymZeroArray bound) width
      stock (electionAVSignedXSourceStock bound) stockModels native source models nDomain support bound (Nat.le_refl _)
  have nativeDomain : ElectionAVBlockOutputDomain bound 0 out:=by simpa only [Nat.sub_self] using nOut
  have sourceDomain : ElectionAVBlockOutputDomain bound 0 expected:=by simpa only [Nat.sub_self] using sOut
  refine ⟨stock,native,source,out,expected,constructed,nDone,sDone,?_,?_,nativeDomain,sourceDomain,?_⟩
  · simpa only [electionAVMixedBlockOverrideLevels,nDone,Bind.bind,Option.bind,width,Nat.add_sub_cancel] using nRun
  · simpa only [electionAVSourceBlockOverrideLevels,sDone,Bind.bind,Option.bind] using sRun
  · intro level result present
    have limits:=(nativeDomain level).mp ⟨result,present⟩
    have related:=output level
    rw [present] at related
    cases found : expected level with
    | none=>rw [found] at related;cases related
    | some value=>
      rw [found] at related
      have call:=election_RM_production_ENTIRE_actual_descending_SOURCE_retained_outputs_HAVE_same_COMPLETE_level_call bound _ source bound expected sRun level value found
      have counted:=election_RM_production_ENTIRE_actual_COMPLETE_SOURCE_level_BOTH_columns_ARE_original_WHOLE_BRM_graph_sources bound level limits.1 limits.2 source sDomain graph value call
      dsimp only [ElectionAVNetworkWordDualSame] at counted
      have incidence:=related.2.2.2.1
      exact ⟨election_AV_word_identification_ENTIRE_native_array_models_transport_ALL_original_WORD_observations bound result.incidence.fst value.incidence.fst
          (electionRMOriginalBRMLevelSource false bound level) incidence.1.1 counted.1,
        election_AV_word_identification_ENTIRE_native_array_models_transport_ALL_original_WORD_observations bound result.incidence.snd value.incidence.snd
          (electionRMOriginalBRMLevelSource true bound level) incidence.1.2 counted.2⟩

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Entire original WHOLE graph/support-block and actual FIXED M node
are retained by independent physical graft allocation and extraction. -/
abbrev ElectionMRootedOriginalFixedBlockM {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V)
    (graph : ElectionBlockTreeOriginalFixedMarkedGraph permutation) :=
  ElectionRMTActualFixedM (electionRMTOriginalPhysicalFixedGraphIso _ (electionRMTRootedOriginalInducedBaseFixedGraph vertices permutation graph))


abbrev ElectionMRootedOriginalFixedMarkedGraphM {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :=
  Sigma (ElectionMRootedOriginalFixedBlockM vertices permutation)


abbrev ElectionMRootedIndependentFixedBlockM {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V)
    (source : ElectionBlockTreeIndependentFixedPhysicalSource permutation) :=
  ElectionRMTActualFixedM (electionRMTOriginalPhysicalFixedGraphIso _ (electionRMTRootedIndependentBaseFixedGraph vertices permutation source))


abbrev ElectionMRootedIndependentFixedMarkedMSource {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :=
  Sigma (ElectionMRootedIndependentFixedBlockM vertices permutation)


noncomputable def electionMRootedGraftFixedBlockMLabels {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (source : ElectionBlockTreeIndependentFixedPhysicalSource permutation) :
    LabelIso (ElectionMRootedIndependentFixedBlockM vertices permutation source)
      (ElectionMRootedOriginalFixedBlockM vertices permutation (electionBlockTreeFixedPhysicalCompile vertices permutation source)) :=
  fiberEqualityLabels (fun graph=>ElectionRMTActualFixedM (electionRMTOriginalPhysicalFixedGraphIso _ graph))
    (election_ring_rooted_graft_ENTIRE_independent_base_IS_same_original_induced_fixed_GRAPH vertices permutation source)


noncomputable def electionMRootedWholeOriginalFixedMarkedMSourceLabels {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    LabelIso (ElectionMRootedIndependentFixedMarkedMSource vertices permutation)
      (ElectionMRootedOriginalFixedMarkedGraphM vertices permutation) :=
  (sigmaFiberwiseLabels (ElectionMRootedIndependentFixedBlockM vertices permutation)
    (fun source=>ElectionMRootedOriginalFixedBlockM vertices permutation (electionBlockTreeFixedPhysicalCompile vertices permutation source))
    (electionMRootedGraftFixedBlockMLabels vertices permutation)).trans
      (dependentSigmaReindexLabels (electionBlockTreeWholeOriginalFixedMarkedSourceLabels vertices permutation)
        (ElectionMRootedOriginalFixedBlockM vertices permutation))


abbrev ElectionMRootedFixedFrameGraftM {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation) :=
  Sigma (fun graft : {data : ElectionBlockTreePhysicalGraft frame.physical // ElectionBlockTreeGraftCovariant permutation frame data}=>
    ElectionMRootedIndependentFixedBlockM vertices permutation ⟨frame,graft⟩)


noncomputable def electionMRootedFixedFrameGraftMBaseChildLabels {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation) :
    LabelIso (ElectionMRootedFixedFrameGraftM vertices permutation frame)
      ((ElectionRMTOriginalGlobalFixedUnorderedM (electionBlockTreeFixedBasePermutation permutation frame))×(ElectionBlockTreeFixedWholeChildSection vertices permutation frame)) :=
  (dependentSigmaReindexLabels (electionBlockTreeFixedGraftBaseChildSectionLabels vertices permutation frame)
    (fun pair=>ElectionRMTActualFixedM (electionRMTOriginalPhysicalFixedGraphIso _ pair.fst))).trans
      (electionRMTRootedGraphRChildPairLabels (C:=ElectionBlockTreeFixedWholeChildSection vertices permutation frame)
        (fun graph : ElectionRMTOriginalPhysicalFixedGraph (electionBlockTreeFixedBasePermutation permutation frame)=>
          ElectionRMTActualFixedM (electionRMTOriginalPhysicalFixedGraphIso _ graph)))


noncomputable def electionMRootedFixedFrameGraftMListing {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation) :
    FiniteListing (ElectionMRootedFixedFrameGraftM vertices permutation frame) :=
  sigmaListing (electionBlockTreeFixedGraftListing vertices permutation frame) (fun graft=>
    electionRMTActualAllFixedMListing (subtypeListing vertices frame.physical.base)
      (electionRMTOriginalPhysicalFixedGraphIso _ (electionRMTRootedIndependentBaseFixedGraph vertices permutation ⟨frame,graft⟩)))


noncomputable def electionMRootedOriginalFixedMarkedGraphMListing {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) : FiniteListing (ElectionMRootedOriginalFixedMarkedGraphM vertices permutation) :=
  sigmaListing (electionBlockTreeOriginalFixedMarkedGraphListing vertices permutation) (fun graph=>
    electionRMTActualAllFixedMListing (subtypeListing vertices graph.val.snd.val)
      (electionRMTOriginalPhysicalFixedGraphIso _ (electionRMTRootedOriginalInducedBaseFixedGraph vertices permutation graph)))


noncomputable def electionMRootedIndependentFixedMarkedMSourceListing {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) : FiniteListing (ElectionMRootedIndependentFixedMarkedMSource vertices permutation) :=
  sigmaListing (electionBlockTreeIndependentFixedPhysicalSourceListing vertices permutation) (fun source=>
    electionRMTActualAllFixedMListing (subtypeListing vertices source.fst.physical.base)
      (electionRMTOriginalPhysicalFixedGraphIso _ (electionRMTRootedIndependentBaseFixedGraph vertices permutation source)))


noncomputable def electionMRootedIndependentFixedMarkedMFrameLabels {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    LabelIso (ElectionMRootedIndependentFixedMarkedMSource vertices permutation)
      (Sigma (ElectionMRootedFixedFrameGraftM vertices permutation)) where
  forward data:=⟨data.fst.fst,⟨data.fst.snd,data.snd⟩⟩
  backward data:=⟨⟨data.fst,data.snd.fst⟩,data.snd.snd⟩
  left_inverse:=fun ⟨⟨_,_⟩,_⟩=>rfl
  right_inverse:=fun ⟨_,⟨_,_⟩⟩=>rfl


theorem election_M_rooted_graft_ENTIRE_EACH_independent_frame_M_count_IS_original_GLOBAL_M_times_ALL_actual_child_returns
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V)
    (frame : ElectionBlockTreeFixedPhysicalFrame permutation) :
    finiteCardinality ⟨electionMRootedFixedFrameGraftMListing vertices permutation frame⟩=
      electionRMTGlobalMExplicitPoleProfileCount (actualPermutationNumericProfile (subtypeListing vertices frame.physical.base)
        (electionBlockTreeFixedBasePermutation permutation frame))*
      ((permutationOrbitListing (subtypeListing vertices frame.physical.base)
        (electionBlockTreeFixedBasePermutation permutation frame)).elements.map (fun orbit=>
          finiteCardinality ⟨electionBlockTreeActualFixedReturnedChildListing vertices permutation frame orbit⟩)).prod := by
  let base:=electionRMTOriginalGlobalFixedUnorderedMListing (subtypeListing vertices frame.physical.base)
    (electionBlockTreeFixedBasePermutation permutation frame)
  let children:=electionBlockTreeFixedWholeChildSectionListing vertices permutation frame
  let labels:=electionMRootedFixedFrameGraftMBaseChildLabels vertices permutation frame
  have count:=cardinality_bijection ⟨electionMRootedFixedFrameGraftMListing vertices permutation frame⟩ ⟨productListing base children⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact count.trans ((cardinality_product ⟨base⟩ ⟨children⟩ ⟨productListing base children⟩).trans (by
    rw [election_rmt_pole_frames_ENTIRE_original_GLOBAL_EULER_M_IS_explicit_numeric_profile,
      election_block_tree_fixed_count_ENTIRE_child_SECTION_IS_actual_return_GRAPH_PRODUCT]))


theorem election_M_rooted_graft_ENTIRE_original_WHOLE_GRAPH_with_actual_BLOCK_M_count_IS_complete_physical_frame_SUM
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    finiteCardinality ⟨electionMRootedOriginalFixedMarkedGraphMListing vertices permutation⟩=
      ((electionBlockTreeFixedPhysicalFrameListing vertices permutation).elements.map (fun frame=>
        electionRMTGlobalMExplicitPoleProfileCount (actualPermutationNumericProfile (subtypeListing vertices frame.physical.base)
          (electionBlockTreeFixedBasePermutation permutation frame))*
        ((permutationOrbitListing (subtypeListing vertices frame.physical.base)
          (electionBlockTreeFixedBasePermutation permutation frame)).elements.map (fun orbit=>
            finiteCardinality ⟨electionBlockTreeActualFixedReturnedChildListing vertices permutation frame orbit⟩)).prod)).sum := by
  let original:=electionMRootedOriginalFixedMarkedGraphMListing vertices permutation
  let sources:=electionMRootedIndependentFixedMarkedMSourceListing vertices permutation
  let frames:=electionBlockTreeFixedPhysicalFrameListing vertices permutation
  let stocks:=electionMRootedFixedFrameGraftMListing vertices permutation
  let graphLabels:=electionMRootedWholeOriginalFixedMarkedMSourceLabels vertices permutation
  let frameLabels:=electionMRootedIndependentFixedMarkedMFrameLabels vertices permutation
  have originalCount:=cardinality_bijection ⟨sources⟩ ⟨original⟩
    graphLabels.forward graphLabels.backward graphLabels.left_inverse graphLabels.right_inverse
  have frameCount:=cardinality_bijection ⟨sources⟩ ⟨sigmaListing frames stocks⟩
    frameLabels.forward frameLabels.backward frameLabels.left_inverse frameLabels.right_inverse
  refine originalCount.symm.trans (frameCount.trans ((cardinality_sigma frames (fun frame=>⟨stocks frame⟩) ⟨sigmaListing frames stocks⟩).trans ?_))
  apply congrArg List.sum
  apply List.map_congr_left
  intro frame _
  exact election_M_rooted_graft_ENTIRE_EACH_independent_frame_M_count_IS_original_GLOBAL_M_times_ALL_actual_child_returns vertices permutation frame

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- BOTH original whole/independent protected physical graft maps retain
the entire actual M node, protected labels, and complete children. -/
abbrev ElectionMRootedOriginalProtectedGraphM {P U : Type} (guards : FiniteListing P)
    (vertices : FiniteListing U) (permutation : LabelIso U U) :=
  {data : ElectionMRootedOriginalFixedMarkedGraphM (sumListing guards vertices)
    (electionNetworkProtectedAction (P:=P) permutation) //
    ElectionNetworkIntrinsicProtectedGraphDomain guards vertices permutation data.fst}


abbrev ElectionMRootedIndependentProtectedGraphMSource {P U : Type} (guards : FiniteListing P)
    (vertices : FiniteListing U) (permutation : LabelIso U U) :=
  {data : ElectionMRootedIndependentFixedMarkedMSource (sumListing guards vertices)
    (electionNetworkProtectedAction (P:=P) permutation) //
    ElectionNetworkProtectedFrameDomain data.fst.fst.physical}


noncomputable def electionMRootedIndependentProtectedGraphMCompile {P U : Type} (guards : FiniteListing P)
    (vertices : FiniteListing U) (permutation : LabelIso U U)
    (source : ElectionMRootedIndependentProtectedGraphMSource guards vertices permutation) :
    ElectionMRootedOriginalProtectedGraphM guards vertices permutation :=
  ⟨⟨electionBlockTreeFixedPhysicalCompile (sumListing guards vertices) (electionNetworkProtectedAction permutation) source.val.fst,
    (electionMRootedGraftFixedBlockMLabels (sumListing guards vertices) (electionNetworkProtectedAction permutation) source.val.fst).forward source.val.snd⟩,by
    change ElectionNetworkProtectedFrameDomain
      (electionBlockTreeOriginalFixedExtract (sumListing guards vertices) (electionNetworkProtectedAction permutation)
        (electionBlockTreeFixedPhysicalCompile (sumListing guards vertices) (electionNetworkProtectedAction permutation) source.val.fst)).fst.physical
    exact Eq.mpr (congrArg (fun value : ElectionBlockTreeIndependentFixedPhysicalSource (electionNetworkProtectedAction (P:=P) permutation)=>
      ElectionNetworkProtectedFrameDomain value.fst.physical)
      ((electionBlockTreeWholeOriginalFixedMarkedSourceLabels (sumListing guards vertices) (electionNetworkProtectedAction permutation)).left_inverse source.val.fst)) source.property⟩


noncomputable def electionMRootedProtectedWholeOriginalGraphMSourceLabels {P U : Type} (guards : FiniteListing P)
    (vertices : FiniteListing U) (permutation : LabelIso U U) :
    LabelIso (ElectionMRootedIndependentProtectedGraphMSource guards vertices permutation)
      (ElectionMRootedOriginalProtectedGraphM guards vertices permutation) :=
  markedSubtypeLabels (electionMRootedWholeOriginalFixedMarkedMSourceLabels (sumListing guards vertices)
    (electionNetworkProtectedAction permutation))
    (fun source=>ElectionNetworkProtectedFrameDomain source.fst.fst.physical)
    (fun graph=>ElectionNetworkIntrinsicProtectedGraphDomain guards vertices permutation graph.fst) (by
      intro source
      change ElectionNetworkProtectedFrameDomain
        (electionBlockTreeOriginalFixedExtract (sumListing guards vertices) (electionNetworkProtectedAction permutation)
          (electionBlockTreeFixedPhysicalCompile (sumListing guards vertices) (electionNetworkProtectedAction permutation) source.fst)).fst.physical↔
        ElectionNetworkProtectedFrameDomain source.fst.fst.physical
      exact Iff.of_eq (congrArg (fun value : ElectionBlockTreeIndependentFixedPhysicalSource (electionNetworkProtectedAction (P:=P) permutation)=>
        ElectionNetworkProtectedFrameDomain value.fst.physical)
        ((electionBlockTreeWholeOriginalFixedMarkedSourceLabels (sumListing guards vertices) (electionNetworkProtectedAction permutation)).left_inverse source.fst)))


theorem election_M_rooted_HOLE_ENTIRE_forward_map_IS_actual_independent_physical_GRAPH_M_compile
    {P U : Type} (guards : FiniteListing P) (vertices : FiniteListing U) (permutation : LabelIso U U)
    (source : ElectionMRootedIndependentProtectedGraphMSource guards vertices permutation) :
    (electionMRootedProtectedWholeOriginalGraphMSourceLabels guards vertices permutation).forward source=
      electionMRootedIndependentProtectedGraphMCompile guards vertices permutation source := rfl


theorem election_M_rooted_HOLE_ENTIRE_original_GRAPH_M_extract_independent_compile_IS_same_WHOLE_graph_and_M
    {P U : Type} (guards : FiniteListing P) (vertices : FiniteListing U) (permutation : LabelIso U U)
    (graph : ElectionMRootedOriginalProtectedGraphM guards vertices permutation) :
    electionMRootedIndependentProtectedGraphMCompile guards vertices permutation
      ((electionMRootedProtectedWholeOriginalGraphMSourceLabels guards vertices permutation).backward graph)=graph :=
  (electionMRootedProtectedWholeOriginalGraphMSourceLabels guards vertices permutation).right_inverse graph


theorem election_M_rooted_HOLE_ENTIRE_independent_physical_GRAPH_M_compile_extract_IS_same_ALL_source_data
    {P U : Type} (guards : FiniteListing P) (vertices : FiniteListing U) (permutation : LabelIso U U)
    (source : ElectionMRootedIndependentProtectedGraphMSource guards vertices permutation) :
    (electionMRootedProtectedWholeOriginalGraphMSourceLabels guards vertices permutation).backward
      (electionMRootedIndependentProtectedGraphMCompile guards vertices permutation source)=source :=
  (electionMRootedProtectedWholeOriginalGraphMSourceLabels guards vertices permutation).left_inverse source


theorem election_M_rooted_HOLE_ENTIRE_original_domain_IS_actual_BLOCK_membership_and_NO_ordinary_guard_owner
    {P U : Type} (guards : FiniteListing P) (vertices : FiniteListing U) (permutation : LabelIso U U)
    (graph : ElectionMRootedOriginalFixedMarkedGraphM (sumListing guards vertices) (electionNetworkProtectedAction (P:=P) permutation)) :
    ElectionNetworkIntrinsicProtectedGraphDomain guards vertices permutation graph.fst ↔
      (∀ p,graph.fst.val.snd.val (Sum.inl p)) ∧ ∀ u p,
        (electionOriginalBlockOwner graph.fst.val.fst.property.2.1 graph.fst.val.snd.property.1 (Sum.inr u)).val≠Sum.inl p :=
  election_network_reverse_ENTIRE_intrinsic_GRAPH_domain_IS_literal_original_BLOCK_and_BOUNDARY_owner guards vertices permutation graph.fst


noncomputable def electionMRootedProtectedGraftActualMBodyLabels {P U : Type}
    (guards : FiniteListing P) (vertices : FiniteListing U) (permutation : LabelIso U U)
    (frame : ElectionBlockTreeFixedPhysicalFrame permutation)
    (data : {graft : ElectionBlockTreePhysicalGraft (electionNetworkProtectedPhysicalFrame (P:=P) frame.physical) //
      ElectionBlockTreeGraftCovariant (electionNetworkProtectedAction permutation)
        (electionNetworkProtectedFixedFrame permutation frame) graft}) :
    LabelIso (ElectionMRootedIndependentFixedBlockM (sumListing guards vertices) (electionNetworkProtectedAction permutation)
      ⟨electionNetworkProtectedFixedFrame permutation frame,data⟩)
      (ElectionRMTActualFixedM (electionRMTOriginalPhysicalFixedGraphIso _
        (electionNetworkProtectedGraftFixedBody guards vertices permutation frame data))) :=
  (electionRMTActualFixedMConjugacyLabels (electionRMTRootedProtectedGraftBaseBodyGraphIso guards vertices permutation frame data)
    (electionRMTOriginalPhysicalFixedGraphIso _ (electionRMTRootedIndependentBaseFixedGraph (sumListing guards vertices)
      (electionNetworkProtectedAction permutation) ⟨electionNetworkProtectedFixedFrame permutation frame,data⟩))).trans
    (fiberEqualityLabels (fun action=>ElectionRMTActualFixedM action)
      (election_ring_rooted_HOLE_ENTIRE_protected_BASE_BODY_graph_conjugacy_IS_same_actual_return_action guards vertices permutation frame data))


noncomputable def electionMRootedProtectedFixedFrameMBodyChildLabels {P U : Type}
    (guards : FiniteListing P) (vertices : FiniteListing U) (permutation : LabelIso U U)
    (frame : ElectionBlockTreeFixedPhysicalFrame permutation) :
    LabelIso (ElectionMRootedFixedFrameGraftM (sumListing guards vertices) (electionNetworkProtectedAction (P:=P) permutation)
      (electionNetworkProtectedFixedFrame permutation frame))
      (ElectionRMTOriginalGlobalFixedUnorderedM (electionNetworkProtectedAction (P:=P) (electionBlockTreeFixedBasePermutation permutation frame)) ×
        ElectionBlockTreeFixedWholeChildSection vertices permutation frame) :=
  (sigmaFiberwiseLabels
    (fun data=>ElectionMRootedIndependentFixedBlockM (sumListing guards vertices) (electionNetworkProtectedAction (P:=P) permutation)
      ⟨electionNetworkProtectedFixedFrame permutation frame,data⟩)
    (fun data=>ElectionRMTActualFixedM (electionRMTOriginalPhysicalFixedGraphIso _
      ((electionNetworkProtectedGraftBodyChildLabels guards vertices permutation frame).forward data).fst))
    (electionMRootedProtectedGraftActualMBodyLabels guards vertices permutation frame)).trans
    ((dependentSigmaReindexLabels (electionNetworkProtectedGraftBodyChildLabels guards vertices permutation frame)
      (fun pair=>ElectionRMTActualFixedM (electionRMTOriginalPhysicalFixedGraphIso _ pair.fst))).trans
      (electionRMTRootedGraphRChildPairLabels (C:=ElectionBlockTreeFixedWholeChildSection vertices permutation frame)
        (fun graph : ElectionRMTOriginalPhysicalFixedGraph
          (electionNetworkProtectedAction (P:=P) (electionBlockTreeFixedBasePermutation permutation frame))=>
          ElectionRMTActualFixedM (electionRMTOriginalPhysicalFixedGraphIso _ graph))))


def electionMRootedProtectedMSourceFixedFrameLabels {P U : Type} (guards : FiniteListing P)
    (vertices : FiniteListing U) (permutation : LabelIso U U) :
    LabelIso (ElectionMRootedIndependentProtectedGraphMSource guards vertices permutation)
      (Sigma (fun frame : {frame : ElectionBlockTreeFixedPhysicalFrame (electionNetworkProtectedAction (P:=P) permutation) //
        ElectionNetworkProtectedFrameDomain frame.physical}=>
        ElectionMRootedFixedFrameGraftM (sumListing guards vertices) (electionNetworkProtectedAction permutation) frame.val)) where
  forward source:=⟨⟨source.val.fst.fst,source.property⟩,⟨source.val.fst.snd,source.val.snd⟩⟩
  backward data:=⟨⟨⟨data.fst.val,data.snd.fst⟩,data.snd.snd⟩,data.fst.property⟩
  left_inverse source:=by rcases source with ⟨⟨⟨_,_⟩,_⟩,_⟩;rfl
  right_inverse data:=by rcases data with ⟨⟨_,_⟩,⟨_,_⟩⟩;rfl


noncomputable def electionMRootedProtectedMSourceOrdinaryBodyChildLabels {P U : Type} (guards : FiniteListing P)
    (vertices : FiniteListing U) (permutation : LabelIso U U) :
    LabelIso (ElectionMRootedIndependentProtectedGraphMSource guards vertices permutation)
      (Sigma (fun frame : ElectionBlockTreeFixedPhysicalFrame permutation=>
        ElectionRMTOriginalGlobalFixedUnorderedM
          (electionNetworkProtectedAction (P:=P) (electionBlockTreeFixedBasePermutation permutation frame)) ×
          ElectionBlockTreeFixedWholeChildSection vertices permutation frame)) :=
  (electionMRootedProtectedMSourceFixedFrameLabels guards vertices permutation).trans
    (((dependentSigmaReindexLabels (electionNetworkIntrinsicProtectedFrameLabels (P:=P) permutation).symm
      (fun frame=>ElectionMRootedFixedFrameGraftM (sumListing guards vertices)
        (electionNetworkProtectedAction (P:=P) permutation) frame.val)).symm).trans
      (fiberwiseLabelIso (electionMRootedProtectedFixedFrameMBodyChildLabels guards vertices permutation)))


noncomputable def electionMRootedOriginalProtectedGraphMBodyChildLabels {P U : Type} (guards : FiniteListing P)
    (vertices : FiniteListing U) (permutation : LabelIso U U) :
    LabelIso (ElectionMRootedOriginalProtectedGraphM guards vertices permutation)
      (Sigma (fun frame : ElectionBlockTreeFixedPhysicalFrame permutation=>
        ElectionRMTOriginalGlobalFixedUnorderedM
          (electionNetworkProtectedAction (P:=P) (electionBlockTreeFixedBasePermutation permutation frame)) ×
          ElectionBlockTreeFixedWholeChildSection vertices permutation frame)) :=
  (electionMRootedProtectedWholeOriginalGraphMSourceLabels guards vertices permutation).symm.trans
    (electionMRootedProtectedMSourceOrdinaryBodyChildLabels guards vertices permutation)


noncomputable def electionMRootedOriginalProtectedGraphMListing {P U : Type} (guards : FiniteListing P)
    (vertices : FiniteListing U) (permutation : LabelIso U U) :
    FiniteListing (ElectionMRootedOriginalProtectedGraphM guards vertices permutation) :=
  subtypeListing (electionMRootedOriginalFixedMarkedGraphMListing (sumListing guards vertices)
    (electionNetworkProtectedAction (P:=P) permutation))
    (fun graph=>ElectionNetworkIntrinsicProtectedGraphDomain guards vertices permutation graph.fst)


noncomputable def electionMRootedProtectedMBodyChildPopulationListing {P U : Type} (guards : FiniteListing P)
    (vertices : FiniteListing U) (permutation : LabelIso U U) :
    FiniteListing (Sigma (fun frame : ElectionBlockTreeFixedPhysicalFrame permutation=>
      ElectionRMTOriginalGlobalFixedUnorderedM (electionNetworkProtectedAction (P:=P) (electionBlockTreeFixedBasePermutation permutation frame)) ×
        ElectionBlockTreeFixedWholeChildSection vertices permutation frame)) :=
  sigmaListing (electionBlockTreeFixedPhysicalFrameListing vertices permutation) (fun frame=>
    productListing (electionRMTOriginalGlobalFixedUnorderedMListing (sumListing guards (subtypeListing vertices frame.physical.base))
      (electionNetworkProtectedAction (P:=P) (electionBlockTreeFixedBasePermutation permutation frame)))
      (electionBlockTreeFixedWholeChildSectionListing vertices permutation frame))


theorem election_M_rooted_HOLE_ENTIRE_original_WHOLE_GRAPH_actual_BLOCK_M_count_IS_FULL_independent_physical_frame_SUM
    {P U : Type} (guards : FiniteListing P) (vertices : FiniteListing U) (permutation : LabelIso U U) :
    finiteCardinality ⟨electionMRootedOriginalProtectedGraphMListing guards vertices permutation⟩=
      ((electionBlockTreeFixedPhysicalFrameListing vertices permutation).elements.map (fun frame=>
        electionRMTGlobalMExplicitPoleProfileCount (actualPermutationNumericProfile
          (sumListing guards (subtypeListing vertices frame.physical.base))
          (electionNetworkProtectedAction (P:=P) (electionBlockTreeFixedBasePermutation permutation frame)))*
        ((permutationOrbitListing (subtypeListing vertices frame.physical.base)
          (electionBlockTreeFixedBasePermutation permutation frame)).elements.map (fun orbit=>
            finiteCardinality ⟨electionBlockTreeActualFixedReturnedChildListing vertices permutation frame orbit⟩)).prod)).sum := by
  let labels:=electionMRootedOriginalProtectedGraphMBodyChildLabels guards vertices permutation
  have count:=cardinality_bijection ⟨electionMRootedOriginalProtectedGraphMListing guards vertices permutation⟩
    ⟨electionMRootedProtectedMBodyChildPopulationListing guards vertices permutation⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  let frames:=electionBlockTreeFixedPhysicalFrameListing vertices permutation
  let bases:=fun frame : ElectionBlockTreeFixedPhysicalFrame permutation=>electionRMTOriginalGlobalFixedUnorderedMListing
    (sumListing guards (subtypeListing vertices frame.physical.base))
    (electionNetworkProtectedAction (P:=P) (electionBlockTreeFixedBasePermutation permutation frame))
  let children:=electionBlockTreeFixedWholeChildSectionListing vertices permutation
  have grouped:=cardinality_sigma frames (fun frame=>⟨productListing (bases frame) (children frame)⟩)
    ⟨electionMRootedProtectedMBodyChildPopulationListing guards vertices permutation⟩
  refine count.trans (grouped.trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro frame _
  refine (cardinality_product ⟨bases frame⟩ ⟨children frame⟩ ⟨productListing (bases frame) (children frame)⟩).trans ?_
  rw [election_rmt_pole_frames_ENTIRE_original_GLOBAL_EULER_M_IS_explicit_numeric_profile,
    election_block_tree_fixed_count_ENTIRE_child_SECTION_IS_actual_return_GRAPH_PRODUCT]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The full independent whole graph/actual M allocation count is
regrouped over every original physical owner and complete child return. -/
noncomputable def electionMRootedMarkedMSelectedNumericBaseCount {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (base : InvariantPredicate permutation) : Nat :=
  electionRMTGlobalMExplicitPoleProfileCount (actualPermutationNumericProfile (subtypeListing vertices base.val) (invariantSubsetPermutation permutation base))

noncomputable def electionMRootedMarkedMPrivateHistogramSourceCount {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) : Nat :=
  ((invariantPredicateListing vertices permutation).elements.map (fun base=>
    electionMRootedMarkedMSelectedNumericBaseCount vertices permutation base*
      electionBlockTreeSelectedHistogramSourceOperator vertices permutation base)).sum

noncomputable def electionMRootedMarkedMNumericSourceCount (profile : NumericCycleProfile) : Nat :=
  ((numericCycleSelectionVectorListing profile).elements.map (fun selected=>
    electionRMTSupportCycleBinomial profile selected*
      (electionRMTGlobalMExplicitPoleProfileCount (numericCycleSelectedProfile profile selected)*
        electionBlockTreeNumericHistogramSourceOperator (numericCycleProfileWeight profile-1)
          (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected)))).sum

theorem election_M_rooted_graft_ENTIRE_original_WHOLE_GRAPH_BLOCK_M_count_IS_complete_private_histogram_SOURCE_sum {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) :
    finiteCardinality ⟨electionMRootedOriginalFixedMarkedGraphMListing vertices permutation⟩=
      electionMRootedMarkedMPrivateHistogramSourceCount vertices permutation := by
  let frames := electionBlockTreeFixedPhysicalFrameListing vertices permutation
  let bases := invariantPredicateListing vertices permutation
  let owners := electionBlockTreeSelectedPrivateOwnerListing vertices permutation
  let labels := electionBlockTreeFixedFrameBasePrivateOwnerLabels permutation
  let sourceWeight := fun frame : ElectionBlockTreeFixedPhysicalFrame permutation =>
    electionRMTGlobalMExplicitPoleProfileCount (actualPermutationNumericProfile (subtypeListing vertices frame.physical.base)
      (electionBlockTreeFixedBasePermutation permutation frame))*
      ((permutationOrbitListing (subtypeListing vertices frame.physical.base) (electionBlockTreeFixedBasePermutation permutation frame)).elements.map
        (fun orbit => finiteCardinality ⟨electionBlockTreeActualFixedReturnedChildListing vertices permutation frame orbit⟩)).prod
  let targetWeight := fun data : ElectionBlockTreeIndependentBasePrivateOwners permutation =>
    electionMRootedMarkedMSelectedNumericBaseCount vertices permutation data.fst*
      electionBlockTreeSelectedHistogramSourceWeight vertices permutation data.fst
        (electionSPActualOwnerHistogramMatrix (subtypeListing vertices (fun v => ¬data.fst.val v))
          (electionBlockTreeSelectedPrivatePermutation permutation data.fst) (invariantSubsetPermutation permutation data.fst) data.snd)
  have row : ∀ data : ElectionBlockTreeIndependentBasePrivateOwners permutation,
      sourceWeight (labels.backward data)=targetWeight data := by
    intro data
    exact congrArg (fun count => electionMRootedMarkedMSelectedNumericBaseCount vertices permutation data.fst*count)
      (election_block_tree_histogram_ENTIRE_independent_owner_GRAPH_product_IS_matrix_SOURCE_weight vertices permutation data.fst data.snd)
  have moved := weighted_sum_relabel frames (electionBlockTreeIndependentBasePrivateOwnerListing vertices permutation) labels sourceWeight targetWeight
    (fun frame => (congrArg sourceWeight (labels.left_inverse frame)).symm.trans (row (labels.forward frame)))
  have grouped : ((sigmaListing bases owners).elements.map targetWeight).sum=
      ((invariantPredicateListing vertices permutation).elements.map (fun base =>
        electionMRootedMarkedMSelectedNumericBaseCount vertices permutation base*electionBlockTreeSelectedHistogramSourceOperator vertices permutation base)).sum := by
    refine (weighted_sigma_sum bases owners targetWeight).trans ?_
    apply congrArg List.sum
    apply List.map_congr_left
    intro base _
    exact (sum_map_mul_left_nat (owners base).elements (electionMRootedMarkedMSelectedNumericBaseCount vertices permutation base)
      (fun owner => electionBlockTreeSelectedHistogramSourceWeight vertices permutation base
        (electionSPActualOwnerHistogramMatrix (subtypeListing vertices (fun v => ¬base.val v))
          (electionBlockTreeSelectedPrivatePermutation permutation base) (invariantSubsetPermutation permutation base) owner))).trans
      (congrArg (fun total => electionMRootedMarkedMSelectedNumericBaseCount vertices permutation base*total)
        (election_block_tree_histogram_ENTIRE_ALL_private_owner_SOURCE_SUM_IS_explicit_guarded_MATRIX_operator vertices permutation base))
  exact (election_M_rooted_graft_ENTIRE_original_WHOLE_GRAPH_with_actual_BLOCK_M_count_IS_complete_physical_frame_SUM vertices permutation).trans
    (moved.trans grouped)

theorem election_M_rooted_graft_ENTIRE_ALL_actual_M_marked_BASES_IS_complete_cycle_BINOMIAL_MATRIX_SOURCE_sum {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) :
    electionMRootedMarkedMPrivateHistogramSourceCount vertices permutation=
      electionMRootedMarkedMNumericSourceCount (actualPermutationNumericProfile vertices permutation) := by
  let weight := fun base privateProfile => electionRMTGlobalMExplicitPoleProfileCount base*
    electionBlockTreeNumericHistogramSourceOperator (vertices.elements.length-1) privateProfile base
  have invariant : ∀ a b c d,a.multiplicity=b.multiplicity→c.multiplicity=d.multiplicity→weight a c=weight b d := by
    intro a b c d bases privateInventory
    exact (congrArg (fun count => count*electionBlockTreeNumericHistogramSourceOperator (vertices.elements.length-1) c a)
      (election_rmt_global_EULER_ENTIRE_numeric_M_inventory_invariant a b bases)).trans
      (congrArg (fun count => electionRMTGlobalMExplicitPoleProfileCount b*count)
        (election_block_tree_profiles_ENTIRE_numeric_guarded_source_operator_TWO_inventory_invariant (vertices.elements.length-1) c d a b privateInventory bases))
  have grouped := election_rmt_native_profile_ENTIRE_actual_invariant_selection_NAT_binomial_SUM vertices permutation weight invariant
  have normalized : electionMRootedMarkedMPrivateHistogramSourceCount vertices permutation=
      ((invariantPredicateListing vertices permutation).elements.map (fun base =>
        weight (actualMarkedNumericProfile vertices permutation base) (actualUnmarkedNumericProfile vertices permutation base))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro base _
    exact congrArg (fun source => electionMRootedMarkedMSelectedNumericBaseCount vertices permutation base*source)
      (election_block_tree_profiles_ENTIRE_selected_actual_BASE_IS_TWO_numeric_profiles vertices permutation base)
  refine normalized.trans (grouped.trans ?_)
  unfold electionMRootedMarkedMNumericSourceCount
  rw [actual_permutation_numeric_profile_weight]

theorem election_M_rooted_graft_ENTIRE_original_WHOLE_GRAPH_BLOCK_M_count_IS_complete_numeric_cycle_SOURCE_operator
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    finiteCardinality ⟨electionMRootedOriginalFixedMarkedGraphMListing vertices permutation⟩=
      electionMRootedMarkedMNumericSourceCount (actualPermutationNumericProfile vertices permutation) :=
  (election_M_rooted_graft_ENTIRE_original_WHOLE_GRAPH_BLOCK_M_count_IS_complete_private_histogram_SOURCE_sum vertices permutation).trans
    (election_M_rooted_graft_ENTIRE_ALL_actual_M_marked_BASES_IS_complete_cycle_BINOMIAL_MATRIX_SOURCE_sum vertices permutation)

noncomputable def electionMRootedMarkedMBaseCycleCoefficient (profile : NumericCycleProfile) : Rat :=
  mkRat (electionRMTGlobalMExplicitPoleProfileCount profile : Int) (numericCycleCentralizerFactor profile)

noncomputable def electionMRootedMarkedMNormalizedSourceConvolution (profile : NumericCycleProfile) : Rat :=
  ((numericCycleSelectionVectorListing profile).elements.map (fun selected=>
    electionMRootedMarkedMBaseCycleCoefficient (numericCycleSelectedProfile profile selected)*
      electionBlockTreeNormalizedPrivateSourceKernel (numericCycleProfileWeight profile-1)
        (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected))).sum

theorem election_M_rooted_graft_ENTIRE_M_marked_cycle_BINOMIAL_FULL_centralizer_cell
    (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) :
    mkRat ((electionRMTSupportCycleBinomial profile selected*
      (electionRMTGlobalMExplicitPoleProfileCount (numericCycleSelectedProfile profile selected)*
        electionBlockTreeNumericHistogramSourceOperator (numericCycleProfileWeight profile-1)
          (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected)) : Nat) : Int)
      (numericCycleCentralizerFactor profile)=
      electionMRootedMarkedMBaseCycleCoefficient (numericCycleSelectedProfile profile selected)*
        electionBlockTreeNormalizedPrivateSourceKernel (numericCycleProfileWeight profile-1)
          (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected) := by
  have cell := election_full_profile_ENTIRE_binomial_centralizer_integer_cell profile selected
    (electionRMTGlobalMExplicitPoleProfileCount (numericCycleSelectedProfile profile selected) : Int)
    (electionBlockTreeNumericHistogramSourceOperator (numericCycleProfileWeight profile-1)
      (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected) : Int)
  rw [election_focus_SET_ENTIRE_binomial_nat_cast] at cell
  simpa only [electionRMTSupportCycleBinomial,electionMRootedMarkedMBaseCycleCoefficient,
    electionBlockTreeNormalizedPrivateSourceKernel,Int.natCast_mul,Int.mul_assoc] using cell

theorem election_M_rooted_graft_ENTIRE_WHOLE_BLOCK_M_SOURCE_count_FULL_normalized_convolution
    (profile : NumericCycleProfile) :
    mkRat (electionMRootedMarkedMNumericSourceCount profile : Int) (numericCycleCentralizerFactor profile)=
      electionMRootedMarkedMNormalizedSourceConvolution profile := by
  unfold electionMRootedMarkedMNumericSourceCount electionMRootedMarkedMNormalizedSourceConvolution
  rw [←sum_map_nat_cast,sum_mk_rat_common_den _ _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive profile))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  exact election_M_rooted_graft_ENTIRE_M_marked_cycle_BINOMIAL_FULL_centralizer_cell profile selected

theorem election_M_rooted_graft_ENTIRE_ORIGINAL_WHOLE_BLOCK_M_GRAPH_count_IS_actual_ARTICULATION_prefix_SUM
    (profile : NumericCycleProfile) :
    mkRat (electionMRootedMarkedMNumericSourceCount profile : Int) (numericCycleCentralizerFactor profile)=
      ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
        electionMRootedMarkedMBaseCycleCoefficient (numericCycleSelectedProfile profile selected)*
          electionRationalCycleGet (electionRationalCyclePrefixProduct (numericCycleProfileWeight profile)
            (electionBlockTreeActualRootedArticulationSource (numericCycleProfileWeight profile))
            (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile selected))) (unrestrictedCycleProfileWord profile))).sum := by
  rw [election_M_rooted_graft_ENTIRE_WHOLE_BLOCK_M_SOURCE_count_FULL_normalized_convolution]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  exact congrArg (fun value => electionMRootedMarkedMBaseCycleCoefficient (numericCycleSelectedProfile profile selected)*value)
    (election_block_substitution_ENTIRE_ACTUAL_selected_BASE_get_IS_WHOLE_normalized_private_KERNEL
      (numericCycleProfileWeight profile) profile (Nat.le_refl _) selected).symm


theorem election_M_rooted_graft_ENTIRE_original_M_BLOCK_coefficient_inventory_invariant
    (first second : NumericCycleProfile) (same : first.multiplicity=second.multiplicity) :
    electionMRootedMarkedMBaseCycleCoefficient first=electionMRootedMarkedMBaseCycleCoefficient second := by
  unfold electionMRootedMarkedMBaseCycleCoefficient
  rw [election_rmt_global_EULER_ENTIRE_numeric_M_inventory_invariant first second same,
    numeric_centralizer_factor_profile_invariant first second same]

noncomputable def electionMRootedMarkedMBaseWordCoefficient (word : List Nat) : Rat :=
  if positive : ∀ length,length∈word→0<length then
    electionMRootedMarkedMBaseCycleCoefficient (standaloneUnlabeledWordProfile word positive) else 0

theorem election_M_rooted_graft_ENTIRE_original_M_BLOCK_word_coefficient (profile : NumericCycleProfile) :
    electionMRootedMarkedMBaseWordCoefficient (unrestrictedCycleProfileWord profile)=
      electionMRootedMarkedMBaseCycleCoefficient profile := by
  unfold electionMRootedMarkedMBaseWordCoefficient
  rw [dite_eq_left (unrestricted_profile_word_positive profile)]
  apply election_M_rooted_graft_ENTIRE_original_M_BLOCK_coefficient_inventory_invariant
  funext length
  exact unrestricted_profile_word_multiplicity profile length

noncomputable def electionMRootedMarkedMBaseSpecificationDictionary (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleClean bound ((electionRationalCycleCompleteKeys bound).map
    (fun word=>(word,electionMRootedMarkedMBaseWordCoefficient word)))

theorem election_M_rooted_graft_ENTIRE_actual_M_SOURCE_COMPOSE_all_outer_keys
    (bound : Nat) (profile : NumericCycleProfile) (bounded : numericCycleProfileWeight profile≤bound) :
    electionRationalCycleGet (electionRationalCycleCompose bound
      (electionMRootedMarkedMBaseSpecificationDictionary bound) (electionBlockTreeActualRootedArticulationSource bound))
      (unrestrictedCycleProfileWord profile)=
      ((electionRationalCycleCompleteKeys bound).map (fun word => electionMRootedMarkedMBaseWordCoefficient word*
        electionRationalCycleGet (electionRationalCyclePrefixProduct bound (electionBlockTreeActualRootedArticulationSource bound) word)
          (unrestrictedCycleProfileWord profile))).sum := by
  rw [election_rational_cycle_ENTIRE_source_compose_FULL_get,
    ite_eq_left (show (unrestrictedCycleProfileWord profile).sum≤bound by rw [unrestricted_profile_word_weight];exact bounded)]
  unfold electionMRootedMarkedMBaseSpecificationDictionary
  rw [election_rational_cycle_ENTIRE_clean_observation]
  unfold electionRationalCycleObservation
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro word member
  have within := ((election_rational_cycle_ENTIRE_complete_keys_support bound word).mp member).1
  change electionMRootedMarkedMBaseWordCoefficient word*(if word.sum≤bound then _ else 0)=_
  rw [ite_eq_left within]

theorem election_M_rooted_graft_ENTIRE_WHOLE_original_MARKED_BLOCK_M_graph_count_IS_actual_SOURCE_COMPOSE
    (profile : NumericCycleProfile) :
    electionRationalCycleGet (electionRationalCycleCompose (numericCycleProfileWeight profile)
      (electionMRootedMarkedMBaseSpecificationDictionary (numericCycleProfileWeight profile))
      (electionBlockTreeActualRootedArticulationSource (numericCycleProfileWeight profile))) (unrestrictedCycleProfileWord profile)=
      mkRat (electionMRootedMarkedMNumericSourceCount profile : Int) (numericCycleCentralizerFactor profile) := by
  let bound := numericCycleProfileWeight profile
  let weight := fun word => electionMRootedMarkedMBaseWordCoefficient word*
    electionRationalCycleGet (electionRationalCyclePrefixProduct bound (electionBlockTreeActualRootedArticulationSource bound) word)
      (unrestrictedCycleProfileWord profile)
  rw [election_M_rooted_graft_ENTIRE_actual_M_SOURCE_COMPOSE_all_outer_keys bound profile (Nat.le_refl _)]
  change ((electionRationalCycleCompleteKeys bound).map weight).sum=_
  have extend := election_rational_ENTIRE_sum_complete_superset
    (standaloneUnlabeledMsSubs (unrestrictedCycleProfileWord profile)) (electionRationalCycleCompleteKeys bound)
    (standalone_unlabeled_ms_subs_nodup _) (election_rational_cycle_ENTIRE_complete_keys_unique bound)
    (election_block_substitution_ENTIRE_all_original_BASE_subwords_IN_complete_outer_keys bound profile (Nat.le_refl _)) weight
    (by
      intro word member outside
      change electionMRootedMarkedMBaseWordCoefficient word*_=0
      rw [election_block_substitution_ENTIRE_actual_SOURCE_outer_extra_keys_ZERO bound profile word member outside,Rat.mul_zero])
  rw [←extend,election_cycle_word_ENTIRE_numeric_selection_rational,
    election_full_profile_ENTIRE_rational_selection_sum_listing]
  rw [election_M_rooted_graft_ENTIRE_ORIGINAL_WHOLE_BLOCK_M_GRAPH_count_IS_actual_ARTICULATION_prefix_SUM]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  change electionMRootedMarkedMBaseWordCoefficient (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile selected))*_=_
  rw [election_M_rooted_graft_ENTIRE_original_M_BLOCK_word_coefficient]
  rfl




theorem election_M_rooted_graft_ENTIRE_actual_ARTICULATION_COMPOSE_getter_IS_FULL_original_WHOLE_GRAPH_BLOCK_M_count
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    electionRationalCycleGet (electionRationalCycleCompose vertices.elements.length
      (electionMRootedMarkedMBaseSpecificationDictionary vertices.elements.length)
      (electionBlockTreeActualRootedArticulationSource vertices.elements.length))
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
      mkRat (finiteCardinality ⟨electionMRootedOriginalFixedMarkedGraphMListing vertices permutation⟩ : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) := by
  rw [election_M_rooted_graft_ENTIRE_original_WHOLE_GRAPH_BLOCK_M_count_IS_complete_numeric_cycle_SOURCE_operator]
  have counted:=election_M_rooted_graft_ENTIRE_WHOLE_original_MARKED_BLOCK_M_graph_count_IS_actual_SOURCE_COMPOSE
    (actualPermutationNumericProfile vertices permutation)
  rw [actual_permutation_numeric_profile_weight] at counted
  exact counted

theorem election_M_rooted_graft_ENTIRE_actual_ARTICULATION_COMPOSE_native_INTEGER_IS_ENTIRE_original_WHOLE_GRAPH_BLOCK_M_count
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    (electionRationalCycleGet (electionRationalCycleCompose vertices.elements.length
      (electionMRootedMarkedMBaseSpecificationDictionary vertices.elements.length)
      (electionBlockTreeActualRootedArticulationSource vertices.elements.length))
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))*
      (electionSourceCycleCentralizer (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)) : Rat)).floor.toNat=
      finiteCardinality ⟨electionMRootedOriginalFixedMarkedGraphMListing vertices permutation⟩ := by
  rw [election_M_rooted_graft_ENTIRE_actual_ARTICULATION_COMPOSE_getter_IS_FULL_original_WHOLE_GRAPH_BLOCK_M_count,
    election_source_cycle_centralizer_ENTIRE_numeric_profile,
    election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),
    Rat.floor_intCast,Int.toNat_natCast]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Actual original protected-hole M BODY and WHOLE graph counts use
the SAME fixed private none; the ordinary profile centralizer is retained. -/
noncomputable def electionMRootedPrivateHoleMBodyNumericCount (profile : NumericCycleProfile) : Nat :=
  electionRMTGlobalMExplicitPoleProfileCount (actualPermutationNumericProfile
    (optionListing (numericCycleProfileVertexListing profile)) (protectedOptionLabels (numericCycleProfilePermutation profile)))

theorem election_M_rooted_HOLE_ENTIRE_private_BODY_M_numeric_count_inventory_invariant
    (first last : NumericCycleProfile) (same : first.multiplicity=last.multiplicity) :
    electionMRootedPrivateHoleMBodyNumericCount first=electionMRootedPrivateHoleMBodyNumericCount last := by
  apply election_rmt_global_EULER_ENTIRE_numeric_M_inventory_invariant
  exact election_D_pointing_ENTIRE_lifted_PHYSICAL_profile_inventory
    (numericCycleProfileVertexListing first) (numericCycleProfilePermutation first) last
    ((numeric_cycle_profile_permutation_inventory first).trans same)

theorem election_M_rooted_HOLE_ENTIRE_single_guard_BODY_M_count_IS_genuine_original_fixed_NONE_numeric_count
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) :
    electionRMTGlobalMExplicitPoleProfileCount (actualPermutationNumericProfile
      (sumListing unitListing vertices) (electionNetworkProtectedAction (P:=Unit) permutation))=
      electionMRootedPrivateHoleMBodyNumericCount (actualPermutationNumericProfile vertices permutation) := by
  apply election_rmt_global_EULER_ENTIRE_numeric_M_inventory_invariant
  exact (election_ring_rooted_HOLE_ENTIRE_single_guard_PROFILE_is_original_fixed_NONE_inventory vertices permutation).trans
    (election_D_pointing_ENTIRE_lifted_PHYSICAL_profile_inventory vertices permutation (actualPermutationNumericProfile vertices permutation) rfl)



theorem election_M_rooted_HOLE_ENTIRE_original_WHOLE_GRAPH_M_count_IS_genuine_fixed_HOLE_BODY_times_ALL_child_returns
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) :
    finiteCardinality ⟨electionMRootedOriginalProtectedGraphMListing unitListing vertices permutation⟩=
      ((electionBlockTreeFixedPhysicalFrameListing vertices permutation).elements.map (fun frame=>
        electionMRootedPrivateHoleMBodyNumericCount (actualPermutationNumericProfile (subtypeListing vertices frame.physical.base)
          (electionBlockTreeFixedBasePermutation permutation frame))*
        ((permutationOrbitListing (subtypeListing vertices frame.physical.base)
          (electionBlockTreeFixedBasePermutation permutation frame)).elements.map (fun orbit=>
            finiteCardinality ⟨electionBlockTreeActualFixedReturnedChildListing vertices permutation frame orbit⟩)).prod)).sum := by
  rw [election_M_rooted_HOLE_ENTIRE_original_WHOLE_GRAPH_actual_BLOCK_M_count_IS_FULL_independent_physical_frame_SUM]
  apply congrArg List.sum
  apply List.map_congr_left
  intro frame _
  rw [election_M_rooted_HOLE_ENTIRE_single_guard_BODY_M_count_IS_genuine_original_fixed_NONE_numeric_count]

noncomputable def electionMRootedPrivateHoleMarkedMSelectedNumericBaseCount {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (base : InvariantPredicate permutation) : Nat :=
  electionMRootedPrivateHoleMBodyNumericCount (actualPermutationNumericProfile (subtypeListing vertices base.val) (invariantSubsetPermutation permutation base))

noncomputable def electionMRootedPrivateHoleMarkedMPrivateHistogramSourceCount {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) : Nat :=
  ((invariantPredicateListing vertices permutation).elements.map (fun base=>
    electionMRootedPrivateHoleMarkedMSelectedNumericBaseCount vertices permutation base*
      electionBlockTreeSelectedHistogramSourceOperator vertices permutation base)).sum

noncomputable def electionMRootedPrivateHoleMarkedMNumericSourceCount (profile : NumericCycleProfile) : Nat :=
  ((numericCycleSelectionVectorListing profile).elements.map (fun selected=>
    electionRMTSupportCycleBinomial profile selected*
      (electionMRootedPrivateHoleMBodyNumericCount (numericCycleSelectedProfile profile selected)*
        electionBlockTreeNumericHistogramSourceOperator (numericCycleProfileWeight profile-1)
          (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected)))).sum

theorem election_M_rooted_HOLE_graft_ENTIRE_original_WHOLE_GRAPH_BLOCK_M_count_IS_complete_private_histogram_SOURCE_sum {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) :
    finiteCardinality ⟨electionMRootedOriginalProtectedGraphMListing unitListing vertices permutation⟩=
      electionMRootedPrivateHoleMarkedMPrivateHistogramSourceCount vertices permutation := by
  let frames := electionBlockTreeFixedPhysicalFrameListing vertices permutation
  let bases := invariantPredicateListing vertices permutation
  let owners := electionBlockTreeSelectedPrivateOwnerListing vertices permutation
  let labels := electionBlockTreeFixedFrameBasePrivateOwnerLabels permutation
  let sourceWeight := fun frame : ElectionBlockTreeFixedPhysicalFrame permutation =>
    electionMRootedPrivateHoleMBodyNumericCount (actualPermutationNumericProfile (subtypeListing vertices frame.physical.base)
      (electionBlockTreeFixedBasePermutation permutation frame))*
      ((permutationOrbitListing (subtypeListing vertices frame.physical.base) (electionBlockTreeFixedBasePermutation permutation frame)).elements.map
        (fun orbit => finiteCardinality ⟨electionBlockTreeActualFixedReturnedChildListing vertices permutation frame orbit⟩)).prod
  let targetWeight := fun data : ElectionBlockTreeIndependentBasePrivateOwners permutation =>
    electionMRootedPrivateHoleMarkedMSelectedNumericBaseCount vertices permutation data.fst*
      electionBlockTreeSelectedHistogramSourceWeight vertices permutation data.fst
        (electionSPActualOwnerHistogramMatrix (subtypeListing vertices (fun v => ¬data.fst.val v))
          (electionBlockTreeSelectedPrivatePermutation permutation data.fst) (invariantSubsetPermutation permutation data.fst) data.snd)
  have row : ∀ data : ElectionBlockTreeIndependentBasePrivateOwners permutation,
      sourceWeight (labels.backward data)=targetWeight data := by
    intro data
    exact congrArg (fun count => electionMRootedPrivateHoleMarkedMSelectedNumericBaseCount vertices permutation data.fst*count)
      (election_block_tree_histogram_ENTIRE_independent_owner_GRAPH_product_IS_matrix_SOURCE_weight vertices permutation data.fst data.snd)
  have moved := weighted_sum_relabel frames (electionBlockTreeIndependentBasePrivateOwnerListing vertices permutation) labels sourceWeight targetWeight
    (fun frame => (congrArg sourceWeight (labels.left_inverse frame)).symm.trans (row (labels.forward frame)))
  have grouped : ((sigmaListing bases owners).elements.map targetWeight).sum=
      ((invariantPredicateListing vertices permutation).elements.map (fun base =>
        electionMRootedPrivateHoleMarkedMSelectedNumericBaseCount vertices permutation base*electionBlockTreeSelectedHistogramSourceOperator vertices permutation base)).sum := by
    refine (weighted_sigma_sum bases owners targetWeight).trans ?_
    apply congrArg List.sum
    apply List.map_congr_left
    intro base _
    exact (sum_map_mul_left_nat (owners base).elements (electionMRootedPrivateHoleMarkedMSelectedNumericBaseCount vertices permutation base)
      (fun owner => electionBlockTreeSelectedHistogramSourceWeight vertices permutation base
        (electionSPActualOwnerHistogramMatrix (subtypeListing vertices (fun v => ¬base.val v))
          (electionBlockTreeSelectedPrivatePermutation permutation base) (invariantSubsetPermutation permutation base) owner))).trans
      (congrArg (fun total => electionMRootedPrivateHoleMarkedMSelectedNumericBaseCount vertices permutation base*total)
        (election_block_tree_histogram_ENTIRE_ALL_private_owner_SOURCE_SUM_IS_explicit_guarded_MATRIX_operator vertices permutation base))
  exact (election_M_rooted_HOLE_ENTIRE_original_WHOLE_GRAPH_M_count_IS_genuine_fixed_HOLE_BODY_times_ALL_child_returns vertices permutation).trans
    (moved.trans grouped)

theorem election_M_rooted_HOLE_graft_ENTIRE_ALL_actual_M_marked_BASES_IS_complete_cycle_BINOMIAL_MATRIX_SOURCE_sum {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) :
    electionMRootedPrivateHoleMarkedMPrivateHistogramSourceCount vertices permutation=
      electionMRootedPrivateHoleMarkedMNumericSourceCount (actualPermutationNumericProfile vertices permutation) := by
  let weight := fun base privateProfile => electionMRootedPrivateHoleMBodyNumericCount base*
    electionBlockTreeNumericHistogramSourceOperator (vertices.elements.length-1) privateProfile base
  have invariant : ∀ a b c d,a.multiplicity=b.multiplicity→c.multiplicity=d.multiplicity→weight a c=weight b d := by
    intro a b c d bases privateInventory
    exact (congrArg (fun count => count*electionBlockTreeNumericHistogramSourceOperator (vertices.elements.length-1) c a)
      (election_M_rooted_HOLE_ENTIRE_private_BODY_M_numeric_count_inventory_invariant a b bases)).trans
      (congrArg (fun count => electionMRootedPrivateHoleMBodyNumericCount b*count)
        (election_block_tree_profiles_ENTIRE_numeric_guarded_source_operator_TWO_inventory_invariant (vertices.elements.length-1) c d a b privateInventory bases))
  have grouped := election_rmt_native_profile_ENTIRE_actual_invariant_selection_NAT_binomial_SUM vertices permutation weight invariant
  have normalized : electionMRootedPrivateHoleMarkedMPrivateHistogramSourceCount vertices permutation=
      ((invariantPredicateListing vertices permutation).elements.map (fun base =>
        weight (actualMarkedNumericProfile vertices permutation base) (actualUnmarkedNumericProfile vertices permutation base))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro base _
    exact congrArg (fun source => electionMRootedPrivateHoleMarkedMSelectedNumericBaseCount vertices permutation base*source)
      (election_block_tree_profiles_ENTIRE_selected_actual_BASE_IS_TWO_numeric_profiles vertices permutation base)
  refine normalized.trans (grouped.trans ?_)
  unfold electionMRootedPrivateHoleMarkedMNumericSourceCount
  rw [actual_permutation_numeric_profile_weight]

theorem election_M_rooted_HOLE_graft_ENTIRE_original_WHOLE_GRAPH_BLOCK_M_count_IS_complete_numeric_cycle_SOURCE_operator
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    finiteCardinality ⟨electionMRootedOriginalProtectedGraphMListing unitListing vertices permutation⟩=
      electionMRootedPrivateHoleMarkedMNumericSourceCount (actualPermutationNumericProfile vertices permutation) :=
  (election_M_rooted_HOLE_graft_ENTIRE_original_WHOLE_GRAPH_BLOCK_M_count_IS_complete_private_histogram_SOURCE_sum vertices permutation).trans
    (election_M_rooted_HOLE_graft_ENTIRE_ALL_actual_M_marked_BASES_IS_complete_cycle_BINOMIAL_MATRIX_SOURCE_sum vertices permutation)

noncomputable def electionMRootedPrivateHoleMarkedMBaseCycleCoefficient (profile : NumericCycleProfile) : Rat :=
  mkRat (electionMRootedPrivateHoleMBodyNumericCount profile : Int) (numericCycleCentralizerFactor profile)

noncomputable def electionMRootedPrivateHoleMarkedMNormalizedSourceConvolution (profile : NumericCycleProfile) : Rat :=
  ((numericCycleSelectionVectorListing profile).elements.map (fun selected=>
    electionMRootedPrivateHoleMarkedMBaseCycleCoefficient (numericCycleSelectedProfile profile selected)*
      electionBlockTreeNormalizedPrivateSourceKernel (numericCycleProfileWeight profile-1)
        (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected))).sum

theorem election_M_rooted_HOLE_graft_ENTIRE_M_marked_cycle_BINOMIAL_FULL_centralizer_cell
    (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) :
    mkRat ((electionRMTSupportCycleBinomial profile selected*
      (electionMRootedPrivateHoleMBodyNumericCount (numericCycleSelectedProfile profile selected)*
        electionBlockTreeNumericHistogramSourceOperator (numericCycleProfileWeight profile-1)
          (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected)) : Nat) : Int)
      (numericCycleCentralizerFactor profile)=
      electionMRootedPrivateHoleMarkedMBaseCycleCoefficient (numericCycleSelectedProfile profile selected)*
        electionBlockTreeNormalizedPrivateSourceKernel (numericCycleProfileWeight profile-1)
          (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected) := by
  have cell := election_full_profile_ENTIRE_binomial_centralizer_integer_cell profile selected
    (electionMRootedPrivateHoleMBodyNumericCount (numericCycleSelectedProfile profile selected) : Int)
    (electionBlockTreeNumericHistogramSourceOperator (numericCycleProfileWeight profile-1)
      (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected) : Int)
  rw [election_focus_SET_ENTIRE_binomial_nat_cast] at cell
  simpa only [electionRMTSupportCycleBinomial,electionMRootedPrivateHoleMarkedMBaseCycleCoefficient,
    electionBlockTreeNormalizedPrivateSourceKernel,Int.natCast_mul,Int.mul_assoc] using cell

theorem election_M_rooted_HOLE_graft_ENTIRE_WHOLE_BLOCK_M_SOURCE_count_FULL_normalized_convolution
    (profile : NumericCycleProfile) :
    mkRat (electionMRootedPrivateHoleMarkedMNumericSourceCount profile : Int) (numericCycleCentralizerFactor profile)=
      electionMRootedPrivateHoleMarkedMNormalizedSourceConvolution profile := by
  unfold electionMRootedPrivateHoleMarkedMNumericSourceCount electionMRootedPrivateHoleMarkedMNormalizedSourceConvolution
  rw [←sum_map_nat_cast,sum_mk_rat_common_den _ _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive profile))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  exact election_M_rooted_HOLE_graft_ENTIRE_M_marked_cycle_BINOMIAL_FULL_centralizer_cell profile selected

theorem election_M_rooted_HOLE_graft_ENTIRE_ORIGINAL_WHOLE_BLOCK_M_GRAPH_count_IS_actual_ARTICULATION_prefix_SUM
    (profile : NumericCycleProfile) :
    mkRat (electionMRootedPrivateHoleMarkedMNumericSourceCount profile : Int) (numericCycleCentralizerFactor profile)=
      ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
        electionMRootedPrivateHoleMarkedMBaseCycleCoefficient (numericCycleSelectedProfile profile selected)*
          electionRationalCycleGet (electionRationalCyclePrefixProduct (numericCycleProfileWeight profile)
            (electionBlockTreeActualRootedArticulationSource (numericCycleProfileWeight profile))
            (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile selected))) (unrestrictedCycleProfileWord profile))).sum := by
  rw [election_M_rooted_HOLE_graft_ENTIRE_WHOLE_BLOCK_M_SOURCE_count_FULL_normalized_convolution]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  exact congrArg (fun value => electionMRootedPrivateHoleMarkedMBaseCycleCoefficient (numericCycleSelectedProfile profile selected)*value)
    (election_block_substitution_ENTIRE_ACTUAL_selected_BASE_get_IS_WHOLE_normalized_private_KERNEL
      (numericCycleProfileWeight profile) profile (Nat.le_refl _) selected).symm


theorem election_M_rooted_HOLE_graft_ENTIRE_original_M_BLOCK_coefficient_inventory_invariant
    (first second : NumericCycleProfile) (same : first.multiplicity=second.multiplicity) :
    electionMRootedPrivateHoleMarkedMBaseCycleCoefficient first=electionMRootedPrivateHoleMarkedMBaseCycleCoefficient second := by
  unfold electionMRootedPrivateHoleMarkedMBaseCycleCoefficient
  rw [election_M_rooted_HOLE_ENTIRE_private_BODY_M_numeric_count_inventory_invariant first second same,
    numeric_centralizer_factor_profile_invariant first second same]

noncomputable def electionMRootedPrivateHoleMarkedMBaseWordCoefficient (word : List Nat) : Rat :=
  if positive : ∀ length,length∈word→0<length then
    electionMRootedPrivateHoleMarkedMBaseCycleCoefficient (standaloneUnlabeledWordProfile word positive) else 0

theorem election_M_rooted_HOLE_graft_ENTIRE_original_M_BLOCK_word_coefficient (profile : NumericCycleProfile) :
    electionMRootedPrivateHoleMarkedMBaseWordCoefficient (unrestrictedCycleProfileWord profile)=
      electionMRootedPrivateHoleMarkedMBaseCycleCoefficient profile := by
  unfold electionMRootedPrivateHoleMarkedMBaseWordCoefficient
  rw [dite_eq_left (unrestricted_profile_word_positive profile)]
  apply election_M_rooted_HOLE_graft_ENTIRE_original_M_BLOCK_coefficient_inventory_invariant
  funext length
  exact unrestricted_profile_word_multiplicity profile length

noncomputable def electionMRootedPrivateHoleMarkedMBaseSpecificationDictionary (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleClean bound ((electionRationalCycleCompleteKeys bound).map
    (fun word=>(word,electionMRootedPrivateHoleMarkedMBaseWordCoefficient word)))

theorem election_M_rooted_HOLE_graft_ENTIRE_actual_M_SOURCE_COMPOSE_all_outer_keys
    (bound : Nat) (profile : NumericCycleProfile) (bounded : numericCycleProfileWeight profile≤bound) :
    electionRationalCycleGet (electionRationalCycleCompose bound
      (electionMRootedPrivateHoleMarkedMBaseSpecificationDictionary bound) (electionBlockTreeActualRootedArticulationSource bound))
      (unrestrictedCycleProfileWord profile)=
      ((electionRationalCycleCompleteKeys bound).map (fun word => electionMRootedPrivateHoleMarkedMBaseWordCoefficient word*
        electionRationalCycleGet (electionRationalCyclePrefixProduct bound (electionBlockTreeActualRootedArticulationSource bound) word)
          (unrestrictedCycleProfileWord profile))).sum := by
  rw [election_rational_cycle_ENTIRE_source_compose_FULL_get,
    ite_eq_left (show (unrestrictedCycleProfileWord profile).sum≤bound by rw [unrestricted_profile_word_weight];exact bounded)]
  unfold electionMRootedPrivateHoleMarkedMBaseSpecificationDictionary
  rw [election_rational_cycle_ENTIRE_clean_observation]
  unfold electionRationalCycleObservation
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro word member
  have within := ((election_rational_cycle_ENTIRE_complete_keys_support bound word).mp member).1
  change electionMRootedPrivateHoleMarkedMBaseWordCoefficient word*(if word.sum≤bound then _ else 0)=_
  rw [ite_eq_left within]

theorem election_M_rooted_HOLE_graft_ENTIRE_WHOLE_original_MARKED_BLOCK_M_graph_count_IS_actual_SOURCE_COMPOSE
    (profile : NumericCycleProfile) :
    electionRationalCycleGet (electionRationalCycleCompose (numericCycleProfileWeight profile)
      (electionMRootedPrivateHoleMarkedMBaseSpecificationDictionary (numericCycleProfileWeight profile))
      (electionBlockTreeActualRootedArticulationSource (numericCycleProfileWeight profile))) (unrestrictedCycleProfileWord profile)=
      mkRat (electionMRootedPrivateHoleMarkedMNumericSourceCount profile : Int) (numericCycleCentralizerFactor profile) := by
  let bound := numericCycleProfileWeight profile
  let weight := fun word => electionMRootedPrivateHoleMarkedMBaseWordCoefficient word*
    electionRationalCycleGet (electionRationalCyclePrefixProduct bound (electionBlockTreeActualRootedArticulationSource bound) word)
      (unrestrictedCycleProfileWord profile)
  rw [election_M_rooted_HOLE_graft_ENTIRE_actual_M_SOURCE_COMPOSE_all_outer_keys bound profile (Nat.le_refl _)]
  change ((electionRationalCycleCompleteKeys bound).map weight).sum=_
  have extend := election_rational_ENTIRE_sum_complete_superset
    (standaloneUnlabeledMsSubs (unrestrictedCycleProfileWord profile)) (electionRationalCycleCompleteKeys bound)
    (standalone_unlabeled_ms_subs_nodup _) (election_rational_cycle_ENTIRE_complete_keys_unique bound)
    (election_block_substitution_ENTIRE_all_original_BASE_subwords_IN_complete_outer_keys bound profile (Nat.le_refl _)) weight
    (by
      intro word member outside
      change electionMRootedPrivateHoleMarkedMBaseWordCoefficient word*_=0
      rw [election_block_substitution_ENTIRE_actual_SOURCE_outer_extra_keys_ZERO bound profile word member outside,Rat.mul_zero])
  rw [←extend,election_cycle_word_ENTIRE_numeric_selection_rational,
    election_full_profile_ENTIRE_rational_selection_sum_listing]
  rw [election_M_rooted_HOLE_graft_ENTIRE_ORIGINAL_WHOLE_BLOCK_M_GRAPH_count_IS_actual_ARTICULATION_prefix_SUM]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  change electionMRootedPrivateHoleMarkedMBaseWordCoefficient (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile selected))*_=_
  rw [election_M_rooted_HOLE_graft_ENTIRE_original_M_BLOCK_word_coefficient]
  rfl




theorem election_M_rooted_HOLE_graft_ENTIRE_actual_ARTICULATION_COMPOSE_getter_IS_FULL_original_WHOLE_GRAPH_BLOCK_M_count
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    electionRationalCycleGet (electionRationalCycleCompose vertices.elements.length
      (electionMRootedPrivateHoleMarkedMBaseSpecificationDictionary vertices.elements.length)
      (electionBlockTreeActualRootedArticulationSource vertices.elements.length))
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
      mkRat (finiteCardinality ⟨electionMRootedOriginalProtectedGraphMListing unitListing vertices permutation⟩ : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) := by
  rw [election_M_rooted_HOLE_graft_ENTIRE_original_WHOLE_GRAPH_BLOCK_M_count_IS_complete_numeric_cycle_SOURCE_operator]
  have counted:=election_M_rooted_HOLE_graft_ENTIRE_WHOLE_original_MARKED_BLOCK_M_graph_count_IS_actual_SOURCE_COMPOSE
    (actualPermutationNumericProfile vertices permutation)
  rw [actual_permutation_numeric_profile_weight] at counted
  exact counted

theorem election_M_rooted_HOLE_graft_ENTIRE_actual_ARTICULATION_COMPOSE_native_INTEGER_IS_ENTIRE_original_WHOLE_GRAPH_BLOCK_M_count
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    (electionRationalCycleGet (electionRationalCycleCompose vertices.elements.length
      (electionMRootedPrivateHoleMarkedMBaseSpecificationDictionary vertices.elements.length)
      (electionBlockTreeActualRootedArticulationSource vertices.elements.length))
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))*
      (electionSourceCycleCentralizer (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)) : Rat)).floor.toNat=
      finiteCardinality ⟨electionMRootedOriginalProtectedGraphMListing unitListing vertices permutation⟩ := by
  rw [election_M_rooted_HOLE_graft_ENTIRE_actual_ARTICULATION_COMPOSE_getter_IS_FULL_original_WHOLE_GRAPH_BLOCK_M_count,
    election_source_cycle_centralizer_ENTIRE_numeric_profile,
    election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),
    Rat.floor_intCast,Int.toNat_natCast]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_M_rooted_HOLE_cutoff_ENTIRE_WHOLE_original_population_coefficient_IS_actual_ARTICULATION_prefix_SUM_ALL_global_N
    (bound : Nat) (profile : NumericCycleProfile)
    (bounded : numericCycleProfileWeight profile≤bound) :
    mkRat (electionMRootedPrivateHoleMarkedMNumericSourceCount profile : Int) (numericCycleCentralizerFactor profile)=
      ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
        electionMRootedPrivateHoleMarkedMBaseCycleCoefficient (numericCycleSelectedProfile profile selected)*
          electionRationalCycleGet (electionRationalCyclePrefixProduct bound
            (electionBlockTreeActualRootedArticulationSource bound)
            (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile selected))) (unrestrictedCycleProfileWord profile))).sum := by
  rw [election_M_rooted_HOLE_graft_ENTIRE_WHOLE_BLOCK_M_SOURCE_count_FULL_normalized_convolution]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  apply congrArg (fun value => electionMRootedPrivateHoleMarkedMBaseCycleCoefficient (numericCycleSelectedProfile profile selected)*value)
  exact ((election_block_substitution_ENTIRE_ACTUAL_selected_BASE_get_IS_WHOLE_normalized_private_KERNEL
    bound profile bounded selected).trans
      (election_network_cutoff_ENTIRE_EVERY_selected_BASE_WHOLE_private_KERNEL_STABLE profile selected bound bounded)).symm

theorem election_M_rooted_HOLE_cutoff_ENTIRE_WHOLE_original_BODY_CHILD_population_IS_actual_SOURCE_COMPOSE_ALL_global_N
    (bound : Nat) (profile : NumericCycleProfile)
    (bounded : numericCycleProfileWeight profile≤bound) :
    electionRationalCycleGet (electionRationalCycleCompose bound
      (electionMRootedPrivateHoleMarkedMBaseSpecificationDictionary bound)
      (electionBlockTreeActualRootedArticulationSource bound)) (unrestrictedCycleProfileWord profile)=
      mkRat (electionMRootedPrivateHoleMarkedMNumericSourceCount profile : Int) (numericCycleCentralizerFactor profile) := by
  let weight := fun word => electionMRootedPrivateHoleMarkedMBaseWordCoefficient word*
    electionRationalCycleGet (electionRationalCyclePrefixProduct bound (electionBlockTreeActualRootedArticulationSource bound) word)
      (unrestrictedCycleProfileWord profile)
  rw [election_M_rooted_HOLE_graft_ENTIRE_actual_M_SOURCE_COMPOSE_all_outer_keys bound profile bounded]
  change ((electionRationalCycleCompleteKeys bound).map weight).sum=_
  have extend := election_rational_ENTIRE_sum_complete_superset
    (standaloneUnlabeledMsSubs (unrestrictedCycleProfileWord profile)) (electionRationalCycleCompleteKeys bound)
    (standalone_unlabeled_ms_subs_nodup _) (election_rational_cycle_ENTIRE_complete_keys_unique bound)
    (election_block_substitution_ENTIRE_all_original_BASE_subwords_IN_complete_outer_keys bound profile bounded) weight
    (by
      intro word member outside
      change electionMRootedPrivateHoleMarkedMBaseWordCoefficient word*_=0
      rw [election_block_substitution_ENTIRE_actual_SOURCE_outer_extra_keys_ZERO bound profile word member outside,Rat.mul_zero])
  rw [←extend,election_cycle_word_ENTIRE_numeric_selection_rational,
    election_full_profile_ENTIRE_rational_selection_sum_listing]
  rw [election_M_rooted_HOLE_cutoff_ENTIRE_WHOLE_original_population_coefficient_IS_actual_ARTICULATION_prefix_SUM_ALL_global_N bound profile bounded]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  change electionMRootedPrivateHoleMarkedMBaseWordCoefficient (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile selected))*_= _
  rw [election_M_rooted_HOLE_graft_ENTIRE_original_M_BLOCK_word_coefficient]
  rfl

theorem election_M_rooted_HOLE_ENTIRE_actual_ARTICULATION_COMPOSE_getter_IS_FULL_original_WHOLE_GRAPH_M_count_ALL_global_N
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (bound : Nat)
    (within : vertices.elements.length≤bound) :
    electionRationalCycleGet (electionRationalCycleCompose bound
      (electionMRootedPrivateHoleMarkedMBaseSpecificationDictionary bound)
      (electionBlockTreeActualRootedArticulationSource bound))
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
      mkRat (finiteCardinality ⟨electionMRootedOriginalProtectedGraphMListing unitListing vertices permutation⟩ : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) := by
  rw [election_M_rooted_HOLE_graft_ENTIRE_original_WHOLE_GRAPH_BLOCK_M_count_IS_complete_numeric_cycle_SOURCE_operator]
  exact election_M_rooted_HOLE_cutoff_ENTIRE_WHOLE_original_BODY_CHILD_population_IS_actual_SOURCE_COMPOSE_ALL_global_N
    bound (actualPermutationNumericProfile vertices permutation) (by rw [actual_permutation_numeric_profile_weight];exact within)

theorem election_M_rooted_HOLE_ENTIRE_original_BODY_M_specification_has_FULL_canonical_source_alphabet
    (bound : Nat) : ElectionAVNetworkCycleTableCanonical bound (electionMRootedPrivateHoleMarkedMBaseSpecificationDictionary bound) := by
  change ElectionAVNetworkCycleTableCanonical bound (electionRMTNativeIndexComponent bound electionMRootedPrivateHoleMBodyNumericCount)
  exact ⟨election_rmt_sparse_ENTIRE_native_component_unique _ _,election_rmt_sparse_ENTIRE_native_component_ordered _ _,
    election_rmt_sparse_ENTIRE_native_component_positive_keys _ _,election_rational_cycle_ENTIRE_clean_bounded _ _⟩

theorem election_M_rooted_HOLE_ENTIRE_original_BODY_M_specification_ALL_numeric_getters
    (bound : Nat) (profile : NumericCycleProfile) :
    electionRationalCycleGet (electionMRootedPrivateHoleMarkedMBaseSpecificationDictionary bound) (unrestrictedCycleProfileWord profile)=
      if numericCycleProfileWeight profile≤bound then mkRat (electionMRootedPrivateHoleMBodyNumericCount profile : Int)
        (numericCycleCentralizerFactor profile) else 0 := by
  exact election_rmt_sparse_ENTIRE_native_component_ALL_profile_getter bound electionMRootedPrivateHoleMBodyNumericCount
    election_M_rooted_HOLE_ENTIRE_private_BODY_M_numeric_count_inventory_invariant profile


theorem election_M_rooted_ordinary_cutoff_ENTIRE_WHOLE_original_population_coefficient_IS_actual_ARTICULATION_prefix_SUM_ALL_global_N
    (bound : Nat) (profile : NumericCycleProfile)
    (bounded : numericCycleProfileWeight profile≤bound) :
    mkRat (electionMRootedMarkedMNumericSourceCount profile : Int) (numericCycleCentralizerFactor profile)=
      ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
        electionMRootedMarkedMBaseCycleCoefficient (numericCycleSelectedProfile profile selected)*
          electionRationalCycleGet (electionRationalCyclePrefixProduct bound
            (electionBlockTreeActualRootedArticulationSource bound)
            (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile selected))) (unrestrictedCycleProfileWord profile))).sum := by
  rw [election_M_rooted_graft_ENTIRE_WHOLE_BLOCK_M_SOURCE_count_FULL_normalized_convolution]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  apply congrArg (fun value => electionMRootedMarkedMBaseCycleCoefficient (numericCycleSelectedProfile profile selected)*value)
  exact ((election_block_substitution_ENTIRE_ACTUAL_selected_BASE_get_IS_WHOLE_normalized_private_KERNEL
    bound profile bounded selected).trans
      (election_network_cutoff_ENTIRE_EVERY_selected_BASE_WHOLE_private_KERNEL_STABLE profile selected bound bounded)).symm

theorem election_M_rooted_ordinary_cutoff_ENTIRE_WHOLE_original_BODY_CHILD_population_IS_actual_SOURCE_COMPOSE_ALL_global_N
    (bound : Nat) (profile : NumericCycleProfile)
    (bounded : numericCycleProfileWeight profile≤bound) :
    electionRationalCycleGet (electionRationalCycleCompose bound
      (electionMRootedMarkedMBaseSpecificationDictionary bound)
      (electionBlockTreeActualRootedArticulationSource bound)) (unrestrictedCycleProfileWord profile)=
      mkRat (electionMRootedMarkedMNumericSourceCount profile : Int) (numericCycleCentralizerFactor profile) := by
  let weight := fun word => electionMRootedMarkedMBaseWordCoefficient word*
    electionRationalCycleGet (electionRationalCyclePrefixProduct bound (electionBlockTreeActualRootedArticulationSource bound) word)
      (unrestrictedCycleProfileWord profile)
  rw [election_M_rooted_graft_ENTIRE_actual_M_SOURCE_COMPOSE_all_outer_keys bound profile bounded]
  change ((electionRationalCycleCompleteKeys bound).map weight).sum=_
  have extend := election_rational_ENTIRE_sum_complete_superset
    (standaloneUnlabeledMsSubs (unrestrictedCycleProfileWord profile)) (electionRationalCycleCompleteKeys bound)
    (standalone_unlabeled_ms_subs_nodup _) (election_rational_cycle_ENTIRE_complete_keys_unique bound)
    (election_block_substitution_ENTIRE_all_original_BASE_subwords_IN_complete_outer_keys bound profile bounded) weight
    (by
      intro word member outside
      change electionMRootedMarkedMBaseWordCoefficient word*_=0
      rw [election_block_substitution_ENTIRE_actual_SOURCE_outer_extra_keys_ZERO bound profile word member outside,Rat.mul_zero])
  rw [←extend,election_cycle_word_ENTIRE_numeric_selection_rational,
    election_full_profile_ENTIRE_rational_selection_sum_listing]
  rw [election_M_rooted_ordinary_cutoff_ENTIRE_WHOLE_original_population_coefficient_IS_actual_ARTICULATION_prefix_SUM_ALL_global_N bound profile bounded]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  change electionMRootedMarkedMBaseWordCoefficient (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile selected))*_= _
  rw [election_M_rooted_graft_ENTIRE_original_M_BLOCK_word_coefficient]
  rfl


/-- Full original body-count specification; equality to literal PGOOD
and exchange production remains a separate mathematical obligation. -/
noncomputable def electionMRootedWholeCountSpecificationSource (pointed : Bool) (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleCompose bound
    (if pointed then electionMRootedPrivateHoleMarkedMBaseSpecificationDictionary bound else electionMRootedMarkedMBaseSpecificationDictionary bound)
    (electionBlockTreeActualRootedArticulationSource bound)

noncomputable def electionMRootedWholeNumericSourceCount (pointed : Bool) (profile : NumericCycleProfile) : Nat :=
  if pointed then electionMRootedPrivateHoleMarkedMNumericSourceCount profile else electionMRootedMarkedMNumericSourceCount profile

/-- COMPLETE ALL-order/ALL-N original WHOLE graph/M count in BOTH
ordinary/protected-hole specification source columns, including overflow ZERO. -/
theorem election_M_source_ENTIRE_original_WHOLE_count_SPECIFICATION_BOTH_columns_ALL_profile_getters_ARE_full_original_GRAPH_counts_EVERY_N
    (pointed : Bool) (bound : Nat) (profile : NumericCycleProfile) :
    electionRationalCycleGet (electionMRootedWholeCountSpecificationSource pointed bound) (unrestrictedCycleProfileWord profile)=
      if numericCycleProfileWeight profile≤bound then
        mkRat (electionMRootedWholeNumericSourceCount pointed profile : Int) (numericCycleCentralizerFactor profile) else 0 := by
  by_cases within : numericCycleProfileWeight profile≤bound
  · rw [ite_eq_left within]
    cases pointed
    · exact election_M_rooted_ordinary_cutoff_ENTIRE_WHOLE_original_BODY_CHILD_population_IS_actual_SOURCE_COMPOSE_ALL_global_N bound profile within
    · exact election_M_rooted_HOLE_cutoff_ENTIRE_WHOLE_original_BODY_CHILD_population_IS_actual_SOURCE_COMPOSE_ALL_global_N bound profile within
  · rw [ite_eq_right within]
    have above : bound<(unrestrictedCycleProfileWord profile).sum:=by rw [unrestricted_profile_word_weight];omega
    exact election_BC_mirror_ENTIRE_BOUNDED_source_GETTER_above_cutoff_ZERO bound _
      (election_rational_cycle_ENTIRE_compose_unique bound _ _) (election_rational_cycle_ENTIRE_clean_bounded bound _) _ above

/-- BOTH source counters count the actual original WHOLE graph/block/RM
stock, with independent complete physical child allocations and pins. -/
theorem election_M_source_ENTIRE_BOTH_original_WHOLE_count_SPECIFICATION_numeric_counters_ARE_FULL_original_PHYSICAL_GRAPH_counts
    (pointed : Bool) {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) :
    electionMRootedWholeNumericSourceCount pointed (actualPermutationNumericProfile vertices permutation)=
      if pointed then finiteCardinality ⟨electionMRootedOriginalProtectedGraphMListing unitListing vertices permutation⟩
      else finiteCardinality ⟨electionMRootedOriginalFixedMarkedGraphMListing vertices permutation⟩ := by
  cases pointed
  · exact (election_M_rooted_graft_ENTIRE_original_WHOLE_GRAPH_BLOCK_M_count_IS_complete_numeric_cycle_SOURCE_operator vertices permutation).symm
  · exact (election_M_rooted_HOLE_graft_ENTIRE_original_WHOLE_GRAPH_BLOCK_M_count_IS_complete_numeric_cycle_SOURCE_operator vertices permutation).symm

/-- Genuine original WHOLE M count specification and ONE final native extraction count BOTH
ENTIRE original ordinary/protected-hole graph/M populations for EVERY N,
including zero/overflow. Original graph domains and hole pins stay intact. -/
theorem election_M_source_ENTIRE_original_WHOLE_count_SPECIFICATION_BOTH_columns_native_INTEGER_FULL_original_GRAPH_counts_EVERY_N
    (pointed : Bool) {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (bound : Nat) :
    (electionRationalCycleGet (electionMRootedWholeCountSpecificationSource pointed bound)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))*
      (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation) : Rat)).floor.toNat=
      if vertices.elements.length≤bound then
        (if pointed then finiteCardinality ⟨electionMRootedOriginalProtectedGraphMListing unitListing vertices permutation⟩
         else finiteCardinality ⟨electionMRootedOriginalFixedMarkedGraphMListing vertices permutation⟩) else 0 := by
  rw [election_M_source_ENTIRE_original_WHOLE_count_SPECIFICATION_BOTH_columns_ALL_profile_getters_ARE_full_original_GRAPH_counts_EVERY_N,
    actual_permutation_numeric_profile_weight]
  by_cases within : vertices.elements.length≤bound
  · simp only [ite_eq_left within]
    rw [election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),
      Rat.floor_intCast,Int.toNat_natCast]
    exact election_M_source_ENTIRE_BOTH_original_WHOLE_count_SPECIFICATION_numeric_counters_ARE_FULL_original_PHYSICAL_GRAPH_counts pointed vertices permutation
  · simp only [ite_eq_right within,Rat.zero_mul]
    rfl


end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Exact original body equality keeps EVERY physical vertex of the
actual unordered M mark; neither orientation nor a Q reference is added. -/
theorem election_M_rooted_graft_ENTIRE_fixed_GRAPH_equality_keeps_EVERY_actual_M_member
    {V : Type} (permutation : LabelIso V V) {first last : ElectionRMTOriginalPhysicalFixedGraph permutation}
    (same : first=last) (mark : ElectionRMTActualFixedM (electionRMTOriginalPhysicalFixedGraphIso permutation first)) :
    let moved:=(fiberEqualityLabels (fun graph=>ElectionRMTActualFixedM (electionRMTOriginalPhysicalFixedGraphIso permutation graph)) same).forward mark
    ∀ v : V,ElectionRMGraftActualMultiedgeHasVertex moved.val v ↔ ElectionRMGraftActualMultiedgeHasVertex mark.val v := by
  cases same
  exact fun _=>Iff.rfl

/-- Both inverses relate the actual independent whole physical graft
allocation to the full original graph/block/unordered M data. -/
theorem election_M_rooted_graft_ENTIRE_independent_WHOLE_original_GRAPH_BLOCK_M_BOTH_inverses
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    (∀ source,(electionMRootedWholeOriginalFixedMarkedMSourceLabels vertices permutation).backward
      ((electionMRootedWholeOriginalFixedMarkedMSourceLabels vertices permutation).forward source)=source) ∧
    ∀ graph,(electionMRootedWholeOriginalFixedMarkedMSourceLabels vertices permutation).forward
      ((electionMRootedWholeOriginalFixedMarkedMSourceLabels vertices permutation).backward graph)=graph :=
  ⟨(electionMRootedWholeOriginalFixedMarkedMSourceLabels vertices permutation).left_inverse,
    (electionMRootedWholeOriginalFixedMarkedMSourceLabels vertices permutation).right_inverse⟩

/-- The independent compiler keeps the complete graph, actual support
block and every physical vertex of the original unordered M mark. -/
theorem election_M_rooted_graft_ENTIRE_independent_compile_preserves_WHOLE_GRAPH_actual_BLOCK_and_EVERY_M_vertex
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V)
    (source : ElectionMRootedIndependentFixedMarkedMSource vertices permutation) :
    let target:=(electionMRootedWholeOriginalFixedMarkedMSourceLabels vertices permutation).forward source
    target.fst.val.fst.val=electionBlockTreePhysicalGraftGraph source.fst.fst.physical source.fst.snd.val ∧
    target.fst.val.snd.val=source.fst.fst.physical.base ∧
    ∀ v : {v : V // source.fst.fst.physical.base v},
      ElectionRMGraftActualMultiedgeHasVertex target.snd.val v ↔ ElectionRMGraftActualMultiedgeHasVertex source.snd.val v := by
  refine ⟨rfl,rfl,?_⟩
  exact election_M_rooted_graft_ENTIRE_fixed_GRAPH_equality_keeps_EVERY_actual_M_member _
    (election_ring_rooted_graft_ENTIRE_independent_base_IS_same_original_induced_fixed_GRAPH vertices permutation source.fst) source.snd

/-- The original protected compiler retains the same physical M mark
and whole graph/block coordinates, with its intrinsic guard domain. -/
theorem election_M_rooted_HOLE_ENTIRE_independent_compile_preserves_WHOLE_GRAPH_actual_BLOCK_and_EVERY_M_vertex
    {P U : Type} (guards : FiniteListing P) (vertices : FiniteListing U) (permutation : LabelIso U U)
    (source : ElectionMRootedIndependentProtectedGraphMSource guards vertices permutation) :
    let target:=electionMRootedIndependentProtectedGraphMCompile guards vertices permutation source
    target.val.fst.val.fst.val=electionBlockTreePhysicalGraftGraph source.val.fst.fst.physical source.val.fst.snd.val ∧
    target.val.fst.val.snd.val=source.val.fst.fst.physical.base ∧
    ∀ v : {v : Sum P U // source.val.fst.fst.physical.base v},
      ElectionRMGraftActualMultiedgeHasVertex target.val.snd.val v ↔ ElectionRMGraftActualMultiedgeHasVertex source.val.snd.val v := by
  exact election_M_rooted_graft_ENTIRE_independent_compile_preserves_WHOLE_GRAPH_actual_BLOCK_and_EVERY_M_vertex
    (sumListing guards vertices) (electionNetworkProtectedAction permutation) source.val

/-- Both whole graph/body/complete-child allocation inverses hold over
all original protected M data, before taking any cardinality. -/
theorem election_M_rooted_HOLE_ENTIRE_original_WHOLE_GRAPH_BODY_M_complete_CHILD_allocation_BOTH_inverses
    {P U : Type} (guards : FiniteListing P) (vertices : FiniteListing U) (permutation : LabelIso U U) :
    (∀ graph,(electionMRootedOriginalProtectedGraphMBodyChildLabels guards vertices permutation).backward
      ((electionMRootedOriginalProtectedGraphMBodyChildLabels guards vertices permutation).forward graph)=graph) ∧
    ∀ source,(electionMRootedOriginalProtectedGraphMBodyChildLabels guards vertices permutation).forward
      ((electionMRootedOriginalProtectedGraphMBodyChildLabels guards vertices permutation).backward source)=source :=
  ⟨(electionMRootedOriginalProtectedGraphMBodyChildLabels guards vertices permutation).left_inverse,
    (electionMRootedOriginalProtectedGraphMBodyChildLabels guards vertices permutation).right_inverse⟩

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Raw connected support and genuine incoming/outgoing pole access
force an actual directed pole route, before any completion is added. -/
theorem election_M_source_ENTIRE_raw_connected_child_WITH_genuine_pole_access_HAS_actual_directed_pole_route
    {V : Type} (child : V→V→Prop) (first second : V)
    (connected : Reach (UndirectedSupport child) first second)
    (fromPole : ∀ v,Reach child first v ∨ Reach child second v)
    (to : ∀ v,Reach child v first ∨ Reach child v second) :
    Reach child first second ∨ Reach child second first := by
  apply Classical.byContradiction
  intro absent
  have noForward : ¬Reach child first second:=fun path=>absent (Or.inl path)
  have noBackward : ¬Reach child second first:=fun path=>absent (Or.inr path)
  have back (v : V) (forward : Reach child first v) : Reach child v first := by
    rcases to v with path|path
    · exact path
    · exact False.elim (noForward (reach_trans forward path))
  have step (a b : V) (edge : UndirectedSupport child a b) (forward : Reach child first a) : Reach child first b := by
    rcases edge.2 with arc|arc
    · exact .tail forward arc
    · rcases fromPole b with path|path
      · exact path
      · exact False.elim (noBackward (reach_trans (.tail path arc) (back a forward)))
  have whole : ∀ v,Reach (UndirectedSupport child) first v→Reach child first v := by
    intro v path
    induction path with
    | refl=>exact .refl
    | @tail before after prior edge ih=>exact step before after edge ih
  exact noForward (whole second connected)

/-- EVERY actual physical parallel child of an original strong parent
has a raw pole route. The complete original support domain supplies the
connected raw child; no accepted-child or reference flag is assumed. -/
theorem election_M_source_ENTIRE_actual_parallel_child_HAS_directed_pole_route_without_real_Q
    {U : Type} (data : ElectionPhysicalParallelData U)
    (domain : ElectionPhysicalTwoTerminalDomain (electionPhysicalParallelAssemble data))
    (strong : Strong (electionPhysicalParallelAssemble data)) (C : Quotient data.partition) :
    Reach (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1) ∨
      Reach (electionPhysicalParallelLocalBranch data C) (Sum.inl 1) (Sum.inl 0) := by
  exact election_M_source_ENTIRE_raw_connected_child_WITH_genuine_pole_access_HAS_actual_directed_pole_route _ _ _
    (election_physical_child_ENTIRE_domain_raw_connected data domain C _ _)
    (election_factor_ENTIRE_original_STRONG_DERIVES_raw_child_FROM_pole _ _ _
      (election_physical_parallel_ENTIRE_branch_embedding_injective data.partition C) _ _
      (election_factor_ENTIRE_actual_parallel_INCOMING_incidence data C) strong)
    (election_factor_ENTIRE_original_STRONG_DERIVES_raw_child_TO_pole _ _ _
      (election_physical_parallel_ENTIRE_branch_embedding_injective data.partition C) _ _
      (election_factor_ENTIRE_actual_parallel_OUTGOING_incidence data C) strong)

/-- Another actual deletion class gives a genuine exterior route for
this child. Every physical vertex of that class avoids the retained child. -/
theorem election_M_source_ENTIRE_another_actual_parallel_class_DERIVES_nonempty_exterior_flags
    {U : Type} (data : ElectionPhysicalParallelData U)
    (domain : ElectionPhysicalTwoTerminalDomain (electionPhysicalParallelAssemble data))
    (strong : Strong (electionPhysicalParallelAssemble data))
    (C D : Quotient data.partition) (different : D≠C) :
    (electionOriginalParallelFactorExteriorFlags data C).1=true ∨
      (electionOriginalParallelFactorExteriorFlags data C).2=true := by
  let embedC:=electionPhysicalParallelBranchEmbedding data.partition C
  let embedD:=electionPhysicalParallelBranchEmbedding data.partition D
  have outside (v : Sum (Fin 2) (PartitionBlock data.partition D)) :
      electionOriginalTwoBoundaryExterior embedC (Sum.inl 0) (Sum.inl 1) (embedD v) := by
    cases v with
    | inl pole=>
      rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    | inr v=>
      apply Or.inr;apply Or.inr
      rintro ⟨w,same⟩
      cases w with
      | inl pole=>cases same
      | inr w=>
        have equal : w.val=v.val:=Sum.inr.inj same
        exact different (w.property.symm.trans ((congrArg (Quotient.mk data.partition) equal).trans v.property)).symm
  have lift (first last : Fin 2) (path : Reach (electionPhysicalParallelLocalBranch data D) (Sum.inl first) (Sum.inl last)) :
      electionOriginalTwoBoundaryRoute (electionPhysicalParallelAssemble data) embedC (Sum.inl 0) (Sum.inl 1) (Sum.inl first) (Sum.inl last) := by
    exact reach_map embedD (fun a b edge=>⟨outside a,outside b,
      ((election_physical_child_ENTIRE_actual_local_restriction data D a b).mp edge).1⟩) path
  rcases election_M_source_ENTIRE_actual_parallel_child_HAS_directed_pole_route_without_real_Q data domain strong D with forward|backward
  · apply Or.inl
    exact decide_eq_true (lift 0 1 forward)
  · apply Or.inr
    exact decide_eq_true (lift 1 0 backward)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_M_source_ENTIRE_original_child_exterior_completion_ACCEPTED_from_genuine_exterior_route {U : Type}
    (vertices : FiniteListing U) (data : ElectionPhysicalParallelData U)
    (accepted : ElectionOriginalProperBlockCondition (electionPhysicalParallelAssemble data))
    (C : Quotient data.partition)
    (actualRoute : (electionOriginalParallelFactorExteriorFlags data C).1=true ∨ (electionOriginalParallelFactorExteriorFlags data C).2=true) :
    ElectionOriginalProperBlockCondition (electionOriginalParallelFactorExteriorCompletion data C) := by
  let parent := electionPhysicalParallelAssemble data
  let child := electionPhysicalParallelLocalBranch data C
  let embed := electionPhysicalParallelBranchEmbedding data.partition C
  let first : Sum (Fin 2) (PartitionBlock data.partition C) := Sum.inl 0
  let second : Sum (Fin 2) (PartitionBlock data.partition C) := Sum.inl 1
  let flags := electionOriginalParallelFactorExteriorFlags data C
  have injective := election_physical_parallel_ENTIRE_branch_embedding_injective data.partition C
  have edges : ∀ a b,child a b→parent (embed a) (embed b) := by
    intro a b edge
    exact ((election_physical_child_ENTIRE_actual_local_restriction data C a b).mp edge).1
  have outgoing := election_factor_ENTIRE_actual_parallel_OUTGOING_incidence data C
  have incoming := election_factor_ENTIRE_actual_parallel_INCOMING_incidence data C
  have forwardSound : flags.1=true→electionOriginalTwoBoundaryRoute parent embed first second first second :=
    fun yes => of_decide_eq_true yes
  have backwardSound : flags.2=true→electionOriginalTwoBoundaryRoute parent embed first second second first :=
    fun yes => of_decide_eq_true yes
  have forwardComplete : electionOriginalTwoBoundaryRoute parent embed first second first second→flags.1=true :=
    fun route => decide_eq_true route
  have backwardComplete : electionOriginalTwoBoundaryRoute parent embed first second second first→flags.2=true :=
    fun route => decide_eq_true route
  have strong : Strong (electionOriginalPoleClosure child first second flags.1 flags.2) :=
    election_factor_ENTIRE_original_STRONG_PROJECTS_TO_WHOLE_completed_child parent child embed injective first second outgoing incoming flags.1 flags.2 forwardComplete backwardComplete accepted.1.2.1
  have toPole := election_factor_ENTIRE_original_STRONG_DERIVES_raw_child_TO_pole parent child embed injective first second outgoing accepted.1.2.1
  have nonempty := actualRoute
  have loopless : Loopless (electionOriginalPoleClosure child first second flags.1 flags.2) := by
    intro v edge
    rcases edge with old | added | added
    · exact election_physical_parallel_ENTIRE_local_loopless data C v old
    · have same : first=second := added.2.1.symm.trans added.2.2
      have values := congrArg Fin.val (Sum.inl.inj same)
      omega
    · have same : first=second := added.2.2.symm.trans added.2.1
      have values := congrArg Fin.val (Sum.inl.inj same)
      omega
  have robust : RobustSupport (electionOriginalPoleClosure child first second flags.1 flags.2) (fun _ => True) := by
    unfold RobustSupport
    rw [election_factor_ENTIRE_nonempty_completion_SAME_bidirected_SUPPORT child first second flags.1 flags.2 nonempty]
    exact election_physical_child_ENTIRE_augmented_robust data accepted.1.2.2.1 C
  refine ⟨⟨loopless,strong,robust,?_⟩,first,second,?_⟩
  · intro root
    let childListing := sumListing (finListing 2) (partitionBlockListing vertices data.partition C)
    apply (finite_collapse_iff_hu childListing.elements childListing.complete (strong root)).mpr
    exact election_factor_ENTIRE_WHOLE_original_parent_HU_TO_actual_closed_child_HU (sumListing (finListing 2) vertices)
      parent child embed injective edges first second flags.1 flags.2 forwardSound backwardSound root (toPole root) (collapse_hu (accepted.1.2.2.2 (embed root)))
  · intro same
    have values := congrArg Fin.val (Sum.inl.inj same)
    omega


end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- On EVERY original M profile, including no-real-Q profiles, actual
other classes derive genuine exterior flags and accepted completions for
ALL raw S children. No parent/child closure grammar is a premise. -/
theorem election_M_source_ENTIRE_original_M_profile_DERIVES_ALL_child_exterior_flags_AND_original_completions
    {U : Type} (vertices : FiniteListing U) (profile : ElectionSPParallelSeriesProfile U)
    (original : ElectionOriginalProperBlockCondition (electionSPParallelSeriesProfileEvaluate profile))
    (M : ElectionRMTIntrinsicMultiedgePair (electionSPParallelSeriesProfileEvaluate profile) (Sum.inl 0) (Sum.inl 1)) :
    ∀ C : Quotient profile.partition,
      ((electionOriginalParallelFactorExteriorFlags (electionSPParallelSeriesProfileData vertices profile) C).1=true ∨
       (electionOriginalParallelFactorExteriorFlags (electionSPParallelSeriesProfileData vertices profile) C).2=true) ∧
      ElectionOriginalProperBlockCondition (electionOriginalParallelFactorExteriorCompletion (electionSPParallelSeriesProfileData vertices profile) C) := by
  let data:=electionSPParallelSeriesProfileData vertices profile
  have accepted : ElectionOriginalProperBlockCondition (electionPhysicalParallelAssemble data) := by
    rw [election_sp_profile_ENTIRE_literal_quotient_union];exact original
  have domain : ElectionPhysicalTwoTerminalDomain (electionPhysicalParallelAssemble data) := by
    rw [election_sp_profile_ENTIRE_literal_quotient_union]
    exact election_rmt_virtual_ENTIRE_ANY_original_M_poles_TWO_TERMINAL_domain vertices _ original M
  have marked:=((election_rmt_marked_SET_ENTIRE_original_profile_IFF_final_native_AND_degree vertices profile).mp ⟨original,M⟩).2
  have multiple : ∃ D E : Quotient profile.partition,D≠E := by
    rcases marked with ⟨_,multiple⟩|⟨_,D,E,F,different,_,_⟩
    · exact multiple
    · exact ⟨D,E,different⟩
  intro C
  obtain ⟨D,E,different⟩:=multiple
  have other : ∃ D : Quotient profile.partition,D≠C := by
    by_cases same : D=C
    · exact ⟨E,fun equal=>different (same.trans equal.symm)⟩
    · exact ⟨D,same⟩
  obtain ⟨D,different⟩:=other
  have flags:=election_M_source_ENTIRE_another_actual_parallel_class_DERIVES_nonempty_exterior_flags data domain accepted.1.2.1 C D different
  exact ⟨flags,election_M_source_ENTIRE_original_child_exterior_completion_ACCEPTED_from_genuine_exterior_route vertices data accepted C flags⟩

/-- Every original M actual child keeps its SAME complete native code
and has one of the original FIVE closure tags, with no reference-edge
assumption. This covers no-real-Q and BOTH fixed pole actions. -/
theorem election_M_source_ENTIRE_original_M_profile_DERIVES_ALL_actual_raw_S_spine_native_FIVE_tags
    {U : Type} (vertices : FiniteListing U) (profile : ElectionSPParallelSeriesProfile U)
    (original : ElectionOriginalProperBlockCondition (electionSPParallelSeriesProfileEvaluate profile))
    (M : ElectionRMTIntrinsicMultiedgePair (electionSPParallelSeriesProfileEvaluate profile) (Sum.inl 0) (Sum.inl 1)) :
    ∀ C : Quotient profile.partition,
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (profile.branch C).val))∈[2,4,10,12,14] := by
  let data:=electionSPParallelSeriesProfileData vertices profile
  have children:=election_M_source_ENTIRE_original_M_profile_DERIVES_ALL_child_exterior_flags_AND_original_completions vertices profile original M
  have domain : ElectionPhysicalTwoTerminalDomain (electionPhysicalParallelAssemble data) := by
    rw [election_sp_profile_ENTIRE_literal_quotient_union]
    exact election_rmt_virtual_ENTIRE_ANY_original_M_poles_TWO_TERMINAL_domain vertices _ original M
  intro C
  have nonzero : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)))≠0 := by
    apply (election_factor_ENTIRE_original_NONEMPTY_completion_IFF_native_NONZERO
      (sumListing (finListing 2) (partitionBlockListing vertices profile.partition C)) _ (Sum.inl 0) (Sum.inl 1)).mp
    exact ⟨_,_,(children C).1,(children C).2⟩
  have tags:=election_eleven_union_ENTIRE_actual_accepted_connected_signature_IN_original_FIVE_tags
    (sumListing (finListing 2) (partitionBlockListing vertices profile.partition C)) _ (Sum.inl 0) (Sum.inl 1)
    (election_physical_child_ENTIRE_domain_raw_connected data domain C _ _) nonzero
  have same : electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)=
      electionSPSeriesSpineNative (profile.branch C).val := by
    rw [election_sp_profile_ENTIRE_data_local_graph]
    exact (election_sp_concat_ENTIRE_ALL_raw_spine_native_SAME_graph (profile.branch C).val).symm
  have equalTag:=congrArg (fun state : ElectionOriginalBlockFiniteState=>electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature state)) same
  exact Eq.mp (congrArg (fun tag : Nat=>tag∈[2,4,10,12,14]) equalTag) tags

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The actual independent section retains every raw child and its
complete native code; FIVE is tested only as a derived property. -/
def ElectionMSourceSectionChildrenFive {U : Type} {permutation : LabelIso U U} {exchange : Bool}
    (data : ElectionSPFixedFrameSectionData permutation exchange) : Prop :=
  ∀ C : Quotient data.fst.partition.val,
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (data.snd.val C).val))∈[2,4,10,12,14]

/-- BOTH fixed pole modes derive the FIVE-child property from the full
actual original native acceptance AND M degree filter. No source input
is deleted and no child-acceptance premise is supplied. -/
theorem election_M_source_ENTIRE_actual_M_fixed_frame_filter_DERIVES_ALL_child_native_FIVE
    {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U} {exchange : Bool}
    (data : ElectionSPFixedFrameSectionData permutation exchange) (accepted : ElectionRMTMarkedMFrameFilter vertices data) :
    ElectionMSourceSectionChildrenFive data := by
  let profile:=electionSPProfileFromBranchFamily data.fst.partition.val data.fst.forward data.fst.backward data.snd.val
  have original : ElectionOriginalProperBlockCondition (electionSPParallelSeriesProfileEvaluate profile) ∧
      ElectionRMTIntrinsicMultiedgePair (electionSPParallelSeriesProfileEvaluate profile) (Sum.inl 0) (Sum.inl 1) :=
    (election_rmt_marked_SET_ENTIRE_original_profile_IFF_final_native_AND_degree vertices profile).mpr accepted
  exact election_M_source_ENTIRE_original_M_profile_DERIVES_ALL_actual_raw_S_spine_native_FIVE_tags vertices profile original.1 original.2

/-- BOTH exact original fixed M graph/source inverses remain after the
FIVE-child property is inserted in the actual independent source domain. -/
noncomputable def electionMOriginalFixedGraphAcceptedChildSourceLabels
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (exchange : Bool) :
    LabelIso (ElectionRMTOriginalMarkedMFixedGraph permutation exchange)
      {data : ElectionSPFixedFrameSectionData permutation exchange //
        ElectionRMTMarkedMFrameFilter vertices data ∧ ElectionMSourceSectionChildrenFive data} :=
  (electionRMTOriginalMarkedMFixedFrameLabels vertices permutation exchange).trans {
    forward data:=⟨data.val,data.property,election_M_source_ENTIRE_actual_M_fixed_frame_filter_DERIVES_ALL_child_native_FIVE vertices data.val data.property⟩
    backward data:=⟨data.val,data.property.1⟩
    left_inverse _:=rfl
    right_inverse _:=rfl
  }

/-- The ENTIRE original M fixed graph population is counted by the
actual complete independent source with FIVE children, for BOTH modes. -/
theorem election_M_source_ENTIRE_original_fixed_M_GRAPH_count_IS_complete_actual_FIVE_child_source
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (exchange : Bool) :
    finiteCardinality ⟨electionRMTOriginalMarkedMFixedGraphListing vertices permutation exchange⟩=
      finiteCardinality ⟨subtypeListing (electionSPFixedFrameSectionListing vertices permutation exchange)
        (fun data=>ElectionRMTMarkedMFrameFilter vertices data ∧ ElectionMSourceSectionChildrenFive data)⟩ := by
  let iso:=electionMOriginalFixedGraphAcceptedChildSourceLabels vertices permutation exchange
  exact cardinality_bijection _ _ iso.forward iso.backward iso.left_inverse iso.right_inverse

/-- Every complete original accepted M section has FIVE native tags on
ALL actual independent return graphs. Orbit size/pole parity and all
physical stocks are retained, including the no-real-Q case. -/
theorem election_M_source_ENTIRE_actual_accepted_M_section_ALL_independent_return_native_codes_FIVE
    {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U} {exchange : Bool}
    (frame : ElectionSPFixedProfileFrame permutation exchange) (family : ElectionSPBranchSpineSection exchange frame.partition)
    (accepted : ElectionRMTMarkedMFrameFilter vertices ⟨frame,family⟩) :
    ∀ orbit : ElectionSPBranchBlockOrbit frame.partition,
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionSPActualReturnGraphFiniteNative vertices exchange frame.partition orbit
          ((electionSPBranchWholeActualReturnLabels vertices exchange frame.partition).forward family orbit)).val)∈[2,4,10,12,14] := by
  have children:=election_M_source_ENTIRE_actual_M_fixed_frame_filter_DERIVES_ALL_child_native_FIVE vertices ⟨frame,family⟩ accepted
  intro orbit
  let period:=ElectionSPBranchBlockCyclePeriod vertices frame.partition orbit
  have positive : 0<period:=finite_orbit_period_positive (quotientListing vertices frame.partition.val) (equivariantPartitionBlockPermutation frame.partition) orbit
  let zero : Fin period:=⟨0,positive⟩
  let returns:=(electionSPBranchWholeActualReturnLabels vertices exchange frame.partition).forward family
  let packets:=(electionSPBranchOrbitProductLabels vertices exchange frame.partition).forward family
  have restored : (electionSPBranchOrbitActualGraphLabels vertices exchange frame.partition orbit).backward (returns orbit)=packets orbit :=
    (electionSPBranchOrbitActualGraphLabels vertices exchange frame.partition orbit).left_inverse (packets orbit)
  have native:=election_sp_monodromy_ENTIRE_return_graph_ALL_position_native vertices exchange frame.partition orbit (returns orbit) zero
  have same:=congrArg (fun packet : ElectionSPBranchOrbitFamily vertices exchange frame.partition orbit=>electionSPSeriesSpineNative (packet.val zero).val) restored
  have actual : electionSPSeriesSpineNative ((packets orbit).val zero).val=
      (electionSPActualReturnGraphFiniteNative vertices exchange frame.partition orbit (returns orbit)).val := by
    exact same.symm.trans native
  have tags : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionSPSeriesSpineNative ((packets orbit).val zero).val))∈[2,4,10,12,14] :=
    children ((electionSPBranchBlockCycleLabels vertices frame.partition).forward ⟨orbit,zero⟩)
  have equalTag:=congrArg (fun state : ElectionOriginalBlockFiniteState=>electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature state)) actual
  exact Eq.mp (congrArg (fun tag : Nat=>tag∈[2,4,10,12,14]) equalTag) tags

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Full actual return states are retained; the original FIVE closure
tags restrict their support after original M acceptance has been derived. -/
def ElectionMSourceReturnCodesFive {U : Type} {permutation : LabelIso U U} {exchange : Bool}
    (frame : ElectionSPFixedProfileFrame permutation exchange)
    (codes : ElectionSPBranchBlockOrbit frame.partition→ElectionSPFiniteNetworkState) : Prop :=
  ∀ orbit,electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (codes orbit).val)∈[2,4,10,12,14]

/-- The complete source coefficient uses the SAME physical frames,
whole-orbit pole parity, full generated states and unfuelled S weights. -/
noncomputable def electionMSourceFiveNumericFrameCoefficient {U : Type} (vertices : FiniteListing U)
    {permutation : LabelIso U U} {exchange : Bool} (frame : ElectionSPFixedProfileFrame permutation exchange)
    (state : ElectionOriginalBlockFiniteState) : Nat :=
  ((subtypeListing (generalPiListing (equivariantPartitionBlockOrbitListing vertices frame.partition)
    (fun _=>electionSPFiniteGeneratedStateListing))
      (fun codes=>ElectionRMTMarkedMFrameNativeFilter vertices frame state codes ∧ ElectionMSourceReturnCodesFive frame codes)).elements.map
        (fun codes=>((equivariantPartitionBlockOrbitListing vertices frame.partition).elements.map
          (fun orbit=>electionRMTMarkedMNumericOrbitWeight vertices exchange frame.partition orbit (codes.val orbit))).prod)).sum

/-- Original M graph acceptance proves that the full actual source
coefficient can use FIVE tags without dropping a single physical section,
for EVERY frame, output state and BOTH pole actions. -/
theorem election_M_source_ENTIRE_ALL_original_M_frame_native_counts_IS_actual_FIVE_return_kernel
    {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U} {exchange : Bool}
    (frame : ElectionSPFixedProfileFrame permutation exchange) (state : ElectionOriginalBlockFiniteState) :
    finiteCardinality ⟨subtypeListing (electionSPBranchSpineSectionListing vertices exchange frame.partition)
      (fun coherent=>ElectionRMTMarkedMFrameFilter vertices ⟨frame,coherent⟩ ∧
        electionSPFixedFrameSectionNative vertices ⟨frame,coherent⟩=state)⟩=
      electionMSourceFiveNumericFrameCoefficient vertices frame state := by
  let indices:=equivariantPartitionBlockOrbitListing vertices frame.partition
  let fibers:=electionSPActualOrbitReturnGraphListing vertices exchange frame.partition
  let observe:=fun orbit graph=>electionSPActualReturnGraphFiniteNative vertices exchange frame.partition orbit graph
  let accept:=fun codes=>ElectionRMTMarkedMFrameNativeFilter vertices frame state codes ∧ ElectionMSourceReturnCodesFive frame codes
  let source:=fun coherent : ElectionSPBranchSpineSection exchange frame.partition=>
    ElectionRMTMarkedMFrameFilter vertices ⟨frame,coherent⟩ ∧ electionSPFixedFrameSectionNative vertices ⟨frame,coherent⟩=state
  let target:=fun returns : ∀ orbit : ElectionSPBranchBlockOrbit frame.partition,
      ElectionSPActualOrbitReturnGraph vertices exchange frame.partition orbit=>accept (fun orbit=>observe orbit (returns orbit))
  let whole:=electionSPBranchWholeActualReturnLabels vertices exchange frame.partition
  have compatible family : source family↔target (whole.forward family) := by
    have native:=(election_sp_monodromy_ENTIRE_WHOLE_return_SOURCE_native vertices permutation exchange frame family).symm.trans
      (election_sp_orbit_weight_ENTIRE_WHOLE_actual_return_native vertices permutation exchange frame (whole.forward family))
    have plain : source family↔ElectionRMTMarkedMFrameNativeFilter vertices frame state (fun orbit=>observe orbit (whole.forward family orbit)) := by
      dsimp [source,ElectionRMTMarkedMFrameFilter,ElectionRMTMarkedMFrameNativeFilter,observe]
      rw [native]
      exact and_congr (and_congr Iff.rfl
        (election_rmt_marked_SET_ENTIRE_frame_criterion_IFF_numeric_port_count_THREE vertices frame.partition.val frame.forward frame.backward)) Iff.rfl
    constructor
    · intro input
      exact ⟨plain.mp input,election_M_source_ENTIRE_actual_accepted_M_section_ALL_independent_return_native_codes_FIVE vertices frame family input.1⟩
    · intro input
      exact plain.mpr input.1
  let labels:=restrictedLabelIso whole source target compatible
  have moved:=cardinality_bijection ⟨subtypeListing (electionSPBranchSpineSectionListing vertices exchange frame.partition) source⟩
    ⟨subtypeListing (generalPiListing indices fibers) target⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  have product:=election_sp_monodromy_ENTIRE_independent_inventory_PRODUCT indices fibers electionSPFiniteGeneratedStateListing observe accept
  refine moved.trans (product.trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro codes _
  apply congrArg List.prod
  apply List.map_congr_left
  intro orbit _
  exact election_rmt_marked_SET_ENTIRE_actual_return_native_count_IS_numeric_S vertices exchange frame.partition orbit (codes.val orbit)

/-- The frozen full-state original M coefficient equals the derived
FIVE-return coefficient for arbitrary physical permutations and outputs. -/
theorem election_M_source_ENTIRE_original_complete_native_frame_coefficient_EQUALS_FIVE_return_kernel
    {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U} {exchange : Bool}
    (frame : ElectionSPFixedProfileFrame permutation exchange) (state : ElectionOriginalBlockFiniteState) :
    electionRMTMarkedMNumericFrameCoefficient vertices frame state=electionMSourceFiveNumericFrameCoefficient vertices frame state :=
  (election_rmt_marked_SET_ENTIRE_frame_native_count_IS_numeric_coefficient vertices frame state).symm.trans
    (election_M_source_ENTIRE_ALL_original_M_frame_native_counts_IS_actual_FIVE_return_kernel vertices frame state)

noncomputable def electionMSourceFiveNumericNativeEvaluator (profile : NumericCycleProfile)
    (exchange : Bool) (state : ElectionOriginalBlockFiniteState) : Nat :=
  ((electionSPFixedProfileFrameListing (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) exchange).elements.map
    (fun frame=>electionMSourceFiveNumericFrameCoefficient (numericCycleProfileVertexListing profile) frame state)).sum

noncomputable def electionMSourceFiveNumericFixedCount (profile : NumericCycleProfile) (exchange : Bool) : Nat :=
  (electionSPFiniteGeneratedStateListing.elements.map (fun state=>electionMSourceFiveNumericNativeEvaluator profile exchange state.val)).sum

/-- All physical frames and ALL generated output states survive the
original M source reduction. FIVE refers only to derived child support. -/
theorem election_M_source_ENTIRE_original_M_full_native_evaluator_EQUALS_actual_FIVE_return_kernel
    (profile : NumericCycleProfile) (exchange : Bool) (state : ElectionOriginalBlockFiniteState) :
    electionRMTMarkedMNumericNativeEvaluator profile exchange state=electionMSourceFiveNumericNativeEvaluator profile exchange state := by
  unfold electionRMTMarkedMNumericNativeEvaluator electionRMTMarkedMPhysicalNativeEvaluator electionMSourceFiveNumericNativeEvaluator
  apply congrArg List.sum
  apply List.map_congr_left
  intro frame _
  exact election_M_source_ENTIRE_original_complete_native_frame_coefficient_EQUALS_FIVE_return_kernel _ frame state

theorem election_M_source_ENTIRE_original_M_complete_count_EQUALS_actual_FIVE_return_kernel
    (profile : NumericCycleProfile) (exchange : Bool) :
    electionRMTMarkedMNumericFixedCount profile exchange=electionMSourceFiveNumericFixedCount profile exchange := by
  unfold electionRMTMarkedMNumericFixedCount electionMSourceFiveNumericFixedCount
  apply congrArg List.sum
  apply List.map_congr_left
  intro state _
  exact election_M_source_ENTIRE_original_M_full_native_evaluator_EQUALS_actual_FIVE_return_kernel profile exchange state.val

/-- The ENTIRE original ordered-M fixed graph population, at ALL orders
and BOTH pole modes, is exactly the derived FIVE-return SET kernel. -/
theorem election_M_source_ENTIRE_original_M_ALL_fixed_GRAPH_counts_ARE_actual_FIVE_return_kernel
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (exchange : Bool) :
    finiteCardinality ⟨electionRMTOriginalMarkedMFixedGraphListing vertices permutation exchange⟩=
      electionMSourceFiveNumericFixedCount (actualPermutationNumericProfile vertices permutation) exchange :=
  (election_rmt_marked_SET_ENTIRE_ALL_original_M_fixed_graphs_IS_numeric_count vertices permutation exchange).trans
    (election_M_source_ENTIRE_original_M_complete_count_EQUALS_actual_FIVE_return_kernel _ exchange)

/-- Full original GLOBAL unordered-M counts retain exact fixed-pole and
two-cycle multiplicities, BOTH action modes and the two-orientation
quotient, using the derived actual FIVE-return source at every inventory. -/
theorem election_M_source_ENTIRE_original_GLOBAL_unordered_M_GRAPH_count_IS_BOTH_actual_FIVE_return_kernels
    {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    finiteCardinality ⟨electionRMTOriginalGlobalFixedUnorderedMListing vertices permutation⟩=
      (electionRMTPoleFrameMultiplicity (actualPermutationNumericProfile vertices permutation) false*
          electionMSourceFiveNumericFixedCount (electionRMTPoleRemovalProfile (actualPermutationNumericProfile vertices permutation) false) false+
       electionRMTPoleFrameMultiplicity (actualPermutationNumericProfile vertices permutation) true*
          electionMSourceFiveNumericFixedCount (electionRMTPoleRemovalProfile (actualPermutationNumericProfile vertices permutation) true) true)/2 := by
  rw [election_rmt_pole_frames_ENTIRE_original_GLOBAL_EULER_M_IS_explicit_numeric_profile,electionRMTGlobalMExplicitPoleProfileCount,
    election_M_source_ENTIRE_original_M_complete_count_EQUALS_actual_FIVE_return_kernel,
    election_M_source_ENTIRE_original_M_complete_count_EQUALS_actual_FIVE_return_kernel]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The complete physical closure tag determines which nonempty real
exterior flags can be accepted. These are actual original graph tests. -/
theorem election_M_source_ENTIRE_native_A_B_C_D_tags_FORCE_actual_accepted_exterior_flags
    {V : Type} (vertices : FiniteListing V) (G : V→V→Prop) (first last : V)
    (forward backward : Bool) (nonempty : forward=true ∨ backward=true)
    (accepted : ElectionOriginalProperBlockCondition (electionOriginalPoleClosure G first last forward backward)) :
    let tag:=electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode G first last))
    (tag=2→forward=true ∧ backward=false) ∧ (tag=4→forward=false ∧ backward=true) ∧
      (tag=10→forward=true) ∧ (tag=12→backward=true) := by
  let sig:=electionOriginalActualClosureSignature G first last
  have tested : (if forward then (if backward then sig.2.2 else sig.1) else sig.2.1)=true := by
    cases forward <;> cases backward
    · exact False.elim (nonempty.elim Bool.false_ne_true Bool.false_ne_true)
    all_goals exact decide_eq_true accepted
  have law : ∀ a b c f g : Bool,(f=true ∨ g=true)→
      (if f then (if g then c else a) else b)=true→
      (electionOriginalNetworkClosureTag (a,b,c)=2→f=true ∧ g=false) ∧
      (electionOriginalNetworkClosureTag (a,b,c)=4→f=false ∧ g=true) ∧
      (electionOriginalNetworkClosureTag (a,b,c)=10→f=true) ∧
      (electionOriginalNetworkClosureTag (a,b,c)=12→g=true) := by
    intro a b c f g
    cases a <;> cases b <;> cases c <;> cases f <;> cases g <;> simp [electionOriginalNetworkClosureTag]
  have flags:=law sig.1 sig.2.1 sig.2.2 forward backward nonempty tested
  have actual:=election_mso_pole_closure_ENTIRE_original_bitmask_convention vertices G first last
  change _=electionOriginalNetworkClosureTag sig at actual
  rw [actual]
  exact flags

/-- A and C native tags derive the full original forward completion. -/
theorem election_M_source_ENTIRE_original_A_C_tags_DERIVE_forward_completion
    {V : Type} (vertices : FiniteListing V) (G : V→V→Prop) (first last : V)
    (allowed : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode G first last))∈[2,10]) :
    ElectionOriginalProperBlockCondition (electionOriginalPoleClosure G first last true false) := by
  have bit : ∀ a b c : Bool,electionOriginalNetworkClosureTag (a,b,c)∈[2,10]→a=true := by
    intro a b c
    cases a <;> cases b <;> cases c <;> simp [electionOriginalNetworkClosureTag]
  have yes:=bit _ _ _ allowed
  have physical:=congrArg (fun bits : Bool×Bool×Bool=>bits.1)
    (election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits vertices G first last)
  exact of_decide_eq_true (physical.symm.trans yes)

/-- B and D native tags derive the full original backward completion. -/
theorem election_M_source_ENTIRE_original_B_D_tags_DERIVE_backward_completion
    {V : Type} (vertices : FiniteListing V) (G : V→V→Prop) (first last : V)
    (allowed : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode G first last))∈[4,12]) :
    ElectionOriginalProperBlockCondition (electionOriginalPoleClosure G first last false true) := by
  have bit : ∀ a b c : Bool,electionOriginalNetworkClosureTag (a,b,c)∈[4,12]→b=true := by
    intro a b c
    cases a <;> cases b <;> cases c <;> simp [electionOriginalNetworkClosureTag]
  have yes:=bit _ _ _ allowed
  have physical:=congrArg (fun bits : Bool×Bool×Bool=>bits.2.1)
    (election_mso_pole_closure_ENTIRE_ALL_three_original_signature_bits vertices G first last)
  exact of_decide_eq_true (physical.symm.trans yes)

/-- A real raw pole route removes the sole added arc from every path
of a strong one-way completion, retaining all original vertices. -/
theorem election_M_source_ENTIRE_one_way_completion_STRONG_AND_raw_forward_route_DERIVE_raw_STRONG
    {V : Type} (G : V→V→Prop) (first last : V)
    (completed : Strong (electionOriginalPoleClosure G first last true false))
    (raw : Reach G first last) : Strong G := by
  intro a b
  rcases election_eleven_union_ENTIRE_one_way_REACH_original_OR_exact_pole_route G first last a b (completed a b) with old|extra
  · exact old
  · exact reach_trans extra.1 (reach_trans raw extra.2)

/-- A route in a DIFFERENT actual branch is a genuine exterior route,
with its actual direction kept, and avoids every retained private vertex. -/
theorem election_M_source_ENTIRE_another_actual_class_directed_route_LIFTS_to_exterior
    {U : Type} (data : ElectionPhysicalParallelData U) (C D : Quotient data.partition) (different : D≠C)
    (first last : Fin 2)
    (path : Reach (electionPhysicalParallelLocalBranch data D) (Sum.inl first) (Sum.inl last)) :
    electionOriginalTwoBoundaryRoute (electionPhysicalParallelAssemble data)
      (electionPhysicalParallelBranchEmbedding data.partition C) (Sum.inl 0) (Sum.inl 1) (Sum.inl first) (Sum.inl last) := by
  let embedC:=electionPhysicalParallelBranchEmbedding data.partition C
  let embedD:=electionPhysicalParallelBranchEmbedding data.partition D
  have outside (v : Sum (Fin 2) (PartitionBlock data.partition D)) :
      electionOriginalTwoBoundaryExterior embedC (Sum.inl 0) (Sum.inl 1) (embedD v) := by
    cases v with
    | inl pole=>
      rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    | inr v=>
      apply Or.inr;apply Or.inr
      rintro ⟨w,same⟩
      cases w with
      | inl pole=>cases same
      | inr w=>
        have equal : w.val=v.val:=Sum.inr.inj same
        exact different (w.property.symm.trans ((congrArg (Quotient.mk data.partition) equal).trans v.property)).symm
  exact reach_map embedD (fun a b edge=>⟨outside a,outside b,
    ((election_physical_child_ENTIRE_actual_local_restriction data D a b).mp edge).1⟩) path

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Original properness survives removing the added pole arc when the
actual graph is strong and every deleted-vertex support route can replace
that arc. All original roots and the same physical population remain. -/
theorem election_M_source_ENTIRE_original_one_way_completion_ROLLS_BACK_to_actual_proper_graph
    {V : Type} (vertices : FiniteListing V) (G : V→V→Prop) (first last : V)
    (completed : ElectionOriginalProperBlockCondition (electionOriginalPoleClosure G first last true false))
    (strong : Strong G)
    (alternatives : ∀ gone,first≠gone→last≠gone→Reach (deleteVertex (UndirectedSupport G) gone) first last) :
    ElectionOriginalProperBlockCondition G := by
  have loopless : Loopless G:=fun v edge=>completed.1.1 v (Or.inl edge)
  have supported : Strong (UndirectedSupport G) := by
    intro a b
    exact reach_mono (fun x y arc=>⟨by intro same;cases same;exact loopless x arc,Or.inl arc⟩) (strong a b)
  have old:=(election_robust_support_ENTIRE_original_survivor_paths _).mp completed.1.2.2.1
  have robust : RobustSupport G (fun _=>True) := by
    apply (election_robust_support_ENTIRE_original_survivor_paths G).mpr
    refine ⟨old.1,supported,?_⟩
    intro gone start finish startNot finishNot
    have path:=old.2.2 gone start finish startNot finishNot
    apply reach_lift id (fun a b edge=>?_) path
    rcases edge.2.2.2 with forward|backward
    · rcases forward with raw|added|impossible
      · exact reach_edge ⟨edge.1,edge.2.1,edge.2.2.1,Or.inl raw⟩
      · rcases added with ⟨_,rfl,rfl⟩
        exact alternatives gone edge.1 edge.2.1
      · cases impossible.1
    · rcases backward with raw|added|impossible
      · exact reach_edge ⟨edge.1,edge.2.1,edge.2.2.1,Or.inr raw⟩
      · rcases added with ⟨_,rfl,rfl⟩
        exact deleted_support_reach_symmetric (alternatives gone edge.2.1 edge.1)
      · cases impossible.1
  exact ⟨⟨loopless,strong,robust,
    election_eleven_closure_ENTIRE_every_root_STRONG_spanning_edge_subgraph vertices _ G (fun _ _ edge=>Or.inl edge) strong completed.1.2.2.2⟩,completed.2⟩

/-- TWO distinct actual parallel components provide a surviving raw
pole route after EVERY private-vertex deletion. Deleted poles are treated
literally, so no invented physical edge is retained in the graph. -/
theorem election_M_source_ENTIRE_TWO_actual_classes_DERIVE_ALL_deleted_vertex_pole_support_routes
    {U : Type} (data : ElectionPhysicalParallelData U)
    (domain : ElectionPhysicalTwoTerminalDomain (electionPhysicalParallelAssemble data))
    (multiple : ∃ C D : Quotient data.partition,C≠D) :
    ∀ gone,(Sum.inl 0 : Sum (Fin 2) U)≠gone→(Sum.inl 1 : Sum (Fin 2) U)≠gone→
      Reach (deleteVertex (UndirectedSupport (electionPhysicalParallelAssemble data)) gone) (Sum.inl 0) (Sum.inl 1) := by
  intro gone firstNot lastNot
  cases gone with
  | inl pole=>
    rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl|rfl
    · exact False.elim (firstNot rfl)
    · exact False.elim (lastNot rfl)
  | inr gone=>
    obtain ⟨C,D,different⟩:=multiple
    have chosen : ∃ C : Quotient data.partition,C≠Quotient.mk data.partition gone := by
      by_cases same : C=Quotient.mk data.partition gone
      · exact ⟨D,fun equal=>different (same.trans equal.symm)⟩
      · exact ⟨C,same⟩
    obtain ⟨C,outside⟩:=chosen
    let embed:=electionPhysicalParallelBranchEmbedding data.partition C
    have safe (v : Sum (Fin 2) (PartitionBlock data.partition C)) : embed v≠Sum.inr gone := by
      cases v with
      | inl pole=>intro same;cases same
      | inr v=>
        intro same
        have equal : v.val=gone:=Sum.inr.inj same
        exact outside (v.property.symm.trans (congrArg (Quotient.mk data.partition) equal))
    exact reach_map embed (fun a b edge=>⟨safe a,safe b,
      fun same=>edge.1 (election_physical_parallel_ENTIRE_branch_embedding_injective data.partition C a b same),
      edge.2.elim
        (fun arc=>Or.inl ((election_physical_child_ENTIRE_actual_local_restriction data C a b).mp arc).1)
        (fun arc=>Or.inr ((election_physical_child_ENTIRE_actual_local_restriction data C b a).mp arc).1)⟩)
      (election_physical_child_ENTIRE_domain_raw_connected data domain C (Sum.inl 0) (Sum.inl 1))

/-- Complete actual native child coordinates equal the independent
original S spine coordinates on the same physical quotient stock. -/
theorem election_M_source_ENTIRE_actual_profile_child_native_IS_SAME_source_spine
    {U : Type} (vertices : FiniteListing U) (profile : ElectionSPParallelSeriesProfile U) (C : Quotient profile.partition) :
    electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch (electionSPParallelSeriesProfileData vertices profile) C) (Sum.inl 0) (Sum.inl 1)=
      electionSPSeriesSpineNative (profile.branch C).val := by
  rw [election_sp_profile_ENTIRE_data_local_graph]
  exact (election_sp_concat_ENTIRE_ALL_raw_spine_native_SAME_graph (profile.branch C).val).symm

/-- The independent unique-A/other-D pattern, actual backward flag and
literal THREE-port condition DERIVE full original M properness. Original
parent validity is not a premise, including the no-real-Q case. -/
theorem election_M_source_ENTIRE_independent_A_pattern_AND_THREE_ports_DERIVE_FULL_original_M_domain
    {U : Type} (vertices : FiniteListing U) (profile : ElectionSPParallelSeriesProfile U)
    (backward : profile.backward=false) (pattern : ElectionOriginalParallelAChildPattern profile)
    (marked : ElectionRMTMarkedMPartitionCriterion profile.partition profile.forward profile.backward) :
    ElectionOriginalProperBlockCondition (electionSPParallelSeriesProfileEvaluate profile) ∧
      ElectionRMTIntrinsicMultiedgePair (electionSPParallelSeriesProfileEvaluate profile) (Sum.inl 0) (Sum.inl 1) := by
  let data:=electionSPParallelSeriesProfileData vertices profile
  have tag:=((election_parallel_flags_ENTIRE_actual_PROFILE_A_IFF_independent_CHILD_pattern vertices profile).mpr ⟨backward,pattern⟩)
  have tagActual : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1)))=2 := by
    rw [election_sp_profile_ENTIRE_literal_quotient_union,←election_sp_profile_ENTIRE_native_SAME_actual_graph]
    exact tag
  have completed:=election_prefix_ENTIRE_actual_A_native_TAG_DERIVES_original_FORWARD vertices _ tagActual
  have domain:=election_factor_ENTIRE_native_ACCEPTED_DERIVES_original_two_terminal_DOMAIN vertices _
    (fun zero=>by rw [tagActual] at zero;cases zero)
  have multiple : ∃ C D : Quotient profile.partition,C≠D := by
    rcases marked with ⟨_,two⟩|⟨_,C,D,E,different,_,_⟩
    · exact two
    · exact ⟨C,D,different⟩
  have route : Reach (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) := by
    by_cases present : profile.forward=true
    · exact reach_edge (Or.inl (Or.inl ⟨rfl,rfl,present⟩))
    · obtain ⟨A,chosen,others⟩:=pattern
      obtain ⟨C,D,different⟩:=multiple
      have another : ∃ D : Quotient profile.partition,D≠A := by
        by_cases same : C=A
        · exact ⟨D,fun equal=>different (same.trans equal.symm)⟩
        · exact ⟨C,same⟩
      obtain ⟨D,different⟩:=another
      have same:=election_M_source_ENTIRE_actual_profile_child_native_IS_SAME_source_spine vertices profile D
      have childTag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
          (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data D) (Sum.inl 0) (Sum.inl 1)))=12 :=
        Eq.mpr (congrArg (fun state : ElectionOriginalBlockFiniteState=>electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature state)=12) same) (others D different)
      have child:=election_M_source_ENTIRE_original_B_D_tags_DERIVE_backward_completion
        (sumListing (finListing 2) (partitionBlockListing vertices profile.partition D)) (electionPhysicalParallelLocalBranch data D) (Sum.inl 0) (Sum.inl 1) (Eq.mpr (congrArg (fun tag : Nat=>tag∈[4,12]) childTag) (by simp))
      have swapped : Strong (electionOriginalPoleClosure (electionPhysicalParallelLocalBranch data D) (Sum.inl 1) (Sum.inl 0) true false) := by
        rw [election_mso_pole_closure_ENTIRE_actual_graph_pole_exchange]
        exact child.1.2.1
      have raw:=election_factor_ENTIRE_one_way_STRONG_DERIVES_original_return_PATH _ (Sum.inl 1) (Sum.inl 0) swapped
      exact reach_map (electionPhysicalParallelBranchEmbedding profile.partition D)
        (fun a b edge=>((election_physical_child_ENTIRE_actual_local_restriction data D a b).mp edge).1) raw
  have strong:=election_M_source_ENTIRE_one_way_completion_STRONG_AND_raw_forward_route_DERIVE_raw_STRONG _ (Sum.inl 0) (Sum.inl 1) completed.1.2.1 route
  have original:=election_M_source_ENTIRE_original_one_way_completion_ROLLS_BACK_to_actual_proper_graph
    (sumListing (finListing 2) vertices) _ (Sum.inl 0) (Sum.inl 1) completed strong
      (election_M_source_ENTIRE_TWO_actual_classes_DERIVE_ALL_deleted_vertex_pole_support_routes data domain multiple)
  rw [election_sp_profile_ENTIRE_literal_quotient_union] at original
  exact ⟨original,(election_rmt_marked_SET_ENTIRE_primitive_profile_M_IFF_literal_filter vertices profile
    (election_rmt_marked_SET_ENTIRE_criterion_derives_primitive profile marked)).mpr marked⟩

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Three genuinely distinct physical classes leave one outside any
specified pair; the statement is over arbitrary stocks and quotients. -/
theorem election_M_source_ENTIRE_THREE_actual_classes_HAVE_one_outside_any_TWO
    {V : Type} (three : ∃ X Y Z : V,X≠Y ∧ X≠Z ∧ Y≠Z) (first last : V) :
    ∃ other : V,other≠first ∧ other≠last := by
  apply Classical.byContradiction
  intro absent
  have cover (v : V) : v=first ∨ v=last := by
    by_cases atFirst : v=first
    · exact Or.inl atFirst
    · by_cases atLast : v=last
      · exact Or.inr atLast
      · exact False.elim (absent ⟨v,atFirst,atLast⟩)
  obtain ⟨X,Y,Z,xy,xz,yz⟩:=three
  rcases cover X with rfl|rfl <;> rcases cover Y with rfl|rfl <;> rcases cover Z with rfl|rfl <;> simp_all

/-- An actual A child of an original M graph FORCES the entire genuine
unique-A/other-D pattern and backward flag, including the no-Q case.
The proof uses actual exterior completions and THREE physical ports. -/
theorem election_M_source_ENTIRE_original_M_WITH_actual_A_child_DERIVES_unique_A_other_D_and_real_backward_flag
    {U : Type} (vertices : FiniteListing U) (profile : ElectionSPParallelSeriesProfile U)
    (original : ElectionOriginalProperBlockCondition (electionSPParallelSeriesProfileEvaluate profile))
    (M : ElectionRMTIntrinsicMultiedgePair (electionSPParallelSeriesProfileEvaluate profile) (Sum.inl 0) (Sum.inl 1))
    (A : Quotient profile.partition)
    (chosen : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (profile.branch A).val))=2) :
    profile.backward=false ∧ ElectionOriginalParallelAChildPattern profile := by
  let data:=electionSPParallelSeriesProfileData vertices profile
  let tag:=fun C : Quotient profile.partition=>electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (profile.branch C).val))
  have children:=election_M_source_ENTIRE_original_M_profile_DERIVES_ALL_child_exterior_flags_AND_original_completions vertices profile original M
  have five:=election_M_source_ENTIRE_original_M_profile_DERIVES_ALL_actual_raw_S_spine_native_FIVE_tags vertices profile original M
  have marked:=((election_rmt_marked_SET_ENTIRE_original_profile_IFF_final_native_AND_degree vertices profile).mp ⟨original,M⟩).2
  have guards (C : Quotient profile.partition) := election_M_source_ENTIRE_native_A_B_C_D_tags_FORCE_actual_accepted_exterior_flags
    (sumListing (finListing 2) (partitionBlockListing vertices profile.partition C)) (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)
    (electionOriginalParallelFactorExteriorFlags data C).1 (electionOriginalParallelFactorExteriorFlags data C).2 (children C).1 (children C).2
  have actualTag (C : Quotient profile.partition) :
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)))=tag C :=
    congrArg (fun state : ElectionOriginalBlockFiniteState=>electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature state))
      (election_M_source_ENTIRE_actual_profile_child_native_IS_SAME_source_spine vertices profile C)
  have guardA : (electionOriginalParallelFactorExteriorFlags data A).1=true ∧ (electionOriginalParallelFactorExteriorFlags data A).2=false :=
    (guards A).1 ((actualTag A).trans chosen)
  have forwardRoute (C : Quotient profile.partition) (allowed : tag C∈[4,12]) :
      Reach (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1) := by
    have completed:=election_M_source_ENTIRE_original_B_D_tags_DERIVE_backward_completion
      (sumListing (finListing 2) (partitionBlockListing vertices profile.partition C)) (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)
      (Eq.mpr (congrArg (fun t : Nat=>t∈[4,12]) (actualTag C)) allowed)
    have swapped : Strong (electionOriginalPoleClosure (electionPhysicalParallelLocalBranch data C) (Sum.inl 1) (Sum.inl 0) true false) := by
      rw [election_mso_pole_closure_ENTIRE_actual_graph_pole_exchange]
      exact completed.1.2.1
    exact election_factor_ENTIRE_one_way_STRONG_DERIVES_original_return_PATH _ (Sum.inl 1) (Sum.inl 0) swapped
  have backwardRoute (C : Quotient profile.partition) (allowed : tag C∈[2,10]) :
      Reach (electionPhysicalParallelLocalBranch data C) (Sum.inl 1) (Sum.inl 0) := by
    have completed:=election_M_source_ENTIRE_original_A_C_tags_DERIVE_forward_completion
      (sumListing (finListing 2) (partitionBlockListing vertices profile.partition C)) (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)
      (Eq.mpr (congrArg (fun t : Nat=>t∈[2,10]) (actualTag C)) allowed)
    exact election_factor_ENTIRE_one_way_STRONG_DERIVES_original_return_PATH _ (Sum.inl 0) (Sum.inl 1) completed.1.2.1
  have realForward (C : Quotient profile.partition) (present : profile.forward=true) : (electionOriginalParallelFactorExteriorFlags data C).1=true := by
    apply decide_eq_true
    exact reach_edge ⟨Or.inl rfl,Or.inr (Or.inl rfl),Or.inl (Or.inl ⟨rfl,rfl,present⟩)⟩
  have noRealBackward : ¬profile.backward=true := by
    intro present
    have actual : (electionOriginalParallelFactorExteriorFlags data A).2=true := by
      apply decide_eq_true
      exact reach_edge ⟨Or.inr (Or.inl rfl),Or.inl rfl,Or.inl (Or.inr ⟨rfl,rfl,present⟩)⟩
    exact Bool.false_ne_true (guardA.2.symm.trans actual)
  have realBackward : profile.backward=false := by
    cases value : profile.backward with
    | false=>rfl
    | true=>exact False.elim (noRealBackward value)
  have otherTags (C : Quotient profile.partition) (different : C≠A) : tag C=4 ∨ tag C=12 := by
    have member:=five C
    have excludesAC : ¬tag C∈[2,10] := by
      intro allowed
      have route:=election_M_source_ENTIRE_another_actual_class_directed_route_LIFTS_to_exterior data A C different 1 0 (backwardRoute C allowed)
      have actual : (electionOriginalParallelFactorExteriorFlags data A).2=true:=decide_eq_true route
      exact Bool.false_ne_true (guardA.2.symm.trans actual)
    have excludesE:=election_series_E_ENTIRE_ALL_genuine_S_NATIVE_spines_TAG_NE_E
      (partitionBlockListing vertices profile.partition C) (profile.branch C).val (profile.branch C).property
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with two|four|ten|twelve|fourteen
    · exact False.elim (excludesAC (Eq.mpr (congrArg (fun t : Nat=>t∈[2,10]) two) (by simp)))
    · exact Or.inl four
    · exact False.elim (excludesAC (Eq.mpr (congrArg (fun t : Nat=>t∈[2,10]) ten) (by simp)))
    · exact Or.inr twelve
    · exact False.elim (excludesE fourteen)
  refine ⟨realBackward,A,chosen,?_⟩
  intro D different
  rcases otherTags D different with four|twelve
  · have outsideForward : (electionOriginalParallelFactorExteriorFlags data D).1=true := by
      by_cases present : profile.forward=true
      · exact realForward D present
      · have noReal : ¬(profile.forward=true ∨ profile.backward=true):=fun h=>h.elim present noRealBackward
        have three : ∃ X Y Z : Quotient profile.partition,X≠Y ∧ X≠Z ∧ Y≠Z := by
          rcases marked with ⟨real,_⟩|⟨_,three⟩
          · exact False.elim (noReal real)
          · exact three
        obtain ⟨C,notA,notD⟩:=election_M_source_ENTIRE_THREE_actual_classes_HAVE_one_outside_any_TWO three A D
        have allowed : tag C∈[4,12] := by
          rcases otherTags C notA with four|twelve
          · exact Eq.mpr (congrArg (fun t : Nat=>t∈[4,12]) four) (by simp)
          · exact Eq.mpr (congrArg (fun t : Nat=>t∈[4,12]) twelve) (by simp)
        exact decide_eq_true (election_M_source_ENTIRE_another_actual_class_directed_route_LIFTS_to_exterior data D C notD 0 1 (forwardRoute C allowed))
    have guardD:=(guards D).2.1 ((actualTag D).trans four)
    exact False.elim (Bool.false_ne_true (guardD.1.symm.trans outsideForward))
  · exact twelve

/-- The actual A sector is recognized from child presence on EVERY
original M graph, and equals the complete independent A/D pattern. -/
theorem election_M_source_ENTIRE_original_M_actual_A_child_IFF_full_parent_native_A
    {U : Type} (vertices : FiniteListing U) (profile : ElectionSPParallelSeriesProfile U)
    (original : ElectionOriginalProperBlockCondition (electionSPParallelSeriesProfileEvaluate profile))
    (M : ElectionRMTIntrinsicMultiedgePair (electionSPParallelSeriesProfileEvaluate profile) (Sum.inl 0) (Sum.inl 1)) :
    (∃ A : Quotient profile.partition,
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (profile.branch A).val))=2) ↔
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPParallelSeriesProfileNative vertices profile))=2 := by
  constructor
  · rintro ⟨A,chosen⟩
    exact (election_parallel_flags_ENTIRE_actual_PROFILE_A_IFF_independent_CHILD_pattern vertices profile).mpr
      (election_M_source_ENTIRE_original_M_WITH_actual_A_child_DERIVES_unique_A_other_D_and_real_backward_flag vertices profile original M A chosen)
  · intro tag
    exact ((election_parallel_flags_ENTIRE_actual_PROFILE_A_IFF_independent_CHILD_pattern vertices profile).mp tag).2.imp
      (fun A h=>h.1)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Independent A-sector source condition: genuine raw A/D children,
actual backward flag, and the literal physical THREE-port inequality.
It contains no parent graph or executable parent-acceptance test. -/
def ElectionMSourceIndependentAFrame {U : Type} (vertices : FiniteListing U)
    {permutation : LabelIso U U} {exchange : Bool} (data : ElectionSPFixedFrameSectionData permutation exchange) : Prop :=
  data.fst.backward=false ∧
    ElectionOriginalParallelAChildPattern (electionSPProfileFromBranchFamily data.fst.partition.val data.fst.forward data.fst.backward data.snd.val) ∧
    3≤electionRMTMarkedMPartitionPortCount vertices data.fst.partition.val data.fst.forward data.fst.backward

/-- The real complete native M acceptance/degree test in its A sector
is EXACTLY the independent original A/D condition, in BOTH pole modes.
The reverse direction derives full original parent validity. -/
theorem election_M_source_ENTIRE_actual_native_M_A_sector_filter_IFF_independent_A_D_and_THREE_ports
    {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U} {exchange : Bool}
    (data : ElectionSPFixedFrameSectionData permutation exchange) :
    (ElectionRMTMarkedMFrameFilter vertices data ∧
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPFixedFrameSectionNative vertices data))=2) ↔
        ElectionMSourceIndependentAFrame vertices data := by
  let profile:=electionSPProfileFromBranchFamily data.fst.partition.val data.fst.forward data.fst.backward data.snd.val
  have native : electionSPParallelSeriesProfileNative vertices profile=electionSPFixedFrameSectionNative vertices data:=rfl
  constructor
  · rintro ⟨accepted,tag⟩
    have profileTag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPParallelSeriesProfileNative vertices profile))=2 := native.symm ▸tag
    have pattern:=(election_parallel_flags_ENTIRE_actual_PROFILE_A_IFF_independent_CHILD_pattern vertices profile).mp profileTag
    exact ⟨pattern.1,pattern.2,(election_rmt_marked_SET_ENTIRE_frame_criterion_IFF_numeric_port_count_THREE vertices _ _ _).mp accepted.2⟩
  · rintro ⟨backward,pattern,ports⟩
    have marked : ElectionRMTMarkedMPartitionCriterion profile.partition profile.forward profile.backward :=
      (election_rmt_marked_SET_ENTIRE_frame_criterion_IFF_numeric_port_count_THREE vertices _ _ _).mpr ports
    have original:=election_M_source_ENTIRE_independent_A_pattern_AND_THREE_ports_DERIVE_FULL_original_M_domain vertices profile backward pattern marked
    have accepted:=(election_rmt_marked_SET_ENTIRE_original_profile_IFF_final_native_AND_degree vertices profile).mp original
    have tag:=(election_parallel_flags_ENTIRE_actual_PROFILE_A_IFF_independent_CHILD_pattern vertices profile).mpr ⟨backward,pattern⟩
    exact ⟨accepted,native ▸tag⟩

abbrev ElectionMOriginalFixedAGraph {U : Type} (permutation : LabelIso U U) (exchange : Bool) :=
  {graph : ElectionRMTOriginalMarkedMFixedGraph permutation exchange //
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode graph.val.val (Sum.inl 0) (Sum.inl 1)))=2}

noncomputable def electionMOriginalFixedAGraphListing {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) : FiniteListing (ElectionMOriginalFixedAGraph permutation exchange) :=
  subtypeListing (electionRMTOriginalMarkedMFixedGraphListing vertices permutation exchange)
    (fun graph=>electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode graph.val.val (Sum.inl 0) (Sum.inl 1)))=2)

/-- BOTH whole original A-sector M graph / independent physical A/D
source maps. The candidate source derives, rather than stores, original
parent properness. All fixed actions/flags/native children are retained. -/
noncomputable def electionMOriginalFixedAGraphIndependentSourceLabels
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (exchange : Bool) :
    LabelIso (ElectionMOriginalFixedAGraph permutation exchange)
      {data : ElectionSPFixedFrameSectionData permutation exchange // ElectionMSourceIndependentAFrame vertices data} := by
  let whole:=electionRMTOriginalMarkedMFixedFrameLabels vertices permutation exchange
  let input:=fun graph : ElectionRMTOriginalMarkedMFixedGraph permutation exchange=>
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode graph.val.val (Sum.inl 0) (Sum.inl 1)))=2
  let output:=fun data : {data : ElectionSPFixedFrameSectionData permutation exchange // ElectionRMTMarkedMFrameFilter vertices data}=>
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPFixedFrameSectionNative vertices data.val))=2
  have compatible graph : input graph↔output (whole.forward graph) := by
    have same:=election_rmt_marked_SET_ENTIRE_original_SOURCE_SAME_full_native vertices permutation exchange graph
    have tags:=congrArg (fun state : ElectionOriginalBlockFiniteState=>electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature state)) same
    exact Iff.symm (congrArg (fun tag : Nat=>tag=2) tags |>.to_iff)
  let filtered:=restrictedLabelIso whole input output compatible
  let flatten : LabelIso {data : {data : ElectionSPFixedFrameSectionData permutation exchange // ElectionRMTMarkedMFrameFilter vertices data} // output data}
      {data : ElectionSPFixedFrameSectionData permutation exchange // ElectionRMTMarkedMFrameFilter vertices data ∧
        electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPFixedFrameSectionNative vertices data))=2} := {
    forward data:=⟨data.val.val,data.val.property,data.property⟩
    backward data:=⟨⟨data.val,data.property.1⟩,data.property.2⟩
    left_inverse _:=rfl
    right_inverse _:=rfl
  }
  let removeParentTest : LabelIso {data : ElectionSPFixedFrameSectionData permutation exchange // ElectionRMTMarkedMFrameFilter vertices data ∧
        electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPFixedFrameSectionNative vertices data))=2}
      {data : ElectionSPFixedFrameSectionData permutation exchange // ElectionMSourceIndependentAFrame vertices data} := {
    forward data:=⟨data.val,(election_M_source_ENTIRE_actual_native_M_A_sector_filter_IFF_independent_A_D_and_THREE_ports vertices data.val).mp data.property⟩
    backward data:=⟨data.val,(election_M_source_ENTIRE_actual_native_M_A_sector_filter_IFF_independent_A_D_and_THREE_ports vertices data.val).mpr data.property⟩
    left_inverse _:=rfl
    right_inverse _:=rfl
  }
  exact filtered.trans (flatten.trans removeParentTest)

/-- ALL physical orders/actions and BOTH pole modes: the whole original
A-sector M graph count equals the complete independent A/D source count,
with actual THREE-port exclusions and no parent-validity oracle. -/
theorem election_M_source_ENTIRE_original_A_sector_M_GRAPH_count_EQUALS_independent_A_D_THREE_port_source
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (exchange : Bool) :
    finiteCardinality ⟨electionMOriginalFixedAGraphListing vertices permutation exchange⟩=
      finiteCardinality ⟨subtypeListing (electionSPFixedFrameSectionListing vertices permutation exchange)
        (ElectionMSourceIndependentAFrame vertices)⟩ := by
  let labels:=electionMOriginalFixedAGraphIndependentSourceLabels vertices permutation exchange
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

/-- The actual original pole-exchanging A-sector M population is empty,
by the full original native pole-swap law. This is not a missing cell. -/
theorem election_M_source_ENTIRE_original_exchanged_A_sector_M_GRAPH_count_ZERO
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) :
    finiteCardinality ⟨electionMOriginalFixedAGraphListing vertices permutation true⟩=0 := by
  apply cardinality_empty
  intro graph
  exact election_parallel_flags_ENTIRE_original_ONE_WAY_A_B_NETWORKS_HAVE_NO_actual_POLE_EXCHANGING_FIXED_object
    vertices permutation graph.val.val.val (Eq.mpr (congrArg (fun tag : Nat=>tag∈[2,4]) graph.property) (by simp)) graph.val.property

/-- The entire independent A/D source in exchanged mode is likewise
empty; the zero follows from the original graph/source inverses. -/
theorem election_M_source_ENTIRE_independent_exchanged_A_D_M_source_count_ZERO
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) :
    finiteCardinality ⟨subtypeListing (electionSPFixedFrameSectionListing vertices permutation true)
      (ElectionMSourceIndependentAFrame vertices)⟩=0 :=
  (election_M_source_ENTIRE_original_A_sector_M_GRAPH_count_EQUALS_independent_A_D_THREE_port_source vertices permutation true).symm.trans
    (election_M_source_ENTIRE_original_exchanged_A_sector_M_GRAPH_count_ZERO vertices permutation)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Flag-free, genuinely independent A/D child stock, with actual
partition monodromy and ALL physical S children retained. -/
def ElectionMSourceAChildrenOnly {U : Type} {permutation : LabelIso U U}
    (data : ElectionSPFixedFrameSectionData permutation false) : Prop :=
  data.fst.forward=false ∧ data.fst.backward=false ∧
    ElectionOriginalParallelAChildPattern (electionSPProfileFromBranchFamily data.fst.partition.val false false data.snd.val)

/-- Literal M degree requirement for each actual real forward flag. -/
abbrev ElectionMSourceAForwardFlagChoice {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U}
    (data : {data : ElectionSPFixedFrameSectionData permutation false // ElectionMSourceAChildrenOnly data}) :=
  {flag : Bool // if flag=true then 2≤(quotientListing vertices data.val.fst.partition.val).elements.length
    else 3≤(quotientListing vertices data.val.fst.partition.val).elements.length}

noncomputable def electionMSourceAChildrenOnlyListing {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) :=
  subtypeListing (electionSPFixedFrameSectionListing vertices permutation false) ElectionMSourceAChildrenOnly

noncomputable def electionMSourceAForwardFlagChoiceListing {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U}
    (data : {data : ElectionSPFixedFrameSectionData permutation false // ElectionMSourceAChildrenOnly data}) :=
  subtypeListing boolListing (fun flag=>if flag=true then 2≤(quotientListing vertices data.val.fst.partition.val).elements.length
    else 3≤(quotientListing vertices data.val.fst.partition.val).elements.length)

/-- BOTH independent source maps erase and restore only the actual real
forward flag. Full original A/D children, physical partition and monodromy
are unchanged; TRUE requires TWO children and FALSE requires THREE. -/
noncomputable def electionMSourceIndependentARealFlagLabels {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) :
    LabelIso {data : ElectionSPFixedFrameSectionData permutation false // ElectionMSourceIndependentAFrame vertices data}
      (Sigma (ElectionMSourceAForwardFlagChoice vertices (permutation:=permutation))) where
  forward data:=by
    let cleared : ElectionSPFixedProfileFrame permutation false:={
      partition:=data.val.fst.partition
      forward:=false
      backward:=false
      forward_fixed:=rfl
      backward_fixed:=rfl
    }
    let plain : {data : ElectionSPFixedFrameSectionData permutation false // ElectionMSourceAChildrenOnly data}:=
      ⟨⟨cleared,data.val.snd⟩,rfl,rfl,data.property.2.1⟩
    refine ⟨plain,⟨data.val.fst.forward,?_⟩⟩
    have ports:=data.property.2.2
    change 3≤(quotientListing vertices data.val.fst.partition.val).elements.length+
      (if data.val.fst.forward=true ∨ data.val.fst.backward=true then 1 else 0) at ports
    have noBack:=data.property.1
    change if data.val.fst.forward=true then 2≤(quotientListing vertices data.val.fst.partition.val).elements.length
      else 3≤(quotientListing vertices data.val.fst.partition.val).elements.length
    rw [noBack] at ports
    by_cases yes : data.val.fst.forward=true
    · simp only [yes,true_or,ite_true] at ports ⊢;omega
    · simp only [yes,Bool.false_eq_true,or_self,ite_false] at ports ⊢
      exact ports
  backward data:=by
    let restored : ElectionSPFixedProfileFrame permutation false:={
      partition:=data.fst.val.fst.partition
      forward:=data.snd.val
      backward:=false
      forward_fixed:=rfl
      backward_fixed:=rfl
    }
    refine ⟨⟨restored,data.fst.val.snd⟩,rfl,data.fst.property.2.2,?_⟩
    change 3≤(quotientListing vertices data.fst.val.fst.partition.val).elements.length+
      (if data.snd.val=true ∨ false=true then 1 else 0)
    have ports:=data.snd.property
    by_cases yes : data.snd.val=true
    · simp only [yes,ite_true] at ports
      simp only [yes,true_or,ite_true];omega
    · simp only [yes] at ports
      simp only [yes,Bool.false_eq_true,or_self,ite_false]
      exact ports
  left_inverse data:=by
    rcases data with ⟨⟨⟨partition,forward,backward,ff,bf⟩,family⟩,property⟩
    have noBack:=property.1
    change backward=false at noBack
    cases noBack
    rfl
  right_inverse data:=by
    rcases data with ⟨⟨⟨⟨partition,forward,backward,ff,bf⟩,family⟩,property⟩,flag⟩
    have noForward:=property.1
    have noBackward:=property.2.1
    change forward=false at noForward
    change backward=false at noBackward
    cases noForward
    cases noBackward
    rfl

/-- Both graph/source inverses now include actual real-flag separation,
with no native parent-acceptance or desired PGOOD predicate in the source. -/
noncomputable def electionMOriginalFixedAGraphIndependentChildrenRealFlagsLabels
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) :
    LabelIso (ElectionMOriginalFixedAGraph permutation false)
      (Sigma (ElectionMSourceAForwardFlagChoice vertices (permutation:=permutation))) :=
  (electionMOriginalFixedAGraphIndependentSourceLabels vertices permutation false).trans
    (electionMSourceIndependentARealFlagLabels vertices permutation)

/-- Literal actual flag census: zero for fewer than TWO children,
ONE for exactly TWO, and TWO for at least THREE. -/
theorem election_M_source_ENTIRE_original_A_D_real_flag_count_HAS_exact_M_low_port_exclusions
    {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U}
    (data : {data : ElectionSPFixedFrameSectionData permutation false // ElectionMSourceAChildrenOnly data}) :
    finiteCardinality ⟨electionMSourceAForwardFlagChoiceListing vertices data⟩=
      if (quotientListing vertices data.val.fst.partition.val).elements.length<2 then 0
      else if (quotientListing vertices data.val.fst.partition.val).elements.length<3 then 1 else 2 := by
  rw [cardinality_from_listing _ (electionMSourceAForwardFlagChoiceListing vertices data)]
  let count:=(quotientListing vertices data.val.fst.partition.val).elements.length
  change ((subtypeListing boolListing (fun flag=>if flag=true then 2≤count else 3≤count)).elements.length)=if count<2 then 0 else if count<3 then 1 else 2
  rw [subtypeListing_length]
  by_cases small : count<2
  · have notTwo : ¬2≤count:=by omega
    have notThree : ¬3≤count:=by omega
    simp [boolListing,notTwo,notThree,small]
  · by_cases middle : count<3
    · have equal : count=2:=by omega
      simp [boolListing,equal]
    · have two : 2≤count:=by omega
      have three : 3≤count:=by omega
      simp [boolListing,two,three,small,middle]

/-- The ENTIRE original ordinary A-sector M graph count is the sum of
those exact real-flag choices over ALL independent physical A/D children.
This joins the corrections to full graph/source inverses at EVERY order. -/
theorem election_M_source_ENTIRE_full_original_ordinary_A_sector_M_GRAPH_count_IS_ALL_children_exact_flag_SUM
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) :
    finiteCardinality ⟨electionMOriginalFixedAGraphListing vertices permutation false⟩=
      ((electionMSourceAChildrenOnlyListing vertices permutation).elements.map (fun data=>
        if (quotientListing vertices data.val.fst.partition.val).elements.length<2 then 0
        else if (quotientListing vertices data.val.fst.partition.val).elements.length<3 then 1 else 2)).sum := by
  let sources:=electionMSourceAChildrenOnlyListing vertices permutation
  let flags:=fun data : {data : ElectionSPFixedFrameSectionData permutation false // ElectionMSourceAChildrenOnly data}=>electionMSourceAForwardFlagChoiceListing vertices data
  let labels:=electionMOriginalFixedAGraphIndependentChildrenRealFlagsLabels vertices permutation
  have counted:=cardinality_bijection ⟨electionMOriginalFixedAGraphListing vertices permutation false⟩
    ⟨sigmaListing sources flags⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  refine counted.trans ((cardinality_sigma sources (fun data=>⟨flags data⟩) ⟨sigmaListing sources flags⟩).trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro data _
  exact election_M_source_ENTIRE_original_A_D_real_flag_count_HAS_exact_M_low_port_exclusions vertices data

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- For EVERY complete actual native output in the A sector, the full
original M frame coefficient is exactly the independent A/D/THREE-port
source count. The executable parent-acceptance test is derived away,
while the SAME full native output code remains, with BOTH pole modes. -/
theorem election_M_source_ENTIRE_ALL_full_native_A_output_frame_counts_ARE_independent_A_D_sources
    {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U} {exchange : Bool}
    (frame : ElectionSPFixedProfileFrame permutation exchange) (state : ElectionOriginalBlockFiniteState)
    (tag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature state)=2) :
    electionRMTMarkedMNumericFrameCoefficient vertices frame state=
      finiteCardinality ⟨subtypeListing (electionSPBranchSpineSectionListing vertices exchange frame.partition)
        (fun family=>ElectionMSourceIndependentAFrame vertices ⟨frame,family⟩ ∧ electionSPFixedFrameSectionNative vertices ⟨frame,family⟩=state)⟩ := by
  let source:=fun family : ElectionSPBranchSpineSection exchange frame.partition=>
    ElectionRMTMarkedMFrameFilter vertices ⟨frame,family⟩ ∧ electionSPFixedFrameSectionNative vertices ⟨frame,family⟩=state
  let target:=fun family : ElectionSPBranchSpineSection exchange frame.partition=>
    ElectionMSourceIndependentAFrame vertices ⟨frame,family⟩ ∧ electionSPFixedFrameSectionNative vertices ⟨frame,family⟩=state
  have compatible family : source family↔target family := by
    have precise:=election_M_source_ENTIRE_actual_native_M_A_sector_filter_IFF_independent_A_D_and_THREE_ports vertices ⟨frame,family⟩
    constructor
    · rintro ⟨accepted,same⟩
      have output:=congrArg (fun native : ElectionOriginalBlockFiniteState=>electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature native)) same
      exact ⟨precise.mp ⟨accepted,output.trans tag⟩,same⟩
    · rintro ⟨independent,same⟩
      exact ⟨(precise.mpr independent).1,same⟩
  let labels : LabelIso {family // source family} {family // target family}:={
    forward family:=⟨family.val,(compatible family.val).mp family.property⟩
    backward family:=⟨family.val,(compatible family.val).mpr family.property⟩
    left_inverse _:=rfl
    right_inverse _:=rfl
  }
  exact (election_rmt_marked_SET_ENTIRE_frame_native_count_IS_numeric_coefficient vertices frame state).symm.trans
    (cardinality_bijection ⟨subtypeListing (electionSPBranchSpineSectionListing vertices exchange frame.partition) source⟩
      ⟨subtypeListing (electionSPBranchSpineSectionListing vertices exchange frame.partition) target⟩
      labels.forward labels.backward labels.left_inverse labels.right_inverse)

/-- The independent flag-free A/D stock has at least ONE actual class:
the original A child supplies it, not an assumed positive size. -/
theorem election_M_source_ENTIRE_independent_A_D_children_HAVE_actual_positive_class_count
    {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U}
    (data : {data : ElectionSPFixedFrameSectionData permutation false // ElectionMSourceAChildrenOnly data}) :
    0<(quotientListing vertices data.val.fst.partition.val).elements.length := by
  obtain ⟨A,_,_⟩:=data.property.2.2
  exact List.length_pos_of_mem ((quotientListing vertices data.val.fst.partition.val).complete A)

/-- The original A/D flag factor has exactly the literal correction for
ZERO other children and for ONE other child; TWO flags remain thereafter.
The total class count is positive by the actual independent A child. -/
theorem election_M_source_ENTIRE_original_A_D_flag_count_IS_ZERO_ONE_TWO_by_other_D_count
    {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U}
    (data : {data : ElectionSPFixedFrameSectionData permutation false // ElectionMSourceAChildrenOnly data}) :
    finiteCardinality ⟨electionMSourceAForwardFlagChoiceListing vertices data⟩=
      if (quotientListing vertices data.val.fst.partition.val).elements.length-1=0 then 0
      else if (quotientListing vertices data.val.fst.partition.val).elements.length-1=1 then 1 else 2 := by
  rw [election_M_source_ENTIRE_original_A_D_real_flag_count_HAS_exact_M_low_port_exclusions]
  have positive:=election_M_source_ENTIRE_independent_A_D_children_HAVE_actual_positive_class_count vertices data
  by_cases small : (quotientListing vertices data.val.fst.partition.val).elements.length<2
  · have zero : (quotientListing vertices data.val.fst.partition.val).elements.length-1=0:=by omega
    rw [ite_eq_left small,ite_eq_left zero]
  · rw [ite_eq_right small]
    have notZero : ¬(quotientListing vertices data.val.fst.partition.val).elements.length-1=0:=by omega
    rw [ite_eq_right notZero]
    by_cases middle : (quotientListing vertices data.val.fst.partition.val).elements.length<3
    · have one : (quotientListing vertices data.val.fst.partition.val).elements.length-1=1:=by omega
      rw [ite_eq_left middle,ite_eq_left one]
    · have notOne : ¬(quotientListing vertices data.val.fst.partition.val).elements.length-1=1:=by omega
      rw [ite_eq_right middle,ite_eq_right notOne]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The independent M A/D children are the full original fixed,
flag-free A/D frames, with the same physical quotient and S spines. -/
noncomputable def electionMSourceAChildrenOriginalFixedFrameLabels {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) :
    LabelIso {data : ElectionSPFixedFrameSectionData permutation false // ElectionMSourceAChildrenOnly data}
      {frame : ElectionOriginalParallelAChildFrame U // electionSPParallelSeriesProfileAction false permutation frame.val=frame.val} where
  forward data:=by
    let fixed:=(electionSPFixedProfileFrameSectionLabels vertices permutation false).backward data.val
    exact ⟨⟨fixed.val,data.property.1,data.property.2.1,data.property.2.2⟩,fixed.property⟩
  backward frame:=by
    let coded:=(electionSPFixedProfileFrameSectionLabels vertices permutation false).forward ⟨frame.val.val,frame.property⟩
    exact ⟨coded,frame.val.property.1,frame.val.property.2.1,frame.val.property.2.2⟩
  left_inverse data:=by
    apply Subtype.ext
    exact (electionSPFixedProfileFrameSectionLabels vertices permutation false).right_inverse data.val
  right_inverse frame:=by
    apply Subtype.ext
    apply Subtype.ext
    rfl

abbrev ElectionMOriginalAFrameRealFlagChoice {U : Type} (vertices : FiniteListing U)
    (frame : ElectionOriginalParallelAChildFrame U) :=
  {flag : Bool // if flag=true then 2≤(quotientListing vertices frame.val.partition).elements.length
    else 3≤(quotientListing vertices frame.val.partition).elements.length}

noncomputable def electionMOriginalAFrameRealFlagChoiceListing {U : Type} (vertices : FiniteListing U)
    (frame : ElectionOriginalParallelAChildFrame U) :=
  subtypeListing boolListing (fun flag=>if flag=true then 2≤(quotientListing vertices frame.val.partition).elements.length
    else 3≤(quotientListing vertices frame.val.partition).elements.length)

noncomputable def electionMOriginalFixedAGraphOriginalFramesRealFlagsLabels {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) :
    LabelIso (ElectionMOriginalFixedAGraph permutation false)
      (Sigma (fun frame : {frame : ElectionOriginalParallelAChildFrame U //
        electionSPParallelSeriesProfileAction false permutation frame.val=frame.val}=>ElectionMOriginalAFrameRealFlagChoice vertices frame.val)) := by
  let base:=electionMSourceAChildrenOriginalFixedFrameLabels vertices permutation
  let flags : LabelIso (Sigma (ElectionMSourceAForwardFlagChoice vertices (permutation:=permutation)))
      (Sigma (fun frame : {frame : ElectionOriginalParallelAChildFrame U //
        electionSPParallelSeriesProfileAction false permutation frame.val=frame.val}=>ElectionMOriginalAFrameRealFlagChoice vertices frame.val)) := {
    forward pair:=⟨base.forward pair.fst,pair.snd⟩
    backward pair:=⟨base.backward pair.fst,pair.snd⟩
    left_inverse pair:=by
      apply Sigma.ext (base.left_inverse pair.fst)
      rfl
    right_inverse pair:=by
      apply Sigma.ext (base.right_inverse pair.fst)
      rfl
  }
  exact (electionMOriginalFixedAGraphIndependentChildrenRealFlagsLabels vertices permutation).trans flags

/-- Exactly ONE genuine D child: TWO physical classes in all,
including the uniquely determined A class. -/
noncomputable def electionMOriginalAOrdinaryFixedOneDFrameListing {U : Type}
    (vertices : FiniteListing U) (permutation : LabelIso U U) :=
  subtypeListing (electionOriginalParallelAOrdinaryFixedFrameListing vertices permutation)
    (fun frame=>(quotientListing vertices frame.val.val.partition).elements.length=2)

theorem election_M_source_ENTIRE_original_fixed_A_frame_real_flag_count
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U)
    (frame : {frame : ElectionOriginalParallelAChildFrame U //
      electionSPParallelSeriesProfileAction false permutation frame.val=frame.val}) :
      (electionMOriginalAFrameRealFlagChoiceListing vertices frame.val).elements.length=
        if (quotientListing vertices frame.val.val.partition).elements.length<2 then 0
        else if (quotientListing vertices frame.val.val.partition).elements.length<3 then 1 else 2 := by
    exact (cardinality_from_listing _ (electionMOriginalAFrameRealFlagChoiceListing vertices frame.val)).symm.trans
      (election_M_source_ENTIRE_original_A_D_real_flag_count_HAS_exact_M_low_port_exclusions vertices
        ((electionMSourceAChildrenOriginalFixedFrameLabels vertices permutation).backward frame))

theorem election_M_source_ENTIRE_actual_A_D_frame_weighted_low_port_sum
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U)
    (xs : List {frame : ElectionOriginalParallelAChildFrame U //
      electionSPParallelSeriesProfileAction false permutation frame.val=frame.val}) :
      (xs.map (fun frame=>if (quotientListing vertices frame.val.val.partition).elements.length<2 then 0
        else if (quotientListing vertices frame.val.val.partition).elements.length<3 then 1 else 2)).sum+
      2*selectionSize xs (fun frame=>¬ElectionOriginalParallelFrameMultiple frame.val)+
      selectionSize xs (fun frame=>(quotientListing vertices frame.val.val.partition).elements.length=2)=2*xs.length := by
    induction xs with
    | nil=>rfl
    | cons frame xs ih=>
      obtain ⟨A,_,_⟩:=frame.val.property.2.2
      have positive:=List.length_pos_of_mem ((quotientListing vertices frame.val.val.partition).complete A)
      have multiple:=election_rmt_virtual_ENTIRE_listing_TWO_distinct_IFF_count (quotientListing vertices frame.val.val.partition)
      by_cases small : (quotientListing vertices frame.val.val.partition).elements.length<2
      · have noMultiple : ¬ElectionOriginalParallelFrameMultiple frame.val:=by
          intro yes
          have two:=multiple.mp yes
          omega
        have notTwo : ¬(quotientListing vertices frame.val.val.partition).elements.length=2:=by omega
        simp [selectionSize,small,noMultiple,notTwo] at ih ⊢
        omega
      · have yesMultiple : ElectionOriginalParallelFrameMultiple frame.val:=multiple.mpr (by omega)
        by_cases middle : (quotientListing vertices frame.val.val.partition).elements.length<3
        · have two : (quotientListing vertices frame.val.val.partition).elements.length=2:=by omega
          simp [selectionSize,yesMultiple,two] at ih ⊢
          omega
        · have notTwo : ¬(quotientListing vertices frame.val.val.partition).elements.length=2:=by omega
          simp [selectionSize,small,middle,yesMultiple,notTwo] at ih ⊢
          omega

/-- All original A-sector M graphs, with both exact low-port
populations restored, give TWO choices per complete physical A/D frame. -/
theorem election_M_source_ENTIRE_original_A_M_GRAPH_low_port_correction_ALL_complete_LISTINGS
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U)
    (graphs : FiniteListing (ElectionMOriginalFixedAGraph permutation false))
    (frames : FiniteListing {frame : ElectionOriginalParallelAChildFrame U //
      electionSPParallelSeriesProfileAction false permutation frame.val=frame.val}) :
    graphs.elements.length+
      2*(subtypeListing frames (fun frame=>¬ElectionOriginalParallelFrameMultiple frame.val)).elements.length+
      (subtypeListing frames (fun frame=>(quotientListing vertices frame.val.val.partition).elements.length=2)).elements.length=
      2*frames.elements.length := by
  let flags:=fun frame : {frame : ElectionOriginalParallelAChildFrame U //
    electionSPParallelSeriesProfileAction false permutation frame.val=frame.val}=>electionMOriginalAFrameRealFlagChoiceListing vertices frame.val
  let iso:=electionMOriginalFixedAGraphOriginalFramesRealFlagsLabels vertices permutation
  have counted:=bijection_listing_length graphs
    (sigmaListing frames flags) iso.forward iso.backward iso.left_inverse iso.right_inverse
  have sigmaSize : (sigmaListing frames flags).elements.length=
      (frames.elements.map (fun frame=>(flags frame).elements.length)).sum :=
    listSigma_length frames.elements (fun frame=>(flags frame).elements)
  have weights : frames.elements.map (fun frame=>(flags frame).elements.length)=
      frames.elements.map (fun frame=>if (quotientListing vertices frame.val.val.partition).elements.length<2 then 0
        else if (quotientListing vertices frame.val.val.partition).elements.length<3 then 1 else 2) :=
    List.map_congr_left (fun frame _=>election_M_source_ENTIRE_original_fixed_A_frame_real_flag_count vertices permutation frame)
  rw [counted,sigmaSize,weights]
  change _+2*(subtypeListing frames (fun frame=>¬ElectionOriginalParallelFrameMultiple frame.val)).elements.length+
    (subtypeListing frames (fun frame=>(quotientListing vertices frame.val.val.partition).elements.length=2)).elements.length=_
  rw [selection_size_listing,selection_size_listing]
  exact election_M_source_ENTIRE_actual_A_D_frame_weighted_low_port_sum vertices permutation frames.elements

theorem election_M_source_ENTIRE_original_A_M_GRAPH_PLUS_TWO_empty_D_PLUS_ONE_D_IS_TWO_all_AD_frames
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) :
    (electionMOriginalFixedAGraphListing vertices permutation false).elements.length+
      2*(electionOriginalParallelAOrdinaryFixedNoDFrameListing vertices permutation).elements.length+
      (electionMOriginalAOrdinaryFixedOneDFrameListing vertices permutation).elements.length=
      2*(electionOriginalParallelAOrdinaryFixedFrameListing vertices permutation).elements.length :=
  election_M_source_ENTIRE_original_A_M_GRAPH_low_port_correction_ALL_complete_LISTINGS vertices permutation
    (electionMOriginalFixedAGraphListing vertices permutation false)
    (electionOriginalParallelAOrdinaryFixedFrameListing vertices permutation)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

abbrev ElectionMSourceFixedNativeTagSpine (tag : Nat) {U : Type} (labels : LabelIso U U) :=
  {spine : {s : ElectionSPPhysicalSeriesSpine U // 2≤(electionSPSeriesSpineFactorWord s).length} //
    electionSPPhysicalSpineAction false spine.val labels=spine.val ∧
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative spine.val))=tag}

abbrev ElectionMSourceSelectedNativeTagSection (tag : Nat) {U : Type} {labels : LabelIso U U}
    (partition : EquivariantSetPartition labels)
    (selected : {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C}) :=
  {payload : EquivariantSection
      (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition) (electionOriginalParallelFixedClassPredicate partition selected))
      (fun C => ElectionSPBranchSpineFiber partition.val C.val)
      (restrictedSectionStep (equivariantPartitionBlockPermutation partition) (electionOriginalParallelFixedClassPredicate partition selected)
        (ElectionSPBranchSpineFiber partition.val) (electionSPBranchSpineSectionStep false partition)) //
    ∀ C,electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (payload.val C).val))=tag}

noncomputable def electionMSourceSelectedNativeTagFixedSpineExtract (tag : Nat) {U : Type} {labels : LabelIso U U}
    (partition : EquivariantSetPartition labels)
    (selected : {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C})
    (payload : ElectionMSourceSelectedNativeTagSection tag partition selected) :
    ElectionMSourceFixedNativeTagSpine tag (invariantSubsetPermutation labels (electionOriginalParallelFixedClassSupport partition selected)) := by
  let quotient := equivariantPartitionBlockPermutation partition
  let pick := electionOriginalParallelFixedClassPredicate partition selected
  let base : {C : Quotient partition.val // pick.val C} := ⟨selected.val,rfl⟩
  have same : (invariantSubsetPermutation quotient pick).forward base=base := Subtype.ext selected.property
  have coherent : HEq (electionSPBranchSpineSectionStep false partition selected.val (payload.val.val base)) (payload.val.val base) :=
    (heq_of_eq (payload.val.property base)).trans (dependent_values_heq payload.val.val same)
  have fixed := (election_parallel_A_physical_ENTIRE_same_CLASS_step_HEQ_IFF_actual_SUPPORT_ACTION_FIXED partition.val
    selected.val (quotient.forward selected.val) selected.property (equivariantPartitionFiberStep partition selected.val)
    (invariantSubsetPermutation labels (electionOriginalParallelFixedClassSupport partition selected))
    (fun _ => rfl) (payload.val.val base) (electionSPBranchSpineSectionStep false partition selected.val (payload.val.val base)) rfl).mp coherent
  exact ⟨payload.val.val base,fixed,payload.property base⟩

noncomputable def electionMSourceSelectedNativeTagFixedSpineRecover (tag : Nat) {U : Type} {labels : LabelIso U U}
    (partition : EquivariantSetPartition labels)
    (selected : {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C})
    (spine : ElectionMSourceFixedNativeTagSpine tag
      (invariantSubsetPermutation labels (electionOriginalParallelFixedClassSupport partition selected))) :
    ElectionMSourceSelectedNativeTagSection tag partition selected := by
  let quotient := equivariantPartitionBlockPermutation partition
  let pick := electionOriginalParallelFixedClassPredicate partition selected
  let base : {C : Quotient partition.val // pick.val C} := ⟨selected.val,rfl⟩
  let family := fun C : {C : Quotient partition.val // pick.val C} =>
    (C.property.symm ▸ spine.val : ElectionSPBranchSpineFiber partition.val C.val)
  have familyHEq (C : {C : Quotient partition.val // pick.val C}) : HEq (family C) spine.val :=
    eqRec_heq (φ := ElectionSPBranchSpineFiber partition.val) C.property.symm spine.val
  have baseStep : HEq (electionSPBranchSpineSectionStep false partition selected.val spine.val) spine.val :=
    (election_parallel_A_physical_ENTIRE_same_CLASS_step_HEQ_IFF_actual_SUPPORT_ACTION_FIXED partition.val
      selected.val (quotient.forward selected.val) selected.property (equivariantPartitionFiberStep partition selected.val)
      (invariantSubsetPermutation labels (electionOriginalParallelFixedClassSupport partition selected))
      (fun _ => rfl) spine.val (electionSPBranchSpineSectionStep false partition selected.val spine.val) rfl).mpr spine.property.1
  have coherent (C : {C : Quotient partition.val // pick.val C}) :
      electionSPBranchSpineSectionStep false partition C.val (family C)=family ((invariantSubsetPermutation quotient pick).forward C) := by
    have atBase : HEq (electionSPBranchSpineSectionStep false partition C.val (family C))
        (electionSPBranchSpineSectionStep false partition base.val (family base)) :=
      dependent_values_heq (fun D : {C : Quotient partition.val // pick.val C} =>
        electionSPBranchSpineSectionStep false partition D.val (family D)) (Subtype.ext C.property)
    exact eq_of_heq (atBase.trans (baseStep.trans (familyHEq ((invariantSubsetPermutation quotient pick).forward C)).symm))
  refine ⟨⟨family,coherent⟩,?_⟩
  intro C
  exact (congrArg (fun state => electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature state))
    (election_parallel_A_physical_ENTIRE_class_EQUALITY_transport_preserves_FULL_native_CODE partition.val C.val selected.val C.property spine.val)).trans spine.property.2

/-- Both selected section/fixed spine inverses preserve the full physical support and actual native tag. -/
noncomputable def electionMSourceSelectedNativeTagFixedSpineLabels (tag : Nat) {U : Type} {labels : LabelIso U U}
    (partition : EquivariantSetPartition labels)
    (selected : {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C}) :
    LabelIso (ElectionMSourceSelectedNativeTagSection tag partition selected)
      (ElectionMSourceFixedNativeTagSpine tag
        (invariantSubsetPermutation labels (electionOriginalParallelFixedClassSupport partition selected))) where
  forward := electionMSourceSelectedNativeTagFixedSpineExtract tag partition selected
  backward := electionMSourceSelectedNativeTagFixedSpineRecover tag partition selected
  left_inverse payload := by
    apply Subtype.ext
    apply Subtype.ext
    funext C
    exact eq_of_heq ((eqRec_heq (φ := ElectionSPBranchSpineFiber partition.val) C.property.symm (payload.val.val ⟨selected.val,rfl⟩)).trans
      (dependent_values_heq payload.val.val (show C=⟨selected.val,rfl⟩ from Subtype.ext C.property)).symm)
  right_inverse spine := by
    apply Subtype.ext
    apply Subtype.ext
    rfl


end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

abbrev ElectionMSourceFixedNativeTagGraph (tag : Nat) {U : Type} (labels : LabelIso U U) :=
  {graph : {g : {G : Sum (Fin 2) U→Sum (Fin 2) U→Prop // ElectionSPActualNonemptyParallelBranch G} //
    transportedRelation (electionSPPhysicalPoleActionLabels false labels) g.val=g.val} //
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode graph.val.val (Sum.inl 0) (Sum.inl 1)))=tag}

noncomputable def electionMSourceFixedNativeTagSpineReturnLabels (tag : Nat) {U : Type} (labels : LabelIso U U) :
    LabelIso (ElectionMSourceFixedNativeTagSpine tag labels)
      {branch : ElectionSPReturnFixedBranch labels false // electionOriginalNetworkClosureTag
        (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative branch.val.val))=tag} where
  forward spine := ⟨⟨spine.val,Subtype.ext spine.property.1⟩,spine.property.2⟩
  backward branch := ⟨branch.val.val,congrArg Subtype.val branch.val.property,branch.property⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

noncomputable def electionMSourceFixedNativeTagSpineConjugacyLabels (tag : Nat) {U W : Type}
    (source : FiniteListing U) (target : FiniteListing W) (physical : LabelIso U W)
    (first : LabelIso U U) (second : LabelIso W W)
    (commutes : ∀ v,physical.forward (first.forward v)=second.forward (physical.forward v)) :
    LabelIso (ElectionMSourceFixedNativeTagSpine tag first) (ElectionMSourceFixedNativeTagSpine tag second) := by
  let iso := electionSPReturnBranchConjugacyLabels source target physical first second commutes false
  let before := fun branch : ElectionSPReturnFixedBranch first false => electionOriginalNetworkClosureTag
    (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative branch.val.val))=tag
  let after := fun branch : ElectionSPReturnFixedBranch second false => electionOriginalNetworkClosureTag
    (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative branch.val.val))=tag
  have marks branch : after (iso.forward branch) ↔ before branch := by
    change electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionSPSeriesSpineNative (iso.forward branch).val.val))=tag ↔ _
    rw [election_sp_phase_ENTIRE_conjugacy_native source target physical first second commutes false branch]
  exact (electionMSourceFixedNativeTagSpineReturnLabels tag first).trans
    ((markedSubtypeLabels iso before after marks).trans (electionMSourceFixedNativeTagSpineReturnLabels tag second).symm)

noncomputable def electionMSourceFixedNativeTagGraphSpineLabels (tag : Nat) {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso (ElectionMSourceFixedNativeTagGraph tag labels) (ElectionMSourceFixedNativeTagSpine tag labels) := by
  let iso := electionSPActualFixedBranchSeriesLabels vertices labels false
  let graphMark := fun graph : {g : {G : Sum (Fin 2) U→Sum (Fin 2) U→Prop // ElectionSPActualNonemptyParallelBranch G} //
    transportedRelation (electionSPPhysicalPoleActionLabels false labels) g.val=g.val} =>
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode graph.val.val (Sum.inl 0) (Sum.inl 1)))=tag
  let spineMark := fun spine : {s : {spine : ElectionSPPhysicalSeriesSpine U // 2≤(electionSPSeriesSpineFactorWord spine).length} //
    electionSPPhysicalSpineAction false s.val labels=s.val} =>
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative spine.val.val))=tag
  have marks graph : spineMark (iso.forward graph) ↔ graphMark graph := by
    change electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionSPSeriesSpineNative (iso.forward graph).val.val))=tag ↔ _
    rw [election_parallel_A_physical_ENTIRE_actual_FIXED_S_SOURCE_full_NATIVE_CODE vertices labels graph]
  let restricted := markedSubtypeLabels iso graphMark spineMark marks
  let flatten : LabelIso {spine // spineMark spine} (ElectionMSourceFixedNativeTagSpine tag labels) := {
    forward := fun spine => ⟨spine.val.val,spine.val.property,spine.property⟩
    backward := fun spine => ⟨⟨spine.val,spine.property.1⟩,spine.property.2⟩
    left_inverse := fun _ => rfl
    right_inverse := fun _ => rfl }
  exact restricted.trans flatten


/-- A whole homogeneous section on ONE actual class restricts and
recovers on that class, retaining its complete physical S spine. -/
noncomputable def electionMSourceSingleClassSelectedNativeTagLabels (tag : Nat) {U : Type} {labels : LabelIso U U}
    (partition : EquivariantSetPartition labels)
    (selected : {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C})
    (single : ∀ C : Quotient partition.val,C=selected.val) :
    LabelIso (ElectionOriginalParallelHomogeneousBranchSection false partition tag)
      (ElectionMSourceSelectedNativeTagSection tag partition selected) where
  forward payload:=⟨⟨fun C=>payload.val.val C.val,fun C=>payload.val.property C.val⟩,fun C=>payload.property C.val⟩
  backward payload:=⟨⟨fun C=>payload.val.val ⟨C,single C⟩,fun C=>payload.val.property ⟨C,single C⟩⟩,
    fun C=>payload.property ⟨C,single C⟩⟩
  left_inverse _:=rfl
  right_inverse _:=rfl

abbrev ElectionMSourceSingleClassPartition {U : Type} (labels : LabelIso U U) :=
  {partition : EquivariantSetPartition labels // ∃ C : Quotient partition.val,∀ D : Quotient partition.val,D=C}

noncomputable def electionMSourceSingleClassPartitionSelected {U : Type} {labels : LabelIso U U}
    (partition : ElectionMSourceSingleClassPartition labels) :
    {C : Quotient partition.val.val // (equivariantPartitionBlockPermutation partition.val).forward C=C} :=
  ⟨Classical.choose partition.property,Classical.choose_spec partition.property _⟩

theorem election_M_source_ENTIRE_single_class_partition_UNIQUE {U : Type} {labels : LabelIso U U}
    (first second : ElectionMSourceSingleClassPartition labels) : first=second := by
  have universal (partition : ElectionMSourceSingleClassPartition labels) : partition.val.val=electionRMTUniversalPartition U := by
    apply election_rmt_top_ENTIRE_no_two_cells_partition_universal
    rintro ⟨C,D,different⟩
    obtain ⟨A,single⟩:=partition.property
    exact different ((single C).trans (single D).symm)
  exact Subtype.ext (Subtype.ext ((universal first).trans (universal second).symm))

noncomputable def electionMSourceSingleClassSupportPhysicalLabels {U : Type} {labels : LabelIso U U}
    (partition : ElectionMSourceSingleClassPartition labels) :
    LabelIso {v : U // (electionOriginalParallelFixedClassSupport partition.val
      (electionMSourceSingleClassPartitionSelected partition)).val v} U where
  forward:=Subtype.val
  backward v:=⟨v,Classical.choose_spec partition.property _⟩
  left_inverse _:=rfl
  right_inverse _:=rfl

/-- Every ONE-class homogeneous physical D assembly is exactly one
whole original fixed S-D graph on the SAME private population. -/
noncomputable def electionMSourceSingleDPartitionWholeSDGraphLabels {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U)
    (partition : ElectionMSourceSingleClassPartition labels) :
    LabelIso (ElectionOriginalParallelHomogeneousBranchSection false partition.val 12)
      (ElectionOriginalFixedSeriesResidualGraph labels .d) := by
  let selected:=electionMSourceSingleClassPartitionSelected partition
  let pick:=electionOriginalParallelFixedClassSupport partition.val selected
  let selectedSpines:=(electionMSourceSingleClassSelectedNativeTagLabels 12 partition.val selected
    (Classical.choose_spec partition.property)).trans
    (electionMSourceSelectedNativeTagFixedSpineLabels 12 partition.val selected)
  let moved:=electionMSourceFixedNativeTagSpineConjugacyLabels 12 (subtypeListing vertices pick.val) vertices
    (electionMSourceSingleClassSupportPhysicalLabels partition) (invariantSubsetPermutation labels pick) labels (fun _=>rfl)
  let graphs:=(electionMSourceFixedNativeTagGraphSpineLabels 12 vertices labels).symm
  let original : LabelIso (ElectionMSourceFixedNativeTagGraph 12 labels)
      (ElectionOriginalFixedSeriesResidualGraph labels .d) := {
    forward graph:=⟨graph.val,(election_D_return_ENTIRE_actual_D_TAG_IFF_original_D_GRAPH_residual vertices graph.val.val.val).mp graph.property⟩
    backward graph:=⟨graph.val,(election_D_return_ENTIRE_actual_D_TAG_IFF_original_D_GRAPH_residual vertices graph.val.val.val).mpr graph.property⟩
    left_inverse _:=rfl
    right_inverse _:=rfl
  }
  exact selectedSpines.trans (moved.trans (graphs.trans original))

abbrev ElectionMSourceSingleDAssembly {U : Type} (labels : LabelIso U U) :=
  {assembly : ElectionOriginalParallelPhysicalDAssembly labels //
    ∃ C : Quotient assembly.fst.val,∀ D : Quotient assembly.fst.val,D=C}

noncomputable def electionMSourceSingleClassPartitionOfSDGraph {U : Type}
    (labels : LabelIso U U) (graph : ElectionOriginalFixedSeriesResidualGraph labels .d) :
    ElectionMSourceSingleClassPartition labels := by
  let point:=Classical.choice graph.val.val.property.2.1
  exact ⟨⟨electionRMTUniversalPartition U,fun _ _=>Iff.rfl⟩,
    Quotient.mk _ point,fun D=>election_rmt_top_ENTIRE_universal_classes_equal D _⟩

/-- Both whole original fixed S-D graph/single-D assembly inverses.
The actual nonempty private stock and unique class are derived. -/
noncomputable def electionMSourceSingleDAssemblyWholeSDGraphLabels {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso (ElectionMSourceSingleDAssembly labels) (ElectionOriginalFixedSeriesResidualGraph labels .d) := by
  let fiber:=fun partition : ElectionMSourceSingleClassPartition labels=>
    ElectionOriginalParallelHomogeneousBranchSection false partition.val 12
  let flatten : LabelIso (ElectionMSourceSingleDAssembly labels) (Sigma fiber) := {
    forward data:=⟨⟨data.val.fst,data.property⟩,data.val.snd⟩
    backward data:=⟨⟨data.fst.val,data.snd⟩,data.fst.property⟩
    left_inverse _:=rfl
    right_inverse _:=rfl
  }
  let fibers : LabelIso (Sigma fiber)
      (Sigma (fun _ : ElectionMSourceSingleClassPartition labels=>ElectionOriginalFixedSeriesResidualGraph labels .d)) := {
    forward data:=⟨data.fst,(electionMSourceSingleDPartitionWholeSDGraphLabels vertices labels data.fst).forward data.snd⟩
    backward data:=⟨data.fst,(electionMSourceSingleDPartitionWholeSDGraphLabels vertices labels data.fst).backward data.snd⟩
    left_inverse data:=congrArg (fun value=>(Sigma.mk data.fst value : Sigma fiber))
      ((electionMSourceSingleDPartitionWholeSDGraphLabels vertices labels data.fst).left_inverse data.snd)
    right_inverse data:=congrArg (fun value=>(Sigma.mk data.fst value :
      Sigma (fun _ : ElectionMSourceSingleClassPartition labels=>ElectionOriginalFixedSeriesResidualGraph labels .d)))
      ((electionMSourceSingleDPartitionWholeSDGraphLabels vertices labels data.fst).right_inverse data.snd)
  }
  let collapse : LabelIso (Sigma (fun _ : ElectionMSourceSingleClassPartition labels=>ElectionOriginalFixedSeriesResidualGraph labels .d))
      (ElectionOriginalFixedSeriesResidualGraph labels .d) := {
    forward data:=data.snd
    backward graph:=⟨electionMSourceSingleClassPartitionOfSDGraph labels graph,graph⟩
    left_inverse data:=congrArg (fun partition=>
      (Sigma.mk partition data.snd : Sigma (fun _ : ElectionMSourceSingleClassPartition labels=>ElectionOriginalFixedSeriesResidualGraph labels .d)))
      (election_M_source_ENTIRE_single_class_partition_UNIQUE _ data.fst)
    right_inverse _:=rfl
  }
  exact flatten.trans (fibers.trans collapse)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_M_source_ENTIRE_listing_count_ONE_IFF_actual_single_class {V : Type}
    (vertices : FiniteListing V) : vertices.elements.length=1 ↔ ∃ C : V,∀ D : V,D=C := by
  constructor
  · intro count
    cases word : vertices.elements with
    | nil=>simp only [word,List.length_nil] at count;omega
    | cons C tail=>
      have empty : tail=[]:=by
        cases tail with
        | nil=>rfl
        | cons b bs=>simp only [word,List.length_cons] at count;omega
      refine ⟨C,?_⟩
      intro D
      have member:=vertices.complete D
      rw [word,empty] at member
      exact List.mem_singleton.mp member
  · rintro ⟨C,single⟩
    let one : FiniteListing V:=⟨[C],by simp,fun D=>by simp [single D]⟩
    exact listing_length_independent vertices one

/-- The chosen A class accounts for exactly ONE quotient cell;
all remaining classes are the actual complementary physical partition. -/
theorem election_M_source_ENTIRE_selected_class_count_IS_ONE_PLUS_actual_complement_class_count
    {U : Type} (vertices : FiniteListing U) {labels : LabelIso U U}
    (partition : EquivariantSetPartition labels)
    (selected : {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C}) :
    (quotientListing vertices partition.val).elements.length=1+
      (quotientListing (subtypeListing vertices (fun v=>¬(electionOriginalParallelFixedClassSupport partition selected).val v))
        (equivariantPartitionRestriction partition (complementInvariantPredicate labels
          (electionOriginalParallelFixedClassSupport partition selected))).val).elements.length := by
  let support:=electionOriginalParallelFixedClassSupport partition selected
  let left:=equivariantPartitionRestriction partition support
  let right:=equivariantPartitionRestriction partition (complementInvariantPredicate labels support)
  let leftVertices:=subtypeListing vertices support.val
  let rightVertices:=subtypeListing vertices (fun v=>¬support.val v)
  obtain ⟨anchor,member⟩:=election_parallel_A_physical_ENTIRE_actual_FIXED_class_SUPPORT_nonempty partition selected
  have single : ∀ C D : Quotient left.val,C=D := by
    intro C D
    induction C using Quotient.inductionOn with
    | h a=>
      induction D using Quotient.inductionOn with
      | h b=>exact Quotient.sound (show partition.val.r a.val b.val from Quotient.exact (a.property.trans b.property.symm))
  have leftCount : (quotientListing leftVertices left.val).elements.length=1 :=
    (election_M_source_ENTIRE_listing_count_ONE_IFF_actual_single_class (quotientListing leftVertices left.val)).mpr
      ⟨Quotient.mk _ ⟨anchor,member⟩,fun C=>single C _⟩
  let iso:=joinedPartitionBlockLabels labels support left right
  have counted:=bijection_listing_length (sumListing (quotientListing leftVertices left.val) (quotientListing rightVertices right.val))
    (quotientListing vertices (joinEquivariantPartitions labels support left right).val)
    iso.forward iso.backward iso.left_inverse iso.right_inverse
  have joined:=join_restrict_saturated_equivariant_partition partition support
    (election_parallel_D_complement_ENTIRE_actual_A_CLASS_physical_SUPPORT_SATURATED partition selected)
  have same:=congrArg (fun p : EquivariantSetPartition labels=>(quotientListing vertices p.val).elements.length) joined
  have lengthSum : (sumListing (quotientListing leftVertices left.val) (quotientListing rightVertices right.val)).elements.length=
      (quotientListing leftVertices left.val).elements.length+(quotientListing rightVertices right.val).elements.length := by
    simp only [sumListing,List.length_append,List.length_map]
  exact (counted.symm.trans lengthSum).trans (congrArg (fun n=>n+(quotientListing rightVertices right.val).elements.length) leftCount)
    |> fun result=>same.symm.trans result

/-- TWO classes in the original selected-A frame are equivalent to
ONE actual class in its complementary D population. -/
theorem election_M_source_ENTIRE_original_TWO_classes_IFF_single_actual_D_complement
    {U : Type} (vertices : FiniteListing U) {labels : LabelIso U U}
    (partition : EquivariantSetPartition labels)
    (selected : {C : Quotient partition.val // (equivariantPartitionBlockPermutation partition).forward C=C}) :
    (quotientListing vertices partition.val).elements.length=2 ↔
      ∃ C : Quotient (equivariantPartitionRestriction partition (complementInvariantPredicate labels
        (electionOriginalParallelFixedClassSupport partition selected))).val,∀ D,D=C := by
  have count:=election_M_source_ENTIRE_selected_class_count_IS_ONE_PLUS_actual_complement_class_count vertices partition selected
  have one:=election_M_source_ENTIRE_listing_count_ONE_IFF_actual_single_class
    (quotientListing (subtypeListing vertices (fun v=>¬(electionOriginalParallelFixedClassSupport partition selected).val v))
      (equivariantPartitionRestriction partition (complementInvariantPredicate labels
        (electionOriginalParallelFixedClassSupport partition selected))).val)
  exact ⟨fun two=>one.mp (by omega),fun single=>by have equal:=one.mpr single;omega⟩

/-- The independent support allocation carries exactly the original
remaining physical quotient, so the ONE-D correction has the genuine
single-class D-assembly predicate in both directions. -/
theorem election_M_source_ENTIRE_original_ONE_D_FRAME_IFF_single_D_independent_allocation
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U)
    (frame : {frame : ElectionOriginalParallelAChildFrame U // electionSPParallelSeriesProfileAction false labels frame.val=frame.val}) :
    (quotientListing vertices frame.val.val.partition).elements.length=2 ↔
      ∃ C : Quotient ((electionOriginalParallelFixedFrameIndependentSupportAllocationLabels vertices labels).forward frame).snd.snd.fst.val,
        ∀ D,D=C := by
  exact election_M_source_ENTIRE_original_TWO_classes_IFF_single_actual_D_complement vertices
    (electionOriginalParallelFixedFramePartition labels frame)
    ⟨electionOriginalParallelASelectedClass frame.val,
      election_parallel_A_support_ENTIRE_actual_SELECTED_A_class_IS_fixed_by_original_QUOTIENT_action vertices labels frame⟩

abbrev ElectionMSourceIndependentSAOneDGraphs {U : Type} (labels : LabelIso U U) :=
  Sigma (fun support : ElectionOriginalParallelNonemptyInvariantSupport labels=>
    ElectionOriginalFixedSeriesAGraph (invariantSubsetPermutation labels support.val) ×
      ElectionOriginalFixedSeriesResidualGraph (invariantSubsetPermutation labels (complementInvariantPredicate labels support.val)) .d)

/-- BOTH original ONE-D frame/independent S-A-times-S-D graph
allocation inverses over all invariant physical supports. -/
noncomputable def electionMOriginalOneDFrameIndependentSASDGraphLabels {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso {frame : {frame : ElectionOriginalParallelAChildFrame U //
        electionSPParallelSeriesProfileAction false labels frame.val=frame.val} //
      (quotientListing vertices frame.val.val.partition).elements.length=2}
      (ElectionMSourceIndependentSAOneDGraphs labels) := by
  let whole:=electionOriginalParallelFixedFrameIndependentSupportAllocationLabels vertices labels
  let before:=fun frame : {frame : ElectionOriginalParallelAChildFrame U //
    electionSPParallelSeriesProfileAction false labels frame.val=frame.val}=>
      (quotientListing vertices frame.val.val.partition).elements.length=2
  let after:=fun allocation : ElectionOriginalParallelIndependentSupportAllocation labels=>
    ∃ C : Quotient allocation.snd.snd.fst.val,∀ D,D=C
  let restrict:=markedSubtypeLabels whole before after
    (fun frame=>(election_M_source_ENTIRE_original_ONE_D_FRAME_IFF_single_D_independent_allocation vertices labels frame).symm)
  let split : LabelIso {allocation : ElectionOriginalParallelIndependentSupportAllocation labels // after allocation}
      (Sigma (fun support : ElectionOriginalParallelNonemptyInvariantSupport labels=>
        ElectionOriginalFixedSeriesAGraph (invariantSubsetPermutation labels support.val) ×
          ElectionMSourceSingleDAssembly (invariantSubsetPermutation labels (complementInvariantPredicate labels support.val)))) := {
    forward allocation:=⟨allocation.val.fst,allocation.val.snd.fst,⟨allocation.val.snd.snd,allocation.property⟩⟩
    backward allocation:=⟨⟨allocation.fst,allocation.snd.fst,allocation.snd.snd.val⟩,allocation.snd.snd.property⟩
    left_inverse _:=rfl
    right_inverse _:=rfl
  }
  let fibers : LabelIso (Sigma (fun support : ElectionOriginalParallelNonemptyInvariantSupport labels=>
      ElectionOriginalFixedSeriesAGraph (invariantSubsetPermutation labels support.val) ×
        ElectionMSourceSingleDAssembly (invariantSubsetPermutation labels (complementInvariantPredicate labels support.val))))
      (ElectionMSourceIndependentSAOneDGraphs labels) := {
    forward allocation:=⟨allocation.fst,allocation.snd.fst,
      (electionMSourceSingleDAssemblyWholeSDGraphLabels (subtypeListing vertices (fun v=>¬allocation.fst.val.val v))
        (invariantSubsetPermutation labels (complementInvariantPredicate labels allocation.fst.val))).forward allocation.snd.snd⟩
    backward allocation:=⟨allocation.fst,allocation.snd.fst,
      (electionMSourceSingleDAssemblyWholeSDGraphLabels (subtypeListing vertices (fun v=>¬allocation.fst.val.val v))
        (invariantSubsetPermutation labels (complementInvariantPredicate labels allocation.fst.val))).backward allocation.snd.snd⟩
    left_inverse allocation:=congrArg (fun graph=>(Sigma.mk allocation.fst (allocation.snd.fst,graph) :
      Sigma (fun support : ElectionOriginalParallelNonemptyInvariantSupport labels=>
        ElectionOriginalFixedSeriesAGraph (invariantSubsetPermutation labels support.val) ×
          ElectionMSourceSingleDAssembly (invariantSubsetPermutation labels (complementInvariantPredicate labels support.val)))))
      ((electionMSourceSingleDAssemblyWholeSDGraphLabels (subtypeListing vertices (fun v=>¬allocation.fst.val.val v))
        (invariantSubsetPermutation labels (complementInvariantPredicate labels allocation.fst.val))).left_inverse allocation.snd.snd)
    right_inverse allocation:=congrArg (fun graph=>(Sigma.mk allocation.fst (allocation.snd.fst,graph) : ElectionMSourceIndependentSAOneDGraphs labels))
      ((electionMSourceSingleDAssemblyWholeSDGraphLabels (subtypeListing vertices (fun v=>¬allocation.fst.val.val v))
        (invariantSubsetPermutation labels (complementInvariantPredicate labels allocation.fst.val))).right_inverse allocation.snd.snd)
  }
  exact restrict.trans (split.trans fibers)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionMOriginalAOneDSupportConvolution {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) : Nat :=
  ((electionOriginalParallelNonemptyInvariantSupportListing vertices labels).elements.map (fun support=>
    (electionOriginalParallelSupportSAGraphListing vertices support).elements.length*
      (electionOriginalFixedSeriesResidualGraphListing (subtypeListing vertices (fun v=>¬support.val.val v))
        (invariantSubsetPermutation labels (complementInvariantPredicate labels support.val)) .d).elements.length)).sum

/-- The exact ONE-D correction counts the full independent S-A and
S-D graphs on complementary invariant physical stocks, at EVERY order. -/
theorem election_M_source_ENTIRE_original_ONE_D_FRAME_count_IS_actual_S_A_times_S_D_support_convolution_ALL_LISTINGS
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U)
    (frames : FiniteListing {frame : {frame : ElectionOriginalParallelAChildFrame U //
        electionSPParallelSeriesProfileAction false labels frame.val=frame.val} //
      (quotientListing vertices frame.val.val.partition).elements.length=2})
    (supports : FiniteListing (ElectionOriginalParallelNonemptyInvariantSupport labels))
    (aGraphs : ∀ support : ElectionOriginalParallelNonemptyInvariantSupport labels,
      FiniteListing (ElectionOriginalFixedSeriesAGraph (invariantSubsetPermutation labels support.val)))
    (dGraphs : ∀ support : ElectionOriginalParallelNonemptyInvariantSupport labels,
      FiniteListing (ElectionOriginalFixedSeriesResidualGraph
        (invariantSubsetPermutation labels (complementInvariantPredicate labels support.val)) .d)) :
    frames.elements.length=(supports.elements.map (fun support=>
      (aGraphs support).elements.length*(dGraphs support).elements.length)).sum := by
  let independent:=sigmaListing supports (fun support=>productListing (aGraphs support) (dGraphs support))
  let iso:=electionMOriginalOneDFrameIndependentSASDGraphLabels vertices labels
  have counted:=bijection_listing_length frames independent iso.forward iso.backward iso.left_inverse iso.right_inverse
  have total:=listSigma_length supports.elements (fun support=>(productListing (aGraphs support) (dGraphs support)).elements)
  have products:=List.map_congr_left (l:=supports.elements)
    (fun support _=>listProduct_length (aGraphs support).elements (dGraphs support).elements)
  exact counted.trans (total.trans (congrArg List.sum products))

theorem election_M_source_ENTIRE_original_ONE_D_FRAME_count_IS_actual_S_A_times_S_D_support_convolution
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    (electionMOriginalAOrdinaryFixedOneDFrameListing vertices labels).elements.length=
      electionMOriginalAOneDSupportConvolution vertices labels :=
  election_M_source_ENTIRE_original_ONE_D_FRAME_count_IS_actual_S_A_times_S_D_support_convolution_ALL_LISTINGS
    vertices labels (electionMOriginalAOrdinaryFixedOneDFrameListing vertices labels)
    (electionOriginalParallelNonemptyInvariantSupportListing vertices labels)
    (electionOriginalParallelSupportSAGraphListing vertices)
    (fun support=>electionOriginalFixedSeriesResidualGraphListing (subtypeListing vertices (fun v=>¬support.val.val v))
      (invariantSubsetPermutation labels (complementInvariantPredicate labels support.val)) .d)

noncomputable def electionMOriginalAOneDNumericPairWeight (selected remainder : NumericCycleProfile) : Nat :=
  electionOriginalNumericSAGraphCount selected*electionOriginalNumericSResidualSourceEvaluator .d remainder

theorem election_M_source_ENTIRE_actual_ONE_D_support_convolution_IS_ALL_invariant_PROFILE_SUM {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    electionMOriginalAOneDSupportConvolution vertices labels=
      ((invariantPredicateListing vertices labels).elements.map (fun support =>
        electionMOriginalAOneDNumericPairWeight (actualMarkedNumericProfile vertices labels support)
          (actualUnmarkedNumericProfile vertices labels support))).sum := by
  let weight := fun support : InvariantPredicate labels =>
    (electionOriginalFixedSeriesAGraphListing (subtypeListing vertices support.val) (invariantSubsetPermutation labels support)).elements.length*
      (electionOriginalFixedSeriesResidualGraphListing (subtypeListing vertices (fun v => ¬support.val v))
        (invariantSubsetPermutation labels (complementInvariantPredicate labels support)) .d).elements.length
  have normalized (support : InvariantPredicate labels) : weight support=
      electionMOriginalAOneDNumericPairWeight (actualMarkedNumericProfile vertices labels support)
        (actualUnmarkedNumericProfile vertices labels support) :=
    (congrArg (fun a => a*(electionOriginalFixedSeriesResidualGraphListing
      (subtypeListing vertices (fun v => ¬support.val v))
      (invariantSubsetPermutation labels (complementInvariantPredicate labels support)) .d).elements.length)
      (election_parallel_numeric_A0_ENTIRE_original_physical_FIXED_S_A_count_IS_actual_numeric_PROFILE
        (subtypeListing vertices support.val) (invariantSubsetPermutation labels support))).trans
        (congrArg (fun d => electionOriginalNumericSAGraphCount (actualMarkedNumericProfile vertices labels support)*d)
          (election_S_residual_source_ENTIRE_ALL_original_PHYSICAL_fixed_S_GRAPH_counts_IS_genuine_UNFUELLED_SOURCE
            (subtypeListing vertices (fun v => ¬support.val v))
            (invariantSubsetPermutation labels (complementInvariantPredicate labels support)) .d))
  have filtered := weighted_subtype_sum (invariantPredicateListing vertices labels)
    (fun support => ∃ v : U,support.val v) weight
  refine filtered.trans (congrArg List.sum (List.map_congr_left (fun support _ => ?_)))
  by_cases inhabited : ∃ v : U,support.val v
  · exact (ite_eq_left inhabited).trans (normalized support)
  · have emptyA := election_parallel_numeric_A0_ENTIRE_actual_S_A_GRAPH_count_EMPTY_population_ZERO
      (subtypeListing vertices support.val) (invariantSubsetPermutation labels support)
      (fun v => inhabited ⟨v.val,v.property⟩)
    have zero : weight support=0 := by
      change (electionOriginalFixedSeriesAGraphListing _ _).elements.length*_=0
      rw [emptyA,Nat.zero_mul]
    exact (ite_eq_right inhabited).trans (zero.symm.trans (normalized support))


theorem election_M_source_ENTIRE_actual_ONE_D_correction_IS_full_numeric_S_A_S_D_convolution
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    (electionMOriginalAOrdinaryFixedOneDFrameListing vertices labels).elements.length=
      electionHeadNumericWholeConvolution electionOriginalNumericSAGraphCount
        (electionOriginalNumericSResidualSourceEvaluator .d) (actualPermutationNumericProfile vertices labels) :=
  (election_M_source_ENTIRE_original_ONE_D_FRAME_count_IS_actual_S_A_times_S_D_support_convolution vertices labels).trans
    ((election_M_source_ENTIRE_actual_ONE_D_support_convolution_IS_ALL_invariant_PROFILE_SUM vertices labels).trans
      (election_head_product_ENTIRE_actual_PHYSICAL_support_sum_IS_numeric_WHOLE_convolution vertices labels
        electionOriginalNumericSAGraphCount (electionOriginalNumericSResidualSourceEvaluator .d)
        election_parallel_numeric_A0_ENTIRE_actual_S_A_count_PROFILE_inventory_invariant
        (election_S_residual_source_ENTIRE_ALL_genuine_UNFUELLED_getters_PROFILE_inventory_invariant .d)))

/-- Full original M A-sector graph count, genuine zero-D S-A
correction, and genuine ONE-D S-A*S-D correction give the actual
TWO-choice S-A*SET(D) census. No parent grammar is assumed. -/
theorem election_M_source_ENTIRE_original_A_M_GRAPH_PLUS_TWO_S_A_PLUS_S_A_S_D_IS_TWO_S_A_SET_D
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    (electionMOriginalFixedAGraphListing vertices labels false).elements.length+
      2*electionOriginalNumericSAGraphCount (actualPermutationNumericProfile vertices labels)+
      electionHeadNumericWholeConvolution electionOriginalNumericSAGraphCount
        (electionOriginalNumericSResidualSourceEvaluator .d) (actualPermutationNumericProfile vertices labels)=
      2*electionOriginalNumericSASetDSupportConvolution (actualPermutationNumericProfile vertices labels) := by
  have original:=election_M_source_ENTIRE_original_A_M_GRAPH_PLUS_TWO_empty_D_PLUS_ONE_D_IS_TWO_all_AD_frames vertices labels
  rw [election_parallel_support_ENTIRE_original_EMPTY_D_fixed_FRAME_count_EQUALS_WHOLE_actual_FIXED_S_A_GRAPH_count,
    election_parallel_numeric_A0_ENTIRE_original_physical_FIXED_S_A_count_IS_actual_numeric_PROFILE,
    election_M_source_ENTIRE_actual_ONE_D_correction_IS_full_numeric_S_A_S_D_convolution,
    election_parallel_support_ENTIRE_original_FIXED_frame_count_EQUALS_actual_SUPPORT_CONVOLUTION,
    election_parallel_numeric_A0_D_ENTIRE_original_physical_SUPPORT_CONVOLUTION_IS_exact_CYCLE_BINOMIAL_coefficient] at original
  exact original

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_M_source_ENTIRE_literal_PMRA_weighted_product_observation (bound : Nat)
    (first second third : ElectionRationalCycleTable) (firstBounded : ElectionRationalCycleBounded bound first)
    (firstOrdered : ElectionRationalCycleOrdered first) (secondBounded : ElectionRationalCycleBounded bound second)
    (thirdBounded : ElectionRationalCycleBounded bound third)
    (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionRationalCycleMul bound first
      (electionRationalCycleAdd bound [electionRationalCycleScale bound second 2,
        electionRationalCycleScale bound electionRationalCycleOne (-2),
        electionRationalCycleScale bound third (-1)])) observe=
      2*electionRationalCycleObservation (electionRationalCycleMul bound first second) observe-
        2*electionRationalCycleObservation first observe-
        electionRationalCycleObservation (electionRationalCycleMul bound first third) observe := by
  have bounded : ∀ table,table∈[electionRationalCycleScale bound second 2,
      electionRationalCycleScale bound electionRationalCycleOne (-2),
        electionRationalCycleScale bound third (-1)]→ElectionRationalCycleBounded bound table := by
    intro table member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl <;> exact election_rational_cycle_ENTIRE_clean_bounded bound _
  have inner p : electionRationalCycleObservation
      (electionRationalCycleAdd bound [electionRationalCycleScale bound second 2,
        electionRationalCycleScale bound electionRationalCycleOne (-2),
        electionRationalCycleScale bound third (-1)])
      (fun q => if p.sum+q.sum≤bound then observe (sortedMassList (p++q)) else 0)=
      2*electionRationalCycleObservation second (fun q => if p.sum+q.sum≤bound then observe (sortedMassList (p++q)) else 0)+
      (-2)*electionRationalCycleObservation electionRationalCycleOne
        (fun q => if p.sum+q.sum≤bound then observe (sortedMassList (p++q)) else 0)+
      (-1)*electionRationalCycleObservation third
        (fun q => if p.sum+q.sum≤bound then observe (sortedMassList (p++q)) else 0) := by
    rw [election_rational_cycle_ENTIRE_add_bounded_observation bound _ bounded]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
    rw [election_rational_cycle_ENTIRE_scale_bounded_observation bound second secondBounded,
      election_rational_cycle_ENTIRE_scale_bounded_observation bound electionRationalCycleOne
        (election_rational_cycle_ENTIRE_one_bounded bound),
      election_rational_cycle_ENTIRE_scale_bounded_observation bound third thirdBounded]
    exact (Rat.add_assoc _ _ _).symm
  rw [election_rational_cycle_ENTIRE_mul_observation]
  rw [show (fun p => electionRationalCycleObservation
      (electionRationalCycleAdd bound [electionRationalCycleScale bound second 2,
        electionRationalCycleScale bound electionRationalCycleOne (-2),
        electionRationalCycleScale bound third (-1)])
        (fun q => if p.sum+q.sum≤bound then observe (sortedMassList (p++q)) else 0))=
      (fun p => 2*electionRationalCycleObservation second
        (fun q => if p.sum+q.sum≤bound then observe (sortedMassList (p++q)) else 0)+
        (-2)*electionRationalCycleObservation electionRationalCycleOne
          (fun q => if p.sum+q.sum≤bound then observe (sortedMassList (p++q)) else 0)+
        (-1)*electionRationalCycleObservation third
          (fun q => if p.sum+q.sum≤bound then observe (sortedMassList (p++q)) else 0)) from funext inner]
  rw [election_rational_cycle_ENTIRE_observation_add,election_rational_cycle_ENTIRE_observation_add,
    election_rational_cycle_ENTIRE_observation_scalar,election_rational_cycle_ENTIRE_observation_scalar,
    election_rational_cycle_ENTIRE_observation_scalar,
    ←election_rational_cycle_ENTIRE_mul_observation,←election_rational_cycle_ENTIRE_mul_observation,
    ←election_rational_cycle_ENTIRE_mul_observation,
    election_rational_cycle_ENTIRE_mul_one_bounded_ordered_observation bound first firstBounded firstOrdered]
  simp only [Rat.neg_mul,Rat.one_mul,Rat.sub_eq_add_neg]


/-- The literal scalar M A sector of the actual source: original
three S-A ports, genuine MD, TWO units and the genuine S-D port. -/
noncomputable def electionMOriginalPMRAScalarSourceIndex (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleMul bound (electionOriginalA0ScalarSourceIndex bound)
    (electionRationalCycleAdd bound [electionRationalCycleScale bound (electionOriginalMDScalarSourceIndex bound) 2,
      electionRationalCycleScale bound electionRationalCycleOne (-2),
      electionRationalCycleScale bound (electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator .d)) (-1)])

theorem election_M_source_ENTIRE_original_A_M_GRAPH_normalized_count_IS_TWO_SUPPORT_MINUS_TWO_S_A_MINUS_S_A_S_D
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    mkRat ((electionMOriginalFixedAGraphListing vertices labels false).elements.length : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels))=
      2*mkRat (electionOriginalNumericSASetDSupportConvolution (actualPermutationNumericProfile vertices labels) : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels))-
      2*electionOriginalSACycleCoefficient (actualPermutationNumericProfile vertices labels)-
      mkRat (electionHeadNumericWholeConvolution electionOriginalNumericSAGraphCount
        (electionOriginalNumericSResidualSourceEvaluator .d) (actualPermutationNumericProfile vertices labels) : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels)) := by
  let profile:=actualPermutationNumericProfile vertices labels
  let z:=numericCycleCentralizerFactor profile
  have positive : z≠0:=Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive profile)
  have twice (n : Nat) : mkRat ((2 : Int)*(n : Int)) z=2*mkRat (n : Int) z := by
    change _=mkRat 2 1*_
    rw [Rat.mkRat_mul_mkRat,Nat.one_mul]
  have counted:=congrArg (fun n : Nat=>mkRat (n : Int) z)
    (election_M_source_ENTIRE_original_A_M_GRAPH_PLUS_TWO_S_A_PLUS_S_A_S_D_IS_TWO_S_A_SET_D vertices labels)
  simp only [Int.natCast_add,Int.natCast_mul,show ((2 : Nat) : Int)=(2 : Int) from rfl] at counted
  rw [mk_rat_common_den_add _ _ _ positive,mk_rat_common_den_add _ _ _ positive,twice,twice] at counted
  have subtract:=congrArg (fun value : Rat=>value-
    mkRat (electionHeadNumericWholeConvolution electionOriginalNumericSAGraphCount
      (electionOriginalNumericSResidualSourceEvaluator .d) profile : Int) z-
    2*mkRat (electionOriginalNumericSAGraphCount profile : Int) z) counted
  rw [Rat.add_sub_cancel,Rat.add_sub_cancel] at subtract
  change _=_ at subtract
  exact subtract.trans (by
    simp only [Rat.sub_eq_add_neg]
    rw [Rat.add_assoc,Rat.add_comm (-mkRat (electionHeadNumericWholeConvolution electionOriginalNumericSAGraphCount
      (electionOriginalNumericSResidualSourceEvaluator .d) profile : Int) z),←Rat.add_assoc]
    rfl)

/-- ENTIRE original ordinary M A-sector graph count equals the
literal PMRA getter at its actual inventory and full centralizer,
for EVERY physical stock/permutation and every sufficient cutoff. -/
theorem election_M_source_ENTIRE_ALL_original_PHYSICAL_A_M_GRAPH_counts_IS_literal_PMRA_getter
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (bound : Nat)
    (within : vertices.elements.length≤bound) :
    mkRat ((electionMOriginalFixedAGraphListing vertices labels false).elements.length : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels))=
      electionRationalCycleGet (electionMOriginalPMRAScalarSourceIndex bound)
        (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels)) := by
  let sd:=electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator .d)
  let profile:=actualPermutationNumericProfile vertices labels
  have inRange : numericCycleProfileWeight profile≤bound:=by
    rw [actual_permutation_numeric_profile_weight]
    exact within
  have sdGet (p : NumericCycleProfile) (small : numericCycleProfileWeight p≤bound) :
      electionRationalCycleGet sd (unrestrictedCycleProfileWord p)=
        mkRat (electionOriginalNumericSResidualSourceEvaluator .d p : Int) (numericCycleCentralizerFactor p) := by
    rw [election_rmt_sparse_ENTIRE_native_component_ALL_profile_getter bound _
      (election_S_residual_source_ENTIRE_ALL_genuine_UNFUELLED_getters_PROFILE_inventory_invariant .d),ite_eq_left small]
  have product:=election_head_product_ENTIRE_actual_SOURCE_MUL_IS_complete_WHOLE_support_coefficient bound
    electionOriginalNumericSAGraphCount (electionOriginalNumericSResidualSourceEvaluator .d)
    (electionOriginalA0ScalarSourceIndex bound) sd
    (election_P_A_scalar_ENTIRE_literal_A0_source_ORDERED bound) (election_rmt_sparse_ENTIRE_native_component_ordered bound _)
    (election_P_A_scalar_ENTIRE_literal_A0_source_UNIQUE bound) (election_rmt_sparse_ENTIRE_native_component_unique bound _)
    (election_P_A_scalar_ENTIRE_literal_A0_source_ALL_original_S_A_coefficient bound) sdGet profile inRange
  have law:=election_M_source_ENTIRE_literal_PMRA_weighted_product_observation bound
    (electionOriginalA0ScalarSourceIndex bound) (electionOriginalMDScalarSourceIndex bound) sd
    (election_rational_cycle_ENTIRE_clean_bounded bound _) (election_P_A_scalar_ENTIRE_literal_A0_source_ORDERED bound)
    (election_rational_cycle_ENTIRE_exp0_state_bounded bound _ bound)
    (election_rational_cycle_ENTIRE_clean_bounded bound _)
    (fun key=>if key=unrestrictedCycleProfileWord profile then 1 else 0)
  rw [election_rational_cycle_ENTIRE_observation_actual_get _ (election_rational_cycle_ENTIRE_mul_unique bound _ _),
    election_rational_cycle_ENTIRE_observation_actual_get _ (election_rational_cycle_ENTIRE_mul_unique bound _ _),
    election_rational_cycle_ENTIRE_observation_actual_get _ (election_P_A_scalar_ENTIRE_literal_A0_source_UNIQUE bound),
    election_rational_cycle_ENTIRE_observation_actual_get _ (election_rational_cycle_ENTIRE_mul_unique bound _ _),
    election_P_A_scalar_ENTIRE_literal_A0_times_MD_IS_ENTIRE_original_SUPPORT_GRAPH_count bound profile inRange,
    election_P_A_scalar_ENTIRE_literal_A0_source_ALL_original_S_A_coefficient bound profile inRange,product] at law
  exact (election_M_source_ENTIRE_original_A_M_GRAPH_normalized_count_IS_TWO_SUPPORT_MINUS_TWO_S_A_MINUS_S_A_S_D vertices labels).trans law.symm

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_M_source_ENTIRE_literal_MD_and_actual_POINTED_MD_dictionaries_HAVE_complete_alphabets
    (bound : Nat) : ElectionAVNetworkCycleTableCanonical bound (electionOriginalMDScalarSourceIndex bound) ∧
      ElectionAVNetworkCycleTableCanonical bound (electionOriginalPointedMDScalarSourceIndex bound) := by
  have positive:=election_network_rooted_ENTIRE_original_MD_source_POSITIVE_keys bound
  exact ⟨⟨election_P_A_scalar_ENTIRE_literal_MD_source_UNIQUE bound,
    election_P_A_scalar_ENTIRE_literal_MD_source_ORDERED bound,positive,
    election_rational_cycle_ENTIRE_exp0_state_bounded bound _ bound⟩,
    ⟨election_rational_cycle_ENTIRE_mul_unique bound _ _,election_rational_cycle_ENTIRE_mul_ordered bound _ _,
      election_rational_cycle_ENTIRE_mul_positive_keys bound _ _ positive
        (election_rmt_sparse_ENTIRE_native_component_positive_keys bound _),
      election_rational_cycle_ENTIRE_clean_bounded bound _⟩⟩

/-- The true pointed MD caller counts the SAME whole physical D
assembly on Option U, with the exact ordinary/full centralizer ratio. -/
theorem election_M_source_ENTIRE_literal_POINTED_MD_HAS_exact_original_physical_UNIT_extension
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (bound : Nat)
    (within : vertices.elements.length≤bound) :
    electionRationalCycleGet (electionOriginalPointedMDScalarSourceIndex bound)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels))=
      (((actualPermutationNumericProfile vertices labels).multiplicity 1+1 : Nat) : Rat)*
        electionRationalCycleGet (electionOriginalMDScalarSourceIndex (bound+1))
          (unrestrictedCycleProfileWord (actualPermutationNumericProfile (optionListing vertices) (protectedOptionLabels labels))) := by
  have size : (optionListing vertices).elements.length≤bound+1:=by
    rw [election_ring_pointed_ENTIRE_actual_OPTION_population_size_IS_original_plus_ONE]
    omega
  have low:=election_D_pointing_ENTIRE_ALL_original_PHYSICAL_WHOLE_POINTED_D_counts_IS_literal_genuine_SOURCE_product vertices labels bound within
  have high:=election_P_A_scalar_ENTIRE_literal_MD_source_ALL_original_D_ASSEMBLY_coefficient (bound+1)
    (actualPermutationNumericProfile (optionListing vertices) (protectedOptionLabels labels))
    (by rw [actual_permutation_numeric_profile_weight];exact size)
  have count:=election_parallel_numeric_D_ENTIRE_original_physical_FULL_D_ASSEMBLY_count_IS_actual_numeric_PROFILE
    (optionListing vertices) (protectedOptionLabels labels)
  change _=mkRat (electionOriginalNumericDAssemblyCount _ : Int) _ at high
  rw [←count] at high
  exact low.symm.trans ((election_ring_pointed_ENTIRE_actual_fixed_private_none_normalized_GRAPH_count_cancels_FULL_unit_factor
    vertices labels (electionOriginalParallelPhysicalDAssemblyListing (optionListing vertices) (protectedOptionLabels labels)).elements.length).trans
      (congrArg (fun value : Rat=>(((actualPermutationNumericProfile vertices labels).multiplicity 1+1 : Nat) : Rat)*value) high.symm))

noncomputable def electionMSourceGenuineMDBodyDual (bound : Nat) : ElectionAVSourceCycleDual :=
  (electionRationalCycleAdams bound (electionOriginalMDScalarSourceIndex (bound+1)) 1,
    electionOriginalPointedMDScalarSourceIndex bound)

/-- The genuine MD and pointed-MD source columns have FULL fixed
private-hole semantics at the required shifted cutoff. -/
theorem election_M_source_ENTIRE_genuine_MD_BOTH_columns_HAVE_full_original_fixed_HOLE_semantics
    (bound : Nat) : ElectionRMTRingFixedPrivateHoleDualModels bound (electionMSourceGenuineMDBodyDual bound)
      (electionOriginalMDScalarSourceIndex (bound+1)) := by
  constructor
  · intro observe
    change electionRationalCycleObservation (electionRationalCycleAdams bound _ 1) observe=_
    rw [election_rational_cycle_ENTIRE_Adams_observation]
    simp only [Nat.mul_one,electionPowerSumAdamsKey]
    apply congrArg (electionRationalCycleObservation _)
    funext word
    change (if word.sum≤bound then observe (word.map id) else 0)=_
    rw [List.map_id]
  · intro observe
    apply election_RM_fixed_HOLE_ENTIRE_complete_SOURCE_UNIT_coefficients_DERIVE_ALL_WORD_observations bound _ _
      (election_M_source_ENTIRE_literal_MD_and_actual_POINTED_MD_dictionaries_HAVE_complete_alphabets bound).2
      (election_M_source_ENTIRE_literal_MD_and_actual_POINTED_MD_dictionaries_HAVE_complete_alphabets (bound+1)).1 _ observe
    intro profile within
    let vertices:=numericCycleProfileVertexListing profile
    let labels:=numericCycleProfilePermutation profile
    have same:=numeric_cycle_profile_permutation_inventory profile
    have physical:=election_M_source_ENTIRE_literal_POINTED_MD_HAS_exact_original_physical_UNIT_extension vertices labels bound
      (by rw [numeric_cycle_profile_vertex_weight];exact within)
    have units : (actualPermutationNumericProfile vertices labels).multiplicity 1=profile.multiplicity 1:=congrFun same 1
    rw [election_ring_pointed_ENTIRE_actual_fixed_private_none_WORD_IS_exact_sorted_unit_extension,
      ggf_profile_word_inventory_equal _ _ same,units] at physical
    simpa only [electionRMTRingSourceFixedPrivateHoleCoefficient,unrestricted_profile_word_multiplicity] using physical

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The literal PMRA subexpression, with the same input order and
TWO unit corrections as the actual full PGOOD constructor. -/
def electionMSourceLiteralPMRA {Dual : Type} (ops : ElectionAVNetworkDualOps Dual)
    (s : ElectionOriginalElevenResidual→Dual) (mD : Dual) : Dual :=
  let a0:=ops.add (s .ras0) [s .ras1,s .ra1]
  ops.mul a0 (ops.add (ops.scale mD 2) [ops.scale ops.one (-2),ops.scale (s .d) (-1)])

theorem election_M_source_ENTIRE_actual_literal_PMRA_subexpression_preserves_ALL_dual_source_models
    {L R : Type} {left : ElectionAVNetworkDualOps L} {right : ElectionAVNetworkDualOps R} {related : L→R→Prop}
    (ops : ElectionAVNetworkDualOpsModels left right related)
    (s : ElectionOriginalElevenResidual→L) (t : ElectionOriginalElevenResidual→R) (md : L) (nd : R)
    (series : ∀ residual,related (s residual) (t residual)) (mset : related md nd) :
    related (electionMSourceLiteralPMRA left s md) (electionMSourceLiteralPMRA right t nd) := by
  let a:=ops.add _ _ _ _ (series .ras0) (.cons (series .ras1) (.cons (series .ra1) .nil))
  let flags:=ops.add _ _ _ _ (ops.scale _ _ mset 2)
    (.cons (ops.scale _ _ ops.one (-2)) (.cons (ops.scale _ _ (series .d) (-1)) .nil))
  exact ops.mul _ _ _ _ a flags

noncomputable def electionMSourceGenuinePMRABodyDual (bound : Nat) : ElectionAVSourceCycleDual :=
  electionMSourceLiteralPMRA (electionAVNetworkCycleDualOps bound)
    (electionRMOriginalSeriesBodyDual bound) (electionMSourceGenuineMDBodyDual bound)

/-- The actual graded-dual PMRA has BOTH full original semantics:
all ordinary keys up to N and removal of the actual fixed private
vertex from the COMPLETE original scalar source at N+1. -/
theorem election_M_source_ENTIRE_actual_literal_PMRA_dual_BOTH_columns_HAVE_complete_fixed_HOLE_source_semantics
    (bound : Nat) : ElectionRMTRingFixedPrivateHoleDualModels bound (electionMSourceGenuinePMRABodyDual bound)
      (electionMOriginalPMRAScalarSourceIndex (bound+1)) :=
  election_M_source_ENTIRE_actual_literal_PMRA_subexpression_preserves_ALL_dual_source_models
    (election_ring_pointed_ENTIRE_ALL_actual_DUAL_operations_preserve_FULL_original_fixed_HOLE_source bound)
    (electionRMOriginalSeriesBodyDual bound) (fun residual=>electionRMOriginalBareSSource residual (bound+1))
    (electionMSourceGenuineMDBodyDual bound) (electionOriginalMDScalarSourceIndex (bound+1))
    (election_RM_fixed_HOLE_ENTIRE_ALL_original_S_inputs_BOTH_original_SOURCE_columns_model bound)
    (election_M_source_ENTIRE_genuine_MD_BOTH_columns_HAVE_full_original_fixed_HOLE_semantics bound)

/-- Both actual sparse dual outputs have unique ordered dictionaries.
All signed corrections and both real product-rule terms are present. -/
theorem election_M_source_ENTIRE_actual_literal_PMRA_dual_BOTH_output_dictionaries_UNIQUE_ORDERED_BOUNDED
    (bound : Nat) :
    electionRationalCycleUnique (electionMSourceGenuinePMRABodyDual bound).fst ∧
    ElectionRationalCycleOrdered (electionMSourceGenuinePMRABodyDual bound).fst ∧
    ElectionRationalCycleBounded bound (electionMSourceGenuinePMRABodyDual bound).fst ∧
    electionRationalCycleUnique (electionMSourceGenuinePMRABodyDual bound).snd ∧
    ElectionRationalCycleOrdered (electionMSourceGenuinePMRABodyDual bound).snd ∧
    ElectionRationalCycleBounded bound (electionMSourceGenuinePMRABodyDual bound).snd := by
  refine ⟨election_rational_cycle_ENTIRE_mul_unique bound _ _,election_rational_cycle_ENTIRE_mul_ordered bound _ _,
    election_rational_cycle_ENTIRE_clean_bounded bound _,election_rational_cycle_ENTIRE_add_unique bound _,?_,
    election_rational_cycle_ENTIRE_clean_bounded bound _⟩
  apply election_rational_cycle_ENTIRE_add_ordered
  intro table member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl <;> exact election_rational_cycle_ENTIRE_mul_ordered bound _ _

/-- The protected literal graded dual, at EVERY original physical
population, returns the exact fixed-unit extension of ordinary PMRA. -/
theorem election_M_source_ENTIRE_actual_literal_PMRA_protected_getter_IS_complete_UNIT_extension
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (bound : Nat)
    (within : vertices.elements.length≤bound) :
    electionRationalCycleGet (electionMSourceGenuinePMRABodyDual bound).snd
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels))=
      (((actualPermutationNumericProfile vertices labels).multiplicity 1+1 : Nat) : Rat)*
        electionRationalCycleGet (electionMOriginalPMRAScalarSourceIndex (bound+1))
          (unrestrictedCycleProfileWord (actualPermutationNumericProfile (optionListing vertices) (protectedOptionLabels labels))) := by
  let high:=electionMOriginalPMRAScalarSourceIndex (bound+1)
  let key:=unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels)
  have lowUnique:=(election_M_source_ENTIRE_actual_literal_PMRA_dual_BOTH_output_dictionaries_UNIQUE_ORDERED_BOUNDED bound).2.2.2.1
  have highUnique : electionRationalCycleUnique high:=election_rational_cycle_ENTIRE_mul_unique (bound+1) _ _
  have highOrdered : ElectionRationalCycleOrdered high:=election_rational_cycle_ENTIRE_mul_ordered (bound+1) _ _
  have law:=(election_M_source_ENTIRE_actual_literal_PMRA_dual_BOTH_columns_HAVE_complete_fixed_HOLE_source_semantics bound).2
    (fun word=>if word=key then 1 else 0)
  have same:=(election_ring_pointed_ENTIRE_complete_fixed_private_HOLE_dictionary_has_exact_original_observation bound high
    (fun word=>if word=key then 1 else 0)).symm
  rw [election_rational_cycle_ENTIRE_observation_actual_get _ lowUnique] at law
  have derivativeUnique : electionRationalCycleUnique (electionRMTRingFixedPrivateHoleSource bound high):=
    election_rational_cycle_ENTIRE_add_unique bound _
  rw [election_rational_cycle_ENTIRE_observation_actual_get _ derivativeUnique] at same
  have coefficient:=election_ring_pointed_ENTIRE_complete_private_HOLE_SOURCE_getter_IS_original_fixed_UNIT_coefficient
    bound high highUnique highOrdered key (ggf_profile_word_ordered _) (by
      rw [unrestricted_profile_word_weight,actual_permutation_numeric_profile_weight]
      exact within)
  have result:=law.trans (same.trans coefficient)
  change _=((key.count 1+1 : Nat) : Rat)*electionRationalCycleGet high (sortedMassList (1::key)) at result
  rw [←election_ring_pointed_ENTIRE_actual_fixed_private_none_WORD_IS_exact_sorted_unit_extension,
    unrestricted_profile_word_multiplicity] at result
  exact result

/-- ENTIRE protected original M A-sector graph count over the actual
Option private stock, with the ORDINARY centralizer. The real literal
graded dual supplies the source; its count is derived from the complete
ordinary theorem and the actual fixed-none centralizer identity. -/
theorem election_M_source_ENTIRE_ALL_original_PHYSICAL_protected_A_M_GRAPH_counts_IS_literal_PMRA_dual_getter
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (bound : Nat)
    (within : vertices.elements.length≤bound) :
    mkRat ((electionMOriginalFixedAGraphListing (optionListing vertices) (protectedOptionLabels labels) false).elements.length : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels))=
      electionRationalCycleGet (electionMSourceGenuinePMRABodyDual bound).snd
        (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels)) := by
  rw [election_M_source_ENTIRE_actual_literal_PMRA_protected_getter_IS_complete_UNIT_extension vertices labels bound within]
  have size : (optionListing vertices).elements.length≤bound+1:=by
    rw [election_ring_pointed_ENTIRE_actual_OPTION_population_size_IS_original_plus_ONE]
    omega
  rw [←election_M_source_ENTIRE_ALL_original_PHYSICAL_A_M_GRAPH_counts_IS_literal_PMRA_getter
    (optionListing vertices) (protectedOptionLabels labels) (bound+1) size]
  exact election_ring_pointed_ENTIRE_actual_fixed_private_none_normalized_GRAPH_count_cancels_FULL_unit_factor vertices labels _

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The ordinary literal dual projection preserves the complete
original M A-sector graph coefficient up to the requested cutoff. -/
theorem election_M_source_ENTIRE_ALL_original_PHYSICAL_ordinary_A_M_GRAPH_counts_IS_literal_PMRA_dual_getter
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (bound : Nat)
    (within : vertices.elements.length≤bound) :
    mkRat ((electionMOriginalFixedAGraphListing vertices labels false).elements.length : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels))=
      electionRationalCycleGet (electionMSourceGenuinePMRABodyDual bound).fst
        (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels)) := by
  let key:=unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels)
  have keyFits : key.sum≤bound:=by
    rw [unrestricted_profile_word_weight,actual_permutation_numeric_profile_weight]
    exact within
  have lowUnique:=(election_M_source_ENTIRE_actual_literal_PMRA_dual_BOTH_output_dictionaries_UNIQUE_ORDERED_BOUNDED bound).1
  have highUnique : electionRationalCycleUnique (electionMOriginalPMRAScalarSourceIndex (bound+1)):=
    election_rational_cycle_ENTIRE_mul_unique (bound+1) _ _
  have law:=(election_M_source_ENTIRE_actual_literal_PMRA_dual_BOTH_columns_HAVE_complete_fixed_HOLE_source_semantics bound).1
    (fun word=>if word=key then 1 else 0)
  have mask : (fun word : List Nat=>if word.sum≤bound then (if word=key then (1 : Rat) else 0) else 0)=
      (fun word=>if word=key then (1 : Rat) else 0) := by
    funext word
    by_cases same : word=key
    · subst word
      simp only [keyFits,ite_true]
    · simp only [same,ite_false,ite_self]
  rw [mask,election_rational_cycle_ENTIRE_observation_actual_get _ lowUnique,
    election_rational_cycle_ENTIRE_observation_actual_get _ highUnique] at law
  exact (election_M_source_ENTIRE_ALL_original_PHYSICAL_A_M_GRAPH_counts_IS_literal_PMRA_getter
    vertices labels (bound+1) (by omega)).trans law.symm

noncomputable def electionMSourceGenuinePMRABodyColumn (pointed : Bool) (bound : Nat) : ElectionRationalCycleTable :=
  if pointed then (electionMSourceGenuinePMRABodyDual bound).snd else (electionMSourceGenuinePMRABodyDual bound).fst

noncomputable def electionMOriginalPMRAWholeBodyGraphCount (pointed : Bool) {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) : Nat :=
  if pointed then (electionMOriginalFixedAGraphListing (optionListing vertices) (protectedOptionLabels labels) false).elements.length
  else (electionMOriginalFixedAGraphListing vertices labels false).elements.length

attribute [local irreducible] electionMSourceGenuinePMRABodyDual electionMOriginalFixedAGraphListing electionRationalCycleGet

/-- BOTH actual literal PMRA columns count ENTIRE original physical
M A graphs, with the actual protected none and ORDINARY centralizer,
for EVERY cutoff including ZERO and exact overflow defaults. -/
theorem election_M_source_ENTIRE_actual_literal_PMRA_BOTH_columns_COUNT_original_WHOLE_PHYSICAL_GRAPH_stocks_EVERY_N
    (pointed : Bool) {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (bound : Nat) :
    electionRationalCycleGet (electionMSourceGenuinePMRABodyColumn pointed bound)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels))=
      if vertices.elements.length≤bound then mkRat (electionMOriginalPMRAWholeBodyGraphCount pointed vertices labels : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels)) else 0 := by
  have properties:=election_M_source_ENTIRE_actual_literal_PMRA_dual_BOTH_output_dictionaries_UNIQUE_ORDERED_BOUNDED bound
  have above (outside : ¬vertices.elements.length≤bound) :
      bound<(unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels)).sum:=by
    rw [unrestricted_profile_word_weight,actual_permutation_numeric_profile_weight]
    omega
  cases pointed
  · dsimp only [electionMSourceGenuinePMRABodyColumn,electionMOriginalPMRAWholeBodyGraphCount,ite_false]
    by_cases within : vertices.elements.length≤bound
    · exact (election_M_source_ENTIRE_ALL_original_PHYSICAL_ordinary_A_M_GRAPH_counts_IS_literal_PMRA_dual_getter
        vertices labels bound within).symm.trans (ite_eq_left within).symm
    · exact (election_BC_mirror_ENTIRE_BOUNDED_source_GETTER_above_cutoff_ZERO bound _ properties.1 properties.2.2.1 _
        (above within)).trans (ite_eq_right within).symm
  · dsimp only [electionMSourceGenuinePMRABodyColumn,electionMOriginalPMRAWholeBodyGraphCount,ite_true]
    by_cases within : vertices.elements.length≤bound
    · exact (election_M_source_ENTIRE_ALL_original_PHYSICAL_protected_A_M_GRAPH_counts_IS_literal_PMRA_dual_getter
        vertices labels bound within).symm.trans (ite_eq_left within).symm
    · exact (election_BC_mirror_ENTIRE_BOUNDED_source_GETTER_above_cutoff_ZERO bound _ properties.2.2.2.1 properties.2.2.2.2.2 _
        (above within)).trans (ite_eq_right within).symm

/-- One final native extraction of the COMPLETE coefficient returns
BOTH entire original ordinary/protected M A graph counts at EVERY N. -/
theorem election_M_source_ENTIRE_actual_literal_PMRA_BOTH_columns_native_INTEGER_IS_original_WHOLE_GRAPH_count_EVERY_N
    (pointed : Bool) {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (bound : Nat) :
    (electionRationalCycleGet (electionMSourceGenuinePMRABodyColumn pointed bound)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels))*
      (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels) : Rat)).floor.toNat=
      if vertices.elements.length≤bound then electionMOriginalPMRAWholeBodyGraphCount pointed vertices labels else 0 := by
  rw [election_M_source_ENTIRE_actual_literal_PMRA_BOTH_columns_COUNT_original_WHOLE_PHYSICAL_GRAPH_stocks_EVERY_N]
  by_cases within : vertices.elements.length≤bound
  · simp only [ite_eq_left within]
    rw [election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),
      Rat.floor_intCast,Int.toNat_natCast]
  · simp only [ite_eq_right within,Rat.zero_mul]
    rfl

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The counted PMRA is literally the FIRST summand of the supplied
complete PGOOD caller. Its other actual summands remain unchanged. -/
theorem election_M_source_ENTIRE_supplied_complete_PGOOD_caller_FIRST_summand_IS_counted_literal_PMRA
    {Dual : Type} (ops : ElectionAVNetworkDualOps Dual) (s : ElectionOriginalElevenResidual→Dual) (mC mD : Dual) :
    electionAVBlockLiteralPGood ops s mC mD=
      let b0:=ops.add (s .rbs0) [s .rbs1,s .rb1]
      let pmb:=ops.mul b0 (ops.add (ops.scale mC 2) [ops.scale ops.one (-2),ops.scale (s .c) (-1)])
      let cross:=ops.mul (ops.add mC [ops.scale ops.one (-1)]) (ops.add mD [ops.scale ops.one (-1)])
      let ge2c:=ops.add mC [ops.scale ops.one (-1),ops.scale (s .c) (-1)]
      let ge2d:=ops.add mD [ops.scale ops.one (-1),ops.scale (s .d) (-1)]
      let pme:=ops.add (ops.scale cross 4)
        [ops.scale (ops.mul (s .c) (s .d)) (-1),ops.scale ge2c 2,ops.scale ge2d 2]
      ops.add (electionMSourceLiteralPMRA ops s mD) [pmb,pme] := rfl

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_M_source_ENTIRE_actual_POLE_SWAP_IS_identity_private_physical_action (U : Type) :
    electionSPPhysicalPoleActionLabels true (LabelIso.identity U)=electionSPPoleSwapLabels U := by
  apply label_iso_ext
  intro v
  cases v with
  | inl pole=>rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl|rfl <;> rfl
  | inr v=>rfl

/-- Both complete original marked-M graph maps under actual pole
swap, retaining ALL private vertices, properness and intrinsic M.
The physical permutation can itself fix or exchange the two poles. -/
noncomputable def electionMOriginalMarkedMFixedGraphPoleSwapLabels {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) (exchange : Bool) :
    LabelIso (ElectionRMTOriginalMarkedMFixedGraph labels exchange) (ElectionRMTOriginalMarkedMFixedGraph labels exchange) := by
  let moved (graph : ElectionRMTOriginalMarkedMFixedGraph labels exchange) : ElectionRMTOriginalMarkedMFixedGraph labels exchange:=by
    let raw:=electionRMTOriginalMarkedMGraphAction true (LabelIso.identity U) vertices vertices graph.val
    have same : raw.val=transportedRelation (electionSPPoleSwapLabels U) graph.val.val:=by
      change transportedRelation (electionSPPhysicalPoleActionLabels true (LabelIso.identity U)) graph.val.val=_
      rw [election_M_source_ENTIRE_actual_POLE_SWAP_IS_identity_private_physical_action]
    refine ⟨⟨transportedRelation (electionSPPoleSwapLabels U) graph.val.val,
      Eq.mp (congrArg (fun G=>ElectionOriginalProperBlockCondition G ∧
        ElectionRMTIntrinsicMultiedgePair G (Sum.inl 0) (Sum.inl 1)) same) raw.property⟩,?_⟩
    change transportedRelation (electionSPPhysicalPoleActionLabels exchange labels)
      (transportedRelation (electionSPPoleSwapLabels U) graph.val.val)=
        transportedRelation (electionSPPoleSwapLabels U) graph.val.val
    exact (election_BC_mirror_ENTIRE_actual_POLE_SWAP_commutes_EVERY_physical_return exchange labels graph.val.val).trans
      (congrArg (transportedRelation (electionSPPoleSwapLabels U)) graph.property)
  have twice : ∀ graph,moved (moved graph)=graph:=fun graph=>
    Subtype.ext (Subtype.ext (election_sp_reverse_ENTIRE_literal_poles_twice graph.val.val))
  exact ⟨moved,moved,twice,twice⟩

abbrev ElectionMOriginalFixedBGraph {U : Type} (labels : LabelIso U U) (exchange : Bool) :=
  {graph : ElectionRMTOriginalMarkedMFixedGraph labels exchange //
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode graph.val.val (Sum.inl 0) (Sum.inl 1)))=4}

noncomputable def electionMOriginalFixedBGraphListing {U : Type} (vertices : FiniteListing U)
    (labels : LabelIso U U) (exchange : Bool) : FiniteListing (ElectionMOriginalFixedBGraph labels exchange) :=
  subtypeListing (electionRMTOriginalMarkedMFixedGraphListing vertices labels exchange)
    (fun graph=>electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode graph.val.val (Sum.inl 0) (Sum.inl 1)))=4)

/-- BOTH full original fixed M B/A graph inverses preserve the whole
physical directed graph under pole swap, in BOTH physical pole modes. -/
noncomputable def electionMOriginalFixedBAGraphPoleSwapLabels {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) (exchange : Bool) :
    LabelIso (ElectionMOriginalFixedBGraph labels exchange) (ElectionMOriginalFixedAGraph labels exchange) := by
  let iso:=electionMOriginalMarkedMFixedGraphPoleSwapLabels vertices labels exchange
  refine {forward:=?_,backward:=?_,left_inverse:=?_,right_inverse:=?_}
  · intro graph
    exact ⟨iso.forward graph.val,(election_BC_mirror_ENTIRE_original_ACTUAL_GRAPH_A_B_AND_D_C_swap vertices graph.val.val.val).1.mpr graph.property⟩
  · intro graph
    refine ⟨iso.backward graph.val,(election_BC_mirror_ENTIRE_original_ACTUAL_GRAPH_A_B_AND_D_C_swap vertices
      (iso.backward graph.val).val.val).1.mp ?_⟩
    change electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (transportedRelation (electionSPPoleSwapLabels U)
        (transportedRelation (electionSPPoleSwapLabels U) graph.val.val.val)) (Sum.inl 0) (Sum.inl 1)))=2
    rw [election_sp_reverse_ENTIRE_literal_poles_twice]
    exact graph.property
  · intro graph;exact Subtype.ext (iso.left_inverse graph.val)
  · intro graph;exact Subtype.ext (iso.right_inverse graph.val)

theorem election_M_source_ENTIRE_original_fixed_M_B_GRAPH_count_EQUALS_M_A_BOTH_pole_modes
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (exchange : Bool) :
    (electionMOriginalFixedBGraphListing vertices labels exchange).elements.length=
      (electionMOriginalFixedAGraphListing vertices labels exchange).elements.length := by
  let iso:=electionMOriginalFixedBAGraphPoleSwapLabels vertices labels exchange
  exact bijection_listing_length (electionMOriginalFixedBGraphListing vertices labels exchange)
    (electionMOriginalFixedAGraphListing vertices labels exchange) iso.forward iso.backward iso.left_inverse iso.right_inverse

theorem election_M_source_ENTIRE_original_exchanged_B_sector_M_GRAPH_count_ZERO
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    (electionMOriginalFixedBGraphListing vertices labels true).elements.length=0 := by
  rw [election_M_source_ENTIRE_original_fixed_M_B_GRAPH_count_EQUALS_M_A_BOTH_pole_modes]
  have zero:=election_M_source_ENTIRE_original_exchanged_A_sector_M_GRAPH_count_ZERO vertices labels
  exact (cardinality_from_listing _ (electionMOriginalFixedAGraphListing vertices labels true)).symm.trans zero

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Exact supplied PMRB subexpression, using the three original B
ports, real MC, TWO units and the genuine S-C correction. -/
def electionMSourceLiteralPMRB {Dual : Type} (ops : ElectionAVNetworkDualOps Dual)
    (s : ElectionOriginalElevenResidual→Dual) (mC : Dual) : Dual :=
  let b0:=ops.add (s .rbs0) [s .rbs1,s .rb1]
  ops.mul b0 (ops.add (ops.scale mC 2) [ops.scale ops.one (-2),ops.scale (s .c) (-1)])

noncomputable def electionMOriginalPMRBScalarSourceIndex (bound : Nat) : ElectionRationalCycleTable :=
  electionMSourceLiteralPMRB (electionRMTRingBodySourceTableOps bound)
    (fun residual=>electionRMOriginalBareSSource residual bound) (electionOriginalMCScalarSourceIndex bound)

/-- The literal B scalar source equals the counted A source on ALL
words, by the original three-port B/A and whole C/D graph mirrors. -/
theorem election_M_source_ENTIRE_literal_PMRB_scalar_ALL_WORDS_EQUAL_PMRA
    (bound : Nat) : ElectionAVNetworkWordSame (electionMOriginalPMRBScalarSourceIndex bound)
      (electionMOriginalPMRAScalarSourceIndex bound) := by
  have ordinary : electionOriginalNumericSResidualSourceEvaluator .c=electionOriginalNumericSResidualSourceEvaluator .d:=
    funext election_BC_mirror_ENTIRE_genuine_original_C_D_UNFUELLED_SOURCE_getters_EQUAL
  intro observe
  change electionRationalCycleObservation (electionRationalCycleMul bound (electionOriginalB0ScalarSourceIndex false bound)
    (electionRationalCycleAdd bound [electionRationalCycleScale bound (electionOriginalMCScalarSourceIndex bound) 2,
      electionRationalCycleScale bound electionRationalCycleOne (-2),
      electionRationalCycleScale bound (electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator .c)) (-1)])) observe=_
  rw [(election_BC_mirror_ENTIRE_literal_MC_AND_k_ONE_marked_MC_EQUAL_MD bound).1,ordinary]
  exact election_rational_cycle_ENTIRE_mul_left_observation_congr bound _ _ _
    (election_BC_mirror_ENTIRE_actual_THREE_B_SOURCE_ports_EQUAL_A_ports_ALL_observations false bound) observe

noncomputable def electionMSourceGenuineMCBodyDual (bound : Nat) : ElectionAVSourceCycleDual :=
  (electionRationalCycleAdams bound (electionOriginalMCScalarSourceIndex (bound+1)) 1,
    electionOriginalPointedMCScalarSourceIndex bound)

theorem election_M_source_ENTIRE_genuine_MC_BOTH_columns_HAVE_full_original_fixed_HOLE_semantics
    (bound : Nat) : ElectionRMTRingFixedPrivateHoleDualModels bound (electionMSourceGenuineMCBodyDual bound)
      (electionOriginalMCScalarSourceIndex (bound+1)) := by
  have sameHigh:=(election_BC_mirror_ENTIRE_literal_MC_AND_k_ONE_marked_MC_EQUAL_MD (bound+1)).1
  have sameLow:=(election_BC_mirror_ENTIRE_literal_MC_AND_k_ONE_marked_MC_EQUAL_MD bound).2
  change ElectionRMTRingFixedPrivateHoleDualModels bound
    (electionRationalCycleAdams bound (electionOriginalMCScalarSourceIndex (bound+1)) 1,
      electionOriginalPointedMCScalarSourceIndex bound) _
  rw [sameHigh,sameLow]
  exact election_M_source_ENTIRE_genuine_MD_BOTH_columns_HAVE_full_original_fixed_HOLE_semantics bound

noncomputable def electionMSourceGenuinePMRBBodyDual (bound : Nat) : ElectionAVSourceCycleDual :=
  electionMSourceLiteralPMRB (electionAVNetworkCycleDualOps bound)
    (electionRMOriginalSeriesBodyDual bound) (electionMSourceGenuineMCBodyDual bound)

theorem election_M_source_ENTIRE_actual_literal_PMRB_subexpression_preserves_ALL_dual_source_models
    {L R : Type} {left : ElectionAVNetworkDualOps L} {right : ElectionAVNetworkDualOps R} {related : L→R→Prop}
    (ops : ElectionAVNetworkDualOpsModels left right related)
    (s : ElectionOriginalElevenResidual→L) (t : ElectionOriginalElevenResidual→R) (mc : L) (nc : R)
    (series : ∀ residual,related (s residual) (t residual)) (mset : related mc nc) :
    related (electionMSourceLiteralPMRB left s mc) (electionMSourceLiteralPMRB right t nc) := by
  let b:=ops.add _ _ _ _ (series .rbs0) (.cons (series .rbs1) (.cons (series .rb1) .nil))
  let flags:=ops.add _ _ _ _ (ops.scale _ _ mset 2)
    (.cons (ops.scale _ _ ops.one (-2)) (.cons (ops.scale _ _ (series .c) (-1)) .nil))
  exact ops.mul _ _ _ _ b flags

/-- Complete BOTH-column semantics of the REAL PMRB dual on original
S ports and genuine MC, including every signed real product-rule term. -/
theorem election_M_source_ENTIRE_actual_literal_PMRB_dual_BOTH_columns_HAVE_complete_fixed_HOLE_source_semantics
    (bound : Nat) : ElectionRMTRingFixedPrivateHoleDualModels bound (electionMSourceGenuinePMRBBodyDual bound)
      (electionMOriginalPMRBScalarSourceIndex (bound+1)) :=
  election_M_source_ENTIRE_actual_literal_PMRB_subexpression_preserves_ALL_dual_source_models
    (election_ring_pointed_ENTIRE_ALL_actual_DUAL_operations_preserve_FULL_original_fixed_HOLE_source bound)
    (electionRMOriginalSeriesBodyDual bound) (fun residual=>electionRMOriginalBareSSource residual (bound+1))
    (electionMSourceGenuineMCBodyDual bound) (electionOriginalMCScalarSourceIndex (bound+1))
    (election_RM_fixed_HOLE_ENTIRE_ALL_original_S_inputs_BOTH_original_SOURCE_columns_model bound)
    (election_M_source_ENTIRE_genuine_MC_BOTH_columns_HAVE_full_original_fixed_HOLE_semantics bound)

/-- BOTH complete literal dual B columns equal A on ALL WORD
observations. Every actual fixed-hole contribution follows from the
original physical mirror and derived N+1 source semantics. -/
theorem election_M_source_ENTIRE_actual_literal_PMRB_BOTH_dual_columns_EQUAL_PMRA_ALL_WORD_observations
    (bound : Nat) (pointed : Bool) (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionAVSourceDualColumn pointed (electionMSourceGenuinePMRBBodyDual bound)) observe=
      electionRationalCycleObservation (electionAVSourceDualColumn pointed (electionMSourceGenuinePMRABodyDual bound)) observe := by
  have first:=election_ring_pointed_ENTIRE_fixed_HOLE_semantics_preserves_complete_original_SOURCE_equality bound
    (electionMSourceGenuinePMRBBodyDual bound) (electionMOriginalPMRBScalarSourceIndex (bound+1))
    (electionMOriginalPMRAScalarSourceIndex (bound+1))
    (election_M_source_ENTIRE_actual_literal_PMRB_dual_BOTH_columns_HAVE_complete_fixed_HOLE_source_semantics bound)
    (election_M_source_ENTIRE_literal_PMRB_scalar_ALL_WORDS_EQUAL_PMRA (bound+1))
  have second:=election_M_source_ENTIRE_actual_literal_PMRA_dual_BOTH_columns_HAVE_complete_fixed_HOLE_source_semantics bound
  cases pointed
  · exact (first.1 observe).trans (second.1 observe).symm
  · exact (first.2 observe).trans (second.2 observe).symm

/-- The two counted scalar summands are literally the A/B terms in
supplied PGOOD; the remaining full C/D expression is unchanged. -/
theorem election_M_source_ENTIRE_supplied_complete_PGOOD_caller_FIRST_TWO_summands_ARE_counted_PMRA_PMRB
    {Dual : Type} (ops : ElectionAVNetworkDualOps Dual) (s : ElectionOriginalElevenResidual→Dual) (mC mD : Dual) :
    electionAVBlockLiteralPGood ops s mC mD=
      let cross:=ops.mul (ops.add mC [ops.scale ops.one (-1)]) (ops.add mD [ops.scale ops.one (-1)])
      let ge2c:=ops.add mC [ops.scale ops.one (-1),ops.scale (s .c) (-1)]
      let ge2d:=ops.add mD [ops.scale ops.one (-1),ops.scale (s .d) (-1)]
      let pme:=ops.add (ops.scale cross 4)
        [ops.scale (ops.mul (s .c) (s .d)) (-1),ops.scale ge2c 2,ops.scale ge2d 2]
      ops.add (electionMSourceLiteralPMRA ops s mD) [electionMSourceLiteralPMRB ops s mC,pme] := rfl

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionMSourceGenuinePMRBBodyColumn (pointed : Bool) (bound : Nat) : ElectionRationalCycleTable :=
  electionAVSourceDualColumn pointed (electionMSourceGenuinePMRBBodyDual bound)

noncomputable def electionMOriginalPMRBWholeBodyGraphCount (pointed : Bool) {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) : Nat :=
  if pointed then (electionMOriginalFixedBGraphListing (optionListing vertices) (protectedOptionLabels labels) false).elements.length
  else (electionMOriginalFixedBGraphListing vertices labels false).elements.length

attribute [local irreducible] electionMOriginalFixedAGraphListing electionMOriginalFixedBGraphListing

theorem election_M_source_ENTIRE_original_M_B_A_BOTH_full_BODY_GRAPH_counts_EQUAL
    (pointed : Bool) {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    electionMOriginalPMRBWholeBodyGraphCount pointed vertices labels=electionMOriginalPMRAWholeBodyGraphCount pointed vertices labels := by
  cases pointed
  · exact election_M_source_ENTIRE_original_fixed_M_B_GRAPH_count_EQUALS_M_A_BOTH_pole_modes vertices labels false
  · exact election_M_source_ENTIRE_original_fixed_M_B_GRAPH_count_EQUALS_M_A_BOTH_pole_modes (optionListing vertices) (protectedOptionLabels labels) false

theorem election_M_source_ENTIRE_actual_literal_PMRB_dual_BOTH_output_dictionaries_UNIQUE_ORDERED_BOUNDED
    (pointed : Bool) (bound : Nat) :
    electionRationalCycleUnique (electionMSourceGenuinePMRBBodyColumn pointed bound) ∧
      ElectionRationalCycleOrdered (electionMSourceGenuinePMRBBodyColumn pointed bound) ∧
      ElectionRationalCycleBounded bound (electionMSourceGenuinePMRBBodyColumn pointed bound) := by
  let ops:=electionAVNetworkCycleDualOps bound
  let series:=electionRMOriginalSeriesBodyDual bound
  let b0:=ops.add (series .rbs0) [series .rbs1,series .rb1]
  let factor:=ops.add (ops.scale (electionMSourceGenuineMCBodyDual bound) 2)
    [ops.scale ops.one (-2),ops.scale (series .c) (-1)]
  have properties:=election_head_hole_profile_ENTIRE_BOTH_dual_MUL_SOURCE_unique_ordered bound b0 factor pointed
  have bounded:=election_oneway_A_ENTIRE_literal_DUAL_MUL_BOTH_source_bounded bound b0 factor pointed
  exact ⟨properties.1,properties.2,bounded⟩

attribute [local irreducible] electionMSourceGenuinePMRABodyDual electionMSourceGenuinePMRBBodyDual electionRationalCycleGet

/-- Every literal B getter equals its corresponding complete A getter,
including all empty, overflow, default and non-profile words. -/
theorem election_M_source_ENTIRE_actual_literal_PMRB_BOTH_columns_ALL_WORD_getters_EQUAL_PMRA
    (pointed : Bool) (bound : Nat) (key : List Nat) :
    electionRationalCycleGet (electionMSourceGenuinePMRBBodyColumn pointed bound) key=
      electionRationalCycleGet (electionMSourceGenuinePMRABodyColumn pointed bound) key := by
  have low:=(election_M_source_ENTIRE_actual_literal_PMRB_dual_BOTH_output_dictionaries_UNIQUE_ORDERED_BOUNDED pointed bound).1
  have properties:=election_M_source_ENTIRE_actual_literal_PMRA_dual_BOTH_output_dictionaries_UNIQUE_ORDERED_BOUNDED bound
  have high : electionRationalCycleUnique (electionMSourceGenuinePMRABodyColumn pointed bound):=by
    cases pointed
    · exact properties.1
    · exact properties.2.2.2.1
  have same:=election_M_source_ENTIRE_actual_literal_PMRB_BOTH_dual_columns_EQUAL_PMRA_ALL_WORD_observations bound pointed
    (fun word=>if word=key then 1 else 0)
  have columns : electionAVSourceDualColumn pointed (electionMSourceGenuinePMRABodyDual bound)=
      electionMSourceGenuinePMRABodyColumn pointed bound:=by cases pointed <;> rfl
  rw [columns] at same
  change electionRationalCycleObservation (electionMSourceGenuinePMRBBodyColumn pointed bound) _=_ at same
  rw [election_rational_cycle_ENTIRE_observation_actual_get _ low,
    election_rational_cycle_ENTIRE_observation_actual_get _ high] at same
  exact same

/-- BOTH actual literal PMRB BODY columns count ENTIRE original M B
physical graph stocks, including actual protected none, every physical
permutation and EVERY cutoff with exact ZERO/overflow defaults. -/
theorem election_M_source_ENTIRE_actual_literal_PMRB_BOTH_columns_COUNT_original_WHOLE_PHYSICAL_GRAPH_stocks_EVERY_N
    (pointed : Bool) {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (bound : Nat) :
    electionRationalCycleGet (electionMSourceGenuinePMRBBodyColumn pointed bound)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels))=
      if vertices.elements.length≤bound then mkRat (electionMOriginalPMRBWholeBodyGraphCount pointed vertices labels : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels)) else 0 := by
  rw [election_M_source_ENTIRE_actual_literal_PMRB_BOTH_columns_ALL_WORD_getters_EQUAL_PMRA,
    election_M_source_ENTIRE_actual_literal_PMRA_BOTH_columns_COUNT_original_WHOLE_PHYSICAL_GRAPH_stocks_EVERY_N,
    election_M_source_ENTIRE_original_M_B_A_BOTH_full_BODY_GRAPH_counts_EQUAL]

/-- One final native complete-coefficient extraction returns BOTH
entire original B-sector graph counts at EVERY global cutoff. -/
theorem election_M_source_ENTIRE_actual_literal_PMRB_BOTH_columns_native_INTEGER_IS_original_WHOLE_GRAPH_count_EVERY_N
    (pointed : Bool) {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (bound : Nat) :
    (electionRationalCycleGet (electionMSourceGenuinePMRBBodyColumn pointed bound)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels))*
      (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels) : Rat)).floor.toNat=
      if vertices.elements.length≤bound then electionMOriginalPMRBWholeBodyGraphCount pointed vertices labels else 0 := by
  rw [election_M_source_ENTIRE_actual_literal_PMRB_BOTH_columns_COUNT_original_WHOLE_PHYSICAL_GRAPH_stocks_EVERY_N]
  by_cases within : vertices.elements.length≤bound
  · simp only [ite_eq_left within]
    rw [election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),
      Rat.floor_intCast,Int.toNat_natCast]
  · simp only [ite_eq_right within,Rat.zero_mul]
    rfl

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

def ElectionMOriginalBChildPattern {U : Type} (profile : ElectionSPParallelSeriesProfile U) : Prop :=
  ∃ B : Quotient profile.partition,
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (profile.branch B).val))=4 ∧
    ∀ C : Quotient profile.partition,C≠B→
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (profile.branch C).val))=10

/-- The complete physical B constructor is the original unique-B,
other-C condition on actual S children, without a parent grammar. -/
theorem election_M_source_ENTIRE_actual_PROFILE_B_IFF_independent_B_C_child_pattern
    {U : Type} (vertices : FiniteListing U) (profile : ElectionSPParallelSeriesProfile U) :
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPParallelSeriesProfileNative vertices profile))=4 ↔
      profile.forward=false ∧ ElectionMOriginalBChildPattern profile := by
  rw [election_sp_profile_ENTIRE_native_SAME_actual_graph,←election_sp_profile_ENTIRE_literal_quotient_union vertices profile]
  let data:=electionSPParallelSeriesProfileData vertices profile
  have codes (C : Quotient profile.partition):=election_M_source_ENTIRE_actual_profile_child_native_IS_SAME_source_spine vertices profile C
  have law:=election_parallel_oneway_ENTIRE_original_WHOLE_P_B_IFF_literal_FORWARD_FALSE_UNIQUE_B_AND_other_C vertices data
  constructor
  · intro tag
    obtain ⟨flag,B,chosen,others⟩:=law.mp tag
    rw [codes B] at chosen
    exact ⟨flag,B,chosen,fun C different=>by have item:=others C different;rw [codes C] at item;exact item⟩
  · rintro ⟨flag,B,chosen,others⟩
    apply law.mpr
    refine ⟨flag,B,?_,?_⟩
    · rw [codes B];exact chosen
    · intro C different
      rw [codes C];exact others C different

/-- An actual B child forces original M parent B, including the
no-real-Q case. Accepted actual exteriors and a THIRD class exclude
an A sibling, deriving the complete unique-B/other-C source pattern. -/
theorem election_M_source_ENTIRE_original_M_WITH_actual_B_child_DERIVES_unique_B_other_C_and_real_forward_flag
    {U : Type} (vertices : FiniteListing U) (profile : ElectionSPParallelSeriesProfile U)
    (original : ElectionOriginalProperBlockCondition (electionSPParallelSeriesProfileEvaluate profile))
    (M : ElectionRMTIntrinsicMultiedgePair (electionSPParallelSeriesProfileEvaluate profile) (Sum.inl 0) (Sum.inl 1))
    (B : Quotient profile.partition)
    (chosen : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (profile.branch B).val))=4) :
    profile.forward=false ∧ ElectionMOriginalBChildPattern profile := by
  let data:=electionSPParallelSeriesProfileData vertices profile
  let tag:=fun C : Quotient profile.partition=>electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (profile.branch C).val))
  have children:=election_M_source_ENTIRE_original_M_profile_DERIVES_ALL_child_exterior_flags_AND_original_completions vertices profile original M
  have five:=election_M_source_ENTIRE_original_M_profile_DERIVES_ALL_actual_raw_S_spine_native_FIVE_tags vertices profile original M
  have marked:=((election_rmt_marked_SET_ENTIRE_original_profile_IFF_final_native_AND_degree vertices profile).mp ⟨original,M⟩).2
  have guards (C : Quotient profile.partition):=election_M_source_ENTIRE_native_A_B_C_D_tags_FORCE_actual_accepted_exterior_flags
    (sumListing (finListing 2) (partitionBlockListing vertices profile.partition C)) (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)
    (electionOriginalParallelFactorExteriorFlags data C).1 (electionOriginalParallelFactorExteriorFlags data C).2 (children C).1 (children C).2
  have actualTag (C : Quotient profile.partition) :
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)))=tag C :=
    congrArg (fun state : ElectionOriginalBlockFiniteState=>electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature state))
      (election_M_source_ENTIRE_actual_profile_child_native_IS_SAME_source_spine vertices profile C)
  have guardB : (electionOriginalParallelFactorExteriorFlags data B).1=false ∧ (electionOriginalParallelFactorExteriorFlags data B).2=true:=
    (guards B).2.1 ((actualTag B).trans chosen)
  have forwardRoute (C : Quotient profile.partition) (allowed : tag C∈[4,12]) :
      Reach (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1) := by
    have completed:=election_M_source_ENTIRE_original_B_D_tags_DERIVE_backward_completion
      (sumListing (finListing 2) (partitionBlockListing vertices profile.partition C)) (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)
      (Eq.mpr (congrArg (fun t : Nat=>t∈[4,12]) (actualTag C)) allowed)
    have swapped : Strong (electionOriginalPoleClosure (electionPhysicalParallelLocalBranch data C) (Sum.inl 1) (Sum.inl 0) true false) := by
      rw [election_mso_pole_closure_ENTIRE_actual_graph_pole_exchange]
      exact completed.1.2.1
    exact election_factor_ENTIRE_one_way_STRONG_DERIVES_original_return_PATH _ (Sum.inl 1) (Sum.inl 0) swapped
  have backwardRoute (C : Quotient profile.partition) (allowed : tag C∈[2,10]) :
      Reach (electionPhysicalParallelLocalBranch data C) (Sum.inl 1) (Sum.inl 0) := by
    have completed:=election_M_source_ENTIRE_original_A_C_tags_DERIVE_forward_completion
      (sumListing (finListing 2) (partitionBlockListing vertices profile.partition C)) (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)
      (Eq.mpr (congrArg (fun t : Nat=>t∈[2,10]) (actualTag C)) allowed)
    exact election_factor_ENTIRE_one_way_STRONG_DERIVES_original_return_PATH _ (Sum.inl 0) (Sum.inl 1) completed.1.2.1
  have realBackward (C : Quotient profile.partition) (present : profile.backward=true) : (electionOriginalParallelFactorExteriorFlags data C).2=true := by
    apply decide_eq_true
    exact reach_edge ⟨Or.inr (Or.inl rfl),Or.inl rfl,Or.inl (Or.inr ⟨rfl,rfl,present⟩)⟩
  have noRealForward : ¬profile.forward=true := by
    intro present
    have actual : (electionOriginalParallelFactorExteriorFlags data B).1=true:=by
      apply decide_eq_true
      exact reach_edge ⟨Or.inl rfl,Or.inr (Or.inl rfl),Or.inl (Or.inl ⟨rfl,rfl,present⟩)⟩
    exact Bool.false_ne_true (guardB.1.symm.trans actual)
  have realForward : profile.forward=false:=by
    cases value : profile.forward with
    | false=>rfl
    | true=>exact False.elim (noRealForward value)
  have otherTags (C : Quotient profile.partition) (different : C≠B) : tag C=2 ∨ tag C=10 := by
    have member:=five C
    have excludesBD : ¬tag C∈[4,12] := by
      intro allowed
      have route:=election_M_source_ENTIRE_another_actual_class_directed_route_LIFTS_to_exterior data B C different 0 1 (forwardRoute C allowed)
      have actual : (electionOriginalParallelFactorExteriorFlags data B).1=true:=decide_eq_true route
      exact Bool.false_ne_true (guardB.1.symm.trans actual)
    have excludesE:=election_series_E_ENTIRE_ALL_genuine_S_NATIVE_spines_TAG_NE_E
      (partitionBlockListing vertices profile.partition C) (profile.branch C).val (profile.branch C).property
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with two|four|ten|twelve|fourteen
    · exact Or.inl two
    · exact False.elim (excludesBD (Eq.mpr (congrArg (fun t : Nat=>t∈[4,12]) four) (by simp)))
    · exact Or.inr ten
    · exact False.elim (excludesBD (Eq.mpr (congrArg (fun t : Nat=>t∈[4,12]) twelve) (by simp)))
    · exact False.elim (excludesE fourteen)
  refine ⟨realForward,B,chosen,?_⟩
  intro D different
  rcases otherTags D different with two|ten
  · have outsideBackward : (electionOriginalParallelFactorExteriorFlags data D).2=true := by
      by_cases present : profile.backward=true
      · exact realBackward D present
      · have noReal : ¬(profile.forward=true ∨ profile.backward=true):=fun h=>h.elim noRealForward present
        have three : ∃ X Y Z : Quotient profile.partition,X≠Y ∧ X≠Z ∧ Y≠Z := by
          rcases marked with ⟨real,_⟩|⟨_,three⟩
          · exact False.elim (noReal real)
          · exact three
        obtain ⟨C,notB,notD⟩:=election_M_source_ENTIRE_THREE_actual_classes_HAVE_one_outside_any_TWO three B D
        have allowed : tag C∈[2,10] := by
          rcases otherTags C notB with two|ten
          · exact Eq.mpr (congrArg (fun t : Nat=>t∈[2,10]) two) (by simp)
          · exact Eq.mpr (congrArg (fun t : Nat=>t∈[2,10]) ten) (by simp)
        exact decide_eq_true (election_M_source_ENTIRE_another_actual_class_directed_route_LIFTS_to_exterior data D C notD 1 0 (backwardRoute C allowed))
    have guardD:=(guards D).1 ((actualTag D).trans two)
    exact False.elim (Bool.false_ne_true (guardD.2.symm.trans outsideBackward))
  · exact ten

theorem election_M_source_ENTIRE_original_M_actual_B_child_IFF_full_parent_native_B
    {U : Type} (vertices : FiniteListing U) (profile : ElectionSPParallelSeriesProfile U)
    (original : ElectionOriginalProperBlockCondition (electionSPParallelSeriesProfileEvaluate profile))
    (M : ElectionRMTIntrinsicMultiedgePair (electionSPParallelSeriesProfileEvaluate profile) (Sum.inl 0) (Sum.inl 1)) :
    (∃ B : Quotient profile.partition,
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (profile.branch B).val))=4) ↔
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPParallelSeriesProfileNative vertices profile))=4 := by
  constructor
  · rintro ⟨B,chosen⟩
    exact (election_M_source_ENTIRE_actual_PROFILE_B_IFF_independent_B_C_child_pattern vertices profile).mpr
      (election_M_source_ENTIRE_original_M_WITH_actual_B_child_DERIVES_unique_B_other_C_and_real_forward_flag vertices profile original M B chosen)
  · intro tag
    exact ((election_M_source_ENTIRE_actual_PROFILE_B_IFF_independent_B_C_child_pattern vertices profile).mp tag).2.imp (fun B h=>h.1)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

def ElectionMOriginalCDChildPattern {U : Type} (profile : ElectionSPParallelSeriesProfile U) : Prop :=
  ∀ C : Quotient profile.partition,
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (profile.branch C).val))∈[10,12]

def ElectionMOriginalCDBothRoutes {U : Type} (profile : ElectionSPParallelSeriesProfile U) : Prop :=
  (profile.forward=true ∨ ∃ C : Quotient profile.partition,
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (profile.branch C).val))=12) ∧
  (profile.backward=true ∨ ∃ C : Quotient profile.partition,
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (profile.branch C).val))=10)

/-- Both genuine raw pole routes of a C/D profile come from the
actual real flag or an actual directed S-child route. -/
theorem election_M_source_ENTIRE_actual_CD_profile_RAW_STRONG_DERIVES_BOTH_flag_or_child_routes
    {U : Type} (vertices : FiniteListing U) (profile : ElectionSPParallelSeriesProfile U)
    (children : ElectionMOriginalCDChildPattern profile)
    (strong : Strong (electionSPParallelSeriesProfileEvaluate profile)) : ElectionMOriginalCDBothRoutes profile := by
  let data:=electionSPParallelSeriesProfileData vertices profile
  have raw : Strong (electionPhysicalParallelAssemble data):=by
    rw [election_sp_profile_ENTIRE_literal_quotient_union]
    exact strong
  have actualTag (C : Quotient profile.partition) :
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)))=
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (profile.branch C).val)):=
    congrArg (fun state : ElectionOriginalBlockFiniteState=>electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature state))
      (election_M_source_ENTIRE_actual_profile_child_native_IS_SAME_source_spine vertices profile C)
  have routes (C : Quotient profile.partition):=election_parallel_CD_ENTIRE_actual_C_D_child_TAGS_IFF_original_raw_POLE_ROUTES
    (sumListing (finListing 2) (partitionBlockListing vertices profile.partition C)) (electionPhysicalParallelLocalBranch data C) (Sum.inl 0) (Sum.inl 1)
    (Eq.mpr (congrArg (fun t : Nat=>t∈[10,12]) (actualTag C)) (children C))
  constructor
  · have path:=(election_parallel_CD_ENTIRE_original_RAW_POLE_REACH_IFF_reference_OR_actual_CHILD_route data 0 1 (by decide)).mp
      (raw (Sum.inl 0) (Sum.inl 1))
    rcases path with flag|⟨C,route⟩
    · apply Or.inl
      change electionPhysicalParallelPoleArcs (U:=U) profile.forward profile.backward (Sum.inl 0) (Sum.inl 1) at flag
      simpa [electionPhysicalParallelPoleArcs] using flag
    · exact Or.inr ⟨C,(actualTag C).symm.trans ((routes C).1.mp route)⟩
  · have path:=(election_parallel_CD_ENTIRE_original_RAW_POLE_REACH_IFF_reference_OR_actual_CHILD_route data 1 0 (by decide)).mp
      (raw (Sum.inl 1) (Sum.inl 0))
    rcases path with flag|⟨C,route⟩
    · apply Or.inl
      change electionPhysicalParallelPoleArcs (U:=U) profile.forward profile.backward (Sum.inl 1) (Sum.inl 0) at flag
      simpa [electionPhysicalParallelPoleArcs] using flag
    · exact Or.inr ⟨C,(actualTag C).symm.trans ((routes C).2.mp route)⟩

/-- EVERY original M parent has exactly one of the actual A/B/E tags.
The class set is derived from all genuine child codes and raw routes;
no parent alphabet or successful closure is supplied as a premise. -/
theorem election_M_source_ENTIRE_original_M_profile_DERIVES_full_parent_native_A_B_E
    {U : Type} (vertices : FiniteListing U) (profile : ElectionSPParallelSeriesProfile U)
    (original : ElectionOriginalProperBlockCondition (electionSPParallelSeriesProfileEvaluate profile))
    (M : ElectionRMTIntrinsicMultiedgePair (electionSPParallelSeriesProfileEvaluate profile) (Sum.inl 0) (Sum.inl 1)) :
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPParallelSeriesProfileNative vertices profile))∈[2,4,14] := by
  by_cases hasA : ∃ A : Quotient profile.partition,
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (profile.branch A).val))=2
  · have tag:=(election_M_source_ENTIRE_original_M_actual_A_child_IFF_full_parent_native_A vertices profile original M).mp hasA
    rw [tag];simp
  by_cases hasB : ∃ B : Quotient profile.partition,
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (profile.branch B).val))=4
  · have tag:=(election_M_source_ENTIRE_original_M_actual_B_child_IFF_full_parent_native_B vertices profile original M).mp hasB
    rw [tag];simp
  have children : ElectionMOriginalCDChildPattern profile:=by
    intro C
    have five:=election_M_source_ENTIRE_original_M_profile_DERIVES_ALL_actual_raw_S_spine_native_FIVE_tags vertices profile original M C
    have excludesE:=election_series_E_ENTIRE_ALL_genuine_S_NATIVE_spines_TAG_NE_E
      (partitionBlockListing vertices profile.partition C) (profile.branch C).val (profile.branch C).property
    simp only [List.mem_cons,List.not_mem_nil,or_false] at five ⊢
    rcases five with two|four|ten|twelve|fourteen
    · exact False.elim (hasA ⟨C,two⟩)
    · exact False.elim (hasB ⟨C,four⟩)
    · exact Or.inl ten
    · exact Or.inr twelve
    · exact False.elim (excludesE fourteen)
  have marked:=((election_rmt_marked_SET_ENTIRE_original_profile_IFF_final_native_AND_degree vertices profile).mp ⟨original,M⟩).2
  have shape:=election_rmt_marked_SET_ENTIRE_criterion_derives_primitive profile marked
  have routes:=election_M_source_ENTIRE_actual_CD_profile_RAW_STRONG_DERIVES_BOTH_flag_or_child_routes vertices profile children original.1.2.1
  have tag:=(election_P_E_ENTIRE_actual_PRIMITIVE_PROFILE_IFF_actual_CD_children_AND_BOTH_ROUTES vertices profile shape).mpr
    ⟨children,routes⟩
  rw [tag];simp

/-- Actual E and the literal M degree test DERIVE the complete
original raw proper-M domain. TWO real classes replace the added arc
after every deletion; original root reductions are inherited. -/
theorem election_M_source_ENTIRE_actual_E_profile_AND_THREE_ports_DERIVE_full_original_M_domain
    {U : Type} (vertices : FiniteListing U) (profile : ElectionSPParallelSeriesProfile U)
    (tag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPParallelSeriesProfileNative vertices profile))=14)
    (marked : ElectionRMTMarkedMPartitionCriterion profile.partition profile.forward profile.backward) :
    ElectionOriginalProperBlockCondition (electionSPParallelSeriesProfileEvaluate profile) ∧
      ElectionRMTIntrinsicMultiedgePair (electionSPParallelSeriesProfileEvaluate profile) (Sum.inl 0) (Sum.inl 1) := by
  let data:=electionSPParallelSeriesProfileData vertices profile
  have actual : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1)))=14:=by
    rw [election_sp_profile_ENTIRE_literal_quotient_union,←election_sp_profile_ENTIRE_native_SAME_actual_graph]
    exact tag
  have both:=election_series_E_ENTIRE_original_E_TAG_DERIVES_raw_STRONG_AND_BIDIRECTED
    (sumListing (finListing 2) vertices) (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) actual
  have forward:=(election_parallel_CD_ENTIRE_original_BIDIRECTED_one_WAY_ACCEPTANCE_IFF_raw_RETURN
    (sumListing (finListing 2) vertices) (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) both.2).mpr
      (both.1 (Sum.inl 1) (Sum.inl 0))
  have domain:=(election_sp_parallel_domain_ENTIRE_parent_IFF_ALL_children vertices data).mpr
    (election_sp_profile_ENTIRE_data_ALL_child_domains vertices profile)
  have multiple : ∃ C D : Quotient profile.partition,C≠D:=by
    rcases marked with ⟨_,two⟩|⟨_,C,D,E,different,_,_⟩
    · exact two
    · exact ⟨C,D,different⟩
  have original:=election_M_source_ENTIRE_original_one_way_completion_ROLLS_BACK_to_actual_proper_graph
    (sumListing (finListing 2) vertices) (electionPhysicalParallelAssemble data) (Sum.inl 0) (Sum.inl 1) forward both.1
    (election_M_source_ENTIRE_TWO_actual_classes_DERIVE_ALL_deleted_vertex_pole_support_routes data domain multiple)
  rw [election_sp_profile_ENTIRE_literal_quotient_union] at original
  exact ⟨original,(election_rmt_marked_SET_ENTIRE_primitive_profile_M_IFF_literal_filter vertices profile
    (election_rmt_marked_SET_ENTIRE_criterion_derives_primitive profile marked)).mpr marked⟩

/-- Independent genuine C/D children and both actual route factors,
with literal THREE ports, construct the full original M E sector. -/
theorem election_M_source_ENTIRE_independent_CD_BOTH_routes_THREE_ports_DERIVE_full_original_M_E_domain
    {U : Type} (vertices : FiniteListing U) (profile : ElectionSPParallelSeriesProfile U)
    (children : ElectionMOriginalCDChildPattern profile) (routes : ElectionMOriginalCDBothRoutes profile)
    (marked : ElectionRMTMarkedMPartitionCriterion profile.partition profile.forward profile.backward) :
    (ElectionOriginalProperBlockCondition (electionSPParallelSeriesProfileEvaluate profile) ∧
      ElectionRMTIntrinsicMultiedgePair (electionSPParallelSeriesProfileEvaluate profile) (Sum.inl 0) (Sum.inl 1)) ∧
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPParallelSeriesProfileNative vertices profile))=14 := by
  have shape:=election_rmt_marked_SET_ENTIRE_criterion_derives_primitive profile marked
  have tag:=(election_P_E_ENTIRE_actual_PRIMITIVE_PROFILE_IFF_actual_CD_children_AND_BOTH_ROUTES vertices profile shape).mpr ⟨children,routes⟩
  exact ⟨election_M_source_ENTIRE_actual_E_profile_AND_THREE_ports_DERIVE_full_original_M_domain vertices profile tag marked,tag⟩

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Independent actual C/D S children, both flag-or-child route
conditions, and the literal M THREE-port inequality. There is no
parent graph, parent executable accept test or assumed M grammar. -/
def ElectionMSourceIndependentEFrame {U : Type} (vertices : FiniteListing U)
    {permutation : LabelIso U U} {exchange : Bool} (data : ElectionSPFixedFrameSectionData permutation exchange) : Prop :=
  let profile:=electionSPProfileFromBranchFamily data.fst.partition.val data.fst.forward data.fst.backward data.snd.val
  ElectionMOriginalCDChildPattern profile ∧ ElectionMOriginalCDBothRoutes profile ∧
    3≤electionRMTMarkedMPartitionPortCount vertices data.fst.partition.val data.fst.forward data.fst.backward

/-- The actual complete E-output M filter equals the independent
C/D source, in BOTH physical pole modes. Full parent properness is
derived in the reverse direction, including no real Q reference. -/
theorem election_M_source_ENTIRE_actual_native_M_E_sector_filter_IFF_independent_CD_BOTH_routes_THREE_ports
    {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U} {exchange : Bool}
    (data : ElectionSPFixedFrameSectionData permutation exchange) :
    (ElectionRMTMarkedMFrameFilter vertices data ∧
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPFixedFrameSectionNative vertices data))=14) ↔
        ElectionMSourceIndependentEFrame vertices data := by
  let profile:=electionSPProfileFromBranchFamily data.fst.partition.val data.fst.forward data.fst.backward data.snd.val
  have native : electionSPParallelSeriesProfileNative vertices profile=electionSPFixedFrameSectionNative vertices data:=rfl
  constructor
  · rintro ⟨accepted,tag⟩
    have marked : ElectionRMTMarkedMPartitionCriterion profile.partition profile.forward profile.backward:=accepted.2
    have shape:=election_rmt_marked_SET_ENTIRE_criterion_derives_primitive profile marked
    have profileTag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPParallelSeriesProfileNative vertices profile))=14:=native.symm ▸tag
    have pattern:=(election_P_E_ENTIRE_actual_PRIMITIVE_PROFILE_IFF_actual_CD_children_AND_BOTH_ROUTES vertices profile shape).mp profileTag
    exact ⟨pattern.1,pattern.2,(election_rmt_marked_SET_ENTIRE_frame_criterion_IFF_numeric_port_count_THREE vertices _ _ _).mp marked⟩
  · rintro ⟨children,routes,ports⟩
    have marked : ElectionRMTMarkedMPartitionCriterion profile.partition profile.forward profile.backward:=
      (election_rmt_marked_SET_ENTIRE_frame_criterion_IFF_numeric_port_count_THREE vertices _ _ _).mpr ports
    have original:=election_M_source_ENTIRE_independent_CD_BOTH_routes_THREE_ports_DERIVE_full_original_M_E_domain vertices profile children routes marked
    have accepted:=(election_rmt_marked_SET_ENTIRE_original_profile_IFF_final_native_AND_degree vertices profile).mp original.1
    exact ⟨accepted,native ▸original.2⟩

abbrev ElectionMOriginalFixedEGraph {U : Type} (permutation : LabelIso U U) (exchange : Bool) :=
  {graph : ElectionRMTOriginalMarkedMFixedGraph permutation exchange //
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode graph.val.val (Sum.inl 0) (Sum.inl 1)))=14}

noncomputable def electionMOriginalFixedEGraphListing {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (exchange : Bool) : FiniteListing (ElectionMOriginalFixedEGraph permutation exchange) :=
  subtypeListing (electionRMTOriginalMarkedMFixedGraphListing vertices permutation exchange)
    (fun graph=>electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode graph.val.val (Sum.inl 0) (Sum.inl 1)))=14)

/-- BOTH whole original E-sector M graph / independent physical C/D
source maps. The candidate source derives, rather than stores, original
parent properness. All fixed actions/flags/native children are retained. -/
noncomputable def electionMOriginalFixedEGraphIndependentSourceLabels
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (exchange : Bool) :
    LabelIso (ElectionMOriginalFixedEGraph permutation exchange)
      {data : ElectionSPFixedFrameSectionData permutation exchange // ElectionMSourceIndependentEFrame vertices data} := by
  let whole:=electionRMTOriginalMarkedMFixedFrameLabels vertices permutation exchange
  let input:=fun graph : ElectionRMTOriginalMarkedMFixedGraph permutation exchange=>
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode graph.val.val (Sum.inl 0) (Sum.inl 1)))=14
  let output:=fun data : {data : ElectionSPFixedFrameSectionData permutation exchange // ElectionRMTMarkedMFrameFilter vertices data}=>
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPFixedFrameSectionNative vertices data.val))=14
  have compatible graph : input graph↔output (whole.forward graph) := by
    have same:=election_rmt_marked_SET_ENTIRE_original_SOURCE_SAME_full_native vertices permutation exchange graph
    have tags:=congrArg (fun state : ElectionOriginalBlockFiniteState=>electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature state)) same
    exact Iff.symm (congrArg (fun tag : Nat=>tag=14) tags |>.to_iff)
  let filtered:=restrictedLabelIso whole input output compatible
  let flatten : LabelIso {data : {data : ElectionSPFixedFrameSectionData permutation exchange // ElectionRMTMarkedMFrameFilter vertices data} // output data}
      {data : ElectionSPFixedFrameSectionData permutation exchange // ElectionRMTMarkedMFrameFilter vertices data ∧
        electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPFixedFrameSectionNative vertices data))=14} := {
    forward data:=⟨data.val.val,data.val.property,data.property⟩
    backward data:=⟨⟨data.val,data.property.1⟩,data.property.2⟩
    left_inverse _:=rfl
    right_inverse _:=rfl
  }
  let removeParentTest : LabelIso {data : ElectionSPFixedFrameSectionData permutation exchange // ElectionRMTMarkedMFrameFilter vertices data ∧
        electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPFixedFrameSectionNative vertices data))=14}
      {data : ElectionSPFixedFrameSectionData permutation exchange // ElectionMSourceIndependentEFrame vertices data} := {
    forward data:=⟨data.val,(election_M_source_ENTIRE_actual_native_M_E_sector_filter_IFF_independent_CD_BOTH_routes_THREE_ports vertices data.val).mp data.property⟩
    backward data:=⟨data.val,(election_M_source_ENTIRE_actual_native_M_E_sector_filter_IFF_independent_CD_BOTH_routes_THREE_ports vertices data.val).mpr data.property⟩
    left_inverse _:=rfl
    right_inverse _:=rfl
  }
  exact filtered.trans (flatten.trans removeParentTest)

/-- ALL physical orders/actions and BOTH pole modes: the whole original
E-sector M graph count equals the complete independent C/D source count,
with actual THREE-port exclusions and no parent-validity oracle. -/
theorem election_M_source_ENTIRE_original_E_sector_M_GRAPH_count_EQUALS_independent_CD_BOTH_routes_THREE_port_source
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (exchange : Bool) :
    finiteCardinality ⟨electionMOriginalFixedEGraphListing vertices permutation exchange⟩=
      finiteCardinality ⟨subtypeListing (electionSPFixedFrameSectionListing vertices permutation exchange)
        (ElectionMSourceIndependentEFrame vertices)⟩ := by
  let labels:=electionMOriginalFixedEGraphIndependentSourceLabels vertices permutation exchange
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The actual accepted complete M source has only A/B/E parent tags.
This is DERIVED from original graph membership, not an output alphabet
premise or a reduced native-state substitute. -/
theorem election_M_source_ENTIRE_actual_accepted_M_frame_DERIVES_parent_native_A_B_E
    {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U} {exchange : Bool}
    (data : ElectionSPFixedFrameSectionData permutation exchange) (accepted : ElectionRMTMarkedMFrameFilter vertices data) :
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPFixedFrameSectionNative vertices data))∈[2,4,14] := by
  let profile:=electionSPProfileFromBranchFamily data.fst.partition.val data.fst.forward data.fst.backward data.snd.val
  have original:=(election_rmt_marked_SET_ENTIRE_original_profile_IFF_final_native_AND_degree vertices profile).mpr accepted
  exact election_M_source_ENTIRE_original_M_profile_DERIVES_full_parent_native_A_B_E vertices profile original.1 original.2

/-- Every original complete fixed M graph lies in the A/B/E split,
for BOTH physical pole actions and all private populations. -/
theorem election_M_source_ENTIRE_original_fixed_M_GRAPH_DERIVES_parent_native_A_B_E
    {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U} {exchange : Bool}
    (graph : ElectionRMTOriginalMarkedMFixedGraph permutation exchange) :
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode graph.val.val (Sum.inl 0) (Sum.inl 1)))∈[2,4,14] := by
  let data:=(electionRMTOriginalMarkedMFixedFrameLabels vertices permutation exchange).forward graph
  have member:=election_M_source_ENTIRE_actual_accepted_M_frame_DERIVES_parent_native_A_B_E vertices data.val data.property
  have same:=election_rmt_marked_SET_ENTIRE_original_SOURCE_SAME_full_native vertices permutation exchange graph
  exact Eq.mp (congrArg (fun state : ElectionOriginalBlockFiniteState=>
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature state)∈[2,4,14]) same) member

/-- For EVERY complete actual native output in the E sector, the full
original M frame coefficient is exactly the independent C/D/THREE-port
source count. The executable parent-acceptance test is derived away,
while the SAME full native output code remains, with BOTH pole modes. -/
theorem election_M_source_ENTIRE_ALL_full_native_E_output_frame_counts_ARE_independent_CD_BOTH_routes_sources
    {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U} {exchange : Bool}
    (frame : ElectionSPFixedProfileFrame permutation exchange) (state : ElectionOriginalBlockFiniteState)
    (tag : electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature state)=14) :
    electionRMTMarkedMNumericFrameCoefficient vertices frame state=
      finiteCardinality ⟨subtypeListing (electionSPBranchSpineSectionListing vertices exchange frame.partition)
        (fun family=>ElectionMSourceIndependentEFrame vertices ⟨frame,family⟩ ∧ electionSPFixedFrameSectionNative vertices ⟨frame,family⟩=state)⟩ := by
  let source:=fun family : ElectionSPBranchSpineSection exchange frame.partition=>
    ElectionRMTMarkedMFrameFilter vertices ⟨frame,family⟩ ∧ electionSPFixedFrameSectionNative vertices ⟨frame,family⟩=state
  let target:=fun family : ElectionSPBranchSpineSection exchange frame.partition=>
    ElectionMSourceIndependentEFrame vertices ⟨frame,family⟩ ∧ electionSPFixedFrameSectionNative vertices ⟨frame,family⟩=state
  have compatible family : source family↔target family := by
    have precise:=election_M_source_ENTIRE_actual_native_M_E_sector_filter_IFF_independent_CD_BOTH_routes_THREE_ports vertices ⟨frame,family⟩
    constructor
    · rintro ⟨accepted,same⟩
      have output:=congrArg (fun native : ElectionOriginalBlockFiniteState=>electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature native)) same
      exact ⟨precise.mp ⟨accepted,output.trans tag⟩,same⟩
    · rintro ⟨independent,same⟩
      exact ⟨(precise.mpr independent).1,same⟩
  let labels : LabelIso {family // source family} {family // target family}:={
    forward family:=⟨family.val,(compatible family.val).mp family.property⟩
    backward family:=⟨family.val,(compatible family.val).mpr family.property⟩
    left_inverse _:=rfl
    right_inverse _:=rfl
  }
  exact (election_rmt_marked_SET_ENTIRE_frame_native_count_IS_numeric_coefficient vertices frame state).symm.trans
    (cardinality_bijection ⟨subtypeListing (electionSPBranchSpineSectionListing vertices exchange frame.partition) source⟩
      ⟨subtypeListing (electionSPBranchSpineSectionListing vertices exchange frame.partition) target⟩
      labels.forward labels.backward labels.left_inverse labels.right_inverse)


/-- EVERY full native M frame output outside the DERIVED A/B/E
parent tags has ZERO count. All full native codes and actual S return
products remain; no finite-prefix or desired alphabet is assumed. -/
theorem election_M_source_ENTIRE_ALL_full_native_M_frame_outputs_OUTSIDE_derived_A_B_E_HAVE_count_ZERO
    {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U} {exchange : Bool}
    (frame : ElectionSPFixedProfileFrame permutation exchange) (state : ElectionOriginalBlockFiniteState)
    (outside : ¬electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature state)∈[2,4,14]) :
    electionRMTMarkedMNumericFrameCoefficient vertices frame state=0 := by
  let sources:=subtypeListing (electionSPBranchSpineSectionListing vertices exchange frame.partition)
    (fun family=>ElectionRMTMarkedMFrameFilter vertices ⟨frame,family⟩ ∧ electionSPFixedFrameSectionNative vertices ⟨frame,family⟩=state)
  have empty (family : {family : ElectionSPBranchSpineSection exchange frame.partition //
      ElectionRMTMarkedMFrameFilter vertices ⟨frame,family⟩ ∧ electionSPFixedFrameSectionNative vertices ⟨frame,family⟩=state}) : False := by
    have member:=election_M_source_ENTIRE_actual_accepted_M_frame_DERIVES_parent_native_A_B_E vertices ⟨frame,family.val⟩ family.property.1
    have same:=family.property.2
    exact outside (Eq.mp (congrArg (fun s : ElectionOriginalBlockFiniteState=>
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature s)∈[2,4,14]) same) member)
  have zero (xs : List {family : ElectionSPBranchSpineSection exchange frame.partition //
      ElectionRMTMarkedMFrameFilter vertices ⟨frame,family⟩ ∧ electionSPFixedFrameSectionNative vertices ⟨frame,family⟩=state}) : xs.length=0:=by
    cases xs with
    | nil=>rfl
    | cons family tail=>exact False.elim (empty family)
  exact (election_rmt_marked_SET_ENTIRE_frame_native_count_IS_numeric_coefficient vertices frame state).symm.trans
    ((cardinality_from_listing _ sources).trans (zero sources.elements))

/-- Full original M graph census splits into the actual A/B/E graph
stocks. The exhaustive class fact is proved on every original graph. -/
theorem election_M_source_ENTIRE_original_M_GRAPH_count_IS_A_PLUS_B_PLUS_E_ALL_complete_LISTINGS
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (exchange : Bool)
    (graphs : FiniteListing (ElectionRMTOriginalMarkedMFixedGraph permutation exchange)) :
    graphs.elements.length=
      (subtypeListing graphs (fun graph=>electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode graph.val.val (Sum.inl 0) (Sum.inl 1)))=2)).elements.length+
      (subtypeListing graphs (fun graph=>electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode graph.val.val (Sum.inl 0) (Sum.inl 1)))=4)).elements.length+
      (subtypeListing graphs (fun graph=>electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode graph.val.val (Sum.inl 0) (Sum.inl 1)))=14)).elements.length := by
  let tag:=fun graph : ElectionRMTOriginalMarkedMFixedGraph permutation exchange=>electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
    (electionOriginalBlockFiniteCode graph.val.val (Sum.inl 0) (Sum.inl 1)))
  have algebra (xs : List (ElectionRMTOriginalMarkedMFixedGraph permutation exchange)) :
      xs.length=selectionSize xs (fun graph=>tag graph=2)+selectionSize xs (fun graph=>tag graph=4)+selectionSize xs (fun graph=>tag graph=14) := by
    induction xs with
    | nil=>rfl
    | cons graph xs ih=>
      have member:=election_M_source_ENTIRE_original_fixed_M_GRAPH_DERIVES_parent_native_A_B_E vertices graph
      change tag graph∈[2,4,14] at member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with same|same|same <;> simp [selectionSize,same] at ih ⊢ <;> omega
  rw [selection_size_listing,selection_size_listing,selection_size_listing]
  exact algebra graphs.elements

theorem election_M_source_ENTIRE_original_full_M_GRAPH_count_EQUALS_actual_A_B_E_graph_stocks_BOTH_pole_modes
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (exchange : Bool) :
    (electionRMTOriginalMarkedMFixedGraphListing vertices permutation exchange).elements.length=
      (electionMOriginalFixedAGraphListing vertices permutation exchange).elements.length+
      (electionMOriginalFixedBGraphListing vertices permutation exchange).elements.length+
      (electionMOriginalFixedEGraphListing vertices permutation exchange).elements.length :=
  election_M_source_ENTIRE_original_M_GRAPH_count_IS_A_PLUS_B_PLUS_E_ALL_complete_LISTINGS vertices permutation exchange
    (electionRMTOriginalMarkedMFixedGraphListing vertices permutation exchange)

/-- Under actual pole exchange, the ENTIRE original M graph census is
its genuine E-sector graph census; A/B vanish by original graph laws. -/
theorem election_M_source_ENTIRE_original_exchanged_full_M_GRAPH_count_EQUALS_actual_E_sector
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) :
    (electionRMTOriginalMarkedMFixedGraphListing vertices permutation true).elements.length=
      (electionMOriginalFixedEGraphListing vertices permutation true).elements.length := by
  have total:=election_M_source_ENTIRE_original_full_M_GRAPH_count_EQUALS_actual_A_B_E_graph_stocks_BOTH_pole_modes vertices permutation true
  have zeroB:=election_M_source_ENTIRE_original_exchanged_B_sector_M_GRAPH_count_ZERO vertices permutation
  have zeroA:=(cardinality_from_listing _ (electionMOriginalFixedAGraphListing vertices permutation true)).symm.trans
    (election_M_source_ENTIRE_original_exchanged_A_sector_M_GRAPH_count_ZERO vertices permutation)
  omega

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Flag-free complete physical C/D child stock, retaining every
actual S spine and the whole original quotient monodromy. -/
def ElectionMSourceCDChildrenOnly {U : Type} {permutation : LabelIso U U}
    (data : ElectionSPFixedFrameSectionData permutation false) : Prop :=
  data.fst.forward=false ∧ data.fst.backward=false ∧ ElectionMOriginalCDChildPattern
    (electionSPProfileFromBranchFamily data.fst.partition.val false false data.snd.val)

noncomputable def electionMSourceCDChildTag {U : Type} {permutation : LabelIso U U}
    (base : {data : ElectionSPFixedFrameSectionData permutation false // ElectionMSourceCDChildrenOnly data})
    (C : Quotient base.val.fst.partition.val) : Nat :=
  electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (base.val.snd.val C).val))

abbrev ElectionMSourceERealFlagChoice {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U}
    (base : {data : ElectionSPFixedFrameSectionData permutation false // ElectionMSourceCDChildrenOnly data}) :=
  {flags : Bool×Bool //
    (flags.fst=true ∨ ∃ C,electionMSourceCDChildTag base C=12) ∧
    (flags.snd=true ∨ ∃ C,electionMSourceCDChildTag base C=10) ∧
    3≤(quotientListing vertices base.val.fst.partition.val).elements.length+
      (if flags.fst=true ∨ flags.snd=true then 1 else 0)}

noncomputable def electionMSourceCDChildrenOnlyListing {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) :=
  subtypeListing (electionSPFixedFrameSectionListing vertices permutation false) ElectionMSourceCDChildrenOnly

noncomputable def electionMSourceERealFlagChoiceListing {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U}
    (base : {data : ElectionSPFixedFrameSectionData permutation false // ElectionMSourceCDChildrenOnly data}) :=
  subtypeListing (productListing boolListing boolListing) (fun flags=>
    (flags.fst=true ∨ ∃ C,electionMSourceCDChildTag base C=12) ∧
    (flags.snd=true ∨ ∃ C,electionMSourceCDChildTag base C=10) ∧
    3≤(quotientListing vertices base.val.fst.partition.val).elements.length+
      (if flags.fst=true ∨ flags.snd=true then 1 else 0))

/-- BOTH independent source maps clear/restore only the two actual
real flags. All original physical children and monodromy remain. -/
noncomputable def electionMSourceIndependentERealFlagLabels {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) :
    LabelIso {data : ElectionSPFixedFrameSectionData permutation false // ElectionMSourceIndependentEFrame vertices data}
      (Sigma (ElectionMSourceERealFlagChoice vertices (permutation:=permutation))) where
  forward data:=by
    let cleared : ElectionSPFixedProfileFrame permutation false:={
      partition:=data.val.fst.partition
      forward:=false
      backward:=false
      forward_fixed:=rfl
      backward_fixed:=rfl
    }
    let base : {data : ElectionSPFixedFrameSectionData permutation false // ElectionMSourceCDChildrenOnly data}:=
      ⟨⟨cleared,data.val.snd⟩,rfl,rfl,data.property.1⟩
    exact ⟨base,⟨(data.val.fst.forward,data.val.fst.backward),data.property.2.1.1,data.property.2.1.2,data.property.2.2⟩⟩
  backward data:=by
    let restored : ElectionSPFixedProfileFrame permutation false:={
      partition:=data.fst.val.fst.partition
      forward:=data.snd.val.fst
      backward:=data.snd.val.snd
      forward_fixed:=rfl
      backward_fixed:=rfl
    }
    exact ⟨⟨restored,data.fst.val.snd⟩,data.fst.property.2.2,⟨data.snd.property.1,data.snd.property.2.1⟩,data.snd.property.2.2⟩
  left_inverse data:=rfl
  right_inverse data:=by
    rcases data with ⟨⟨⟨⟨partition,forward,backward,ff,bf⟩,family⟩,property⟩,flags⟩
    have noForward:=property.1
    have noBackward:=property.2.1
    change forward=false at noForward
    change backward=false at noBackward
    cases noForward
    cases noBackward
    rfl

/-- Complete original M E graphs and independent C/D children plus
real flags have BOTH whole-object inverses at every physical order. -/
noncomputable def electionMOriginalFixedEGraphIndependentChildrenRealFlagsLabels
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) :
    LabelIso (ElectionMOriginalFixedEGraph permutation false)
      (Sigma (ElectionMSourceERealFlagChoice vertices (permutation:=permutation))) :=
  (electionMOriginalFixedEGraphIndependentSourceLabels vertices permutation false).trans
    (electionMSourceIndependentERealFlagLabels vertices permutation)

/-- Exact literal real-flag weight: no flags below TWO actual children;
at TWO remove exactly the unflagged mixed C/D choice; above TWO keep
all independent route-compatible flags. -/
noncomputable def electionMSourceEWholeFlagWeight {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U}
    (base : {data : ElectionSPFixedFrameSectionData permutation false // ElectionMSourceCDChildrenOnly data}) : Nat :=
  let count:=(quotientListing vertices base.val.fst.partition.val).elements.length
  let hasC:=∃ C,electionMSourceCDChildTag base C=10
  let hasD:=∃ D,electionMSourceCDChildTag base D=12
  let all:=(if hasD then 2 else 1)*(if hasC then 2 else 1)
  if count<2 then 0 else if count<3 then all-(if hasC ∧ hasD then 1 else 0) else all

theorem election_M_source_ENTIRE_original_C_D_real_flag_count_HAS_exact_M_low_port_exclusions
    {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U}
    (base : {data : ElectionSPFixedFrameSectionData permutation false // ElectionMSourceCDChildrenOnly data}) :
    finiteCardinality ⟨electionMSourceERealFlagChoiceListing vertices base⟩=electionMSourceEWholeFlagWeight vertices base := by
  rw [cardinality_from_listing _ (electionMSourceERealFlagChoiceListing vertices base)]
  let count:=(quotientListing vertices base.val.fst.partition.val).elements.length
  let hasC:=∃ C,electionMSourceCDChildTag base C=10
  let hasD:=∃ D,electionMSourceCDChildTag base D=12
  change (subtypeListing (productListing boolListing boolListing) (fun flags=>
    (flags.fst=true ∨ hasD) ∧ (flags.snd=true ∨ hasC) ∧ 3≤count+(if flags.fst=true ∨ flags.snd=true then 1 else 0))).elements.length=
    if count<2 then 0 else if count<3 then (if hasD then 2 else 1)*(if hasC then 2 else 1)-(if hasC ∧ hasD then 1 else 0)
      else (if hasD then 2 else 1)*(if hasC then 2 else 1)
  rw [subtypeListing_length]
  by_cases small : count<2
  · have noThree : ¬3≤count:=by omega
    have noPlus : ¬3≤count+1:=by omega
    by_cases c : hasC <;> by_cases d : hasD <;>
      simp [productListing,listProduct,boolListing,small,noThree,noPlus,c,d]
  · by_cases middle : count<3
    · have two : count=2:=by omega
      by_cases c : hasC <;> by_cases d : hasD <;>
        simp [productListing,listProduct,boolListing,two,c,d]
    · have three : 3≤count:=by omega
      have plus : 3≤count+1:=by omega
      by_cases c : hasC <;> by_cases d : hasD <;>
        simp [productListing,listProduct,boolListing,small,middle,three,plus,c,d]

/-- The ENTIRE ordinary original M E graph census is the exact flag
weight sum over ALL genuine coherent independent C/D physical children. -/
theorem election_M_source_ENTIRE_full_original_ordinary_E_sector_M_GRAPH_count_IS_ALL_CD_children_exact_real_flag_SUM
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) :
    finiteCardinality ⟨electionMOriginalFixedEGraphListing vertices permutation false⟩=
      ((electionMSourceCDChildrenOnlyListing vertices permutation).elements.map (electionMSourceEWholeFlagWeight vertices)).sum := by
  let sources:=electionMSourceCDChildrenOnlyListing vertices permutation
  let flags:=fun base : {data : ElectionSPFixedFrameSectionData permutation false // ElectionMSourceCDChildrenOnly data}=>electionMSourceERealFlagChoiceListing vertices base
  let labels:=electionMOriginalFixedEGraphIndependentChildrenRealFlagsLabels vertices permutation
  have counted:=cardinality_bijection ⟨electionMOriginalFixedEGraphListing vertices permutation false⟩
    ⟨sigmaListing sources flags⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  refine counted.trans ((cardinality_sigma sources (fun base=>⟨flags base⟩) ⟨sigmaListing sources flags⟩).trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro base _
  exact election_M_source_ENTIRE_original_C_D_real_flag_count_HAS_exact_M_low_port_exclusions vertices base

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

abbrev ElectionMSourceSingleNativeTagAssembly (tag : Nat) {U : Type} (labels : LabelIso U U) :=
  {assembly : Sigma (fun partition : EquivariantSetPartition labels=>ElectionOriginalParallelHomogeneousBranchSection false partition tag) //
    ∃ C : Quotient assembly.fst.val,∀ D : Quotient assembly.fst.val,D=C}

/-- A single actual homogeneous quotient class is one whole original
fixed S graph on the SAME private population, retaining its actual tag. -/
noncomputable def electionMSourceSingleNativeTagPartitionWholeGraphLabels (tag : Nat) {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) (partition : ElectionMSourceSingleClassPartition labels) :
    LabelIso (ElectionOriginalParallelHomogeneousBranchSection false partition.val tag)
      (ElectionMSourceFixedNativeTagGraph tag labels) := by
  let selected:=electionMSourceSingleClassPartitionSelected partition
  let pick:=electionOriginalParallelFixedClassSupport partition.val selected
  let selectedSpines:=(electionMSourceSingleClassSelectedNativeTagLabels tag partition.val selected
    (Classical.choose_spec partition.property)).trans (electionMSourceSelectedNativeTagFixedSpineLabels tag partition.val selected)
  let moved:=electionMSourceFixedNativeTagSpineConjugacyLabels tag (subtypeListing vertices pick.val) vertices
    (electionMSourceSingleClassSupportPhysicalLabels partition) (invariantSubsetPermutation labels pick) labels (fun _=>rfl)
  exact selectedSpines.trans (moved.trans (electionMSourceFixedNativeTagGraphSpineLabels tag vertices labels).symm)

noncomputable def electionMSourceSingleClassPartitionOfNativeTagGraph (tag : Nat) {U : Type}
    (labels : LabelIso U U) (graph : ElectionMSourceFixedNativeTagGraph tag labels) : ElectionMSourceSingleClassPartition labels := by
  let point:=Classical.choice graph.val.val.property.2.1
  exact ⟨⟨electionRMTUniversalPartition U,fun _ _=>Iff.rfl⟩,
    Quotient.mk _ point,fun D=>election_rmt_top_ENTIRE_universal_classes_equal D _⟩

/-- Both whole-graph/single-class assembly inverses, including the
actual nonempty private stock derived from the genuine S graph domain. -/
noncomputable def electionMSourceSingleNativeTagAssemblyWholeGraphLabels (tag : Nat) {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso (ElectionMSourceSingleNativeTagAssembly tag labels) (ElectionMSourceFixedNativeTagGraph tag labels) := by
  let fiber:=fun partition : ElectionMSourceSingleClassPartition labels=>
    ElectionOriginalParallelHomogeneousBranchSection false partition.val tag
  let flatten : LabelIso (ElectionMSourceSingleNativeTagAssembly tag labels) (Sigma fiber) := {
    forward data:=⟨⟨data.val.fst,data.property⟩,data.val.snd⟩
    backward data:=⟨⟨data.fst.val,data.snd⟩,data.fst.property⟩
    left_inverse _:=rfl
    right_inverse _:=rfl
  }
  let fibers : LabelIso (Sigma fiber)
      (Sigma (fun _ : ElectionMSourceSingleClassPartition labels=>ElectionMSourceFixedNativeTagGraph tag labels)) := {
    forward data:=⟨data.fst,(electionMSourceSingleNativeTagPartitionWholeGraphLabels tag vertices labels data.fst).forward data.snd⟩
    backward data:=⟨data.fst,(electionMSourceSingleNativeTagPartitionWholeGraphLabels tag vertices labels data.fst).backward data.snd⟩
    left_inverse data:=congrArg (fun value=>(Sigma.mk data.fst value : Sigma fiber))
      ((electionMSourceSingleNativeTagPartitionWholeGraphLabels tag vertices labels data.fst).left_inverse data.snd)
    right_inverse data:=congrArg (fun value=>(Sigma.mk data.fst value :
      Sigma (fun _ : ElectionMSourceSingleClassPartition labels=>ElectionMSourceFixedNativeTagGraph tag labels)))
      ((electionMSourceSingleNativeTagPartitionWholeGraphLabels tag vertices labels data.fst).right_inverse data.snd)
  }
  let collapse : LabelIso (Sigma (fun _ : ElectionMSourceSingleClassPartition labels=>ElectionMSourceFixedNativeTagGraph tag labels))
      (ElectionMSourceFixedNativeTagGraph tag labels) := {
    forward data:=data.snd
    backward graph:=⟨electionMSourceSingleClassPartitionOfNativeTagGraph tag labels graph,graph⟩
    left_inverse data:=congrArg (fun partition=>(Sigma.mk partition data.snd :
      Sigma (fun _ : ElectionMSourceSingleClassPartition labels=>ElectionMSourceFixedNativeTagGraph tag labels)))
      (election_M_source_ENTIRE_single_class_partition_UNIQUE _ data.fst)
    right_inverse _:=rfl
  }
  exact flatten.trans (fibers.trans collapse)

abbrev ElectionMOriginalSingleCDFrame (tag : Nat) {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :=
  {frame : {frame : ElectionOriginalParallelCDChildFrame U // electionSPParallelSeriesProfileAction false labels frame.val=frame.val} //
    (quotientListing vertices frame.val.val.partition).elements.length=1 ∧ ElectionOriginalParallelCDFrameHomogeneous frame.val tag}

noncomputable def electionMOriginalSingleCDFrameListing (tag : Nat) {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) : FiniteListing (ElectionMOriginalSingleCDFrame tag vertices labels) :=
  subtypeListing (electionOriginalParallelCDOrdinaryFixedFrameListing vertices labels)
    (fun frame=>(quotientListing vertices frame.val.val.partition).elements.length=1 ∧ ElectionOriginalParallelCDFrameHomogeneous frame.val tag)

/-- The exact one-child C/D correction has BOTH original fixed-frame
and whole original S-graph inverses, with every physical vertex retained. -/
noncomputable def electionMOriginalSingleCDFrameWholeNativeTagGraphLabels (tag : Nat) (allowed : tag∈[10,12])
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso (ElectionMOriginalSingleCDFrame tag vertices labels) (ElectionMSourceFixedNativeTagGraph tag labels) := by
  let whole:=electionOriginalCDFixedHomogeneousFrameAssemblyLabels vertices labels tag allowed
  let before:=fun frame : {frame : {frame : ElectionOriginalParallelCDChildFrame U //
      electionSPParallelSeriesProfileAction false labels frame.val=frame.val} // ElectionOriginalParallelCDFrameHomogeneous frame.val tag}=>
    (quotientListing vertices frame.val.val.val.partition).elements.length=1
  let after:=fun assembly : Sigma (fun partition : EquivariantSetPartition labels=>ElectionOriginalParallelHomogeneousBranchSection false partition tag)=>
    ∃ C : Quotient assembly.fst.val,∀ D : Quotient assembly.fst.val,D=C
  have compatible frame : after (whole.forward frame) ↔ before frame :=
    (election_M_source_ENTIRE_listing_count_ONE_IFF_actual_single_class (quotientListing vertices frame.val.val.val.partition)).symm
  let restrict:=markedSubtypeLabels whole before after compatible
  let rebracket : LabelIso (ElectionMOriginalSingleCDFrame tag vertices labels)
      {frame : {frame : {frame : ElectionOriginalParallelCDChildFrame U // electionSPParallelSeriesProfileAction false labels frame.val=frame.val} //
        ElectionOriginalParallelCDFrameHomogeneous frame.val tag} // before frame} := {
    forward frame:=⟨⟨frame.val,frame.property.2⟩,frame.property.1⟩
    backward frame:=⟨frame.val.val,frame.property,frame.val.property⟩
    left_inverse _:=rfl
    right_inverse _:=rfl
  }
  exact rebracket.trans (restrict.trans (electionMSourceSingleNativeTagAssemblyWholeGraphLabels tag vertices labels))

/-- Exact original S-C/S-D residual graph interfaces for the two
single-child correction populations, with BOTH whole-object inverses. -/
noncomputable def electionMOriginalSingleCDFrameWholeResidualGraphLabels (isC : Bool)
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso (ElectionMOriginalSingleCDFrame (if isC then 10 else 12) vertices labels)
      (ElectionOriginalFixedSeriesResidualGraph labels (if isC then .c else .d)) :=
  (electionMOriginalSingleCDFrameWholeNativeTagGraphLabels (if isC then 10 else 12) (by cases isC <;> simp) vertices labels).trans
    (electionBCOriginalSimpleSResidualTagLabels vertices labels isC).symm

theorem election_M_source_ENTIRE_actual_single_CD_correction_frame_count_IS_WHOLE_original_S_GRAPH
    (isC : Bool) {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    (electionMOriginalSingleCDFrameListing (if isC then 10 else 12) vertices labels).elements.length=
      (electionOriginalFixedSeriesResidualGraphListing vertices labels (if isC then .c else .d)).elements.length := by
  let iso:=electionMOriginalSingleCDFrameWholeResidualGraphLabels isC vertices labels
  exact bijection_listing_length (electionMOriginalSingleCDFrameListing _ vertices labels)
    (electionOriginalFixedSeriesResidualGraphListing vertices labels _) iso.forward iso.backward iso.left_inverse iso.right_inverse

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_M_source_ENTIRE_actual_quotient_class_count_POSITIVE_IFF_private_vertex
    {V : Type} (vertices : FiniteListing V) (partition : Setoid V) :
    0<(quotientListing vertices partition).elements.length ↔ Nonempty V := by
  constructor
  · intro positive
    cases word : (quotientListing vertices partition).elements with
    | nil=>simp only [word,List.length_nil] at positive;omega
    | cons C tail=>exact Quotient.inductionOn C (fun v=>⟨v⟩)
  · rintro ⟨v⟩
    exact List.length_pos_of_mem ((quotientListing vertices partition).complete (Quotient.mk partition v))

/-- The original physical quotient has exactly the sum of its actual
independent C-support and complementary D-support class counts. -/
theorem election_M_source_ENTIRE_actual_CD_frame_class_count_IS_sum_of_independent_physical_C_D_classes
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U)
    (frame : {frame : ElectionOriginalParallelCDChildFrame U // electionSPParallelSeriesProfileAction false labels frame.val=frame.val}) :
    let allocation:=(electionOriginalCDFixedFrameIndependentSupportAllocationLabels vertices labels).forward frame
    (quotientListing vertices frame.val.val.partition).elements.length=
      (quotientListing (subtypeListing vertices allocation.fst.val) allocation.snd.fst.fst.val).elements.length+
      (quotientListing (subtypeListing vertices (fun v=>¬allocation.fst.val v)) allocation.snd.snd.fst.val).elements.length := by
  let allocation:=(electionOriginalCDFixedFrameIndependentSupportAllocationLabels vertices labels).forward frame
  let assembly:=(electionOriginalCDAssemblyFixedChildFrameLabels vertices labels).backward frame
  let marked:=(electionOriginalCDAssemblyMarkedPartitionLabels labels).forward assembly
  let leftVertices:=subtypeListing vertices allocation.fst.val
  let rightVertices:=subtypeListing vertices (fun v=>¬allocation.fst.val v)
  let left:=allocation.snd.fst.fst
  let right:=allocation.snd.snd.fst
  have joined : joinEquivariantPartitions labels allocation.fst left right=assembly.fst :=
    congrArg Sigma.fst ((equivariantBlockMarkedPartitionSplitLabels labels).left_inverse marked.fst)
  let iso:=joinedPartitionBlockLabels labels allocation.fst left right
  have counted:=bijection_listing_length (sumListing (quotientListing leftVertices left.val) (quotientListing rightVertices right.val))
    (quotientListing vertices (joinEquivariantPartitions labels allocation.fst left right).val)
    iso.forward iso.backward iso.left_inverse iso.right_inverse
  have same:=congrArg (fun p : EquivariantSetPartition labels=>(quotientListing vertices p.val).elements.length) joined
  have lengthSum : (sumListing (quotientListing leftVertices left.val) (quotientListing rightVertices right.val)).elements.length=
      (quotientListing leftVertices left.val).elements.length+(quotientListing rightVertices right.val).elements.length:=by
    simp only [sumListing,List.length_append,List.length_map]
  exact same.symm.trans (counted.symm.trans lengthSum)

/-- An actual original C/D child is present exactly when its complete
independent physical support has a real vertex. -/
theorem election_M_source_ENTIRE_actual_CD_frame_HAS_C_D_IFF_independent_physical_supports_nonempty
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U)
    (frame : {frame : ElectionOriginalParallelCDChildFrame U // electionSPParallelSeriesProfileAction false labels frame.val=frame.val}) :
    let allocation:=(electionOriginalCDFixedFrameIndependentSupportAllocationLabels vertices labels).forward frame
    (ElectionOriginalParallelCDFrameHasTag frame.val 10 ↔ Nonempty {v : U // allocation.fst.val v}) ∧
    (ElectionOriginalParallelCDFrameHasTag frame.val 12 ↔ Nonempty {v : U // ¬allocation.fst.val v}) := by
  let assembly:=(electionOriginalCDAssemblyFixedChildFrameLabels vertices labels).backward frame
  let allocation:=(electionOriginalCDFixedFrameIndependentSupportAllocationLabels vertices labels).forward frame
  have cSupport v:=election_CD_assembly_ENTIRE_actual_PHYSICAL_C_SUPPORT_IFF_original_BRANCH_C_code vertices labels assembly v
  have dSupport v:=election_CD_assembly_ENTIRE_actual_COMPLEMENT_D_SUPPORT_IFF_original_BRANCH_D_code vertices labels assembly v
  constructor
  · constructor
    · rintro ⟨C,tag⟩
      induction C using Quotient.inductionOn with
      | h v=>exact ⟨⟨v,(cSupport v).mpr tag⟩⟩
    · rintro ⟨v⟩
      exact ⟨Quotient.mk frame.val.val.partition v.val,(cSupport v.val).mp v.property⟩
  · constructor
    · rintro ⟨C,tag⟩
      induction C using Quotient.inductionOn with
      | h v=>exact ⟨⟨v,(dSupport v).mpr tag⟩⟩
    · rintro ⟨v⟩
      exact ⟨Quotient.mk frame.val.val.partition v.val,(dSupport v.val).mp v.property⟩

def ElectionMOriginalMixedTwoCDFrame {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :=
  {frame : {frame : ElectionOriginalParallelCDChildFrame U // electionSPParallelSeriesProfileAction false labels frame.val=frame.val} //
    (quotientListing vertices frame.val.val.partition).elements.length=2 ∧
      ElectionOriginalParallelCDFrameHasTag frame.val 10 ∧ ElectionOriginalParallelCDFrameHasTag frame.val 12}

noncomputable def electionMOriginalMixedTwoCDFrameListing {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    FiniteListing (ElectionMOriginalMixedTwoCDFrame vertices labels) :=
  subtypeListing (electionOriginalParallelCDOrdinaryFixedFrameListing vertices labels)
    (fun frame=>(quotientListing vertices frame.val.val.partition).elements.length=2 ∧
      ElectionOriginalParallelCDFrameHasTag frame.val 10 ∧ ElectionOriginalParallelCDFrameHasTag frame.val 12)

/-- Exactly TWO mixed C/D children are ONE class in each independent
physical stock. This is derived from the original quotient and tags. -/
theorem election_M_source_ENTIRE_original_MIXED_TWO_CD_frame_IFF_BOTH_independent_assemblies_single_class
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U)
    (frame : {frame : ElectionOriginalParallelCDChildFrame U // electionSPParallelSeriesProfileAction false labels frame.val=frame.val}) :
    let allocation:=(electionOriginalCDFixedFrameIndependentSupportAllocationLabels vertices labels).forward frame
    ((quotientListing vertices frame.val.val.partition).elements.length=2 ∧
      ElectionOriginalParallelCDFrameHasTag frame.val 10 ∧ ElectionOriginalParallelCDFrameHasTag frame.val 12) ↔
      (∃ C : Quotient allocation.snd.fst.fst.val,∀ D : Quotient allocation.snd.fst.fst.val,D=C) ∧
      (∃ C : Quotient allocation.snd.snd.fst.val,∀ D : Quotient allocation.snd.snd.fst.val,D=C) := by
  let allocation:=(electionOriginalCDFixedFrameIndependentSupportAllocationLabels vertices labels).forward frame
  have count:=election_M_source_ENTIRE_actual_CD_frame_class_count_IS_sum_of_independent_physical_C_D_classes vertices labels frame
  change (quotientListing vertices frame.val.val.partition).elements.length=
    (quotientListing (subtypeListing vertices allocation.fst.val) allocation.snd.fst.fst.val).elements.length+
      (quotientListing (subtypeListing vertices (fun v=>¬allocation.fst.val v)) allocation.snd.snd.fst.val).elements.length at count
  have supports:=election_M_source_ENTIRE_actual_CD_frame_HAS_C_D_IFF_independent_physical_supports_nonempty vertices labels frame
  have leftPositive:=election_M_source_ENTIRE_actual_quotient_class_count_POSITIVE_IFF_private_vertex
    (subtypeListing vertices allocation.fst.val) allocation.snd.fst.fst.val
  have rightPositive:=election_M_source_ENTIRE_actual_quotient_class_count_POSITIVE_IFF_private_vertex
    (subtypeListing vertices (fun v=>¬allocation.fst.val v)) allocation.snd.snd.fst.val
  have leftOne:=election_M_source_ENTIRE_listing_count_ONE_IFF_actual_single_class
    (quotientListing (subtypeListing vertices allocation.fst.val) allocation.snd.fst.fst.val)
  have rightOne:=election_M_source_ENTIRE_listing_count_ONE_IFF_actual_single_class
    (quotientListing (subtypeListing vertices (fun v=>¬allocation.fst.val v)) allocation.snd.snd.fst.val)
  constructor
  · rintro ⟨two,hasC,hasD⟩
    have c:=leftPositive.mpr (supports.1.mp hasC)
    have d:=rightPositive.mpr (supports.2.mp hasD)
    exact ⟨leftOne.mp (by omega),rightOne.mp (by omega)⟩
  · rintro ⟨singleC,singleD⟩
    have c:=leftOne.mpr singleC
    have d:=rightOne.mpr singleD
    exact ⟨by omega,supports.1.mpr (leftPositive.mp (by omega)),supports.2.mpr (rightPositive.mp (by omega))⟩

noncomputable def electionMSourceSingleNativeTagAssemblyWholeResidualGraphLabels (isC : Bool)
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso (ElectionMSourceSingleNativeTagAssembly (if isC then 10 else 12) labels)
      (ElectionOriginalFixedSeriesResidualGraph labels (if isC then .c else .d)) :=
  (electionMSourceSingleNativeTagAssemblyWholeGraphLabels (if isC then 10 else 12) vertices labels).trans
    (electionBCOriginalSimpleSResidualTagLabels vertices labels isC).symm

abbrev ElectionMSourceIndependentSCSDGraphs {U : Type} (labels : LabelIso U U) :=
  Sigma (fun support : InvariantPredicate labels=>
    ElectionOriginalFixedSeriesResidualGraph (invariantSubsetPermutation labels support) .c ×
      ElectionOriginalFixedSeriesResidualGraph (invariantSubsetPermutation labels (complementInvariantPredicate labels support)) .d)

/-- BOTH exact mixed-TWO original frame/independent whole S-C times
S-D graph allocation inverses retain all physical labels and actions. -/
noncomputable def electionMOriginalMixedTwoCDFrameIndependentWholeSCSDGraphLabels
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso (ElectionMOriginalMixedTwoCDFrame vertices labels) (ElectionMSourceIndependentSCSDGraphs labels) := by
  let whole:=electionOriginalCDFixedFrameIndependentSupportAllocationLabels vertices labels
  let before:=fun frame : {frame : ElectionOriginalParallelCDChildFrame U // electionSPParallelSeriesProfileAction false labels frame.val=frame.val}=>
    (quotientListing vertices frame.val.val.partition).elements.length=2 ∧
      ElectionOriginalParallelCDFrameHasTag frame.val 10 ∧ ElectionOriginalParallelCDFrameHasTag frame.val 12
  let after:=fun allocation : ElectionOriginalParallelCDIndependentSupportAllocation labels=>
    (∃ C : Quotient allocation.snd.fst.fst.val,∀ D : Quotient allocation.snd.fst.fst.val,D=C) ∧
    (∃ C : Quotient allocation.snd.snd.fst.val,∀ D : Quotient allocation.snd.snd.fst.val,D=C)
  let restricted:=markedSubtypeLabels whole before after
    (fun frame=>(election_M_source_ENTIRE_original_MIXED_TWO_CD_frame_IFF_BOTH_independent_assemblies_single_class vertices labels frame).symm)
  let split : LabelIso {allocation : ElectionOriginalParallelCDIndependentSupportAllocation labels // after allocation}
      (Sigma (fun support : InvariantPredicate labels=>
        ElectionMSourceSingleNativeTagAssembly 10 (invariantSubsetPermutation labels support) ×
          ElectionMSourceSingleNativeTagAssembly 12 (invariantSubsetPermutation labels (complementInvariantPredicate labels support)))) := {
    forward allocation:=⟨allocation.val.fst,⟨allocation.val.snd.fst,allocation.property.1⟩,⟨allocation.val.snd.snd,allocation.property.2⟩⟩
    backward allocation:=⟨⟨allocation.fst,allocation.snd.fst.val,allocation.snd.snd.val⟩,allocation.snd.fst.property,allocation.snd.snd.property⟩
    left_inverse _:=rfl
    right_inverse _:=rfl
  }
  let fibers : LabelIso (Sigma (fun support : InvariantPredicate labels=>
      ElectionMSourceSingleNativeTagAssembly 10 (invariantSubsetPermutation labels support) ×
        ElectionMSourceSingleNativeTagAssembly 12 (invariantSubsetPermutation labels (complementInvariantPredicate labels support))))
      (ElectionMSourceIndependentSCSDGraphs labels) := {
    forward allocation:=⟨allocation.fst,
      (electionMSourceSingleNativeTagAssemblyWholeResidualGraphLabels true (subtypeListing vertices allocation.fst.val)
        (invariantSubsetPermutation labels allocation.fst)).forward allocation.snd.fst,
      (electionMSourceSingleNativeTagAssemblyWholeResidualGraphLabels false (subtypeListing vertices (fun v=>¬allocation.fst.val v))
        (invariantSubsetPermutation labels (complementInvariantPredicate labels allocation.fst))).forward allocation.snd.snd⟩
    backward allocation:=⟨allocation.fst,
      (electionMSourceSingleNativeTagAssemblyWholeResidualGraphLabels true (subtypeListing vertices allocation.fst.val)
        (invariantSubsetPermutation labels allocation.fst)).backward allocation.snd.fst,
      (electionMSourceSingleNativeTagAssemblyWholeResidualGraphLabels false (subtypeListing vertices (fun v=>¬allocation.fst.val v))
        (invariantSubsetPermutation labels (complementInvariantPredicate labels allocation.fst))).backward allocation.snd.snd⟩
    left_inverse allocation:=congrArg (fun pair=>(Sigma.mk allocation.fst pair :
      Sigma (fun support : InvariantPredicate labels=>
        ElectionMSourceSingleNativeTagAssembly 10 (invariantSubsetPermutation labels support) ×
          ElectionMSourceSingleNativeTagAssembly 12 (invariantSubsetPermutation labels (complementInvariantPredicate labels support)))))
      (Prod.ext
        ((electionMSourceSingleNativeTagAssemblyWholeResidualGraphLabels true (subtypeListing vertices allocation.fst.val)
          (invariantSubsetPermutation labels allocation.fst)).left_inverse allocation.snd.fst)
        ((electionMSourceSingleNativeTagAssemblyWholeResidualGraphLabels false (subtypeListing vertices (fun v=>¬allocation.fst.val v))
          (invariantSubsetPermutation labels (complementInvariantPredicate labels allocation.fst))).left_inverse allocation.snd.snd))
    right_inverse allocation:=congrArg (fun pair=>(Sigma.mk allocation.fst pair : ElectionMSourceIndependentSCSDGraphs labels))
      (Prod.ext
        ((electionMSourceSingleNativeTagAssemblyWholeResidualGraphLabels true (subtypeListing vertices allocation.fst.val)
          (invariantSubsetPermutation labels allocation.fst)).right_inverse allocation.snd.fst)
        ((electionMSourceSingleNativeTagAssemblyWholeResidualGraphLabels false (subtypeListing vertices (fun v=>¬allocation.fst.val v))
          (invariantSubsetPermutation labels (complementInvariantPredicate labels allocation.fst))).right_inverse allocation.snd.snd))
  }
  exact restricted.trans (split.trans fibers)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionMSourceCDChildrenOriginalFixedFrameLabels {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso {data : ElectionSPFixedFrameSectionData labels false // ElectionMSourceCDChildrenOnly data}
      {frame : ElectionOriginalParallelCDChildFrame U // electionSPParallelSeriesProfileAction false labels frame.val=frame.val} where
  forward data:=by
    let fixed:=(electionSPFixedProfileFrameSectionLabels vertices labels false).backward data.val
    exact ⟨⟨fixed.val,data.property.1,data.property.2.1,data.property.2.2⟩,fixed.property⟩
  backward frame:=by
    let coded:=(electionSPFixedProfileFrameSectionLabels vertices labels false).forward ⟨frame.val.val,frame.property⟩
    exact ⟨coded,frame.val.property.1,frame.val.property.2.1,frame.val.property.2.2⟩
  left_inverse data:=by
    apply Subtype.ext
    exact (electionSPFixedProfileFrameSectionLabels vertices labels false).right_inverse data.val
  right_inverse frame:=by
    apply Subtype.ext
    apply Subtype.ext
    rfl

abbrev ElectionMOriginalCDFrameRealFlagChoice {U : Type} (vertices : FiniteListing U) (frame : ElectionOriginalParallelCDChildFrame U) :=
  {flags : Bool×Bool //
    (flags.fst=true ∨ ElectionOriginalParallelCDFrameHasTag frame 12) ∧
    (flags.snd=true ∨ ElectionOriginalParallelCDFrameHasTag frame 10) ∧
    3≤(quotientListing vertices frame.val.partition).elements.length+(if flags.fst=true ∨ flags.snd=true then 1 else 0)}

noncomputable def electionMOriginalCDFrameRealFlagChoiceListing {U : Type} (vertices : FiniteListing U) (frame : ElectionOriginalParallelCDChildFrame U) :=
  subtypeListing (productListing boolListing boolListing) (fun flags=>
    (flags.fst=true ∨ ElectionOriginalParallelCDFrameHasTag frame 12) ∧
    (flags.snd=true ∨ ElectionOriginalParallelCDFrameHasTag frame 10) ∧
    3≤(quotientListing vertices frame.val.partition).elements.length+(if flags.fst=true ∨ flags.snd=true then 1 else 0))

/-- Both ENTIRE original M E graph/actual original CD-frame and real
flag inverses; the degree test excludes exactly the physical low ports. -/
noncomputable def electionMOriginalFixedEGraphOriginalCDFramesRealFlagsLabels {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso (ElectionMOriginalFixedEGraph labels false)
      (Sigma (fun frame : {frame : ElectionOriginalParallelCDChildFrame U // electionSPParallelSeriesProfileAction false labels frame.val=frame.val}=>
        ElectionMOriginalCDFrameRealFlagChoice vertices frame.val)) := by
  let base:=electionMSourceCDChildrenOriginalFixedFrameLabels vertices labels
  let flags : LabelIso (Sigma (ElectionMSourceERealFlagChoice vertices (permutation:=labels)))
      (Sigma (fun frame : {frame : ElectionOriginalParallelCDChildFrame U // electionSPParallelSeriesProfileAction false labels frame.val=frame.val}=>
        ElectionMOriginalCDFrameRealFlagChoice vertices frame.val)) := {
    forward pair:=⟨base.forward pair.fst,pair.snd⟩
    backward pair:=⟨base.backward pair.fst,pair.snd⟩
    left_inverse pair:=by apply Sigma.ext (base.left_inverse pair.fst);rfl
    right_inverse pair:=by apply Sigma.ext (base.right_inverse pair.fst);rfl
  }
  exact (electionMOriginalFixedEGraphIndependentChildrenRealFlagsLabels vertices labels).trans flags

noncomputable def electionMOriginalCDFrameWholeFlagWeight {U : Type} (vertices : FiniteListing U) (frame : ElectionOriginalParallelCDChildFrame U) : Nat :=
  let count:=(quotientListing vertices frame.val.partition).elements.length
  let hasC:=ElectionOriginalParallelCDFrameHasTag frame 10
  let hasD:=ElectionOriginalParallelCDFrameHasTag frame 12
  let all:=(if hasD then 2 else 1)*(if hasC then 2 else 1)
  if count<2 then 0 else if count<3 then all-(if hasC ∧ hasD then 1 else 0) else all

theorem election_M_source_ENTIRE_original_fixed_CD_frame_real_flag_count
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U)
    (frame : {frame : ElectionOriginalParallelCDChildFrame U // electionSPParallelSeriesProfileAction false labels frame.val=frame.val}) :
    (electionMOriginalCDFrameRealFlagChoiceListing vertices frame.val).elements.length=electionMOriginalCDFrameWholeFlagWeight vertices frame.val := by
  exact (cardinality_from_listing _ (electionMOriginalCDFrameRealFlagChoiceListing vertices frame.val)).symm.trans
    (election_M_source_ENTIRE_original_C_D_real_flag_count_HAS_exact_M_low_port_exclusions vertices
      ((electionMSourceCDChildrenOriginalFixedFrameLabels vertices labels).backward frame))

theorem election_M_source_ENTIRE_actual_CD_child_HOMOGENEITY_IFF_other_child_absent
    {U : Type} (frame : ElectionOriginalParallelCDChildFrame U) :
    (ElectionOriginalParallelCDFrameHomogeneous frame 10 ↔ ¬ElectionOriginalParallelCDFrameHasTag frame 12) ∧
    (ElectionOriginalParallelCDFrameHomogeneous frame 12 ↔ ¬ElectionOriginalParallelCDFrameHasTag frame 10) := by
  constructor
  · constructor
    · intro all ⟨C,tag⟩;have same:=all C;omega
    · intro absent C
      have member:=frame.property.2.2 C
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      exact member.elim id (fun d=>False.elim (absent ⟨C,d⟩))
  · constructor
    · intro all ⟨C,tag⟩;have same:=all C;omega
    · intro absent C
      have member:=frame.property.2.2 C
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      exact member.elim (fun c=>False.elim (absent ⟨C,c⟩)) id

theorem election_M_source_ENTIRE_actual_CD_BOTH_child_tags_DERIVE_TWO_actual_classes
    {U : Type} (vertices : FiniteListing U) (frame : ElectionOriginalParallelCDChildFrame U)
    (hasC : ElectionOriginalParallelCDFrameHasTag frame 10) (hasD : ElectionOriginalParallelCDFrameHasTag frame 12) :
    2≤(quotientListing vertices frame.val.partition).elements.length := by
  obtain ⟨C,c⟩:=hasC
  obtain ⟨D,d⟩:=hasD
  apply (election_rmt_virtual_ENTIRE_listing_TWO_distinct_IFF_count (quotientListing vertices frame.val.partition)).mp
  refine ⟨C,D,?_⟩
  intro same
  rw [same] at c
  omega

/-- Restoring the genuine one-C, one-D and unflagged mixed-two cells
recovers the ENTIRE true non-bare E flag stock at every physical order. -/
theorem election_M_source_ENTIRE_actual_CD_frame_M_flag_weight_PLUS_exact_low_port_corrections_EQUALS_TRUE_E_flags
    {U : Type} (vertices : FiniteListing U) (frame : ElectionOriginalParallelCDChildFrame U) :
    electionMOriginalCDFrameWholeFlagWeight vertices frame+
      2*(if (quotientListing vertices frame.val.partition).elements.length=1 ∧ ElectionOriginalParallelCDFrameHomogeneous frame 10 then 1 else 0)+
      2*(if (quotientListing vertices frame.val.partition).elements.length=1 ∧ ElectionOriginalParallelCDFrameHomogeneous frame 12 then 1 else 0)+
      (if (quotientListing vertices frame.val.partition).elements.length=2 ∧
        ElectionOriginalParallelCDFrameHasTag frame 10 ∧ ElectionOriginalParallelCDFrameHasTag frame 12 then 1 else 0)=
      (electionOriginalParallelTrueEFlagListing frame).elements.length := by
  let count:=(quotientListing vertices frame.val.partition).elements.length
  change (if count<2 then 0 else if count<3 then
      (if ElectionOriginalParallelCDFrameHasTag frame 12 then 2 else 1)*
        (if ElectionOriginalParallelCDFrameHasTag frame 10 then 2 else 1)-
        (if ElectionOriginalParallelCDFrameHasTag frame 10 ∧ ElectionOriginalParallelCDFrameHasTag frame 12 then 1 else 0)
      else (if ElectionOriginalParallelCDFrameHasTag frame 12 then 2 else 1)*
        (if ElectionOriginalParallelCDFrameHasTag frame 10 then 2 else 1))+
    2*(if count=1 ∧ ElectionOriginalParallelCDFrameHomogeneous frame 10 then 1 else 0)+
    2*(if count=1 ∧ ElectionOriginalParallelCDFrameHomogeneous frame 12 then 1 else 0)+
    (if count=2 ∧ ElectionOriginalParallelCDFrameHasTag frame 10 ∧ ElectionOriginalParallelCDFrameHasTag frame 12 then 1 else 0)=_
  have point:=election_P_E_ENTIRE_actual_TRUE_FLAG_count_PLUS_TWO_C_AND_TWO_D_corrections_IS_FOUR frame
  have homogeneous:=election_M_source_ENTIRE_actual_CD_child_HOMOGENEITY_IFF_other_child_absent frame
  by_cases c : ElectionOriginalParallelCDFrameHasTag frame 10
  · by_cases d : ElectionOriginalParallelCDFrameHasTag frame 12
    · have notC : ¬ElectionOriginalParallelCDFrameHomogeneous frame 10:=fun all=>(homogeneous.1.mp all) d
      have notD : ¬ElectionOriginalParallelCDFrameHomogeneous frame 12:=fun all=>(homogeneous.2.mp all) c
      have two:=election_M_source_ENTIRE_actual_CD_BOTH_child_tags_DERIVE_TWO_actual_classes vertices frame c d
      have notSmall : ¬count<2:=by omega
      have trueSize : (electionOriginalParallelTrueEFlagListing frame).elements.length=4:=by
        simp only [notC,notD,ite_false,Nat.mul_zero,Nat.add_zero] at point
        exact point
      rw [trueSize]
      by_cases middle : count<3
      · have same : count=2:=by omega
        simp [c,d,notC,notD,same]
      · have notTwo : ¬count=2:=by omega
        simp [c,d,notC,notD,notSmall,middle,notTwo]
    · have allC:=homogeneous.1.mpr d
      have notD : ¬ElectionOriginalParallelCDFrameHomogeneous frame 12:=fun all=>(homogeneous.2.mp all) c
      have positive : 0<count:=List.length_pos_of_mem ((quotientListing vertices frame.val.partition).complete (Classical.choose c))
      have trueSize : (electionOriginalParallelTrueEFlagListing frame).elements.length=2:=by
        simp only [allC,notD,ite_true,ite_false,Nat.mul_zero,Nat.add_zero] at point
        omega
      rw [trueSize]
      by_cases one : count=1
      · simp [c,d,one,allC,notD]
      · have notSmall : ¬count<2:=by omega
        simp [c,d,allC,notD,one,notSmall]
  · by_cases d : ElectionOriginalParallelCDFrameHasTag frame 12
    · have allD:=homogeneous.2.mpr c
      have notC : ¬ElectionOriginalParallelCDFrameHomogeneous frame 10:=fun all=>(homogeneous.1.mp all) d
      have positive : 0<count:=List.length_pos_of_mem ((quotientListing vertices frame.val.partition).complete (Classical.choose d))
      have trueSize : (electionOriginalParallelTrueEFlagListing frame).elements.length=2:=by
        simp only [notC,allD,ite_false,ite_true,Nat.mul_zero] at point
        omega
      rw [trueSize]
      by_cases one : count=1
      · simp [c,d,one,notC,allD]
      · have notSmall : ¬count<2:=by omega
        simp [c,d,notC,allD,one,notSmall]
    · have allC:=homogeneous.1.mpr d
      have allD:=homogeneous.2.mpr c
      have empty (C : Quotient frame.val.partition) : False:=by
        have a:=allC C
        have b:=allD C
        omega
      have zero (xs : List (Quotient frame.val.partition)) : xs.length=0:=by
        cases xs with
        | nil=>rfl
        | cons C tail=>exact False.elim (empty C)
      have noClasses : count=0:=zero _
      have trueSize : (electionOriginalParallelTrueEFlagListing frame).elements.length=0:=by
        simp only [allC,allD,ite_true] at point
        omega
      rw [trueSize]
      simp [noClasses]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Complete original M E/true non-bare E graph counts differ by the
exact physical one-C, one-D and mixed-two correction frame stocks. -/
theorem election_M_source_ENTIRE_original_E_M_GRAPH_PLUS_exact_low_port_frame_corrections_IS_TRUE_E_GRAPH_ALL_LISTINGS
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U)
    (mGraphs : FiniteListing (ElectionMOriginalFixedEGraph labels false))
    (pGraphs : FiniteListing {graph : {graph : {factor : ElectionSPTerminalIrreducibleFactor U // electionOriginalNetworkClosureTag
      (electionOriginalNetworkClosureSignature (electionOriginalBlockFiniteCode factor.val (Sum.inl 0) (Sum.inl 1)))=14} //
      transportedRelation (electionSPPhysicalPoleActionLabels false labels) graph.val.val=graph.val.val} //
      Nonempty (Quotient (electionPhysicalParallelPartition graph.val.val.val))})
    (frames : FiniteListing {frame : ElectionOriginalParallelCDChildFrame U // electionSPParallelSeriesProfileAction false labels frame.val=frame.val}) :
    mGraphs.elements.length+
      2*(subtypeListing frames (fun frame=>(quotientListing vertices frame.val.val.partition).elements.length=1 ∧ ElectionOriginalParallelCDFrameHomogeneous frame.val 10)).elements.length+
      2*(subtypeListing frames (fun frame=>(quotientListing vertices frame.val.val.partition).elements.length=1 ∧ ElectionOriginalParallelCDFrameHomogeneous frame.val 12)).elements.length+
      (subtypeListing frames (fun frame=>(quotientListing vertices frame.val.val.partition).elements.length=2 ∧
        ElectionOriginalParallelCDFrameHasTag frame.val 10 ∧ ElectionOriginalParallelCDFrameHasTag frame.val 12)).elements.length=
      pGraphs.elements.length := by
  let mFlags:=fun frame : {frame : ElectionOriginalParallelCDChildFrame U // electionSPParallelSeriesProfileAction false labels frame.val=frame.val}=>
    electionMOriginalCDFrameRealFlagChoiceListing vertices frame.val
  let pFlags:=fun frame : {frame : ElectionOriginalParallelCDChildFrame U // electionSPParallelSeriesProfileAction false labels frame.val=frame.val}=>
    electionOriginalParallelTrueEFlagListing frame.val
  let mIso:=electionMOriginalFixedEGraphOriginalCDFramesRealFlagsLabels vertices labels
  let pIso:=electionOriginalTrueParallelEOrdinaryFixedGraphFlagLabels vertices labels
  have mCount:=bijection_listing_length mGraphs (sigmaListing frames mFlags) mIso.forward mIso.backward mIso.left_inverse mIso.right_inverse
  have pCount:=bijection_listing_length pGraphs (sigmaListing frames pFlags) pIso.forward pIso.backward pIso.left_inverse pIso.right_inverse
  have mSum : (sigmaListing frames mFlags).elements.length=(frames.elements.map (fun frame=>(mFlags frame).elements.length)).sum:=
    listSigma_length frames.elements (fun frame=>(mFlags frame).elements)
  have pSum : (sigmaListing frames pFlags).elements.length=(frames.elements.map (fun frame=>(pFlags frame).elements.length)).sum:=
    listSigma_length frames.elements (fun frame=>(pFlags frame).elements)
  let A := {frame : ElectionOriginalParallelCDChildFrame U // electionSPParallelSeriesProfileAction false labels frame.val=frame.val}
  have selectionCons (x : A) (xs : List A) (test : A→Prop) :
      selectionSize (x::xs) test=(if test x then 1 else 0)+selectionSize xs test := by
    by_cases h : test x <;> simp [selectionSize,h,Nat.add_comm]
  have algebra (xs : List {frame : ElectionOriginalParallelCDChildFrame U // electionSPParallelSeriesProfileAction false labels frame.val=frame.val}) :
      (xs.map (fun frame=>(mFlags frame).elements.length)).sum+
        2*selectionSize xs (fun frame=>(quotientListing vertices frame.val.val.partition).elements.length=1 ∧ ElectionOriginalParallelCDFrameHomogeneous frame.val 10)+
        2*selectionSize xs (fun frame=>(quotientListing vertices frame.val.val.partition).elements.length=1 ∧ ElectionOriginalParallelCDFrameHomogeneous frame.val 12)+
        selectionSize xs (fun frame=>(quotientListing vertices frame.val.val.partition).elements.length=2 ∧
          ElectionOriginalParallelCDFrameHasTag frame.val 10 ∧ ElectionOriginalParallelCDFrameHasTag frame.val 12)=
        (xs.map (fun frame=>(pFlags frame).elements.length)).sum := by
    induction xs with
    | nil=>rfl
    | cons frame xs ih=>
      have point:=election_M_source_ENTIRE_actual_CD_frame_M_flag_weight_PLUS_exact_low_port_corrections_EQUALS_TRUE_E_flags vertices frame.val
      rw [←election_M_source_ENTIRE_original_fixed_CD_frame_real_flag_count vertices labels frame] at point
      change (mFlags frame).elements.length+
        2*(if (quotientListing vertices frame.val.val.partition).elements.length=1 ∧ ElectionOriginalParallelCDFrameHomogeneous frame.val 10 then 1 else 0)+
        2*(if (quotientListing vertices frame.val.val.partition).elements.length=1 ∧ ElectionOriginalParallelCDFrameHomogeneous frame.val 12 then 1 else 0)+
        (if (quotientListing vertices frame.val.val.partition).elements.length=2 ∧ ElectionOriginalParallelCDFrameHasTag frame.val 10 ∧ ElectionOriginalParallelCDFrameHasTag frame.val 12 then 1 else 0)=
        (pFlags frame).elements.length at point
      simp only [List.map_cons,List.sum_cons]
      rw [selectionCons,selectionCons,selectionCons]
      by_cases c : (quotientListing vertices frame.val.val.partition).elements.length=1 ∧ ElectionOriginalParallelCDFrameHomogeneous frame.val 10 <;>
        by_cases d : (quotientListing vertices frame.val.val.partition).elements.length=1 ∧ ElectionOriginalParallelCDFrameHomogeneous frame.val 12 <;>
        by_cases mixed : (quotientListing vertices frame.val.val.partition).elements.length=2 ∧
          ElectionOriginalParallelCDFrameHasTag frame.val 10 ∧ ElectionOriginalParallelCDFrameHasTag frame.val 12 <;>
        simp [c,d,mixed] at point ⊢ <;> omega
  rw [mCount,pCount,mSum,pSum,selection_size_listing,selection_size_listing,selection_size_listing]
  exact algebra frames.elements

theorem election_M_source_ENTIRE_original_E_M_GRAPH_PLUS_exact_low_port_frame_corrections_IS_TRUE_E_GRAPH
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    (electionMOriginalFixedEGraphListing vertices labels false).elements.length+
      2*(electionMOriginalSingleCDFrameListing 10 vertices labels).elements.length+
      2*(electionMOriginalSingleCDFrameListing 12 vertices labels).elements.length+
      (electionMOriginalMixedTwoCDFrameListing vertices labels).elements.length=
      (electionOriginalTrueParallelEGraphListing vertices labels).elements.length :=
  election_M_source_ENTIRE_original_E_M_GRAPH_PLUS_exact_low_port_frame_corrections_IS_TRUE_E_GRAPH_ALL_LISTINGS vertices labels
    (electionMOriginalFixedEGraphListing vertices labels false) (electionOriginalTrueParallelEGraphListing vertices labels)
    (electionOriginalParallelCDOrdinaryFixedFrameListing vertices labels)

noncomputable def electionMOriginalSCSDPhysicalSupportConvolution {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) : Nat :=
  ((invariantPredicateListing vertices labels).elements.map (fun support=>
    (electionOriginalFixedSeriesResidualGraphListing (subtypeListing vertices support.val) (invariantSubsetPermutation labels support) .c).elements.length*
      (electionOriginalFixedSeriesResidualGraphListing (subtypeListing vertices (fun v=>¬support.val v))
        (invariantSubsetPermutation labels (complementInvariantPredicate labels support)) .d).elements.length)).sum

theorem election_M_source_ENTIRE_original_MIXED_TWO_CD_count_IS_WHOLE_independent_SC_times_SD_support_convolution_ALL_LISTINGS
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U)
    (frames : FiniteListing (ElectionMOriginalMixedTwoCDFrame vertices labels))
    (supports : FiniteListing (InvariantPredicate labels))
    (cGraphs : ∀ support : InvariantPredicate labels,FiniteListing (ElectionOriginalFixedSeriesResidualGraph (invariantSubsetPermutation labels support) .c))
    (dGraphs : ∀ support : InvariantPredicate labels,FiniteListing (ElectionOriginalFixedSeriesResidualGraph
      (invariantSubsetPermutation labels (complementInvariantPredicate labels support)) .d)) :
    frames.elements.length=(supports.elements.map (fun support=>(cGraphs support).elements.length*(dGraphs support).elements.length)).sum := by
  let independent:=sigmaListing supports (fun support=>productListing (cGraphs support) (dGraphs support))
  let iso:=electionMOriginalMixedTwoCDFrameIndependentWholeSCSDGraphLabels vertices labels
  have counted:=bijection_listing_length frames independent iso.forward iso.backward iso.left_inverse iso.right_inverse
  have total:=listSigma_length supports.elements (fun support=>(productListing (cGraphs support) (dGraphs support)).elements)
  have products:=List.map_congr_left (l:=supports.elements) (fun support _=>listProduct_length (cGraphs support).elements (dGraphs support).elements)
  exact counted.trans (total.trans (congrArg List.sum products))

theorem election_M_source_ENTIRE_original_MIXED_TWO_CD_count_IS_WHOLE_independent_SC_times_SD_support_convolution
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    (electionMOriginalMixedTwoCDFrameListing vertices labels).elements.length=electionMOriginalSCSDPhysicalSupportConvolution vertices labels :=
  election_M_source_ENTIRE_original_MIXED_TWO_CD_count_IS_WHOLE_independent_SC_times_SD_support_convolution_ALL_LISTINGS vertices labels
    (electionMOriginalMixedTwoCDFrameListing vertices labels) (invariantPredicateListing vertices labels)
    (fun support=>electionOriginalFixedSeriesResidualGraphListing (subtypeListing vertices support.val) (invariantSubsetPermutation labels support) .c)
    (fun support=>electionOriginalFixedSeriesResidualGraphListing (subtypeListing vertices (fun v=>¬support.val v))
      (invariantSubsetPermutation labels (complementInvariantPredicate labels support)) .d)

/-- ENTIRE original M E GRAPH count plus TWO whole S-C graphs, TWO
whole S-D graphs and ONE full physical S-C*S-D support stock equals
true non-bare E. All exact correction populations have BOTH inverses. -/
theorem election_M_source_ENTIRE_original_E_M_GRAPH_PLUS_TWO_SC_TWO_SD_SCSD_EQUALS_TRUE_nonbare_E_GRAPH
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    (electionMOriginalFixedEGraphListing vertices labels false).elements.length+
      2*(electionOriginalFixedSeriesResidualGraphListing vertices labels .c).elements.length+
      2*(electionOriginalFixedSeriesResidualGraphListing vertices labels .d).elements.length+
      electionMOriginalSCSDPhysicalSupportConvolution vertices labels=
      (electionOriginalTrueParallelEGraphListing vertices labels).elements.length := by
  have counted:=election_M_source_ENTIRE_original_E_M_GRAPH_PLUS_exact_low_port_frame_corrections_IS_TRUE_E_GRAPH vertices labels
  have cCount:=election_M_source_ENTIRE_actual_single_CD_correction_frame_count_IS_WHOLE_original_S_GRAPH true vertices labels
  have dCount:=election_M_source_ENTIRE_actual_single_CD_correction_frame_count_IS_WHOLE_original_S_GRAPH false vertices labels
  change (electionMOriginalSingleCDFrameListing 10 vertices labels).elements.length=(electionOriginalFixedSeriesResidualGraphListing vertices labels .c).elements.length at cCount
  change (electionMOriginalSingleCDFrameListing 12 vertices labels).elements.length=(electionOriginalFixedSeriesResidualGraphListing vertices labels .d).elements.length at dCount
  rw [cCount,dCount,election_M_source_ENTIRE_original_MIXED_TWO_CD_count_IS_WHOLE_independent_SC_times_SD_support_convolution] at counted
  exact counted

/-- All actual supports, complete physical S graphs and cycle-binomial
multiplicities normalize to the genuine S-C*S-D whole convolution. -/
theorem election_M_source_ENTIRE_actual_SC_SD_physical_support_convolution_IS_genuine_numeric_WHOLE_convolution
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    electionMOriginalSCSDPhysicalSupportConvolution vertices labels=
      electionHeadNumericWholeConvolution (electionOriginalNumericSResidualSourceEvaluator .c)
        (electionOriginalNumericSResidualSourceEvaluator .d) (actualPermutationNumericProfile vertices labels) := by
  have normalized (support : InvariantPredicate labels) :
      (electionOriginalFixedSeriesResidualGraphListing (subtypeListing vertices support.val) (invariantSubsetPermutation labels support) .c).elements.length*
        (electionOriginalFixedSeriesResidualGraphListing (subtypeListing vertices (fun v=>¬support.val v))
          (invariantSubsetPermutation labels (complementInvariantPredicate labels support)) .d).elements.length=
      electionOriginalNumericSResidualSourceEvaluator .c (actualMarkedNumericProfile vertices labels support)*
        electionOriginalNumericSResidualSourceEvaluator .d (actualUnmarkedNumericProfile vertices labels support) := by
    have c:=election_S_residual_source_ENTIRE_ALL_original_PHYSICAL_fixed_S_GRAPH_counts_IS_genuine_UNFUELLED_SOURCE
      (subtypeListing vertices support.val) (invariantSubsetPermutation labels support) .c
    have d:=election_S_residual_source_ENTIRE_ALL_original_PHYSICAL_fixed_S_GRAPH_counts_IS_genuine_UNFUELLED_SOURCE
      (subtypeListing vertices (fun v=>¬support.val v)) (invariantSubsetPermutation labels (complementInvariantPredicate labels support)) .d
    exact (congrArg (fun n : Nat=>n*(electionOriginalFixedSeriesResidualGraphListing
      (subtypeListing vertices (fun v=>¬support.val v)) (invariantSubsetPermutation labels (complementInvariantPredicate labels support)) .d).elements.length) c).trans
      (congrArg (fun n : Nat=>electionOriginalNumericSResidualSourceEvaluator .c (actualMarkedNumericProfile vertices labels support)*n) d)
  exact (congrArg List.sum (List.map_congr_left (l:=(invariantPredicateListing vertices labels).elements) (fun support _=>normalized support))).trans
    (election_head_product_ENTIRE_actual_PHYSICAL_support_sum_IS_numeric_WHOLE_convolution vertices labels
      (electionOriginalNumericSResidualSourceEvaluator .c) (electionOriginalNumericSResidualSourceEvaluator .d)
      (election_S_residual_source_ENTIRE_ALL_genuine_UNFUELLED_getters_PROFILE_inventory_invariant .c)
      (election_S_residual_source_ENTIRE_ALL_genuine_UNFUELLED_getters_PROFILE_inventory_invariant .d))

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Literal third PGOOD summand with the source's two unit subtractions
and both genuine S correction ports. -/
def electionMSourceLiteralPMRE {Dual : Type} (ops : ElectionAVNetworkDualOps Dual)
    (s : ElectionOriginalElevenResidual→Dual) (mC mD : Dual) : Dual :=
  let cross:=ops.mul (ops.add mC [ops.scale ops.one (-1)]) (ops.add mD [ops.scale ops.one (-1)])
  let ge2c:=ops.add mC [ops.scale ops.one (-1),ops.scale (s .c) (-1)]
  let ge2d:=ops.add mD [ops.scale ops.one (-1),ops.scale (s .d) (-1)]
  ops.add (ops.scale cross 4)
    [ops.scale (ops.mul (s .c) (s .d)) (-1),ops.scale ge2c 2,ops.scale ge2d 2]

noncomputable def electionMOriginalPMREScalarSourceIndex (bound : Nat) : ElectionRationalCycleTable :=
  electionMSourceLiteralPMRE (electionRMTRingBodySourceTableOps bound)
    (fun residual=>electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator residual))
    (electionOriginalMCScalarSourceIndex bound) (electionOriginalMDScalarSourceIndex bound)

theorem election_M_source_ENTIRE_actual_literal_PMRE_IS_THIRD_complete_PGOOD_summand
    {Dual : Type} (ops : ElectionAVNetworkDualOps Dual) (s : ElectionOriginalElevenResidual→Dual) (mC mD : Dual) :
    electionAVBlockLiteralPGood ops s mC mD=
      ops.add (electionMSourceLiteralPMRA ops s mD)
        [electionMSourceLiteralPMRB ops s mC,electionMSourceLiteralPMRE ops s mC mD] := rfl

theorem election_M_source_ENTIRE_actual_SOURCE_MUL_RIGHT_SCALE_observation
    (bound : Nat) (first second : ElectionRationalCycleTable)
    (secondBounded : ElectionRationalCycleBounded bound second) (scalar : Rat) (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionRationalCycleMul bound first (electionRationalCycleScale bound second scalar)) observe=
      scalar*electionRationalCycleObservation (electionRationalCycleMul bound first second) observe := by
  rw [election_rational_cycle_ENTIRE_mul_observation]
  simp only [election_rational_cycle_ENTIRE_scale_bounded_observation bound second secondBounded]
  rw [election_rational_cycle_ENTIRE_observation_scalar,←election_rational_cycle_ENTIRE_mul_observation]

theorem election_M_source_ENTIRE_actual_SOURCE_MUL_LEFT_SCALE_observation
    (bound : Nat) (first second : ElectionRationalCycleTable)
    (firstBounded : ElectionRationalCycleBounded bound first) (scalar : Rat) (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionRationalCycleMul bound (electionRationalCycleScale bound first scalar) second) observe=
      scalar*electionRationalCycleObservation (electionRationalCycleMul bound first second) observe := by
  rw [election_rational_cycle_ENTIRE_mul_comm_observation,
    election_M_source_ENTIRE_actual_SOURCE_MUL_RIGHT_SCALE_observation bound second first firstBounded,
    election_rational_cycle_ENTIRE_mul_comm_observation bound second first]

theorem election_M_source_ENTIRE_literal_PMRE_cross_ALL_observations
    (bound : Nat) (c d : ElectionRationalCycleTable)
    (cBounded : ElectionRationalCycleBounded bound c) (dBounded : ElectionRationalCycleBounded bound d)
    (cOrdered : ElectionRationalCycleOrdered c) (dOrdered : ElectionRationalCycleOrdered d)
    (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionRationalCycleMul bound
      (electionRationalCycleAdd bound [c,electionRationalCycleScale bound electionRationalCycleOne (-1)])
      (electionRationalCycleAdd bound [d,electionRationalCycleScale bound electionRationalCycleOne (-1)])) observe=
      electionRationalCycleObservation (electionRationalCycleMul bound c d) observe-
        electionRationalCycleObservation c observe-electionRationalCycleObservation d observe+
        electionRationalCycleObservation electionRationalCycleOne observe := by
  rw [election_ring_power_ENTIRE_actual_SOURCE_CAUCHY_distributes_LEFT_over_complete_ADD]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
  rw [election_ring_power_ENTIRE_actual_SOURCE_CAUCHY_distributes_RIGHT_over_complete_ADD,
    election_ring_power_ENTIRE_actual_SOURCE_CAUCHY_distributes_RIGHT_over_complete_ADD]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
  rw [election_M_source_ENTIRE_actual_SOURCE_MUL_RIGHT_SCALE_observation bound c electionRationalCycleOne
      (election_rational_cycle_ENTIRE_one_bounded bound),
    election_M_source_ENTIRE_actual_SOURCE_MUL_LEFT_SCALE_observation bound electionRationalCycleOne d
      (election_rational_cycle_ENTIRE_one_bounded bound),
    election_M_source_ENTIRE_actual_SOURCE_MUL_LEFT_SCALE_observation bound electionRationalCycleOne
      (electionRationalCycleScale bound electionRationalCycleOne (-1)) (election_rational_cycle_ENTIRE_one_bounded bound),
    election_M_source_ENTIRE_actual_SOURCE_MUL_RIGHT_SCALE_observation bound electionRationalCycleOne electionRationalCycleOne
      (election_rational_cycle_ENTIRE_one_bounded bound),
    election_rational_cycle_ENTIRE_mul_one_bounded_ordered_observation bound c cBounded cOrdered,
    election_rational_cycle_ENTIRE_mul_comm_observation bound electionRationalCycleOne d,
    election_rational_cycle_ENTIRE_mul_one_bounded_ordered_observation bound d dBounded dOrdered,
    election_rational_cycle_ENTIRE_mul_one_bounded_ordered_observation bound electionRationalCycleOne
      (election_rational_cycle_ENTIRE_one_bounded bound) election_rational_cycle_ENTIRE_one_ordered]
  simp only [Rat.neg_mul,Rat.one_mul,Rat.neg_neg,Rat.sub_eq_add_neg,Rat.add_assoc]


theorem election_M_source_ENTIRE_literal_PMRE_weighted_ALL_WORD_observation
    (bound : Nat) (c d sc sd : ElectionRationalCycleTable)
    (cBounded : ElectionRationalCycleBounded bound c) (dBounded : ElectionRationalCycleBounded bound d)
    (scBounded : ElectionRationalCycleBounded bound sc) (sdBounded : ElectionRationalCycleBounded bound sd)
    (cOrdered : ElectionRationalCycleOrdered c) (dOrdered : ElectionRationalCycleOrdered d)
    (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionMSourceLiteralPMRE (electionRMTRingBodySourceTableOps bound)
      (fun residual=>if residual=.c then sc else sd) c d) observe=
      (4*electionRationalCycleObservation (electionRationalCycleMul bound c d) observe-
        2*electionRationalCycleObservation c observe-2*electionRationalCycleObservation d observe)-
        2*electionRationalCycleObservation sc observe-2*electionRationalCycleObservation sd observe-
        electionRationalCycleObservation (electionRationalCycleMul bound sc sd) observe := by
  let cross:=electionRationalCycleMul bound
    (electionRationalCycleAdd bound [c,electionRationalCycleScale bound electionRationalCycleOne (-1)])
    (electionRationalCycleAdd bound [d,electionRationalCycleScale bound electionRationalCycleOne (-1)])
  let ge2c:=electionRationalCycleAdd bound [c,electionRationalCycleScale bound electionRationalCycleOne (-1),electionRationalCycleScale bound sc (-1)]
  let ge2d:=electionRationalCycleAdd bound [d,electionRationalCycleScale bound electionRationalCycleOne (-1),electionRationalCycleScale bound sd (-1)]
  dsimp only [electionMSourceLiteralPMRE,electionRMTRingBodySourceTableOps]
  simp only [ite_eq_right (show ElectionOriginalElevenResidual.d≠.c by intro same;cases same)]
  change electionRationalCycleObservation (electionRationalCycleAdd bound [electionRationalCycleScale bound cross 4,
    electionRationalCycleScale bound (electionRationalCycleMul bound sc sd) (-1),electionRationalCycleScale bound ge2c 2,
    electionRationalCycleScale bound ge2d 2]) observe=_
  have outerBounded : ∀ table,table∈[electionRationalCycleScale bound cross 4,
      electionRationalCycleScale bound (electionRationalCycleMul bound sc sd) (-1),electionRationalCycleScale bound ge2c 2,
      electionRationalCycleScale bound ge2d 2]→ElectionRationalCycleBounded bound table := by
    intro table member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl <;> exact election_rational_cycle_ENTIRE_clean_bounded bound _
  have ge2 (a b : ElectionRationalCycleTable) (aBounded : ElectionRationalCycleBounded bound a)
      (bBounded : ElectionRationalCycleBounded bound b) :
      electionRationalCycleObservation (electionRationalCycleAdd bound [a,electionRationalCycleScale bound electionRationalCycleOne (-1),
        electionRationalCycleScale bound b (-1)]) observe=
        electionRationalCycleObservation a observe-electionRationalCycleObservation electionRationalCycleOne observe-
          electionRationalCycleObservation b observe := by
    have bounded : ∀ table,table∈[a,electionRationalCycleScale bound electionRationalCycleOne (-1),
        electionRationalCycleScale bound b (-1)]→ElectionRationalCycleBounded bound table := by
      intro table member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl
      · exact aBounded
      · exact election_rational_cycle_ENTIRE_clean_bounded bound _
      · exact election_rational_cycle_ENTIRE_clean_bounded bound _
    rw [election_rational_cycle_ENTIRE_add_bounded_observation bound _ bounded]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
    rw [election_rational_cycle_ENTIRE_scale_bounded_observation bound electionRationalCycleOne
        (election_rational_cycle_ENTIRE_one_bounded bound),
      election_rational_cycle_ENTIRE_scale_bounded_observation bound b bBounded]
    simp only [Rat.neg_mul,Rat.one_mul,Rat.sub_eq_add_neg,Rat.add_assoc]
  rw [election_rational_cycle_ENTIRE_add_bounded_observation bound _ outerBounded]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
  rw [election_rational_cycle_ENTIRE_scale_bounded_observation bound cross (election_rational_cycle_ENTIRE_clean_bounded bound _),
    election_rational_cycle_ENTIRE_scale_bounded_observation bound (electionRationalCycleMul bound sc sd) (election_rational_cycle_ENTIRE_clean_bounded bound _),
    election_rational_cycle_ENTIRE_scale_bounded_observation bound ge2c (election_rational_cycle_ENTIRE_clean_bounded bound _),
    election_rational_cycle_ENTIRE_scale_bounded_observation bound ge2d (election_rational_cycle_ENTIRE_clean_bounded bound _)]
  have crossLaw:=election_M_source_ENTIRE_literal_PMRE_cross_ALL_observations bound c d cBounded dBounded cOrdered dOrdered observe
  change electionRationalCycleObservation cross observe=_ at crossLaw
  have cLaw:=ge2 c sc cBounded scBounded
  have dLaw:=ge2 d sd dBounded sdBounded
  change electionRationalCycleObservation ge2c observe=_ at cLaw
  change electionRationalCycleObservation ge2d observe=_ at dLaw
  rw [crossLaw,cLaw,dLaw]
  grind

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_M_source_ENTIRE_original_E_M_GRAPH_normalized_count_IS_TRUE_PE_MINUS_TWO_SC_TWO_SD_SCSD
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    mkRat ((electionMOriginalFixedEGraphListing vertices labels false).elements.length : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels))=
      mkRat ((electionOriginalTrueParallelEGraphListing vertices labels).elements.length : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels))-
      2*mkRat ((electionOriginalFixedSeriesResidualGraphListing vertices labels .c).elements.length : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels))-
      2*mkRat ((electionOriginalFixedSeriesResidualGraphListing vertices labels .d).elements.length : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels))-
      mkRat (electionMOriginalSCSDPhysicalSupportConvolution vertices labels : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels)) := by
  let z:=numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels)
  have positive : z≠0:=Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)
  have twice (n : Nat) : mkRat ((2 : Int)*(n : Int)) z=2*mkRat (n : Int) z := by
    change _=mkRat 2 1*_
    rw [Rat.mkRat_mul_mkRat,Nat.one_mul]
  have counted:=congrArg (fun n : Nat=>mkRat (n : Int) z)
    (election_M_source_ENTIRE_original_E_M_GRAPH_PLUS_TWO_SC_TWO_SD_SCSD_EQUALS_TRUE_nonbare_E_GRAPH vertices labels)
  simp only [Int.natCast_add,Int.natCast_mul,show ((2 : Nat) : Int)=(2 : Int) from rfl] at counted
  rw [mk_rat_common_den_add _ _ _ positive,mk_rat_common_den_add _ _ _ positive,
    mk_rat_common_den_add _ _ _ positive,twice,twice] at counted
  change _=_ at counted
  grind

/-- The actual literal PMRE sparse expression counts ENTIRE original
M E graphs on EVERY physical stock and permutation at EVERY containing
cutoff, with all independent support factors and FULL centralizer. -/
theorem election_M_source_ENTIRE_ALL_original_PHYSICAL_E_M_GRAPH_counts_IS_literal_PMRE_getter
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (bound : Nat)
    (within : vertices.elements.length≤bound) :
    mkRat ((electionMOriginalFixedEGraphListing vertices labels false).elements.length : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels))=
      electionRationalCycleGet (electionMOriginalPMREScalarSourceIndex bound)
        (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels)) := by
  let sc:=electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator .c)
  let sd:=electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator .d)
  let mc:=electionOriginalMCScalarSourceIndex bound
  let md:=electionOriginalMDScalarSourceIndex bound
  let profile:=actualPermutationNumericProfile vertices labels
  let key:=unrestrictedCycleProfileWord profile
  have inRange : numericCycleProfileWeight profile≤bound:=by rw [actual_permutation_numeric_profile_weight];exact within
  have keyFits : key.sum≤bound:=by rw [unrestricted_profile_word_weight];exact inRange
  have sGet (residual : ElectionOriginalElevenResidual) (p : NumericCycleProfile) (small : numericCycleProfileWeight p≤bound) :
      electionRationalCycleGet (electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator residual))
        (unrestrictedCycleProfileWord p)=mkRat (electionOriginalNumericSResidualSourceEvaluator residual p : Int) (numericCycleCentralizerFactor p) := by
    rw [election_rmt_sparse_ENTIRE_native_component_ALL_profile_getter bound _
      (election_S_residual_source_ENTIRE_ALL_genuine_UNFUELLED_getters_PROFILE_inventory_invariant residual),ite_eq_left small]
  have scGet : electionRationalCycleGet sc key=mkRat ((electionOriginalFixedSeriesResidualGraphListing vertices labels .c).elements.length : Int)
      (numericCycleCentralizerFactor profile):=
    (sGet .c profile inRange).trans (congrArg (fun n : Nat=>mkRat (n : Int) (numericCycleCentralizerFactor profile))
      (election_S_residual_source_ENTIRE_ALL_original_PHYSICAL_fixed_S_GRAPH_counts_IS_genuine_UNFUELLED_SOURCE vertices labels .c).symm)
  have sdGet : electionRationalCycleGet sd key=mkRat ((electionOriginalFixedSeriesResidualGraphListing vertices labels .d).elements.length : Int)
      (numericCycleCentralizerFactor profile):=
    (sGet .d profile inRange).trans (congrArg (fun n : Nat=>mkRat (n : Int) (numericCycleCentralizerFactor profile))
      (election_S_residual_source_ENTIRE_ALL_original_PHYSICAL_fixed_S_GRAPH_counts_IS_genuine_UNFUELLED_SOURCE vertices labels .d).symm)
  have support:=election_head_product_ENTIRE_actual_SOURCE_MUL_IS_complete_WHOLE_support_coefficient bound
    (electionOriginalNumericSResidualSourceEvaluator .c) (electionOriginalNumericSResidualSourceEvaluator .d) sc sd
    (election_rmt_sparse_ENTIRE_native_component_ordered bound _) (election_rmt_sparse_ENTIRE_native_component_ordered bound _)
    (election_rmt_sparse_ENTIRE_native_component_unique bound _) (election_rmt_sparse_ENTIRE_native_component_unique bound _)
    (sGet .c) (sGet .d) profile inRange
  have supportGet:=support.trans (congrArg (fun n : Nat=>mkRat (n : Int) (numericCycleCentralizerFactor profile))
    (election_M_source_ENTIRE_actual_SC_SD_physical_support_convolution_IS_genuine_numeric_WHOLE_convolution vertices labels).symm)
  have source:=election_P_D_ENTIRE_literal_THREE_scaled_SOURCE_getter bound (electionRationalCycleMul bound mc md) mc md 4 (-2) (-2)
    (election_rational_cycle_ENTIRE_mul_unique bound _ _) (election_rational_cycle_ENTIRE_literal_exp0_unique bound _)
    (election_P_A_scalar_ENTIRE_literal_MD_source_UNIQUE bound) key keyFits
  change electionRationalCycleGet (electionOriginalTruePEScalarSourceIndex bound) key=_ at source
  rw [election_P_E_scalar_ENTIRE_original_PHYSICAL_NONBARE_E_GRAPH_count_IS_literal_SOURCE vertices labels bound within] at source
  have actual : electionMSourceLiteralPMRE (electionRMTRingBodySourceTableOps bound)
      (fun residual=>if residual=.c then sc else sd) mc md=electionMOriginalPMREScalarSourceIndex bound := by
    dsimp only [electionMSourceLiteralPMRE,electionMOriginalPMREScalarSourceIndex]
    simp only [ite_true,ite_eq_right (show ElectionOriginalElevenResidual.d≠.c by intro same;cases same)]
    rfl
  have law:=election_M_source_ENTIRE_literal_PMRE_weighted_ALL_WORD_observation bound mc md sc sd
    (election_rational_cycle_ENTIRE_exp0_state_bounded bound _ bound) (election_rational_cycle_ENTIRE_exp0_state_bounded bound _ bound)
    (election_rational_cycle_ENTIRE_clean_bounded bound _) (election_rational_cycle_ENTIRE_clean_bounded bound _)
    (election_rational_cycle_ENTIRE_exp0_ordered bound _ bound) (election_P_A_scalar_ENTIRE_literal_MD_source_ORDERED bound)
    (fun word=>if word=key then 1 else 0)
  have meUnique : electionRationalCycleUnique (electionMOriginalPMREScalarSourceIndex bound):=
    election_rational_cycle_ENTIRE_add_unique bound _
  have mcUnique : electionRationalCycleUnique mc:=election_rational_cycle_ENTIRE_literal_exp0_unique bound _
  have mdUnique : electionRationalCycleUnique md:=election_P_A_scalar_ENTIRE_literal_MD_source_UNIQUE bound
  rw [actual,election_rational_cycle_ENTIRE_observation_actual_get _ meUnique,
    election_rational_cycle_ENTIRE_observation_actual_get _ (election_rational_cycle_ENTIRE_mul_unique bound _ _),
    election_rational_cycle_ENTIRE_observation_actual_get mc mcUnique,
    election_rational_cycle_ENTIRE_observation_actual_get md mdUnique,
    election_rational_cycle_ENTIRE_observation_actual_get sc (election_rmt_sparse_ENTIRE_native_component_unique bound _),
    election_rational_cycle_ENTIRE_observation_actual_get sd (election_rmt_sparse_ENTIRE_native_component_unique bound _),
    election_rational_cycle_ENTIRE_observation_actual_get _ (election_rational_cycle_ENTIRE_mul_unique bound _ _),scGet,sdGet,supportGet] at law
  have counted:=election_M_source_ENTIRE_original_E_M_GRAPH_normalized_count_IS_TRUE_PE_MINUS_TWO_SC_TWO_SD_SCSD vertices labels
  change _=_ at source counted
  grind

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_M_source_ENTIRE_literal_PMRE_scalar_dictionary_UNIQUE_ORDERED_BOUNDED (bound : Nat) :
    electionRationalCycleUnique (electionMOriginalPMREScalarSourceIndex bound) ∧
      ElectionRationalCycleOrdered (electionMOriginalPMREScalarSourceIndex bound) ∧
      ElectionRationalCycleBounded bound (electionMOriginalPMREScalarSourceIndex bound) := by
  have ge2 (a b : ElectionRationalCycleTable) (aOrder : ElectionRationalCycleOrdered a) (bOrder : ElectionRationalCycleOrdered b) :
      ElectionRationalCycleOrdered (electionRationalCycleAdd bound [a,electionRationalCycleScale bound electionRationalCycleOne (-1),
        electionRationalCycleScale bound b (-1)]) := by
    apply election_rational_cycle_ENTIRE_add_ordered
    intro table member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl
    · exact aOrder
    · exact election_rational_cycle_ENTIRE_scale_ordered bound _ election_rational_cycle_ENTIRE_one_ordered _
    · exact election_rational_cycle_ENTIRE_scale_ordered bound _ bOrder _
  refine ⟨election_rational_cycle_ENTIRE_add_unique bound _,?_,election_rational_cycle_ENTIRE_clean_bounded bound _⟩
  apply election_rational_cycle_ENTIRE_add_ordered
  intro table member
  change table∈[_,_,_,_] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl
  · exact election_rational_cycle_ENTIRE_scale_ordered bound _ (election_rational_cycle_ENTIRE_mul_ordered bound _ _) _
  · exact election_rational_cycle_ENTIRE_scale_ordered bound _ (election_rational_cycle_ENTIRE_mul_ordered bound _ _) _
  · exact election_rational_cycle_ENTIRE_scale_ordered bound _ (ge2 _ _ (election_rational_cycle_ENTIRE_exp0_ordered bound _ bound)
      (election_rmt_sparse_ENTIRE_native_component_ordered bound _)) _
  · exact election_rational_cycle_ENTIRE_scale_ordered bound _ (ge2 _ _ (election_P_A_scalar_ENTIRE_literal_MD_source_ORDERED bound)
      (election_rmt_sparse_ENTIRE_native_component_ordered bound _)) _

theorem election_M_source_ENTIRE_actual_literal_PMRE_subexpression_preserves_ALL_dual_source_models
    {L R : Type} {left : ElectionAVNetworkDualOps L} {right : ElectionAVNetworkDualOps R} {related : L→R→Prop}
    (ops : ElectionAVNetworkDualOpsModels left right related)
    (s : ElectionOriginalElevenResidual→L) (t : ElectionOriginalElevenResidual→R) (mc md : L) (nc nd : R)
    (series : ∀ residual,related (s residual) (t residual)) (cModel : related mc nc) (dModel : related md nd) :
    related (electionMSourceLiteralPMRE left s mc md) (electionMSourceLiteralPMRE right t nc nd) := by
  have cross:=ops.mul _ _ _ _ (ops.add _ _ _ _ cModel (.cons (ops.scale _ _ ops.one (-1)) .nil))
    (ops.add _ _ _ _ dModel (.cons (ops.scale _ _ ops.one (-1)) .nil))
  have ge2c:=ops.add _ _ _ _ cModel (.cons (ops.scale _ _ ops.one (-1)) (.cons (ops.scale _ _ (series .c) (-1)) .nil))
  have ge2d:=ops.add _ _ _ _ dModel (.cons (ops.scale _ _ ops.one (-1)) (.cons (ops.scale _ _ (series .d) (-1)) .nil))
  exact ops.add _ _ _ _ (ops.scale _ _ cross 4)
    (.cons (ops.scale _ _ (ops.mul _ _ _ _ (series .c) (series .d)) (-1))
      (.cons (ops.scale _ _ ge2c 2) (.cons (ops.scale _ _ ge2d 2) .nil)))

noncomputable def electionMSourceGenuinePMREBodyDual (bound : Nat) : ElectionAVSourceCycleDual :=
  electionMSourceLiteralPMRE (electionAVNetworkCycleDualOps bound) (electionRMOriginalSeriesBodyDual bound)
    (electionMSourceGenuineMCBodyDual bound) (electionMSourceGenuineMDBodyDual bound)

theorem election_M_source_ENTIRE_actual_literal_PMRE_dual_BOTH_columns_HAVE_complete_fixed_HOLE_source_semantics
    (bound : Nat) : ElectionRMTRingFixedPrivateHoleDualModels bound (electionMSourceGenuinePMREBodyDual bound)
      (electionMOriginalPMREScalarSourceIndex (bound+1)) :=
  election_M_source_ENTIRE_actual_literal_PMRE_subexpression_preserves_ALL_dual_source_models
    (election_ring_pointed_ENTIRE_ALL_actual_DUAL_operations_preserve_FULL_original_fixed_HOLE_source bound)
    (electionRMOriginalSeriesBodyDual bound) (fun residual=>electionRMOriginalBareSSource residual (bound+1))
    (electionMSourceGenuineMCBodyDual bound) (electionMSourceGenuineMDBodyDual bound)
    (electionOriginalMCScalarSourceIndex (bound+1)) (electionOriginalMDScalarSourceIndex (bound+1))
    (election_RM_fixed_HOLE_ENTIRE_ALL_original_S_inputs_BOTH_original_SOURCE_columns_model bound)
    (election_M_source_ENTIRE_genuine_MC_BOTH_columns_HAVE_full_original_fixed_HOLE_semantics bound)
    (election_M_source_ENTIRE_genuine_MD_BOTH_columns_HAVE_full_original_fixed_HOLE_semantics bound)

theorem election_M_source_ENTIRE_literal_PMRE_dual_BOTH_output_dictionaries_UNIQUE_BOUNDED
    (bound : Nat) (s : ElectionOriginalElevenResidual→ElectionAVSourceCycleDual) (mc md : ElectionAVSourceCycleDual) :
    electionRationalCycleUnique (electionMSourceLiteralPMRE (electionAVNetworkCycleDualOps bound) s mc md).fst ∧
      ElectionRationalCycleBounded bound (electionMSourceLiteralPMRE (electionAVNetworkCycleDualOps bound) s mc md).fst ∧
      electionRationalCycleUnique (electionMSourceLiteralPMRE (electionAVNetworkCycleDualOps bound) s mc md).snd ∧
      ElectionRationalCycleBounded bound (electionMSourceLiteralPMRE (electionAVNetworkCycleDualOps bound) s mc md).snd := by
  dsimp only [electionMSourceLiteralPMRE,electionAVNetworkCycleDualOps,electionAVSourceCycleDualAdd,
    electionAVSourceCycleDualScale,electionAVSourceCycleDualMul,List.map_cons,List.map_nil]
  exact ⟨election_rational_cycle_ENTIRE_add_unique bound _,election_rational_cycle_ENTIRE_clean_bounded bound _,
    election_rational_cycle_ENTIRE_add_unique bound _,election_rational_cycle_ENTIRE_clean_bounded bound _⟩

theorem election_M_source_ENTIRE_actual_literal_PMRE_dual_BOTH_output_dictionaries_UNIQUE_BOUNDED (bound : Nat) :
    electionRationalCycleUnique (electionMSourceGenuinePMREBodyDual bound).fst ∧
      ElectionRationalCycleBounded bound (electionMSourceGenuinePMREBodyDual bound).fst ∧
      electionRationalCycleUnique (electionMSourceGenuinePMREBodyDual bound).snd ∧
      ElectionRationalCycleBounded bound (electionMSourceGenuinePMREBodyDual bound).snd :=
  election_M_source_ENTIRE_literal_PMRE_dual_BOTH_output_dictionaries_UNIQUE_BOUNDED bound _ _ _

/-- The protected literal graded dual, at EVERY original physical
population, returns the exact fixed-unit extension of ordinary PMRE. -/
theorem election_M_source_ENTIRE_actual_literal_PMRE_protected_getter_IS_complete_UNIT_extension
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (bound : Nat)
    (within : vertices.elements.length≤bound) :
    electionRationalCycleGet (electionMSourceGenuinePMREBodyDual bound).snd
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels))=
      (((actualPermutationNumericProfile vertices labels).multiplicity 1+1 : Nat) : Rat)*
        electionRationalCycleGet (electionMOriginalPMREScalarSourceIndex (bound+1))
          (unrestrictedCycleProfileWord (actualPermutationNumericProfile (optionListing vertices) (protectedOptionLabels labels))) := by
  let high:=electionMOriginalPMREScalarSourceIndex (bound+1)
  let key:=unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels)
  have lowUnique:=(election_M_source_ENTIRE_actual_literal_PMRE_dual_BOTH_output_dictionaries_UNIQUE_BOUNDED bound).2.2.1
  have highUnique : electionRationalCycleUnique high:=(election_M_source_ENTIRE_literal_PMRE_scalar_dictionary_UNIQUE_ORDERED_BOUNDED (bound+1)).1
  have highOrdered : ElectionRationalCycleOrdered high:=(election_M_source_ENTIRE_literal_PMRE_scalar_dictionary_UNIQUE_ORDERED_BOUNDED (bound+1)).2.1
  have law:=(election_M_source_ENTIRE_actual_literal_PMRE_dual_BOTH_columns_HAVE_complete_fixed_HOLE_source_semantics bound).2
    (fun word=>if word=key then 1 else 0)
  have same:=(election_ring_pointed_ENTIRE_complete_fixed_private_HOLE_dictionary_has_exact_original_observation bound high
    (fun word=>if word=key then 1 else 0)).symm
  rw [election_rational_cycle_ENTIRE_observation_actual_get _ lowUnique] at law
  have derivativeUnique : electionRationalCycleUnique (electionRMTRingFixedPrivateHoleSource bound high):=
    election_rational_cycle_ENTIRE_add_unique bound _
  rw [election_rational_cycle_ENTIRE_observation_actual_get _ derivativeUnique] at same
  have coefficient:=election_ring_pointed_ENTIRE_complete_private_HOLE_SOURCE_getter_IS_original_fixed_UNIT_coefficient
    bound high highUnique highOrdered key (ggf_profile_word_ordered _) (by
      rw [unrestricted_profile_word_weight,actual_permutation_numeric_profile_weight]
      exact within)
  have result:=law.trans (same.trans coefficient)
  change _=((key.count 1+1 : Nat) : Rat)*electionRationalCycleGet high (sortedMassList (1::key)) at result
  rw [←election_ring_pointed_ENTIRE_actual_fixed_private_none_WORD_IS_exact_sorted_unit_extension,
    unrestricted_profile_word_multiplicity] at result
  exact result

/-- ENTIRE protected original M E-sector graph count over the actual
Option private stock, with the ORDINARY centralizer. The real literal
graded dual supplies the source; its count is derived from the complete
ordinary theorem and the actual fixed-none centralizer identity. -/
theorem election_M_source_ENTIRE_ALL_original_PHYSICAL_protected_E_M_GRAPH_counts_IS_literal_PMRE_dual_getter
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (bound : Nat)
    (within : vertices.elements.length≤bound) :
    mkRat ((electionMOriginalFixedEGraphListing (optionListing vertices) (protectedOptionLabels labels) false).elements.length : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels))=
      electionRationalCycleGet (electionMSourceGenuinePMREBodyDual bound).snd
        (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels)) := by
  rw [election_M_source_ENTIRE_actual_literal_PMRE_protected_getter_IS_complete_UNIT_extension vertices labels bound within]
  have size : (optionListing vertices).elements.length≤bound+1:=by
    rw [election_ring_pointed_ENTIRE_actual_OPTION_population_size_IS_original_plus_ONE]
    omega
  rw [←election_M_source_ENTIRE_ALL_original_PHYSICAL_E_M_GRAPH_counts_IS_literal_PMRE_getter
    (optionListing vertices) (protectedOptionLabels labels) (bound+1) size]
  exact election_ring_pointed_ENTIRE_actual_fixed_private_none_normalized_GRAPH_count_cancels_FULL_unit_factor vertices labels _


/-- The ordinary literal dual projection preserves the complete
original M E-sector graph coefficient up to the requested cutoff. -/
theorem election_M_source_ENTIRE_ALL_original_PHYSICAL_ordinary_E_M_GRAPH_counts_IS_literal_PMRE_dual_getter
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (bound : Nat)
    (within : vertices.elements.length≤bound) :
    mkRat ((electionMOriginalFixedEGraphListing vertices labels false).elements.length : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels))=
      electionRationalCycleGet (electionMSourceGenuinePMREBodyDual bound).fst
        (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels)) := by
  let key:=unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels)
  have keyFits : key.sum≤bound:=by
    rw [unrestricted_profile_word_weight,actual_permutation_numeric_profile_weight]
    exact within
  have lowUnique:=(election_M_source_ENTIRE_actual_literal_PMRE_dual_BOTH_output_dictionaries_UNIQUE_BOUNDED bound).1
  have highUnique : electionRationalCycleUnique (electionMOriginalPMREScalarSourceIndex (bound+1)):=
    (election_M_source_ENTIRE_literal_PMRE_scalar_dictionary_UNIQUE_ORDERED_BOUNDED (bound+1)).1
  have law:=(election_M_source_ENTIRE_actual_literal_PMRE_dual_BOTH_columns_HAVE_complete_fixed_HOLE_source_semantics bound).1
    (fun word=>if word=key then 1 else 0)
  have mask : (fun word : List Nat=>if word.sum≤bound then (if word=key then (1 : Rat) else 0) else 0)=
      (fun word=>if word=key then (1 : Rat) else 0) := by
    funext word
    by_cases same : word=key
    · subst word
      simp only [keyFits,ite_true]
    · simp only [same,ite_false,ite_self]
  rw [mask,election_rational_cycle_ENTIRE_observation_actual_get _ lowUnique,
    election_rational_cycle_ENTIRE_observation_actual_get _ highUnique] at law
  exact (election_M_source_ENTIRE_ALL_original_PHYSICAL_E_M_GRAPH_counts_IS_literal_PMRE_getter
    vertices labels (bound+1) (by omega)).trans law.symm

noncomputable def electionMSourceGenuinePMREBodyColumn (pointed : Bool) (bound : Nat) : ElectionRationalCycleTable :=
  if pointed then (electionMSourceGenuinePMREBodyDual bound).snd else (electionMSourceGenuinePMREBodyDual bound).fst

noncomputable def electionMOriginalPMREWholeBodyGraphCount (pointed : Bool) {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) : Nat :=
  if pointed then (electionMOriginalFixedEGraphListing (optionListing vertices) (protectedOptionLabels labels) false).elements.length
  else (electionMOriginalFixedEGraphListing vertices labels false).elements.length

attribute [local irreducible] electionMSourceGenuinePMREBodyDual electionMOriginalFixedEGraphListing electionRationalCycleGet

/-- BOTH actual literal PMRE columns count ENTIRE original physical
M E graphs, with the actual protected none and ORDINARY centralizer,
for EVERY cutoff including ZERO and exact overflow defaults. -/
theorem election_M_source_ENTIRE_actual_literal_PMRE_BOTH_columns_COUNT_original_WHOLE_PHYSICAL_GRAPH_stocks_EVERY_N
    (pointed : Bool) {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (bound : Nat) :
    electionRationalCycleGet (electionMSourceGenuinePMREBodyColumn pointed bound)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels))=
      if vertices.elements.length≤bound then mkRat (electionMOriginalPMREWholeBodyGraphCount pointed vertices labels : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels)) else 0 := by
  have properties:=election_M_source_ENTIRE_actual_literal_PMRE_dual_BOTH_output_dictionaries_UNIQUE_BOUNDED bound
  have above (outside : ¬vertices.elements.length≤bound) :
      bound<(unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels)).sum:=by
    rw [unrestricted_profile_word_weight,actual_permutation_numeric_profile_weight]
    omega
  cases pointed
  · dsimp only [electionMSourceGenuinePMREBodyColumn,electionMOriginalPMREWholeBodyGraphCount,ite_false]
    by_cases within : vertices.elements.length≤bound
    · exact (election_M_source_ENTIRE_ALL_original_PHYSICAL_ordinary_E_M_GRAPH_counts_IS_literal_PMRE_dual_getter
        vertices labels bound within).symm.trans (ite_eq_left within).symm
    · exact (election_BC_mirror_ENTIRE_BOUNDED_source_GETTER_above_cutoff_ZERO bound _ properties.1 properties.2.1 _
        (above within)).trans (ite_eq_right within).symm
  · dsimp only [electionMSourceGenuinePMREBodyColumn,electionMOriginalPMREWholeBodyGraphCount,ite_true]
    by_cases within : vertices.elements.length≤bound
    · exact (election_M_source_ENTIRE_ALL_original_PHYSICAL_protected_E_M_GRAPH_counts_IS_literal_PMRE_dual_getter
        vertices labels bound within).symm.trans (ite_eq_left within).symm
    · exact (election_BC_mirror_ENTIRE_BOUNDED_source_GETTER_above_cutoff_ZERO bound _ properties.2.2.1 properties.2.2.2 _
        (above within)).trans (ite_eq_right within).symm

/-- One final native extraction of the COMPLETE coefficient returns
BOTH entire original ordinary/protected M E graph counts at EVERY N. -/
theorem election_M_source_ENTIRE_actual_literal_PMRE_BOTH_columns_native_INTEGER_IS_original_WHOLE_GRAPH_count_EVERY_N
    (pointed : Bool) {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (bound : Nat) :
    (electionRationalCycleGet (electionMSourceGenuinePMREBodyColumn pointed bound)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels))*
      (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels) : Rat)).floor.toNat=
      if vertices.elements.length≤bound then electionMOriginalPMREWholeBodyGraphCount pointed vertices labels else 0 := by
  rw [election_M_source_ENTIRE_actual_literal_PMRE_BOTH_columns_COUNT_original_WHOLE_PHYSICAL_GRAPH_stocks_EVERY_N]
  by_cases within : vertices.elements.length≤bound
  · simp only [ite_eq_left within]
    rw [election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),
      Rat.floor_intCast,Int.toNat_natCast]
  · simp only [ite_eq_right within,Rat.zero_mul]
    rfl


end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
attribute [local irreducible] electionRMOriginalSeriesBodyDual electionMSourceGenuineMCBodyDual electionMSourceGenuineMDBodyDual
  electionRMTOriginalMarkedMFixedGraphListing electionMOriginalFixedAGraphListing electionMOriginalFixedBGraphListing electionMOriginalFixedEGraphListing

/-- The COMPLETE supplied PGOOD on genuine original series and actual
MC/MD duals. Its three terms are the counted original A/B/E sectors. -/
noncomputable def electionMSourceGenuinePGoodBodyDual (bound : Nat) : ElectionAVSourceCycleDual :=
  electionAVBlockLiteralPGood (electionAVNetworkCycleDualOps bound) (electionRMOriginalSeriesBodyDual bound)
    (electionMSourceGenuineMCBodyDual bound) (electionMSourceGenuineMDBodyDual bound)

noncomputable def electionMSourceGenuinePGoodBodyColumn (pointed : Bool) (bound : Nat) : ElectionRationalCycleTable :=
  electionAVSourceDualColumn pointed (electionMSourceGenuinePGoodBodyDual bound)

noncomputable def electionMOriginalPGoodWholeBodyGraphCount (pointed : Bool) {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) : Nat :=
  if pointed then (electionRMTOriginalMarkedMFixedGraphListing (optionListing vertices) (protectedOptionLabels labels) false).elements.length
  else (electionRMTOriginalMarkedMFixedGraphListing vertices labels false).elements.length

theorem election_M_source_ENTIRE_actual_complete_PGOOD_BOTH_columns_ARE_literal_A_B_E_SOURCE_ADD
    (pointed : Bool) (bound : Nat) :
    electionMSourceGenuinePGoodBodyColumn pointed bound=electionRationalCycleAdd bound
      [electionMSourceGenuinePMRABodyColumn pointed bound,electionMSourceGenuinePMRBBodyColumn pointed bound,
        electionMSourceGenuinePMREBodyColumn pointed bound] := by
  cases pointed <;> rfl

theorem election_M_source_ENTIRE_original_WHOLE_M_BODY_count_IS_A_PLUS_B_PLUS_E
    (pointed : Bool) {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    electionMOriginalPGoodWholeBodyGraphCount pointed vertices labels=
      electionMOriginalPMRAWholeBodyGraphCount pointed vertices labels+
      electionMOriginalPMRBWholeBodyGraphCount pointed vertices labels+
      electionMOriginalPMREWholeBodyGraphCount pointed vertices labels := by
  cases pointed
  · exact election_M_source_ENTIRE_original_full_M_GRAPH_count_EQUALS_actual_A_B_E_graph_stocks_BOTH_pole_modes vertices labels false
  · exact election_M_source_ENTIRE_original_full_M_GRAPH_count_EQUALS_actual_A_B_E_graph_stocks_BOTH_pole_modes
      (optionListing vertices) (protectedOptionLabels labels) false

attribute [local irreducible] electionMSourceGenuinePGoodBodyDual electionMSourceGenuinePMRABodyDual
  electionMSourceGenuinePMRBBodyDual electionMSourceGenuinePMREBodyDual electionRationalCycleGet

/-- BOTH COMPLETE literal PGOOD BODY columns count the ENTIRE original
M graph population, including every A/B/E sector, actual protected none,
all physical permutations and EVERY cutoff/overflow default. -/
theorem election_M_source_ENTIRE_actual_complete_literal_PGOOD_BOTH_columns_COUNT_original_WHOLE_M_BODY_GRAPH_stocks_EVERY_N
    (pointed : Bool) {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (bound : Nat) :
    electionRationalCycleGet (electionMSourceGenuinePGoodBodyColumn pointed bound)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels))=
      if vertices.elements.length≤bound then mkRat (electionMOriginalPGoodWholeBodyGraphCount pointed vertices labels : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels)) else 0 := by
  have aProperties:=election_M_source_ENTIRE_actual_literal_PMRA_dual_BOTH_output_dictionaries_UNIQUE_ORDERED_BOUNDED bound
  have aUnique : electionRationalCycleUnique (electionMSourceGenuinePMRABodyColumn pointed bound):=by
    cases pointed
    · exact aProperties.1
    · exact aProperties.2.2.2.1
  have bUnique:=(election_M_source_ENTIRE_actual_literal_PMRB_dual_BOTH_output_dictionaries_UNIQUE_ORDERED_BOUNDED pointed bound).1
  have eProperties:=election_M_source_ENTIRE_actual_literal_PMRE_dual_BOTH_output_dictionaries_UNIQUE_BOUNDED bound
  have eUnique : electionRationalCycleUnique (electionMSourceGenuinePMREBodyColumn pointed bound):=by
    cases pointed
    · exact eProperties.1
    · exact eProperties.2.2.1
  have unique : ∀ table,table∈[electionMSourceGenuinePMRABodyColumn pointed bound,electionMSourceGenuinePMRBBodyColumn pointed bound,
      electionMSourceGenuinePMREBodyColumn pointed bound]→electionRationalCycleUnique table := by
    intro table member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl
    · exact aUnique
    · exact bUnique
    · exact eUnique
  rw [election_M_source_ENTIRE_actual_complete_PGOOD_BOTH_columns_ARE_literal_A_B_E_SOURCE_ADD,
    election_rational_cycle_ENTIRE_add_get bound _ unique]
  by_cases within : vertices.elements.length≤bound
  · have fits : (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels)).sum≤bound:=by
      rw [unrestricted_profile_word_weight,actual_permutation_numeric_profile_weight];exact within
    rw [ite_eq_left fits]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
    rw [election_M_source_ENTIRE_actual_literal_PMRA_BOTH_columns_COUNT_original_WHOLE_PHYSICAL_GRAPH_stocks_EVERY_N,
      election_M_source_ENTIRE_actual_literal_PMRB_BOTH_columns_COUNT_original_WHOLE_PHYSICAL_GRAPH_stocks_EVERY_N,
      election_M_source_ENTIRE_actual_literal_PMRE_BOTH_columns_COUNT_original_WHOLE_PHYSICAL_GRAPH_stocks_EVERY_N]
    simp only [ite_eq_left within]
    have counted:=congrArg (fun n : Nat=>mkRat (n : Int) (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels)))
      (election_M_source_ENTIRE_original_WHOLE_M_BODY_count_IS_A_PLUS_B_PLUS_E pointed vertices labels)
    rw [Int.natCast_add,Int.natCast_add,mk_rat_common_den_add _ _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),
      mk_rat_common_den_add _ _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _))] at counted
    exact (Rat.add_assoc _ _ _).symm.trans counted.symm
  · have outside : ¬(unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels)).sum≤bound:=by
      rw [unrestricted_profile_word_weight,actual_permutation_numeric_profile_weight];exact within
    simp only [ite_eq_right outside,ite_eq_right within]

/-- One actual complete native integer extraction of PGOOD returns
BOTH entire original ordinary/protected M BODY graph counts at EVERY N. -/
theorem election_M_source_ENTIRE_actual_complete_literal_PGOOD_BOTH_columns_native_INTEGER_IS_original_WHOLE_M_BODY_GRAPH_count_EVERY_N
    (pointed : Bool) {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (bound : Nat) :
    (electionRationalCycleGet (electionMSourceGenuinePGoodBodyColumn pointed bound)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels))*
      (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels) : Rat)).floor.toNat=
      if vertices.elements.length≤bound then electionMOriginalPGoodWholeBodyGraphCount pointed vertices labels else 0 := by
  rw [election_M_source_ENTIRE_actual_complete_literal_PGOOD_BOTH_columns_COUNT_original_WHOLE_M_BODY_GRAPH_stocks_EVERY_N]
  by_cases within : vertices.elements.length≤bound
  · simp only [ite_eq_left within]
    rw [election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),
      Rat.floor_intCast,Int.toNat_natCast]
  · simp only [ite_eq_right within,Rat.zero_mul]
    rfl

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The complete flag-free exchanged assembly: actual physical
partition, genuine S children and the actual pole-exchanging section. -/
abbrev ElectionMSourceExchangedCDAssembly {U : Type} (labels : LabelIso U U) :=
  Sigma (fun partition : EquivariantSetPartition labels=>
    {payload : ElectionSPBranchSpineSection true partition // ∀ C : Quotient partition.val,
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (payload.val C).val))∈[10,12]})

noncomputable def electionMSourceExchangedCDAssemblyListing {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    FiniteListing (ElectionMSourceExchangedCDAssembly labels) :=
  sigmaListing (equivariantSetPartitionListing vertices labels) (fun partition=>
    subtypeListing (electionSPBranchSpineSectionListing vertices true partition) (fun payload=>∀ C : Quotient partition.val,
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (payload.val C).val))∈[10,12]))

noncomputable def electionMSourceExchangedCDChildTag {U : Type} {labels : LabelIso U U}
    (assembly : ElectionMSourceExchangedCDAssembly labels) (C : Quotient assembly.fst.val) : Nat :=
  electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (assembly.snd.val.val C).val))

/-- Each actual quotient step has the FULL original pole-swapped
child code. No separately fixed-child condition is imposed. -/
theorem election_M_exchanged_ENTIRE_actual_quotient_step_FULL_child_NATIVE_CODE
    {U : Type} {labels : LabelIso U U} (partition : EquivariantSetPartition labels)
    (payload : ElectionSPBranchSpineSection true partition) (C : Quotient partition.val) :
    electionSPSeriesSpineNative (payload.val ((equivariantPartitionBlockPermutation partition).forward C)).val=
      electionOriginalExecutablePoleSwap (electionSPSeriesSpineNative (payload.val C).val) := by
  have values:=congrArg (fun spine : ElectionSPBranchSpineFiber partition.val
    ((equivariantPartitionBlockPermutation partition).forward C)=>electionSPSeriesSpineNative spine.val) (payload.property C)
  exact values.symm.trans (election_sp_reverse_ENTIRE_ALL_raw_action_native true (payload.val C).val
    (equivariantPartitionFiberStep partition C))

theorem election_M_exchanged_ENTIRE_actual_CD_quotient_step_D_IFF_original_C
    {U : Type} (vertices : FiniteListing U) {labels : LabelIso U U}
    (assembly : ElectionMSourceExchangedCDAssembly labels) (C : Quotient assembly.fst.val) :
    electionMSourceExchangedCDChildTag assembly ((equivariantPartitionBlockPermutation assembly.fst).forward C)=12 ↔
      electionMSourceExchangedCDChildTag assembly C=10 := by
  have native:=election_M_exchanged_ENTIRE_actual_quotient_step_FULL_child_NATIVE_CODE assembly.fst assembly.snd.val C
  have swap:=election_C_assembly_ENTIRE_actual_branch_POLE_SWAP_native_D_IFF_original_C
    (partitionBlockListing vertices assembly.fst.val C) (assembly.snd.val.val C).val
  rw [election_sp_reverse_ENTIRE_ALL_raw_action_native,ite_eq_left rfl] at swap
  change electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
    (electionSPSeriesSpineNative (assembly.snd.val.val ((equivariantPartitionBlockPermutation assembly.fst).forward C)).val))=12 ↔ _
  rw [native]
  exact swap

/-- Any real private vertex forces BOTH actual C and D children and
TWO distinct actual classes, by the genuine exchanged step. -/
theorem election_M_exchanged_ENTIRE_nonempty_private_stock_DERIVES_BOTH_CD_and_TWO_actual_classes
    {U : Type} (vertices : FiniteListing U) {labels : LabelIso U U}
    (assembly : ElectionMSourceExchangedCDAssembly labels) (nonempty : Nonempty U) :
    (∃ C,electionMSourceExchangedCDChildTag assembly C=10) ∧
      (∃ D,electionMSourceExchangedCDChildTag assembly D=12) ∧
      2≤(quotientListing vertices assembly.fst.val).elements.length := by
  obtain ⟨v⟩:=nonempty
  let C:=Quotient.mk assembly.fst.val v
  let D:=(equivariantPartitionBlockPermutation assembly.fst).forward C
  have cTag : electionMSourceExchangedCDChildTag assembly C∈[10,12]:=assembly.snd.property C
  have dTag : electionMSourceExchangedCDChildTag assembly D∈[10,12]:=assembly.snd.property D
  have swapped:=election_M_exchanged_ENTIRE_actual_CD_quotient_step_D_IFF_original_C vertices assembly C
  change electionMSourceExchangedCDChildTag assembly D=12 ↔ electionMSourceExchangedCDChildTag assembly C=10 at swapped
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cTag dTag
  have both : (electionMSourceExchangedCDChildTag assembly C=10 ∧ electionMSourceExchangedCDChildTag assembly D=12) ∨
      (electionMSourceExchangedCDChildTag assembly C=12 ∧ electionMSourceExchangedCDChildTag assembly D=10) := by omega
  have distinct : C≠D:=by
    intro same
    have equal:=congrArg (electionMSourceExchangedCDChildTag assembly) same
    omega
  refine ⟨?_,?_,(election_rmt_virtual_ENTIRE_listing_TWO_distinct_IFF_count (quotientListing vertices assembly.fst.val)).mp ⟨C,D,distinct⟩⟩
  · exact both.elim (fun h=>⟨C,h.1⟩) (fun h=>⟨D,h.2⟩)
  · exact both.elim (fun h=>⟨D,h.2⟩) (fun h=>⟨C,h.1⟩)

abbrev ElectionMSourceExchangedEFlagChoice {U : Type} (vertices : FiniteListing U) {labels : LabelIso U U}
    (assembly : ElectionMSourceExchangedCDAssembly labels) :=
  {flag : Bool // 3≤(quotientListing vertices assembly.fst.val).elements.length+(if flag=true then 1 else 0)}

noncomputable def electionMSourceExchangedEFlagChoiceListing {U : Type} (vertices : FiniteListing U) {labels : LabelIso U U}
    (assembly : ElectionMSourceExchangedCDAssembly labels) : FiniteListing (ElectionMSourceExchangedEFlagChoice vertices assembly) :=
  subtypeListing boolListing (fun flag=>3≤(quotientListing vertices assembly.fst.val).elements.length+(if flag=true then 1 else 0))

/-- BOTH original independent E-source/flag-free exchanged-child and
single real-flag maps. The actual routes are DERIVED from the section. -/
noncomputable def electionMSourceIndependentExchangedEFlagLabels
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso {data : ElectionSPFixedFrameSectionData labels true // ElectionMSourceIndependentEFrame vertices data}
      (Sigma (ElectionMSourceExchangedEFlagChoice vertices (labels:=labels))) where
  forward data:=by
    let assembly : ElectionMSourceExchangedCDAssembly labels:=⟨data.val.fst.partition,⟨data.val.snd,data.property.1⟩⟩
    have same : data.val.fst.backward=data.val.fst.forward:=data.val.fst.forward_fixed
    refine ⟨assembly,⟨data.val.fst.forward,?_⟩⟩
    have ports:=data.property.2.2
    change 3≤(quotientListing vertices data.val.fst.partition.val).elements.length+
      (if data.val.fst.forward=true ∨ data.val.fst.backward=true then 1 else 0) at ports
    rw [same] at ports
    simpa only [or_self] using ports
  backward pair:=by
    let frame : ElectionSPFixedProfileFrame labels true:={
      partition:=pair.fst.fst
      forward:=pair.snd.val
      backward:=pair.snd.val
      forward_fixed:=rfl
      backward_fixed:=rfl
    }
    have count : 0<(quotientListing vertices pair.fst.fst.val).elements.length:=by
      have bound:=pair.snd.property
      split at bound <;> omega
    have both:=election_M_exchanged_ENTIRE_nonempty_private_stock_DERIVES_BOTH_CD_and_TWO_actual_classes vertices pair.fst
      ((election_M_source_ENTIRE_actual_quotient_class_count_POSITIVE_IFF_private_vertex vertices pair.fst.fst.val).mp count)
    refine ⟨⟨frame,pair.fst.snd.val⟩,pair.fst.snd.property,⟨Or.inr both.2.1,Or.inr both.1⟩,?_⟩
    change 3≤(quotientListing vertices pair.fst.fst.val).elements.length+(if pair.snd.val=true ∨ pair.snd.val=true then 1 else 0)
    simpa only [or_self] using pair.snd.property
  left_inverse data:=by
    rcases data with ⟨⟨⟨partition,forward,backward,ff,bf⟩,payload⟩,property⟩
    change backward=forward at ff
    cases ff
    rfl
  right_inverse _:=rfl

/-- ENTIRE original exchanged E graphs have BOTH graph/allocation
inverses with independent actual C/D exchanged assemblies and flags. -/
noncomputable def electionMOriginalExchangedEGraphIndependentChildrenFlagsLabels
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso (ElectionMOriginalFixedEGraph labels true)
      (Sigma (ElectionMSourceExchangedEFlagChoice vertices (labels:=labels))) :=
  (electionMOriginalFixedEGraphIndependentSourceLabels vertices labels true).trans
    (electionMSourceIndependentExchangedEFlagLabels vertices labels)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Exact full exchanged flag count: two choices except at the
empty assembly (neither) and the actual two-child assembly (one). -/
theorem election_M_exchanged_ENTIRE_actual_CD_flag_count_PLUS_TWO_empty_PLUS_ONE_two_child_IS_TWO
    {U : Type} (vertices : FiniteListing U) {labels : LabelIso U U}
    (assembly : ElectionMSourceExchangedCDAssembly labels) :
    (electionMSourceExchangedEFlagChoiceListing vertices assembly).elements.length+
      2*(if (quotientListing vertices assembly.fst.val).elements.length=0 then 1 else 0)+
      (if (quotientListing vertices assembly.fst.val).elements.length=2 then 1 else 0)=2 := by
  let count:=(quotientListing vertices assembly.fst.val).elements.length
  change (subtypeListing boolListing (fun flag=>3≤count+(if flag=true then 1 else 0))).elements.length+
    2*(if count=0 then 1 else 0)+(if count=2 then 1 else 0)=2
  rw [subtypeListing_length]
  by_cases empty : count=0
  · simp [empty,boolListing]
  · have positive : 0<(quotientListing vertices assembly.fst.val).elements.length:=by change 0<count;omega
    have two:=(election_M_exchanged_ENTIRE_nonempty_private_stock_DERIVES_BOTH_CD_and_TWO_actual_classes vertices assembly
      ((election_M_source_ENTIRE_actual_quotient_class_count_POSITIVE_IFF_private_vertex vertices assembly.fst.val).mp positive)).2.2
    change 2≤count at two
    by_cases exactTwo : count=2
    · simp [exactTwo,boolListing]
    · have three : 3≤count:=by omega
      have plus : 3≤count+1:=by omega
      simp [boolListing,empty,exactTwo,three,plus]

noncomputable def electionMSourceExchangedEmptyCDAssemblyListing {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :=
  subtypeListing (electionMSourceExchangedCDAssemblyListing vertices labels)
    (fun assembly=>(quotientListing vertices assembly.fst.val).elements.length=0)

noncomputable def electionMSourceExchangedTwoCDAssemblyListing {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :=
  subtypeListing (electionMSourceExchangedCDAssemblyListing vertices labels)
    (fun assembly=>(quotientListing vertices assembly.fst.val).elements.length=2)

/-- ALL original exchanged E graphs and independent actual C/D
assemblies satisfy the complete population equation; the only removed
stocks are exactly empty and two-child assemblies. -/
theorem election_M_exchanged_ENTIRE_original_E_GRAPH_PLUS_TWO_empty_PLUS_ONE_two_child_IS_TWO_complete_CD_assemblies_ALL_LISTINGS
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U)
    (graphs : FiniteListing (ElectionMOriginalFixedEGraph labels true))
    (assemblies : FiniteListing (ElectionMSourceExchangedCDAssembly labels)) :
    graphs.elements.length+
      2*(subtypeListing assemblies (fun assembly=>(quotientListing vertices assembly.fst.val).elements.length=0)).elements.length+
      (subtypeListing assemblies (fun assembly=>(quotientListing vertices assembly.fst.val).elements.length=2)).elements.length=
      2*assemblies.elements.length := by
  let flags:=fun assembly : ElectionMSourceExchangedCDAssembly labels=>electionMSourceExchangedEFlagChoiceListing vertices assembly
  let iso:=electionMOriginalExchangedEGraphIndependentChildrenFlagsLabels vertices labels
  have counted:=bijection_listing_length graphs (sigmaListing assemblies flags) iso.forward iso.backward iso.left_inverse iso.right_inverse
  have total : (sigmaListing assemblies flags).elements.length=(assemblies.elements.map (fun assembly=>(flags assembly).elements.length)).sum:=
    listSigma_length assemblies.elements (fun assembly=>(flags assembly).elements)
  let A:=ElectionMSourceExchangedCDAssembly labels
  have selectionCons (x : A) (xs : List A) (test : A→Prop) :
      selectionSize (x::xs) test=(if test x then 1 else 0)+selectionSize xs test := by
    by_cases h : test x <;> simp [selectionSize,h,Nat.add_comm]
  have algebra (xs : List (ElectionMSourceExchangedCDAssembly labels)) :
      (xs.map (fun assembly=>(flags assembly).elements.length)).sum+
        2*selectionSize xs (fun assembly=>(quotientListing vertices assembly.fst.val).elements.length=0)+
        selectionSize xs (fun assembly=>(quotientListing vertices assembly.fst.val).elements.length=2)=2*xs.length := by
    induction xs with
    | nil=>rfl
    | cons assembly xs ih=>
      have point:=election_M_exchanged_ENTIRE_actual_CD_flag_count_PLUS_TWO_empty_PLUS_ONE_two_child_IS_TWO vertices assembly
      change (flags assembly).elements.length+
        2*(if (quotientListing vertices assembly.fst.val).elements.length=0 then 1 else 0)+
        (if (quotientListing vertices assembly.fst.val).elements.length=2 then 1 else 0)=2 at point
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      rw [selectionCons,selectionCons]
      by_cases empty : (quotientListing vertices assembly.fst.val).elements.length=0 <;>
        by_cases two : (quotientListing vertices assembly.fst.val).elements.length=2 <;>
        simp only [empty,two,ite_true,ite_false] at point ⊢ <;> omega
  rw [counted,total,selection_size_listing,selection_size_listing]
  exact algebra assemblies.elements

theorem election_M_exchanged_ENTIRE_original_E_GRAPH_PLUS_TWO_empty_PLUS_ONE_two_child_IS_TWO_complete_CD_assemblies
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    (electionMOriginalFixedEGraphListing vertices labels true).elements.length+
      2*(electionMSourceExchangedEmptyCDAssemblyListing vertices labels).elements.length+
      (electionMSourceExchangedTwoCDAssemblyListing vertices labels).elements.length=
      2*(electionMSourceExchangedCDAssemblyListing vertices labels).elements.length :=
  election_M_exchanged_ENTIRE_original_E_GRAPH_PLUS_TWO_empty_PLUS_ONE_two_child_IS_TWO_complete_CD_assemblies_ALL_LISTINGS vertices labels
    (electionMOriginalFixedEGraphListing vertices labels true) (electionMSourceExchangedCDAssemblyListing vertices labels)

/-- The ENTIRE original exchanged M graph population, with no parent
alphabet hypothesis, has exactly the same independent correction census. -/
theorem election_M_exchanged_ENTIRE_original_WHOLE_M_GRAPH_PLUS_TWO_empty_PLUS_ONE_two_child_IS_TWO_complete_CD_assemblies
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    (electionRMTOriginalMarkedMFixedGraphListing vertices labels true).elements.length+
      2*(electionMSourceExchangedEmptyCDAssemblyListing vertices labels).elements.length+
      (electionMSourceExchangedTwoCDAssemblyListing vertices labels).elements.length=
      2*(electionMSourceExchangedCDAssemblyListing vertices labels).elements.length := by
  rw [election_M_source_ENTIRE_original_exchanged_full_M_GRAPH_count_EQUALS_actual_E_sector]
  exact election_M_exchanged_ENTIRE_original_E_GRAPH_PLUS_TWO_empty_PLUS_ONE_two_child_IS_TWO_complete_CD_assemblies vertices labels

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem election_M_exchanged_ENTIRE_empty_private_stock_HAS_unique_complete_CD_assembly
    {U : Type} {labels : LabelIso U U} (empty : ¬Nonempty U)
    (first second : ElectionMSourceExchangedCDAssembly labels) : first=second := by
  have setoidSame (a b : Setoid U) : a=b := by
    have relations : a.r=b.r:=by funext x y;exact False.elim (empty ⟨x⟩)
    cases a
    cases b
    cases relations
    rfl
  have partitionSame : first.fst=second.fst:=Subtype.ext (setoidSame _ _)
  rcases first with ⟨partition,a⟩
  rcases second with ⟨other,b⟩
  change partition=other at partitionSame
  cases partitionSame
  apply congrArg (fun payload=>Sigma.mk partition payload)
  apply Subtype.ext
  apply Subtype.ext
  funext C
  exact Quotient.inductionOn C (fun v=>False.elim (empty ⟨v⟩))

noncomputable def electionMSourceEmptyExchangedCDAssembly {U : Type} (labels : LabelIso U U) (empty : ¬Nonempty U) :
    ElectionMSourceExchangedCDAssembly labels := by
  let partition : EquivariantSetPartition labels:=⟨⟨fun _ _=>True,
    ⟨fun _=>True.intro,fun _=>True.intro,fun _ _=>True.intro⟩⟩,fun _ _=>Iff.rfl⟩
  have noClass (C : Quotient partition.val) : False:=Quotient.inductionOn C (fun v=>empty ⟨v⟩)
  let payload : ElectionSPBranchSpineSection true partition:=⟨(fun C=>False.elim (noClass C)),fun C=>False.elim (noClass C)⟩
  exact ⟨partition,⟨payload,fun C=>False.elim (noClass C)⟩⟩

theorem election_M_exchanged_ENTIRE_empty_CD_assembly_IFF_empty_actual_private_stock
    {U : Type} (vertices : FiniteListing U) {labels : LabelIso U U}
    (assembly : ElectionMSourceExchangedCDAssembly labels) :
    (quotientListing vertices assembly.fst.val).elements.length=0 ↔ ¬Nonempty U := by
  have positive:=election_M_source_ENTIRE_actual_quotient_class_count_POSITIVE_IFF_private_vertex vertices assembly.fst.val
  constructor
  · intro zero inhabited
    have nonzero:=positive.mpr inhabited
    omega
  · intro empty
    have noPositive : ¬0<(quotientListing vertices assembly.fst.val).elements.length:=fun h=>empty (positive.mp h)
    omega

/-- BOTH empty actual exchanged-assembly/literal unit maps retain
the same original private stock, which is DERIVED empty. -/
noncomputable def electionMSourceExchangedEmptyCDAssemblyUnitLabels
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso {assembly : ElectionMSourceExchangedCDAssembly labels // (quotientListing vertices assembly.fst.val).elements.length=0}
      {_u : Unit // ¬Nonempty U} where
  forward assembly:=⟨(),(election_M_exchanged_ENTIRE_empty_CD_assembly_IFF_empty_actual_private_stock vertices assembly.val).mp assembly.property⟩
  backward token:=by
    let assembly:=electionMSourceEmptyExchangedCDAssembly labels token.property
    exact ⟨assembly,(election_M_exchanged_ENTIRE_empty_CD_assembly_IFF_empty_actual_private_stock vertices assembly).mpr token.property⟩
  left_inverse assembly:=by
    apply Subtype.ext
    exact election_M_exchanged_ENTIRE_empty_private_stock_HAS_unique_complete_CD_assembly
      ((election_M_exchanged_ENTIRE_empty_CD_assembly_IFF_empty_actual_private_stock vertices assembly.val).mp assembly.property) _ _
  right_inverse token:=by apply Subtype.ext;cases token.val;rfl

theorem election_M_exchanged_ENTIRE_actual_EMPTY_CD_assembly_count_IS_original_BARE_UNIT
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    (electionMSourceExchangedEmptyCDAssemblyListing vertices labels).elements.length=electionOriginalBarePoleUnitCount vertices := by
  let iso:=electionMSourceExchangedEmptyCDAssemblyUnitLabels vertices labels
  have counted:=bijection_listing_length (electionMSourceExchangedEmptyCDAssemblyListing vertices labels)
    (subtypeListing unitListing (fun _ : Unit=>¬Nonempty U)) iso.forward iso.backward iso.left_inverse iso.right_inverse
  have nonempty : Nonempty U ↔ 0<vertices.elements.length:=by
    constructor
    · rintro ⟨v⟩;exact List.length_pos_of_mem (vertices.complete v)
    · intro positive
      cases word : vertices.elements with
      | nil=>simp only [word,List.length_nil] at positive;omega
      | cons v tail=>exact ⟨v⟩
  rw [counted,subtypeListing_length]
  by_cases inhabited : Nonempty U
  · have positive:=nonempty.mp inhabited
    have nonzero : vertices.elements.length≠0:=by omega
    simp [unitListing,inhabited,electionOriginalBarePoleUnitCount,nonzero]
  · have zero : vertices.elements.length=0:=by have neg : ¬0<vertices.elements.length:=fun positive=>inhabited (nonempty.mpr positive);omega
    simp [unitListing,inhabited,electionOriginalBarePoleUnitCount,zero]

/-- ENTIRE original exchanged M graphs satisfy the exact natural
population equation needed for barPM: TWO complete paired-CD assemblies, minus
TWO literal units and ONE actual two-child paired population. -/
theorem election_M_exchanged_ENTIRE_original_WHOLE_M_GRAPH_PLUS_TWO_original_UNIT_PLUS_ONE_two_child_IS_TWO_complete_CD_assemblies
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    (electionRMTOriginalMarkedMFixedGraphListing vertices labels true).elements.length+
      2*electionOriginalBarePoleUnitCount vertices+
      (electionMSourceExchangedTwoCDAssemblyListing vertices labels).elements.length=
      2*(electionMSourceExchangedCDAssemblyListing vertices labels).elements.length := by
  have counted:=election_M_exchanged_ENTIRE_original_WHOLE_M_GRAPH_PLUS_TWO_empty_PLUS_ONE_two_child_IS_TWO_complete_CD_assemblies vertices labels
  rw [election_M_exchanged_ENTIRE_actual_EMPTY_CD_assembly_count_IS_original_BARE_UNIT] at counted
  exact counted

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- No actual child class is fixed by the exchanged quotient step:
its complete original S tag changes C/D. -/
theorem election_M_exchanged_ENTIRE_actual_CD_quotient_step_HAS_NO_fixed_class
    {U : Type} (vertices : FiniteListing U) {labels : LabelIso U U}
    (assembly : ElectionMSourceExchangedCDAssembly labels) (C : Quotient assembly.fst.val) :
    (equivariantPartitionBlockPermutation assembly.fst).forward C≠C := by
  intro fixed
  have tag : electionMSourceExchangedCDChildTag assembly C∈[10,12]:=assembly.snd.property C
  have swapped:=election_M_exchanged_ENTIRE_actual_CD_quotient_step_D_IFF_original_C vertices assembly C
  rw [fixed] at swapped
  simp only [List.mem_cons,List.not_mem_nil,or_false] at tag
  omega

/-- A fixed real private vertex would fix its actual quotient class,
contradicting the independently proved original C/D exchange. -/
theorem election_M_exchanged_ENTIRE_actual_CD_assembly_HAS_NO_fixed_private_vertex
    {U : Type} (vertices : FiniteListing U) {labels : LabelIso U U}
    (assembly : ElectionMSourceExchangedCDAssembly labels) (v : U) : labels.forward v≠v := by
  intro fixed
  apply election_M_exchanged_ENTIRE_actual_CD_quotient_step_HAS_NO_fixed_class vertices assembly (Quotient.mk assembly.fst.val v)
  exact (equivariant_partition_block_forward assembly.fst v).trans (congrArg (Quotient.mk assembly.fst.val) fixed)

/-- Every original pole-exchanged M graph DERIVES E; the original
A/B cases are excluded by the actual full pole-swap code law. -/
theorem election_M_exchanged_ENTIRE_original_WHOLE_M_GRAPH_HAS_native_E
    {U : Type} (vertices : FiniteListing U) {labels : LabelIso U U}
    (graph : ElectionRMTOriginalMarkedMFixedGraph labels true) :
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionOriginalBlockFiniteCode graph.val.val (Sum.inl 0) (Sum.inl 1)))=14 := by
  have member:=election_M_source_ENTIRE_original_fixed_M_GRAPH_DERIVES_parent_native_A_B_E vertices graph
  have excludes:=election_parallel_flags_ENTIRE_original_ONE_WAY_A_B_NETWORKS_HAVE_NO_actual_POLE_EXCHANGING_FIXED_object vertices labels graph.val.val
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with a|b|e
  · exact False.elim (excludes (by simp only [List.mem_cons];exact Or.inl a) graph.property)
  · exact False.elim (excludes (by simp only [List.mem_cons,List.not_mem_nil,or_false];exact Or.inr b) graph.property)
  · exact e

/-- Every complete original exchanged M graph is E, so the actual
whole graph stock has BOTH allocation/source inverse maps with the
independent exchanged C/D assembly and its derived real flag choice. -/
noncomputable def electionMOriginalExchangedWholeMGraphIndependentChildrenFlagsLabels
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso (ElectionRMTOriginalMarkedMFixedGraph labels true)
      (Sigma (ElectionMSourceExchangedEFlagChoice vertices (labels:=labels))) := by
  let sector : LabelIso (ElectionRMTOriginalMarkedMFixedGraph labels true) (ElectionMOriginalFixedEGraph labels true):={
    forward graph:=⟨graph,election_M_exchanged_ENTIRE_original_WHOLE_M_GRAPH_HAS_native_E vertices graph⟩
    backward graph:=graph.val
    left_inverse _:=rfl
    right_inverse _:=rfl
  }
  exact sector.trans (electionMOriginalExchangedEGraphIndependentChildrenFlagsLabels vertices labels)

/-- ENTIRE original M graph domain forbids every fixed private vertex
under pole exchange; no physical stock or graph clause is discarded. -/
theorem election_M_exchanged_ENTIRE_original_WHOLE_M_GRAPH_HAS_NO_fixed_private_vertex
    {U : Type} (vertices : FiniteListing U) {labels : LabelIso U U}
    (graph : ElectionRMTOriginalMarkedMFixedGraph labels true) (v : U) : labels.forward v≠v := by
  let eGraph : ElectionMOriginalFixedEGraph labels true:=⟨graph,election_M_exchanged_ENTIRE_original_WHOLE_M_GRAPH_HAS_native_E vertices graph⟩
  let source:=(electionMOriginalExchangedEGraphIndependentChildrenFlagsLabels vertices labels).forward eGraph
  exact election_M_exchanged_ENTIRE_actual_CD_assembly_HAS_NO_fixed_private_vertex vertices source.fst v

theorem election_M_exchanged_ENTIRE_original_PROTECTED_WHOLE_M_GRAPH_stock_IS_EMPTY
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U)
    (graph : ElectionRMTOriginalMarkedMFixedGraph (protectedOptionLabels labels) true) : False :=
  election_M_exchanged_ENTIRE_original_WHOLE_M_GRAPH_HAS_NO_fixed_private_vertex (optionListing vertices) graph none rfl

/-- The actual original private none makes the ENTIRE protected
exchanged M population ZERO, on every physical permutation. -/
theorem election_M_exchanged_ENTIRE_original_PROTECTED_WHOLE_M_GRAPH_count_IS_ZERO
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    (electionRMTOriginalMarkedMFixedGraphListing (optionListing vertices) (protectedOptionLabels labels) true).elements.length=0 := by
  cases word : (electionRMTOriginalMarkedMFixedGraphListing (optionListing vertices) (protectedOptionLabels labels) true).elements with
  | nil=>rfl
  | cons graph tail=>exact False.elim (election_M_exchanged_ENTIRE_original_PROTECTED_WHOLE_M_GRAPH_stock_IS_EMPTY vertices labels graph)

/-- EVERY full native output frame count in the protected exchanged
mode is ZERO by the original whole-graph/source inverse. -/
theorem election_M_exchanged_ENTIRE_PROTECTED_ALL_full_native_M_frame_output_counts_ZERO
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (state : ElectionOriginalBlockFiniteState) :
    (subtypeListing (electionSPFixedFrameSectionListing (optionListing vertices) (protectedOptionLabels labels) true)
      (fun data=>ElectionRMTMarkedMFrameFilter (optionListing vertices) data ∧
        electionSPFixedFrameSectionNative (optionListing vertices) data=state)).elements.length=0 := by
  cases word : (subtypeListing (electionSPFixedFrameSectionListing (optionListing vertices) (protectedOptionLabels labels) true)
      (fun data=>ElectionRMTMarkedMFrameFilter (optionListing vertices) data ∧
        electionSPFixedFrameSectionNative (optionListing vertices) data=state)).elements with
  | nil=>rfl
  | cons data tail=>
    exact False.elim (election_M_exchanged_ENTIRE_original_PROTECTED_WHOLE_M_GRAPH_stock_IS_EMPTY vertices labels
      ((electionRMTOriginalMarkedMFixedFrameLabels (optionListing vertices) (protectedOptionLabels labels) true).backward ⟨data.val,data.property.1⟩))

/-- The literal ordinary exchange packet's protected ZERO column
counts the ENTIRE original protected exchanged M population. This
holds for every genuine ordinary operand/cutoff, independently of
its still-separate ordinary barPM population correspondence. -/
theorem election_M_exchanged_ENTIRE_literal_ordinary_exchange_packet_PROTECTED_ZERO_counts_original_WHOLE_GRAPH
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (bound : Nat)
    (two barPM : ElectionRationalCycleTable) :
    electionRationalCycleGet (electionAVSourceDualColumn true (electionRationalCycleMul bound two barPM,[]))
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels))=
      mkRat ((electionRMTOriginalMarkedMFixedGraphListing (optionListing vertices) (protectedOptionLabels labels) true).elements.length : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels)) := by
  rw [election_M_exchanged_ENTIRE_original_PROTECTED_WHOLE_M_GRAPH_count_IS_ZERO]
  change (0 : Rat)=mkRat 0 _
  exact (Rat.zero_mkRat _).symm

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

abbrev ElectionMAlternatingPhysicalSupport {U : Type} (labels : LabelIso U U) :=
  {selected : U→Prop // ∀ v,selected (labels.forward v) ↔ ¬selected v}

def electionMAlternatingSupportSquareInvariant {U : Type} {labels : LabelIso U U}
    (support : ElectionMAlternatingPhysicalSupport labels) : InvariantPredicate (labels.trans labels) :=
  ⟨support.val,fun v=>by
    change support.val v ↔ support.val (labels.forward (labels.forward v))
    rw [support.property (labels.forward v),support.property v,not_not]⟩

/-- Two actual pole-exchanged profile actions give the SAME full
ordinary profile action at the actual squared private permutation. -/
theorem election_M_pair_ENTIRE_TWO_exchanged_profile_steps_IS_actual_squared_ordinary_action
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (profile : ElectionSPParallelSeriesProfile U) :
    electionSPParallelSeriesProfileAction true labels (electionSPParallelSeriesProfileAction true labels profile)=
      electionSPParallelSeriesProfileAction false (labels.trans labels) profile := by
  apply election_sp_profile_action_ENTIRE_WHOLE_graph_injective vertices
  rw [election_sp_profile_action_ENTIRE_literal_WHOLE_graph,election_sp_profile_action_ENTIRE_literal_WHOLE_graph,
    election_sp_profile_action_ENTIRE_literal_WHOLE_graph]
  have composition : (electionSPPhysicalPoleActionLabels true labels).trans (electionSPPhysicalPoleActionLabels true labels)=
      electionSPPhysicalPoleActionLabels false (labels.trans labels):=
    election_sp_monodromy_ENTIRE_pole_action_comp true true labels labels
  change transportedRelation ((electionSPPhysicalPoleActionLabels true labels).trans (electionSPPhysicalPoleActionLabels true labels))
    (electionSPParallelSeriesProfileEvaluate profile)=_
  rw [composition]

noncomputable def electionMExchangedAssemblyOriginalSquaredFixedCDFrame
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (assembly : ElectionMSourceExchangedCDAssembly labels) :
    {frame : ElectionOriginalParallelCDChildFrame U // electionSPParallelSeriesProfileAction false (labels.trans labels) frame.val=frame.val} := by
  let profile:=electionSPProfileFromBranchFamily assembly.fst.val false false assembly.snd.val.val
  have fixed : electionSPParallelSeriesProfileAction true labels profile=profile:=
    (election_sp_section_ENTIRE_fixed_frame_IFF_section vertices true assembly.fst false false rfl rfl assembly.snd.val.val).mpr
      assembly.snd.val.property
  refine ⟨⟨profile,rfl,rfl,assembly.snd.property⟩,?_⟩
  rw [←election_M_pair_ENTIRE_TWO_exchanged_profile_steps_IS_actual_squared_ordinary_action vertices labels profile,fixed,fixed]

noncomputable def electionMExchangedAssemblySquaredIndependentCDAllocation
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (assembly : ElectionMSourceExchangedCDAssembly labels) :
    ElectionOriginalParallelCDIndependentSupportAllocation (labels.trans labels) :=
  (electionOriginalCDFixedFrameIndependentSupportAllocationLabels vertices (labels.trans labels)).forward
    (electionMExchangedAssemblyOriginalSquaredFixedCDFrame vertices labels assembly)

/-- Every actual physical C membership in the squared allocation is
exactly its original C child, before or after the actual private step. -/
theorem election_M_pair_ENTIRE_squared_independent_allocation_C_SUPPORT_IS_original_physical_native_C
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (assembly : ElectionMSourceExchangedCDAssembly labels) (v : U) :
    (electionMExchangedAssemblySquaredIndependentCDAllocation vertices labels assembly).fst.val v ↔
      electionMSourceExchangedCDChildTag assembly (Quotient.mk assembly.fst.val v)=10 := by
  exact election_CD_assembly_ENTIRE_actual_PHYSICAL_C_SUPPORT_IFF_original_BRANCH_C_code vertices (labels.trans labels)
    ((electionOriginalCDAssemblyFixedChildFrameLabels vertices (labels.trans labels)).backward
      (electionMExchangedAssemblyOriginalSquaredFixedCDFrame vertices labels assembly)) v

/-- The C support is DERIVED to alternate under the actual single
private step, from the whole original exchanged child covariance. -/
theorem election_M_pair_ENTIRE_squared_allocation_actual_C_SUPPORT_ALTERNATES
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (assembly : ElectionMSourceExchangedCDAssembly labels) (v : U) :
    (electionMExchangedAssemblySquaredIndependentCDAllocation vertices labels assembly).fst.val (labels.forward v) ↔
      ¬(electionMExchangedAssemblySquaredIndependentCDAllocation vertices labels assembly).fst.val v := by
  rw [election_M_pair_ENTIRE_squared_independent_allocation_C_SUPPORT_IS_original_physical_native_C,
    election_M_pair_ENTIRE_squared_independent_allocation_C_SUPPORT_IS_original_physical_native_C]
  let C:=Quotient.mk assembly.fst.val v
  let D:=(equivariantPartitionBlockPermutation assembly.fst).forward C
  have next : D=Quotient.mk assembly.fst.val (labels.forward v):=rfl
  have cTag : electionMSourceExchangedCDChildTag assembly C∈[10,12]:=assembly.snd.property C
  have dTag : electionMSourceExchangedCDChildTag assembly D∈[10,12]:=assembly.snd.property D
  have swapped:=election_M_exchanged_ENTIRE_actual_CD_quotient_step_D_IFF_original_C vertices assembly C
  change electionMSourceExchangedCDChildTag assembly D=12 ↔ electionMSourceExchangedCDChildTag assembly C=10 at swapped
  rw [next] at dTag swapped
  change electionMSourceExchangedCDChildTag assembly (Quotient.mk assembly.fst.val (labels.forward v))=10 ↔
    ¬electionMSourceExchangedCDChildTag assembly C=10
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cTag dTag
  omega

abbrev ElectionMSourceIndependentPairedCAssembly {U : Type} (labels : LabelIso U U) :=
  Sigma (fun support : ElectionMAlternatingPhysicalSupport labels=>
    ElectionOriginalParallelPhysicalCAssembly (invariantSubsetPermutation (labels.trans labels) (electionMAlternatingSupportSquareInvariant support)))

noncomputable def electionMExchangedAssemblyIndependentPairedCAllocation
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (assembly : ElectionMSourceExchangedCDAssembly labels) :
    ElectionMSourceIndependentPairedCAssembly labels := by
  let allocation:=electionMExchangedAssemblySquaredIndependentCDAllocation vertices labels assembly
  let support : ElectionMAlternatingPhysicalSupport labels:=⟨allocation.fst.val,
    election_M_pair_ENTIRE_squared_allocation_actual_C_SUPPORT_ALTERNATES vertices labels assembly⟩
  exact ⟨support,allocation.snd.fst⟩

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionMPairedSupportFold {U : Type} {labels : LabelIso U U}
    (support : ElectionMAlternatingPhysicalSupport labels) (v : U) : {v // support.val v} :=
  if selected : support.val v then ⟨v,selected⟩ else ⟨labels.backward v,by
    have flip:=support.property (labels.backward v)
    rw [labels.right_inverse] at flip
    exact Classical.byContradiction (fun no=>selected (flip.mpr no))⟩

theorem election_M_pair_ENTIRE_selected_physical_fold_IS_original_vertex
    {U : Type} {labels : LabelIso U U} (support : ElectionMAlternatingPhysicalSupport labels) (v : {v // support.val v}) :
    electionMPairedSupportFold support v.val=v := by
  apply Subtype.ext
  simp [electionMPairedSupportFold,v.property]

theorem election_M_pair_ENTIRE_fold_of_actual_private_step_IS_same_or_squared_selected_step
    {U : Type} {labels : LabelIso U U} (support : ElectionMAlternatingPhysicalSupport labels) (v : U) :
    electionMPairedSupportFold support (labels.forward v)=
      if support.val v then electionMPairedSupportFold support v else
        (invariantSubsetPermutation (labels.trans labels) (electionMAlternatingSupportSquareInvariant support)).forward
          (electionMPairedSupportFold support v) := by
  by_cases selected : support.val v
  · have next : ¬support.val (labels.forward v):=fun h=>(support.property v).mp h selected
    apply Subtype.ext
    simp [electionMPairedSupportFold,selected,next,labels.left_inverse]
  · have next : support.val (labels.forward v):=(support.property v).mpr selected
    apply Subtype.ext
    simp [electionMPairedSupportFold,selected,next,invariantSubsetPermutation,LabelIso.trans,labels.right_inverse]

abbrev ElectionMAlternatingMarkedPartition {U : Type} (labels : LabelIso U U) :=
  Sigma (fun partition : EquivariantSetPartition labels=>
    ElectionMAlternatingPhysicalSupport (equivariantPartitionBlockPermutation partition))

abbrev ElectionMIndependentPairedPartition {U : Type} (labels : LabelIso U U) :=
  Sigma (fun support : ElectionMAlternatingPhysicalSupport labels=>
    EquivariantSetPartition (invariantSubsetPermutation (labels.trans labels) (electionMAlternatingSupportSquareInvariant support)))

def electionMAlternatingPartitionPhysicalSupport {U : Type} {labels : LabelIso U U}
    (data : ElectionMAlternatingMarkedPartition labels) : ElectionMAlternatingPhysicalSupport labels :=
  ⟨fun v=>data.snd.val (Quotient.mk data.fst.val v),fun v=>data.snd.property (Quotient.mk data.fst.val v)⟩

def electionMPartitionSquaredEquivariant {U : Type} {labels : LabelIso U U} (partition : EquivariantSetPartition labels) :
    EquivariantSetPartition (labels.trans labels) :=
  ⟨partition.val,fun a b=>(partition.property a b).trans (partition.property (labels.forward a) (labels.forward b))⟩

def electionMPairedPartitionExtract {U : Type} {labels : LabelIso U U}
    (data : ElectionMAlternatingMarkedPartition labels) : ElectionMIndependentPairedPartition labels :=
  ⟨electionMAlternatingPartitionPhysicalSupport data,
    equivariantPartitionRestriction (electionMPartitionSquaredEquivariant data.fst)
      (electionMAlternatingSupportSquareInvariant (electionMAlternatingPartitionPhysicalSupport data))⟩

noncomputable def electionMPairedPartitionJoin {U : Type} {labels : LabelIso U U}
    (data : ElectionMIndependentPairedPartition labels) : ElectionMAlternatingMarkedPartition labels := by
  let support:=data.fst
  let folded:=electionMPairedSupportFold support
  let relation : {v // support.val v}→{v // support.val v}→Prop:=data.snd.val.r
  let part : Setoid U:={
    r a b:=(support.val a ↔ support.val b) ∧ relation (folded a) (folded b)
    iseqv:=⟨fun a=>⟨Iff.rfl,data.snd.val.refl _⟩,
      fun h=>⟨h.1.symm,data.snd.val.symm h.2⟩,
      fun h k=>⟨h.1.trans k.1,data.snd.val.trans h.2 k.2⟩⟩
  }
  have invariant : ∀ a b,part.r a b ↔ part.r (labels.forward a) (labels.forward b) := by
    intro a b
    change ((support.val a ↔ support.val b) ∧ relation (folded a) (folded b)) ↔
      ((support.val (labels.forward a) ↔ support.val (labels.forward b)) ∧
        relation (folded (labels.forward a)) (folded (labels.forward b)))
    have stepA:=election_M_pair_ENTIRE_fold_of_actual_private_step_IS_same_or_squared_selected_step support a
    have stepB:=election_M_pair_ENTIRE_fold_of_actual_private_step_IS_same_or_squared_selected_step support b
    change folded (labels.forward a)=_ at stepA
    change folded (labels.forward b)=_ at stepB
    rw [support.property a,support.property b,stepA,stepB]
    by_cases first : support.val a <;> by_cases last : support.val b <;> simp [first,last] <;> try rfl
    exact data.snd.property (folded a) (folded b)
  let partition : EquivariantSetPartition labels:=⟨part,invariant⟩
  let selected : Quotient part→Prop:=Quotient.lift support.val (fun a b same=>propext same.1)
  exact ⟨partition,⟨selected,fun C=>Quotient.inductionOn C (fun v=>support.property v)⟩⟩

/-- The actual marked partition is determined by its whole original
partition and the physical membership of EVERY actual vertex. -/
theorem election_M_pair_ENTIRE_alternating_marked_partition_EXT
    {U : Type} {labels : LabelIso U U} (first second : ElectionMAlternatingMarkedPartition labels)
    (same : first.fst=second.fst)
    (points : ∀ v,first.snd.val (Quotient.mk first.fst.val v) ↔ second.snd.val (Quotient.mk second.fst.val v)) : first=second := by
  rcases first with ⟨partition,left⟩
  rcases second with ⟨other,right⟩
  change partition=other at same
  cases same
  apply congrArg (fun selected=>Sigma.mk partition selected)
  apply Subtype.ext
  funext C
  exact Quotient.inductionOn C (fun v=>propext (points v))

/-- BOTH global physical paired-partition/alternating actual support
and independent C-partition maps. The original complete partition is
reconstructed by actual private-step transport of its C restriction. -/
noncomputable def electionMAlternatingMarkedPartitionIndependentPhysicalLabels
    {U : Type} (labels : LabelIso U U) :
    LabelIso (ElectionMAlternatingMarkedPartition labels) (ElectionMIndependentPairedPartition labels) where
  forward:=electionMPairedPartitionExtract
  backward:=electionMPairedPartitionJoin
  left_inverse data:=by
    have partitionSame : (electionMPairedPartitionJoin (electionMPairedPartitionExtract data)).fst=data.fst := by
      apply Subtype.ext
      apply partition_ext
      intro a b
      let support:=electionMAlternatingPartitionPhysicalSupport data
      have saturated (a b : U) (related : data.fst.val.r a b) : support.val a ↔ support.val b :=
        Iff.of_eq (congrArg data.snd.val (Quotient.sound related))
      have pointBack (v : U) (no : ¬support.val v) :
          (electionMPairedSupportFold support v).val=labels.backward v := by simp [electionMPairedSupportFold,no]
      have pointIn (v : U) (yes : support.val v) :
          (electionMPairedSupportFold support v).val=v := by simp [electionMPairedSupportFold,yes]
      change ((support.val a ↔ support.val b) ∧ data.fst.val.r
        (electionMPairedSupportFold support a).val (electionMPairedSupportFold support b).val) ↔ data.fst.val.r a b
      by_cases first : support.val a <;> by_cases last : support.val b
      · rw [pointIn a first,pointIn b last]
        simp [first,last]
      · have absent : ¬data.fst.val.r a b:=fun related=>last ((saturated a b related).mp first)
        simp [first,last,absent]
      · have absent : ¬data.fst.val.r a b:=fun related=>first ((saturated a b related).mpr last)
        simp [first,last,absent]
      · rw [pointBack a first,pointBack b last]
        simpa only [first,last,not_false_eq_true,iff_self,and_true,true_and] using equivariant_partition_backward_iff data.fst a b
    apply election_M_pair_ENTIRE_alternating_marked_partition_EXT _ _ partitionSame
    intro v
    rfl
  right_inverse data:=by
    have supportSame : (electionMPairedPartitionExtract (electionMPairedPartitionJoin data)).fst=data.fst:=by
      apply Subtype.ext
      rfl
    apply Sigma.ext supportSame
    apply heq_of_eq
    apply Subtype.ext
    apply partition_ext
    intro a b
    change ((data.fst.val a.val ↔ data.fst.val b.val) ∧ data.snd.val.r
      (electionMPairedSupportFold data.fst a.val) (electionMPairedSupportFold data.fst b.val)) ↔ data.snd.val.r a b
    rw [election_M_pair_ENTIRE_selected_physical_fold_IS_original_vertex data.fst a,
      election_M_pair_ENTIRE_selected_physical_fold_IS_original_vertex data.fst b]
    have aChosen : data.fst.val a.val:=a.property
    have bChosen : data.fst.val b.val:=b.property
    constructor
    · intro h;exact h.2
    · intro h;exact ⟨⟨fun _=>bChosen,fun _=>aChosen⟩,h⟩

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
universe w

/-- Actual one-step transport pairs the selected and complementary
index stocks. Its inverse is the original private predecessor. -/
def electionMAlternatingSupportNextLabels {I : Type} {action : LabelIso I I}
    (selected : ElectionMAlternatingPhysicalSupport action) : LabelIso {i // selected.val i} {i // ¬selected.val i} where
  forward i:=⟨action.forward i.val,fun next=>(selected.property i.val).mp next i.property⟩
  backward i:=⟨action.backward i.val,by
    have flip:=selected.property (action.backward i.val)
    rw [action.right_inverse] at flip
    exact Classical.byContradiction (fun no=>i.property (flip.mpr no))⟩
  left_inverse i:=Subtype.ext (action.left_inverse i.val)
  right_inverse i:=Subtype.ext (action.right_inverse i.val)

abbrev ElectionMAlternatingSquaredSection {I : Type} (action : LabelIso I I)
    (selected : ElectionMAlternatingPhysicalSupport action) (fiber : I→Type w)
    (step : ∀ i,LabelIso (fiber i) (fiber (action.forward i))) :=
  EquivariantSection (invariantSubsetPermutation (action.trans action) (electionMAlternatingSupportSquareInvariant selected))
    (fun i=>fiber i.val) (fun i x=>(step (action.forward i.val)).forward ((step i.val).forward x))

noncomputable def electionMAlternatingSectionExtendValues {I : Type} (action : LabelIso I I)
    (selected : ElectionMAlternatingPhysicalSupport action) (fiber : I→Type w)
    (step : ∀ i,LabelIso (fiber i) (fiber (action.forward i)))
    (data : ElectionMAlternatingSquaredSection action selected fiber step) : ∀ i,fiber i :=
  let next:=electionMAlternatingSupportNextLabels selected
  let opposite:=dependentPiPushforward next (fun i=>fiber i.val) (fun i=>(step i.val).forward (data.val i))
  fun i=>if inside : selected.val i then data.val ⟨i,inside⟩ else opposite ⟨i,inside⟩

theorem election_M_pair_ENTIRE_alternating_section_extension_at_selected_index
    {I : Type} (action : LabelIso I I) (selected : ElectionMAlternatingPhysicalSupport action) (fiber : I→Type w)
    (step : ∀ i,LabelIso (fiber i) (fiber (action.forward i)))
    (data : ElectionMAlternatingSquaredSection action selected fiber step) (i : {i // selected.val i}) :
    electionMAlternatingSectionExtendValues action selected fiber step data i.val=data.val i := by
  dsimp only [electionMAlternatingSectionExtendValues]
  rw [dite_eq_left i.property]
  rfl

theorem election_M_pair_ENTIRE_alternating_section_extension_at_actual_next_index
    {I : Type} (action : LabelIso I I) (selected : ElectionMAlternatingPhysicalSupport action) (fiber : I→Type w)
    (step : ∀ i,LabelIso (fiber i) (fiber (action.forward i)))
    (data : ElectionMAlternatingSquaredSection action selected fiber step) (i : {i // selected.val i}) :
    electionMAlternatingSectionExtendValues action selected fiber step data (action.forward i.val)=(step i.val).forward (data.val i) := by
  have outside : ¬selected.val (action.forward i.val):=fun h=>(selected.property i.val).mp h i.property
  dsimp only [electionMAlternatingSectionExtendValues]
  rw [dite_eq_right outside]
  exact dependent_pi_pushforward_at_forward (electionMAlternatingSupportNextLabels selected) (fun i=>fiber i.val)
    (fun i=>(step i.val).forward (data.val i)) i

noncomputable def electionMAlternatingSectionExtend {I : Type} (action : LabelIso I I)
    (selected : ElectionMAlternatingPhysicalSupport action) (fiber : I→Type w)
    (step : ∀ i,LabelIso (fiber i) (fiber (action.forward i)))
    (data : ElectionMAlternatingSquaredSection action selected fiber step) :
    EquivariantSection action fiber (fun i=>(step i).forward) := by
  refine ⟨electionMAlternatingSectionExtendValues action selected fiber step data,?_⟩
  intro i
  by_cases inside : selected.val i
  · rw [election_M_pair_ENTIRE_alternating_section_extension_at_selected_index action selected fiber step data ⟨i,inside⟩,
      election_M_pair_ENTIRE_alternating_section_extension_at_actual_next_index action selected fiber step data ⟨i,inside⟩]
  · obtain ⟨c,same⟩ : ∃ c : {i // selected.val i},action.forward c.val=i:=
      ⟨(electionMAlternatingSupportNextLabels selected).backward ⟨i,inside⟩,
        congrArg Subtype.val ((electionMAlternatingSupportNextLabels selected).right_inverse ⟨i,inside⟩)⟩
    rw [←same]
    rw [election_M_pair_ENTIRE_alternating_section_extension_at_actual_next_index action selected fiber step data c]
    have next : selected.val (action.forward (action.forward c.val)):=
      (selected.property (action.forward c.val)).mpr (fun h=>(selected.property c.val).mp h c.property)
    rw [election_M_pair_ENTIRE_alternating_section_extension_at_selected_index action selected fiber step data
      ⟨action.forward (action.forward c.val),next⟩]
    exact data.property c

noncomputable def electionMAlternatingSectionRestrict {I : Type} (action : LabelIso I I)
    (selected : ElectionMAlternatingPhysicalSupport action) (fiber : I→Type w)
    (step : ∀ i,LabelIso (fiber i) (fiber (action.forward i)))
    (data : EquivariantSection action fiber (fun i=>(step i).forward)) :
    ElectionMAlternatingSquaredSection action selected fiber step := by
  refine ⟨fun i=>data.val i.val,?_⟩
  intro i
  exact (congrArg (step (action.forward i.val)).forward (data.property i.val)).trans (data.property (action.forward i.val))

/-- BOTH full one-step section/independent selected two-step section
inverse maps. Every complementary value is recovered by its actual
predecessor step; no independently fixed fiber is assumed. -/
noncomputable def electionMAlternatingSectionSquaredSelectedLabels {I : Type} (action : LabelIso I I)
    (selected : ElectionMAlternatingPhysicalSupport action) (fiber : I→Type w)
    (step : ∀ i,LabelIso (fiber i) (fiber (action.forward i))) :
    LabelIso (EquivariantSection action fiber (fun i=>(step i).forward))
      (ElectionMAlternatingSquaredSection action selected fiber step) where
  forward:=electionMAlternatingSectionRestrict action selected fiber step
  backward:=electionMAlternatingSectionExtend action selected fiber step
  left_inverse data:=by
    apply Subtype.ext
    funext i
    by_cases inside : selected.val i
    · exact election_M_pair_ENTIRE_alternating_section_extension_at_selected_index action selected fiber step
        (electionMAlternatingSectionRestrict action selected fiber step data) ⟨i,inside⟩
    · obtain ⟨c,same⟩ : ∃ c : {i // selected.val i},action.forward c.val=i:=
        ⟨(electionMAlternatingSupportNextLabels selected).backward ⟨i,inside⟩,
          congrArg Subtype.val ((electionMAlternatingSupportNextLabels selected).right_inverse ⟨i,inside⟩)⟩
      rw [←same]
      exact (election_M_pair_ENTIRE_alternating_section_extension_at_actual_next_index action selected fiber step
        (electionMAlternatingSectionRestrict action selected fiber step data) c).trans (data.property c.val)
  right_inverse data:=by
    apply Subtype.ext
    funext i
    exact election_M_pair_ENTIRE_alternating_section_extension_at_selected_index action selected fiber step data i

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionMPairedBranchStepLabels {U : Type} (vertices : FiniteListing U) {labels : LabelIso U U}
    (partition : EquivariantSetPartition labels) (C : Quotient partition.val) :
    LabelIso (ElectionSPBranchSpineFiber partition.val C)
      (ElectionSPBranchSpineFiber partition.val ((equivariantPartitionBlockPermutation partition).forward C)) :=
  electionSPActualBranchSeriesActionLabels (partitionBlockListing vertices partition.val C)
    (partitionBlockListing vertices partition.val ((equivariantPartitionBlockPermutation partition).forward C)) true
    (equivariantPartitionFiberStep partition C)

theorem election_M_pair_ENTIRE_actual_SQUARED_quotient_permutation_IS_TWO_original_steps
    {U : Type} {labels : LabelIso U U} (partition : EquivariantSetPartition labels) :
    equivariantPartitionBlockPermutation (electionMPartitionSquaredEquivariant partition)=
      (equivariantPartitionBlockPermutation partition).trans (equivariantPartitionBlockPermutation partition) := by
  apply label_iso_ext
  intro C
  exact Quotient.inductionOn C (fun _=>rfl)

theorem election_M_pair_ENTIRE_class_equality_fiber_labels_KEEP_actual_private_vertex
    {U : Type} (partition : Setoid U) {C D : Quotient partition} (same : C=D) (v : PartitionBlock partition C) :
    ((fiberEqualityLabels (PartitionBlock partition) same).forward v).val=v.val := by
  cases same
  rfl

/-- The TWO actual exchanged branch steps are the SAME ordinary
branch step under the squared permutation, including whole spines
and the actual dependent physical child carrier. -/
theorem election_M_pair_ENTIRE_TWO_exchanged_branch_steps_ARE_actual_squared_ordinary_branch_STEP
    {U : Type} (vertices : FiniteListing U) {labels : LabelIso U U} (partition : EquivariantSetPartition labels)
    (C : Quotient partition.val) (branch : ElectionSPBranchSpineFiber partition.val C) :
    HEq ((electionMPairedBranchStepLabels vertices partition
      ((equivariantPartitionBlockPermutation partition).forward C)).forward
        ((electionMPairedBranchStepLabels vertices partition C).forward branch))
      (electionSPBranchSpineSectionStep false (electionMPartitionSquaredEquivariant partition) C branch) := by
  let quotient:=equivariantPartitionBlockPermutation partition
  let squared:=electionMPartitionSquaredEquivariant partition
  let destination:=equivariantPartitionBlockPermutation squared
  have same : quotient.forward (quotient.forward C)=destination.forward C:=
    congrFun (congrArg LabelIso.forward (election_M_pair_ENTIRE_actual_SQUARED_quotient_permutation_IS_TWO_original_steps partition).symm) C
  let cast:=fiberEqualityLabels (PartitionBlock partition.val) same
  let first:=equivariantPartitionFiberStep partition C
  let last:=equivariantPartitionFiberStep partition (quotient.forward C)
  have physical : (first.trans last).trans cast=equivariantPartitionFiberStep squared C := by
    apply label_iso_ext
    intro v
    apply Subtype.ext
    change (cast.forward (last.forward (first.forward v))).val=_
    rw [election_M_pair_ENTIRE_class_equality_fiber_labels_KEEP_actual_private_vertex partition.val same]
    rfl
  let composed:=electionSPBranchTransport true last (electionSPBranchTransport true first branch)
  have transported : electionSPBranchTransport false cast composed=
      electionSPBranchSpineSectionStep false squared C branch := by
    have both:=election_sp_monodromy_ENTIRE_branch_comp
      (partitionBlockListing vertices partition.val (quotient.forward (quotient.forward C))) true true first last branch
    change composed=electionSPBranchTransport false (first.trans last) branch at both
    rw [both,election_sp_monodromy_ENTIRE_branch_comp
      (partitionBlockListing vertices partition.val (destination.forward C)) false false (first.trans last) cast branch,physical]
    rfl
  have casted:=election_sp_monodromy_ENTIRE_branch_fiber_equality (PartitionBlock partition.val) same
    (partitionBlockListing vertices partition.val (quotient.forward (quotient.forward C))) composed
  have heq : HEq (electionSPBranchTransport false cast composed) composed:=
    (heq_of_eq casted).trans (eqRec_heq (φ:=fun C=>ElectionSPOrbitBranch (PartitionBlock partition.val C)) same composed)
  exact heq.symm.trans (heq_of_eq transported)

/-- The original C class selection is invariant under actual squared
quotient motion, with its SAME original class predicate. -/
def electionMPairedSquaredQuotientSelection {U : Type} {labels : LabelIso U U}
    (data : ElectionMAlternatingMarkedPartition labels) :
    InvariantPredicate (equivariantPartitionBlockPermutation (electionMPartitionSquaredEquivariant data.fst)) :=
  ⟨data.snd.val,fun C=>by
    have same:=congrFun (congrArg LabelIso.forward
      (election_M_pair_ENTIRE_actual_SQUARED_quotient_permutation_IS_TWO_original_steps data.fst)) C
    change data.snd.val C ↔ data.snd.val ((equivariantPartitionBlockPermutation (electionMPartitionSquaredEquivariant data.fst)).forward C)
    rw [same]
    exact (electionMAlternatingSupportSquareInvariant data.snd).property C⟩

abbrev ElectionMPairedSelectedOrdinarySection {U : Type} {labels : LabelIso U U}
    (data : ElectionMAlternatingMarkedPartition labels) :=
  EquivariantSection (invariantSubsetPermutation
    (equivariantPartitionBlockPermutation (electionMPartitionSquaredEquivariant data.fst))
    (electionMPairedSquaredQuotientSelection data)) (fun C=>ElectionSPBranchSpineFiber data.fst.val C.val)
    (restrictedSectionStep (equivariantPartitionBlockPermutation (electionMPartitionSquaredEquivariant data.fst))
      (electionMPairedSquaredQuotientSelection data) (ElectionSPBranchSpineFiber data.fst.val)
      (electionSPBranchSpineSectionStep false (electionMPartitionSquaredEquivariant data.fst)))

/-- BOTH selected two-actual-step/squared-ordinary-section inverse
maps keep EVERY whole C child on its SAME actual quotient carrier. -/
noncomputable def electionMPairedSelectedSquareOrdinaryLabels {U : Type} (vertices : FiniteListing U)
    {labels : LabelIso U U} (data : ElectionMAlternatingMarkedPartition labels) :
    LabelIso (ElectionMAlternatingSquaredSection (equivariantPartitionBlockPermutation data.fst) data.snd
      (ElectionSPBranchSpineFiber data.fst.val) (electionMPairedBranchStepLabels vertices data.fst))
      (ElectionMPairedSelectedOrdinarySection data) where
  forward family:=by
    refine ⟨family.val,?_⟩
    intro C
    have same : ((invariantSubsetPermutation ((equivariantPartitionBlockPermutation data.fst).trans
        (equivariantPartitionBlockPermutation data.fst)) (electionMAlternatingSupportSquareInvariant data.snd)).forward C)=
        (invariantSubsetPermutation (equivariantPartitionBlockPermutation (electionMPartitionSquaredEquivariant data.fst))
          (electionMPairedSquaredQuotientSelection data)).forward C := by
      apply Subtype.ext
      exact congrFun (congrArg LabelIso.forward
        (election_M_pair_ENTIRE_actual_SQUARED_quotient_permutation_IS_TWO_original_steps data.fst).symm) C.val
    exact eq_of_heq ((election_M_pair_ENTIRE_TWO_exchanged_branch_steps_ARE_actual_squared_ordinary_branch_STEP vertices data.fst C.val
      (family.val C)).symm.trans ((heq_of_eq (family.property C)).trans (dependent_values_heq family.val same)))
  backward family:=by
    refine ⟨family.val,?_⟩
    intro C
    have same : (invariantSubsetPermutation (equivariantPartitionBlockPermutation (electionMPartitionSquaredEquivariant data.fst))
        (electionMPairedSquaredQuotientSelection data)).forward C=
        ((invariantSubsetPermutation ((equivariantPartitionBlockPermutation data.fst).trans
        (equivariantPartitionBlockPermutation data.fst)) (electionMAlternatingSupportSquareInvariant data.snd)).forward C) := by
      apply Subtype.ext
      exact congrFun (congrArg LabelIso.forward
        (election_M_pair_ENTIRE_actual_SQUARED_quotient_permutation_IS_TWO_original_steps data.fst)) C.val
    exact eq_of_heq ((election_M_pair_ENTIRE_TWO_exchanged_branch_steps_ARE_actual_squared_ordinary_branch_STEP vertices data.fst C.val
      (family.val C)).trans ((heq_of_eq (family.property C)).trans (dependent_values_heq family.val same)))
  left_inverse _:=rfl
  right_inverse _:=rfl

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Full actual native-code transport, before imposing any C/D mark. -/
theorem election_M_pair_ENTIRE_any_actual_exchanged_section_next_D_IFF_current_C
    {U : Type} (vertices : FiniteListing U) {labels : LabelIso U U} (partition : EquivariantSetPartition labels)
    (payload : ElectionSPBranchSpineSection true partition) (C : Quotient partition.val) :
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
      (electionSPSeriesSpineNative (payload.val ((equivariantPartitionBlockPermutation partition).forward C)).val))=12 ↔
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (payload.val C).val))=10 := by
  have native:=election_M_exchanged_ENTIRE_actual_quotient_step_FULL_child_NATIVE_CODE partition payload C
  have swap:=election_C_assembly_ENTIRE_actual_branch_POLE_SWAP_native_D_IFF_original_C (partitionBlockListing vertices partition.val C) (payload.val C).val
  rw [election_sp_reverse_ENTIRE_ALL_raw_action_native,ite_eq_left rfl] at swap
  rw [native]
  exact swap

abbrev ElectionMPairedTaggedExchangedSection {U : Type} {labels : LabelIso U U} (data : ElectionMAlternatingMarkedPartition labels) :=
  {payload : ElectionSPBranchSpineSection true data.fst // ∀ C,electionOriginalNetworkClosureTag
    (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (payload.val C).val))=if data.snd.val C then 10 else 12}

abbrev ElectionMPairedMarkedCDAssembly {U : Type} (labels : LabelIso U U) :=
  Sigma (fun data : ElectionMAlternatingMarkedPartition labels=>ElectionMPairedTaggedExchangedSection data)

noncomputable def electionMExchangedCDAssemblyAlternatingClassSelection
    {U : Type} (vertices : FiniteListing U) {labels : LabelIso U U} (assembly : ElectionMSourceExchangedCDAssembly labels) :
    ElectionMAlternatingPhysicalSupport (equivariantPartitionBlockPermutation assembly.fst) :=
  ⟨
      fun C=>electionMSourceExchangedCDChildTag assembly C=10,fun C=>by
        have first : electionMSourceExchangedCDChildTag assembly C∈[10,12]:=assembly.snd.property C
        have last : electionMSourceExchangedCDChildTag assembly ((equivariantPartitionBlockPermutation assembly.fst).forward C)∈[10,12]:=
          assembly.snd.property _
        have swapped:=election_M_exchanged_ENTIRE_actual_CD_quotient_step_D_IFF_original_C vertices assembly C
        simp only [List.mem_cons,List.not_mem_nil,or_false] at first last
        omega⟩

noncomputable def electionMExchangedCDAssemblyMarkedPhysicalPartitionLabels
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso (ElectionMSourceExchangedCDAssembly labels) (ElectionMPairedMarkedCDAssembly labels) where
  forward assembly:=by
    let selected:=electionMExchangedCDAssemblyAlternatingClassSelection vertices assembly
    refine ⟨⟨assembly.fst,selected⟩,⟨assembly.snd.val,?_⟩⟩
    intro C
    by_cases chosen : selected.val C
    · exact chosen.trans (ite_eq_left chosen).symm
    · have allowed : electionMSourceExchangedCDChildTag assembly C∈[10,12]:=assembly.snd.property C
      simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
      have d : electionMSourceExchangedCDChildTag assembly C=12:=allowed.elim (fun c=>False.elim (chosen c)) id
      exact d.trans (ite_eq_right chosen).symm
  backward data:=⟨data.fst.fst,⟨data.snd.val,fun C=>by rw [data.snd.property C];split <;> simp⟩⟩
  left_inverse _:=rfl
  right_inverse data:=by
    let reconstructed : ElectionMAlternatingMarkedPartition labels:=⟨data.fst.fst,
      electionMExchangedCDAssemblyAlternatingClassSelection vertices
        ⟨data.fst.fst,⟨data.snd.val,fun C=>by rw [data.snd.property C];split <;> simp⟩⟩⟩
    have samePartition : reconstructed.fst=data.fst.fst:=rfl
    have shape : reconstructed=data.fst := by
      apply election_M_pair_ENTIRE_alternating_marked_partition_EXT reconstructed data.fst samePartition
      intro v
      change (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionSPSeriesSpineNative (data.snd.val.val (Quotient.mk data.fst.fst.val v)).val))=10) ↔
          data.fst.snd.val (Quotient.mk data.fst.fst.val v)
      rw [data.snd.property]
      by_cases chosen : data.fst.snd.val (Quotient.mk data.fst.fst.val v) <;> simp [chosen]
    have transport (a b : ElectionMAlternatingMarkedPartition labels) (same : a=b)
        (x : ElectionMPairedTaggedExchangedSection a) (y : ElectionMPairedTaggedExchangedSection b)
        (values : HEq x.val y.val) : HEq x y := by
      cases same
      exact heq_of_eq (Subtype.ext (eq_of_heq values))
    apply Sigma.ext shape
    apply transport _ _ shape
    rfl

/-- BOTH marked full exchanged-section/independent whole C two-step
section maps. D tags and values are DERIVED from the original step. -/
noncomputable def electionMPairedTaggedExchangedSelectedCSquareLabels
    {U : Type} (vertices : FiniteListing U) {labels : LabelIso U U} (data : ElectionMAlternatingMarkedPartition labels) :
    LabelIso (ElectionMPairedTaggedExchangedSection data)
      {family : ElectionMAlternatingSquaredSection (equivariantPartitionBlockPermutation data.fst) data.snd
        (ElectionSPBranchSpineFiber data.fst.val) (electionMPairedBranchStepLabels vertices data.fst) // ∀ C,
        electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (family.val C).val))=10} := by
  let iso:=electionMAlternatingSectionSquaredSelectedLabels (equivariantPartitionBlockPermutation data.fst) data.snd
    (ElectionSPBranchSpineFiber data.fst.val) (electionMPairedBranchStepLabels vertices data.fst)
  let before:=fun payload : ElectionSPBranchSpineSection true data.fst=>∀ C,electionOriginalNetworkClosureTag
    (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (payload.val C).val))=if data.snd.val C then 10 else 12
  let after:=fun family : ElectionMAlternatingSquaredSection (equivariantPartitionBlockPermutation data.fst) data.snd
      (ElectionSPBranchSpineFiber data.fst.val) (electionMPairedBranchStepLabels vertices data.fst)=>∀ C,
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (family.val C).val))=10
  have marks (payload : ElectionSPBranchSpineSection true data.fst) : after (iso.forward payload) ↔ before payload := by
    constructor
    · intro cTags C
      by_cases selected : data.snd.val C
      · exact (cTags ⟨C,selected⟩).trans (ite_eq_left selected).symm
      · obtain ⟨c,same⟩ : ∃ c : {C // data.snd.val C},(equivariantPartitionBlockPermutation data.fst).forward c.val=C:=
          ⟨(electionMAlternatingSupportNextLabels data.snd).backward ⟨C,selected⟩,
            congrArg Subtype.val ((electionMAlternatingSupportNextLabels data.snd).right_inverse ⟨C,selected⟩)⟩
        have d:=(election_M_pair_ENTIRE_any_actual_exchanged_section_next_D_IFF_current_C vertices data.fst payload c.val).mpr (cTags c)
        rw [same] at d
        exact d.trans (ite_eq_right selected).symm
    · intro all C
      exact (all C.val).trans (ite_eq_left C.property)
  exact markedSubtypeLabels iso before after marks

theorem electionMPairedPhysicalSupportSaturated {U : Type} {labels : LabelIso U U} (data : ElectionMAlternatingMarkedPartition labels) :
    PartitionSaturated data.fst.val (electionMAlternatingPartitionPhysicalSupport data).val :=
  fun _a _b same=>Iff.of_eq (congrArg data.snd.val (Quotient.sound same))

theorem election_M_pair_ENTIRE_actual_squared_quotient_mark_IS_physical_C_SUPPORT_selection
    {U : Type} {labels : LabelIso U U} (data : ElectionMAlternatingMarkedPartition labels) :
    electionMPairedSquaredQuotientSelection data=equivariantPartitionBlockSelection
      (electionMPartitionSquaredEquivariant data.fst)
      (electionMAlternatingSupportSquareInvariant (electionMAlternatingPartitionPhysicalSupport data))
      (electionMPairedPhysicalSupportSaturated data) := by
  apply Subtype.ext
  funext C
  exact Quotient.inductionOn C (fun _=>rfl)

noncomputable def electionMPairedSelectedOrdinaryPhysicalCSectionLabels
    {U : Type} (vertices : FiniteListing U) {labels : LabelIso U U} (data : ElectionMAlternatingMarkedPartition labels) :
    LabelIso {family : ElectionMPairedSelectedOrdinarySection data // ∀ C,electionOriginalNetworkClosureTag
      (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (family.val C).val))=10}
      (ElectionOriginalParallelHomogeneousBranchSection false (electionMPairedPartitionExtract data).snd 10) := by
  let fiber:=fun selected : InvariantPredicate (equivariantPartitionBlockPermutation (electionMPartitionSquaredEquivariant data.fst))=>
    {family : EquivariantSection (invariantSubsetPermutation (equivariantPartitionBlockPermutation (electionMPartitionSquaredEquivariant data.fst)) selected)
      (fun C=>ElectionSPBranchSpineFiber data.fst.val C.val)
      (restrictedSectionStep (equivariantPartitionBlockPermutation (electionMPartitionSquaredEquivariant data.fst)) selected
        (ElectionSPBranchSpineFiber data.fst.val) (electionSPBranchSpineSectionStep false (electionMPartitionSquaredEquivariant data.fst))) //
      ∀ C,electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (family.val C).val))=10}
  let changeLabels:=electionDMarkedTypeEqualityLabels (congrArg fiber
    (election_M_pair_ENTIRE_actual_squared_quotient_mark_IS_physical_C_SUPPORT_selection data))
  exact changeLabels.trans (electionOriginalParallelRestrictedHomogeneousSectionLabels vertices
    (electionMPartitionSquaredEquivariant data.fst)
    (electionMAlternatingSupportSquareInvariant (electionMAlternatingPartitionPhysicalSupport data))
    (electionMPairedPhysicalSupportSaturated data) false 10).symm

noncomputable def electionMPairedTaggedExchangedPhysicalCSectionLabels
    {U : Type} (vertices : FiniteListing U) {labels : LabelIso U U} (data : ElectionMAlternatingMarkedPartition labels) :
    LabelIso (ElectionMPairedTaggedExchangedSection data)
      (ElectionOriginalParallelHomogeneousBranchSection false (electionMPairedPartitionExtract data).snd 10) := by
  let square:=electionMPairedSelectedSquareOrdinaryLabels vertices data
  let before:=fun family : ElectionMAlternatingSquaredSection (equivariantPartitionBlockPermutation data.fst) data.snd
      (ElectionSPBranchSpineFiber data.fst.val) (electionMPairedBranchStepLabels vertices data.fst)=>∀ C,
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (family.val C).val))=10
  let after:=fun family : ElectionMPairedSelectedOrdinarySection data=>∀ C,
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (family.val C).val))=10
  exact (electionMPairedTaggedExchangedSelectedCSquareLabels vertices data).trans
    ((markedSubtypeLabels square before after (fun _=>Iff.rfl)).trans (electionMPairedSelectedOrdinaryPhysicalCSectionLabels vertices data))

def electionMPairedPhysicalCAssemblyPackLabels {U : Type} (labels : LabelIso U U) :
    LabelIso (Sigma (fun data : ElectionMIndependentPairedPartition labels=>ElectionOriginalParallelHomogeneousBranchSection false data.snd 10))
      (ElectionMSourceIndependentPairedCAssembly labels) where
  forward data:=⟨data.fst.fst,⟨data.fst.snd,data.snd⟩⟩
  backward data:=⟨⟨data.fst,data.snd.fst⟩,data.snd.snd⟩
  left_inverse _:=rfl
  right_inverse _:=rfl

/-- BOTH complete original exchanged C/D assembly and independent
alternating physical C-support/WHOLE C-assembly inverse maps. ALL
actual children, partitions, monodromy and physical labels survive;
D is recovered from the actual single private/pole step. -/
noncomputable def electionMExchangedCDAssemblyIndependentWholePairedCLabels
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso (ElectionMSourceExchangedCDAssembly labels) (ElectionMSourceIndependentPairedCAssembly labels) :=
  (electionMExchangedCDAssemblyMarkedPhysicalPartitionLabels vertices labels).trans
    ((fiberwiseLabelIso (fun data=>electionMPairedTaggedExchangedPhysicalCSectionLabels vertices data)).trans
      ((dependentSigmaReindexLabels (electionMAlternatingMarkedPartitionIndependentPhysicalLabels labels)
        (fun data=>ElectionOriginalParallelHomogeneousBranchSection false data.snd 10)).trans (electionMPairedPhysicalCAssemblyPackLabels labels)))

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Every whole paired quotient has exactly TWO copies of its actual
selected C quotient, with no independently fixed-class assumption. -/
theorem election_M_pair_ENTIRE_actual_WHOLE_quotient_count_IS_TWO_physical_C_quotient_count
    {U : Type} (vertices : FiniteListing U) {labels : LabelIso U U} (data : ElectionMAlternatingMarkedPartition labels) :
    (quotientListing vertices data.fst.val).elements.length=
      2*(quotientListing (subtypeListing vertices (electionMPairedPartitionExtract data).fst.val)
        (electionMPairedPartitionExtract data).snd.val).elements.length := by
  let classes:=quotientListing vertices data.fst.val
  let chosen:=subtypeListing classes data.snd.val
  let opposite:=subtypeListing classes (fun C=>¬data.snd.val C)
  let next:=electionMAlternatingSupportNextLabels data.snd
  have sameSides:=bijection_listing_length chosen opposite next.forward next.backward next.left_inverse next.right_inverse
  have split:=subset_and_complement_size classes data.snd.val
  let square:=electionMPartitionSquaredEquivariant data.fst
  let support:=electionMAlternatingSupportSquareInvariant (electionMAlternatingPartitionPhysicalSupport data)
  let saturated:=electionMPairedPhysicalSupportSaturated data
  let base:=restrictedPartitionBlockLabels square support saturated
  let changeLabels:=electionDMarkedTypeEqualityLabels (congrArg
    (fun selected : InvariantPredicate (equivariantPartitionBlockPermutation square)=>{C // selected.val C})
    (election_M_pair_ENTIRE_actual_squared_quotient_mark_IS_physical_C_SUPPORT_selection data).symm)
  let iso:=base.trans changeLabels
  have sameC:=bijection_listing_length
    (quotientListing (subtypeListing vertices (electionMPairedPartitionExtract data).fst.val) (electionMPairedPartitionExtract data).snd.val)
    chosen iso.forward iso.backward iso.left_inverse iso.right_inverse
  change chosen.elements.length+opposite.elements.length=classes.elements.length at split
  change classes.elements.length=2*_
  omega

theorem election_M_pair_ENTIRE_exchanged_assembly_WHOLE_class_count_IS_TWO_independent_C_class_count
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (assembly : ElectionMSourceExchangedCDAssembly labels) :
    let allocation:=(electionMExchangedCDAssemblyIndependentWholePairedCLabels vertices labels).forward assembly
    (quotientListing vertices assembly.fst.val).elements.length=
      2*(quotientListing (subtypeListing vertices allocation.fst.val) allocation.snd.fst.val).elements.length :=
  election_M_pair_ENTIRE_actual_WHOLE_quotient_count_IS_TWO_physical_C_quotient_count vertices
    ((electionMExchangedCDAssemblyMarkedPhysicalPartitionLabels vertices labels).forward assembly).fst

abbrev ElectionMSourceIndependentPairedSCGraph {U : Type} (labels : LabelIso U U) :=
  Sigma (fun support : ElectionMAlternatingPhysicalSupport labels=>
    ElectionOriginalFixedSeriesResidualGraph
      (invariantSubsetPermutation (labels.trans labels) (electionMAlternatingSupportSquareInvariant support)) .c)

/-- BOTH actual TWO-child exchanged assembly and independent WHOLE
original S-C graph inverses, on every alternating physical support and
its actual squared private permutation. -/
noncomputable def electionMExchangedTwoCDAssemblyIndependentWholeSCGraphLabels
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso {assembly : ElectionMSourceExchangedCDAssembly labels // (quotientListing vertices assembly.fst.val).elements.length=2}
      (ElectionMSourceIndependentPairedSCGraph labels) := by
  let whole:=electionMExchangedCDAssemblyIndependentWholePairedCLabels vertices labels
  let before:=fun assembly : ElectionMSourceExchangedCDAssembly labels=>(quotientListing vertices assembly.fst.val).elements.length=2
  let after:=fun allocation : ElectionMSourceIndependentPairedCAssembly labels=>
    ∃ C : Quotient allocation.snd.fst.val,∀ D : Quotient allocation.snd.fst.val,D=C
  have compatible assembly : after (whole.forward assembly) ↔ before assembly := by
    have counted:=election_M_pair_ENTIRE_exchanged_assembly_WHOLE_class_count_IS_TWO_independent_C_class_count vertices labels assembly
    have single:=election_M_source_ENTIRE_listing_count_ONE_IFF_actual_single_class
      (quotientListing (subtypeListing vertices (whole.forward assembly).fst.val) (whole.forward assembly).snd.fst.val)
    change _=2*(quotientListing (subtypeListing vertices (whole.forward assembly).fst.val) (whole.forward assembly).snd.fst.val).elements.length at counted
    exact single.symm.trans (by change _=1 ↔ _=2;omega)
  let refined:=markedSubtypeLabels whole before after compatible
  let regroup : LabelIso {allocation : ElectionMSourceIndependentPairedCAssembly labels // after allocation}
      (Sigma (fun support : ElectionMAlternatingPhysicalSupport labels=>ElectionMSourceSingleNativeTagAssembly 10
        (invariantSubsetPermutation (labels.trans labels) (electionMAlternatingSupportSquareInvariant support)))) := {
    forward allocation:=⟨allocation.val.fst,⟨allocation.val.snd,allocation.property⟩⟩
    backward allocation:=⟨⟨allocation.fst,allocation.snd.val⟩,allocation.snd.property⟩
    left_inverse _:=rfl
    right_inverse _:=rfl
  }
  exact refined.trans (regroup.trans (fiberwiseLabelIso (fun support=>
    electionMSourceSingleNativeTagAssemblyWholeResidualGraphLabels true (subtypeListing vertices support.val)
      (invariantSubsetPermutation (labels.trans labels) (electionMAlternatingSupportSquareInvariant support)))))

noncomputable def electionMAlternatingPhysicalSupportListing {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    FiniteListing (ElectionMAlternatingPhysicalSupport labels) :=
  subtypeListing (predicateListing vertices.elements vertices.complete) (fun selected=>∀ v,selected (labels.forward v) ↔ ¬selected v)

noncomputable def electionMPairedWholeCAssemblyPhysicalSupportSum {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) : Nat :=
  ((electionMAlternatingPhysicalSupportListing vertices labels).elements.map (fun support=>
    (electionOriginalParallelPhysicalCAssemblyListing (subtypeListing vertices support.val)
      (invariantSubsetPermutation (labels.trans labels) (electionMAlternatingSupportSquareInvariant support))).elements.length)).sum

noncomputable def electionMPairedWholeSCGraphPhysicalSupportSum {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) : Nat :=
  ((electionMAlternatingPhysicalSupportListing vertices labels).elements.map (fun support=>
    (electionOriginalFixedSeriesResidualGraphListing (subtypeListing vertices support.val)
      (invariantSubsetPermutation (labels.trans labels) (electionMAlternatingSupportSquareInvariant support)) .c).elements.length)).sum

/-- ALL actual alternating supports and their complete whole original
C assemblies count the ENTIRE exchanged C/D assembly population. -/
theorem election_M_pair_ENTIRE_exchanged_CD_ASSEMBLY_count_IS_ALL_alternating_SUPPORTS_WHOLE_C_ASSEMBLY_sum_ALL_LISTINGS
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U)
    (assemblies : FiniteListing (ElectionMSourceExchangedCDAssembly labels))
    (supports : FiniteListing (ElectionMAlternatingPhysicalSupport labels))
    (cells : ∀ support : ElectionMAlternatingPhysicalSupport labels,FiniteListing
      (ElectionOriginalParallelPhysicalCAssembly (invariantSubsetPermutation (labels.trans labels) (electionMAlternatingSupportSquareInvariant support)))) :
    assemblies.elements.length=(supports.elements.map (fun support=>(cells support).elements.length)).sum := by
  let iso:=electionMExchangedCDAssemblyIndependentWholePairedCLabels vertices labels
  have counted:=bijection_listing_length assemblies (sigmaListing supports cells) iso.forward iso.backward iso.left_inverse iso.right_inverse
  exact counted.trans (listSigma_length supports.elements (fun support=>(cells support).elements))

theorem election_M_pair_ENTIRE_exchanged_CD_ASSEMBLY_count_IS_ALL_alternating_SUPPORTS_WHOLE_C_ASSEMBLY_sum
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    (electionMSourceExchangedCDAssemblyListing vertices labels).elements.length=electionMPairedWholeCAssemblyPhysicalSupportSum vertices labels :=
  election_M_pair_ENTIRE_exchanged_CD_ASSEMBLY_count_IS_ALL_alternating_SUPPORTS_WHOLE_C_ASSEMBLY_sum_ALL_LISTINGS vertices labels
    (electionMSourceExchangedCDAssemblyListing vertices labels) (electionMAlternatingPhysicalSupportListing vertices labels)
    (fun support=>electionOriginalParallelPhysicalCAssemblyListing (subtypeListing vertices support.val)
      (invariantSubsetPermutation (labels.trans labels) (electionMAlternatingSupportSquareInvariant support)))

theorem election_M_pair_ENTIRE_actual_TWO_child_exchanged_CD_count_IS_ALL_alternating_SUPPORTS_WHOLE_original_SC_GRAPH_sum_ALL_LISTINGS
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U)
    (assemblies : FiniteListing {assembly : ElectionMSourceExchangedCDAssembly labels // (quotientListing vertices assembly.fst.val).elements.length=2})
    (supports : FiniteListing (ElectionMAlternatingPhysicalSupport labels))
    (graphs : ∀ support : ElectionMAlternatingPhysicalSupport labels,FiniteListing
      (ElectionOriginalFixedSeriesResidualGraph (invariantSubsetPermutation (labels.trans labels) (electionMAlternatingSupportSquareInvariant support)) .c)) :
    assemblies.elements.length=(supports.elements.map (fun support=>(graphs support).elements.length)).sum := by
  let iso:=electionMExchangedTwoCDAssemblyIndependentWholeSCGraphLabels vertices labels
  have counted:=bijection_listing_length assemblies (sigmaListing supports graphs) iso.forward iso.backward iso.left_inverse iso.right_inverse
  exact counted.trans (listSigma_length supports.elements (fun support=>(graphs support).elements))

theorem election_M_pair_ENTIRE_actual_TWO_child_exchanged_CD_count_IS_ALL_alternating_SUPPORTS_WHOLE_original_SC_GRAPH_sum
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    (electionMSourceExchangedTwoCDAssemblyListing vertices labels).elements.length=electionMPairedWholeSCGraphPhysicalSupportSum vertices labels :=
  election_M_pair_ENTIRE_actual_TWO_child_exchanged_CD_count_IS_ALL_alternating_SUPPORTS_WHOLE_original_SC_GRAPH_sum_ALL_LISTINGS vertices labels
    (electionMSourceExchangedTwoCDAssemblyListing vertices labels) (electionMAlternatingPhysicalSupportListing vertices labels)
    (fun support=>electionOriginalFixedSeriesResidualGraphListing (subtypeListing vertices support.val)
      (invariantSubsetPermutation (labels.trans labels) (electionMAlternatingSupportSquareInvariant support)) .c)

/-- The ENTIRE original exchanged M graph count joins the genuine
independent physical paired C-assembly/S-C GRAPH stocks, with TWO
literal units, every actual support, and its squared monodromy. -/
theorem election_M_pair_ENTIRE_original_WHOLE_exchanged_M_GRAPH_count_PLUS_TWO_literal_ONE_PLUS_paired_SC_EQUALS_TWO_paired_C_assemblies
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    (electionRMTOriginalMarkedMFixedGraphListing vertices labels true).elements.length+
      2*electionOriginalBarePoleUnitCount vertices+electionMPairedWholeSCGraphPhysicalSupportSum vertices labels=
      2*electionMPairedWholeCAssemblyPhysicalSupportSum vertices labels := by
  have counted:=election_M_exchanged_ENTIRE_original_WHOLE_M_GRAPH_PLUS_TWO_original_UNIT_PLUS_ONE_two_child_IS_TWO_complete_CD_assemblies vertices labels
  rw [election_M_pair_ENTIRE_exchanged_CD_ASSEMBLY_count_IS_ALL_alternating_SUPPORTS_WHOLE_C_ASSEMBLY_sum,
    election_M_pair_ENTIRE_actual_TWO_child_exchanged_CD_count_IS_ALL_alternating_SUPPORTS_WHOLE_original_SC_GRAPH_sum] at counted
  exact counted

/-- The entire physical paired allocation reads the original child
C membership at EVERY actual vertex, without a supplied stock mark. -/
theorem election_M_pair_ENTIRE_complete_paired_C_allocation_EVERY_physical_vertex_IS_original_C_child
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (assembly : ElectionMSourceExchangedCDAssembly labels) (v : U) :
    ((electionMExchangedCDAssemblyIndependentWholePairedCLabels vertices labels).forward assembly).fst.val v ↔
      electionMSourceExchangedCDChildTag assembly (Quotient.mk assembly.fst.val v)=10 := Iff.rfl

/-- Every independently supplied paired C stock is recovered with
its exact original physical C membership by the reverse map. -/
theorem election_M_pair_ENTIRE_EVERY_independent_paired_C_stock_RECOVERED_original_C_child_IFF_actual_membership
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (allocation : ElectionMSourceIndependentPairedCAssembly labels) (v : U) :
    let assembly:=(electionMExchangedCDAssemblyIndependentWholePairedCLabels vertices labels).backward allocation
    electionMSourceExchangedCDChildTag assembly (Quotient.mk assembly.fst.val v)=10 ↔ allocation.fst.val v := by
  let iso:=electionMExchangedCDAssemblyIndependentWholePairedCLabels vertices labels
  have coordinates:=election_M_pair_ENTIRE_complete_paired_C_allocation_EVERY_physical_vertex_IS_original_C_child vertices labels (iso.backward allocation) v
  rw [iso.right_inverse allocation] at coordinates
  exact coordinates.symm

/-- The genuine paired WHOLE S-C graph correction likewise retains
exact original C membership at EVERY physical vertex. -/
theorem election_M_pair_ENTIRE_paired_WHOLE_SC_GRAPH_allocation_EVERY_physical_vertex_IS_original_C_child
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U)
    (assembly : {assembly : ElectionMSourceExchangedCDAssembly labels // (quotientListing vertices assembly.fst.val).elements.length=2}) (v : U) :
    ((electionMExchangedTwoCDAssemblyIndependentWholeSCGraphLabels vertices labels).forward assembly).fst.val v ↔
      electionMSourceExchangedCDChildTag assembly.val (Quotient.mk assembly.val.fst.val v)=10 := Iff.rfl

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- BOTH alternating actual support/equivariant TWO-cycle owner maps,
retaining every physical private vertex and the literal private step. -/
noncomputable def electionMPairedAlternatingSupportTwoCycleOwnerLabels
    {U : Type} (labels : LabelIso U U) :
    LabelIso (ElectionMAlternatingPhysicalSupport labels)
      (ElectionSPActualEquivariantFunction labels (cyclicPermutation 2 (by omega))) where
  forward support:=by
    refine ⟨fun v=>if support.val v then 0 else 1,?_⟩
    intro v
    by_cases selected : support.val v
    · have next : ¬support.val (labels.forward v):=fun h=>(support.property v).mp h selected
      simp only [ite_eq_left selected,ite_eq_right next]
      rfl
    · have next : support.val (labels.forward v):=(support.property v).mpr selected
      simp only [ite_eq_right selected,ite_eq_left next]
      rfl
  backward owner:=⟨fun v=>owner.val v=0,fun v=>by
    change owner.val (labels.forward v)=0 ↔ ¬owner.val v=0
    rw [owner.property v]
    rcases election_mso_series_ENTIRE_two_pole_cases (owner.val v) with zero|one
    · rw [zero]
      change (1 : Fin 2)=0 ↔ ¬(0 : Fin 2)=0
      simp
    · rw [one]
      change (0 : Fin 2)=0 ↔ ¬(1 : Fin 2)=0
      simp⟩
  left_inverse support:=by
    apply Subtype.ext
    funext v
    apply propext
    by_cases selected : support.val v <;> simp [selected]
  right_inverse owner:=by
    apply Subtype.ext
    funext v
    rcases election_mso_series_ENTIRE_two_pole_cases (owner.val v) with zero|one
    · simp [zero]
    · simp [one]

/-- Every original alternating support is one actual phase per
original source cycle; odd periods contribute ZERO at EVERY order. -/
theorem election_M_pair_ENTIRE_ALL_alternating_physical_SUPPORT_count_IS_exact_TWO_cycle_PHASE_power
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    (electionMAlternatingPhysicalSupportListing vertices labels).elements.length=
      if NumericCycleProfileDivisible (actualPermutationNumericProfile vertices labels) 2 then
        2^numericCycleProfileCycleCount (actualPermutationNumericProfile vertices labels) else 0 := by
  let target:=cyclicPermutation 2 (by omega)
  let supports:=electionMAlternatingPhysicalSupportListing vertices labels
  let owners:=electionRMTAllPhaseEquivariantOwnerListing vertices (finListing 2) labels target
  let iso:=electionMPairedAlternatingSupportTwoCycleOwnerLabels labels
  have counted:=bijection_listing_length supports owners iso.forward iso.backward iso.left_inverse iso.right_inverse
  let cycles:=permutationOrbitListing vertices labels
  let colors:=generalPiListing cycles (fun _=>permutationOrbitListing (finListing 2) target)
  let phase:=(cycles.elements.map (fun orbit=>if 2∣finiteOrbitPeriod vertices labels orbit then 2 else 0)).prod
  have ones {A : Type} (xs : List A) : (xs.map (fun _=>(1 : Nat))).sum=xs.length := by
    induction xs with
    | nil=>rfl
    | cons x xs ih=>simp only [List.map_cons,List.sum_cons,List.length_cons,ih];omega
  have grouped:=election_rmt_all_phase_histogram_ENTIRE_actual_owner_weighted_PHASE_COLOR_SUM vertices (finListing 2) labels target (fun _=>1)
  change (owners.elements.map (fun _=>(1 : Nat))).sum=_ at grouped
  rw [ones] at grouped
  have rows (assignment : PermutationOrbit labels→PermutationOrbit target) :
      ((cycles.elements.map (fun orbit=>electionRMTAllPhaseOwnerDivisorCoefficient (finListing 2) target
        (finiteOrbitPeriod vertices labels orbit) (assignment orbit))).prod*1)=phase := by
    rw [Nat.mul_one]
    apply congrArg List.prod
    apply List.map_congr_left
    intro orbit _
    unfold electionRMTAllPhaseOwnerDivisorCoefficient
    rw [election_block_adams_ENTIRE_cyclic_actual_orbit_PERIOD]
  have reindex:=weighted_sum_relabel colors unitListing (electionBlockCyclicColorAssignmentUnitLabels labels 2 (by omega))
    (fun assignment=>((cycles.elements.map (fun orbit=>electionRMTAllPhaseOwnerDivisorCoefficient (finListing 2) target
      (finiteOrbitPeriod vertices labels orbit) (assignment orbit))).prod*1)) (fun _=>phase) rows
  have single : (unitListing.elements.map (fun _=>phase)).sum=phase:=by change phase+0=phase;omega
  exact counted.trans (grouped.trans (reindex.trans (single.trans
    (election_block_adams_ENTIRE_actual_cyclic_PHASE_product_IS_divisor_POWER vertices labels
      (actualPermutationNumericProfile vertices labels) rfl 2))))

/-- Existence of an actual alternating physical support DERIVES
complete even cycle divisibility; it is not supplied as a premise. -/
theorem election_M_pair_ENTIRE_actual_alternating_support_DERIVES_ALL_original_cycle_lengths_EVEN
    {U : Type} (vertices : FiniteListing U) {labels : LabelIso U U} (support : ElectionMAlternatingPhysicalSupport labels) :
    NumericCycleProfileDivisible (actualPermutationNumericProfile vertices labels) 2 := by
  have positive:=List.length_pos_of_mem ((electionMAlternatingPhysicalSupportListing vertices labels).complete support)
  have count:=election_M_pair_ENTIRE_ALL_alternating_physical_SUPPORT_count_IS_exact_TWO_cycle_PHASE_power vertices labels
  by_cases divisible : NumericCycleProfileDivisible (actualPermutationNumericProfile vertices labels) 2
  · exact divisible
  · rw [ite_eq_right divisible] at count
    omega

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- EVERY actual alternating C stock under its squared private step
has the COMPLETE half-period inventory of the original permutation.
All natural lengths and the empty stock are retained. -/
theorem election_M_pair_ENTIRE_actual_selected_SQUARED_stock_PROFILE_IS_original_TWO_quotient
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (support : ElectionMAlternatingPhysicalSupport labels) :
    (actualPermutationNumericProfile (subtypeListing vertices support.val)
      (invariantSubsetPermutation (labels.trans labels) (electionMAlternatingSupportSquareInvariant support))).multiplicity=
      (numericCycleProfileQuotient (actualPermutationNumericProfile vertices labels) 2 (by omega)).multiplicity := by
  let target:=cyclicPermutation 2 (by omega)
  let owner:=(electionMPairedAlternatingSupportTwoCycleOwnerLabels labels).forward support
  have ownerZero (v : U) : owner.val v=0 ↔ support.val v:=by
    change (if support.val v then (0 : Fin 2) else 1)=0 ↔ support.val v
    by_cases chosen : support.val v <;> simp [chosen]
  let fiberLabels : LabelIso {v // support.val v} (ElectionSPActualFunctionFiber labels target owner 0):={
    forward v:=⟨v.val,(ownerZero v.val).mpr v.property⟩
    backward v:=⟨v.val,(ownerZero v.val).mp v.property⟩
    left_inverse _:=rfl
    right_inverse _:=rfl
  }
  let orbit:=permutationOrbitOf target (0 : Fin 2)
  have period : finiteOrbitPeriod (finListing 2) target orbit=2:=election_block_adams_ENTIRE_cyclic_actual_orbit_PERIOD 2 (by omega) orbit
  have exactTarget:=election_sp_actual_return_ENTIRE_EVERY_physical_vertex_original_exact_period (finListing 2) target (0 : Fin 2)
  change ExactPermutationPeriod target 0 (finiteOrbitPeriod (finListing 2) target orbit) at exactTarget
  have returned:=election_block_tree_profiles_ENTIRE_actual_private_return_IS_unrestricted_column vertices (finListing 2) labels target owner orbit 0 rfl exactTarget
  let actualReturn:=electionSPActualFunctionFiberReturn labels target owner 0 (finiteOrbitPeriod (finListing 2) target orbit) exactTarget.2.1
  have commutes (v : {v // support.val v}) :
      fiberLabels.forward ((invariantSubsetPermutation (labels.trans labels) (electionMAlternatingSupportSquareInvariant support)).forward v)=
        actualReturn.forward (fiberLabels.forward v) := by
    apply Subtype.ext
    change labels.forward (labels.forward v.val)=(labels.power (finiteOrbitPeriod (finListing 2) target orbit)).forward v.val
    rw [period]
    simp only [label_power_succ_apply]
    rfl
  have inventory:=permutation_orbit_inventory_relabel (subtypeListing vertices support.val)
    (electionSPActualFunctionFiberListing vertices labels target owner 0) fiberLabels
    (invariantSubsetPermutation (labels.trans labels) (electionMAlternatingSupportSquareInvariant support)) actualReturn commutes
  let colors:=fun orbit : PermutationOrbit labels=>electionSPActualOwnerPhaseOrbitObservation target (finiteOrbitPeriod vertices labels orbit)
    (((electionSPActualCycleFunctionPhaseLabels vertices labels target).forward owner) orbit)
  have matrixSame : electionSPActualOwnerHistogramMatrix vertices labels target owner=electionRMTAllPhaseOwnerColorMatrix vertices labels target colors:=
    election_rmt_all_phase_histogram_ENTIRE_actual_owner_phase_observation_matrix vertices labels target owner
  rw [matrixSame] at returned
  have column:=election_block_adams_ENTIRE_cyclic_color_SOURCE_column_ALL_lengths vertices labels (actualPermutationNumericProfile vertices labels) rfl 2 (by omega) colors orbit
  exact inventory.trans (returned.trans column)

/-- Any proved inventory-invariant original counter is constant over
ALL alternating support choices after the actual squared return. -/
theorem election_M_pair_ENTIRE_ALL_alternating_support_numeric_STOCK_sum_IS_actual_TWO_phase_power_times_original_quotient
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U)
    (evaluate : NumericCycleProfile→Nat) (invariant : ∀ a b,a.multiplicity=b.multiplicity→evaluate a=evaluate b) :
    ((electionMAlternatingPhysicalSupportListing vertices labels).elements.map (fun support=>evaluate
      (actualPermutationNumericProfile (subtypeListing vertices support.val)
        (invariantSubsetPermutation (labels.trans labels) (electionMAlternatingSupportSquareInvariant support))))).sum=
      (if NumericCycleProfileDivisible (actualPermutationNumericProfile vertices labels) 2 then
        2^numericCycleProfileCycleCount (actualPermutationNumericProfile vertices labels) else 0)*
        evaluate (numericCycleProfileQuotient (actualPermutationNumericProfile vertices labels) 2 (by omega)) := by
  let supports:=electionMAlternatingPhysicalSupportListing vertices labels
  let quotient:=numericCycleProfileQuotient (actualPermutationNumericProfile vertices labels) 2 (by omega)
  have rows (support : ElectionMAlternatingPhysicalSupport labels) :
      evaluate (actualPermutationNumericProfile (subtypeListing vertices support.val)
        (invariantSubsetPermutation (labels.trans labels) (electionMAlternatingSupportSquareInvariant support)))=evaluate quotient:=
    invariant _ _ (election_M_pair_ENTIRE_actual_selected_SQUARED_stock_PROFILE_IS_original_TWO_quotient vertices labels support)
  have constant (xs : List (ElectionMAlternatingPhysicalSupport labels)) : (xs.map (fun _=>evaluate quotient)).sum=xs.length*evaluate quotient := by
    induction xs with
    | nil=>simp only [List.map_nil,List.sum_nil,List.length_nil,Nat.zero_mul]
    | cons x xs ih=>simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.add_mul,Nat.one_mul];omega
  have changed:=congrArg List.sum (List.map_congr_left (l:=supports.elements) (fun support _=>rows support))
  exact changed.trans ((constant supports.elements).trans (congrArg (fun n : Nat=>n*evaluate quotient)
    (election_M_pair_ENTIRE_ALL_alternating_physical_SUPPORT_count_IS_exact_TWO_cycle_PHASE_power vertices labels)))

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Complete paired physical phases cancel exactly the FULL original
centralizer dilation, including the actual empty inventory. -/
theorem election_M_pair_ENTIRE_ALL_alternating_numeric_STOCK_sum_FULL_centralizer_IS_TWO_quotient_coefficient
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U)
    (evaluate : NumericCycleProfile→Nat) (invariant : ∀ a b,a.multiplicity=b.multiplicity→evaluate a=evaluate b) :
    mkRat (((electionMAlternatingPhysicalSupportListing vertices labels).elements.map (fun support=>evaluate
      (actualPermutationNumericProfile (subtypeListing vertices support.val)
        (invariantSubsetPermutation (labels.trans labels) (electionMAlternatingSupportSquareInvariant support))))).sum : Int)
      (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels))=
      if NumericCycleProfileDivisible (actualPermutationNumericProfile vertices labels) 2 then
        mkRat (evaluate (numericCycleProfileQuotient (actualPermutationNumericProfile vertices labels) 2 (by omega)) : Int)
          (numericCycleCentralizerFactor (numericCycleProfileQuotient (actualPermutationNumericProfile vertices labels) 2 (by omega))) else 0 := by
  rw [election_M_pair_ENTIRE_ALL_alternating_support_numeric_STOCK_sum_IS_actual_TWO_phase_power_times_original_quotient vertices labels evaluate invariant]
  by_cases divisible : NumericCycleProfileDivisible (actualPermutationNumericProfile vertices labels) 2
  · rw [ite_eq_left divisible,ite_eq_left divisible,
      election_block_adams_ENTIRE_ALL_profiles_FULL_centralizer_quotient_dilation (actualPermutationNumericProfile vertices labels) 1 divisible,
      Int.natCast_mul]
    exact Rat.mkRat_mul_left (Nat.ne_of_gt (Nat.pow_pos (by omega)))
  · rw [ite_eq_right divisible,ite_eq_right divisible,Nat.zero_mul,Int.natCast_zero,Rat.zero_mkRat]

/-- Actual sparse Adams TWO has precisely the COMPLETE paired
physical-support coefficient for every proved inventory counter. -/
theorem election_M_pair_ENTIRE_literal_Adams_TWO_getter_IS_ALL_alternating_numeric_STOCK_sum
    (bound : Nat) (evaluate : NumericCycleProfile→Nat) (invariant : ∀ a b,a.multiplicity=b.multiplicity→evaluate a=evaluate b)
    (table : ElectionRationalCycleTable) (unique : electionRationalCycleUnique table)
    (getters : ∀ profile,numericCycleProfileWeight profile≤bound→electionRationalCycleGet table (unrestrictedCycleProfileWord profile)=
      mkRat (evaluate profile : Int) (numericCycleCentralizerFactor profile))
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (within : vertices.elements.length≤bound) :
    electionRationalCycleGet (electionRationalCycleAdams bound table 2)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels))=
      mkRat (((electionMAlternatingPhysicalSupportListing vertices labels).elements.map (fun support=>evaluate
        (actualPermutationNumericProfile (subtypeListing vertices support.val)
          (invariantSubsetPermutation (labels.trans labels) (electionMAlternatingSupportSquareInvariant support))))).sum : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels)) := by
  let profile:=actualPermutationNumericProfile vertices labels
  have bounded : numericCycleProfileWeight profile≤bound:=by rw [actual_permutation_numeric_profile_weight];exact within
  have wordBound : (unrestrictedCycleProfileWord profile).sum≤bound:=by rw [unrestricted_profile_word_weight];exact bounded
  rw [election_M_pair_ENTIRE_ALL_alternating_numeric_STOCK_sum_FULL_centralizer_IS_TWO_quotient_coefficient vertices labels evaluate invariant,
    election_rational_cycle_ENTIRE_Adams_FULL_get bound table unique 2 (by omega) _ (ggf_profile_word_ordered profile)]
  by_cases divisible : NumericCycleProfileDivisible profile 2
  · have wordDivides:=standalone_unlabeled_profile_word_divisible profile 2 divisible
    have quotientBound : numericCycleProfileWeight (numericCycleProfileQuotient profile 2 (by omega))≤bound:=by
      rw [log_ci_divisible_quotient_weight profile 2 (by omega) divisible]
      exact Nat.le_trans (Nat.div_le_self _ _) bounded
    rw [ite_eq_left divisible,ite_eq_left ⟨wordBound,wordDivides⟩,
      standalone_unlabeled_quotient_word_native profile 2 (by omega) divisible,getters _ quotientBound]
  · have notWord : ¬(∀ size,size∈unrestrictedCycleProfileWord profile→2∣size):=by
      intro all
      apply divisible
      intro index occupied
      exact all index.val (List.count_pos_iff.mp ((unrestricted_profile_word_multiplicity profile index.val).symm ▸ occupied))
    rw [ite_eq_right divisible,ite_eq_right (fun both=>notWord both.2)]

theorem election_M_pair_ENTIRE_actual_paired_WHOLE_C_assembly_sum_IS_genuine_numeric_D_assembly_support_sum
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    electionMPairedWholeCAssemblyPhysicalSupportSum vertices labels=
      ((electionMAlternatingPhysicalSupportListing vertices labels).elements.map (fun support=>electionOriginalNumericDAssemblyCount
        (actualPermutationNumericProfile (subtypeListing vertices support.val)
          (invariantSubsetPermutation (labels.trans labels) (electionMAlternatingSupportSquareInvariant support))))).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro support _
  exact (election_C_assembly_ENTIRE_original_PHYSICAL_C_GRAPH_count_EQUALS_D (subtypeListing vertices support.val)
    (invariantSubsetPermutation (labels.trans labels) (electionMAlternatingSupportSquareInvariant support))).trans
    (election_parallel_numeric_D_ENTIRE_original_physical_FULL_D_ASSEMBLY_count_IS_actual_numeric_PROFILE
      (subtypeListing vertices support.val) (invariantSubsetPermutation (labels.trans labels) (electionMAlternatingSupportSquareInvariant support)))

theorem election_M_pair_ENTIRE_actual_paired_WHOLE_SC_GRAPH_sum_IS_genuine_UNFUELLED_SC_support_sum
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    electionMPairedWholeSCGraphPhysicalSupportSum vertices labels=
      ((electionMAlternatingPhysicalSupportListing vertices labels).elements.map (fun support=>electionOriginalNumericSResidualSourceEvaluator .c
        (actualPermutationNumericProfile (subtypeListing vertices support.val)
          (invariantSubsetPermutation (labels.trans labels) (electionMAlternatingSupportSquareInvariant support))))).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro support _
  exact election_S_residual_source_ENTIRE_ALL_original_PHYSICAL_fixed_S_GRAPH_counts_IS_genuine_UNFUELLED_SOURCE
    (subtypeListing vertices support.val) (invariantSubsetPermutation (labels.trans labels) (electionMAlternatingSupportSquareInvariant support)) .c

/-- Literal Adams TWO of the GENUINE MC counts ALL actual exchanged
C/D assemblies with FULL z, on EVERY original physical stock/action. -/
theorem election_M_pair_ENTIRE_genuine_MC_Adams_TWO_getter_COUNTS_original_WHOLE_exchanged_CD_assemblies
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (bound : Nat) (within : vertices.elements.length≤bound) :
    electionRationalCycleGet (electionRationalCycleAdams bound (electionOriginalMCScalarSourceIndex bound) 2)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels))=
      mkRat ((electionMSourceExchangedCDAssemblyListing vertices labels).elements.length : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels)) := by
  rw [election_M_pair_ENTIRE_exchanged_CD_ASSEMBLY_count_IS_ALL_alternating_SUPPORTS_WHOLE_C_ASSEMBLY_sum,
    election_M_pair_ENTIRE_actual_paired_WHOLE_C_assembly_sum_IS_genuine_numeric_D_assembly_support_sum]
  apply election_M_pair_ENTIRE_literal_Adams_TWO_getter_IS_ALL_alternating_numeric_STOCK_sum bound electionOriginalNumericDAssemblyCount
    election_parallel_numeric_D_ENTIRE_actual_FULL_D_count_PROFILE_inventory_invariant _ (election_rational_cycle_ENTIRE_literal_exp0_unique bound _) _ vertices labels within
  intro profile fits
  change electionRationalCycleGet (electionOriginalMCScalarSourceIndex bound) (unrestrictedCycleProfileWord profile)=_
  rw [(election_BC_mirror_ENTIRE_literal_MC_AND_k_ONE_marked_MC_EQUAL_MD bound).1]
  exact election_P_A_scalar_ENTIRE_literal_MD_source_ALL_original_D_ASSEMBLY_coefficient bound profile fits

/-- Literal Adams TWO of the GENUINE S-C counts the entire actual
TWO-child correction, with no separately fixed-child approximation. -/
theorem election_M_pair_ENTIRE_genuine_SC_Adams_TWO_getter_COUNTS_original_TWO_child_exchanged_CD_assemblies
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (bound : Nat) (within : vertices.elements.length≤bound) :
    electionRationalCycleGet (electionRationalCycleAdams bound
      (electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator .c)) 2)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels))=
      mkRat ((electionMSourceExchangedTwoCDAssemblyListing vertices labels).elements.length : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels)) := by
  rw [election_M_pair_ENTIRE_actual_TWO_child_exchanged_CD_count_IS_ALL_alternating_SUPPORTS_WHOLE_original_SC_GRAPH_sum,
    election_M_pair_ENTIRE_actual_paired_WHOLE_SC_GRAPH_sum_IS_genuine_UNFUELLED_SC_support_sum]
  apply election_M_pair_ENTIRE_literal_Adams_TWO_getter_IS_ALL_alternating_numeric_STOCK_sum bound
    (electionOriginalNumericSResidualSourceEvaluator .c)
    (election_S_residual_source_ENTIRE_ALL_genuine_UNFUELLED_getters_PROFILE_inventory_invariant .c) _
    (election_rmt_sparse_ENTIRE_native_component_unique bound _) _ vertices labels within
  intro profile fits
  rw [election_rmt_sparse_ENTIRE_native_component_ALL_profile_getter bound _
    (election_S_residual_source_ENTIRE_ALL_genuine_UNFUELLED_getters_PROFILE_inventory_invariant .c),ite_eq_left fits]

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Genuine paired BODY H: the actual scalar MSET of genuine S-C
at Adams TWO. It has the same complete finite exponent/exp0 semantics
as Adams TWO of genuine MC by the protected source operation laws. -/
noncomputable def electionMOriginalPairedHBodySourceIndex (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleMset bound (electionRationalCycleAdams bound
    (electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator .c)) 2)

/-- Genuine source onepair retains BOTH actual C and D operands
at the SAME two-level read, before the literal factor minus one half. -/
noncomputable def electionMOriginalOnePairBodySourceIndex (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleAdd bound [
    electionRationalCycleAdams bound (electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator .c)) 2,
    electionRationalCycleAdams bound (electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator .d)) 2]

noncomputable def electionMOriginalBarPMBodySourceIndex (bound : Nat) : ElectionRationalCycleTable :=
  electionAVSourceBlockBarPM bound (electionMOriginalPairedHBodySourceIndex bound) (electionMOriginalOnePairBodySourceIndex bound)

theorem election_M_pair_ENTIRE_genuine_H_BODY_getter_COUNTS_original_WHOLE_exchanged_CD_assemblies
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (bound : Nat) (within : vertices.elements.length≤bound) :
    electionRationalCycleGet (electionMOriginalPairedHBodySourceIndex bound)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels))=
      mkRat ((electionMSourceExchangedCDAssemblyListing vertices labels).elements.length : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels)) := by
  have hUnique : electionRationalCycleUnique (electionMOriginalPairedHBodySourceIndex bound):=
    election_rational_cycle_ENTIRE_literal_exp0_unique bound _
  have same:=election_AV_network_genuine_ENTIRE_Adams_MSET_complete_observation bound 2 (by omega)
    (electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator .c))
    (fun word=>if word=unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels) then 1 else 0)
  change electionRationalCycleObservation (electionRationalCycleAdams bound (electionOriginalMCScalarSourceIndex bound) 2) _=
    electionRationalCycleObservation (electionMOriginalPairedHBodySourceIndex bound) _ at same
  have mcUnique : electionRationalCycleUnique (electionRationalCycleAdams bound (electionOriginalMCScalarSourceIndex bound) 2):=
    election_rational_cycle_ENTIRE_Adams_unique bound _ (election_rational_cycle_ENTIRE_literal_exp0_unique bound _) 2 (by omega)
  rw [election_rational_cycle_ENTIRE_observation_actual_get _ mcUnique,
    election_rational_cycle_ENTIRE_observation_actual_get _ hUnique] at same
  exact same.symm.trans (election_M_pair_ENTIRE_genuine_MC_Adams_TWO_getter_COUNTS_original_WHOLE_exchanged_CD_assemblies vertices labels bound within)

theorem election_M_pair_ENTIRE_genuine_onepair_BODY_getter_COUNTS_TWO_copies_of_original_TWO_child_exchanged_CD_assemblies
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (bound : Nat) (within : vertices.elements.length≤bound) :
    electionRationalCycleGet (electionMOriginalOnePairBodySourceIndex bound)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels))=
      2*mkRat ((electionMSourceExchangedTwoCDAssemblyListing vertices labels).elements.length : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels)) := by
  have ordinary : electionOriginalNumericSResidualSourceEvaluator .c=electionOriginalNumericSResidualSourceEvaluator .d:=
    funext election_BC_mirror_ENTIRE_genuine_original_C_D_UNFUELLED_SOURCE_getters_EQUAL
  have same : electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator .c)=
      electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator .d):=congrArg (electionRMTNativeIndexComponent bound) ordinary
  have unique : ∀ table,table∈[
      electionRationalCycleAdams bound (electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator .c)) 2,
      electionRationalCycleAdams bound (electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator .d)) 2]→electionRationalCycleUnique table := by
    intro table member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl <;> exact election_rational_cycle_ENTIRE_Adams_unique bound _ (election_rmt_sparse_ENTIRE_native_component_unique bound _) 2 (by omega)
  have fits : (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels)).sum≤bound:=by
    rw [unrestricted_profile_word_weight,actual_permutation_numeric_profile_weight];exact within
  change electionRationalCycleGet (electionRationalCycleAdd bound _) _=_
  rw [election_rational_cycle_ENTIRE_add_get bound _ unique,ite_eq_left fits]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
  rw [←same,election_M_pair_ENTIRE_genuine_SC_Adams_TWO_getter_COUNTS_original_TWO_child_exchanged_CD_assemblies vertices labels bound within]
  grind

/-- FULL original exchanged M population arithmetic normalizes to the
actual signed barPM source with TWO literal units and ONE paired S-C. -/
theorem election_M_pair_ENTIRE_original_exchanged_M_natural_count_NORMALIZES_to_literal_barPM
    (graphs unit pairs assemblies denominator : Nat) (nonzero : denominator≠0)
    (counted : graphs+2*unit+pairs=2*assemblies) :
    2*mkRat (assemblies : Int) denominator+(-2)*mkRat (unit : Int) denominator+
      (mkRat (-1) 2)*(2*mkRat (pairs : Int) denominator)=mkRat (graphs : Int) denominator := by
  have twice (n : Nat) : mkRat ((2 : Int)*(n : Int)) denominator=2*mkRat (n : Int) denominator:=by
    change _=mkRat 2 1*_
    rw [Rat.mkRat_mul_mkRat,Nat.one_mul]
  have equality:=congrArg (fun n : Nat=>mkRat (n : Int) denominator) counted
  simp only [Int.natCast_add,Int.natCast_mul,show ((2 : Nat) : Int)=(2 : Int) from rfl] at equality
  rw [mk_rat_common_den_add _ _ _ nonzero,mk_rat_common_den_add _ _ _ nonzero,twice,twice] at equality
  have half : mkRat (-1) 2*(2 : Rat)=(-1 : Rat):=by
    simpa using election_normalized_integer_ENTIRE_centralizer_cancel (-1) 2 (by omega)
  rw [←Rat.mul_assoc (mkRat (-1) 2) 2 _,half]
  grind

/-- The supplied literal barPM BODY expression counts the ENTIRE
original exchanged M graph stock, retaining the original graph domain,
all physical support/phase factors and FULL ordinary centralizer. -/
theorem election_M_pair_ENTIRE_literal_barPM_BODY_getter_COUNTS_original_WHOLE_exchanged_M_GRAPH
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (bound : Nat) (within : vertices.elements.length≤bound) :
    electionRationalCycleGet (electionMOriginalBarPMBodySourceIndex bound)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels))=
      mkRat ((electionRMTOriginalMarkedMFixedGraphListing vertices labels true).elements.length : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels)) := by
  let profile:=actualPermutationNumericProfile vertices labels
  have hUnique : electionRationalCycleUnique (electionMOriginalPairedHBodySourceIndex bound):=election_rational_cycle_ENTIRE_literal_exp0_unique bound _
  have pairUnique : electionRationalCycleUnique (electionMOriginalOnePairBodySourceIndex bound):=election_rational_cycle_ENTIRE_add_unique bound _
  have fits : (unrestrictedCycleProfileWord profile).sum≤bound:=by rw [unrestricted_profile_word_weight,actual_permutation_numeric_profile_weight];exact within
  have source:=election_P_D_ENTIRE_literal_THREE_scaled_SOURCE_getter bound (electionMOriginalPairedHBodySourceIndex bound)
    electionRationalCycleOne (electionMOriginalOnePairBodySourceIndex bound) 2 (-2) (mkRat (-1) 2)
    hUnique election_rational_cycle_ENTIRE_one_unique pairUnique (unrestrictedCycleProfileWord profile) fits
  change electionRationalCycleGet (electionMOriginalBarPMBodySourceIndex bound) _=_ at source
  have unitSame : electionOriginalBarePoleUnitCount (numericCycleProfileVertexListing profile)=electionOriginalBarePoleUnitCount vertices:=by
    unfold electionOriginalBarePoleUnitCount
    rw [numeric_cycle_profile_vertex_weight,actual_permutation_numeric_profile_weight]
  have unit:=election_P_D_ENTIRE_actual_BARE_UNIT_normalization_IS_literal_SOURCE_ONE profile
  rw [unitSame] at unit
  rw [election_M_pair_ENTIRE_genuine_H_BODY_getter_COUNTS_original_WHOLE_exchanged_CD_assemblies vertices labels bound within,
    unit,election_M_pair_ENTIRE_genuine_onepair_BODY_getter_COUNTS_TWO_copies_of_original_TWO_child_exchanged_CD_assemblies vertices labels bound within] at source
  exact source.trans (election_M_pair_ENTIRE_original_exchanged_M_natural_count_NORMALIZES_to_literal_barPM _ _ _ _ _
    (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive profile))
    (election_M_exchanged_ENTIRE_original_WHOLE_M_GRAPH_PLUS_TWO_original_UNIT_PLUS_ONE_two_child_IS_TWO_complete_CD_assemblies vertices labels))

/-- EVERY cutoff, including ZERO and overflow, has the exact complete
original exchanged M BODY graph getter. -/
theorem election_M_pair_ENTIRE_literal_barPM_BODY_COUNTS_original_WHOLE_exchanged_M_GRAPH_EVERY_N
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (bound : Nat) :
    electionRationalCycleGet (electionMOriginalBarPMBodySourceIndex bound)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels))=
      if vertices.elements.length≤bound then mkRat ((electionRMTOriginalMarkedMFixedGraphListing vertices labels true).elements.length : Int)
        (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels)) else 0 := by
  by_cases within : vertices.elements.length≤bound
  · exact (election_M_pair_ENTIRE_literal_barPM_BODY_getter_COUNTS_original_WHOLE_exchanged_M_GRAPH vertices labels bound within).trans (ite_eq_left within).symm
  · have unique : electionRationalCycleUnique (electionMOriginalBarPMBodySourceIndex bound):=election_rational_cycle_ENTIRE_add_unique bound _
    have bounded : ElectionRationalCycleBounded bound (electionMOriginalBarPMBodySourceIndex bound):=election_rational_cycle_ENTIRE_clean_bounded bound _
    have outside : bound<(unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels)).sum:=by
      rw [unrestricted_profile_word_weight,actual_permutation_numeric_profile_weight];omega
    exact (election_BC_mirror_ENTIRE_BOUNDED_source_GETTER_above_cutoff_ZERO bound _ unique bounded _ outside).trans (ite_eq_right within).symm

theorem election_M_pair_ENTIRE_literal_barPM_BODY_native_INTEGER_IS_original_WHOLE_exchanged_M_GRAPH_count_EVERY_N
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) (bound : Nat) :
    (electionRationalCycleGet (electionMOriginalBarPMBodySourceIndex bound)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices labels))*
      (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices labels) : Rat)).floor.toNat=
      if vertices.elements.length≤bound then (electionRMTOriginalMarkedMFixedGraphListing vertices labels true).elements.length else 0 := by
  rw [election_M_pair_ENTIRE_literal_barPM_BODY_COUNTS_original_WHOLE_exchanged_M_GRAPH_EVERY_N]
  by_cases within : vertices.elements.length≤bound
  · simp only [ite_eq_left within]
    rw [election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),Rat.floor_intCast,Int.toNat_natCast]
  · simp only [ite_eq_right within,Rat.zero_mul]
    rfl

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The literal reciprocal keeps the paired divisor TWO times k. -/
theorem election_M_pair_ENTIRE_actual_TWO_K_weight_times_TWO_IS_original_K_weight
    (period : Nat) (_positive : 0<period) :
    mkRat 1 (2*period)*(2 : Rat)=mkRat 1 period := by
  change mkRat 1 (2*period)*mkRat 2 1=mkRat 1 period
  rw [Rat.mkRat_mul_mkRat,Nat.mul_one,Int.one_mul]
  exact Rat.mkRat_mul_left (a:=2) (d:=period) (n:=1) (by omega)

/-- No Adams word at period greater than ONE has a p1 input. -/
theorem election_M_pair_ENTIRE_actual_Adams_period_above_ONE_first_input_filter_keeps_ALL_WORDS
    (bound period : Nat) (larger : 1<period) (table : ElectionRationalCycleTable) :
    ElectionAVNetworkWordSame (electionRMTLiteralFirstInputZero (electionRationalCycleAdams bound table period))
      (electionRationalCycleAdams bound table period) := by
  intro observe
  rw [election_rmt_sparse_ENTIRE_literal_FIRST_input_ZERO_observation,election_rational_cycle_ENTIRE_Adams_observation,
    election_rational_cycle_ENTIRE_Adams_observation]
  apply congrArg (electionRationalCycleObservation table)
  funext word
  have absent : ¬1∈electionPowerSumAdamsKey period word := by
    intro present
    obtain ⟨n,_,same⟩:=List.mem_map.mp present
    have divides : period∣1:=⟨n,by simpa only [Nat.mul_comm] using same.symm⟩
    have lower:=Nat.le_of_dvd (by omega : 0<1) divides
    omega
  simp only [ite_eq_right absent]

/-- The two actual C/D operands are retained until their complete
word equality and the literal TWO times k reciprocal are applied. -/
theorem election_M_pair_ENTIRE_literal_TWO_equal_SOURCE_operands_over_TWO_K_IS_one_over_K
    (bound period : Nat) (positive : 0<period) (table : ElectionRationalCycleTable)
    (bounded : ElectionRationalCycleBounded bound table) :
    ElectionAVNetworkWordSame
      (electionRationalCycleScale bound (electionRationalCycleAdd bound [table,table]) (mkRat 1 (2*period)))
      (electionRationalCycleScale bound table (mkRat 1 period)) := by
  intro observe
  rw [election_rational_cycle_ENTIRE_scale_bounded_observation bound _ (by unfold electionRationalCycleAdd; exact election_rational_cycle_ENTIRE_clean_bounded _ _),
    election_rational_cycle_ENTIRE_scale_bounded_observation bound table bounded,
    election_rational_cycle_ENTIRE_add_bounded_observation bound _ (by intro item member; simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at member; subst item; exact bounded)]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
  have twice : electionRationalCycleObservation table observe+electionRationalCycleObservation table observe=
      (2 : Rat)*electionRationalCycleObservation table observe:=by grind
  rw [twice,←Rat.mul_assoc,election_M_pair_ENTIRE_actual_TWO_K_weight_times_TWO_IS_original_K_weight period positive]

/-- Every partial state of the ACTUAL source paired loop follows
original completed-store reads at TWO times level times k, with the
literal reciprocal ONE over TWO times k. -/
theorem election_M_pair_ENTIRE_actual_SOURCE_paired_loop_ALL_partial_states_ARE_genuine_MSET_exponent
    (bound level : Nat) (positive : 0<level) (table : ElectionRationalCycleTable)
    (store : ElectionAVNetworkLevelStore ElectionAVSourceCycleDual)
    (domain : ElectionAVNetworkLevelStoreDomain bound 0 store)
    (inputs : ∀ key fields,1<key→store key=some fields→
      ElectionAVNetworkWordSame (fields.series .c).fst (electionRationalCycleAdams bound table key) ∧
      ElectionAVNetworkWordSame (fields.series .d).fst (electionRationalCycleAdams bound table key)) :
    ∀ steps,steps≤bound/(2*level)→∃ exponent,
      electionAVSourceBlockExponentRun bound .pair level store steps=some exponent ∧
      ElectionAVNetworkWordSame exponent
        (electionRationalCycleMsetExponentState bound (electionRationalCycleAdams bound table (2*level)) steps) := by
  intro steps
  induction steps with
  | zero=>intro _;exact ⟨[],rfl,fun _=>rfl⟩
  | succ steps ih=>
    intro within
    obtain ⟨previous,done,same⟩:=ih (by omega)
    have stridePositive : 0<2*level:=by omega
    have reached : 2*level*(steps+1)≤bound:=by
      simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le stridePositive).mp within
    obtain ⟨fields,read⟩:=(domain (2*level*(steps+1))).mpr ⟨Nat.mul_pos stridePositive (by omega),reached⟩
    have cols:=inputs _ fields (by have := Nat.mul_le_mul_left (2*level) (show 1≤steps+1 by omega); omega) read
    have operand:=election_AV_word_identification_ENTIRE_ADD_preserves_ALL_WORD_observations bound _ _ (.cons cols.1 (.cons cols.2 .nil))
    have scaled:=election_AV_word_identification_ENTIRE_SCALE_preserves_ALL_WORD_observations bound _ _ operand (mkRat 1 (2*(steps+1)))
    have reduced:=election_M_pair_ENTIRE_literal_TWO_equal_SOURCE_operands_over_TWO_K_IS_one_over_K bound (steps+1) (by omega)
      (electionRationalCycleAdams bound table (2*level*(steps+1))) (election_rational_cycle_ENTIRE_clean_bounded _ _)
    have composed : ElectionAVNetworkWordSame (electionRationalCycleAdams bound table (2*level*(steps+1)))
        (electionRationalCycleAdams bound (electionRationalCycleAdams bound table (2*level)) (steps+1)):=
      fun observe=>(election_rational_cycle_ENTIRE_Adams_composition_observation bound table (2*level) (steps+1) (by omega) observe).symm
    have finalTerm:=election_AV_word_identification_ENTIRE_SCALE_preserves_ALL_WORD_observations bound _ _ composed (mkRat 1 (steps+1))
    refine ⟨electionRationalCycleAdd bound [previous,electionRationalCycleScale bound (electionAVSourceBlockExponentOperand bound .pair fields) (mkRat 1 (2*(steps+1)))],?_,?_⟩
    · rw [electionAVSourceBlockExponentRun,done]
      change (some previous).bind (fun old=>(store (2*level*(steps+1))).bind (fun item=>some _))=some _
      rw [read];rfl
    · exact election_AV_word_identification_ENTIRE_ADD_preserves_ALL_WORD_observations bound _ _
        (.cons same (.cons (fun observe=>(scaled observe).trans ((reduced observe).trans (finalTerm observe))) .nil))

/-- The literal N divided by TWO times level endpoint is exact;
all omitted terms vanish from genuine positive graph support. -/
theorem election_M_pair_ENTIRE_actual_SOURCE_paired_loop_Exp0_IS_Adams_TWICE_level_genuine_MSET
    (bound level : Nat) (positive : 0<level) (table : ElectionRationalCycleTable)
    (contentPositive : ElectionRationalCycleMinimumDegree 1 table)
    (store : ElectionAVNetworkLevelStore ElectionAVSourceCycleDual)
    (domain : ElectionAVNetworkLevelStoreDomain bound 0 store)
    (inputs : ∀ key fields,1<key→store key=some fields→
      ElectionAVNetworkWordSame (fields.series .c).fst (electionRationalCycleAdams bound table key) ∧
      ElectionAVNetworkWordSame (fields.series .d).fst (electionRationalCycleAdams bound table key)) :
    ∃ exponent,electionAVSourceBlockExponentRun bound .pair level store (bound/(2*level))=some exponent ∧
      ElectionAVNetworkWordSame (electionRationalCycleExp0 bound exponent)
        (electionRationalCycleAdams bound (electionRationalCycleMset bound table) (2*level)) := by
  obtain ⟨exponent,done,same⟩:=election_M_pair_ENTIRE_actual_SOURCE_paired_loop_ALL_partial_states_ARE_genuine_MSET_exponent
    bound level positive table store domain inputs (bound/(2*level)) (Nat.le_refl _)
  refine ⟨exponent,done,?_⟩
  intro observe
  refine (election_rational_cycle_ENTIRE_exp0_observation_congr bound _ _ same observe).trans ?_
  refine (election_rational_cycle_ENTIRE_exp0_observation_congr bound _ _
    (election_AV_MD_source_ENTIRE_actual_N_DIV_D_ENDPOINT_equals_FULL_sparse_EXPONENT bound (2*level) (by omega) table contentPositive) observe).trans ?_
  exact (election_AV_network_genuine_ENTIRE_Adams_MSET_complete_observation bound (2*level) (by omega) table observe).symm

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Actual completed NETWORK reads supply the genuine rooted C/D
inputs used by the paired loop. The p1 filter is harmless because
EVERY reached paired level is strictly greater than ONE. -/
theorem election_M_pair_ENTIRE_actual_original_PROJECTED_NETWORK_reads_ABOVE_ONE_ARE_same_genuine_ROOTED_C_Adams
    (bound : Nat) (store : ElectionAVNetworkLevelStore ElectionAVSourceCycleDual)
    (graph : ElectionAVNetworkOriginalProjectedStoreModels bound store) :
    ∀ key fields,1<key→store key=some fields→
      ElectionAVNetworkWordSame (fields.series .c).fst
        (electionRationalCycleAdams bound (electionAVSourceGenuineSeriesDualPort bound .c).fst key) ∧
      ElectionAVNetworkWordSame (fields.series .d).fst
        (electionRationalCycleAdams bound (electionAVSourceGenuineSeriesDualPort bound .c).fst key) := by
  intro key fields larger read
  have cols:=(graph key fields read).2.2.1
  have first:=(cols .c).1
  have last:=(cols .d).1
  change ElectionAVNetworkWordSame (fields.series .c).fst
    (electionRMTLiteralFirstInputZero (electionRationalCycleAdams bound (electionAVSourceGenuineSeriesDualPort bound .c).fst key)) at first
  change ElectionAVNetworkWordSame (fields.series .d).fst
    (electionRMTLiteralFirstInputZero (electionRationalCycleAdams bound (electionAVSourceGenuineSeriesDualPort bound .d).fst key)) at last
  have mirror : (electionAVSourceGenuineSeriesDualPort bound .c).fst=(electionAVSourceGenuineSeriesDualPort bound .d).fst:=
    (election_network_PB_compose_ENTIRE_genuine_rooted_C_AND_HOLED_C_EQUAL_D bound).1
  rw [←mirror] at last
  have filter:=election_M_pair_ENTIRE_actual_Adams_period_above_ONE_first_input_filter_keeps_ALL_WORDS bound key larger (electionAVSourceGenuineSeriesDualPort bound .c).fst
  exact ⟨fun observe=>(first observe).trans (filter observe),fun observe=>(last observe).trans (filter observe)⟩

/-- The actual paired source loop on the original completed NETWORK
store has genuine rooted MSET output, at ALL positive levels and
cutoffs, retaining its original N divided by TWO times level endpoint. -/
theorem election_M_pair_ENTIRE_actual_original_NETWORK_SOURCE_paired_loop_EXP_IS_genuine_ROOTED_MC_Adams_TWICE_level
    (bound level : Nat) (positive : 0<level)
    (store : ElectionAVNetworkLevelStore ElectionAVSourceCycleDual)
    (domain : ElectionAVNetworkLevelStoreDomain bound 0 store)
    (graph : ElectionAVNetworkOriginalProjectedStoreModels bound store) :
    ∃ exponent,electionAVSourceBlockExponentRun bound .pair level store (bound/(2*level))=some exponent ∧
      ElectionAVNetworkWordSame (electionRationalCycleExp0 bound exponent)
        (electionRationalCycleAdams bound (electionRationalCycleMset bound (electionAVSourceGenuineSeriesDualPort bound .c).fst) (2*level)) :=
  election_M_pair_ENTIRE_actual_SOURCE_paired_loop_Exp0_IS_Adams_TWICE_level_genuine_MSET bound level positive _
    (election_AV_network_genuine_ENTIRE_original_C_D_have_positive_degree bound).1 store domain
    (election_M_pair_ENTIRE_actual_original_PROJECTED_NETWORK_reads_ABOVE_ONE_ARE_same_genuine_ROOTED_C_Adams bound store graph)

/-- In the selected two-level branch, onepair retains BOTH genuine
rooted C/D operands at their ACTUAL completed source read. -/
theorem election_M_pair_ENTIRE_actual_guarded_TWO_level_read_onepair_IS_genuine_ROOTED_C_PLUS_D_Adams
    (bound level : Nat) (positive : 0<level) (within : 2*level≤bound)
    (stock : List (Option ElectionRationalCycleTable)) (store : ElectionAVNetworkLevelStore ElectionAVSourceCycleDual)
    (graph : ElectionAVNetworkOriginalProjectedStoreModels bound store)
    (x : ElectionRationalCycleTable) (fields : ElectionAVNetworkInnerRunResult ElectionAVSourceCycleDual)
    (xRead : (stock[2*level]?).join=some x) (read : store (2*level)=some fields) :
    electionAVSourceBlockTwoLevel bound level stock store=some (x,electionRationalCycleAdd bound [(fields.series .c).fst,(fields.series .d).fst]) ∧
      ElectionAVNetworkWordSame (electionRationalCycleAdd bound [(fields.series .c).fst,(fields.series .d).fst])
        (electionRationalCycleAdd bound [
          electionRationalCycleAdams bound (electionAVSourceGenuineSeriesDualPort bound .c).fst (2*level),
          electionRationalCycleAdams bound (electionAVSourceGenuineSeriesDualPort bound .d).fst (2*level)]) := by
  have inputs:=election_M_pair_ENTIRE_actual_original_PROJECTED_NETWORK_reads_ABOVE_ONE_ARE_same_genuine_ROOTED_C_Adams bound store graph (2*level) fields (by omega) read
  have mirror : (electionAVSourceGenuineSeriesDualPort bound .c).fst=(electionAVSourceGenuineSeriesDualPort bound .d).fst:=
    (election_network_PB_compose_ENTIRE_genuine_rooted_C_AND_HOLED_C_EQUAL_D bound).1
  refine ⟨?_,?_⟩
  · rw [electionAVSourceBlockTwoLevel,ite_eq_left within,xRead,read];rfl
  · rw [←mirror]
    exact election_AV_word_identification_ENTIRE_ADD_preserves_ALL_WORD_observations bound _ _ (.cons inputs.1 (.cons inputs.2 .nil))

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Native paired exponent plus actual native exp is joined to the
original completed source store and its genuine rooted graph MSET,
with ALL words retained throughout the actual finite loops. -/
theorem election_M_pair_ENTIRE_actual_NATIVE_completed_NETWORK_paired_H_IS_genuine_ROOTED_MC_TWICE_level_ALL_WORDS
    (bound level : Nat) (positive : 0<level)
    (rooted : ElectionAVMixedArray) (width : rooted.length=bound+1)
    (native : ElectionAVNetworkLevelStore ElectionAVMixedDual) (source : ElectionAVNetworkLevelStore ElectionAVSourceCycleDual)
    (models : ElectionAVMixedNetworkStoredModels bound native source)
    (nativeDomain : ElectionAVNetworkLevelStoreDomain bound 0 native)
    (sourceDomain : ElectionAVNetworkLevelStoreDomain bound 0 source)
    (sourcePositive : ElectionAVNetworkStoredLevelsPositive source)
    (graph : ElectionAVNetworkOriginalProjectedStoreModels bound source) :
    ∃ actual expected,electionAVMixedBlockMsetRun bound level .pair rooted native=some actual ∧
      electionAVSourceBlockMsetRun bound level .pair source=some expected ∧
      ElectionAVMixedArrayModels bound actual
        (electionRationalCycleAdams bound (electionRationalCycleMset bound (electionAVSourceGenuineSeriesDualPort bound .c).fst) (2*level)) ∧
      ElectionAVNetworkWordSame expected
        (electionRationalCycleAdams bound (electionRationalCycleMset bound (electionAVSourceGenuineSeriesDualPort bound .c).fst) (2*level)) := by
  obtain ⟨actual,expected,nDone,sDone,model⟩:=election_AV_block_ENTIRE_ALL_three_actual_h_and_EXP_producers_succeed_FULL_WORD_models
    bound level positive .pair rooted width native source models nativeDomain sourcePositive
  obtain ⟨exponent,expDone,same⟩:=election_M_pair_ENTIRE_actual_original_NETWORK_SOURCE_paired_loop_EXP_IS_genuine_ROOTED_MC_Adams_TWICE_level
    bound level positive source sourceDomain graph
  have done : electionAVSourceBlockMsetRun bound level .pair source=some (electionRationalCycleExp0 bound exponent):=by
    unfold electionAVSourceBlockMsetRun
    change (electionAVSourceBlockExponentRun bound .pair level source (bound/(2*level))).bind _=some _
    rw [expDone];rfl
  have sourceSame : ElectionAVNetworkWordSame expected
      (electionRationalCycleAdams bound (electionRationalCycleMset bound (electionAVSourceGenuineSeriesDualPort bound .c).fst) (2*level)):=by
    rw [Option.some.inj (sDone.symm.trans done)]
    exact same
  exact ⟨actual,expected,nDone,sDone,
    election_AV_word_identification_ENTIRE_native_array_models_transport_ALL_original_WORD_observations bound actual expected _ model.1 sourceSame,sourceSame⟩

/-- The original signed constructor and real complete NETWORK
producer DERIVE the paired H input model. No grammar, desired loop
output, or supplied H coefficient is an input. -/
theorem election_M_pair_ENTIRE_original_signed_CONSTRUCTOR_actual_NETWORK_NATIVE_paired_H_genuine_ROOTED_GRAPH_source_ALL_levels_WORDS
    (bound : Nat) (boundPositive : 0<bound) (level : Nat) (positive : 0<level) :
    ∃ stock native source actual expected,
      electionAVSignedXStock bound (electionAVSignedXGenuineRootedInput bound)=some stock ∧
      electionAVMixedNetworkOverrideLevels (electionAVMixedSymZeroArray bound) stock=some (stock,native) ∧
      electionAVNetworkCycleWordOverrideLevels bound (electionAVSignedXSourceStock bound)=some (electionAVSignedXSourceStock bound,source) ∧
      electionAVMixedBlockMsetRun bound level .pair (electionAVMixedSymZeroArray bound) native=some actual ∧
      electionAVSourceBlockMsetRun bound level .pair source=some expected ∧
      ElectionAVMixedArrayModels bound actual
        (electionRationalCycleAdams bound (electionRationalCycleMset bound (electionAVSourceGenuineSeriesDualPort bound .c).fst) (2*level)) ∧
      ElectionAVNetworkWordSame expected
        (electionRationalCycleAdams bound (electionRationalCycleMset bound (electionAVSourceGenuineSeriesDualPort bound .c).fst) (2*level)) := by
  obtain ⟨stock,native,source,constructed,nDone,sDone,models,support,nDomain,sDomain,_,_,_,_,graph⟩:=
    election_AV_word_identification_ENTIRE_original_signed_X_TO_WHOLE_actual_NETWORK_original_GRAPH_sources_AND_STABILIZATION bound boundPositive
  obtain ⟨actual,expected,nH,sH,nModel,sModel⟩:=election_M_pair_ENTIRE_actual_NATIVE_completed_NETWORK_paired_H_IS_genuine_ROOTED_MC_TWICE_level_ALL_WORDS
    bound level positive (electionAVMixedSymZeroArray bound) List.length_replicate native source models nDomain sDomain support graph
  exact ⟨stock,native,source,actual,expected,constructed,nDone,sDone,nH,sH,nModel,sModel⟩

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The genuine ordinary body column is the complete original
unfuelled S counter at the production cutoff. -/
theorem election_M_rooted_ENTIRE_original_S_BODY_ordinary_IS_genuine_UNFUELLED_native_ALL_WORDS
    (bound : Nat) (residual : ElectionOriginalElevenResidual) :
    ElectionAVNetworkWordSame (electionRMOriginalSeriesBodyDual bound residual).fst
      (electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator residual)) := by
  intro observe
  change electionRationalCycleObservation (electionRationalCycleAdams bound
    (electionRMTNativeIndexComponent (bound+1) (electionOriginalNumericSResidualSourceEvaluator residual)) 1) observe=_
  rw [election_rational_cycle_ENTIRE_Adams_observation]
  have same:=election_RM_source_ENTIRE_original_native_BODY_N_projection_from_N_plus_ONE_ALL_WORDS
    (electionOriginalNumericSResidualSourceEvaluator residual)
    (election_S_residual_source_ENTIRE_ALL_genuine_UNFUELLED_getters_PROFILE_inventory_invariant residual) bound observe
  refine Eq.trans ?_ same.symm
  apply congrArg (electionRationalCycleObservation _)
  funext word
  simp only [Nat.mul_one,electionPowerSumAdamsKey]
  change (if word.sum≤bound then observe (word.map id) else 0)=_
  rw [List.map_id]

/-- Actual rooted S ports are articulation substitution of the SAME
complete original unfuelled BODY graph dictionaries. -/
theorem election_M_rooted_ENTIRE_genuine_S_ROOTED_port_IS_original_UNFUELLED_BODY_ARTICULATION_COMPOSE
    (bound : Nat) (residual : ElectionOriginalElevenResidual) :
    ElectionAVNetworkWordSame (electionAVSourceGenuineSeriesDualPort bound residual).fst
      (electionRationalCycleCompose bound
        (electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator residual))
        (electionBlockTreeActualRootedArticulationSource bound)) := by
  have whole:=(election_RM_production_ENTIRE_ALL_S_WHOLE_ports_ARE_original_BODY_COMPOSE_BOTH_WORDS bound residual).1
  intro observe
  refine (whole observe).trans ?_
  rw [election_rational_cycle_ENTIRE_compose_observation,election_rational_cycle_ENTIRE_compose_observation]
  exact election_M_rooted_ENTIRE_original_S_BODY_ordinary_IS_genuine_UNFUELLED_native_ALL_WORDS bound residual _

/-- Genuine paired H substitutes the actual articulation stock in
EVERY original BODY vertex; Adams TWO and the FULL MSET exponent
commute with that same substitution. -/
theorem election_M_pair_rooted_ENTIRE_genuine_H_BODY_ARTICULATION_COMPOSE_IS_genuine_ROOTED_MC_Adams_TWO
    (bound : Nat) :
    ElectionAVNetworkWordSame
      (electionRationalCycleCompose bound (electionMOriginalPairedHBodySourceIndex bound)
        (electionBlockTreeActualRootedArticulationSource bound))
      (electionRationalCycleAdams bound
        (electionRationalCycleMset bound (electionAVSourceGenuineSeriesDualPort bound .c).fst) 2) := by
  let raw:=electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator .c)
  let inner:=electionBlockTreeActualRootedArticulationSource bound
  have positive:=election_network_rooted_ENTIRE_actual_ARTICULATION_source_MINIMUM_degree_ONE bound
  have hSame : ElectionAVNetworkWordSame (electionMOriginalPairedHBodySourceIndex bound)
      (electionRationalCycleAdams bound (electionRationalCycleMset bound raw) 2):=
    fun observe=>(election_AV_network_genuine_ENTIRE_Adams_MSET_complete_observation bound 2 (by omega) raw observe).symm
  have child:=election_M_rooted_ENTIRE_genuine_S_ROOTED_port_IS_original_UNFUELLED_BODY_ARTICULATION_COMPOSE bound .c
  intro observe
  have first:=hSame (fun word=>electionRationalCycleObservation (electionRationalCyclePrefixProduct bound inner word) observe)
  rw [←election_rational_cycle_ENTIRE_compose_observation,←election_rational_cycle_ENTIRE_compose_observation] at first
  refine first.trans ((election_rational_cycle_ENTIRE_Adams_COMPOSE_observation bound (electionRationalCycleMset bound raw) inner positive 2 (by omega) observe).trans ?_)
  rw [election_rational_cycle_ENTIRE_Adams_observation,election_rational_cycle_ENTIRE_Adams_observation]
  refine (election_rational_cycle_ENTIRE_literal_MSET_COMPOSE_observation bound raw inner positive _).trans ?_
  exact election_AV_MD_source_ENTIRE_MSET_observation_congr bound _ _ (fun obs=>(child obs).symm) _

/-- The real source paired H at EVERY positive level is the genuine
BODY H under articulation Compose, Adams level, then p1 restriction. -/
theorem election_M_pair_rooted_ENTIRE_genuine_ROOTED_MC_Adams_TWICE_level_IS_original_H_BODY_ROOTED_LEVEL_SOURCE
    (bound level : Nat) (positive : 0<level) :
    ElectionAVNetworkWordSame
      (electionRationalCycleAdams bound
        (electionRationalCycleMset bound (electionAVSourceGenuineSeriesDualPort bound .c).fst) (2*level))
      (electionRMTRingGenuineRootedLevelSource bound level (electionMOriginalPairedHBodySourceIndex bound)) := by
  have body:=election_M_pair_rooted_ENTIRE_genuine_H_BODY_ARTICULATION_COMPOSE_IS_genuine_ROOTED_MC_Adams_TWO bound
  have combined : ElectionAVNetworkWordSame
      (electionRationalCycleAdams bound
        (electionRationalCycleCompose bound (electionMOriginalPairedHBodySourceIndex bound) (electionBlockTreeActualRootedArticulationSource bound)) level)
      (electionRationalCycleAdams bound
        (electionRationalCycleMset bound (electionAVSourceGenuineSeriesDualPort bound .c).fst) (2*level)):=by
    intro observe
    rw [election_rational_cycle_ENTIRE_Adams_observation]
    have composed:=election_rational_cycle_ENTIRE_Adams_composition_observation bound
      (electionRationalCycleMset bound (electionAVSourceGenuineSeriesDualPort bound .c).fst) 2 level positive observe
    rw [election_rational_cycle_ENTIRE_Adams_observation] at composed
    exact (body _).trans composed
  intro observe
  rw [electionRMTRingGenuineRootedLevelSource,election_rmt_sparse_ENTIRE_literal_FIRST_input_ZERO_observation]
  have filter:=election_M_pair_ENTIRE_actual_Adams_period_above_ONE_first_input_filter_keeps_ALL_WORDS bound (2*level) (by omega)
    (electionRationalCycleMset bound (electionAVSourceGenuineSeriesDualPort bound .c).fst) observe
  rw [election_rmt_sparse_ENTIRE_literal_FIRST_input_ZERO_observation] at filter
  exact filter.symm.trans (combined _).symm

/-- BOTH onepair BODY operands undergo the SAME actual articulation
substitution and level read; no C/D operand is dropped. -/
theorem election_M_pair_rooted_ENTIRE_genuine_ROOTED_C_PLUS_D_Adams_TWICE_level_IS_original_onepair_BODY_ROOTED_LEVEL_SOURCE
    (bound level : Nat) (positive : 0<level) :
    ElectionAVNetworkWordSame
      (electionRationalCycleAdd bound [
        electionRationalCycleAdams bound (electionAVSourceGenuineSeriesDualPort bound .c).fst (2*level),
        electionRationalCycleAdams bound (electionAVSourceGenuineSeriesDualPort bound .d).fst (2*level)])
      (electionRMTRingGenuineRootedLevelSource bound level (electionMOriginalOnePairBodySourceIndex bound)) := by
  have col (q : ElectionOriginalElevenResidual) : ElectionAVNetworkWordSame
      (electionRationalCycleAdams bound (electionAVSourceGenuineSeriesDualPort bound q).fst (2*level))
      (electionRMTRingGenuineRootedLevelSource bound level
        (electionRationalCycleAdams bound (electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator q)) 2)):=by
    let raw:=electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator q)
    let inner:=electionBlockTreeActualRootedArticulationSource bound
    have child:=election_M_rooted_ENTIRE_genuine_S_ROOTED_port_IS_original_UNFUELLED_BODY_ARTICULATION_COMPOSE bound q
    have together : ElectionAVNetworkWordSame
        (electionRationalCycleAdams bound (electionRationalCycleCompose bound (electionRationalCycleAdams bound raw 2) inner) level)
        (electionRationalCycleAdams bound (electionAVSourceGenuineSeriesDualPort bound q).fst (2*level)):=by
      intro obs
      rw [election_rational_cycle_ENTIRE_Adams_observation]
      refine (election_rational_cycle_ENTIRE_Adams_COMPOSE_observation bound raw inner
        (election_network_rooted_ENTIRE_actual_ARTICULATION_source_MINIMUM_degree_ONE bound) 2 (by omega) _).trans ?_
      have composed:=election_rational_cycle_ENTIRE_Adams_composition_observation bound (electionRationalCycleCompose bound raw inner) 2 level positive obs
      rw [election_rational_cycle_ENTIRE_Adams_observation] at composed
      refine composed.trans ?_
      rw [election_rational_cycle_ENTIRE_Adams_observation,election_rational_cycle_ENTIRE_Adams_observation]
      exact (child _).symm
    intro obs
    rw [electionRMTRingGenuineRootedLevelSource,election_rmt_sparse_ENTIRE_literal_FIRST_input_ZERO_observation]
    have filter:=election_M_pair_ENTIRE_actual_Adams_period_above_ONE_first_input_filter_keeps_ALL_WORDS bound (2*level) (by omega)
      (electionAVSourceGenuineSeriesDualPort bound q).fst obs
    rw [election_rmt_sparse_ENTIRE_literal_FIRST_input_ZERO_observation] at filter
    exact filter.symm.trans (together _).symm
  have added:=election_AV_word_identification_ENTIRE_ADD_preserves_ALL_WORD_observations bound _ _ (.cons (col .c) (.cons (col .d) .nil))
  intro observe
  exact (added observe).trans (by
    simpa only [electionMOriginalOnePairBodySourceIndex,List.map_cons,List.map_nil] using
      (election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_ADD bound level positive [
        electionRationalCycleAdams bound (electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator .c)) 2,
        electionRationalCycleAdams bound (electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator .d)) 2] observe).symm)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The false two-level guard removes genuine rooted onepair by
positive original graph support, without performing a source read. -/
theorem election_M_pair_rooted_ENTIRE_original_onepair_ROOTED_LEVEL_above_actual_TWO_level_guard_IS_ZERO
    (bound level : Nat) (positive : 0<level) (outside : ¬2*level≤bound) :
    ElectionAVNetworkWordSame []
      (electionRMTRingGenuineRootedLevelSource bound level (electionMOriginalOnePairBodySourceIndex bound)) := by
  have lower:=election_M_pair_rooted_ENTIRE_genuine_ROOTED_C_PLUS_D_Adams_TWICE_level_IS_original_onepair_BODY_ROOTED_LEVEL_SOURCE bound level positive
  have zero (q : ElectionOriginalElevenResidual) (observe : List Nat→Rat) :
      electionRationalCycleObservation (electionRationalCycleAdams bound (electionAVSourceGenuineSeriesDualPort bound q).fst (2*level)) observe=0:=
    election_rational_cycle_ENTIRE_minimum_above_cutoff_observation bound (2*level) _
      (election_rational_cycle_ENTIRE_clean_bounded _ _)
      (election_rational_cycle_ENTIRE_Adams_period_minimum_degree bound _
        (election_AV_network_genuine_ENTIRE_ALL_original_S_stocks_have_positive_degree bound q) _) (by omega) observe
  intro observe
  have sum:=lower observe
  rw [election_rational_cycle_ENTIRE_add_observation] at sum
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,zero,Rat.zero_add] at sum
  exact sum

/-- The actual guarded two-level caller succeeds on completed stores
and models the original BOTH-operand onepair at EVERY positive level,
including the branch which performs no lookup. -/
theorem election_M_pair_rooted_ENTIRE_actual_SOURCE_guarded_TWO_level_onepair_ALL_cutoffs_IS_original_BODY_ROOTED_LEVEL
    (bound level : Nat) (positive : 0<level)
    (stock : List (Option ElectionRationalCycleTable))
    (stockDomain : ∀ key,0<key→key≤bound→∃ x,(stock[key]?).join=some x)
    (store : ElectionAVNetworkLevelStore ElectionAVSourceCycleDual)
    (domain : ElectionAVNetworkLevelStoreDomain bound 0 store)
    (graph : ElectionAVNetworkOriginalProjectedStoreModels bound store) :
    ∃ packet,electionAVSourceBlockTwoLevel bound level stock store=some packet ∧
      ElectionAVNetworkWordSame packet.snd
        (electionRMTRingGenuineRootedLevelSource bound level (electionMOriginalOnePairBodySourceIndex bound)) := by
  by_cases within : 2*level≤bound
  · obtain ⟨x,xRead⟩:=stockDomain (2*level) (by omega) within
    obtain ⟨fields,read⟩:=(domain (2*level)).mpr ⟨by omega,within⟩
    obtain ⟨done,same⟩:=election_M_pair_ENTIRE_actual_guarded_TWO_level_read_onepair_IS_genuine_ROOTED_C_PLUS_D_Adams
      bound level positive within stock store graph x fields xRead read
    exact ⟨_,done,fun observe=>(same observe).trans
      (election_M_pair_rooted_ENTIRE_genuine_ROOTED_C_PLUS_D_Adams_TWICE_level_IS_original_onepair_BODY_ROOTED_LEVEL_SOURCE bound level positive observe)⟩
  · exact ⟨([],[]),by rw [electionAVSourceBlockTwoLevel,ite_eq_right within],
      election_M_pair_rooted_ENTIRE_original_onepair_ROOTED_LEVEL_above_actual_TWO_level_guard_IS_ZERO bound level positive within⟩

/-- The exact signed barPM algebra respects articulation Compose,
Adams then p1, retaining TWO literal ONE stocks and minus ONE HALF. -/
theorem election_M_pair_rooted_ENTIRE_literal_barPM_on_actual_H_onepair_IS_original_BODY_ROOTED_LEVEL
    (bound level : Nat) (positive : 0<level) (h onepair : ElectionRationalCycleTable)
    (hModel : ElectionAVNetworkWordSame h
      (electionRMTRingGenuineRootedLevelSource bound level (electionMOriginalPairedHBodySourceIndex bound)))
    (pairModel : ElectionAVNetworkWordSame onepair
      (electionRMTRingGenuineRootedLevelSource bound level (electionMOriginalOnePairBodySourceIndex bound))) :
    ElectionAVNetworkWordSame (electionAVSourceBlockBarPM bound h onepair)
      (electionRMTRingGenuineRootedLevelSource bound level (electionMOriginalBarPMBodySourceIndex bound)) := by
  have ops:=election_ring_production_ENTIRE_actual_DUAL_ops_preserve_genuine_LEVEL_SOURCE bound level positive
  have first:=ops.scale (h,[]) (electionMOriginalPairedHBodySourceIndex bound) hModel 2
  have middle:=ops.scale _ _ ops.one (-2)
  have last:=ops.scale (onepair,[]) (electionMOriginalOnePairBodySourceIndex bound) pairModel (mkRat (-1) 2)
  exact ops.add _ _ _ _ first (.cons middle (.cons last .nil))

/-- The actual paired exponent and SAME guarded two-level return
produce the original complete exchanged M BODY barPM under the
real articulation/level transformation, at ALL cutoffs and words. -/
theorem election_M_pair_rooted_ENTIRE_actual_SOURCE_exponent_and_guarded_onepair_literal_barPM_ARE_original_BODY_ROOTED_LEVEL
    (bound level : Nat) (positive : 0<level)
    (stock : List (Option ElectionRationalCycleTable))
    (stockDomain : ∀ key,0<key→key≤bound→∃ x,(stock[key]?).join=some x)
    (store : ElectionAVNetworkLevelStore ElectionAVSourceCycleDual)
    (domain : ElectionAVNetworkLevelStoreDomain bound 0 store)
    (graph : ElectionAVNetworkOriginalProjectedStoreModels bound store) :
    ∃ exponent packet,
      electionAVSourceBlockExponentRun bound .pair level store (bound/(2*level))=some exponent ∧
      electionAVSourceBlockTwoLevel bound level stock store=some packet ∧
      ElectionAVNetworkWordSame (electionAVSourceBlockBarPM bound (electionRationalCycleExp0 bound exponent) packet.snd)
        (electionRMTRingGenuineRootedLevelSource bound level (electionMOriginalBarPMBodySourceIndex bound)) := by
  obtain ⟨exponent,done,same⟩:=election_M_pair_ENTIRE_actual_original_NETWORK_SOURCE_paired_loop_EXP_IS_genuine_ROOTED_MC_Adams_TWICE_level
    bound level positive store domain graph
  obtain ⟨packet,packetDone,pair⟩:=election_M_pair_rooted_ENTIRE_actual_SOURCE_guarded_TWO_level_onepair_ALL_cutoffs_IS_original_BODY_ROOTED_LEVEL
    bound level positive stock stockDomain store domain graph
  have h : ElectionAVNetworkWordSame (electionRationalCycleExp0 bound exponent)
      (electionRMTRingGenuineRootedLevelSource bound level (electionMOriginalPairedHBodySourceIndex bound)):=
    fun observe=>(same observe).trans
      (election_M_pair_rooted_ENTIRE_genuine_ROOTED_MC_Adams_TWICE_level_IS_original_H_BODY_ROOTED_LEVEL_SOURCE bound level positive observe)
  exact ⟨exponent,packet,done,packetDone,
    election_M_pair_rooted_ENTIRE_literal_barPM_on_actual_H_onepair_IS_original_BODY_ROOTED_LEVEL bound level positive _ _ h pair⟩

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The actual two-cycle boundary source is articulation Compose,
Adams at the caller level, THEN p1 restriction, with the true guard. -/
theorem election_M_pair_rooted_ENTIRE_selected_actual_X_TWICE_level_IS_original_TWO_cycle_boundary_ROOTED_LEVEL
    (bound level : Nat) (positive : 0<level) (within : 2*level≤bound) :
    ElectionAVNetworkWordSame (electionAVSignedXOriginalSource bound (2*level))
      (electionRMTRingGenuineRootedLevelSource bound level (electionRMTRingRawBoundaryMonomial 2 1)) := by
  have atom:=election_ring_rooted_trace_ENTIRE_actual_boundary_vertex_ARTICULATION_COMPOSE_IS_genuine_X_Adams bound 2 (by omega) (by omega)
  have together : ElectionAVNetworkWordSame
      (electionRationalCycleAdams bound (electionRationalCycleCompose bound (electionRMTRingRawBoundaryMonomial 2 1)
        (electionBlockTreeActualRootedArticulationSource bound)) level)
      (electionRationalCycleAdams bound (electionBlockTreeActualRootedArticulationSource bound) (2*level)):=by
    intro observe
    have composed:=election_rational_cycle_ENTIRE_Adams_composition_observation bound
      (electionBlockTreeActualRootedArticulationSource bound) 2 level positive observe
    rw [election_rational_cycle_ENTIRE_Adams_observation] at composed
    rw [election_rational_cycle_ENTIRE_Adams_observation]
    exact (atom _).trans composed
  intro observe
  rw [electionAVSignedXOriginalSource,ite_eq_right (show 2*level≠1 by omega),
    electionRMTRingGenuineRootedLevelSource,election_rmt_sparse_ENTIRE_literal_FIRST_input_ZERO_observation]
  have filter:=election_M_pair_ENTIRE_actual_Adams_period_above_ONE_first_input_filter_keeps_ALL_WORDS bound (2*level) (by omega)
    (electionBlockTreeActualRootedArticulationSource bound) observe
  rw [election_rmt_sparse_ENTIRE_literal_FIRST_input_ZERO_observation] at filter
  exact filter.symm.trans (together _).symm

/-- Unselected x2 is the genuine zero two-cycle boundary coefficient;
its minimum degree is proved from the literal original monomial. -/
theorem election_M_pair_rooted_ENTIRE_unselected_TWO_cycle_boundary_ROOTED_LEVEL_IS_ZERO
    (bound level : Nat) (outside : ¬2*level≤bound) :
    ElectionAVNetworkWordSame []
      (electionRMTRingGenuineRootedLevelSource bound level (electionRMTRingRawBoundaryMonomial 2 1)) := by
  have degree : ElectionRationalCycleMinimumDegree 2 (electionRMTRingRawBoundaryMonomial 2 1):=by
    intro entry member
    have same:=List.mem_singleton.mp member
    subst entry
    simp only [List.replicate_succ,List.replicate_zero,List.sum_cons,List.sum_nil,Nat.add_zero]
    omega
  have lower:=election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_scales_actual_minimum_degree bound level 2 _ degree
  intro observe
  exact (election_rational_cycle_ENTIRE_minimum_above_cutoff_observation bound (level*2) _
    (election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_is_BOUNDED bound level _) lower (by omega) observe).symm

/-- BOTH actual guarded return components are identified from the
original signed stock and completed original NETWORK graph ports.
Every guard is the source's actual TWO times level guard. -/
theorem election_M_pair_rooted_ENTIRE_actual_signed_STOCK_guarded_TWO_level_return_HAS_original_X2_and_onepair_ROOTED_LEVEL_models
    (bound level : Nat) (positive : 0<level)
    (store : ElectionAVNetworkLevelStore ElectionAVSourceCycleDual)
    (domain : ElectionAVNetworkLevelStoreDomain bound 0 store)
    (graph : ElectionAVNetworkOriginalProjectedStoreModels bound store) :
    ∃ packet,electionAVSourceBlockTwoLevel bound level (electionAVSignedXSourceStock bound) store=some packet ∧
      ElectionAVNetworkWordSame packet.fst
        (electionRMTRingGenuineRootedLevelSource bound level (electionRMTRingRawBoundaryMonomial 2 1)) ∧
      ElectionAVNetworkWordSame packet.snd
        (electionRMTRingGenuineRootedLevelSource bound level (electionMOriginalOnePairBodySourceIndex bound)) := by
  have stockDomain : ∀ key,0<key→key≤bound→∃ x,((electionAVSignedXSourceStock bound)[key]?).join=some x:=by
    intro key keyPositive within
    refine ⟨electionAVSignedXOriginalSource bound key,?_⟩
    rw [(election_AV_mixed_outer_ENTIRE_original_signed_source_stock_exact_all_fields bound).2.2 key keyPositive within];rfl
  obtain ⟨packet,done,pair⟩:=election_M_pair_rooted_ENTIRE_actual_SOURCE_guarded_TWO_level_onepair_ALL_cutoffs_IS_original_BODY_ROOTED_LEVEL
    bound level positive (electionAVSignedXSourceStock bound) stockDomain store domain graph
  refine ⟨packet,done,?_,pair⟩
  by_cases within : 2*level≤bound
  · obtain ⟨fields,read⟩:=(domain (2*level)).mpr ⟨by omega,within⟩
    have xRead : ((electionAVSignedXSourceStock bound)[2*level]?).join=some (electionAVSignedXOriginalSource bound (2*level)):=by
      rw [(election_AV_mixed_outer_ENTIRE_original_signed_source_stock_exact_all_fields bound).2.2 (2*level) (by omega) within];rfl
    rw [electionAVSourceBlockTwoLevel,ite_eq_left within,xRead,read] at done
    have same:=Option.some.inj done
    rw [←same]
    exact election_M_pair_rooted_ENTIRE_selected_actual_X_TWICE_level_IS_original_TWO_cycle_boundary_ROOTED_LEVEL bound level positive within
  · rw [electionAVSourceBlockTwoLevel,ite_eq_right within] at done
    rw [←Option.some.inj done]
    exact election_M_pair_rooted_ENTIRE_unselected_TWO_cycle_boundary_ROOTED_LEVEL_IS_ZERO bound level within

/-- The genuine BODY exchange packet retains the original two-cycle
pole monomial, ENTIRE exchanged M BODY barPM, and literal zero in
its protected column. -/
noncomputable def electionMOriginalExchangeBodyDual (bound : Nat) : ElectionAVSourceCycleDual :=
  (electionRationalCycleMul bound (electionRMTRingRawBoundaryMonomial 2 1) (electionMOriginalBarPMBodySourceIndex bound),[])

/-- The ACTUAL source paired loop, SAME guarded two-level return,
literal signed barPM and final x2 multiplication give BOTH original
BODY exchange columns under articulation/level substitution. -/
theorem election_M_pair_rooted_ENTIRE_actual_SOURCE_complete_exchange_packet_BOTH_columns_ARE_original_BODY_ROOTED_LEVEL
    (bound level : Nat) (positive : 0<level)
    (store : ElectionAVNetworkLevelStore ElectionAVSourceCycleDual)
    (domain : ElectionAVNetworkLevelStoreDomain bound 0 store)
    (graph : ElectionAVNetworkOriginalProjectedStoreModels bound store) :
    ∃ exponent packet,
      electionAVSourceBlockExponentRun bound .pair level store (bound/(2*level))=some exponent ∧
      electionAVSourceBlockTwoLevel bound level (electionAVSignedXSourceStock bound) store=some packet ∧
      ElectionRMTRingRootedLevelDualModels bound level
        (electionRationalCycleMul bound packet.fst
          (electionAVSourceBlockBarPM bound (electionRationalCycleExp0 bound exponent) packet.snd),[])
        (electionMOriginalExchangeBodyDual bound) := by
  obtain ⟨exponent,done,h⟩:=election_M_pair_ENTIRE_actual_original_NETWORK_SOURCE_paired_loop_EXP_IS_genuine_ROOTED_MC_Adams_TWICE_level
    bound level positive store domain graph
  obtain ⟨packet,packetDone,x2,pair⟩:=election_M_pair_rooted_ENTIRE_actual_signed_STOCK_guarded_TWO_level_return_HAS_original_X2_and_onepair_ROOTED_LEVEL_models
    bound level positive store domain graph
  have hm : ElectionAVNetworkWordSame (electionRationalCycleExp0 bound exponent)
      (electionRMTRingGenuineRootedLevelSource bound level (electionMOriginalPairedHBodySourceIndex bound)):=
    fun observe=>(h observe).trans
      (election_M_pair_rooted_ENTIRE_genuine_ROOTED_MC_Adams_TWICE_level_IS_original_H_BODY_ROOTED_LEVEL_SOURCE bound level positive observe)
  have bar:=election_M_pair_rooted_ENTIRE_literal_barPM_on_actual_H_onepair_IS_original_BODY_ROOTED_LEVEL bound level positive _ _ hm pair
  have ops:=election_ring_production_ENTIRE_actual_DUAL_ops_preserve_genuine_LEVEL_SOURCE bound level positive
  have ordinary:=ops.mul (packet.fst,[])
    (electionAVSourceBlockBarPM bound (electionRationalCycleExp0 bound exponent) packet.snd,[])
    (electionRMTRingRawBoundaryMonomial 2 1) (electionMOriginalBarPMBodySourceIndex bound) x2 bar
  exact ⟨exponent,packet,done,packetDone,ordinary,
    fun observe=>(election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_ZERO bound level observe).symm⟩

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The actual native paired H run, SAME guarded two-level native
return, literal signed barPM and native x2 multiplication retain BOTH
original BODY exchange source columns at every positive level. -/
theorem election_M_pair_rooted_ENTIRE_actual_NATIVE_exchange_packet_from_completed_NETWORK_BOTH_original_BODY_ROOTED_LEVEL_sources
    (bound level : Nat) (positive : 0<level)
    (rooted : ElectionAVMixedArray) (width : rooted.length=bound+1)
    (nativeX : List (Option ElectionAVMixedArray))
    (stockModels : ElectionAVMixedNetworkXStockModels bound nativeX (electionAVSignedXSourceStock bound))
    (native : ElectionAVNetworkLevelStore ElectionAVMixedDual) (source : ElectionAVNetworkLevelStore ElectionAVSourceCycleDual)
    (models : ElectionAVMixedNetworkStoredModels bound native source)
    (nativeDomain : ElectionAVNetworkLevelStoreDomain bound 0 native)
    (sourceDomain : ElectionAVNetworkLevelStoreDomain bound 0 source)
    (sourcePositive : ElectionAVNetworkStoredLevelsPositive source)
    (graph : ElectionAVNetworkOriginalProjectedStoreModels bound source) :
    ∃ h two,
      electionAVMixedBlockMsetRun bound level .pair rooted native=some h ∧
      electionAVMixedBlockTwoLevel bound level rooted nativeX native=some two ∧
      ElectionAVMixedArrayModels bound
        (electionAVMixedMul two.fst (electionAVMixedBlockBarPM rooted h two.snd))
        (electionRMTRingGenuineRootedLevelSource bound level (electionMOriginalExchangeBodyDual bound).fst) ∧
      ElectionAVMixedArrayModels bound (electionAVMixedZeroLike rooted)
        (electionRMTRingGenuineRootedLevelSource bound level (electionMOriginalExchangeBodyDual bound).snd) := by
  obtain ⟨h,sh,nH,sH,hModel⟩:=election_AV_block_ENTIRE_ALL_three_actual_h_and_EXP_producers_succeed_FULL_WORD_models
    bound level positive .pair rooted width native source models nativeDomain sourcePositive
  obtain ⟨two,stwo,nTwo,sTwo,twoModel,pairModel⟩:=election_AV_block_ENTIRE_actual_guarded_two_D_reads_succeed_FULL_WORD_models
    bound level positive rooted width nativeX (electionAVSignedXSourceStock bound) stockModels native source models nativeDomain
  have barModel:=election_AV_block_ENTIRE_actual_pole_exchanging_barPM_retains_subtraction_FULL_WORD_models
    bound rooted width h two.snd sh stwo.snd hModel pairModel
  have product:=election_AV_block_ENTIRE_scalar_MUL_preserves_ALL_WORD_models bound _ _ _ _ twoModel barModel
  have packetModel:=election_AV_block_ring_ENTIRE_literal_ordinary_zero_packet_models_BOTH_WORD_columns
    bound rooted _ width _ product.1 product.2
  obtain ⟨exponent,packet,expDone,packetDone,counted⟩:=election_M_pair_rooted_ENTIRE_actual_SOURCE_complete_exchange_packet_BOTH_columns_ARE_original_BODY_ROOTED_LEVEL
    bound level positive source sourceDomain graph
  have wholeH : electionAVSourceBlockMsetRun bound level .pair source=some (electionRationalCycleExp0 bound exponent):=by
    unfold electionAVSourceBlockMsetRun
    change (electionAVSourceBlockExponentRun bound .pair level source (bound/(2*level))).bind _=some _
    rw [expDone];rfl
  have hSame : sh=electionRationalCycleExp0 bound exponent:=Option.some.inj (sH.symm.trans wholeH)
  have twoSame : stwo=packet:=Option.some.inj (sTwo.symm.trans packetDone)
  rw [←hSame,←twoSame] at counted
  refine ⟨h,two,nH,nTwo,?_,?_⟩
  · exact election_AV_word_identification_ENTIRE_native_array_models_transport_ALL_original_WORD_observations bound _ _ _ packetModel.1.1 counted.1
  · exact election_AV_word_identification_ENTIRE_native_array_models_transport_ALL_original_WORD_observations bound _ _ _ packetModel.1.2 counted.2

/-- Real original signed-X construction and completed NETWORK
production DERIVE the entire native exchange packet model, including
both true guard branches and literal protected ZERO. -/
theorem election_M_pair_rooted_ENTIRE_original_signed_CONSTRUCTOR_NETWORK_actual_NATIVE_complete_exchange_packet_BOTH_original_BODY_sources_ALL_levels_WORDS
    (bound : Nat) (boundPositive : 0<bound) (level : Nat) (positive : 0<level) :
    ∃ stock native source h two,
      electionAVSignedXStock bound (electionAVSignedXGenuineRootedInput bound)=some stock ∧
      electionAVMixedNetworkOverrideLevels (electionAVMixedSymZeroArray bound) stock=some (stock,native) ∧
      electionAVNetworkCycleWordOverrideLevels bound (electionAVSignedXSourceStock bound)=some (electionAVSignedXSourceStock bound,source) ∧
      electionAVMixedBlockMsetRun bound level .pair (electionAVMixedSymZeroArray bound) native=some h ∧
      electionAVMixedBlockTwoLevel bound level (electionAVMixedSymZeroArray bound) stock native=some two ∧
      ElectionAVMixedArrayModels bound
        (electionAVMixedMul two.fst (electionAVMixedBlockBarPM (electionAVMixedSymZeroArray bound) h two.snd))
        (electionRMTRingGenuineRootedLevelSource bound level (electionMOriginalExchangeBodyDual bound).fst) ∧
      ElectionAVMixedArrayModels bound (electionAVMixedZeroLike (electionAVMixedSymZeroArray bound))
        (electionRMTRingGenuineRootedLevelSource bound level (electionMOriginalExchangeBodyDual bound).snd) := by
  obtain ⟨stock,native,source,constructed,nDone,sDone,models,support,nDomain,sDomain,_,_,_,_,graph⟩:=
    election_AV_word_identification_ENTIRE_original_signed_X_TO_WHOLE_actual_NETWORK_original_GRAPH_sources_AND_STABILIZATION bound boundPositive
  obtain ⟨actual,actualDone,actualModels⟩:=election_AV_signed_X_ENTIRE_actual_constructor_on_original_rooted_input_DERIVES_complete_SOURCE_stock bound boundPositive
  have stockEq : stock=actual:=Option.some.inj (constructed.symm.trans actualDone)
  have stockModels:=election_AV_mixed_outer_ENTIRE_actual_signed_X_constructor_stock_models_DERIVE_complete_outer_inputs bound stock (stockEq.symm ▸actualModels)
  obtain ⟨h,two,nH,nTwo,ordinary,hole⟩:=election_M_pair_rooted_ENTIRE_actual_NATIVE_exchange_packet_from_completed_NETWORK_BOTH_original_BODY_ROOTED_LEVEL_sources
    bound level positive (electionAVMixedSymZeroArray bound) List.length_replicate stock stockModels native source models nDomain sDomain support graph
  exact ⟨stock,native,source,h,two,constructed,nDone,sDone,nH,nTwo,ordinary,hole⟩

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The complete genuine paired BODY source retains its exact sparse
alphabet, uniqueness, positive keys and bound after signed corrections. -/
theorem election_M_pair_ENTIRE_literal_original_barPM_BODY_has_FULL_canonical_source_alphabet
    (bound : Nat) : ElectionAVNetworkCycleTableCanonical bound (electionMOriginalBarPMBodySourceIndex bound) := by
  have native (q : ElectionOriginalElevenResidual) : ElectionAVNetworkCycleTableCanonical bound
      (electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator q)):=
    ⟨election_rmt_sparse_ENTIRE_native_component_unique bound _,
      election_rmt_sparse_ENTIRE_native_component_ordered bound _,
      election_rmt_sparse_ENTIRE_native_component_positive_keys bound _,
      election_rational_cycle_ENTIRE_clean_bounded bound _⟩
  have twice (q : ElectionOriginalElevenResidual) : ElectionAVNetworkCycleTableCanonical bound
      (electionRationalCycleAdams bound (electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator q)) 2):=
    ⟨election_rational_cycle_ENTIRE_Adams_unique bound _ (native q).1 2 (by omega),
      election_rational_cycle_ENTIRE_Adams_ordered bound _ (native q).2.1 2,
      election_rational_cycle_ENTIRE_Adams_positive_keys bound _ (native q).2.2.1 2 (by omega),
      election_rational_cycle_ENTIRE_clean_bounded bound _⟩
  have h : ElectionAVNetworkCycleTableCanonical bound (electionMOriginalPairedHBodySourceIndex bound):=
    election_AV_network_genuine_ENTIRE_source_MSET_canonical bound _ (twice .c)
  have pair : ElectionAVNetworkCycleTableCanonical bound (electionMOriginalOnePairBodySourceIndex bound):=by
    apply election_AV_network_genuine_ENTIRE_source_ADD_canonical
    intro table member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl
    · exact twice .c
    · exact twice .d
  have one : ElectionAVNetworkCycleTableCanonical bound electionRationalCycleOne:=
    ⟨election_rational_cycle_ENTIRE_one_unique,election_rational_cycle_ENTIRE_one_ordered,
      election_rational_cycle_ENTIRE_one_positive_keys,election_rational_cycle_ENTIRE_one_bounded bound⟩
  apply election_AV_network_genuine_ENTIRE_source_ADD_canonical
  intro table member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl
  · exact election_AV_network_genuine_ENTIRE_source_SCALE_canonical bound _ h 2
  · exact election_AV_network_genuine_ENTIRE_source_SCALE_canonical bound _ one (-2)
  · exact election_AV_network_genuine_ENTIRE_source_SCALE_canonical bound _ pair (mkRat (-1) 2)

attribute [local irreducible] electionMOriginalBarPMBodySourceIndex electionRMTMarkedMNumericFixedCount
  electionRMTOriginalMarkedMFixedGraphListing electionRationalCycleGet

/-- Literal barPM equals the complete independent original exchanged-M
native graph dictionary at ALL words, derived from the WHOLE original
physical graph count and complete source alphabet. -/
theorem election_M_pair_ENTIRE_literal_barPM_BODY_IS_genuine_original_WHOLE_exchanged_M_native_counter_ALL_WORDS
    (bound : Nat) : ElectionAVNetworkWordSame (electionMOriginalBarPMBodySourceIndex bound)
      (electionRMTNativeIndexComponent bound (fun profile=>electionRMTMarkedMNumericFixedCount profile true)) := by
  have canonical:=election_M_pair_ENTIRE_literal_original_barPM_BODY_has_FULL_canonical_source_alphabet bound
  apply election_rational_cycle_ENTIRE_numeric_getters_complete_observation bound _ _ canonical.1
    (election_rmt_sparse_ENTIRE_native_component_unique bound _) canonical.2.1
    (election_rmt_sparse_ENTIRE_native_component_ordered bound _) canonical.2.2.1
    (election_rmt_sparse_ENTIRE_native_component_positive_keys bound _) canonical.2.2.2
    (election_rational_cycle_ENTIRE_clean_bounded bound _)
  intro profile within
  let vertices:=numericCycleProfileVertexListing profile
  let labels:=numericCycleProfilePermutation profile
  let actual:=actualPermutationNumericProfile vertices labels
  have inventory : actual.multiplicity=profile.multiplicity:=numeric_cycle_profile_permutation_inventory profile
  have fits : vertices.elements.length≤bound:=by rw [numeric_cycle_profile_vertex_weight];exact within
  have counted:=election_M_pair_ENTIRE_literal_barPM_BODY_getter_COUNTS_original_WHOLE_exchanged_M_GRAPH vertices labels bound fits
  have card:=election_rmt_marked_SET_ENTIRE_ALL_original_M_fixed_graphs_IS_numeric_count vertices labels true
  rw [cardinality_from_listing _ (electionRMTOriginalMarkedMFixedGraphListing vertices labels true)] at card
  change (electionRMTOriginalMarkedMFixedGraphListing vertices labels true).elements.length=electionRMTMarkedMNumericFixedCount actual true at card
  rw [card,election_rmt_pole_frames_ENTIRE_marked_M_count_inventory_invariant actual profile inventory true,
    ggf_profile_word_inventory_equal actual profile inventory,numeric_centralizer_factor_profile_invariant actual profile inventory] at counted
  rw [election_rmt_sparse_ENTIRE_native_component_ALL_profile_getter bound _
    (fun a b same=>election_rmt_pole_frames_ENTIRE_marked_M_count_inventory_invariant a b same true),ite_eq_left within]
  exact counted

/-- BOTH original BODY packet columns equal an independent whole
original graph-counter specification with the SAME physical two-cycle
pole monomial. The protected column is the literal empty source. -/
theorem election_M_pair_ENTIRE_literal_exchange_BODY_packet_IS_independent_original_GRAPH_counter_with_actual_TWO_cycle_poles
    (bound : Nat) : ElectionAVNetworkWordDualSame (electionMOriginalExchangeBodyDual bound)
      (electionRationalCycleMul bound (electionRMTRingRawBoundaryMonomial 2 1)
        (electionRMTNativeIndexComponent bound (fun profile=>electionRMTMarkedMNumericFixedCount profile true)),[]) := by
  constructor
  · exact election_rational_cycle_ENTIRE_mul_right_observation_congr bound _ _ _
      (election_M_pair_ENTIRE_literal_barPM_BODY_IS_genuine_original_WHOLE_exchanged_M_native_counter_ALL_WORDS bound)
  · intro observe;rfl

/-- The actual signed constructor/NETWORK/native exchange packet is
joined directly to the independent ENTIRE original exchanged M graph
counter, actual TWO-cycle pole source and articulation substitution.
BOTH native columns retain every word and the true guarded reads. -/
theorem election_M_pair_rooted_ENTIRE_original_signed_CONSTRUCTOR_NETWORK_NATIVE_exchange_packet_BOTH_independent_original_GRAPH_counter_sources
    (bound : Nat) (boundPositive : 0<bound) (level : Nat) (positive : 0<level) :
    ∃ stock native source h two,
      electionAVSignedXStock bound (electionAVSignedXGenuineRootedInput bound)=some stock ∧
      electionAVMixedNetworkOverrideLevels (electionAVMixedSymZeroArray bound) stock=some (stock,native) ∧
      electionAVNetworkCycleWordOverrideLevels bound (electionAVSignedXSourceStock bound)=some (electionAVSignedXSourceStock bound,source) ∧
      electionAVMixedBlockMsetRun bound level .pair (electionAVMixedSymZeroArray bound) native=some h ∧
      electionAVMixedBlockTwoLevel bound level (electionAVMixedSymZeroArray bound) stock native=some two ∧
      ElectionAVMixedArrayModels bound
        (electionAVMixedMul two.fst (electionAVMixedBlockBarPM (electionAVMixedSymZeroArray bound) h two.snd))
        (electionRMTRingGenuineRootedLevelSource bound level
          (electionRationalCycleMul bound (electionRMTRingRawBoundaryMonomial 2 1)
            (electionRMTNativeIndexComponent bound (fun profile=>electionRMTMarkedMNumericFixedCount profile true)))) ∧
      ElectionAVMixedArrayModels bound (electionAVMixedZeroLike (electionAVMixedSymZeroArray bound)) [] := by
  obtain ⟨stock,native,source,h,two,constructed,nDone,sDone,nH,nTwo,ordinary,hole⟩:=
    election_M_pair_rooted_ENTIRE_original_signed_CONSTRUCTOR_NETWORK_actual_NATIVE_complete_exchange_packet_BOTH_original_BODY_sources_ALL_levels_WORDS
      bound boundPositive level positive
  have body:=election_M_pair_ENTIRE_literal_exchange_BODY_packet_IS_independent_original_GRAPH_counter_with_actual_TWO_cycle_poles bound
  have rooted:=election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_preserves_ALL_WORD_equality bound level _ _ body.1
  refine ⟨stock,native,source,h,two,constructed,nDone,sDone,nH,nTwo,?_,?_⟩
  · exact election_AV_word_identification_ENTIRE_native_array_models_transport_ALL_original_WORD_observations bound _ _ _ ordinary rooted
  · exact election_AV_word_identification_ENTIRE_native_array_models_transport_ALL_original_WORD_observations bound _ _ _ hole
      (election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_ZERO bound level)

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Every partial ACTUAL completed-store hC/hD loop has its full
projected original rooted S dictionary exponent, at every word. -/
theorem election_M_rooted_ENTIRE_actual_SOURCE_CC_DD_ALL_partial_exponent_states_ARE_original_projected_ROOTED_S
    (bound level : Nat) (positive : 0<level) (isC : Bool)
    (store : ElectionAVNetworkLevelStore ElectionAVSourceCycleDual)
    (domain : ElectionAVNetworkLevelStoreDomain bound 0 store)
    (graph : ElectionAVNetworkOriginalProjectedStoreModels bound store) :
    ∀ steps,steps≤bound/level→∃ exponent,
      electionAVSourceBlockExponentRun bound (if isC then .cc else .dd) level store steps=some exponent ∧
      ElectionAVNetworkWordSame exponent
        (electionAVNetworkCycleExponent bound level
          (electionRMTLiteralFirstInputZero (electionRationalCycleAdams bound
            (electionAVSourceGenuineSeriesDualPort bound (if isC then .c else .d)).fst level))
          (fun higher=>electionRMTLiteralFirstInputZero (electionRationalCycleAdams bound
            (electionAVSourceGenuineSeriesDualPort bound (if isC then .c else .d)).fst higher)) steps) := by
  have stride : electionAVBlockExponentStride level (if isC then .cc else .dd)=level:=by cases isC <;> rfl
  have weight (k : Nat) : electionAVBlockExponentWeight (if isC then .cc else .dd) k=mkRat 1 k:=by cases isC <;> rfl
  have operand (fields : ElectionAVNetworkInnerRunResult ElectionAVSourceCycleDual) :
      electionAVSourceBlockExponentOperand bound (if isC then .cc else .dd) fields=(fields.series (if isC then .c else .d)).fst:=by cases isC <;> rfl
  intro steps
  induction steps with
  | zero=>intro _;exact ⟨[],rfl,fun _=>rfl⟩
  | succ steps ih=>
    intro within
    obtain ⟨previous,done,same⟩:=ih (by omega)
    have reached : level*(steps+1)≤bound:=by
      simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le positive).mp within
    obtain ⟨fields,read⟩:=(domain (level*(steps+1))).mpr ⟨Nat.mul_pos positive (by omega),reached⟩
    have cols:=((graph _ fields read).2.2.1 (if isC then .c else .d)).1
    change ElectionAVNetworkWordSame (fields.series (if isC then .c else .d)).fst
      (electionRMTLiteralFirstInputZero (electionRationalCycleAdams bound
        (electionAVSourceGenuineSeriesDualPort bound (if isC then .c else .d)).fst (level*(steps+1)))) at cols
    have selected : ElectionAVNetworkWordSame (fields.series (if isC then .c else .d)).fst
        (if steps+1=1 then electionRMTLiteralFirstInputZero (electionRationalCycleAdams bound
          (electionAVSourceGenuineSeriesDualPort bound (if isC then .c else .d)).fst level)
        else electionRMTLiteralFirstInputZero (electionRationalCycleAdams bound
          (electionAVSourceGenuineSeriesDualPort bound (if isC then .c else .d)).fst (level*(steps+1)))):=by
      by_cases live : steps+1=1
      · rw [live,Nat.mul_one] at cols
        rw [ite_eq_left live]
        exact cols
      · rw [ite_eq_right live]
        exact cols
    refine ⟨electionRationalCycleAdd bound [previous,electionRationalCycleScale bound
      (fields.series (if isC then .c else .d)).fst (mkRat 1 (steps+1))],?_,?_⟩
    · rw [electionAVSourceBlockExponentRun,done,stride,read]
      simp only [Bind.bind,Option.bind,Pure.pure,operand,weight]
    · exact election_AV_word_identification_ENTIRE_ADD_preserves_ALL_WORD_observations bound _ _
        (.cons same (.cons (election_AV_word_identification_ENTIRE_SCALE_preserves_ALL_WORD_observations bound _ _ selected (mkRat 1 (steps+1))) .nil))

/-- Actual N//level CC/DD source exponent and exp retain the genuine
rooted MSET Adams port, with the p1 mask AFTER Adams, at every word.
Omitted periods vanish by original positive graph support. -/
theorem election_M_rooted_ENTIRE_actual_SOURCE_CC_DD_MSET_producer_IS_projected_genuine_ROOTED_MSET_ALL_WORDS
    (bound level : Nat) (positive : 0<level) (isC : Bool)
    (store : ElectionAVNetworkLevelStore ElectionAVSourceCycleDual)
    (domain : ElectionAVNetworkLevelStoreDomain bound 0 store)
    (graph : ElectionAVNetworkOriginalProjectedStoreModels bound store) :
    ∃ result,electionAVSourceBlockMsetRun bound level (if isC then .cc else .dd) store=some result ∧
      ElectionAVNetworkWordSame result
        (electionRMTLiteralFirstInputZero (electionRationalCycleAdams bound
          (electionRationalCycleMset bound (electionAVSourceGenuineSeriesDualPort bound (if isC then .c else .d)).fst) level)) := by
  let table:=(electionAVSourceGenuineSeriesDualPort bound (if isC then .c else .d)).fst
  obtain ⟨exponent,done,same⟩:=election_M_rooted_ENTIRE_actual_SOURCE_CC_DD_ALL_partial_exponent_states_ARE_original_projected_ROOTED_S
    bound level positive isC store domain graph (bound/level) (Nat.le_refl _)
  have stride : electionAVBlockExponentStride level (if isC then .cc else .dd)=level:=by cases isC <;> rfl
  refine ⟨electionRationalCycleExp0 bound exponent,?_,?_⟩
  · rw [electionAVSourceBlockMsetRun,stride,done];rfl
  · have filter:=election_AV_pone_projection_ENTIRE_actual_selected_hC_hD_preserves_literal_restriction bound level
      (electionRMTLiteralFirstInputZero (electionRationalCycleAdams bound table level)) (electionRationalCycleAdams bound table level)
      (fun higher=>electionRMTLiteralFirstInputZero (electionRationalCycleAdams bound table higher))
      (fun higher=>electionRationalCycleAdams bound table higher)
      (election_AV_pone_projection_ENTIRE_literal_FILTER_models_original_source _)
      (fun higher=>election_AV_pone_projection_ENTIRE_literal_FILTER_models_original_source _) (bound/level)
    have expFilter:=election_AV_pone_projection_ENTIRE_factorial_EXP_models_literal_restriction bound _ _ filter
    have genuine:=election_AV_network_genuine_ENTIRE_actual_selected_EXP_IS_Adams_genuine_MSET bound level positive table
      (election_AV_network_genuine_ENTIRE_ALL_original_S_stocks_have_positive_degree bound (if isC then .c else .d))
    intro observe
    refine (election_rational_cycle_ENTIRE_exp0_observation_congr bound _ _ same observe).trans ?_
    refine (expFilter observe).trans ((genuine (electionAVNetworkPoneObservation observe)).trans ?_)
    exact (election_rmt_sparse_ENTIRE_literal_FIRST_input_ZERO_observation _ observe).symm

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The literal MD dictionary equals the independently counted
WHOLE original D-assembly source at ALL words and the same cutoff. -/
theorem election_M_rooted_ENTIRE_literal_MD_IS_independent_original_D_ASSEMBLY_native_counter_ALL_WORDS
    (bound : Nat) : ElectionAVNetworkWordSame (electionOriginalMDScalarSourceIndex bound)
      (electionRMTNativeIndexComponent bound electionOriginalNumericDAssemblyCount) := by
  have properties:=(election_M_source_ENTIRE_literal_MD_and_actual_POINTED_MD_dictionaries_HAVE_complete_alphabets bound).1
  apply election_rational_cycle_ENTIRE_numeric_getters_complete_observation bound _ _ properties.1
    (election_rmt_sparse_ENTIRE_native_component_unique bound _) properties.2.1
    (election_rmt_sparse_ENTIRE_native_component_ordered bound _) properties.2.2.1
    (election_rmt_sparse_ENTIRE_native_component_positive_keys bound _) properties.2.2.2
    (election_rational_cycle_ENTIRE_clean_bounded bound _)
  intro profile within
  rw [election_P_A_scalar_ENTIRE_literal_MD_source_ALL_original_D_ASSEMBLY_coefficient bound profile within,
    election_rmt_sparse_ENTIRE_native_component_ALL_profile_getter bound _
      election_parallel_numeric_D_ENTIRE_actual_FULL_D_count_PROFILE_inventory_invariant,ite_eq_left within]
  rfl

/-- The shifted MD ordinary BODY port equals literal MD at the
production cutoff, DERIVED from the complete original assembly count. -/
theorem election_M_rooted_ENTIRE_shifted_MD_BODY_ordinary_IS_same_literal_MD_ALL_WORDS
    (bound : Nat) : ElectionAVNetworkWordSame (electionMSourceGenuineMDBodyDual bound).fst
      (electionOriginalMDScalarSourceIndex bound) := by
  have low:=election_M_rooted_ENTIRE_literal_MD_IS_independent_original_D_ASSEMBLY_native_counter_ALL_WORDS bound
  have high:=election_M_rooted_ENTIRE_literal_MD_IS_independent_original_D_ASSEMBLY_native_counter_ALL_WORDS (bound+1)
  intro observe
  change electionRationalCycleObservation (electionRationalCycleAdams bound (electionOriginalMDScalarSourceIndex (bound+1)) 1) observe=_
  rw [election_rational_cycle_ENTIRE_Adams_observation]
  refine (high _).trans ?_
  have project:=election_RM_source_ENTIRE_original_native_BODY_N_projection_from_N_plus_ONE_ALL_WORDS
    electionOriginalNumericDAssemblyCount election_parallel_numeric_D_ENTIRE_actual_FULL_D_count_PROFILE_inventory_invariant bound observe
  refine Eq.trans ?_ ((project.symm).trans (low observe).symm)
  apply congrArg (electionRationalCycleObservation _)
  funext word
  simp only [Nat.mul_one,electionPowerSumAdamsKey]
  change (if word.sum≤bound then observe (word.map id) else 0)=_
  rw [List.map_id]

/-- The shifted MC port has its SAME genuine scalar MSET at the
actual cutoff; the C/D physical graph mirror is protected. -/
theorem election_M_rooted_ENTIRE_shifted_MC_BODY_ordinary_IS_same_literal_MC_ALL_WORDS
    (bound : Nat) : ElectionAVNetworkWordSame (electionMSourceGenuineMCBodyDual bound).fst
      (electionOriginalMCScalarSourceIndex bound) := by
  have same:=election_M_rooted_ENTIRE_shifted_MD_BODY_ordinary_IS_same_literal_MD_ALL_WORDS bound
  change ElectionAVNetworkWordSame (electionRationalCycleAdams bound (electionOriginalMCScalarSourceIndex (bound+1)) 1) _
  rw [(election_BC_mirror_ENTIRE_literal_MC_AND_k_ONE_marked_MC_EQUAL_MD (bound+1)).1,
    (election_BC_mirror_ENTIRE_literal_MC_AND_k_ONE_marked_MC_EQUAL_MD bound).1]
  exact same

/-- Actual ordinary C/D MSET BODY ports are the MSET of the SAME
unfuelled original S BODY graph dictionary, with the shifted bound
removed by the whole-assembly proof above. -/
theorem election_M_rooted_ENTIRE_BOTH_shifted_MC_MD_BODY_ordinary_ARE_genuine_MSET_of_original_UNFUELLED_S
    (bound : Nat) (isC : Bool) : ElectionAVNetworkWordSame
      (if isC then (electionMSourceGenuineMCBodyDual bound).fst else (electionMSourceGenuineMDBodyDual bound).fst)
      (electionRationalCycleMset bound (electionRMTNativeIndexComponent bound
        (electionOriginalNumericSResidualSourceEvaluator (if isC then .c else .d)))) := by
  cases isC
  · exact election_M_rooted_ENTIRE_shifted_MD_BODY_ordinary_IS_same_literal_MD_ALL_WORDS bound
  · exact election_M_rooted_ENTIRE_shifted_MC_BODY_ordinary_IS_same_literal_MC_ALL_WORDS bound

/-- The C/D BODY MSET port substitutes actual articulation children,
including EVERY cutoff, then undergoes the actual Adams/p1 order. -/
theorem election_M_rooted_ENTIRE_projected_genuine_ROOTED_MSET_IS_shifted_MC_MD_BODY_ROOTED_LEVEL
    (bound level : Nat) (_positive : 0<level) (isC : Bool) : ElectionAVNetworkWordSame
      (electionRMTLiteralFirstInputZero (electionRationalCycleAdams bound
        (electionRationalCycleMset bound (electionAVSourceGenuineSeriesDualPort bound (if isC then .c else .d)).fst) level))
      (electionRMTRingGenuineRootedLevelSource bound level
        (if isC then (electionMSourceGenuineMCBodyDual bound).fst else (electionMSourceGenuineMDBodyDual bound).fst)) := by
  let raw:=electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator (if isC then .c else .d))
  let inner:=electionBlockTreeActualRootedArticulationSource bound
  have child:=election_M_rooted_ENTIRE_genuine_S_ROOTED_port_IS_original_UNFUELLED_BODY_ARTICULATION_COMPOSE bound (if isC then .c else .d)
  have source:=election_M_rooted_ENTIRE_BOTH_shifted_MC_MD_BODY_ordinary_ARE_genuine_MSET_of_original_UNFUELLED_S bound isC
  have composed : ElectionAVNetworkWordSame
      (electionRationalCycleCompose bound
        (if isC then (electionMSourceGenuineMCBodyDual bound).fst else (electionMSourceGenuineMDBodyDual bound).fst) inner)
      (electionRationalCycleMset bound (electionAVSourceGenuineSeriesDualPort bound (if isC then .c else .d)).fst):=by
    intro observe
    rw [election_rational_cycle_ENTIRE_compose_observation]
    refine (source _).trans ?_
    rw [←election_rational_cycle_ENTIRE_compose_observation]
    refine (election_rational_cycle_ENTIRE_literal_MSET_COMPOSE_observation bound raw inner
      (election_network_rooted_ENTIRE_actual_ARTICULATION_source_MINIMUM_degree_ONE bound) observe).trans ?_
    exact election_AV_MD_source_ENTIRE_MSET_observation_congr bound _ _ (fun obs=>(child obs).symm) observe
  intro observe
  rw [electionRMTRingGenuineRootedLevelSource,election_rmt_sparse_ENTIRE_literal_FIRST_input_ZERO_observation,
    election_rmt_sparse_ENTIRE_literal_FIRST_input_ZERO_observation,election_rational_cycle_ENTIRE_Adams_observation,
    election_rational_cycle_ENTIRE_Adams_observation]
  exact (composed _).symm

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The actual pointed MC/MD BODY column is the genuine MSET times
ONE actual pointed S child. The fixed-private-none population and
ordinary shifted-cutoff bridge are retained. -/
theorem election_M_rooted_ENTIRE_genuine_MC_MD_BODY_pointed_IS_ordinary_times_original_POINTED_S_ALL_WORDS
    (bound : Nat) (isC : Bool) : ElectionAVNetworkWordSame
      (if isC then (electionMSourceGenuineMCBodyDual bound).snd else (electionMSourceGenuineMDBodyDual bound).snd)
      (electionRationalCycleMul bound
        (if isC then (electionMSourceGenuineMCBodyDual bound).fst else (electionMSourceGenuineMDBodyDual bound).fst)
        (electionRMOriginalSeriesBodyDual bound (if isC then .c else .d)).snd) := by
  have scalar:=election_M_rooted_ENTIRE_BOTH_shifted_MC_MD_BODY_ordinary_ARE_genuine_MSET_of_original_UNFUELLED_S bound isC
  have product:=election_rational_cycle_ENTIRE_mul_left_observation_congr bound _ _
    (electionRMOriginalSeriesBodyDual bound (if isC then .c else .d)).snd (fun observe=>(scalar observe).symm)
  cases isC <;> exact product

/-- BOTH actual source MC/MD columns are the original genuine BODY
ports under the exact rooted level transformation. Every ordinary
source loop and pointed child comes from the SAME completed store. -/
theorem election_M_rooted_ENTIRE_actual_SOURCE_CC_DD_MSET_duals_ARE_genuine_MC_MD_BODY_BOTH_ROOTED_LEVEL_models
    (bound level : Nat) (positive : 0<level) (isC : Bool)
    (store : ElectionAVNetworkLevelStore ElectionAVSourceCycleDual)
    (domain : ElectionAVNetworkLevelStoreDomain bound 0 store)
    (graph : ElectionAVNetworkOriginalProjectedStoreModels bound store)
    (fields : ElectionAVNetworkInnerRunResult ElectionAVSourceCycleDual) (read : store level=some fields) :
    ∃ result,electionAVSourceBlockMsetRun bound level (if isC then .cc else .dd) store=some result ∧
      ElectionRMTRingRootedLevelDualModels bound level
        (result,electionRationalCycleMul bound result (fields.series (if isC then .c else .d)).snd)
        (if isC then electionMSourceGenuineMCBodyDual bound else electionMSourceGenuineMDBodyDual bound) := by
  obtain ⟨result,done,ordinary⟩:=election_M_rooted_ENTIRE_actual_SOURCE_CC_DD_MSET_producer_IS_projected_genuine_ROOTED_MSET_ALL_WORDS
    bound level positive isC store domain graph
  have scalar : ElectionAVNetworkWordSame result
      (electionRMTRingGenuineRootedLevelSource bound level
        (if isC then (electionMSourceGenuineMCBodyDual bound).fst else (electionMSourceGenuineMDBodyDual bound).fst)):=
    fun observe=>(ordinary observe).trans
      (election_M_rooted_ENTIRE_projected_genuine_ROOTED_MSET_IS_shifted_MC_MD_BODY_ROOTED_LEVEL bound level positive isC observe)
  have input:=((election_RM_production_ENTIRE_actual_original_SP_level_inputs_BOTH_BODY_models bound level fields (graph level fields read).2.2).1 (if isC then .c else .d)).2
  have multiplied:=election_AV_word_identification_ENTIRE_MUL_preserves_ALL_WORD_observations bound _ _ _ _ scalar input
  have transformed:=election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_CAUCHY_MUL bound level positive
    (if isC then (electionMSourceGenuineMCBodyDual bound).fst else (electionMSourceGenuineMDBodyDual bound).fst)
    (electionRMOriginalSeriesBodyDual bound (if isC then .c else .d)).snd
  have target:=election_ring_production_ENTIRE_genuine_LEVEL_SOURCE_preserves_ALL_WORD_equality bound level _ _
    (election_M_rooted_ENTIRE_genuine_MC_MD_BODY_pointed_IS_ordinary_times_original_POINTED_S_ALL_WORDS bound isC)
  have pointed : ElectionAVNetworkWordSame (electionRationalCycleMul bound result (fields.series (if isC then .c else .d)).snd)
      (electionRMTRingGenuineRootedLevelSource bound level
        (if isC then (electionMSourceGenuineMCBodyDual bound).snd else (electionMSourceGenuineMDBodyDual bound).snd)):=
    fun observe=>(multiplied observe).trans ((transformed observe).symm.trans (target observe).symm)
  refine ⟨result,done,?_⟩
  cases isC <;> exact ⟨scalar,pointed⟩

/-- The COMPLETE literal PGOOD on the actual ordinary MC/MD exp
results and same completed original S fields is the independently
counted genuine original BODY PGOOD in BOTH rooted columns. -/
theorem election_M_rooted_ENTIRE_actual_SOURCE_complete_PGOOD_ARE_original_BODY_BOTH_ROOTED_LEVEL_models
    (bound level : Nat) (positive : 0<level)
    (store : ElectionAVNetworkLevelStore ElectionAVSourceCycleDual)
    (domain : ElectionAVNetworkLevelStoreDomain bound 0 store)
    (graph : ElectionAVNetworkOriginalProjectedStoreModels bound store)
    (fields : ElectionAVNetworkInnerRunResult ElectionAVSourceCycleDual) (read : store level=some fields) :
    ∃ mc md,
      electionAVSourceBlockMsetRun bound level .cc store=some mc ∧
      electionAVSourceBlockMsetRun bound level .dd store=some md ∧
      ElectionRMTRingRootedLevelDualModels bound level
        (electionAVBlockLiteralPGood (electionAVNetworkCycleDualOps bound) fields.series
          (mc,electionRationalCycleMul bound mc (fields.series .c).snd)
          (md,electionRationalCycleMul bound md (fields.series .d).snd))
        (electionMSourceGenuinePGoodBodyDual bound) := by
  obtain ⟨mc,cDone,cModel⟩:=election_M_rooted_ENTIRE_actual_SOURCE_CC_DD_MSET_duals_ARE_genuine_MC_MD_BODY_BOTH_ROOTED_LEVEL_models
    bound level positive true store domain graph fields read
  obtain ⟨md,dDone,dModel⟩:=election_M_rooted_ENTIRE_actual_SOURCE_CC_DD_MSET_duals_ARE_genuine_MC_MD_BODY_BOTH_ROOTED_LEVEL_models
    bound level positive false store domain graph fields read
  have input:=(election_RM_production_ENTIRE_actual_original_SP_level_inputs_BOTH_BODY_models bound level fields (graph level fields read).2.2).1
  exact ⟨mc,md,cDone,dDone,election_AV_block_ENTIRE_actual_PGOOD_formula_ALL_WORD_dual_models
    (election_ring_production_POINTED_ENTIRE_actual_BOTH_DUAL_ops_preserve_genuine_LEVEL_SOURCE bound level positive)
    fields.series (electionRMOriginalSeriesBodyDual bound) input _ _ _ _ cModel dModel⟩

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Exact supplied bare M term: TWO ordinary boundary vertices,
complete independently counted PGOOD, original exchanged-pole packet,
and the literal TWO-orientation normalization in BOTH columns. -/
noncomputable def electionMOriginalLiteralBareMultiedgeBodyDual (bound : Nat) : ElectionAVSourceCycleDual :=
  let ops:=electionAVNetworkCycleDualOps bound
  let xd:=(electionRMTRingRawBoundaryMonomial 1 1,electionRationalCycleOne)
  ops.scale (ops.add (ops.mul (ops.mul xd xd) (electionMSourceGenuinePGoodBodyDual bound))
    [electionMOriginalExchangeBodyDual bound]) (mkRat 1 2)

end ReducibleFlow.Formal

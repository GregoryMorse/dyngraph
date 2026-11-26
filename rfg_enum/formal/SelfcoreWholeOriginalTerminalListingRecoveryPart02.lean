module
public import MarkedPermutationRestriction
public import FixedRootPermutationRestriction
public import TowerAncestorHistogramPrefix
public import MarkedTowerPlacementCoreShape
public import WeightedIntegerPiSums
public import StandaloneSelfcoreLift
public import MarkedTowerPlacementRootValidity
public import ComputablePopulationMatrices
public import OeisLabeledElectionExports
public import OeisStrongNoHeaderExports
public import PhysicalCoreInflationNativeWords
public import SelfcoreChainFixedProfileCount
public import ColoredLabelIsomorphisms
public import DoublyPointedLabels
public import SelfcoreLiteralNativeOwnerCoordinates
public import SelfcoreLiteralRecoveredTerminalData
public import SelfcoreChainLabelBijection
public import SelfcoreLiteralNativeWholeCodeInjectivity
public import SelfcoreWholeNativeOriginalBodyOrder
public import SelfcoreWholeChainOriginalBodyRecovery
public import SelfcoreWholeChainCanonicalReturnRecovery
public import SelfcoreWholeChainSourceMinimumRecovery
public import SelfcoreOriginalAncestorChainLevels
public import SelfcoreNativeChainCorePreservation
public import SelfcoreOriginalTerminalTaggedStateIso
public import SelfcoreOriginalCanonicalSourceOrderUnique
public import SelfcoreNativeAncestorPrefixStability
public import SelfcoreOriginalOuterACompletePinned
public import SelfcoreLiteralOuterAWholeRecovery
public import SelfcoreOriginalCanonicalNativeStepFactorization
public import SelfcoreOriginalCanonicalPhysicalPrefixUnique
public import SelfcoreOriginalCanonicalWholeRecoveryUnique
public import SelfcoreOriginalCanonicalCompleteSeedIsoUnique
public import SelfcoreOriginalOuterACompleteMatrixUnique
import all SelfcoreWholeMarkedMExtractionReadiness
public import SelfcoreWholeOriginalTerminalListingRecoveryPart01
import all SelfcoreWholeOriginalTerminalListingRecoveryPart01

@[expose] public section

-- Exact terminal listing transport through actual generated-package recovery.
namespace ReducibleFlow.Formal
open Classical

section
variable (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
  (shape : CoreSelfcoreShape state) (m : state.carrier)
  (marks : ∀ a,state.marks a → a=state.header ∨ a=m)
  (node : OriginalTowerReturnNode state)
  (least : OriginalLeastFatMarkNode state m node.region node.entry.val)
  {depth : Nat} (frame : TowerPhysicalAncestorFrame state depth)
  (region : frame.region depth=node.region)

theorem selfcore_original_terminal_complete_FS_ENTIRE_body_order (atEntry : m=node.entry.val) :
    let seed := selfcoreOriginalTerminalCompleteFSChainStart state loopless shape m marks node least frame region
    let iso := selfcoreOriginalTerminalCompleteFSTaggedIso state loopless shape m marks node least frame region atEntry
    (subtypeListing state.vertices node.region).elements.map
      (selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh).forward=seed.vertices.elements := by
  intro seed iso
  have fixed : ∀ a,(selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh).forward a=a := by
    intro a
    have coordinates := selfcore_return_iso_WHOLE_body_ALL_forward_coordinates iso.graph iso.fresh a
    change some a=some ((selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh).forward a) at coordinates
    exact (Option.some.inj coordinates).symm
  change _=(subtypeListing state.vertices node.region).elements
  exact (List.map_congr_left (fun a _ => fixed a)).trans (List.map_id _)

theorem selfcore_original_terminal_complete_Is_ENTIRE_body_order
    (valid : (node.returnState state).AllMarksValid) (marked : state.marks m) (different : m≠node.entry.val) :
    let seed := selfcoreOriginalTerminalCompleteIsChainStart state loopless shape m marks node least frame region valid marked different
    let iso := selfcoreOriginalTerminalCompleteIsTaggedIso state loopless shape m marks node least frame region valid marked different
    (subtypeListing state.vertices node.region).elements.map
      (selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh).forward=seed.vertices.elements := by
  intro seed iso
  apply selfcore_ordered_subtype_lists_equal_of_values
  refine (List.map_map (f := (selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh).forward) (g := fun a : seed.carrier => a.val) (l := (subtypeListing state.vertices node.region).elements)).trans ?_
  have coordinate : ∀ a,((selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh).forward a).val=some a := by
    intro a
    have values := selfcore_return_iso_WHOLE_body_ALL_forward_coordinates iso.graph iso.fresh a
    have encoded : iso.graph.forward (some a)=some (⟨some a,by intro same; cases same⟩ : LevelReturnSurvivor (node.returnState state).carrier none) := by
      change levelReturnEncode (none : (node.returnState state).carrier) (some a)=_
      exact level_return_encode_survivor none ⟨some a,by intro same; cases same⟩
    exact congrArg Subtype.val (Option.some.inj (values.symm.trans encoded))
  have words : (subtypeListing state.vertices node.region).elements.map
      (fun a => ((selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh).forward a).val)=
      (subtypeListing state.vertices node.region).elements.map some := by
    apply List.map_congr_left
    intro a _
    exact coordinate a
  change _=(subtypeListing (optionListing (subtypeListing state.vertices node.region)) (fun a => a≠none)).elements.map Subtype.val
  exact words.trans (selfcore_option_survivor_listing_ENTIRE_some_word _).symm

theorem selfcore_original_terminal_complete_native_seed_ENTIRE_ordered_iso_exists
    (valid : (node.returnState state).AllMarksValid) (marked : state.marks m) :
    let seed := selfcoreOriginalTerminalCompleteNativeSeed state loopless shape m marks node least frame region valid marked
    ∃ iso : SelfcoreNativeChainStateIso
      (selfcoreOriginalNodePhysicalChainState state loopless node frame depth (by omega) region ⟨m,least.2.1⟩) seed,
      (subtypeListing state.vertices node.region).elements.map
        (selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh).forward=seed.vertices.elements := by
  unfold selfcoreOriginalTerminalCompleteNativeSeed
  split
  · rename_i same
    exact ⟨selfcoreOriginalTerminalCompleteFSTaggedIso state loopless shape m marks node least frame region same,
      selfcore_original_terminal_complete_FS_ENTIRE_body_order state loopless shape m marks node least frame region same⟩
  · rename_i same
    exact ⟨selfcoreOriginalTerminalCompleteIsTaggedIso state loopless shape m marks node least frame region valid marked same,
      selfcore_original_terminal_complete_Is_ENTIRE_body_order state loopless shape m marks node least frame region valid marked same⟩
end

theorem selfcore_native_tagged_iso_ENTIRE_order_trans {parts : Nat}
    {first second third : SelfcoreNativeChainState parts}
    (one : SelfcoreNativeChainStateIso first second) (two : SelfcoreNativeChainStateIso second third)
    (orderOne : first.vertices.elements.map (selfcoreReturnIsoWholeBodyLabels one.graph one.fresh).forward=second.vertices.elements)
    (orderTwo : second.vertices.elements.map (selfcoreReturnIsoWholeBodyLabels two.graph two.fresh).forward=third.vertices.elements) :
    first.vertices.elements.map (selfcoreReturnIsoWholeBodyLabels (one.trans two).graph (one.trans two).fresh).forward=third.vertices.elements := by
  have coordinates : ∀ a,(selfcoreReturnIsoWholeBodyLabels (one.trans two).graph (one.trans two).fresh).forward a=
      (selfcoreReturnIsoWholeBodyLabels two.graph two.fresh).forward
        ((selfcoreReturnIsoWholeBodyLabels one.graph one.fresh).forward a) := by
    intro a
    apply Option.some.inj
    have composite := selfcore_return_iso_WHOLE_body_ALL_forward_coordinates (one.trans two).graph (one.trans two).fresh a
    have initial := selfcore_return_iso_WHOLE_body_ALL_forward_coordinates one.graph one.fresh a
    have final := selfcore_return_iso_WHOLE_body_ALL_forward_coordinates two.graph two.fresh
      ((selfcoreReturnIsoWholeBodyLabels one.graph one.fresh).forward a)
    change two.graph.forward (one.graph.forward (some a))=_ at composite
    exact composite.symm.trans ((congrArg two.graph.forward initial).trans final)
  calc
    _ = first.vertices.elements.map (fun a => (selfcoreReturnIsoWholeBodyLabels two.graph two.fresh).forward
        ((selfcoreReturnIsoWholeBodyLabels one.graph one.fresh).forward a)) := List.map_congr_left (fun a _ => coordinates a)
    _ = (first.vertices.elements.map (selfcoreReturnIsoWholeBodyLabels one.graph one.fresh).forward).map
        (selfcoreReturnIsoWholeBodyLabels two.graph two.fresh).forward := (List.map_map ..).symm
    _ = _ := (congrArg (fun word => word.map (selfcoreReturnIsoWholeBodyLabels two.graph two.fresh).forward) orderOne).trans orderTwo

section
variable (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
  (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
  (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
  (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
    {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
      (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))

theorem selfcore_WHOLE_generated_terminal_recovery_ENTIRE_ordered_tagged_iso_exists
    (flat : Acyclic (deleteVertex (fun a b => state.returned.graph.val (some a) (some b)) state.point))
    (fat : ∃ a : state.carrier,a≠state.mark) (valid : T1T2Collapse state.returned.graph.val (some state.mark))
    (core : SelfcoreNativeChainStateCore state) :
    ∃ iso : SelfcoreNativeChainStateIso state
      (selfcoreWholeCanonicalRecoveredTerminalSeed levels state code size primitive matrix flat fat valid core),
      state.vertices.elements.map (selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh).forward=
        (selfcoreWholeCanonicalRecoveredTerminalSeed levels state code size primitive matrix flat fat valid core).vertices.elements := by
  let actual := selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix
  let node := selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix
  let frame := selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix
  let least := selfcore_whole_canonical_terminal_seed_ENTIRE_least_node levels state code size primitive matrix flat fat
  let m : actual.carrier := Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark
  have sameMark : (selfcoreWholeCanonicalTerminalBodyLabels levels state code size primitive matrix).forward state.mark=
      (⟨m,least.2.1⟩ : {v // node.region v}) :=
    Subtype.ext (selfcore_whole_canonical_terminal_mark_ALL_physical_coordinates levels state code size primitive matrix)
  have physical := congrArg (fun mark => selfcoreOriginalNodePhysicalChainState actual
    (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).property.2.1 node frame
    (levels.length+1) (by omega) rfl mark) sameMark
  have initialOrder : ∃ iso : SelfcoreNativeChainStateIso state
      (selfcoreWholeCanonicalTerminalPhysicalSeed levels state code size primitive matrix),
      state.vertices.elements.map (selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh).forward=
        (selfcoreWholeCanonicalTerminalPhysicalSeed levels state code size primitive matrix).vertices.elements := by
    let iso := selfcoreWholeCanonicalTerminalSeedIso levels state code size primitive matrix
    refine ⟨iso,?_⟩
    have coordinates : ∀ a,(selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh).forward a=
        (selfcoreWholeCanonicalTerminalBodyLabels levels state code size primitive matrix).forward a := by
      intro a
      apply Option.some.inj
      exact (selfcore_return_iso_WHOLE_body_ALL_forward_coordinates iso.graph iso.fresh a).symm.trans
        (selfcore_whole_canonical_terminal_return_ALL_original_coordinates levels state code size primitive matrix a)
    exact (List.map_congr_left (fun a _ => coordinates a)).trans
      (selfcore_whole_canonical_terminal_seed_ENTIRE_order levels state code size primitive matrix)
  have moved := Eq.mp (congrArg (fun target : SelfcoreNativeChainState (levels.length+1) =>
    ∃ iso : SelfcoreNativeChainStateIso state target,
      state.vertices.elements.map (selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh).forward=target.vertices.elements) physical) initialOrder
  obtain ⟨initial,initialWord⟩ := moved
  obtain ⟨terminal,terminalWord⟩ := selfcore_original_terminal_complete_native_seed_ENTIRE_ordered_iso_exists actual
    (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).property.2.1
    (selfcore_literal_WHOLE_native_chain_outer_original_core_acceptance levels state code core size primitive matrix)
    m (fun _ marked => Or.inr marked) node least frame rfl
    (selfcore_whole_canonical_terminal_node_ALL_marks_valid levels state code size primitive matrix valid) rfl
  exact ⟨initial.trans terminal,selfcore_native_tagged_iso_ENTIRE_order_trans initial terminal initialWord terminalWord⟩
end
end ReducibleFlow.Formal

-- Exact selector order, including dependent FS/Is casts.
namespace ReducibleFlow.Formal
open Classical

theorem selfcore_order_transport_mpr_HEq {A B : Sort u} (same : A=B) (a : B) : HEq (Eq.mpr same a) a := by
  cases same
  rfl

theorem selfcore_tagged_state_order_transport_HEq {parts : Nat} {source first second : SelfcoreNativeChainState parts}
    (same : first=second) (one : SelfcoreNativeChainStateIso source first)
    (two : SelfcoreNativeChainStateIso source second) (isos : HEq one two)
    (ordered : source.vertices.elements.map (selfcoreReturnIsoWholeBodyLabels one.graph one.fresh).forward=first.vertices.elements) :
    source.vertices.elements.map (selfcoreReturnIsoWholeBodyLabels two.graph two.fresh).forward=second.vertices.elements := by
  cases same
  have equal := eq_of_heq isos
  cases equal
  exact ordered

section
variable (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
  (shape : CoreSelfcoreShape state) (m : state.carrier)
  (marks : ∀ a,state.marks a → a=state.header ∨ a=m)
  (node : OriginalTowerReturnNode state)
  (least : OriginalLeastFatMarkNode state m node.region node.entry.val)
  {depth : Nat} (frame : TowerPhysicalAncestorFrame state depth)
  (region : frame.region depth=node.region)


theorem selfcore_original_terminal_complete_NATIVE_selector_FS_HEq (valid : (node.returnState state).AllMarksValid) (marked : state.marks m)
    (same : m=node.entry.val) :
    HEq (selfcoreOriginalTerminalCompleteNativeSeedIso state loopless shape m marks node least frame region valid marked)
      (selfcoreOriginalTerminalCompleteFSTaggedIso state loopless shape m marks node least frame region same) := by
  unfold selfcoreOriginalTerminalCompleteNativeSeedIso
  simp only [dite_eq_left same]
  exact selfcore_order_transport_mpr_HEq _ _

theorem selfcore_original_terminal_complete_NATIVE_selector_Is_HEq (valid : (node.returnState state).AllMarksValid) (marked : state.marks m)
    (different : m≠node.entry.val) :
    HEq (selfcoreOriginalTerminalCompleteNativeSeedIso state loopless shape m marks node least frame region valid marked)
      (selfcoreOriginalTerminalCompleteIsTaggedIso state loopless shape m marks node least frame region valid marked different) := by
  unfold selfcoreOriginalTerminalCompleteNativeSeedIso
  simp only [dite_eq_right different]
  exact selfcore_order_transport_mpr_HEq _ _

theorem selfcore_original_terminal_complete_NATIVE_selector_ENTIRE_body_order
    (valid : (node.returnState state).AllMarksValid) (marked : state.marks m) :
    let seed := selfcoreOriginalTerminalCompleteNativeSeed state loopless shape m marks node least frame region valid marked
    let iso := selfcoreOriginalTerminalCompleteNativeSeedIso state loopless shape m marks node least frame region valid marked
    (subtypeListing state.vertices node.region).elements.map
      (selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh).forward=seed.vertices.elements := by
  by_cases same : m=node.entry.val
  · have seeds : selfcoreOriginalTerminalCompleteFSChainStart state loopless shape m marks node least frame region=
        selfcoreOriginalTerminalCompleteNativeSeed state loopless shape m marks node least frame region valid marked := by
      unfold selfcoreOriginalTerminalCompleteNativeSeed
      rw [dite_eq_left same]
    exact selfcore_tagged_state_order_transport_HEq seeds
      (selfcoreOriginalTerminalCompleteFSTaggedIso state loopless shape m marks node least frame region same)
      (selfcoreOriginalTerminalCompleteNativeSeedIso state loopless shape m marks node least frame region valid marked)
      (selfcore_original_terminal_complete_NATIVE_selector_FS_HEq state loopless shape m marks node least frame region valid marked same).symm
      (selfcore_original_terminal_complete_FS_ENTIRE_body_order state loopless shape m marks node least frame region same)
  · have seeds : selfcoreOriginalTerminalCompleteIsChainStart state loopless shape m marks node least frame region valid marked same=
        selfcoreOriginalTerminalCompleteNativeSeed state loopless shape m marks node least frame region valid marked := by
      unfold selfcoreOriginalTerminalCompleteNativeSeed
      rw [dite_eq_right same]
    exact selfcore_tagged_state_order_transport_HEq seeds
      (selfcoreOriginalTerminalCompleteIsTaggedIso state loopless shape m marks node least frame region valid marked same)
      (selfcoreOriginalTerminalCompleteNativeSeedIso state loopless shape m marks node least frame region valid marked)
      (selfcore_original_terminal_complete_NATIVE_selector_Is_HEq state loopless shape m marks node least frame region valid marked same).symm
      (selfcore_original_terminal_complete_Is_ENTIRE_body_order state loopless shape m marks node least frame region valid marked same)
end
theorem selfcore_order_transport_mp_HEq {A B : Sort u} (same : A=B) (a : A) : HEq (Eq.mp same a) a := by
  cases same
  rfl

section
variable (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
  (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
  (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
  (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
    {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
      (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))

theorem selfcore_WHOLE_generated_terminal_recovery_EXACT_selector_ENTIRE_order
    (flat : Acyclic (deleteVertex (fun a b => state.returned.graph.val (some a) (some b)) state.point))
    (fat : ∃ a : state.carrier,a≠state.mark) (valid : T1T2Collapse state.returned.graph.val (some state.mark))
    (core : SelfcoreNativeChainStateCore state) :
    let iso := selfcoreWholeCanonicalRecoveredTerminalSeedIso levels state code size primitive matrix flat fat valid core
    state.vertices.elements.map (selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh).forward=
      (selfcoreWholeCanonicalRecoveredTerminalSeed levels state code size primitive matrix flat fat valid core).vertices.elements := by
  let actual := selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix
  let node := selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix
  let frame := selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix
  let least := selfcore_whole_canonical_terminal_seed_ENTIRE_least_node levels state code size primitive matrix flat fat
  let m : actual.carrier := Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark
  have sameMark : (selfcoreWholeCanonicalTerminalBodyLabels levels state code size primitive matrix).forward state.mark=
      (⟨m,least.2.1⟩ : {v // node.region v}) :=
    Subtype.ext (selfcore_whole_canonical_terminal_mark_ALL_physical_coordinates levels state code size primitive matrix)
  have physical := congrArg (fun mark => selfcoreOriginalNodePhysicalChainState actual
    (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).property.2.1 node frame
    (levels.length+1) (by omega) rfl mark) sameMark
  let native := selfcoreWholeCanonicalTerminalSeedIso levels state code size primitive matrix
  have initialOrder : state.vertices.elements.map (selfcoreReturnIsoWholeBodyLabels native.graph native.fresh).forward=
        (selfcoreWholeCanonicalTerminalPhysicalSeed levels state code size primitive matrix).vertices.elements := by
    let iso := native
    have coordinates : ∀ a,(selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh).forward a=
        (selfcoreWholeCanonicalTerminalBodyLabels levels state code size primitive matrix).forward a := by
      intro a
      apply Option.some.inj
      exact (selfcore_return_iso_WHOLE_body_ALL_forward_coordinates iso.graph iso.fresh a).symm.trans
        (selfcore_whole_canonical_terminal_return_ALL_original_coordinates levels state code size primitive matrix a)
    exact (List.map_congr_left (fun a _ => coordinates a)).trans
      (selfcore_whole_canonical_terminal_seed_ENTIRE_order levels state code size primitive matrix)
  let initial := Eq.mp (congrArg (fun target => SelfcoreNativeChainStateIso state target) physical)
    (selfcoreWholeCanonicalTerminalSeedIso levels state code size primitive matrix)
  have initialWord := selfcore_tagged_state_order_transport_HEq physical native initial
    (selfcore_order_transport_mp_HEq _ _).symm initialOrder
  let terminal := selfcoreOriginalTerminalCompleteNativeSeedIso actual
    (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).property.2.1
    (selfcore_literal_WHOLE_native_chain_outer_original_core_acceptance levels state code core size primitive matrix)
    m (fun _ marked => Or.inr marked) node least frame rfl
    (selfcore_whole_canonical_terminal_node_ALL_marks_valid levels state code size primitive matrix valid) rfl
  have terminalWord := selfcore_original_terminal_complete_NATIVE_selector_ENTIRE_body_order actual
    (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).property.2.1
    (selfcore_literal_WHOLE_native_chain_outer_original_core_acceptance levels state code core size primitive matrix)
    m (fun _ marked => Or.inr marked) node least frame rfl
    (selfcore_whole_canonical_terminal_node_ALL_marks_valid levels state code size primitive matrix valid) rfl
  exact selfcore_native_tagged_iso_ENTIRE_order_trans initial terminal initialWord terminalWord

theorem selfcore_WHOLE_generated_terminal_recovery_EXACT_selector_ENTIRE_backward_order
    (flat : Acyclic (deleteVertex (fun a b => state.returned.graph.val (some a) (some b)) state.point))
    (fat : ∃ a : state.carrier,a≠state.mark) (valid : T1T2Collapse state.returned.graph.val (some state.mark))
    (core : SelfcoreNativeChainStateCore state) :
    let iso := selfcoreWholeCanonicalRecoveredTerminalSeedIso levels state code size primitive matrix flat fat valid core
    (selfcoreWholeCanonicalRecoveredTerminalSeed levels state code size primitive matrix flat fat valid core).vertices.elements.map
      (selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh).backward=state.vertices.elements := by
  let iso := selfcoreWholeCanonicalRecoveredTerminalSeedIso levels state code size primitive matrix flat fat valid core
  let labels := selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh
  have forward := selfcore_WHOLE_generated_terminal_recovery_EXACT_selector_ENTIRE_order levels state code size primitive matrix flat fat valid core
  have backward := congrArg (fun word => word.map labels.backward) forward
  rw [List.map_map] at backward
  have fixed : state.vertices.elements.map (fun a => labels.backward (labels.forward a))=state.vertices.elements :=
    (List.map_congr_left (fun a _ => labels.left_inverse a)).trans (List.map_id _)
  exact backward.symm.trans fixed
end
end ReducibleFlow.Formal

-- Actual canonical complete-code recovery preserves the independent terminal word.
namespace ReducibleFlow.Formal
open Classical

theorem selfcore_seed_source_cast_ENTIRE_body_order {parts : Nat}
    (first second target : SelfcoreNativeChainState parts) (same : first=second)
    (iso : SelfcoreNativeChainStateIso first target)
    (ordered : first.vertices.elements.map (selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh).forward=target.vertices.elements) :
    second.vertices.elements.map
      (selfcoreReturnIsoWholeBodyLabels (selfcoreReconstructionCastSource first second target same iso).graph
        (selfcoreReconstructionCastSource first second target same iso).fresh).forward=target.vertices.elements := by
  cases same
  exact ordered

theorem selfcore_seed_parts_cast_ENTIRE_body_order {n k : Nat} (sizes : n=k)
    {first second : SelfcoreNativeChainState n} (iso : SelfcoreNativeChainStateIso first second)
    (ordered : first.vertices.elements.map (selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh).forward=second.vertices.elements) :
    (sizes ▸ first : SelfcoreNativeChainState k).vertices.elements.map
      (selfcoreReturnIsoWholeBodyLabels (selfcoreSeedPartsIsoCast sizes iso).graph
        (selfcoreSeedPartsIsoCast sizes iso).fresh).forward=
      (sizes ▸ second : SelfcoreNativeChainState k).vertices.elements := by
  cases sizes
  exact ordered

section
variable (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
  (shape : CoreSelfcoreShape state) (valid : state.AllMarksValid)
  (m : state.carrier) (marked : state.marks m)
  (marks : ∀ a,state.marks a → a=state.header ∨ a=m)
  (terminal : OriginalTowerReturnNode state)
  (least : OriginalLeastFatMarkNode state m terminal.region terminal.entry.val)
  {depth : Nat} (frame : TowerPhysicalAncestorFrame state depth)
  (finalRegion : frame.region depth=terminal.region)

theorem selfcore_original_canonical_COMPLETE_seed_EXACT_iso_ENTIRE_body_order :
    let levels := selfcoreOriginalAncestorNativeMLevels state valid m marked terminal least frame finalRegion
    let physical := selfcoreOriginalCanonicalRecoveryPhysicalState state loopless m terminal least frame finalRegion
      (levels.length+1) (by omega)
      (by have count := selfcore_original_ancestor_NATIVE_M_list_exact_WHOLE_length state valid m marked terminal least frame finalRegion
          have positive := selfcore_original_terminal_complete_frame_depth_positive state terminal frame finalRegion
          change levels.length+1≤depth
          dsimp only [levels]; rw [count]; omega)
    let seed := selfcoreOriginalCanonicalCompleteSeed state loopless shape valid m marked marks terminal least frame finalRegion
    let iso := selfcoreOriginalCanonicalCompleteSeedIso state loopless shape valid m marked marks terminal least frame finalRegion
    physical.vertices.elements.map (selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh).forward=seed.vertices.elements := by
  unfold selfcoreOriginalCanonicalCompleteSeedIso
  dsimp only
  apply selfcore_seed_source_cast_ENTIRE_body_order
  apply selfcore_seed_parts_cast_ENTIRE_body_order
  apply selfcore_seed_source_cast_ENTIRE_body_order
  exact selfcore_original_terminal_complete_NATIVE_selector_ENTIRE_body_order state loopless shape m marks terminal least frame finalRegion
    (selfcore_original_terminal_actual_marked_validity state valid m marked terminal least frame finalRegion) marked
end
theorem selfcore_WHOLE_actual_original_ENTIRE_canonical_COMPLETE_ordered_code_recovered
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
    (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
    (flat : Acyclic (deleteVertex (fun a b => state.returned.graph.val (some a) (some b)) state.point))
    (valid : T1T2Collapse state.returned.graph.val (some state.mark)) (fat : ∃ a : state.carrier,a≠state.mark)
    (core : SelfcoreNativeChainStateCore state) :
    let actual := selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix
    let loopless : Loopless actual.relation := (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).property.2.1
    let m : actual.carrier := Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark
    let shape := selfcore_literal_WHOLE_native_chain_outer_original_core_acceptance levels state code core size primitive matrix
    let ambientValid := (selfcore_literal_WHOLE_actual_chain_AND_outer_extraction_ready levels state code size primitive matrix valid fat).2.1
    let marked : actual.marks m := rfl
    let marks : ∀ a,actual.marks a → a=actual.header ∨ a=m := fun _ h => Or.inr h
    ∀ (terminal : OriginalTowerReturnNode actual) (least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val)
      (depth : Nat) (frame : TowerPhysicalAncestorFrame actual depth)
      (finalRegion : frame.region depth=terminal.region),
    let depthEq : depth=levels.length+1 := (selfcore_WHOLE_arbitrary_original_extraction_depth_AND_M_schedule_recovered
      levels state code size primitive matrix flat valid fat ambientValid marked terminal least frame finalRegion).1
    let bounded : levels.length+1≤depth := by omega
    let nativeTerminal := selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix
    let nativeLeast := selfcore_whole_canonical_terminal_seed_ENTIRE_least_node levels state code size primitive matrix flat fat
    let nativeFrame := selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix
    let terminals : terminal=nativeTerminal := selfcore_original_least_terminal_source_node_unique actual m terminal nativeTerminal least nativeLeast
    let agreement : ∀ j,j≤levels.length+1 → frame.region j=nativeFrame.region j :=
      fun j before => (tower_ancestor_same_terminal_prefix actual frame nativeFrame
        (finalRegion.trans (congrArg OriginalTowerReturnNode.region terminals)) j (by omega) before).1
    let support : ∀ j,(before : j<levels.length) → levels[j]'before=
      selfcoreOriginalAncestorLiteralMLevel actual ambientValid m marked terminal least frame finalRegion
        (levels.length-j) (by omega) (by omega) :=
      fun j before => (selfcore_WHOLE_original_canonical_frame_ALL_literal_M_levels levels state code size primitive matrix
        valid fat ambientValid marked terminal least frame finalRegion (by omega) (fun k before => agreement k (by omega)) j before).symm
    let rosterEq : selfcoreOriginalAncestorNativeMLevels actual ambientValid m marked terminal least frame finalRegion=levels :=
      (selfcore_WHOLE_arbitrary_original_extraction_depth_AND_M_schedule_recovered levels state code size primitive matrix
        flat valid fat ambientValid marked terminal least frame finalRegion).2
    let roster := selfcoreOriginalAncestorNativeMLevels actual ambientValid m marked terminal least frame finalRegion
    let arity := congrArg (fun xs : List SelfcoreLiteralMLevel => xs.length+1) rosterEq
    let seed : SelfcoreNativeChainState (levels.length+1) := arity ▸ selfcoreOriginalCanonicalCompleteSeed actual loopless shape ambientValid m marked marks terminal least frame finalRegion
    let oldBound : roster.length+1≤depth := by
      have count := selfcore_original_ancestor_NATIVE_M_list_exact_WHOLE_length actual ambientValid m marked terminal least frame finalRegion
      have positive := selfcore_original_terminal_complete_frame_depth_positive actual terminal frame finalRegion
      change roster.length+1≤depth
      dsimp only [roster]
      omega
    let physicalPartsEq : arity ▸ selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion
        (roster.length+1) (by omega) oldBound=
      selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion (levels.length+1) (by omega) bounded :=
      selfcore_original_recovery_physical_state_ENTIRE_parts_cast actual loopless m terminal least frame finalRegion
        (roster.length+1) (levels.length+1) arity (by omega) oldBound (by omega) bounded
    let seedRecovered := selfcoreReconstructionCastSource
      (arity ▸ selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion (roster.length+1) (by omega) oldBound)
      (selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion (levels.length+1) (by omega) bounded)
      seed physicalPartsEq (selfcoreSeedPartsIsoCast arity (selfcoreOriginalCanonicalCompleteSeedIso actual loopless shape ambientValid m marked marks terminal least frame finalRegion))
    let originalPhysical := selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion
      (levels.length+1) (by omega) bounded
    let nativePhysical := selfcoreWholeCanonicalTerminalPhysicalSeed levels state code size primitive matrix
    let physicalEq : originalPhysical=nativePhysical := selfcore_WHOLE_original_independent_frame_ENTIRE_terminal_physical_state_recovered
      levels state code size primitive matrix terminal least frame finalRegion bounded agreement
    let nativeRecovered := selfcoreReconstructionCastSource originalPhysical nativePhysical seed physicalEq seedRecovered
    let joinedIso := (selfcoreWholeCanonicalTerminalSeedIso levels state code size primitive matrix).trans nativeRecovered
    state.vertices.elements.map (selfcoreReturnIsoWholeBodyLabels joinedIso.graph joinedIso.fresh).forward=seed.vertices.elements ∧
    HEq (selfcoreOriginalCanonicalCompleteLiteralCode actual loopless shape ambientValid m marked marks terminal least frame finalRegion)
      (selfcoreNativeChainWholeTaggedTransport levels state seed joinedIso code).fst := by
  intro actual loopless m shape ambientValid marked marks terminal least depth frame finalRegion depthEq bounded nativeTerminal nativeLeast nativeFrame terminals agreement support rosterEq roster arity seed oldBound physicalPartsEq seedRecovered originalPhysical nativePhysical physicalEq nativeRecovered joinedIso
  constructor
  · have seedWord := selfcore_original_canonical_COMPLETE_seed_EXACT_iso_ENTIRE_body_order actual loopless shape ambientValid m marked marks terminal least frame finalRegion
    have partsWord := selfcore_seed_parts_cast_ENTIRE_body_order arity
      (selfcoreOriginalCanonicalCompleteSeedIso actual loopless shape ambientValid m marked marks terminal least frame finalRegion) seedWord
    have recoveredWord := selfcore_seed_source_cast_ENTIRE_body_order _ _ _ physicalPartsEq
      (selfcoreSeedPartsIsoCast arity (selfcoreOriginalCanonicalCompleteSeedIso actual loopless shape ambientValid m marked marks terminal least frame finalRegion)) partsWord
    have nativeWord := selfcore_seed_source_cast_ENTIRE_body_order originalPhysical nativePhysical seed physicalEq seedRecovered recoveredWord
    have initialWord : state.vertices.elements.map
        (selfcoreReturnIsoWholeBodyLabels
          (selfcoreWholeCanonicalTerminalSeedIso levels state code size primitive matrix).graph
          (selfcoreWholeCanonicalTerminalSeedIso levels state code size primitive matrix).fresh).forward=nativePhysical.vertices.elements := by
      have coordinates : ∀ a,(selfcoreReturnIsoWholeBodyLabels
          (selfcoreWholeCanonicalTerminalSeedIso levels state code size primitive matrix).graph
          (selfcoreWholeCanonicalTerminalSeedIso levels state code size primitive matrix).fresh).forward a=
          (selfcoreWholeCanonicalTerminalBodyLabels levels state code size primitive matrix).forward a := by
        intro a
        apply Option.some.inj
        exact (selfcore_return_iso_WHOLE_body_ALL_forward_coordinates
          (selfcoreWholeCanonicalTerminalSeedIso levels state code size primitive matrix).graph
          (selfcoreWholeCanonicalTerminalSeedIso levels state code size primitive matrix).fresh a).symm.trans
          (selfcore_whole_canonical_terminal_return_ALL_original_coordinates levels state code size primitive matrix a)
      exact (List.map_congr_left (fun a _ => coordinates a)).trans
        (selfcore_whole_canonical_terminal_seed_ENTIRE_order levels state code size primitive matrix)
    exact selfcore_native_tagged_iso_ENTIRE_order_trans
      (selfcoreWholeCanonicalTerminalSeedIso levels state code size primitive matrix) nativeRecovered initialWord nativeWord
  · exact selfcore_WHOLE_actual_original_ENTIRE_canonical_COMPLETE_literal_code_recovered levels state code size primitive matrix flat valid fat core terminal least depth frame finalRegion

end ReducibleFlow.Formal

-- Generated complete SOURCE payload joined to exact ordered code recovery.
namespace ReducibleFlow.Formal
open Classical
section
attribute [local irreducible] finListing selectionSize selfcoreOriginalAncestorNativeMLevels selfcoreOriginalCanonicalCompleteCodeRecovery selfcoreSourceNativeWHOLEOuterSeedCodeLabels selfcoreOriginalCanonicalCompleteAlignedOuterSourceCode
theorem selfcore_WHOLE_generated_COMPLETE_SOURCE_ENTIRE_payload_recovered
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
    (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
    (flat : Acyclic (deleteVertex (fun a b => state.returned.graph.val (some a) (some b)) state.point))
    (valid : T1T2Collapse state.returned.graph.val (some state.mark)) (fat : ∃ a : state.carrier,a≠state.mark)
    (core : SelfcoreNativeChainStateCore state) :
    let actual := selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix
    let loopless : Loopless actual.relation := (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).property.2.1
    let m : actual.carrier := Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark
    let shape := selfcore_literal_WHOLE_native_chain_outer_original_core_acceptance levels state code core size primitive matrix
    let ambientValid := (selfcore_literal_WHOLE_actual_chain_AND_outer_extraction_ready levels state code size primitive matrix valid fat).2.1
    let marked : actual.marks m := rfl
    let marks : ∀ a,actual.marks a → a=actual.header ∨ a=m := fun _ h => Or.inr h
    ∀ (terminal : OriginalTowerReturnNode actual) (least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val)
      (depth : Nat) (frame : TowerPhysicalAncestorFrame actual depth)
      (finalRegion : frame.region depth=terminal.region),
    let depthEq : depth=levels.length+1 := (selfcore_WHOLE_arbitrary_original_extraction_depth_AND_M_schedule_recovered
      levels state code size primitive matrix flat valid fat ambientValid marked terminal least frame finalRegion).1
    let bounded : levels.length+1≤depth := by omega
    let nativeTerminal := selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix
    let nativeLeast := selfcore_whole_canonical_terminal_seed_ENTIRE_least_node levels state code size primitive matrix flat fat
    let nativeFrame := selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix
    let terminals : terminal=nativeTerminal := selfcore_original_least_terminal_source_node_unique actual m terminal nativeTerminal least nativeLeast
    let agreement : ∀ j,j≤levels.length+1 → frame.region j=nativeFrame.region j :=
      fun j before => (tower_ancestor_same_terminal_prefix actual frame nativeFrame
        (finalRegion.trans (congrArg OriginalTowerReturnNode.region terminals)) j (by omega) before).1
    let support : ∀ j,(before : j<levels.length) → levels[j]'before=
      selfcoreOriginalAncestorLiteralMLevel actual ambientValid m marked terminal least frame finalRegion
        (levels.length-j) (by omega) (by omega) :=
      fun j before => (selfcore_WHOLE_original_canonical_frame_ALL_literal_M_levels levels state code size primitive matrix
        valid fat ambientValid marked terminal least frame finalRegion (by omega) (fun k before => agreement k (by omega)) j before).symm
    let rosterEq : selfcoreOriginalAncestorNativeMLevels actual ambientValid m marked terminal least frame finalRegion=levels :=
      (selfcore_WHOLE_arbitrary_original_extraction_depth_AND_M_schedule_recovered levels state code size primitive matrix
        flat valid fat ambientValid marked terminal least frame finalRegion).2
    let roster := selfcoreOriginalAncestorNativeMLevels actual ambientValid m marked terminal least frame finalRegion
    let arity := congrArg (fun xs : List SelfcoreLiteralMLevel => xs.length+1) rosterEq
    let seed : SelfcoreNativeChainState (levels.length+1) := arity ▸ selfcoreOriginalCanonicalCompleteSeed actual loopless shape ambientValid m marked marks terminal least frame finalRegion
    let oldBound : roster.length+1≤depth := by
      have count := selfcore_original_ancestor_NATIVE_M_list_exact_WHOLE_length actual ambientValid m marked terminal least frame finalRegion
      have positive := selfcore_original_terminal_complete_frame_depth_positive actual terminal frame finalRegion
      change roster.length+1≤depth
      dsimp only [roster]
      omega
    let physicalPartsEq : arity ▸ selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion
        (roster.length+1) (by omega) oldBound=
      selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion (levels.length+1) (by omega) bounded :=
      selfcore_original_recovery_physical_state_ENTIRE_parts_cast actual loopless m terminal least frame finalRegion
        (roster.length+1) (levels.length+1) arity (by omega) oldBound (by omega) bounded
    let seedRecovered := selfcoreReconstructionCastSource
      (arity ▸ selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion (roster.length+1) (by omega) oldBound)
      (selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion (levels.length+1) (by omega) bounded)
      seed physicalPartsEq (selfcoreSeedPartsIsoCast arity (selfcoreOriginalCanonicalCompleteSeedIso actual loopless shape ambientValid m marked marks terminal least frame finalRegion))
    let originalPhysical := selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion
      (levels.length+1) (by omega) bounded
    let nativePhysical := selfcoreWholeCanonicalTerminalPhysicalSeed levels state code size primitive matrix
    let physicalEq : originalPhysical=nativePhysical := selfcore_WHOLE_original_independent_frame_ENTIRE_terminal_physical_state_recovered
      levels state code size primitive matrix terminal least frame finalRegion bounded agreement
    let nativeRecovered := selfcoreReconstructionCastSource originalPhysical nativePhysical seed physicalEq seedRecovered
    let joinedIso := (selfcoreWholeCanonicalTerminalSeedIso levels state code size primitive matrix).trans nativeRecovered
    let originalSeed := selfcoreOriginalCanonicalCompleteSeed actual loopless shape ambientValid m marked marks terminal least frame finalRegion
    let recovered := selfcoreOriginalOuterACompletePinnedLiteralCode actual loopless shape ambientValid m marked marks terminal least frame finalRegion
    let recoveredSize := (subtypeListing (markedLevelVertices actual)
      (fun q => q≠markedLevelLabel actual actual.header ∧ q≠markedLevelLabel actual m)).elements.length
    let outerIso := selfcoreOriginalOuterACompletePinnedWholeGraphIso actual loopless shape ambientValid m marked marks terminal least frame finalRegion
    let coordinates := selfcore_original_outer_A_COMPLETE_pinned_original_header_mark_coordinates actual loopless shape ambientValid m marked marks terminal least frame finalRegion
    let matrixLabels := selfcoreLiteralOuterAWholeMatrixLabels levels roster state originalSeed code recovered.snd.fst
      size recoveredSize primitive recovered.fst matrix recovered.snd.snd outerIso coordinates.1 coordinates.2
    let written := selfcoreOriginalCanonicalCompleteAlignedOuterSourceCode actual loopless shape ambientValid m marked marks terminal least frame finalRegion
    let decoded := (selfcoreSourceNativeWHOLEOuterSeedCodeLabels roster originalSeed recoveredSize).forward written
    HEq decoded.fst primitive ∧
    HEq decoded.snd.fst originalSeed.assignment ∧
    HEq decoded.snd.snd.fst (selfcoreNativeChainWholeTaggedTransport levels state seed joinedIso code).fst ∧
    (∀ a,seed.assignment ((selfcoreReturnIsoShooterLabels joinedIso.graph joinedIso.fresh).forward a)=state.assignment a) ∧
    state.vertices.elements.map (selfcoreReturnIsoWholeBodyLabels joinedIso.graph joinedIso.fresh).forward=seed.vertices.elements ∧
    HEq decoded.snd.snd.snd (matrixLabels.forward matrix) := by
  intro actual loopless m shape ambientValid marked marks terminal least depth frame finalRegion depthEq bounded nativeTerminal nativeLeast nativeFrame terminals agreement support rosterEq roster arity seed oldBound physicalPartsEq seedRecovered originalPhysical nativePhysical physicalEq nativeRecovered joinedIso originalSeed recovered recoveredSize outerIso coordinates matrixLabels written decoded
  have decodedEq := selfcore_original_COMPLETE_SOURCE_payload_ENTIRE_literal_decode actual loopless shape ambientValid m marked marks terminal least frame finalRegion
  change decoded=⟨recovered.fst,⟨originalSeed.assignment,recovered.snd⟩⟩ at decodedEq
  rw [decodedEq]
  have orderedCode := selfcore_WHOLE_actual_original_ENTIRE_canonical_COMPLETE_ordered_code_recovered levels state code size primitive matrix flat valid fat core terminal least depth frame finalRegion
  refine ⟨?_,HEq.rfl,?_,joinedIso.minimum,orderedCode.1,?_⟩
  · exact selfcore_WHOLE_original_complete_pinned_code_ENTIRE_outer_primitive_recovered levels state code size primitive matrix valid fat core terminal least frame finalRegion
  · exact orderedCode.2
  · exact heq_of_eq (selfcore_literal_outer_A_WHOLE_ENTIRE_matrix_recovered levels roster state originalSeed code recovered.snd.fst
      size recoveredSize primitive recovered.fst matrix recovered.snd.snd outerIso coordinates.1 coordinates.2).symm
end
end ReducibleFlow.Formal

-- Whole tagged recovery commutes with every independent physical coordinate.
namespace ReducibleFlow.Formal
open Classical

theorem selfcore_fixed_physical_relabel_ENTIRE_commuting_square
    (levels : List SelfcoreLiteralMLevel) {A B C D : Type}
    (left : LabelIso A B) (right : LabelIso C D)
    (top : LabelIso A C) (bottom : LabelIso B D)
    (commutes : ∀ a,right.forward (top.forward a)=bottom.forward (left.forward a))
    (a : SelfcoreFixedPhysicalChainCarrier levels A) :
    (selfcoreFixedPhysicalChainSeedRelabel levels right).forward
      ((selfcoreFixedPhysicalChainSeedRelabel levels top).forward a)=
    (selfcoreFixedPhysicalChainSeedRelabel levels bottom).forward
      ((selfcoreFixedPhysicalChainSeedRelabel levels left).forward a) := by
  induction levels generalizing A B C D with
  | nil => exact commutes a
  | cons level remaining ih =>
    change (selfcoreFixedPhysicalChainSeedRelabel remaining
      (selfcoreFixedPhysicalOrdinarySumLabels right)).forward
      ((selfcoreFixedPhysicalChainSeedRelabel remaining
        (selfcoreFixedPhysicalOrdinarySumLabels top)).forward a)=
      (selfcoreFixedPhysicalChainSeedRelabel remaining
        (selfcoreFixedPhysicalOrdinarySumLabels bottom)).forward
      ((selfcoreFixedPhysicalChainSeedRelabel remaining
        (selfcoreFixedPhysicalOrdinarySumLabels left)).forward a)
    apply ih
    intro a
    cases a with
    | inl a => rfl
    | inr a => exact congrArg Sum.inr (commutes a)

theorem selfcore_native_WHOLE_tagged_transport_ENTIRE_fixed_physical_coordinates
    (levels : List SelfcoreLiteralMLevel)
    (first second : SelfcoreNativeChainState (levels.length+1))
    (iso : SelfcoreNativeChainStateIso first second)
    (code : SelfcoreLiteralNativeChainCode levels first)
    (a : (selfcoreLiteralNativeChainProduce levels first code).carrier) :
    let transport := selfcoreNativeChainWholeTaggedTransport levels first second iso code
    let body := selfcoreReturnIsoWholeBodyLabels transport.snd.graph transport.snd.fresh
    let seedBody := selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh
    (selfcoreWHOLEChainFixedPhysicalLabels levels second transport.fst).forward (body.forward a)=
      (selfcoreFixedPhysicalChainSeedRelabel levels seedBody).forward
        ((selfcoreWHOLEChainFixedPhysicalLabels levels first code).forward a) := by
  induction levels with
  | nil => rfl
  | cons level remaining ih =>
    let choice := (selfcoreNativeChainIsoChoiceLabels level remaining first second iso).forward code.fst
    let nextIso := selfcoreNativeChainIsoAdvance level remaining first second iso code.fst
    let firstNext := selfcoreLiteralNativeChainAdvance level remaining first code.fst
    let secondNext := selfcoreLiteralNativeChainAdvance level remaining second choice
    let recursive := selfcoreNativeChainWholeTaggedTransport remaining firstNext secondNext nextIso code.snd
    let nextBody := selfcoreReturnIsoWholeBodyLabels nextIso.graph nextIso.fresh
    let left := selfcoreActualMFixedPhysicalLabels level remaining first code.fst
    let right := selfcoreActualMFixedPhysicalLabels level remaining second choice
    let seedBody := selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh
    have square : ∀ v,right.forward (nextBody.forward v)=
        (selfcoreFixedPhysicalOrdinarySumLabels seedBody).forward (left.forward v) := by
      intro v
      have coords := selfcore_native_iso_advance_ALL_fixed_physical_sum_coordinates level remaining first second iso code.fst (some v)
      rw [selfcore_return_iso_WHOLE_body_ALL_forward_coordinates nextIso.graph nextIso.fresh v] at coords
      simp only [Option.map_some] at coords
      have joined := Option.some.inj coords
      change right.forward (nextBody.forward v)=Sum.map id seedBody.forward (left.forward v) at joined
      rw [joined]
      cases left.forward v <;> rfl
    change (selfcoreFixedPhysicalChainSeedRelabel remaining right).forward
      ((selfcoreWHOLEChainFixedPhysicalLabels remaining secondNext recursive.fst).forward
        ((selfcoreReturnIsoWholeBodyLabels recursive.snd.graph recursive.snd.fresh).forward a))=
      (selfcoreFixedPhysicalChainSeedRelabel remaining (selfcoreFixedPhysicalOrdinarySumLabels seedBody)).forward
        ((selfcoreFixedPhysicalChainSeedRelabel remaining left).forward
          ((selfcoreWHOLEChainFixedPhysicalLabels remaining firstNext code.snd).forward a))
    rw [ih firstNext secondNext nextIso code.snd a]
    exact selfcore_fixed_physical_relabel_ENTIRE_commuting_square remaining left right nextBody
      (selfcoreFixedPhysicalOrdinarySumLabels seedBody) square _

 theorem selfcore_native_WHOLE_tagged_transport_ENTIRE_fixed_physical_backward_coordinates
    (levels : List SelfcoreLiteralMLevel)
    (first second : SelfcoreNativeChainState (levels.length+1))
    (iso : SelfcoreNativeChainStateIso first second)
    (code : SelfcoreLiteralNativeChainCode levels first)
    (a : SelfcoreFixedPhysicalChainCarrier levels second.carrier) :
    let transport := selfcoreNativeChainWholeTaggedTransport levels first second iso code
    let body := selfcoreReturnIsoWholeBodyLabels transport.snd.graph transport.snd.fresh
    let seedBody := selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh
    body.backward ((selfcoreWHOLEChainFixedPhysicalLabels levels second transport.fst).backward a)=
      (selfcoreWHOLEChainFixedPhysicalLabels levels first code).backward
        ((selfcoreFixedPhysicalChainSeedRelabel levels seedBody).backward a) := by
  dsimp only
  let transport := selfcoreNativeChainWholeTaggedTransport levels first second iso code
  let body := selfcoreReturnIsoWholeBodyLabels transport.snd.graph transport.snd.fresh
  let left := selfcoreWHOLEChainFixedPhysicalLabels levels first code
  let right := selfcoreWHOLEChainFixedPhysicalLabels levels second transport.fst
  let reindex := selfcoreFixedPhysicalChainSeedRelabel levels (selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh)
  have square := selfcore_native_WHOLE_tagged_transport_ENTIRE_fixed_physical_coordinates
    levels first second iso code (body.backward (right.backward a))
  change right.forward (body.forward (body.backward (right.backward a)))=
    reindex.forward (left.forward (body.backward (right.backward a))) at square
  rw [body.right_inverse,right.right_inverse] at square
  have inverse := congrArg (fun v => left.backward (reindex.backward v)) square
  rw [reindex.left_inverse,left.left_inverse] at inverse
  exact inverse.symm

 theorem selfcore_native_WHOLE_tagged_transport_ENTIRE_outer_fixed_physical_coordinates
    (levels : List SelfcoreLiteralMLevel)
    (first second : SelfcoreNativeChainState (levels.length+1))
    (iso : SelfcoreNativeChainStateIso first second)
    (code : SelfcoreLiteralNativeChainCode levels first) (size : Nat)
    (a : SelfcoreNativeOneChildCarrier (Fin (size+2)) (⟨1,by omega⟩ : Fin (size+2))
      (selfcoreLiteralNativeChainProduce levels first code).carrier) :
    let transport := selfcoreNativeChainWholeTaggedTransport levels first second iso code
    let body := selfcoreReturnIsoWholeBodyLabels transport.snd.graph transport.snd.fresh
    let seedBody := selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh
    (selfcoreWHOLEChainFixedOuterPhysicalLabels levels second transport.fst size).forward
      ((selfcoreFixedPhysicalOrdinarySumLabels body).forward a)=
    (selfcoreFixedPhysicalOrdinarySumLabels (selfcoreFixedPhysicalChainSeedRelabel levels seedBody)).forward
      ((selfcoreWHOLEChainFixedOuterPhysicalLabels levels first code size).forward a) := by
  cases a with
  | inl a => rfl
  | inr a =>
    exact congrArg Sum.inr
      (selfcore_native_WHOLE_tagged_transport_ENTIRE_fixed_physical_coordinates levels first second iso code a)

theorem selfcore_native_WHOLE_tagged_transport_ENTIRE_fixed_physical_edges
    (levels : List SelfcoreLiteralMLevel)
    (first second : SelfcoreNativeChainState (levels.length+1))
    (iso : SelfcoreNativeChainStateIso first second)
    (code : SelfcoreLiteralNativeChainCode levels first)
    (a b : SelfcoreFixedPhysicalChainCarrier levels first.carrier) :
    let transport := selfcoreNativeChainWholeTaggedTransport levels first second iso code
    let left := selfcoreWHOLEChainFixedPhysicalLabels levels first code
    let right := selfcoreWHOLEChainFixedPhysicalLabels levels second transport.fst
    let reindex := selfcoreFixedPhysicalChainSeedRelabel levels (selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh)
    (selfcoreLiteralNativeChainProduce levels first code).returned.graph.val
      (some (left.backward a)) (some (left.backward b)) ↔
    (selfcoreLiteralNativeChainProduce levels second transport.fst).returned.graph.val
      (some (right.backward (reindex.forward a))) (some (right.backward (reindex.forward b))) := by
  dsimp only
  let transport := selfcoreNativeChainWholeTaggedTransport levels first second iso code
  let body := selfcoreReturnIsoWholeBodyLabels transport.snd.graph transport.snd.fresh
  let left := selfcoreWHOLEChainFixedPhysicalLabels levels first code
  let right := selfcoreWHOLEChainFixedPhysicalLabels levels second transport.fst
  let reindex := selfcoreFixedPhysicalChainSeedRelabel levels (selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh)
  have coords : ∀ v,body.forward (left.backward v)=right.backward (reindex.forward v) := by
    intro v
    have square := selfcore_native_WHOLE_tagged_transport_ENTIRE_fixed_physical_coordinates
      levels first second iso code (left.backward v)
    change right.forward (body.forward (left.backward v))=reindex.forward (left.forward (left.backward v)) at square
    rw [left.right_inverse] at square
    have inverse := congrArg right.backward square
    rw [right.left_inverse] at inverse
    exact inverse
  have edges := transport.snd.graph.edge_iff (some (left.backward a)) (some (left.backward b))
  rw [selfcore_return_iso_WHOLE_body_ALL_forward_coordinates transport.snd.graph transport.snd.fresh,
    selfcore_return_iso_WHOLE_body_ALL_forward_coordinates transport.snd.graph transport.snd.fresh] at edges
  change _ ↔ (selfcoreLiteralNativeChainProduce levels second transport.fst).returned.graph.val
    (some (body.forward (left.backward a))) (some (body.forward (left.backward b))) at edges
  rw [coords,coords] at edges
  exact edges
end ReducibleFlow.Formal

-- Lossless entire matrix incidence profiles at fixed physical coordinates.
namespace ReducibleFlow.Formal
open Classical

noncomputable def selfcoreWHOLEFixedPhysicalMatrixProfile
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) {T : Type}
    (matrix : ExitLiftEdges T
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
    (a : SelfcoreFixedPhysicalChainCarrier levels state.carrier) (b : T) : Prop :=
    ∃ row, (selfcoreWHOLEChainFixedPhysicalLabels levels state code).forward row.val=a ∧ matrix.val row b

theorem selfcore_WHOLE_fixed_physical_matrix_profile_ALL_actual_cells
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) {T : Type}
    (matrix : ExitLiftEdges T
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
    (row : {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none}) (b : T) :
    selfcoreWHOLEFixedPhysicalMatrixProfile levels state code matrix
      ((selfcoreWHOLEChainFixedPhysicalLabels levels state code).forward row.val) b ↔ matrix.val row b := by
  constructor
  · rintro ⟨other,same,edge⟩
    have equal : other=row := Subtype.ext (label_iso_injective _ same)
    exact equal ▸ edge
  · intro edge
    exact ⟨row,rfl,edge⟩

theorem selfcore_native_WHOLE_tagged_transport_ENTIRE_physical_matrix_profile
    (levels : List SelfcoreLiteralMLevel)
    (first second : SelfcoreNativeChainState (levels.length+1))
    (iso : SelfcoreNativeChainStateIso first second)
    (code : SelfcoreLiteralNativeChainCode levels first) {T U : Type} (targets : LabelIso T U)
    (matrix : ExitLiftEdges T
      {a : (selfcoreLiteralNativeChainProduce levels first code).carrier //
        (selfcoreLiteralNativeChainProduce levels first code).returned.graph.val (some a) none} (fun _ => True))
    (a : SelfcoreFixedPhysicalChainCarrier levels first.carrier) (b : T) :
    let transport := selfcoreNativeChainWholeTaggedTransport levels first second iso code
    let rows := selfcoreReturnIsoShooterLabels transport.snd.graph transport.snd.fresh
    let matrixLabels := (selfcoreMSourceIncidenceTargetLabels targets (fun _ => True)).trans
      (selfcoreCountedAChildMatrixLabels rows)
    let reindex := selfcoreFixedPhysicalChainSeedRelabel levels (selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh)
    selfcoreWHOLEFixedPhysicalMatrixProfile levels second transport.fst (matrixLabels.forward matrix)
      (reindex.forward a) (targets.forward b) ↔
    selfcoreWHOLEFixedPhysicalMatrixProfile levels first code matrix a b := by
  dsimp only
  let transport := selfcoreNativeChainWholeTaggedTransport levels first second iso code
  let rows := selfcoreReturnIsoShooterLabels transport.snd.graph transport.snd.fresh
  let body := selfcoreReturnIsoWholeBodyLabels transport.snd.graph transport.snd.fresh
  let left := selfcoreWHOLEChainFixedPhysicalLabels levels first code
  let right := selfcoreWHOLEChainFixedPhysicalLabels levels second transport.fst
  let reindex := selfcoreFixedPhysicalChainSeedRelabel levels (selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh)
  let moved := (selfcoreCountedAChildMatrixLabels rows).forward
    ((selfcoreMSourceIncidenceTargetLabels targets (fun _ => True)).forward matrix)
  have cells : ∀ row,moved.val (rows.forward row) (targets.forward b) ↔ matrix.val row b := by
    intro row
    exact (selfcore_counted_A_child_matrix_ALL_literal_row_target_cells rows
      ((selfcoreMSourceIncidenceTargetLabels targets (fun _ => True)).forward matrix) row (targets.forward b)).trans
      (selfcore_M_source_incidence_ALL_child_target_cells targets (fun _ => True) matrix row b)
  have square : ∀ row,right.forward (rows.forward row).val=reindex.forward (left.forward row.val) := by
    intro row
    have shooter := selfcore_return_iso_shooter_ALL_forward_physical_coordinates transport.snd.graph transport.snd.fresh row
    have whole := selfcore_return_iso_WHOLE_body_ALL_forward_coordinates transport.snd.graph transport.snd.fresh row.val
    have same := Option.some.inj (shooter.symm.trans whole)
    change (rows.forward row).val=body.forward row.val at same
    rw [same]
    exact selfcore_native_WHOLE_tagged_transport_ENTIRE_fixed_physical_coordinates levels first second iso code row.val
  change (∃ row,right.forward row.val=reindex.forward a ∧ moved.val row (targets.forward b)) ↔
    ∃ row,left.forward row.val=a ∧ matrix.val row b
  constructor
  · rintro ⟨row,coordinate,edge⟩
    refine ⟨rows.backward row,?_,?_⟩
    · have joined := square (rows.backward row)
      rw [rows.right_inverse,coordinate] at joined
      exact label_iso_injective reindex joined.symm
    · have truth := cells (rows.backward row)
      rw [rows.right_inverse] at truth
      exact truth.mp edge
  · rintro ⟨row,coordinate,edge⟩
    exact ⟨rows.forward row,(square row).trans (congrArg reindex.forward coordinate),(cells row).mpr edge⟩

theorem selfcore_WHOLE_fixed_physical_matrix_profile_INJECTIVE
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) {T : Type}
    (first second : ExitLiftEdges T
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
    (same : ∀ a b,selfcoreWHOLEFixedPhysicalMatrixProfile levels state code first a b ↔
      selfcoreWHOLEFixedPhysicalMatrixProfile levels state code second a b) : first=second := by
  apply Subtype.ext
  funext row target
  exact propext ((selfcore_WHOLE_fixed_physical_matrix_profile_ALL_actual_cells levels state code first row target).symm.trans
    ((same _ target).trans (selfcore_WHOLE_fixed_physical_matrix_profile_ALL_actual_cells levels state code second row target)))

theorem selfcore_WHOLE_fixed_physical_matrix_profile_ENTIRE_support_AND_target_coverage
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) {T : Type}
    (matrix : ExitLiftEdges T
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True)) :
    (∀ a,(∃ b,selfcoreWHOLEFixedPhysicalMatrixProfile levels state code matrix a b) ↔
      (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val
        (some ((selfcoreWHOLEChainFixedPhysicalLabels levels state code).backward a)) none) ∧
    (∀ b,∃ a,selfcoreWHOLEFixedPhysicalMatrixProfile levels state code matrix a b) := by
  constructor
  · intro a
    constructor
    · rintro ⟨b,row,same,edge⟩
      have back := congrArg (selfcoreWHOLEChainFixedPhysicalLabels levels state code).backward same
      rw [LabelIso.left_inverse] at back
      exact back ▸ row.property
    · intro returns
      let row : {v : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some v) none} := ⟨(selfcoreWHOLEChainFixedPhysicalLabels levels state code).backward a,returns⟩
      obtain ⟨b,edge⟩ := matrix.property.2 row trivial
      exact ⟨b,row,LabelIso.right_inverse _ a,edge⟩
  · intro b
    obtain ⟨row,edge⟩ := matrix.property.1 b
    exact ⟨(selfcoreWHOLEChainFixedPhysicalLabels levels state code).forward row.val,row,rfl,edge⟩

noncomputable def SelfcoreWHOLEFixedPhysicalMatrixProfiles
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (T : Type) :=
    {profile : SelfcoreFixedPhysicalChainCarrier levels state.carrier → T → Prop //
      (∀ b,∃ a,profile a b) ∧
      ∀ a,(∃ b,profile a b) ↔ (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val
        (some ((selfcoreWHOLEChainFixedPhysicalLabels levels state code).backward a)) none}

noncomputable def selfcoreWHOLEFixedPhysicalMatrixProfileLabels
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (T : Type) :
    LabelIso (ExitLiftEdges T
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
      (SelfcoreWHOLEFixedPhysicalMatrixProfiles levels state code T) := by
  let labels := selfcoreWHOLEChainFixedPhysicalLabels levels state code
  let forward := fun matrix => selfcoreWHOLEFixedPhysicalMatrixProfile levels state code (T := T) matrix
  let backward := fun (profile : SelfcoreWHOLEFixedPhysicalMatrixProfiles levels state code T) =>
    (⟨fun row b => profile.val (labels.forward row.val) b,by
      constructor
      · intro b
        obtain ⟨a,edge⟩ := profile.property.1 b
        have returns := (profile.property.2 a).mp ⟨b,edge⟩
        refine ⟨⟨labels.backward a,returns⟩,?_⟩
        change profile.val (labels.forward (labels.backward a)) b
        rw [labels.right_inverse]
        exact edge
      · intro row needed
        apply (profile.property.2 (labels.forward row.val)).mpr
        change (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val
          (some (labels.backward (labels.forward row.val))) none
        rw [labels.left_inverse]
        exact row.property⟩ : ExitLiftEdges T
        {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
          (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
  refine ⟨(fun matrix => ⟨forward matrix,?_⟩),backward,?_,?_⟩
  · have coverage := selfcore_WHOLE_fixed_physical_matrix_profile_ENTIRE_support_AND_target_coverage levels state code matrix
    exact ⟨coverage.2,coverage.1⟩
  · intro matrix
    apply Subtype.ext
    funext row b
    exact propext (selfcore_WHOLE_fixed_physical_matrix_profile_ALL_actual_cells levels state code matrix row b)
  · intro profile
    apply Subtype.ext
    funext a b
    apply propext
    constructor
    · rintro ⟨row,same,edge⟩
      change profile.val (labels.forward row.val) b at edge
      exact same ▸ edge
    · intro edge
      have returns := (profile.property.2 a).mp ⟨b,edge⟩
      refine ⟨⟨labels.backward a,returns⟩,labels.right_inverse a,?_⟩
      change profile.val (labels.forward (labels.backward a)) b
      rw [labels.right_inverse]
      exact edge
end ReducibleFlow.Formal

-- Actual complete SOURCE matrix joins the independent physical transport.
namespace ReducibleFlow.Formal
open Classical
section
attribute [local irreducible] finListing selectionSize selfcoreOriginalAncestorNativeMLevels selfcoreOriginalCanonicalCompleteCodeRecovery

theorem selfcore_WHOLE_tagged_package_cast_ENTIRE_physical_coordinates
    (levels roster : List SelfcoreLiteralMLevel) (same : roster=levels)
    (first second : SelfcoreNativeChainState (levels.length+1))
    (originalSeed : SelfcoreNativeChainState (roster.length+1)) (seedEq : HEq originalSeed second)
    (iso : SelfcoreNativeChainStateIso first second)
    (code : SelfcoreLiteralNativeChainCode levels first)
    (original : (newCode : SelfcoreLiteralNativeChainCode roster originalSeed) ×
      SelfcoreNativeChainStateIso (selfcoreLiteralNativeChainProduce levels first code)
        (selfcoreLiteralNativeChainProduce roster originalSeed newCode))
    (packageEq : HEq original (selfcoreNativeChainWholeTaggedTransport levels first second iso code))
    (a : (selfcoreLiteralNativeChainProduce levels first code).carrier) :
    HEq ((selfcoreWHOLEChainFixedPhysicalLabels roster originalSeed original.fst).forward
      ((selfcoreReturnIsoWholeBodyLabels original.snd.graph original.snd.fresh).forward a))
      ((selfcoreFixedPhysicalChainSeedRelabel levels (selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh)).forward
        ((selfcoreWHOLEChainFixedPhysicalLabels levels first code).forward a)) := by
  cases same
  have stateEq := eq_of_heq seedEq
  cases stateEq
  have fullEq := eq_of_heq packageEq
  cases fullEq
  exact heq_of_eq (selfcore_native_WHOLE_tagged_transport_ENTIRE_fixed_physical_coordinates levels first second iso code a)

theorem selfcore_WHOLE_generated_COMPLETE_SOURCE_ALL_physical_body_coordinates
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
    (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
    (flat : Acyclic (deleteVertex (fun a b => state.returned.graph.val (some a) (some b)) state.point))
    (valid : T1T2Collapse state.returned.graph.val (some state.mark)) (fat : ∃ a : state.carrier,a≠state.mark)
    (core : SelfcoreNativeChainStateCore state) :
    let actual := selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix
    let loopless : Loopless actual.relation := (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).property.2.1
    let m : actual.carrier := Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark
    let shape := selfcore_literal_WHOLE_native_chain_outer_original_core_acceptance levels state code core size primitive matrix
    let ambientValid := (selfcore_literal_WHOLE_actual_chain_AND_outer_extraction_ready levels state code size primitive matrix valid fat).2.1
    let marked : actual.marks m := rfl
    let marks : ∀ a,actual.marks a → a=actual.header ∨ a=m := fun _ h => Or.inr h
    ∀ (terminal : OriginalTowerReturnNode actual) (least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val)
      (depth : Nat) (frame : TowerPhysicalAncestorFrame actual depth)
      (finalRegion : frame.region depth=terminal.region),
    let depthEq : depth=levels.length+1 := (selfcore_WHOLE_arbitrary_original_extraction_depth_AND_M_schedule_recovered
      levels state code size primitive matrix flat valid fat ambientValid marked terminal least frame finalRegion).1
    let bounded : levels.length+1≤depth := by omega
    let nativeTerminal := selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix
    let nativeLeast := selfcore_whole_canonical_terminal_seed_ENTIRE_least_node levels state code size primitive matrix flat fat
    let nativeFrame := selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix
    let terminals : terminal=nativeTerminal := selfcore_original_least_terminal_source_node_unique actual m terminal nativeTerminal least nativeLeast
    let agreement : ∀ j,j≤levels.length+1 → frame.region j=nativeFrame.region j :=
      fun j before => (tower_ancestor_same_terminal_prefix actual frame nativeFrame
        (finalRegion.trans (congrArg OriginalTowerReturnNode.region terminals)) j (by omega) before).1
    let support : ∀ j,(before : j<levels.length) → levels[j]'before=
      selfcoreOriginalAncestorLiteralMLevel actual ambientValid m marked terminal least frame finalRegion
        (levels.length-j) (by omega) (by omega) :=
      fun j before => (selfcore_WHOLE_original_canonical_frame_ALL_literal_M_levels levels state code size primitive matrix
        valid fat ambientValid marked terminal least frame finalRegion (by omega) (fun k before => agreement k (by omega)) j before).symm
    let rosterEq : selfcoreOriginalAncestorNativeMLevels actual ambientValid m marked terminal least frame finalRegion=levels :=
      (selfcore_WHOLE_arbitrary_original_extraction_depth_AND_M_schedule_recovered levels state code size primitive matrix
        flat valid fat ambientValid marked terminal least frame finalRegion).2
    let roster := selfcoreOriginalAncestorNativeMLevels actual ambientValid m marked terminal least frame finalRegion
    let arity := congrArg (fun xs : List SelfcoreLiteralMLevel => xs.length+1) rosterEq
    let seed : SelfcoreNativeChainState (levels.length+1) := arity ▸ selfcoreOriginalCanonicalCompleteSeed actual loopless shape ambientValid m marked marks terminal least frame finalRegion
    let oldBound : roster.length+1≤depth := by
      have count := selfcore_original_ancestor_NATIVE_M_list_exact_WHOLE_length actual ambientValid m marked terminal least frame finalRegion
      have positive := selfcore_original_terminal_complete_frame_depth_positive actual terminal frame finalRegion
      change roster.length+1≤depth
      dsimp only [roster]
      omega
    let physicalPartsEq : arity ▸ selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion
        (roster.length+1) (by omega) oldBound=
      selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion (levels.length+1) (by omega) bounded :=
      selfcore_original_recovery_physical_state_ENTIRE_parts_cast actual loopless m terminal least frame finalRegion
        (roster.length+1) (levels.length+1) arity (by omega) oldBound (by omega) bounded
    let seedRecovered := selfcoreReconstructionCastSource
      (arity ▸ selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion (roster.length+1) (by omega) oldBound)
      (selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion (levels.length+1) (by omega) bounded)
      seed physicalPartsEq (selfcoreSeedPartsIsoCast arity (selfcoreOriginalCanonicalCompleteSeedIso actual loopless shape ambientValid m marked marks terminal least frame finalRegion))
    let originalPhysical := selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion
      (levels.length+1) (by omega) bounded
    let nativePhysical := selfcoreWholeCanonicalTerminalPhysicalSeed levels state code size primitive matrix
    let physicalEq : originalPhysical=nativePhysical := selfcore_WHOLE_original_independent_frame_ENTIRE_terminal_physical_state_recovered
      levels state code size primitive matrix terminal least frame finalRegion bounded agreement
    let nativeRecovered := selfcoreReconstructionCastSource originalPhysical nativePhysical seed physicalEq seedRecovered
    let joinedIso := (selfcoreWholeCanonicalTerminalSeedIso levels state code size primitive matrix).trans nativeRecovered
    let finalSource := selfcoreLiteralNativeChainProduce levels state code
    let finalParent := selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion 1 (by omega) (by omega)
    let finalPhysical := selfcoreWholeCanonicalTerminalPhysicalSeed [] finalSource () size primitive matrix
    let finalEq : finalParent=finalPhysical := selfcore_WHOLE_original_independent_frame_ENTIRE_final_A_physical_state_recovered
      levels state code size primitive matrix terminal least frame finalRegion bounded agreement
    let finalSourceIso := selfcoreReconstructionCastTarget finalSource finalPhysical finalParent finalEq.symm
      (selfcoreWholeCanonicalTerminalSeedIso [] finalSource () size primitive matrix)
    let original := selfcoreOriginalCanonicalCompleteCodeRecovery actual loopless shape ambientValid m marked marks terminal least frame finalRegion
    ∀ a : finalSource.carrier,
    HEq ((selfcoreWHOLEChainFixedPhysicalLabels roster
      (selfcoreOriginalCanonicalCompleteSeed actual loopless shape ambientValid m marked marks terminal least frame finalRegion) original.fst).forward
      ((selfcoreReturnIsoWholeBodyLabels (finalSourceIso.trans original.snd).graph (finalSourceIso.trans original.snd).fresh).forward a))
      ((selfcoreFixedPhysicalChainSeedRelabel levels (selfcoreReturnIsoWholeBodyLabels joinedIso.graph joinedIso.fresh)).forward
        ((selfcoreWHOLEChainFixedPhysicalLabels levels state code).forward a)) := by
  intro actual loopless m shape ambientValid marked marks terminal least depth frame finalRegion depthEq bounded nativeTerminal nativeLeast nativeFrame terminals agreement support rosterEq roster arity seed oldBound physicalPartsEq seedRecovered originalPhysical nativePhysical physicalEq nativeRecovered joinedIso finalSource finalParent finalPhysical finalEq finalSourceIso original a
  have full := selfcore_WHOLE_actual_original_ENTIRE_canonical_COMPLETE_package_recovered levels state code size primitive matrix flat valid fat core terminal least depth frame finalRegion
  have seedEq := (selfcore_recovery_parts_state_cast_HEq arity
    (selfcoreOriginalCanonicalCompleteSeed actual loopless shape ambientValid m marked marks terminal least frame finalRegion)).symm
  exact selfcore_WHOLE_tagged_package_cast_ENTIRE_physical_coordinates levels roster rosterEq state seed
    (selfcoreOriginalCanonicalCompleteSeed actual loopless shape ambientValid m marked marks terminal least frame finalRegion)
    seedEq joinedIso code ⟨original.fst,finalSourceIso.trans original.snd⟩ full a

theorem selfcore_WHOLE_generated_COMPLETE_SOURCE_ENTIRE_physical_matrix_profile
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
    (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
    (flat : Acyclic (deleteVertex (fun a b => state.returned.graph.val (some a) (some b)) state.point))
    (valid : T1T2Collapse state.returned.graph.val (some state.mark)) (fat : ∃ a : state.carrier,a≠state.mark)
    (core : SelfcoreNativeChainStateCore state) :
    let actual := selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix
    let loopless : Loopless actual.relation := (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).property.2.1
    let m : actual.carrier := Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark
    let shape := selfcore_literal_WHOLE_native_chain_outer_original_core_acceptance levels state code core size primitive matrix
    let ambientValid := (selfcore_literal_WHOLE_actual_chain_AND_outer_extraction_ready levels state code size primitive matrix valid fat).2.1
    let marked : actual.marks m := rfl
    let marks : ∀ a,actual.marks a → a=actual.header ∨ a=m := fun _ h => Or.inr h
    ∀ (terminal : OriginalTowerReturnNode actual) (least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val)
      (depth : Nat) (frame : TowerPhysicalAncestorFrame actual depth)
      (finalRegion : frame.region depth=terminal.region),
    let depthEq : depth=levels.length+1 := (selfcore_WHOLE_arbitrary_original_extraction_depth_AND_M_schedule_recovered
      levels state code size primitive matrix flat valid fat ambientValid marked terminal least frame finalRegion).1
    let bounded : levels.length+1≤depth := by omega
    let nativeTerminal := selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix
    let nativeLeast := selfcore_whole_canonical_terminal_seed_ENTIRE_least_node levels state code size primitive matrix flat fat
    let nativeFrame := selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix
    let terminals : terminal=nativeTerminal := selfcore_original_least_terminal_source_node_unique actual m terminal nativeTerminal least nativeLeast
    let agreement : ∀ j,j≤levels.length+1 → frame.region j=nativeFrame.region j :=
      fun j before => (tower_ancestor_same_terminal_prefix actual frame nativeFrame
        (finalRegion.trans (congrArg OriginalTowerReturnNode.region terminals)) j (by omega) before).1
    let rosterEq : selfcoreOriginalAncestorNativeMLevels actual ambientValid m marked terminal least frame finalRegion=levels :=
      (selfcore_WHOLE_arbitrary_original_extraction_depth_AND_M_schedule_recovered levels state code size primitive matrix
        flat valid fat ambientValid marked terminal least frame finalRegion).2
    let roster := selfcoreOriginalAncestorNativeMLevels actual ambientValid m marked terminal least frame finalRegion
    let finalSource := selfcoreLiteralNativeChainProduce levels state code
    let finalParent := selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion 1 (by omega) (by omega)
    let finalPhysical := selfcoreWholeCanonicalTerminalPhysicalSeed [] finalSource () size primitive matrix
    let finalEq : finalParent=finalPhysical := selfcore_WHOLE_original_independent_frame_ENTIRE_final_A_physical_state_recovered
      levels state code size primitive matrix terminal least frame finalRegion bounded agreement
    let finalSourceIso := selfcoreReconstructionCastTarget finalSource finalPhysical finalParent finalEq.symm
      (selfcoreWholeCanonicalTerminalSeedIso [] finalSource () size primitive matrix)
    let recovered := selfcoreOriginalOuterACompletePinnedLiteralCode actual loopless shape ambientValid m marked marks terminal least frame finalRegion
    let recoveredSize := (subtypeListing (markedLevelVertices actual)
      (fun q => q≠markedLevelLabel actual actual.header ∧ q≠markedLevelLabel actual m)).elements.length
    let outerIso := selfcoreOriginalOuterACompletePinnedWholeGraphIso actual loopless shape ambientValid m marked marks terminal least frame finalRegion
    let coordinates := selfcore_original_outer_A_COMPLETE_pinned_original_header_mark_coordinates actual loopless shape ambientValid m marked marks terminal least frame finalRegion
    let outerChild := selfcoreLiteralOuterAWholeChildTaggedIso levels roster state
      (selfcoreOriginalCanonicalCompleteSeed actual loopless shape ambientValid m marked marks terminal least frame finalRegion)
      code recovered.snd.fst size recoveredSize primitive recovered.fst matrix recovered.snd.snd outerIso coordinates.1 coordinates.2
    let parent := finalSourceIso.trans (selfcoreOriginalCanonicalCompleteRecoveredIso actual loopless shape ambientValid m marked marks terminal least frame finalRegion)
    let originalSeed := selfcoreOriginalCanonicalCompleteSeed actual loopless shape ambientValid m marked marks terminal least frame finalRegion
    let child := selfcoreLiteralNativeChainProduce roster originalSeed recovered.snd.fst
    let physical := selfcoreWHOLEChainFixedPhysicalLabels roster originalSeed recovered.snd.fst
    let columns := selfcoreCountedACrossFrameTargetCoordinates (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩ (⟨0,by omega⟩ : Fin (recoveredSize+2)) ⟨1,by omega⟩
      (finListing (size+2)) (finListing (recoveredSize+2)) finalSource.vertices child.vertices finalSource.point child.point
      primitive recovered.fst finalSource.returned child.returned
      (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
      (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
      matrix recovered.snd.snd outerIso coordinates.1 finalSource.mark child.mark coordinates.2
    ∀ (row : {a : finalSource.carrier // finalSource.returned.graph.val (some a) none})
      (target : Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q))),
    selfcoreWHOLEFixedPhysicalMatrixProfile roster originalSeed recovered.snd.fst recovered.snd.snd
      (physical.forward ((selfcoreReturnIsoShooterLabels parent.graph parent.fresh).forward row).val)
      (columns.forward target) ↔ matrix.val row target := by
  intro actual loopless m shape ambientValid marked marks terminal least depth frame finalRegion depthEq bounded nativeTerminal nativeLeast nativeFrame terminals agreement rosterEq roster finalSource finalParent finalPhysical finalEq finalSourceIso recovered recoveredSize outerIso coordinates outerChild parent originalSeed child physical columns row target
  have cells := selfcore_WHOLE_actual_original_outer_A_ENTIRE_matrix_cells_through_complete_parent levels state code size primitive matrix flat valid fat core terminal least depth frame finalRegion row target
  exact (selfcore_WHOLE_fixed_physical_matrix_profile_ALL_actual_cells roster originalSeed recovered.snd.fst recovered.snd.snd
    ((selfcoreReturnIsoShooterLabels parent.graph parent.fresh).forward row) (columns.forward target)).trans cells.symm

theorem selfcore_WHOLE_generated_COMPLETE_SOURCE_ALL_physical_shooter_coordinates
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
    (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
    (flat : Acyclic (deleteVertex (fun a b => state.returned.graph.val (some a) (some b)) state.point))
    (valid : T1T2Collapse state.returned.graph.val (some state.mark)) (fat : ∃ a : state.carrier,a≠state.mark)
    (core : SelfcoreNativeChainStateCore state) :
    let actual := selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix
    let loopless : Loopless actual.relation := (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).property.2.1
    let m : actual.carrier := Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark
    let shape := selfcore_literal_WHOLE_native_chain_outer_original_core_acceptance levels state code core size primitive matrix
    let ambientValid := (selfcore_literal_WHOLE_actual_chain_AND_outer_extraction_ready levels state code size primitive matrix valid fat).2.1
    let marked : actual.marks m := rfl
    let marks : ∀ a,actual.marks a → a=actual.header ∨ a=m := fun _ h => Or.inr h
    ∀ (terminal : OriginalTowerReturnNode actual) (least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val)
      (depth : Nat) (frame : TowerPhysicalAncestorFrame actual depth)
      (finalRegion : frame.region depth=terminal.region),
    let depthEq : depth=levels.length+1 := (selfcore_WHOLE_arbitrary_original_extraction_depth_AND_M_schedule_recovered
      levels state code size primitive matrix flat valid fat ambientValid marked terminal least frame finalRegion).1
    let bounded : levels.length+1≤depth := by omega
    let nativeTerminal := selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix
    let nativeLeast := selfcore_whole_canonical_terminal_seed_ENTIRE_least_node levels state code size primitive matrix flat fat
    let nativeFrame := selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix
    let terminals : terminal=nativeTerminal := selfcore_original_least_terminal_source_node_unique actual m terminal nativeTerminal least nativeLeast
    let agreement : ∀ j,j≤levels.length+1 → frame.region j=nativeFrame.region j :=
      fun j before => (tower_ancestor_same_terminal_prefix actual frame nativeFrame
        (finalRegion.trans (congrArg OriginalTowerReturnNode.region terminals)) j (by omega) before).1
    let support : ∀ j,(before : j<levels.length) → levels[j]'before=
      selfcoreOriginalAncestorLiteralMLevel actual ambientValid m marked terminal least frame finalRegion
        (levels.length-j) (by omega) (by omega) :=
      fun j before => (selfcore_WHOLE_original_canonical_frame_ALL_literal_M_levels levels state code size primitive matrix
        valid fat ambientValid marked terminal least frame finalRegion (by omega) (fun k before => agreement k (by omega)) j before).symm
    let rosterEq : selfcoreOriginalAncestorNativeMLevels actual ambientValid m marked terminal least frame finalRegion=levels :=
      (selfcore_WHOLE_arbitrary_original_extraction_depth_AND_M_schedule_recovered levels state code size primitive matrix
        flat valid fat ambientValid marked terminal least frame finalRegion).2
    let roster := selfcoreOriginalAncestorNativeMLevels actual ambientValid m marked terminal least frame finalRegion
    let arity := congrArg (fun xs : List SelfcoreLiteralMLevel => xs.length+1) rosterEq
    let seed : SelfcoreNativeChainState (levels.length+1) := arity ▸ selfcoreOriginalCanonicalCompleteSeed actual loopless shape ambientValid m marked marks terminal least frame finalRegion
    let oldBound : roster.length+1≤depth := by
      have count := selfcore_original_ancestor_NATIVE_M_list_exact_WHOLE_length actual ambientValid m marked terminal least frame finalRegion
      have positive := selfcore_original_terminal_complete_frame_depth_positive actual terminal frame finalRegion
      change roster.length+1≤depth
      dsimp only [roster]
      omega
    let physicalPartsEq : arity ▸ selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion
        (roster.length+1) (by omega) oldBound=
      selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion (levels.length+1) (by omega) bounded :=
      selfcore_original_recovery_physical_state_ENTIRE_parts_cast actual loopless m terminal least frame finalRegion
        (roster.length+1) (levels.length+1) arity (by omega) oldBound (by omega) bounded
    let seedRecovered := selfcoreReconstructionCastSource
      (arity ▸ selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion (roster.length+1) (by omega) oldBound)
      (selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion (levels.length+1) (by omega) bounded)
      seed physicalPartsEq (selfcoreSeedPartsIsoCast arity (selfcoreOriginalCanonicalCompleteSeedIso actual loopless shape ambientValid m marked marks terminal least frame finalRegion))
    let originalPhysical := selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion
      (levels.length+1) (by omega) bounded
    let nativePhysical := selfcoreWholeCanonicalTerminalPhysicalSeed levels state code size primitive matrix
    let physicalEq : originalPhysical=nativePhysical := selfcore_WHOLE_original_independent_frame_ENTIRE_terminal_physical_state_recovered
      levels state code size primitive matrix terminal least frame finalRegion bounded agreement
    let nativeRecovered := selfcoreReconstructionCastSource originalPhysical nativePhysical seed physicalEq seedRecovered
    let joinedIso := (selfcoreWholeCanonicalTerminalSeedIso levels state code size primitive matrix).trans nativeRecovered
    let finalSource := selfcoreLiteralNativeChainProduce levels state code
    let finalParent := selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion 1 (by omega) (by omega)
    let finalPhysical := selfcoreWholeCanonicalTerminalPhysicalSeed [] finalSource () size primitive matrix
    let finalEq : finalParent=finalPhysical := selfcore_WHOLE_original_independent_frame_ENTIRE_final_A_physical_state_recovered
      levels state code size primitive matrix terminal least frame finalRegion bounded agreement
    let finalSourceIso := selfcoreReconstructionCastTarget finalSource finalPhysical finalParent finalEq.symm
      (selfcoreWholeCanonicalTerminalSeedIso [] finalSource () size primitive matrix)
    let original := selfcoreOriginalCanonicalCompleteCodeRecovery actual loopless shape ambientValid m marked marks terminal least frame finalRegion
    ∀ row : {a : finalSource.carrier // finalSource.returned.graph.val (some a) none},
    HEq ((selfcoreWHOLEChainFixedPhysicalLabels roster
      (selfcoreOriginalCanonicalCompleteSeed actual loopless shape ambientValid m marked marks terminal least frame finalRegion) original.fst).forward
      ((selfcoreReturnIsoShooterLabels (finalSourceIso.trans original.snd).graph (finalSourceIso.trans original.snd).fresh).forward row).val)
      ((selfcoreFixedPhysicalChainSeedRelabel levels (selfcoreReturnIsoWholeBodyLabels joinedIso.graph joinedIso.fresh)).forward
        ((selfcoreWHOLEChainFixedPhysicalLabels levels state code).forward row.val)) := by
  intro actual loopless m shape ambientValid marked marks terminal least depth frame finalRegion depthEq bounded nativeTerminal nativeLeast nativeFrame terminals agreement support rosterEq roster arity seed oldBound physicalPartsEq seedRecovered originalPhysical nativePhysical physicalEq nativeRecovered joinedIso finalSource finalParent finalPhysical finalEq finalSourceIso original row
  let parent := finalSourceIso.trans original.snd
  have shooter := selfcore_return_iso_shooter_ALL_forward_physical_coordinates parent.graph parent.fresh row
  have body := selfcore_return_iso_WHOLE_body_ALL_forward_coordinates parent.graph parent.fresh row.val
  have same := Option.some.inj (shooter.symm.trans body)
  rw [same]
  exact selfcore_WHOLE_generated_COMPLETE_SOURCE_ALL_physical_body_coordinates levels state code size primitive matrix flat valid fat core terminal least depth frame finalRegion row.val
end
end ReducibleFlow.Formal

-- Actual SOURCE incidence and generated coordinates at independent stocks.
namespace ReducibleFlow.Formal
open Classical
section
attribute [local irreducible] finListing selectionSize selfcoreOriginalAncestorNativeMLevels selfcoreOriginalCanonicalCompleteCodeRecovery
theorem selfcore_WHOLE_generated_SOURCE_independent_allocation_ALL_native_outer_vertices
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
    (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
    (flat : Acyclic (deleteVertex (fun a b => state.returned.graph.val (some a) (some b)) state.point))
    (valid : T1T2Collapse state.returned.graph.val (some state.mark)) (fat : ∃ a : state.carrier,a≠state.mark)
    (core : SelfcoreNativeChainStateCore state) :
    let actual := selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix
    let loopless : Loopless actual.relation := (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).property.2.1
    let m : actual.carrier := Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark
    let shape := selfcore_literal_WHOLE_native_chain_outer_original_core_acceptance levels state code core size primitive matrix
    let ambientValid := (selfcore_literal_WHOLE_actual_chain_AND_outer_extraction_ready levels state code size primitive matrix valid fat).2.1
    let marked : actual.marks m := rfl
    let marks : ∀ a,actual.marks a → a=actual.header ∨ a=m := fun _ h => Or.inr h
    ∀ (terminal : OriginalTowerReturnNode actual) (least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val)
      (depth : Nat) (frame : TowerPhysicalAncestorFrame actual depth)
      (finalRegion : frame.region depth=terminal.region),
    let depthEq : depth=levels.length+1 := (selfcore_WHOLE_arbitrary_original_extraction_depth_AND_M_schedule_recovered
      levels state code size primitive matrix flat valid fat ambientValid marked terminal least frame finalRegion).1
    let bounded : levels.length+1≤depth := by omega
    let nativeTerminal := selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix
    let nativeLeast := selfcore_whole_canonical_terminal_seed_ENTIRE_least_node levels state code size primitive matrix flat fat
    let nativeFrame := selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix
    let terminals : terminal=nativeTerminal := selfcore_original_least_terminal_source_node_unique actual m terminal nativeTerminal least nativeLeast
    let agreement : ∀ j,j≤levels.length+1 → frame.region j=nativeFrame.region j :=
      fun j before => (tower_ancestor_same_terminal_prefix actual frame nativeFrame
        (finalRegion.trans (congrArg OriginalTowerReturnNode.region terminals)) j (by omega) before).1
    let rosterEq : selfcoreOriginalAncestorNativeMLevels actual ambientValid m marked terminal least frame finalRegion=levels :=
      (selfcore_WHOLE_arbitrary_original_extraction_depth_AND_M_schedule_recovered levels state code size primitive matrix
        flat valid fat ambientValid marked terminal least frame finalRegion).2
    let roster := selfcoreOriginalAncestorNativeMLevels actual ambientValid m marked terminal least frame finalRegion
    let finalSource := selfcoreLiteralNativeChainProduce levels state code
    let finalParent := selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion 1 (by omega) (by omega)
    let finalPhysical := selfcoreWholeCanonicalTerminalPhysicalSeed [] finalSource () size primitive matrix
    let finalEq : finalParent=finalPhysical := selfcore_WHOLE_original_independent_frame_ENTIRE_final_A_physical_state_recovered
      levels state code size primitive matrix terminal least frame finalRegion bounded agreement
    let finalSourceIso := selfcoreReconstructionCastTarget finalSource finalPhysical finalParent finalEq.symm
      (selfcoreWholeCanonicalTerminalSeedIso [] finalSource () size primitive matrix)
    let recovered := selfcoreOriginalOuterACompletePinnedLiteralCode actual loopless shape ambientValid m marked marks terminal least frame finalRegion
    let recoveredSize := (subtypeListing (markedLevelVertices actual)
      (fun q => q≠markedLevelLabel actual actual.header ∧ q≠markedLevelLabel actual m)).elements.length
    let outerIso := selfcoreOriginalOuterACompletePinnedWholeGraphIso actual loopless shape ambientValid m marked marks terminal least frame finalRegion
    let coordinates := selfcore_original_outer_A_COMPLETE_pinned_original_header_mark_coordinates actual loopless shape ambientValid m marked marks terminal least frame finalRegion
    let outerChild := selfcoreLiteralOuterAWholeChildTaggedIso levels roster state
      (selfcoreOriginalCanonicalCompleteSeed actual loopless shape ambientValid m marked marks terminal least frame finalRegion)
      code recovered.snd.fst size recoveredSize primitive recovered.fst matrix recovered.snd.snd outerIso coordinates.1 coordinates.2
    let parent := finalSourceIso.trans (selfcoreOriginalCanonicalCompleteRecoveredIso actual loopless shape ambientValid m marked marks terminal least frame finalRegion)
    let originalSeed := selfcoreOriginalCanonicalCompleteSeed actual loopless shape ambientValid m marked marks terminal least frame finalRegion
    let child := selfcoreLiteralNativeChainProduce roster originalSeed recovered.snd.fst
    let physical := selfcoreWHOLEChainFixedPhysicalLabels roster originalSeed recovered.snd.fst
    let source := selfcoreOriginalCanonicalCompleteSOURCEFixedPhysicalGraphIso actual loopless shape ambientValid m marked marks terminal least frame finalRegion
    let allocation := selfcoreOriginalIndependentPhysicalStockAllocation actual loopless shape ambientValid m marked marks terminal least frame finalRegion
    (∀ a : finalSource.carrier,
      source.forward (Sum.inr a)=Sum.inr
        (physical.forward ((selfcoreReturnIsoWholeBodyLabels parent.graph parent.fresh).forward a)) ∧
      allocation (Sum.inr (physical.forward ((selfcoreReturnIsoWholeBodyLabels parent.graph parent.fresh).forward a)))=Sum.inr a) ∧
    (∀ q : {q : Fin (size+2) // q≠⟨1,by omega⟩},
      ∃ r : {r : Fin (recoveredSize+2) // r≠⟨1,by omega⟩},
        r.val.val=q.val.val ∧ source.forward (Sum.inl q)=Sum.inl r ∧ allocation (Sum.inl r)=Sum.inl q) := by
  intro actual loopless m shape ambientValid marked marks terminal least depth frame finalRegion depthEq bounded nativeTerminal nativeLeast nativeFrame terminals agreement rosterEq roster finalSource finalParent finalPhysical finalEq finalSourceIso recovered recoveredSize outerIso coordinates outerChild parent originalSeed child physical source allocation
  have inverse := (selfcore_original_WHOLE_independent_stock_allocation_SOURCE_TWO_inverses actual loopless shape ambientValid m marked marks terminal least frame finalRegion).1
  constructor
  · intro a
    have body := selfcore_literal_outer_A_WHOLE_child_ALL_physical_coordinates levels roster state originalSeed code recovered.snd.fst size recoveredSize primitive recovered.fst matrix recovered.snd.snd outerIso coordinates.1 coordinates.2 a
    have same : outerChild=parent := selfcore_WHOLE_actual_original_outer_A_child_tagged_iso_ENTIRE_parent_join levels state code size primitive matrix flat valid fat core terminal least depth frame finalRegion
    change outerIso.forward (.inr a)=.inr ((selfcoreReturnIsoWholeBodyLabels outerChild.graph outerChild.fresh).forward a) at body
    rw [same] at body
    have coordinate : source.forward (.inr a)=.inr (physical.forward ((selfcoreReturnIsoWholeBodyLabels parent.graph parent.fresh).forward a)) := by
      change (selfcoreWHOLEChainFixedOuterPhysicalLabels roster originalSeed recovered.snd.fst recoveredSize).forward (outerIso.forward (.inr a))=_
      rw [body]
      rfl
    exact ⟨coordinate,coordinate ▸ inverse (.inr a)⟩
  · intro q
    have numeric := selfcore_WHOLE_actual_original_outer_A_ALL_quotient_numeric_coordinates levels state code size primitive matrix valid fat core terminal least frame finalRegion (.inl q)
    change (selfcoreNativeOneChildLabel (⟨1,by omega⟩ : Fin (recoveredSize+2)) (outerIso.forward (.inl q))).val=q.val.val at numeric
    cases seen : outerIso.forward (.inl q) with
    | inl r =>
      rw [seen] at numeric
      have value : r.val.val=q.val.val := numeric
      have coordinate : source.forward (.inl q)=.inl r := by
        change (selfcoreWHOLEChainFixedOuterPhysicalLabels roster originalSeed recovered.snd.fst recoveredSize).forward (outerIso.forward (.inl q))=_
        rw [seen]
        rfl
      exact ⟨r,value,coordinate,coordinate ▸ inverse (.inl q)⟩
    | inr b =>
      rw [seen] at numeric
      change 1=q.val.val at numeric
      exact False.elim (q.property (Fin.ext numeric.symm))
end
section
attribute [local irreducible] finListing selectionSize selfcoreOriginalAncestorNativeMLevels selfcoreOriginalCanonicalCompleteCodeRecovery

theorem selfcore_original_SOURCE_independent_allocation_ENTIRE_matrix_profile_cells
    (actual : MarkedStrongState.{0}) (loopless : Loopless actual.relation)
    (shape : CoreSelfcoreShape actual) (valid : actual.AllMarksValid)
    (m : actual.carrier) (marked : actual.marks m)
    (marks : ∀ a,actual.marks a → a=actual.header ∨ a=m)
    (terminal : OriginalTowerReturnNode actual) (least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val)
    {depth : Nat} (frame : TowerPhysicalAncestorFrame actual depth) (finalRegion : frame.region depth=terminal.region) :
    let levels := selfcoreOriginalAncestorNativeMLevels actual valid m marked terminal least frame finalRegion
    let seed := selfcoreOriginalCanonicalCompleteSeed actual loopless shape valid m marked marks terminal least frame finalRegion
    let size := (subtypeListing (markedLevelVertices actual) (fun q => q≠markedLevelLabel actual actual.header ∧ q≠markedLevelLabel actual m)).elements.length
    let recovered := selfcoreOriginalOuterACompletePinnedLiteralCode actual loopless shape valid m marked marks terminal least frame finalRegion
    let child := selfcoreLiteralNativeChainProduce levels seed recovered.snd.fst
    let allocation := selfcoreOriginalIndependentPhysicalStockAllocation actual loopless shape valid m marked marks terminal least frame finalRegion
    let labels := selfcoreWHOLEChainFixedOuterPhysicalLabels levels seed recovered.snd.fst size
    let physical := selfcoreWHOLEChainFixedPhysicalLabels levels seed recovered.snd.fst
    let targets := selfcorePrimitiveAOutgoingTargetLabels (finListing (size+2)) recovered.fst.val.val (⟨1,by omega⟩ : Fin (size+2))
    ∀ (row : {a : child.carrier // child.returned.graph.val (some a) none})
      (target : Fin (selectionSize (finListing (size+2)).elements (fun q => recovered.fst.val.val ⟨1,by omega⟩ q))),
    actual.relation (allocation (Sum.inr (physical.forward row.val)))
      (allocation (labels.forward (selfcoreNativeOneChildEntry (⟨1,by omega⟩ : Fin (size+2)) child.point (targets.forward target).val))) ↔
    selfcoreWHOLEFixedPhysicalMatrixProfile levels seed recovered.snd.fst recovered.snd.snd (physical.forward row.val) target := by
  intro levels seed size recovered child allocation labels physical targets row target
  let targetVertex := selfcoreNativeOneChildEntry (⟨1,by omega⟩ : Fin (size+2)) child.point (targets.forward target).val
  have original := selfcore_original_WHOLE_independent_stock_allocation_SOURCE_ALL_graph_edges actual loopless shape valid m marked marks terminal least frame finalRegion
    (labels.forward (.inr row.val)) (labels.forward targetVertex)
  have decode := selfcore_original_COMPLETE_SOURCE_payload_ENTIRE_literal_decode actual loopless shape valid m marked marks terminal least frame finalRegion
  rw [decode] at original
  let graph := selfcoreLiteralWHOLEFixedPhysicalOuterGraphIso levels seed recovered.snd.fst size recovered.fst recovered.snd.snd
  have physicalEdges := graph.edge_iff (.inr row.val) targetVertex
  have cells := selfcore_counted_A_ALL_raw_matrix_physical_cells_exact (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩
    (finListing (size+2)) child.vertices child.point recovered.fst child.returned
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) recovered.snd.snd row target
  exact original.trans (physicalEdges.symm.trans (cells.trans
    (selfcore_WHOLE_fixed_physical_matrix_profile_ALL_actual_cells levels seed recovered.snd.fst recovered.snd.snd row target).symm))
end
end ReducibleFlow.Formal

-- FR362: realize every independent equal-population physical frame through complete SOURCE.
namespace ReducibleFlow.Formal
open Classical
noncomputable def selfcoreIndependentFrameFiberLabels
    {V W : Type} (vertices : FiniteListing V) (others : FiniteListing W)
    {h m : V} {j n : W} {depth : Nat} {flag : Bool}
    (first : SelfcoreChainLabelFrame h m depth flag)
    (second : SelfcoreChainLabelFrame j n depth flag)
    (same : ∀ i, (tagFiberListing vertices first.owner i).elements.length =
      (tagFiberListing others second.owner i).elements.length)
    (i : Fin (depth+2)) : LabelIso (TagFiber first.owner i) (TagFiber second.owner i) := by
  let a : TagFiber first.owner i := ⟨first.entry i, first.entryIn i⟩
  let b : TagFiber second.owner i := ⟨second.entry i, second.entryIn i⟩
  by_cases last : i=⟨depth+1,by omega⟩
  · subst i
    exact doublyPointedLabelIso _ _ (same _) a ⟨m,first.mark⟩ b ⟨n,second.mark⟩
  · exact equalSizeRootedLabelIso _ _ (same i) a b

theorem selfcore_independent_frame_fiber_ALL_entries
    {V W : Type} (vertices : FiniteListing V) (others : FiniteListing W)
    {h m : V} {j n : W} {depth : Nat} {flag : Bool}
    (first : SelfcoreChainLabelFrame h m depth flag)
    (second : SelfcoreChainLabelFrame j n depth flag)
    (same : ∀ i, (tagFiberListing vertices first.owner i).elements.length =
      (tagFiberListing others second.owner i).elements.length)
    (i : Fin (depth+2)) :
    (selfcoreIndependentFrameFiberLabels vertices others first second same i).forward
      ⟨first.entry i,first.entryIn i⟩ = ⟨second.entry i,second.entryIn i⟩ := by
  unfold selfcoreIndependentFrameFiberLabels
  split
  · rename_i last
    subst i
    by_cases entry : first.entry ⟨depth+1,by omega⟩=m
    · have other : second.entry ⟨depth+1,by omega⟩=n := second.terminal.mpr (first.terminal.mp entry)
      have source : (⟨first.entry ⟨depth+1,by omega⟩,first.entryIn _⟩ : TagFiber first.owner ⟨depth+1,by omega⟩)=⟨m,first.mark⟩ := Subtype.ext entry
      rw [source]
      exact (doubly_pointed_labels_exit _ _ _ _ _ _ _).trans (Subtype.ext other.symm)
    · have other : second.entry ⟨depth+1,by omega⟩≠n := fun e => entry (first.terminal.mpr (second.terminal.mp e))
      exact doubly_pointed_labels_root _ _ _ _ _ _ _
        (fun e => entry (congrArg Subtype.val e)) (fun e => other (congrArg Subtype.val e))
  · exact equal_size_rooted_labels _ _ _

noncomputable def selfcoreIndependentEqualPopulationFrameLabels
    {V W : Type} (vertices : FiniteListing V) (others : FiniteListing W)
    {h m : V} {j n : W} {depth : Nat} {flag : Bool}
    (first : SelfcoreChainLabelFrame h m depth flag)
    (second : SelfcoreChainLabelFrame j n depth flag)
    (same : ∀ i, (tagFiberListing vertices first.owner i).elements.length =
      (tagFiberListing others second.owner i).elements.length) : ColoredLabelIso first.owner second.owner :=
  coloredLabelIsoAssemble first.owner second.owner
    (selfcoreIndependentFrameFiberLabels vertices others first second same)

theorem selfcore_independent_equal_population_frame_ALL_coordinates
    {V W : Type} (vertices : FiniteListing V) (others : FiniteListing W)
    {h m : V} {j n : W} {depth : Nat} {flag : Bool}
    (first : SelfcoreChainLabelFrame h m depth flag)
    (second : SelfcoreChainLabelFrame j n depth flag)
    (same : ∀ i, (tagFiberListing vertices first.owner i).elements.length =
      (tagFiberListing others second.owner i).elements.length) :
    let labels := selfcoreIndependentEqualPopulationFrameLabels vertices others first second same
    (∀ i,labels.val.forward (first.entry i)=second.entry i) ∧
      labels.val.forward h=j ∧ labels.val.forward m=n := by
  intro labels
  have fiber : ∀ i (v : TagFiber first.owner i),
      labels.val.forward v.val = ((selfcoreIndependentFrameFiberLabels vertices others first second same i).forward v).val := by
    intro i v
    change ((selfcoreIndependentFrameFiberLabels vertices others first second same (first.owner v.val)).forward ⟨v.val,rfl⟩).val=_
    rcases v with ⟨v,owned⟩
    cases owned
    rfl
  have entries : ∀ i, labels.val.forward (first.entry i)=second.entry i := by
    intro i
    exact (fiber i ⟨first.entry i,first.entryIn i⟩).trans
      (congrArg Subtype.val (selfcore_independent_frame_fiber_ALL_entries vertices others first second same i))
  refine ⟨entries,?_,?_⟩
  · exact (congrArg labels.val.forward first.rootEntry.symm).trans ((entries 0).trans second.rootEntry)
  · have atMark := fiber ⟨depth+1,by omega⟩ ⟨m,first.mark⟩
    simp only [selfcoreIndependentFrameFiberLabels] at atMark
    exact atMark.trans (congrArg Subtype.val (doubly_pointed_labels_exit _ _ _ _ _ _ _))

theorem selfcore_independent_frame_equal_ordinary_profiles_ALL_fiber_sizes
    {V W : Type} (vertices : FiniteListing V) (others : FiniteListing W)
    {h m : V} {j n : W} (different : m≠h) (otherDifferent : n≠j)
    {depth : Nat} {flag : Bool}
    (first : SelfcoreChainLabelFrame h m depth flag)
    (second : SelfcoreChainLabelFrame j n depth flag)
    (profiles : ∀ i,(selfcoreChainFramePopulation vertices first i).val=
      (selfcoreChainFramePopulation others second i).val) :
    ∀ i, (tagFiberListing vertices first.owner i).elements.length =
      (tagFiberListing others second.owner i).elements.length := by
  intro i
  have left := selfcore_chain_label_frame_ALL_ordinary_fiber_populations vertices different first i
  have right := selfcore_chain_label_frame_ALL_ordinary_fiber_populations others otherDifferent second i
  rw [profiles i] at left
  change (subtypeListing vertices (fun a => first.owner a=i)).elements.length=_
  rw [selection_size_listing]
  change _=(subtypeListing others (fun a => second.owner a=i)).elements.length
  rw [selection_size_listing]
  exact left.symm.trans right

section
attribute [local irreducible] finListing selectionSize selfcoreOriginalAncestorNativeMLevels selfcoreOriginalCanonicalCompleteCodeRecovery

theorem selfcore_original_COMPLETE_SOURCE_ANY_independent_equal_profile_frame_realization
    (actual : MarkedStrongState.{0}) (loopless : Loopless actual.relation)
    (shape : CoreSelfcoreShape actual) (valid : actual.AllMarksValid)
    (m : actual.carrier) (marked : actual.marks m) (different : m≠actual.header)
    (marks : ∀ a,actual.marks a → a=actual.header ∨ a=m)
    (terminal : OriginalTowerReturnNode actual)
    (least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val)
    {depth : Nat} (frame : TowerPhysicalAncestorFrame actual (depth+1))
    (finalRegion : frame.region (depth+1)=terminal.region)
    (independent : SelfcoreChainLabelFrame actual.header m depth
      (decide (frame.header (depth+1)=m)))
    (profiles : ∀ i,(selfcoreChainFramePopulation actual.vertices independent i).val=
      (selfcoreChainFramePopulation actual.vertices
        (selfcoreActualChainLabelFrame actual frame m (finalRegion.symm ▸ least.2.1)
          (finalRegion.symm ▸ least.2.2.1)) i).val) :
    let roster := selfcoreOriginalAncestorNativeMLevels actual valid m marked terminal least frame finalRegion
    let seed := selfcoreOriginalCanonicalCompleteSeed actual loopless shape valid m marked marks terminal least frame finalRegion
    let size := (subtypeListing (markedLevelVertices actual)
      (fun q => q≠markedLevelLabel actual actual.header ∧ q≠markedLevelLabel actual m)).elements.length
    let source := selfcoreOriginalCanonicalCompleteSOURCEFixedPhysicalGraphIso actual loopless shape valid m marked marks terminal least frame finalRegion
    let recovered := selfcoreOriginalOuterACompletePinnedLiteralCode actual loopless shape valid m marked marks terminal least frame finalRegion
    ∃ relabel : LabelIso actual.carrier actual.carrier,
      (∀ a, selfcoreFixedPhysicalOuterOwner roster size (source.forward (relabel.forward a))=(independent.owner a).val) ∧
      (∀ i : Fin (depth+2),source.forward (relabel.forward (independent.entry i))=
        selfcoreFixedPhysicalOuterEntries roster seed.point size i.val) ∧
      relabel.forward actual.header=actual.header ∧ relabel.forward m=m ∧
      (∀ a, relabel.backward (source.backward (source.forward (relabel.forward a)))=a) ∧
      (∀ w, source.forward (relabel.forward (relabel.backward (source.backward w)))=w) ∧
      (∀ a b,actual.relation (relabel.forward a) (relabel.forward b) ↔
        (selfcoreNativeWholeSeedFixedPhysicalGraphMap roster seed size recovered.fst ⟨seed.assignment,recovered.snd⟩).val
          (source.forward (relabel.forward a)) (source.forward (relabel.forward b))) := by
  intro roster seed size source recovered
  let chain := selfcoreActualChainLabelFrame actual frame m (finalRegion.symm ▸ least.2.1) (finalRegion.symm ▸ least.2.2.1)
  have same := selfcore_independent_frame_equal_ordinary_profiles_ALL_fiber_sizes actual.vertices actual.vertices different different independent chain profiles
  let labels := selfcoreIndependentEqualPopulationFrameLabels actual.vertices actual.vertices independent chain same
  have coordinates := selfcore_independent_equal_population_frame_ALL_coordinates actual.vertices actual.vertices independent chain same
  have stock := selfcore_original_COMPLETE_SOURCE_fixed_allocation_ALL_owners_AND_entries actual loopless shape valid m marked marks terminal least frame finalRegion
  refine ⟨labels.val,?_,?_,coordinates.2.1,coordinates.2.2,?_,?_,?_⟩
  · intro a
    exact (stock.2.1 (labels.val.forward a)).symm.trans (congrArg Fin.val (labels.property a))
  · intro i
    rw [coordinates.1 i]
    exact stock.2.2 i.val (by omega)
  · intro a
    rw [source.left_inverse,labels.val.left_inverse]
  · intro w
    rw [labels.val.right_inverse,source.right_inverse]
  · intro a b
    have edges := source.edge_iff (labels.val.forward a) (labels.val.forward b)
    have decoded := selfcore_original_COMPLETE_SOURCE_payload_ENTIRE_literal_decode actual loopless shape valid m marked marks terminal least frame finalRegion
    have graphEq := congrArg (fun data : (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩) ×
        SelfcoreLiteralNativeSeedWholeMatrixCode roster seed
          (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)) =>
      (selfcoreNativeWholeSeedFixedPhysicalGraphMap roster seed size data.fst data.snd).val) decoded
    exact edges.trans (Iff.of_eq (congrFun (congrFun graphEq (source.forward (labels.val.forward a)))
      (source.forward (labels.val.forward b))))
end
end ReducibleFlow.Formal

-- FR363: genuine selfcore pullback and exact independent physical frame recovery.
namespace ReducibleFlow.Formal
open Classical
noncomputable def selfcoreIndependentFramePullbackState (actual : MarkedStrongState.{0})
    (labels : LabelIso actual.carrier actual.carrier) (root : labels.forward actual.header=actual.header) : MarkedStrongState.{0} := by
  let relation := fun a b => actual.relation (labels.forward a) (labels.forward b)
  let iso : GraphIso actual.relation relation := {
    forward := labels.backward
    backward := labels.forward
    left_inverse := labels.right_inverse
    right_inverse := labels.left_inverse
    edge_iff := by intro a b; change actual.relation a b ↔ actual.relation (labels.forward (labels.backward a)) (labels.forward (labels.backward b)); rw [labels.right_inverse,labels.right_inverse] }
  have strong := graph_iso_strong iso actual.strong
  have hu := iso_hu iso (collapse_hu actual.headerValid)
  have backwardRoot : labels.backward actual.header=actual.header := by
    exact (congrArg labels.backward root).symm.trans (labels.left_inverse actual.header)
  change HUreducible relation (labels.backward actual.header) at hu
  rw [backwardRoot] at hu
  exact ⟨actual.carrier,actual.vertices,relation,actual.header,fun a => actual.marks (labels.forward a),strong,
    (finite_collapse_iff_hu actual.vertices.elements actual.vertices.complete (strong actual.header)).mpr hu⟩

noncomputable def selfcoreIndependentFramePullbackGraphIso (actual : MarkedStrongState.{0})
    (labels : LabelIso actual.carrier actual.carrier) (root : labels.forward actual.header=actual.header) :
    GraphIso actual.relation (selfcoreIndependentFramePullbackState actual labels root).relation where
  forward := labels.backward
  backward := labels.forward
  left_inverse := labels.right_inverse
  right_inverse := labels.left_inverse
  edge_iff := by
    intro a b
    change actual.relation a b ↔ actual.relation (labels.forward (labels.backward a)) (labels.forward (labels.backward b))
    rw [labels.right_inverse,labels.right_inverse]


theorem selfcore_original_least_fat_node_graph_iso_transport
    (first second : MarkedStrongState.{0}) (iso : GraphIso first.relation second.relation)
    (roots : iso.forward first.header=second.header)
    (m : first.carrier) (T : first.carrier → Prop) (e : first.carrier)
    (least : OriginalLeastFatMarkNode first m T e) :
    OriginalLeastFatMarkNode second (iso.forward m) (fun a => T (iso.backward a)) (iso.forward e) := by
  refine ⟨marked_core_hierarchy_descent_relabel first second iso roots T e least.1,?_,?_,?_⟩
  · change T (iso.backward (iso.forward m))
    rw [iso.left_inverse]; exact least.2.1
  · obtain ⟨v,member,different⟩ := least.2.2.1
    exact ⟨iso.forward v,by change T (iso.backward (iso.forward v)); rw [iso.left_inverse]; exact member,fun same => different (iso_injective iso same)⟩
  · intro U f descent member fat v inside
    have backwardRoots : iso.backward second.header=first.header :=
      (congrArg iso.backward roots).symm.trans (iso.left_inverse first.header)
    have path := marked_core_hierarchy_descent_relabel second first iso.symm backwardRoots U f descent
    have newFat : ∃ a,U (iso.forward a) ∧ a≠m := by
      obtain ⟨a,hit,different⟩ := fat
      exact ⟨iso.backward a,by rw [iso.right_inverse]; exact hit,fun same => different ((iso.right_inverse a).symm.trans (congrArg iso.forward same))⟩
    have original := least.2.2.2 (fun a => U (iso.forward a)) (iso.backward f) path member newFat (iso.backward v) inside
    simpa only [iso.right_inverse] using original

theorem selfcore_original_ANY_independent_equal_profile_frame_GENUINE_graph_recovery
    (actual : MarkedStrongState.{0}) (loopless : Loopless actual.relation)
    (shape : CoreSelfcoreShape actual) (valid : actual.AllMarksValid)
    (m : actual.carrier) (different : m≠actual.header)
    {depth : Nat} (frame : TowerPhysicalAncestorFrame actual (depth+1))
    (member : frame.region (depth+1) m)
    (fat : ∃ v,frame.region (depth+1) v ∧ v≠m)
    (least : OriginalLeastFatMarkNode actual m (frame.region (depth+1)) (frame.header (depth+1)))
    (independent : SelfcoreChainLabelFrame actual.header m depth (decide (frame.header (depth+1)=m)))
    (profiles : ∀ i,(selfcoreChainFramePopulation actual.vertices independent i).val=
      (selfcoreChainFramePopulation actual.vertices (selfcoreActualChainLabelFrame actual frame m member fat) i).val) :
    let chain := selfcoreActualChainLabelFrame actual frame m member fat
    let same := selfcore_independent_frame_equal_ordinary_profiles_ALL_fiber_sizes actual.vertices actual.vertices different different independent chain profiles
    let labels := selfcoreIndependentEqualPopulationFrameLabels actual.vertices actual.vertices independent chain same
    let pins := selfcore_independent_equal_population_frame_ALL_coordinates actual.vertices actual.vertices independent chain same
    let new := selfcoreIndependentFramePullbackState actual labels.val pins.2.1
    Loopless new.relation ∧ CoreSelfcoreShape new ∧ new.AllMarksValid ∧
      ∃ (newFrame : TowerPhysicalAncestorFrame new (depth+1))
        (newMember : newFrame.region (depth+1) m)
        (newFat : ∃ v,newFrame.region (depth+1) v ∧ v≠m),
        OriginalLeastFatMarkNode new m (newFrame.region (depth+1)) (newFrame.header (depth+1)) ∧
        HEq (selfcoreActualChainLabelFrame new newFrame m newMember newFat) independent ∧
        (∀ i a,newFrame.region i a ↔ frame.region i (labels.val.forward a)) ∧
        (∀ i,newFrame.header i=labels.val.backward (frame.header i)) ∧
        (∀ a b,new.relation a b ↔ actual.relation (labels.val.forward a) (labels.val.forward b)) := by
  intro chain same labels pins new
  let iso := selfcoreIndependentFramePullbackGraphIso actual labels.val pins.2.1
  have roots : iso.forward actual.header=new.header := by
    change labels.val.backward actual.header=actual.header
    exact (congrArg labels.val.backward pins.2.1).symm.trans (labels.val.left_inverse actual.header)
  have marks : ∀ a,actual.marks a ↔ new.marks (iso.forward a) := by
    intro a
    change actual.marks a ↔ actual.marks (labels.val.forward (labels.val.backward a))
    rw [labels.val.right_inverse]
  refine ⟨?_,marked_core_selfcore_shape_relabel actual new iso roots marks shape,
    (marked_state_joint_validity_relabel actual new iso marks).mp valid,?_⟩
  · intro a edge
    exact loopless (labels.val.forward a) edge
  · let transported := selfcoreOriginalAncestorFrameGraphIsoTransport actual new iso roots frame
    have transportedMember : transported.region (depth+1) m := by
      change frame.region (depth+1) (labels.val.forward m)
      rw [pins.2.2]
      exact member
    have transportedFat : ∃ v,transported.region (depth+1) v ∧ v≠m := by
      obtain ⟨v,hit,neq⟩ := fat
      refine ⟨labels.val.backward v,?_,?_⟩
      · change frame.region (depth+1) (labels.val.forward (labels.val.backward v))
        rw [labels.val.right_inverse]; exact hit
      · intro eq
        exact neq ((labels.val.right_inverse v).symm.trans ((congrArg labels.val.forward eq).trans pins.2.2))
    have markedIso : iso.forward m=m := (congrArg labels.val.backward pins.2.2).symm.trans (labels.val.left_inverse m)
    have transportedLeast : OriginalLeastFatMarkNode new m (transported.region (depth+1)) (transported.header (depth+1)) := by
      have moved := selfcore_original_least_fat_node_graph_iso_transport actual new iso roots m _ _ least
      change OriginalLeastFatMarkNode new (iso.forward m) (transported.region (depth+1)) (transported.header (depth+1)) at moved
      simpa only [markedIso] using moved
    refine ⟨transported,transportedMember,transportedFat,transportedLeast,?_,fun _ _ => Iff.rfl,fun _ => rfl,fun _ _ => Iff.rfl⟩
    have flags : decide (transported.header (depth+1)=m)=decide (frame.header (depth+1)=m) := by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      change labels.val.backward (frame.header (depth+1))=m ↔ frame.header (depth+1)=m
      constructor
      · intro eq
        exact (labels.val.right_inverse _).symm.trans ((congrArg labels.val.forward eq).trans pins.2.2)
      · intro eq
        exact (congrArg labels.val.backward eq).trans ((congrArg labels.val.backward pins.2.2).symm.trans (labels.val.left_inverse m))
    apply selfcore_chain_label_frame_ENTIRE_HEq_from_owner_entry _ independent flags
    · funext a
      apply Fin.ext
      have old := (tower_physical_stratum_owner_iff actual frame (labels.val.forward a)
        (chain.owner (labels.val.forward a))).mp rfl
      have owned : TowerPhysicalStratum new transported (chain.owner (labels.val.forward a)) a := old
      have transportedOwner := (tower_physical_stratum_owner_iff new transported a _).mpr owned
      change (towerPhysicalStratumOwner new transported a).val=(independent.owner a).val
      exact (congrArg Fin.val transportedOwner).trans (congrArg Fin.val (labels.property a))
    · funext i
      change labels.val.backward (frame.header i.val)=independent.entry i
      have coordinate := pins.1 i
      change labels.val.forward (independent.entry i)=frame.header i.val at coordinate
      exact (congrArg labels.val.backward coordinate).symm.trans (labels.val.left_inverse _)
end ReducibleFlow.Formal

-- FR364: genuine original graph fibers and equal-profile count transport.
namespace ReducibleFlow.Formal
open Classical
noncomputable def SelfcoreOriginalIndependentFrameGraphCondition
    {V : Type} (vertices : FiniteListing V) {h m : V} {depth : Nat} {flag : Bool}
    (frame : SelfcoreChainLabelFrame h m depth flag) (graph : StrongRootedGraph V h) : Prop :=
  let actual := selfcoreOriginalTwoMarkGraphState vertices h m graph
  T1T2Collapse graph.val m ∧ CoreSelfcoreShape actual ∧
    ∃ physical : TowerPhysicalAncestorFrame actual (depth+1),
      OriginalLeastFatMarkNode actual m (physical.region (depth+1)) (physical.header (depth+1)) ∧
      (∀ a,towerPhysicalStratumOwner actual physical a=frame.owner a) ∧
      (∀ i : Fin (depth+2),physical.header i.val=frame.entry i)

noncomputable def SelfcoreOriginalIndependentFrameGraphs
    {V : Type} (vertices : FiniteListing V) {h m : V} {depth : Nat} {flag : Bool}
    (frame : SelfcoreChainLabelFrame h m depth flag) :=
  {graph : StrongRootedGraph V h // SelfcoreOriginalIndependentFrameGraphCondition vertices frame graph}

noncomputable def selfcoreOriginalIndependentFrameGraphListing
    {V : Type} (vertices : FiniteListing V) {h m : V} {depth : Nat} {flag : Bool}
    (frame : SelfcoreChainLabelFrame h m depth flag) : FiniteListing (SelfcoreOriginalIndependentFrameGraphs vertices frame) :=
  subtypeListing (strongRootedGraphListing vertices h) _

theorem selfcore_original_independent_frame_graph_condition_TRANSPORT
    {V : Type} (vertices : FiniteListing V) {h m : V} {depth : Nat} {flag : Bool}
    (first second : SelfcoreChainLabelFrame h m depth flag)
    (labels : ColoredLabelIso first.owner second.owner)
    (entries : ∀ i,labels.val.forward (first.entry i)=second.entry i)
    (roots : labels.val.forward h=h) (marked : labels.val.forward m=m)
    (graph : StrongRootedGraph V h)
    (condition : SelfcoreOriginalIndependentFrameGraphCondition vertices first graph) :
    SelfcoreOriginalIndependentFrameGraphCondition vertices second
      (transportStrongRootedGraph labels.val vertices roots graph) := by
  let old := selfcoreOriginalTwoMarkGraphState vertices h m graph
  let newGraph := transportStrongRootedGraph labels.val vertices roots graph
  let new := selfcoreOriginalTwoMarkGraphState vertices h m newGraph
  let iso : GraphIso old.relation new.relation := transportedRelationIso labels.val graph.val
  have rootIso : iso.forward old.header=new.header := roots
  have markIso : iso.forward m=m := marked
  have marks : ∀ a,old.marks a ↔ new.marks (iso.forward a) := by
    intro a
    change (a=h ∨ a=m) ↔ (labels.val.forward a=h ∨ labels.val.forward a=m)
    constructor
    · rintro (atRoot | atMark)
      · exact Or.inl ((congrArg labels.val.forward atRoot).trans roots)
      · exact Or.inr ((congrArg labels.val.forward atMark).trans marked)
    · rintro (atRoot | atMark)
      · exact Or.inl (label_iso_injective labels.val (atRoot.trans roots.symm))
      · exact Or.inr (label_iso_injective labels.val (atMark.trans marked.symm))
  obtain ⟨valid,shape,physical,least,owners,oldEntries⟩ := condition
  let moved := selfcoreOriginalAncestorFrameGraphIsoTransport old new iso rootIso physical
  have movedLeast : OriginalLeastFatMarkNode new m (moved.region (depth+1)) (moved.header (depth+1)) := by
    have result := selfcore_original_least_fat_node_graph_iso_transport old new iso rootIso m _ _ least
    change OriginalLeastFatMarkNode new (iso.forward m) (moved.region (depth+1)) (moved.header (depth+1)) at result
    simpa only [markIso] using result
  refine ⟨?_,marked_core_selfcore_shape_relabel old new iso rootIso marks shape,moved,movedLeast,?_,?_⟩
  · have movedValid := (marked_state_root_validity_relabel old new iso m).mp valid
    change T1T2Collapse newGraph.val (iso.forward m) at movedValid
    rw [markIso] at movedValid
    exact movedValid
  · intro a
    have oldOwner := (tower_physical_stratum_owner_iff old physical (labels.val.backward a)
      (towerPhysicalStratumOwner old physical (labels.val.backward a))).mp rfl
    have newOwner : TowerPhysicalStratum new moved
        (towerPhysicalStratumOwner old physical (labels.val.backward a)) a := oldOwner
    have chosen := (tower_physical_stratum_owner_iff new moved a _).mpr newOwner
    exact chosen.trans ((owners (labels.val.backward a)).trans
      (colored_label_inverse_tag first.owner second.owner labels a))
  · intro i
    change labels.val.forward (physical.header i.val)=second.entry i
    exact (congrArg labels.val.forward (oldEntries i)).trans (entries i)

noncomputable def selfcoreOriginalIndependentFrameGraphTransport
    {V : Type} (vertices : FiniteListing V) {h m : V} {depth : Nat} {flag : Bool}
    (first second : SelfcoreChainLabelFrame h m depth flag)
    (labels : ColoredLabelIso first.owner second.owner)
    (entries : ∀ i,labels.val.forward (first.entry i)=second.entry i)
    (roots : labels.val.forward h=h) (marked : labels.val.forward m=m)
    (graph : SelfcoreOriginalIndependentFrameGraphs vertices first) :
    SelfcoreOriginalIndependentFrameGraphs vertices second :=
  ⟨transportStrongRootedGraph labels.val vertices roots graph.val,
    selfcore_original_independent_frame_graph_condition_TRANSPORT vertices first second labels entries roots marked graph.val graph.property⟩

noncomputable def selfcoreOriginalIndependentFrameGraphLabels
    {V : Type} (vertices : FiniteListing V) {h m : V} {depth : Nat} {flag : Bool}
    (first second : SelfcoreChainLabelFrame h m depth flag)
    (labels : ColoredLabelIso first.owner second.owner)
    (entries : ∀ i,labels.val.forward (first.entry i)=second.entry i)
    (roots : labels.val.forward h=h) (marked : labels.val.forward m=m) :
    LabelIso (SelfcoreOriginalIndependentFrameGraphs vertices first) (SelfcoreOriginalIndependentFrameGraphs vertices second) := by
  let inverse : ColoredLabelIso second.owner first.owner :=
    ⟨labels.val.symm,colored_label_inverse_tag first.owner second.owner labels⟩
  have inverseEntries : ∀ i,labels.val.backward (second.entry i)=first.entry i :=
    fun i => (congrArg labels.val.backward (entries i)).symm.trans (labels.val.left_inverse _)
  have inverseRoot : labels.val.backward h=h := (congrArg labels.val.backward roots).symm.trans (labels.val.left_inverse h)
  have inverseMark : labels.val.backward m=m := (congrArg labels.val.backward marked).symm.trans (labels.val.left_inverse m)
  exact {
    forward := selfcoreOriginalIndependentFrameGraphTransport vertices first second labels entries roots marked
    backward := selfcoreOriginalIndependentFrameGraphTransport vertices second first inverse inverseEntries inverseRoot inverseMark
    left_inverse := fun graph => Subtype.ext (Subtype.ext (transported_relation_roundtrip labels.val graph.val.val))
    right_inverse := fun graph => Subtype.ext (Subtype.ext (transported_relation_roundtrip labels.val.symm graph.val.val)) }

theorem selfcore_original_ANY_equal_profile_frames_GENUINE_graph_fiber_count
    {V : Type} (vertices : FiniteListing V) {h m : V} (different : m≠h) {depth : Nat} {flag : Bool}
    (first second : SelfcoreChainLabelFrame h m depth flag)
    (profiles : ∀ i,(selfcoreChainFramePopulation vertices first i).val=(selfcoreChainFramePopulation vertices second i).val) :
    finiteCardinality ⟨selfcoreOriginalIndependentFrameGraphListing vertices first⟩=
      finiteCardinality ⟨selfcoreOriginalIndependentFrameGraphListing vertices second⟩ := by
  let same := selfcore_independent_frame_equal_ordinary_profiles_ALL_fiber_sizes vertices vertices different different first second profiles
  let labels := selfcoreIndependentEqualPopulationFrameLabels vertices vertices first second same
  have pins := selfcore_independent_equal_population_frame_ALL_coordinates vertices vertices first second same
  let graphs := selfcoreOriginalIndependentFrameGraphLabels vertices first second labels pins.1 pins.2.1 pins.2.2
  exact cardinality_bijection _ _ graphs.forward graphs.backward graphs.left_inverse graphs.right_inverse
theorem selfcore_original_genuine_frame_fiber_ALL_regions_and_entries
    {V : Type} (vertices : FiniteListing V) {h m : V} {depth : Nat} {flag : Bool}
    (frame : SelfcoreChainLabelFrame h m depth flag) (graph : StrongRootedGraph V h)
    (physical : TowerPhysicalAncestorFrame (selfcoreOriginalTwoMarkGraphState vertices h m graph) (depth+1))
    (owners : ∀ a,towerPhysicalStratumOwner _ physical a=frame.owner a)
    (entries : ∀ i : Fin (depth+2),physical.header i.val=frame.entry i) :
    (∀ i : Fin (depth+2),∀ a,physical.region i.val a ↔ i.val ≤ (frame.owner a).val) ∧
    (∀ i : Fin (depth+2),physical.header i.val=frame.entry i) := by
  refine ⟨?_,entries⟩
  intro i a
  have regions := tower_physical_owner_region_iff
    (selfcoreOriginalTwoMarkGraphState vertices h m graph) physical a i.val (by omega)
  rw [owners a] at regions
  exact regions

theorem selfcore_original_genuine_frame_fiber_extraction_MEMBERSHIP
    {V : Type} (vertices : FiniteListing V) {h m : V} (graph : StrongRootedGraph V h)
    (valid : T1T2Collapse graph.val m)
    (shape : CoreSelfcoreShape (selfcoreOriginalTwoMarkGraphState vertices h m graph))
    {depth : Nat}
    (physical : TowerPhysicalAncestorFrame (selfcoreOriginalTwoMarkGraphState vertices h m graph) (depth+1))
    (least : OriginalLeastFatMarkNode (selfcoreOriginalTwoMarkGraphState vertices h m graph) m
      (physical.region (depth+1)) (physical.header (depth+1))) :
    SelfcoreOriginalIndependentFrameGraphCondition vertices
      (selfcoreActualChainLabelFrame _ physical m least.2.1 least.2.2.1) graph := by
  exact ⟨valid,shape,physical,least,fun _ => rfl,fun _ => rfl⟩

theorem selfcore_original_genuine_frame_fiber_witness_ALL_regions_headers_unique
    {V : Type} (vertices : FiniteListing V) {h m : V} {depth : Nat} {flag : Bool}
    (frame : SelfcoreChainLabelFrame h m depth flag) (graph : StrongRootedGraph V h)
    (first second : TowerPhysicalAncestorFrame (selfcoreOriginalTwoMarkGraphState vertices h m graph) (depth+1))
    (firstOwners : ∀ a,towerPhysicalStratumOwner _ first a=frame.owner a)
    (secondOwners : ∀ a,towerPhysicalStratumOwner _ second a=frame.owner a)
    (firstEntries : ∀ i : Fin (depth+2),first.header i.val=frame.entry i)
    (secondEntries : ∀ i : Fin (depth+2),second.header i.val=frame.entry i) :
    (∀ i : Fin (depth+2),first.region i.val=second.region i.val) ∧
    (∀ i : Fin (depth+2),first.header i.val=second.header i.val) := by
  have left := selfcore_original_genuine_frame_fiber_ALL_regions_and_entries vertices frame graph first firstOwners firstEntries
  have right := selfcore_original_genuine_frame_fiber_ALL_regions_and_entries vertices frame graph second secondOwners secondEntries
  refine ⟨?_,fun i => (firstEntries i).trans (secondEntries i).symm⟩
  intro i
  funext a
  exact propext ((left.1 i a).trans (right.1 i a).symm)

end ReducibleFlow.Formal

-- FR365: complete native SOURCE representation from genuine original graph fibers.
namespace ReducibleFlow.Formal
open Classical

theorem selfcore_original_genuine_frame_graph_ALL_marks_valid
    {V : Type} (vertices : FiniteListing V) {h m : V} {depth : Nat} {flag : Bool}
    (frame : SelfcoreChainLabelFrame h m depth flag)
    (graph : SelfcoreOriginalIndependentFrameGraphs vertices frame) :
    (selfcoreOriginalTwoMarkGraphState vertices h m graph.val).AllMarksValid := by
  intro a marked
  change a=h ∨ a=m at marked
  rcases marked with atRoot | atMark
  · change T1T2Collapse graph.val.val a
    rw [atRoot]
    exact graph.val.property.2.2
  · change T1T2Collapse graph.val.val a
    rw [atMark]
    exact graph.property.1

noncomputable def selfcoreOriginalGenuineFiberAncestorFrame
    {V : Type} (vertices : FiniteListing V) {h m : V} {depth : Nat} {flag : Bool}
    (frame : SelfcoreChainLabelFrame h m depth flag)
    (graph : SelfcoreOriginalIndependentFrameGraphs vertices frame) :
    TowerPhysicalAncestorFrame (selfcoreOriginalTwoMarkGraphState vertices h m graph.val) (depth+1) :=
  Classical.choose graph.property.2.2

attribute [local irreducible] finListing selectionSize selfcoreOriginalAncestorNativeMLevels selfcoreOriginalCanonicalCompleteCodeRecovery

-- The graph domain supplies every premise of complete native SOURCE recovery.
theorem selfcore_original_GENUINE_frame_fiber_ENTIRE_SOURCE_representation
    {V : Type} (vertices : FiniteListing V) {h m : V} {depth : Nat} {flag : Bool}
    (frame : SelfcoreChainLabelFrame h m depth flag)
    (graph : SelfcoreOriginalIndependentFrameGraphs vertices frame) :
    let actual := selfcoreOriginalTwoMarkGraphState vertices h m graph.val
    let physical := selfcoreOriginalGenuineFiberAncestorFrame vertices frame graph
    let terminal := selfcoreOriginalAncestorNode actual physical (depth+1) (by omega) (by omega)
    let loopless := graph.val.property.2.1
    let shape := graph.property.2.1
    let valid := selfcore_original_genuine_frame_graph_ALL_marks_valid vertices frame graph
    let marked : actual.marks m := Or.inr rfl
    let marks : ∀ a,actual.marks a → a=actual.header ∨ a=m := fun _ hit => hit
    let least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val :=
      (Classical.choose_spec graph.property.2.2).1
    let finalRegion : physical.region (depth+1)=terminal.region := rfl
    let roster := selfcoreOriginalAncestorNativeMLevels actual valid m marked terminal least physical finalRegion
    let seed := selfcoreOriginalCanonicalCompleteSeed actual loopless shape valid m marked marks terminal least physical finalRegion
    let size := (subtypeListing (markedLevelVertices actual)
      (fun q => q≠markedLevelLabel actual actual.header ∧ q≠markedLevelLabel actual m)).elements.length
    let source := selfcoreOriginalCanonicalCompleteSOURCEFixedPhysicalGraphIso actual loopless shape valid m marked marks terminal least physical finalRegion
    let allocation := selfcoreOriginalIndependentPhysicalStockAllocation actual loopless shape valid m marked marks terminal least physical finalRegion
    let written := selfcoreOriginalCanonicalCompleteAlignedOuterSourceCode actual loopless shape valid m marked marks terminal least physical finalRegion
    depth=roster.length ∧
    (∀ a,selfcoreFixedPhysicalOuterOwner roster size (source.forward a)=(frame.owner a).val) ∧
    (∀ i : Fin (depth+2),source.forward (frame.entry i)=selfcoreFixedPhysicalOuterEntries roster seed.point size i.val) ∧
    (∀ a,allocation (source.forward a)=a) ∧
    (∀ w,source.forward (allocation w)=w) ∧
    (∀ candidate : (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩) ×
      SelfcoreNativeSeedAlignedWholeSourceCode roster seed
        (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)),
      let decoded := (selfcoreSourceNativeWHOLEOuterSeedCodeLabels roster seed size).forward candidate
      (∀ a b,graph.val.val (allocation a) (allocation b) ↔
        (selfcoreNativeWholeSeedFixedPhysicalGraphMap roster seed size decoded.fst decoded.snd).val a b) ↔ candidate=written) ∧
    (∀ a b,graph.val.val (allocation a) (allocation b) ↔
      (selfcoreNativeWholeSeedFixedPhysicalGraphMap roster seed size
        ((selfcoreSourceNativeWHOLEOuterSeedCodeLabels roster seed size).forward written).fst
        ((selfcoreSourceNativeWHOLEOuterSeedCodeLabels roster seed size).forward written).snd).val a b) ∧
    Acyclic (deleteVertex (fun a b => seed.returned.graph.val (some a) (some b)) seed.point) ∧
    T1T2Collapse seed.returned.graph.val (some seed.mark) ∧
    (let flat := (selfcore_original_COMPLETE_canonical_seed_actual_flat_AND_fat actual loopless shape valid m marked marks terminal least physical finalRegion).1
     let seedValid := selfcore_original_COMPLETE_canonical_seed_actual_mark_valid actual loopless shape valid m marked marks terminal least physical finalRegion
     (∃ _atEntry : seed.mark=seed.point, ∃ data : SelfcoreLiteralFSSeedData seed.point (roster.length+1),
       (selfcoreLiteralFSSeedActualReturnLabels seed.vertices seed.point (roster.length+1)).forward data=
         ⟨⟨seed.returned,flat⟩,seed.assignment⟩) ∨
     (∃ different : seed.mark≠seed.point, ∃ data : SelfcoreLiteralIsSeedData seed.point seed.mark (roster.length+1),
       (selfcoreLiteralIsSeedActualReturnLabels seed.vertices seed.point seed.mark different (roster.length+1)).forward data=
         ⟨⟨seed.returned,flat,seedValid⟩,seed.assignment⟩)) := by
  intro actual physical terminal loopless shape valid marked marks least finalRegion roster seed size source allocation written
  have physicalSpec := Classical.choose_spec graph.property.2.2
  have stock := selfcore_original_COMPLETE_SOURCE_fixed_allocation_ALL_owners_AND_entries actual loopless shape valid m marked marks terminal least physical finalRegion
  have inverses := selfcore_original_WHOLE_independent_stock_allocation_SOURCE_TWO_inverses actual loopless shape valid m marked marks terminal least physical finalRegion
  have count : depth+1=roster.length+1 := stock.1
  refine ⟨by omega,?_,?_,inverses.1,inverses.2,?_,?_,?_,?_,?_⟩
  · intro a
    exact (stock.2.1 a).symm.trans (congrArg Fin.val (physicalSpec.2.1 a))
  · intro i
    exact (congrArg source.forward (physicalSpec.2.2 i)).symm.trans (stock.2.2 i.val (by omega))
  · exact selfcore_original_WHOLE_stock_SOURCE_payload_recovery_iff actual loopless shape valid m marked marks terminal least physical finalRegion
  · exact selfcore_original_WHOLE_independent_stock_allocation_SOURCE_ALL_graph_edges actual loopless shape valid m marked marks terminal least physical finalRegion
  · exact (selfcore_original_COMPLETE_canonical_seed_actual_flat_AND_fat actual loopless shape valid m marked marks terminal least physical finalRegion).1
  · exact selfcore_original_COMPLETE_canonical_seed_actual_mark_valid actual loopless shape valid m marked marks terminal least physical finalRegion
  · exact selfcore_original_COMPLETE_canonical_seed_ENTIRE_FS_Is_source_membership actual loopless shape valid m marked marks terminal least physical finalRegion
end ReducibleFlow.Formal

-- FR366: generated native packages lie in the genuine original physical-frame domain.
namespace ReducibleFlow.Formal
open Classical
attribute [local irreducible] finListing selectionSize

theorem selfcore_WHOLE_generated_fixed_physical_GENUINE_original_fiber_membership
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
    (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
    (flat : Acyclic (deleteVertex (fun a b => state.returned.graph.val (some a) (some b)) state.point))
    (valid : T1T2Collapse state.returned.graph.val (some state.mark))
    (fat : ∃ a : state.carrier,a≠state.mark) (core : SelfcoreNativeChainStateCore state) :
    let vertices := selfcoreFixedPhysicalOuterListing levels state.vertices size
    let root := selfcoreFixedPhysicalOuterRoot levels state.carrier size
    let mark : SelfcoreFixedPhysicalOuterCarrier levels state.carrier size := Sum.inr (selfcoreFixedPhysicalSeedEmbedding levels state.mark)
    let graph := selfcoreLiteralWHOLEFixedPhysicalOuterGraph levels state code size primitive matrix
    ∃ flag, ∃ frame : SelfcoreChainLabelFrame root mark levels.length flag,
      SelfcoreOriginalIndependentFrameGraphCondition vertices frame graph ∧
      (∀ a,(frame.owner a).val=selfcoreFixedPhysicalOuterOwner levels size a) ∧
      (∀ i : Fin (levels.length+2),frame.entry i=selfcoreFixedPhysicalOuterEntries levels state.point size i.val) := by
  intro vertices root mark graph
  let actual := selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix
  let oldGraph := selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix
  let oldMark : actual.carrier := Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark
  let old := selfcoreOriginalTwoMarkGraphState actual.vertices actual.header oldMark oldGraph
  let new := selfcoreOriginalTwoMarkGraphState vertices root mark graph
  let iso : GraphIso old.relation new.relation := selfcoreLiteralWHOLEFixedPhysicalOuterGraphIso levels state code size primitive matrix
  have pins := selfcore_WHOLE_fixed_outer_physical_header_and_mark_exact levels state code size
  have roots : iso.forward old.header=new.header := pins.1
  have marksPin : iso.forward oldMark=mark := pins.2
  have marks : ∀ a,old.marks a ↔ new.marks (iso.forward a) := by
    intro a
    change (a=old.header ∨ a=oldMark) ↔ (iso.forward a=new.header ∨ iso.forward a=mark)
    constructor
    · rintro (atRoot | atMark)
      · exact Or.inl ((congrArg iso.forward atRoot).trans roots)
      · exact Or.inr ((congrArg iso.forward atMark).trans marksPin)
    · rintro (atRoot | atMark)
      · exact Or.inl (iso_injective iso (atRoot.trans roots.symm))
      · exact Or.inr (iso_injective iso (atMark.trans marksPin.symm))
  have oldShape : CoreSelfcoreShape old := by
    have shape := selfcore_literal_WHOLE_native_chain_outer_original_core_acceptance levels state code core size primitive matrix
    intro T b path proper clean
    apply shape T b path proper
    intro a hit marked
    exact clean a hit (Or.inr marked)
  have oldValid : T1T2Collapse old.relation oldMark :=
    (selfcore_literal_WHOLE_actual_chain_AND_outer_extraction_ready levels state code size primitive matrix valid fat).2.1 oldMark rfl
  let original := selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix
  let physical : TowerPhysicalAncestorFrame old (levels.length+1) :=
    ⟨original.region,original.header,original.representative,original.initial,original.initialHeader,
      original.proper,original.nextRegion,original.nextEntry,original.nextHierarchy⟩
  have least : OriginalLeastFatMarkNode old oldMark (physical.region (levels.length+1)) (physical.header (levels.length+1)) := by
    exact selfcore_whole_canonical_terminal_seed_ENTIRE_least_node levels state code size primitive matrix flat fat
  let moved := selfcoreOriginalAncestorFrameGraphIsoTransport old new iso roots physical
  have movedLeast : OriginalLeastFatMarkNode new mark (moved.region (levels.length+1)) (moved.header (levels.length+1)) := by
    have result := selfcore_original_least_fat_node_graph_iso_transport old new iso roots oldMark _ _ least
    change OriginalLeastFatMarkNode new (iso.forward oldMark) (moved.region (levels.length+1)) (moved.header (levels.length+1)) at result
    rw [marksPin] at result
    exact result
  let frame := selfcoreActualChainLabelFrame new moved mark movedLeast.2.1 movedLeast.2.2.1
  refine ⟨_,frame,?_,?_,?_⟩
  · refine ⟨?_,marked_core_selfcore_shape_relabel old new iso roots marks oldShape,moved,movedLeast,fun _ => rfl,fun _ => rfl⟩
    have result := (marked_state_root_validity_relabel old new iso oldMark).mp oldValid
    change T1T2Collapse graph.val (iso.forward oldMark) at result
    rw [marksPin] at result
    exact result
  · intro a
    have selected := (tower_physical_stratum_owner_iff old physical (iso.backward a)
      (towerPhysicalStratumOwner old physical (iso.backward a))).mp rfl
    have movedSelected : TowerPhysicalStratum new moved (towerPhysicalStratumOwner old physical (iso.backward a)) a := selected
    have owner := (tower_physical_stratum_owner_iff new moved a _).mpr movedSelected
    have originalOwner := selfcore_literal_COMPLETE_fixed_outer_labels_ALL_original_owners levels state code size primitive matrix (iso.backward a)
    change (towerPhysicalStratumOwner new moved a).val=_
    change (towerPhysicalStratumOwner old physical (iso.backward a)).val=selfcoreFixedPhysicalOuterOwner levels size (iso.forward (iso.backward a)) at originalOwner
    exact (congrArg Fin.val owner).trans (originalOwner.trans (congrArg (selfcoreFixedPhysicalOuterOwner levels size) (iso.right_inverse a)))
  · intro i
    change iso.forward (physical.header i.val)=_
    exact selfcore_literal_COMPLETE_fixed_outer_labels_ALL_original_entries levels state code size primitive matrix i.val
theorem selfcore_WHOLE_generated_ANY_fixed_physical_frame_GENUINE_membership
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
    (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
    (flat : Acyclic (deleteVertex (fun a b => state.returned.graph.val (some a) (some b)) state.point))
    (valid : T1T2Collapse state.returned.graph.val (some state.mark))
    (fat : ∃ a : state.carrier,a≠state.mark) (core : SelfcoreNativeChainStateCore state) :
    let vertices := selfcoreFixedPhysicalOuterListing levels state.vertices size
    let root := selfcoreFixedPhysicalOuterRoot levels state.carrier size
    let mark : SelfcoreFixedPhysicalOuterCarrier levels state.carrier size := Sum.inr (selfcoreFixedPhysicalSeedEmbedding levels state.mark)
    let graph := selfcoreLiteralWHOLEFixedPhysicalOuterGraph levels state code size primitive matrix
    ∀ {flag : Bool} (frame : SelfcoreChainLabelFrame root mark levels.length flag),
      (∀ a,(frame.owner a).val=selfcoreFixedPhysicalOuterOwner levels size a) →
      (∀ i : Fin (levels.length+2),frame.entry i=selfcoreFixedPhysicalOuterEntries levels state.point size i.val) →
      SelfcoreOriginalIndependentFrameGraphCondition vertices frame graph := by
  intro vertices root mark graph flag frame owners entries
  obtain ⟨nativeFlag,native,member,nativeOwners,nativeEntries⟩ :=
    selfcore_WHOLE_generated_fixed_physical_GENUINE_original_fiber_membership levels state code size primitive matrix flat valid fat core
  have ownerEq : native.owner=frame.owner := by
    funext a
    exact Fin.ext ((nativeOwners a).trans (owners a).symm)
  have entryEq : native.entry=frame.entry := by
    funext i
    exact (nativeEntries i).trans (entries i).symm
  have flags : nativeFlag=flag := by
    apply Bool.eq_iff_iff.mpr
    exact native.terminal.symm.trans
      ((Iff.of_eq (congrArg (fun e => e=mark) (congrFun entryEq ⟨levels.length+1,by omega⟩))).trans frame.terminal)
  cases flags
  have frameEq : native=frame := selfcore_chain_label_frame_ext native frame ownerEq entryEq
  exact frameEq ▸ member
theorem selfcore_WHOLE_native_seed_graph_map_ANY_physical_frame_GENUINE_domain
    {parts : Nat} (levels : List SelfcoreLiteralMLevel) (seed : SelfcoreNativeChainState parts) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
    (code : SelfcoreLiteralNativeSeedWholeMatrixCode levels seed
      (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
    (flat : Acyclic (deleteVertex (fun a b => seed.returned.graph.val (some a) (some b)) seed.point))
    (valid : T1T2Collapse seed.returned.graph.val (some seed.mark))
    (fat : ∃ a : seed.carrier,a≠seed.mark) (core : SelfcoreNativeChainStateCore seed) :
    let vertices := selfcoreFixedPhysicalOuterListing levels seed.vertices size
    let root := selfcoreFixedPhysicalOuterRoot levels seed.carrier size
    let mark : SelfcoreFixedPhysicalOuterCarrier levels seed.carrier size := Sum.inr (selfcoreFixedPhysicalSeedEmbedding levels seed.mark)
    ∀ {flag : Bool} (frame : SelfcoreChainLabelFrame root mark levels.length flag),
      (∀ a,(frame.owner a).val=selfcoreFixedPhysicalOuterOwner levels size a) →
      (∀ i : Fin (levels.length+2),frame.entry i=selfcoreFixedPhysicalOuterEntries levels seed.point size i.val) →
      SelfcoreOriginalIndependentFrameGraphCondition vertices frame
        (selfcoreNativeWholeSeedFixedPhysicalGraphMap levels seed size primitive code) := by
  exact selfcore_WHOLE_generated_ANY_fixed_physical_frame_GENUINE_membership levels
    (selfcoreNativeSeedRetag seed (levels.length+1) code.fst) code.snd.fst size primitive code.snd.snd flat valid fat core
end ReducibleFlow.Formal

-- FR367: independent returned-seed population and entire whole-payload graph injectivity.
namespace ReducibleFlow.Formal
open Classical
attribute [local irreducible] finListing selectionSize
section
variable (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
  (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
  (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
  (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
    {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
      (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))

theorem selfcore_WHOLE_fixed_physical_terminal_stock_ENTIRE_region
    (v : (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix).carrier) :
    (selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix).region (levels.length+1) v ↔
      ∃ a : state.carrier,(selfcoreWHOLEChainFixedOuterPhysicalLabels levels state code size).forward v=
        Sum.inr (selfcoreFixedPhysicalSeedEmbedding levels a) := by
  let labels := selfcoreWHOLEChainFixedOuterPhysicalLabels levels state code size
  have region := selfcore_whole_canonical_terminal_region_decode_iff levels state code size primitive matrix v
  change (selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix).region (levels.length+1) v ↔ _ at region
  have coordinate : ∀ a : state.carrier,labels.forward (Sum.inr (selfcoreWholeChainOriginalEmbedding levels state code a))=
      Sum.inr (selfcoreFixedPhysicalSeedEmbedding levels a) :=
    fun a => congrArg Sum.inr (selfcore_WHOLE_fixed_physical_labels_ALL_original_seed_coordinates_exact levels state code a)
  constructor
  · intro hit
    obtain ⟨a,decoded⟩ := region.mp hit
    have physical := (selfcore_whole_canonical_terminal_outer_decode_exact levels state code size primitive matrix v a).mp decoded
    exact ⟨a,(congrArg labels.forward physical).trans (coordinate a)⟩
  · rintro ⟨a,hit⟩
    have physical : v=Sum.inr (selfcoreWholeChainOriginalEmbedding levels state code a) :=
      label_iso_injective labels (hit.trans (coordinate a).symm)
    exact region.mpr ⟨a,(selfcore_whole_canonical_terminal_outer_decode_exact levels state code size primitive matrix v a).mpr physical⟩

theorem selfcore_WHOLE_fixed_physical_ALL_seed_return_rows_from_external_shots
    (a : state.carrier) :
    state.returned.graph.val (some a) none ↔
      ∃ w : SelfcoreFixedPhysicalOuterCarrier levels state.carrier size,
        (∀ b : state.carrier,w≠Sum.inr (selfcoreFixedPhysicalSeedEmbedding levels b)) ∧
        (selfcoreLiteralWHOLEFixedPhysicalOuterGraph levels state code size primitive matrix).val
          (Sum.inr (selfcoreFixedPhysicalSeedEmbedding levels a)) w := by
  let iso := selfcoreLiteralWHOLEFixedPhysicalOuterGraphIso levels state code size primitive matrix
  let labels := selfcoreWHOLEChainFixedOuterPhysicalLabels levels state code size
  have coordinate : iso.forward (Sum.inr (selfcoreWholeChainOriginalEmbedding levels state code a))=
      Sum.inr (selfcoreFixedPhysicalSeedEmbedding levels a) :=
    congrArg Sum.inr (selfcore_WHOLE_fixed_physical_labels_ALL_original_seed_coordinates_exact levels state code a)
  have outside := selfcore_WHOLE_final_A_ALL_original_canonical_terminal_outside_shots_exact levels state code size primitive matrix a
  constructor
  · intro shot
    obtain ⟨v,exterior,edge⟩ := outside.mpr shot
    refine ⟨iso.forward v,?_,?_⟩
    · intro b same
      exact exterior ((selfcore_WHOLE_fixed_physical_terminal_stock_ENTIRE_region levels state code size primitive matrix v).mpr ⟨b,same⟩)
    · have result := (iso.edge_iff _ v).mp edge
      rw [coordinate] at result
      exact result
  · rintro ⟨w,exterior,edge⟩
    apply outside.mp
    refine ⟨iso.backward w,?_,?_⟩
    · intro inside
      obtain ⟨b,same⟩ := (selfcore_WHOLE_fixed_physical_terminal_stock_ENTIRE_region levels state code size primitive matrix (iso.backward w)).mp inside
      change iso.forward (iso.backward w)=_ at same
      exact exterior b ((iso.right_inverse w).symm.trans same)
    · apply (iso.edge_iff _ _).mpr
      rw [coordinate,iso.right_inverse]
      exact edge
end

theorem selfcore_native_WHOLE_seed_graph_map_ALL_seed_return_row_cells
    {parts : Nat} (levels : List SelfcoreLiteralMLevel) (seed : SelfcoreNativeChainState parts) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
    (code : SelfcoreLiteralNativeSeedWholeMatrixCode levels seed
      (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
    (a : seed.carrier) :
    seed.returned.graph.val (some a) none ↔
      ∃ w : SelfcoreFixedPhysicalOuterCarrier levels seed.carrier size,
        (∀ b : seed.carrier,w≠Sum.inr (selfcoreFixedPhysicalSeedEmbedding levels b)) ∧
        (selfcoreNativeWholeSeedFixedPhysicalGraphMap levels seed size primitive code).val
          (Sum.inr (selfcoreFixedPhysicalSeedEmbedding levels a)) w := by
  exact selfcore_WHOLE_fixed_physical_ALL_seed_return_rows_from_external_shots levels
    (selfcoreNativeSeedRetag seed (levels.length+1) code.fst) code.snd.fst size primitive code.snd.snd a
def selfcoreIndependentReturnedSeed {C : Type} (vertices : FiniteListing C) (point mark : C)
    (returned : SelfcoreTowerReturnGraph C point) : SelfcoreNativeChainState 1 :=
  ⟨C,vertices,point,mark,returned,fun _ => ⟨0,by omega⟩⟩

theorem selfcore_WHOLE_independent_returned_seeds_ENTIRE_relation_recovered
    {C : Type} (vertices : FiniteListing C) (point mark : C)
    (levels : List SelfcoreLiteralMLevel) (size : Nat)
    (first second : SelfcoreTowerReturnGraph C point)
    (firstPrimitive secondPrimitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (firstCode : SelfcoreLiteralNativeSeedWholeMatrixCode levels (selfcoreIndependentReturnedSeed vertices point mark first)
      (selectionSize (finListing (size+2)).elements (fun q => firstPrimitive.val.val ⟨1,by omega⟩ q)))
    (secondCode : SelfcoreLiteralNativeSeedWholeMatrixCode levels (selfcoreIndependentReturnedSeed vertices point mark second)
      (selectionSize (finListing (size+2)).elements (fun q => secondPrimitive.val.val ⟨1,by omega⟩ q)))
    (same : (selfcoreNativeWholeSeedFixedPhysicalGraphMap levels (selfcoreIndependentReturnedSeed vertices point mark first) size firstPrimitive firstCode).val=
      (selfcoreNativeWholeSeedFixedPhysicalGraphMap levels (selfcoreIndependentReturnedSeed vertices point mark second) size secondPrimitive secondCode).val) :
    first.graph.val=second.graph.val := by
  funext a b
  apply propext
  cases a with
  | none => cases b with
    | none => exact ⟨fun hit => False.elim (first.graph.property.2.1 none hit),fun hit => False.elim (second.graph.property.2.1 none hit)⟩
    | some b => exact (first.returnRow b).trans (second.returnRow b).symm
  | some a => cases b with
    | none =>
      have firstRow := selfcore_native_WHOLE_seed_graph_map_ALL_seed_return_row_cells levels (selfcoreIndependentReturnedSeed vertices point mark first) size firstPrimitive firstCode a
      have secondRow := selfcore_native_WHOLE_seed_graph_map_ALL_seed_return_row_cells levels (selfcoreIndependentReturnedSeed vertices point mark second) size secondPrimitive secondCode a
      apply firstRow.trans
      apply Iff.trans ?_ secondRow.symm
      constructor
      · rintro ⟨w,outside,edge⟩
        exact ⟨w,outside,(Iff.of_eq (congrFun (congrFun same _) w)).mp edge⟩
      · rintro ⟨w,outside,edge⟩
        exact ⟨w,outside,(Iff.of_eq (congrFun (congrFun same _) w)).mpr edge⟩
    | some b =>
      have firstEdge := selfcore_native_WHOLE_seed_fixed_physical_graph_ALL_original_edges_recovered levels (selfcoreIndependentReturnedSeed vertices point mark first) size firstPrimitive firstCode a b
      have secondEdge := selfcore_native_WHOLE_seed_fixed_physical_graph_ALL_original_edges_recovered levels (selfcoreIndependentReturnedSeed vertices point mark second) size secondPrimitive secondCode a b
      exact firstEdge.symm.trans ((Iff.of_eq (congrFun (congrFun same _) _)).trans secondEdge)

theorem selfcore_tower_return_graph_ENTIRE_relation_ext {C : Type} {point : C}
    (first second : SelfcoreTowerReturnGraph C point) (same : first.graph.val=second.graph.val) : first=second := by
  cases first with
  | mk fg fs fr =>
    cases second with
    | mk sg ss sr =>
      have graphs : fg=sg := Subtype.ext same
      cases graphs
      rfl

noncomputable def SelfcoreIndependentReturnedWholePayload {C : Type} (vertices : FiniteListing C) (point mark : C)
    (levels : List SelfcoreLiteralMLevel) (size : Nat) :=
  (returned : SelfcoreTowerReturnGraph C point) ×
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩) ×
      SelfcoreLiteralNativeSeedWholeMatrixCode levels (selfcoreIndependentReturnedSeed vertices point mark returned)
        (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q))

noncomputable def selfcoreIndependentReturnedWholeGraphMap {C : Type} (vertices : FiniteListing C) (point mark : C)
    (levels : List SelfcoreLiteralMLevel) (size : Nat)
    (payload : SelfcoreIndependentReturnedWholePayload vertices point mark levels size) :
    StrongRootedGraph (SelfcoreFixedPhysicalOuterCarrier levels C size) (selfcoreFixedPhysicalOuterRoot levels C size) :=
  selfcoreNativeWholeSeedFixedPhysicalGraphMap levels
    (selfcoreIndependentReturnedSeed vertices point mark payload.fst) size payload.snd.fst payload.snd.snd

theorem selfcore_WHOLE_independent_seed_primitive_tags_M_matrix_graph_map_injective
    {C : Type} (vertices : FiniteListing C) (point mark : C)
    (levels : List SelfcoreLiteralMLevel) (size : Nat) :
    Function.Injective (selfcoreIndependentReturnedWholeGraphMap vertices point mark levels size) := by
  rintro ⟨first,firstPayload⟩ ⟨second,secondPayload⟩ same
  have relationEq := selfcore_WHOLE_independent_returned_seeds_ENTIRE_relation_recovered vertices point mark levels size first second
    firstPayload.fst secondPayload.fst firstPayload.snd secondPayload.snd (congrArg Subtype.val same)
  have seedEq := selfcore_tower_return_graph_ENTIRE_relation_ext first second relationEq
  cases seedEq
  have payloadEq := selfcore_literal_SOURCE_WHOLE_seed_fixed_physical_graph_map_ENTIRE_payload_injective levels
    (selfcoreIndependentReturnedSeed vertices point mark first) size firstPayload secondPayload (congrArg Subtype.val same)
  exact congrArg (fun payload => Sigma.mk first payload) payloadEq
end ReducibleFlow.Formal

-- FR368: independent flat/valid seed stock embeds in the genuine graph population.

namespace ReducibleFlow.Formal
open Classical
theorem selfcore_independent_returned_body_flat_ENTIRE_graph_flat {C : Type} (point : C) (returned : SelfcoreTowerReturnGraph C point)
    (flat : Acyclic (deleteVertex (fun a b => returned.graph.val (some a) (some b)) point)) :
    Acyclic (deleteVertex returned.graph.val (some point)) := by
  have deleted : deleteVertex returned.graph.val (some point)=
      freshSinkRelation (deleteVertex (fun a b => returned.graph.val (some a) (some b)) point)
        (fun a => a≠point ∧ returned.graph.val (some a) none) := by
    funext a b
    cases a with
    | none => cases b with
      | none => exact propext ⟨fun edge => returned.graph.property.2.1 none edge.2.2,False.elim⟩
      | some b =>
        apply propext
        constructor
        · intro edge
          exact False.elim (edge.2.1 (congrArg some ((returned.returnRow b).mp edge.2.2)))
        · exact False.elim
    | some a => cases b <;> simp [deleteVertex,freshSinkRelation,Option.some.injEq]
  rw [deleted]
  exact fresh_sink_acyclic flat _


theorem selfcore_independent_flat_returned_seed_ORIGINAL_core
    {C : Type} (vertices : FiniteListing C) (point mark : C)
    (returned : SelfcoreTowerReturnGraph C point)
    (flat : Acyclic (deleteVertex (fun a b => returned.graph.val (some a) (some b)) point)) :
    SelfcoreNativeChainStateCore (selfcoreIndependentReturnedSeed vertices point mark returned) := by
  exact selfcore_native_flat_graph_original_core_shape (optionListing vertices) (some point) returned.graph
    (selfcore_independent_returned_body_flat_ENTIRE_graph_flat point returned flat)
    (fun a => match a with | none => False | some a => a=mark ∧ a≠point)

noncomputable def SelfcoreIndependentFlatValidWholePayload {C : Type}
    (vertices : FiniteListing C) (point mark : C) (levels : List SelfcoreLiteralMLevel) (size : Nat) :=
  {payload : SelfcoreIndependentReturnedWholePayload vertices point mark levels size //
    Acyclic (deleteVertex (fun a b => payload.fst.graph.val (some a) (some b)) point) ∧
      T1T2Collapse payload.fst.graph.val (some mark)}

noncomputable def selfcoreIndependentFlatValidWholeGenuineGraphMap {C : Type}
    (vertices : FiniteListing C) (point mark : C) (levels : List SelfcoreLiteralMLevel) (size : Nat)
    (fat : ∃ a : C,a≠mark) {flag : Bool}
    (frame : SelfcoreChainLabelFrame (selfcoreFixedPhysicalOuterRoot levels C size)
      (Sum.inr (selfcoreFixedPhysicalSeedEmbedding levels mark)) levels.length flag)
    (owners : ∀ a,(frame.owner a).val=selfcoreFixedPhysicalOuterOwner levels size a)
    (entries : ∀ i : Fin (levels.length+2),frame.entry i=selfcoreFixedPhysicalOuterEntries levels point size i.val)
    (payload : SelfcoreIndependentFlatValidWholePayload vertices point mark levels size) :
    SelfcoreOriginalIndependentFrameGraphs (selfcoreFixedPhysicalOuterListing levels vertices size) frame :=
  ⟨selfcoreIndependentReturnedWholeGraphMap vertices point mark levels size payload.val,
    selfcore_WHOLE_native_seed_graph_map_ANY_physical_frame_GENUINE_domain levels
      (selfcoreIndependentReturnedSeed vertices point mark payload.val.fst) size
      payload.val.snd.fst payload.val.snd.snd payload.property.1 payload.property.2 fat
      (selfcore_independent_flat_returned_seed_ORIGINAL_core vertices point mark payload.val.fst payload.property.1)
      frame owners entries⟩

theorem selfcore_independent_flat_valid_whole_GENUINE_graph_map_injective {C : Type}
    (vertices : FiniteListing C) (point mark : C) (levels : List SelfcoreLiteralMLevel) (size : Nat)
    (fat : ∃ a : C,a≠mark) {flag : Bool}
    (frame : SelfcoreChainLabelFrame (selfcoreFixedPhysicalOuterRoot levels C size)
      (Sum.inr (selfcoreFixedPhysicalSeedEmbedding levels mark)) levels.length flag)
    (owners : ∀ a,(frame.owner a).val=selfcoreFixedPhysicalOuterOwner levels size a)
    (entries : ∀ i : Fin (levels.length+2),frame.entry i=selfcoreFixedPhysicalOuterEntries levels point size i.val) :
    Function.Injective (selfcoreIndependentFlatValidWholeGenuineGraphMap vertices point mark levels size fat frame owners entries) := by
  intro first second same
  apply Subtype.ext
  exact selfcore_WHOLE_independent_seed_primitive_tags_M_matrix_graph_map_injective vertices point mark levels size
    (congrArg Subtype.val same)

-- The initial assignment is the actual payload's independent return-source tag.
theorem selfcore_independent_flat_valid_whole_exact_Is_seed_stock {C : Type}
    (vertices : FiniteListing C) (point mark : C) (different : mark≠point)
    (levels : List SelfcoreLiteralMLevel) (size : Nat)
    (payload : SelfcoreIndependentFlatValidWholePayload vertices point mark levels size) :
    ∃ seed : SelfcoreLiteralIsSeedData point mark (levels.length+1),
      (selfcoreLiteralIsSeedActualReturnLabels vertices point mark different (levels.length+1)).forward seed =
        ⟨⟨payload.val.fst,payload.property⟩,payload.val.snd.snd.fst⟩ := by
  let original : SelfcoreOriginalIsTaggedReturn point mark (levels.length+1) :=
    ⟨⟨payload.val.fst,payload.property⟩,payload.val.snd.snd.fst⟩
  let labels := selfcoreLiteralIsSeedActualReturnLabels vertices point mark different (levels.length+1)
  exact ⟨labels.backward original,labels.right_inverse original⟩

theorem selfcore_independent_flat_valid_whole_exact_FS_seed_stock {C : Type}
    (vertices : FiniteListing C) (point : C)
    (levels : List SelfcoreLiteralMLevel) (size : Nat)
    (payload : SelfcoreIndependentFlatValidWholePayload vertices point point levels size) :
    ∃ seed : SelfcoreLiteralFSSeedData point (levels.length+1),
      (selfcoreLiteralFSSeedActualReturnLabels vertices point (levels.length+1)).forward seed =
        ⟨⟨payload.val.fst,payload.property.1⟩,payload.val.snd.snd.fst⟩ := by
  let original : SelfcoreOriginalFlatTaggedReturn point (levels.length+1) :=
    ⟨⟨payload.val.fst,payload.property.1⟩,payload.val.snd.snd.fst⟩
  let labels := selfcoreLiteralFSSeedActualReturnLabels vertices point (levels.length+1)
  exact ⟨labels.backward original,labels.right_inverse original⟩
end ReducibleFlow.Formal

-- FR369: independent flat/valid tagged stock relabeling and whole native M transport.
namespace ReducibleFlow.Formal
open Classical

def selfcoreIndependentOptionStockLabels {C D : Type} (labels : LabelIso C D) : LabelIso (Option C) (Option D) where
  forward := Option.map labels.forward
  backward := Option.map labels.backward
  left_inverse := by intro a; cases a <;> simp only [Option.map_none,Option.map_some,labels.left_inverse]
  right_inverse := by intro a; cases a <;> simp only [Option.map_none,Option.map_some,labels.right_inverse]

noncomputable def selfcoreIndependentReturnedStockRelabel {C D : Type}
    (target : FiniteListing D) (labels : LabelIso C D) (point : C) (newPoint : D)
    (root : labels.forward point=newPoint) (returned : SelfcoreTowerReturnGraph C point) :
    SelfcoreTowerReturnGraph D newPoint := by
  let lifted := selfcoreIndependentOptionStockLabels labels
  let E := transportedRelation lifted returned.graph.val
  let iso := transportedRelationIso lifted returned.graph.val
  have strong := graph_iso_strong iso returned.graph.property.1
  have valid := iso_hu iso (collapse_hu returned.graph.property.2.2)
  change HUreducible E (some (labels.forward point)) at valid
  rw [root] at valid
  refine ⟨⟨E,strong,?_,?_⟩,?_,?_⟩
  · intro a; exact returned.graph.property.2.1 (lifted.backward a)
  · exact (finite_collapse_iff_hu (optionListing target).elements (optionListing target).complete (strong (some newPoint))).mpr valid
  · intro a b
    have path := returned.bodyStrong (labels.backward a) (labels.backward b)
    have moved : Reach (fun a b => E (some a) (some b)) (labels.forward (labels.backward a)) (labels.forward (labels.backward b)) := reach_map labels.forward (fun x y edge => by
      change returned.graph.val (some (labels.backward (labels.forward x))) (some (labels.backward (labels.forward y)))
      simpa only [labels.left_inverse] using edge) path
    simpa only [labels.right_inverse] using moved
  · intro a
    change returned.graph.val none (some (labels.backward a)) ↔ a=newPoint
    rw [returned.returnRow]
    constructor
    · intro same
      exact (labels.right_inverse a).symm.trans ((congrArg labels.forward same).trans root)
    · intro same
      exact (congrArg labels.backward same).trans ((congrArg labels.backward root).symm.trans (labels.left_inverse point))

noncomputable def selfcoreIndependentReturnedStockGraphIso {C D : Type}
    (target : FiniteListing D) (labels : LabelIso C D) (point : C) (newPoint : D)
    (root : labels.forward point=newPoint) (returned : SelfcoreTowerReturnGraph C point) :
    GraphIso returned.graph.val (selfcoreIndependentReturnedStockRelabel target labels point newPoint root returned).graph.val :=
  transportedRelationIso (selfcoreIndependentOptionStockLabels labels) returned.graph.val

theorem selfcore_independent_returned_stock_ALL_flat_valid_preserved {C D : Type}
    (target : FiniteListing D) (labels : LabelIso C D) (point mark : C) (newPoint newMark : D)
    (root : labels.forward point=newPoint) (marked : labels.forward mark=newMark)
    (returned : SelfcoreTowerReturnGraph C point)
    (flat : Acyclic (deleteVertex (fun a b => returned.graph.val (some a) (some b)) point))
    (valid : T1T2Collapse returned.graph.val (some mark)) :
    let moved := selfcoreIndependentReturnedStockRelabel target labels point newPoint root returned
    Acyclic (deleteVertex (fun a b => moved.graph.val (some a) (some b)) newPoint) ∧
      T1T2Collapse moved.graph.val (some newMark) := by
  intro moved
  let bodyIso := transportedRelationIso labels (fun a b => returned.graph.val (some a) (some b))
  have flatMoved := graph_iso_acyclic (bodyIso.deleted point) flat
  change Acyclic (deleteVertex (fun a b => moved.graph.val (some a) (some b)) (labels.forward point)) at flatMoved
  rw [root] at flatMoved
  have markedMoved := iso_hu (selfcoreIndependentReturnedStockGraphIso target labels point newPoint root returned) (collapse_hu valid)
  change HUreducible moved.graph.val (some (labels.forward mark)) at markedMoved
  rw [marked] at markedMoved
  exact ⟨flatMoved,(finite_collapse_iff_hu (optionListing target).elements (optionListing target).complete
    (moved.graph.property.1 (some newMark))).mpr markedMoved⟩

noncomputable def selfcoreIndependentTaggedStockRelabel {C D : Type}
    (target : FiniteListing D) (labels : LabelIso C D) (point mark : C) (newPoint newMark : D)
    (root : labels.forward point=newPoint) (marked : labels.forward mark=newMark) (parts : Nat)
    (original : SelfcoreOriginalIsTaggedReturn point mark parts) :
    SelfcoreOriginalIsTaggedReturn newPoint newMark parts := by
  refine ⟨⟨selfcoreIndependentReturnedStockRelabel target labels point newPoint root original.fst.val,
    selfcore_independent_returned_stock_ALL_flat_valid_preserved target labels point mark newPoint newMark root marked original.fst.val original.fst.property.1 original.fst.property.2⟩,?_⟩
  intro a
  exact original.snd ⟨labels.backward a.val,a.property⟩

theorem selfcore_independent_tagged_stock_ENTIRE_ext {C : Type} {point mark : C} {parts : Nat}
    (first second : SelfcoreOriginalIsTaggedReturn point mark parts)
    (graphs : first.fst.val=second.fst.val)
    (tags : ∀ a b,a.val=b.val → first.snd a=second.snd b) : first=second := by
  rcases first with ⟨⟨fg,ff,fv⟩,ft⟩
  rcases second with ⟨⟨sg,sf,sv⟩,st⟩
  cases graphs
  have same : ft=st := funext (fun a => tags a a rfl)
  cases same
  rfl

noncomputable def selfcoreIndependentTaggedStockLabels {C D : Type}
    (source : FiniteListing C) (target : FiniteListing D) (labels : LabelIso C D)
    (point mark : C) (newPoint newMark : D)
    (root : labels.forward point=newPoint) (marked : labels.forward mark=newMark) (parts : Nat) :
    LabelIso (SelfcoreOriginalIsTaggedReturn point mark parts) (SelfcoreOriginalIsTaggedReturn newPoint newMark parts) where
  forward := selfcoreIndependentTaggedStockRelabel target labels point mark newPoint newMark root marked parts
  backward := selfcoreIndependentTaggedStockRelabel source labels.symm newPoint newMark point mark
    ((congrArg labels.backward root).symm.trans (labels.left_inverse point))
    ((congrArg labels.backward marked).symm.trans (labels.left_inverse mark)) parts
  left_inverse := by
    rintro ⟨⟨returned,flat,valid⟩,tags⟩
    apply selfcore_independent_tagged_stock_ENTIRE_ext
    · apply selfcore_tower_return_graph_ENTIRE_relation_ext
      exact transported_relation_roundtrip (selfcoreIndependentOptionStockLabels labels) returned.graph.val
    · intro a b same
      apply congrArg tags
      exact Subtype.ext ((labels.left_inverse a.val).trans same)
  right_inverse := by
    rintro ⟨⟨returned,flat,valid⟩,tags⟩
    apply selfcore_independent_tagged_stock_ENTIRE_ext
    · apply selfcore_tower_return_graph_ENTIRE_relation_ext
      exact transported_relation_roundtrip (selfcoreIndependentOptionStockLabels labels.symm) returned.graph.val
    · intro a b same
      apply congrArg tags
      exact Subtype.ext ((labels.right_inverse a.val).trans same)

noncomputable def selfcoreIndependentTaggedStockNativeState {C : Type}
    (vertices : FiniteListing C) (point mark : C) (parts : Nat)
    (stock : SelfcoreOriginalIsTaggedReturn point mark parts) : SelfcoreNativeChainState parts :=
  ⟨C,vertices,point,mark,stock.fst.val,stock.snd⟩

noncomputable def selfcoreIndependentTaggedStockNativeIso {C D : Type}
    (source : FiniteListing C) (target : FiniteListing D) (labels : LabelIso C D)
    (point mark : C) (newPoint newMark : D)
    (root : labels.forward point=newPoint) (marked : labels.forward mark=newMark) (parts : Nat)
    (stock : SelfcoreOriginalIsTaggedReturn point mark parts) :
    SelfcoreNativeChainStateIso
      (selfcoreIndependentTaggedStockNativeState source point mark parts stock)
      (selfcoreIndependentTaggedStockNativeState target newPoint newMark parts
        ((selfcoreIndependentTaggedStockLabels source target labels point mark newPoint newMark root marked parts).forward stock)) := by
  let graph := selfcoreIndependentReturnedStockGraphIso target labels point newPoint root stock.fst.val
  refine ⟨graph,rfl,congrArg some root,congrArg some marked,?_⟩
  intro a
  have physical := selfcore_return_iso_shooter_ALL_forward_physical_coordinates graph rfl a
  have atLabel : ((selfcoreReturnIsoShooterLabels graph rfl).forward a).val=labels.forward a.val :=
    (Option.some.inj physical).symm
  change stock.snd ⟨labels.backward ((selfcoreReturnIsoShooterLabels graph rfl).forward a).val,_⟩=stock.snd a
  apply congrArg stock.snd
  exact Subtype.ext ((congrArg labels.backward atLabel).trans (labels.left_inverse a.val))

theorem selfcore_independent_tagged_stock_WHOLE_native_M_code_transport {C D : Type}
    (source : FiniteListing C) (target : FiniteListing D) (labels : LabelIso C D)
    (point mark : C) (newPoint newMark : D)
    (root : labels.forward point=newPoint) (marked : labels.forward mark=newMark)
    (levels : List SelfcoreLiteralMLevel)
    (stock : SelfcoreOriginalIsTaggedReturn point mark (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels
      (selfcoreIndependentTaggedStockNativeState source point mark (levels.length+1) stock)) :
    let first := selfcoreIndependentTaggedStockNativeState source point mark (levels.length+1) stock
    let movedStock := (selfcoreIndependentTaggedStockLabels source target labels point mark newPoint newMark root marked (levels.length+1)).forward stock
    let second := selfcoreIndependentTaggedStockNativeState target newPoint newMark (levels.length+1) movedStock
    ∃ movedCode : SelfcoreLiteralNativeChainCode levels second,
      Nonempty (SelfcoreNativeChainStateIso (selfcoreLiteralNativeChainProduce levels first code)
        (selfcoreLiteralNativeChainProduce levels second movedCode)) := by
  intro first movedStock second
  let iso := selfcoreIndependentTaggedStockNativeIso source target labels point mark newPoint newMark root marked (levels.length+1) stock
  exact ⟨selfcoreNativeChainWholeTransportedCode levels first second iso code,
    ⟨selfcoreNativeChainWholeTransportedStateIso levels first second iso code⟩⟩
end ReducibleFlow.Formal

-- FR370: independent primitive roster population and common physical graph map.
namespace ReducibleFlow.Formal
open Classical

noncomputable def SelfcoreIndependentMPrimitiveRoster : List Nat → Type
  | [] => Unit
  | size::remaining => FlatMarkedWholeIsGraph (Fin (size+3)) ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩ ×
      SelfcoreIndependentMPrimitiveRoster remaining

noncomputable def selfcoreIndependentMPrimitiveRosterListing :
    (sizes : List Nat) → FiniteListing (SelfcoreIndependentMPrimitiveRoster sizes)
  | [] => unitListing
  | size::remaining => productListing
      (flatMarkedWholeIsGraphListing (finListing (size+3)) ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩)
      (selfcoreIndependentMPrimitiveRosterListing remaining)

noncomputable def selfcoreIndependentMPrimitiveRosterAssemble :
    (sizes : List Nat) → SelfcoreIndependentMPrimitiveRoster sizes → List SelfcoreLiteralMLevel
  | [],_ => []
  | size::remaining,graphs => ⟨size,graphs.fst⟩::selfcoreIndependentMPrimitiveRosterAssemble remaining graphs.snd

theorem selfcore_independent_M_primitive_roster_ALL_sizes_exact
    (sizes : List Nat) (graphs : SelfcoreIndependentMPrimitiveRoster sizes) :
    (selfcoreIndependentMPrimitiveRosterAssemble sizes graphs).map SelfcoreLiteralMLevel.size=sizes := by
  induction sizes with
  | nil => rfl
  | cons size remaining ih => exact congrArg (List.cons size) (ih graphs.snd)

noncomputable def selfcoreLiteralMPrimitiveRosterExtract :
    (levels : List SelfcoreLiteralMLevel) → SelfcoreIndependentMPrimitiveRoster (levels.map SelfcoreLiteralMLevel.size)
  | [] => ()
  | level::remaining => ⟨level.graph,selfcoreLiteralMPrimitiveRosterExtract remaining⟩

theorem selfcore_literal_M_primitive_roster_ENTIRE_reassembled
    (levels : List SelfcoreLiteralMLevel) :
    selfcoreIndependentMPrimitiveRosterAssemble (levels.map SelfcoreLiteralMLevel.size)
      (selfcoreLiteralMPrimitiveRosterExtract levels)=levels := by
  induction levels with
  | nil => rfl
  | cons level remaining ih => exact congrArg (List.cons level) ih

noncomputable def selfcoreIndependentMPrimitiveRosterDecode (sizes : List Nat)
    (levels : {levels : List SelfcoreLiteralMLevel // levels.map SelfcoreLiteralMLevel.size=sizes}) :
    SelfcoreIndependentMPrimitiveRoster sizes :=
  levels.property ▸ selfcoreLiteralMPrimitiveRosterExtract levels.val

theorem selfcore_independent_M_primitive_roster_assemble_injective (sizes : List Nat) :
    Function.Injective (selfcoreIndependentMPrimitiveRosterAssemble sizes) := by
  induction sizes with
  | nil => intro first second _; cases first; cases second; rfl
  | cons size remaining ih =>
    rintro ⟨fg,ft⟩ ⟨sg,st⟩ same
    have heads := (List.cons.inj same).1
    have graphs : fg=sg := eq_of_heq (SelfcoreLiteralMLevel.mk.inj heads).2
    have tails := ih (List.cons.inj same).2
    cases graphs
    cases tails
    rfl

theorem selfcore_independent_M_roster_decode_ENTIRE_assemble (sizes : List Nat)
    (levels : {levels : List SelfcoreLiteralMLevel // levels.map SelfcoreLiteralMLevel.size=sizes}) :
    selfcoreIndependentMPrimitiveRosterAssemble sizes (selfcoreIndependentMPrimitiveRosterDecode sizes levels)=levels.val := by
  rcases levels with ⟨levels,same⟩
  cases same
  exact selfcore_literal_M_primitive_roster_ENTIRE_reassembled levels

noncomputable def selfcoreIndependentMPrimitiveRosterLabels (sizes : List Nat) :
    LabelIso (SelfcoreIndependentMPrimitiveRoster sizes)
      {levels : List SelfcoreLiteralMLevel // levels.map SelfcoreLiteralMLevel.size=sizes} where
  forward := fun graphs => ⟨selfcoreIndependentMPrimitiveRosterAssemble sizes graphs,
    selfcore_independent_M_primitive_roster_ALL_sizes_exact sizes graphs⟩
  backward := selfcoreIndependentMPrimitiveRosterDecode sizes
  left_inverse := by
    intro graphs
    apply selfcore_independent_M_primitive_roster_assemble_injective sizes
    exact selfcore_independent_M_roster_decode_ENTIRE_assemble sizes _
  right_inverse := by
    rintro ⟨levels,same⟩
    cases same
    apply Subtype.ext
    exact selfcore_literal_M_primitive_roster_ENTIRE_reassembled levels

noncomputable def SelfcoreIndependentSizePhysicalChainCarrier : List Nat → Type → Type
  | [],C => C
  | size::remaining,C => SelfcoreIndependentSizePhysicalChainCarrier remaining (Sum (Fin (size+1)) C)

noncomputable def selfcoreLiteralRosterIndependentSizeLabels :
    (levels : List SelfcoreLiteralMLevel) → (C : Type) →
      LabelIso (SelfcoreFixedPhysicalChainCarrier levels C)
        (SelfcoreIndependentSizePhysicalChainCarrier (levels.map SelfcoreLiteralMLevel.size) C)
  | [],_ => ⟨id,id,fun _ => rfl,fun _ => rfl⟩
  | level::remaining,C => selfcoreLiteralRosterIndependentSizeLabels remaining (Sum (Fin (level.size+1)) C)

noncomputable def selfcoreIndependentSizeSeedEmbedding :
    (sizes : List Nat) → {C : Type} → C → SelfcoreIndependentSizePhysicalChainCarrier sizes C
  | [],_,a => a
  | _size::remaining,_,a => selfcoreIndependentSizeSeedEmbedding remaining (Sum.inr a)

theorem selfcore_literal_roster_independent_size_ALL_seed_coordinates
    (levels : List SelfcoreLiteralMLevel) {C : Type} (a : C) :
    (selfcoreLiteralRosterIndependentSizeLabels levels C).forward (selfcoreFixedPhysicalSeedEmbedding levels a)=
      selfcoreIndependentSizeSeedEmbedding (levels.map SelfcoreLiteralMLevel.size) a := by
  induction levels generalizing C with
  | nil => rfl
  | cons level remaining ih => exact ih (Sum.inr a)


theorem selfcore_independent_M_primitive_roster_ENTIRE_population_count (sizes : List Nat) :
    (selfcoreIndependentMPrimitiveRosterListing sizes).elements.length =
      (sizes.map (fun size => (flatMarkedWholeIsGraphListing (finListing (size+3))
        ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩).elements.length)).prod := by
  induction sizes with
  | nil => rfl
  | cons size remaining ih =>
    change (productListing _ _).elements.length=_
    simp only [productListing,listProduct_length,List.map_cons,List.prod_cons]
    exact congrArg (Nat.mul _) ih

noncomputable def selfcoreIndependentSizeChainListing :
    (sizes : List Nat) → {C : Type} → FiniteListing C → FiniteListing (SelfcoreIndependentSizePhysicalChainCarrier sizes C)
  | [],_,vertices => vertices
  | size::remaining,_,vertices => selfcoreIndependentSizeChainListing remaining (sumListing (finListing (size+1)) vertices)

noncomputable def SelfcoreIndependentRosterWholePayload {C : Type}
    (vertices : FiniteListing C) (point mark : C) (sizes : List Nat) (size : Nat) :=
  (graphs : SelfcoreIndependentMPrimitiveRoster sizes) ×
    SelfcoreIndependentFlatValidWholePayload vertices point mark
      (selfcoreIndependentMPrimitiveRosterAssemble sizes graphs) size

noncomputable def selfcoreIndependentRosterWholeStockLabels {C : Type} (sizes : List Nat)
    (graphs : SelfcoreIndependentMPrimitiveRoster sizes) (size : Nat) :
    LabelIso (SelfcoreFixedPhysicalOuterCarrier (selfcoreIndependentMPrimitiveRosterAssemble sizes graphs) C size)
      (Sum {q : Fin (size+2) // q≠(⟨1,by omega⟩ : Fin (size+2))} (SelfcoreIndependentSizePhysicalChainCarrier sizes C)) := by
  let levels := selfcoreIndependentMPrimitiveRosterAssemble sizes graphs
  have same : levels.map SelfcoreLiteralMLevel.size=sizes := selfcore_independent_M_primitive_roster_ALL_sizes_exact sizes graphs
  let chainLabels : LabelIso (SelfcoreFixedPhysicalChainCarrier levels C) (SelfcoreIndependentSizePhysicalChainCarrier sizes C) :=
    same ▸ selfcoreLiteralRosterIndependentSizeLabels levels C
  exact selfcoreFixedPhysicalOrdinarySumLabels chainLabels

noncomputable def selfcoreIndependentRosterWholeGraphMap {C : Type}
    (vertices : FiniteListing C) (point mark : C) (sizes : List Nat) (size : Nat)
    (payload : SelfcoreIndependentRosterWholePayload vertices point mark sizes size) :
    StrongRootedGraph (Sum {q : Fin (size+2) // q≠(⟨1,by omega⟩ : Fin (size+2))} (SelfcoreIndependentSizePhysicalChainCarrier sizes C)) (Sum.inl ⟨⟨0,by omega⟩,by intro same; have values := congrArg Fin.val same; change 0=1 at values; omega⟩) := by
  let levels := selfcoreIndependentMPrimitiveRosterAssemble sizes payload.fst
  let labels := selfcoreIndependentRosterWholeStockLabels (C := C) sizes payload.fst size
  let graph := selfcoreIndependentReturnedWholeGraphMap vertices point mark levels size payload.snd.val
  let E := transportedRelation labels graph.val
  let iso := transportedRelationIso labels graph.val
  have strong := graph_iso_strong iso graph.property.1
  have valid := iso_hu iso (collapse_hu graph.property.2.2)
  change HUreducible E (Sum.inl ⟨⟨0,by omega⟩,by intro same; have values := congrArg Fin.val same; change 0=1 at values; omega⟩) at valid
  let listing := sumListing (subtypeListing (finListing (size+2)) (fun q => q≠(⟨1,by omega⟩ : Fin (size+2)))) (selfcoreIndependentSizeChainListing sizes vertices)
  refine ⟨E,strong,?_,?_⟩
  · intro a; exact graph.property.2.1 (labels.backward a)
  · exact (finite_collapse_iff_hu listing.elements listing.complete (strong (Sum.inl ⟨⟨0,by omega⟩,by intro same; have values := congrArg Fin.val same; change 0=1 at values; omega⟩))).mpr valid


noncomputable def selfcoreIndependentRosterWholeGraphIso {C : Type}
    (vertices : FiniteListing C) (point mark : C) (sizes : List Nat) (size : Nat)
    (payload : SelfcoreIndependentRosterWholePayload vertices point mark sizes size) :
    GraphIso (selfcoreIndependentReturnedWholeGraphMap vertices point mark
      (selfcoreIndependentMPrimitiveRosterAssemble sizes payload.fst) size payload.snd.val).val
      (selfcoreIndependentRosterWholeGraphMap vertices point mark sizes size payload).val :=
  transportedRelationIso (selfcoreIndependentRosterWholeStockLabels (C := C) sizes payload.fst size) _

theorem selfcore_literal_roster_size_cast_ALL_seed_coordinates
    (levels : List SelfcoreLiteralMLevel) (sizes : List Nat)
    (same : levels.map SelfcoreLiteralMLevel.size=sizes) {C : Type} (a : C) :
    ((same ▸ selfcoreLiteralRosterIndependentSizeLabels levels C) :
      LabelIso (SelfcoreFixedPhysicalChainCarrier levels C) (SelfcoreIndependentSizePhysicalChainCarrier sizes C)).forward
      (selfcoreFixedPhysicalSeedEmbedding levels a)=selfcoreIndependentSizeSeedEmbedding sizes a := by
  cases same
  exact selfcore_literal_roster_independent_size_ALL_seed_coordinates levels a

theorem selfcore_independent_roster_WHOLE_graph_ALL_terminal_seed_coordinates {C : Type}
    (vertices : FiniteListing C) (point mark : C) (sizes : List Nat) (size : Nat)
    (payload : SelfcoreIndependentRosterWholePayload vertices point mark sizes size) (a : C) :
    (selfcoreIndependentRosterWholeGraphIso vertices point mark sizes size payload).forward
      (Sum.inr (selfcoreFixedPhysicalSeedEmbedding (selfcoreIndependentMPrimitiveRosterAssemble sizes payload.fst) a)) =
      Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes a) := by
  exact congrArg Sum.inr (selfcore_literal_roster_size_cast_ALL_seed_coordinates _ sizes
    (selfcore_independent_M_primitive_roster_ALL_sizes_exact sizes payload.fst) a)

end ReducibleFlow.Formal

-- FR371: genuine graph membership on the independent common-size carrier.
namespace ReducibleFlow.Formal
open Classical
theorem selfcore_original_independent_frame_graph_condition_ANY_carrier_iso_transport
    {V W : Type} (vertices : FiniteListing V) (others : FiniteListing W)
    {h m : V} {j n : W} {depth : Nat} {flag : Bool}
    (first : SelfcoreChainLabelFrame h m depth flag) (second : SelfcoreChainLabelFrame j n depth flag)
    (graph : StrongRootedGraph V h) (newGraph : StrongRootedGraph W j)
    (iso : GraphIso graph.val newGraph.val)
    (roots : iso.forward h=j) (marked : iso.forward m=n)
    (ownerPins : ∀ a,second.owner (iso.forward a)=first.owner a)
    (entries : ∀ i,iso.forward (first.entry i)=second.entry i)
    (condition : SelfcoreOriginalIndependentFrameGraphCondition vertices first graph) :
    SelfcoreOriginalIndependentFrameGraphCondition others second newGraph := by
  let old := selfcoreOriginalTwoMarkGraphState vertices h m graph
  let new := selfcoreOriginalTwoMarkGraphState others j n newGraph
  have rootIso : iso.forward old.header=new.header := roots
  have markIso : iso.forward m=n := marked
  have marks : ∀ a,old.marks a ↔ new.marks (iso.forward a) := by
    intro a
    change (a=h ∨ a=m) ↔ (iso.forward a=j ∨ iso.forward a=n)
    constructor
    · rintro (atRoot | atMark)
      · exact Or.inl ((congrArg iso.forward atRoot).trans roots)
      · exact Or.inr ((congrArg iso.forward atMark).trans marked)
    · rintro (atRoot | atMark)
      · exact Or.inl (iso_injective iso (atRoot.trans roots.symm))
      · exact Or.inr (iso_injective iso (atMark.trans marked.symm))
  obtain ⟨valid,shape,physical,least,owners,oldEntries⟩ := condition
  let moved := selfcoreOriginalAncestorFrameGraphIsoTransport old new iso rootIso physical
  have movedLeast : OriginalLeastFatMarkNode new n (moved.region (depth+1)) (moved.header (depth+1)) := by
    have result := selfcore_original_least_fat_node_graph_iso_transport old new iso rootIso m _ _ least
    change OriginalLeastFatMarkNode new (iso.forward m) (moved.region (depth+1)) (moved.header (depth+1)) at result
    simpa only [markIso] using result
  refine ⟨?_,marked_core_selfcore_shape_relabel old new iso rootIso marks shape,moved,movedLeast,?_,?_⟩
  · have movedValid := (marked_state_root_validity_relabel old new iso m).mp valid
    change T1T2Collapse newGraph.val (iso.forward m) at movedValid
    rw [markIso] at movedValid
    exact movedValid
  · intro a
    have oldOwner := (tower_physical_stratum_owner_iff old physical (iso.backward a)
      (towerPhysicalStratumOwner old physical (iso.backward a))).mp rfl
    have newOwner : TowerPhysicalStratum new moved
        (towerPhysicalStratumOwner old physical (iso.backward a)) a := oldOwner
    have chosen := (tower_physical_stratum_owner_iff new moved a _).mpr newOwner
    have pin := ownerPins (iso.backward a)
    exact chosen.trans ((owners (iso.backward a)).trans
      (pin.symm.trans (congrArg second.owner (iso.right_inverse a))))
  · intro i
    change iso.forward (physical.header i.val)=second.entry i
    exact (congrArg iso.forward (oldEntries i)).trans (entries i)


noncomputable def selfcoreIndependentFramePullback {V W : Type}
    (labels : LabelIso V W) {h m : V} {j n : W} {depth : Nat} {flag : Bool}
    (roots : labels.forward h=j) (marked : labels.forward m=n)
    (frame : SelfcoreChainLabelFrame j n depth flag) : SelfcoreChainLabelFrame h m depth flag where
  owner := fun a => frame.owner (labels.forward a)
  entry := fun i => labels.backward (frame.entry i)
  root := (congrArg frame.owner roots).trans frame.root
  mark := (congrArg frame.owner marked).trans frame.mark
  entryIn := fun i => (congrArg frame.owner (labels.right_inverse (frame.entry i))).trans (frame.entryIn i)
  rootEntry := (congrArg labels.backward frame.rootEntry).trans
    ((congrArg labels.backward roots).symm.trans (labels.left_inverse h))
  terminal := by
    constructor
    · intro same
      have atMark := (labels.right_inverse _).symm.trans ((congrArg labels.forward same).trans marked)
      exact frame.terminal.mp atMark
    · intro hit
      exact (congrArg labels.backward (frame.terminal.mpr hit)).trans
        ((congrArg labels.backward marked).symm.trans (labels.left_inverse m))
  terminalFat := by
    obtain ⟨a,owned,different⟩ := frame.terminalFat
    refine ⟨labels.backward a,?_,?_⟩
    · exact (congrArg frame.owner (labels.right_inverse a)).trans owned
    · intro same
      exact different ((labels.right_inverse a).symm.trans ((congrArg labels.forward same).trans marked))

def selfcoreIndependentSizeChainOwner : (sizes : List Nat) → {C : Type} →
    (C → Nat) → SelfcoreIndependentSizePhysicalChainCarrier sizes C → Nat
  | [],_,owner,a => owner a
  | size::remaining,_,owner,a => selfcoreIndependentSizeChainOwner remaining
      (fun b : Sum (Fin (size+1)) _ => match b with | .inl _ => 0 | .inr old => owner old+1) a

def selfcoreIndependentSizeChainEntries : (sizes : List Nat) → {C : Type} →
    (Nat → C) → Nat → SelfcoreIndependentSizePhysicalChainCarrier sizes C
  | [],_,entries,i => entries i
  | size::remaining,_,entries,i => selfcoreIndependentSizeChainEntries remaining
      (fun j => if j=0 then Sum.inl (⟨0,by omega⟩ : Fin (size+1)) else Sum.inr (entries (j-1))) i

theorem selfcore_literal_roster_independent_size_ALL_owners
    (levels : List SelfcoreLiteralMLevel) {C : Type} (owner : C → Nat)
    (a : SelfcoreFixedPhysicalChainCarrier levels C) :
    selfcoreIndependentSizeChainOwner (levels.map SelfcoreLiteralMLevel.size) owner
      ((selfcoreLiteralRosterIndependentSizeLabels levels C).forward a)=selfcoreFixedPhysicalChainOwner levels owner a := by
  induction levels generalizing C with
  | nil => rfl
  | cons level remaining ih =>
    let next : Sum (Fin (level.size+1)) C → Nat := Sum.elim (fun _ => 0) (fun a => owner a+1)
    change selfcoreIndependentSizeChainOwner (level.size :: remaining.map SelfcoreLiteralMLevel.size) owner _ = _
    simp only [selfcoreIndependentSizeChainOwner,selfcoreLiteralRosterIndependentSizeLabels,selfcoreFixedPhysicalChainOwner]
    refine Eq.trans ?_ ((ih next a).trans ?_)
    · apply congrArg (fun f => selfcoreIndependentSizeChainOwner (remaining.map SelfcoreLiteralMLevel.size) f
        ((selfcoreLiteralRosterIndependentSizeLabels remaining (Sum (Fin (level.size+1)) C)).forward a))
      funext b; cases b <;> rfl
    · apply congrArg (fun f => selfcoreFixedPhysicalChainOwner remaining f a)
      funext b; cases b <;> rfl

theorem selfcore_literal_roster_independent_size_ALL_entries
    (levels : List SelfcoreLiteralMLevel) {C : Type} (entries : Nat → C) (i : Nat) :
    (selfcoreLiteralRosterIndependentSizeLabels levels C).forward (selfcoreFixedPhysicalChainEntries levels entries i)=
      selfcoreIndependentSizeChainEntries (levels.map SelfcoreLiteralMLevel.size) entries i := by
  induction levels generalizing C with
  | nil => rfl
  | cons level remaining ih =>
    exact ih
      (fun j => if j=0 then Sum.inl (⟨0,by omega⟩ : Fin (level.size+1)) else Sum.inr (entries (j-1)))

theorem selfcore_literal_roster_size_cast_ALL_owners
    (levels : List SelfcoreLiteralMLevel) (sizes : List Nat) (same : levels.map SelfcoreLiteralMLevel.size=sizes)
    {C : Type} (owner : C → Nat) (a : SelfcoreFixedPhysicalChainCarrier levels C) :
    selfcoreIndependentSizeChainOwner sizes owner
      (((same ▸ selfcoreLiteralRosterIndependentSizeLabels levels C) :
        LabelIso (SelfcoreFixedPhysicalChainCarrier levels C) (SelfcoreIndependentSizePhysicalChainCarrier sizes C)).forward a)=
      selfcoreFixedPhysicalChainOwner levels owner a := by
  cases same
  exact selfcore_literal_roster_independent_size_ALL_owners levels owner a

theorem selfcore_literal_roster_size_cast_ALL_entries
    (levels : List SelfcoreLiteralMLevel) (sizes : List Nat) (same : levels.map SelfcoreLiteralMLevel.size=sizes)
    {C : Type} (entries : Nat → C) (i : Nat) :
    (((same ▸ selfcoreLiteralRosterIndependentSizeLabels levels C) :
      LabelIso (SelfcoreFixedPhysicalChainCarrier levels C) (SelfcoreIndependentSizePhysicalChainCarrier sizes C)).forward
      (selfcoreFixedPhysicalChainEntries levels entries i))=selfcoreIndependentSizeChainEntries sizes entries i := by
  cases same
  exact selfcore_literal_roster_independent_size_ALL_entries levels entries i

abbrev SelfcoreIndependentSizeOuterCarrier (sizes : List Nat) (C : Type) (size : Nat) :=
  Sum {q : Fin (size+2) // q≠(⟨1,by omega⟩ : Fin (size+2))} (SelfcoreIndependentSizePhysicalChainCarrier sizes C)

def selfcoreIndependentSizeOuterRoot (sizes : List Nat) (C : Type) (size : Nat) : SelfcoreIndependentSizeOuterCarrier sizes C size :=
  Sum.inl ⟨⟨0,by omega⟩,by intro same; have values := congrArg Fin.val same; change 0=1 at values; omega⟩

def selfcoreIndependentSizeOuterOwner (sizes : List Nat) {C : Type} (size : Nat) : SelfcoreIndependentSizeOuterCarrier sizes C size → Nat
  | .inl _ => 0
  | .inr a => selfcoreIndependentSizeChainOwner sizes (fun _ : C => 0) a+1

noncomputable def selfcoreIndependentSizeOuterEntries (sizes : List Nat) {C : Type} (point : C) (size : Nat) : Nat → SelfcoreIndependentSizeOuterCarrier sizes C size
  | 0 => selfcoreIndependentSizeOuterRoot sizes C size
  | i+1 => Sum.inr (selfcoreIndependentSizeChainEntries sizes (fun _ => point) i)

noncomputable def selfcoreIndependentSizeOuterListing (sizes : List Nat) {C : Type} (vertices : FiniteListing C) (size : Nat) :=
  sumListing (subtypeListing (finListing (size+2)) (fun q => q≠(⟨1,by omega⟩ : Fin (size+2))))
    (selfcoreIndependentSizeChainListing sizes vertices)

theorem selfcore_independent_roster_WHOLE_stock_ALL_owners {C : Type} (sizes : List Nat)
    (graphs : SelfcoreIndependentMPrimitiveRoster sizes) (size : Nat)
    (a : SelfcoreFixedPhysicalOuterCarrier (selfcoreIndependentMPrimitiveRosterAssemble sizes graphs) C size) :
    selfcoreIndependentSizeOuterOwner sizes size ((selfcoreIndependentRosterWholeStockLabels (C := C) sizes graphs size).forward a)=
      selfcoreFixedPhysicalOuterOwner (selfcoreIndependentMPrimitiveRosterAssemble sizes graphs) size a := by
  cases a with
  | inl a => rfl
  | inr a => exact congrArg (fun n => n+1) (selfcore_literal_roster_size_cast_ALL_owners _ sizes
      (selfcore_independent_M_primitive_roster_ALL_sizes_exact sizes graphs) _ a)

theorem selfcore_independent_roster_WHOLE_stock_ALL_entries {C : Type} (sizes : List Nat)
    (graphs : SelfcoreIndependentMPrimitiveRoster sizes) (size : Nat) (point : C) (i : Nat) :
    (selfcoreIndependentRosterWholeStockLabels (C := C) sizes graphs size).forward
      (selfcoreFixedPhysicalOuterEntries (selfcoreIndependentMPrimitiveRosterAssemble sizes graphs) point size i)=
      selfcoreIndependentSizeOuterEntries sizes point size i := by
  cases i with
  | zero => rfl
  | succ i => exact congrArg Sum.inr (selfcore_literal_roster_size_cast_ALL_entries _ sizes
      (selfcore_independent_M_primitive_roster_ALL_sizes_exact sizes graphs) (fun _ => point) i)


theorem selfcore_independent_roster_WHOLE_graph_ANY_common_frame_GENUINE_domain {C : Type}
    (vertices : FiniteListing C) (point mark : C) (sizes : List Nat) (size : Nat)
    (payload : SelfcoreIndependentRosterWholePayload vertices point mark sizes size)
    (fat : ∃ a : C,a≠mark) {depth : Nat}
    (count : depth=(selfcoreIndependentMPrimitiveRosterAssemble sizes payload.fst).length) {flag : Bool}
    (frame : SelfcoreChainLabelFrame (selfcoreIndependentSizeOuterRoot sizes C size)
      (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark)) depth flag)
    (owners : ∀ a,(frame.owner a).val=selfcoreIndependentSizeOuterOwner sizes size a)
    (entries : ∀ i : Fin (depth+2),frame.entry i=selfcoreIndependentSizeOuterEntries sizes point size i.val) :
    SelfcoreOriginalIndependentFrameGraphCondition (selfcoreIndependentSizeOuterListing sizes vertices size) frame
      (selfcoreIndependentRosterWholeGraphMap vertices point mark sizes size payload) := by
  cases count
  let levels := selfcoreIndependentMPrimitiveRosterAssemble sizes payload.fst
  let labels := selfcoreIndependentRosterWholeStockLabels (C := C) sizes payload.fst size
  let oldGraph := selfcoreIndependentReturnedWholeGraphMap vertices point mark levels size payload.snd.val
  let newGraph := selfcoreIndependentRosterWholeGraphMap vertices point mark sizes size payload
  let iso := selfcoreIndependentRosterWholeGraphIso vertices point mark sizes size payload
  have roots : labels.forward (selfcoreFixedPhysicalOuterRoot levels C size)=selfcoreIndependentSizeOuterRoot sizes C size := rfl
  have marked : labels.forward (Sum.inr (selfcoreFixedPhysicalSeedEmbedding levels mark))=
      Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark) :=
    selfcore_independent_roster_WHOLE_graph_ALL_terminal_seed_coordinates vertices point mark sizes size payload mark
  let oldFrame := selfcoreIndependentFramePullback labels roots marked frame
  have oldOwners : ∀ a,(oldFrame.owner a).val=selfcoreFixedPhysicalOuterOwner levels size a := by
    intro a
    exact (owners (labels.forward a)).trans (selfcore_independent_roster_WHOLE_stock_ALL_owners sizes payload.fst size a)
  have oldEntries : ∀ i : Fin (levels.length+2),oldFrame.entry i=selfcoreFixedPhysicalOuterEntries levels point size i.val := by
    intro i
    apply label_iso_injective labels
    exact (labels.right_inverse (frame.entry i)).trans ((entries i).trans
      (selfcore_independent_roster_WHOLE_stock_ALL_entries sizes payload.fst size point i.val).symm)
  have condition := selfcore_WHOLE_native_seed_graph_map_ANY_physical_frame_GENUINE_domain levels
    (selfcoreIndependentReturnedSeed vertices point mark payload.snd.val.fst) size
    payload.snd.val.snd.fst payload.snd.val.snd.snd payload.snd.property.1 payload.snd.property.2 fat
    (selfcore_independent_flat_returned_seed_ORIGINAL_core vertices point mark payload.snd.val.fst payload.snd.property.1)
    oldFrame oldOwners oldEntries
  exact selfcore_original_independent_frame_graph_condition_ANY_carrier_iso_transport
    (selfcoreFixedPhysicalOuterListing levels vertices size) (selfcoreIndependentSizeOuterListing sizes vertices size)
    oldFrame frame oldGraph newGraph iso roots marked (fun _ => rfl)
    (fun i => labels.right_inverse (frame.entry i)) condition

noncomputable def selfcoreIndependentRosterWholeGenuineGraphMap {C : Type}
    (vertices : FiniteListing C) (point mark : C) (sizes : List Nat) (size : Nat)
    (fat : ∃ a : C,a≠mark) {flag : Bool}
    (frame : SelfcoreChainLabelFrame (selfcoreIndependentSizeOuterRoot sizes C size)
      (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark)) sizes.length flag)
    (owners : ∀ a,(frame.owner a).val=selfcoreIndependentSizeOuterOwner sizes size a)
    (entries : ∀ i : Fin (sizes.length+2),frame.entry i=selfcoreIndependentSizeOuterEntries sizes point size i.val)
    (payload : SelfcoreIndependentRosterWholePayload vertices point mark sizes size) :
    SelfcoreOriginalIndependentFrameGraphs (selfcoreIndependentSizeOuterListing sizes vertices size) frame := by
  have count := congrArg List.length (selfcore_independent_M_primitive_roster_ALL_sizes_exact sizes payload.fst)
  rw [List.length_map] at count
  exact ⟨selfcoreIndependentRosterWholeGraphMap vertices point mark sizes size payload,
    selfcore_independent_roster_WHOLE_graph_ANY_common_frame_GENUINE_domain vertices point mark sizes size payload
      fat count.symm frame owners entries⟩
end ReducibleFlow.Formal

-- FR372: whole common graph recovers the entire independent tagged terminal stock.
namespace ReducibleFlow.Formal
open Classical

theorem selfcore_independent_roster_WHOLE_graph_ALL_terminal_body_edges {C : Type}
    (vertices : FiniteListing C) (point mark : C) (sizes : List Nat) (size : Nat)
    (payload : SelfcoreIndependentRosterWholePayload vertices point mark sizes size) (a b : C) :
    (selfcoreIndependentRosterWholeGraphMap vertices point mark sizes size payload).val
      (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes a))
      (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes b)) ↔
    payload.snd.val.fst.graph.val (some a) (some b) := by
  let levels := selfcoreIndependentMPrimitiveRosterAssemble sizes payload.fst
  let iso := selfcoreIndependentRosterWholeGraphIso vertices point mark sizes size payload
  have coordinates : ∀ a : C,iso.forward (Sum.inr (selfcoreFixedPhysicalSeedEmbedding levels a))=
      Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes a) :=
    selfcore_independent_roster_WHOLE_graph_ALL_terminal_seed_coordinates vertices point mark sizes size payload
  have edges := iso.edge_iff (Sum.inr (selfcoreFixedPhysicalSeedEmbedding levels a))
    (Sum.inr (selfcoreFixedPhysicalSeedEmbedding levels b))
  rw [coordinates a,coordinates b] at edges
  exact edges.symm.trans (selfcore_native_WHOLE_seed_fixed_physical_graph_ALL_original_edges_recovered levels
    (selfcoreIndependentReturnedSeed vertices point mark payload.snd.val.fst) size payload.snd.val.snd.fst payload.snd.val.snd.snd a b)

theorem selfcore_independent_roster_WHOLE_graph_ALL_terminal_external_shots {C : Type}
    (vertices : FiniteListing C) (point mark : C) (sizes : List Nat) (size : Nat)
    (payload : SelfcoreIndependentRosterWholePayload vertices point mark sizes size) (a : C) :
    payload.snd.val.fst.graph.val (some a) none ↔
      ∃ w : SelfcoreIndependentSizeOuterCarrier sizes C size,
        (∀ b : C,w≠Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes b)) ∧
        (selfcoreIndependentRosterWholeGraphMap vertices point mark sizes size payload).val
          (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes a)) w := by
  let levels := selfcoreIndependentMPrimitiveRosterAssemble sizes payload.fst
  let iso := selfcoreIndependentRosterWholeGraphIso vertices point mark sizes size payload
  have coordinates : ∀ a : C,iso.forward (Sum.inr (selfcoreFixedPhysicalSeedEmbedding levels a))=
      Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes a) :=
    selfcore_independent_roster_WHOLE_graph_ALL_terminal_seed_coordinates vertices point mark sizes size payload
  have shots := selfcore_native_WHOLE_seed_graph_map_ALL_seed_return_row_cells levels
    (selfcoreIndependentReturnedSeed vertices point mark payload.snd.val.fst) size payload.snd.val.snd.fst payload.snd.val.snd.snd a
  constructor
  · intro hit
    obtain ⟨w,outside,edge⟩ := shots.mp hit
    refine ⟨iso.forward w,?_,?_⟩
    · intro b same
      exact outside b (iso_injective iso (same.trans (coordinates b).symm))
    · have moved := (iso.edge_iff _ w).mp edge
      exact Eq.mp (congrArg (fun x => (selfcoreIndependentRosterWholeGraphMap vertices point mark sizes size payload).val x (iso.forward w)) (coordinates a)) moved
  · rintro ⟨w,outside,edge⟩
    apply shots.mpr
    refine ⟨iso.backward w,?_,?_⟩
    · intro b same
      have moved := congrArg iso.forward same
      exact outside b ((iso.right_inverse w).symm.trans (moved.trans (coordinates b)))
    · apply (iso.edge_iff _ _).mpr
      exact Eq.mpr (congrArg (fun x => (selfcoreIndependentRosterWholeGraphMap vertices point mark sizes size payload).val x (iso.forward (iso.backward w))) (coordinates a))
        (Eq.mpr (congrArg (fun y => (selfcoreIndependentRosterWholeGraphMap vertices point mark sizes size payload).val
          (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes a)) y) (iso.right_inverse w)) edge)

-- This readout is defined from the whole graph and independent size geometry only.
def selfcoreIndependentCommonTerminalReturnReadout {C : Type}
    (point : C) (sizes : List Nat) (size : Nat)
    (E : SelfcoreIndependentSizeOuterCarrier sizes C size → SelfcoreIndependentSizeOuterCarrier sizes C size → Prop) :
    Option C → Option C → Prop
  | none,none => False
  | none,some b => b=point
  | some a,some b => E (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes a))
      (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes b))
  | some a,none => ∃ w : SelfcoreIndependentSizeOuterCarrier sizes C size,
      (∀ b : C,w≠Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes b)) ∧
      E (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes a)) w

theorem selfcore_independent_roster_WHOLE_graph_ENTIRE_terminal_readout {C : Type}
    (vertices : FiniteListing C) (point mark : C) (sizes : List Nat) (size : Nat)
    (payload : SelfcoreIndependentRosterWholePayload vertices point mark sizes size) :
    selfcoreIndependentCommonTerminalReturnReadout point sizes size
      (selfcoreIndependentRosterWholeGraphMap vertices point mark sizes size payload).val=payload.snd.val.fst.graph.val := by
  funext a b
  apply propext
  cases a with
  | none => cases b with
    | none => exact ⟨False.elim,fun edge => payload.snd.val.fst.graph.property.2.1 none edge⟩
    | some b => exact (payload.snd.val.fst.returnRow b).symm
  | some a => cases b with
    | none => exact (selfcore_independent_roster_WHOLE_graph_ALL_terminal_external_shots vertices point mark sizes size payload a).symm
    | some b => exact selfcore_independent_roster_WHOLE_graph_ALL_terminal_body_edges vertices point mark sizes size payload a b

theorem selfcore_independent_roster_WHOLE_graph_equality_recovers_ENTIRE_returned_seed {C : Type}
    (vertices : FiniteListing C) (point mark : C) (sizes : List Nat) (size : Nat)
    (first second : SelfcoreIndependentRosterWholePayload vertices point mark sizes size)
    (same : selfcoreIndependentRosterWholeGraphMap vertices point mark sizes size first=
      selfcoreIndependentRosterWholeGraphMap vertices point mark sizes size second) :
    first.snd.val.fst=second.snd.val.fst := by
  apply selfcore_tower_return_graph_ENTIRE_relation_ext
  have readout := congrArg (fun g => selfcoreIndependentCommonTerminalReturnReadout point sizes size g.val) same
  exact (selfcore_independent_roster_WHOLE_graph_ENTIRE_terminal_readout vertices point mark sizes size first).symm.trans
    (readout.trans (selfcore_independent_roster_WHOLE_graph_ENTIRE_terminal_readout vertices point mark sizes size second))

theorem selfcore_independent_roster_WHOLE_graph_ALL_initial_tag_thresholds {C : Type}
    (vertices : FiniteListing C) (point mark : C) (sizes : List Nat) (size : Nat)
    (payload : SelfcoreIndependentRosterWholePayload vertices point mark sizes size)
    (a : {a : C // payload.snd.val.fst.graph.val (some a) none})
    (j : Nat) (bounded : j≤sizes.length+1) :
    (∃ w : SelfcoreIndependentSizeOuterCarrier sizes C size,
      selfcoreIndependentSizeOuterOwner sizes size w<j ∧
      (selfcoreIndependentRosterWholeGraphMap vertices point mark sizes size payload).val
        (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes a.val)) w) ↔
      (payload.snd.val.snd.snd.fst a).val<j := by
  let levels := selfcoreIndependentMPrimitiveRosterAssemble sizes payload.fst
  let seed := selfcoreIndependentReturnedSeed vertices point mark payload.snd.val.fst
  let state := selfcoreNativeSeedRetag seed (levels.length+1) payload.snd.val.snd.snd.fst
  let code := payload.snd.val.snd.snd.snd.fst
  let primitive := payload.snd.val.snd.fst
  let matrix := payload.snd.val.snd.snd.snd.snd
  let actual := selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix
  let frame := selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix
  let physical := selfcoreLiteralWHOLEFixedPhysicalOuterGraphIso levels state code size primitive matrix
  let common := selfcoreIndependentRosterWholeGraphIso vertices point mark sizes size payload
  let iso := physical.trans common
  have count : levels.length=sizes.length := by
    have h := congrArg List.length (selfcore_independent_M_primitive_roster_ALL_sizes_exact sizes payload.fst)
    simpa only [List.length_map] using h
  have bounds : j≤levels.length+1 := by omega
  have coordinates : iso.forward (Sum.inr (selfcoreWholeChainOriginalEmbedding levels state code a.val))=
      Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes a.val) := by
    have fixed := congrArg (fun b => (Sum.inr b : SelfcoreFixedPhysicalOuterCarrier levels C size))
      (selfcore_WHOLE_fixed_physical_labels_ALL_original_seed_coordinates_exact levels state code a.val)
    exact (congrArg common.forward fixed).trans
      (selfcore_independent_roster_WHOLE_graph_ALL_terminal_seed_coordinates vertices point mark sizes size payload a.val)
  have ownerPins : ∀ v : actual.carrier,
      (towerPhysicalStratumOwner actual frame v).val=selfcoreIndependentSizeOuterOwner sizes size (iso.forward v) := by
    intro v
    exact (selfcore_literal_COMPLETE_fixed_outer_labels_ALL_original_owners levels state code size primitive matrix v).trans
      (selfcore_independent_roster_WHOLE_stock_ALL_owners sizes payload.fst size (physical.forward v)).symm
  have regions : ∀ v : actual.carrier,frame.region j v ↔ j≤selfcoreIndependentSizeOuterOwner sizes size (iso.forward v) := by
    intro v
    exact (tower_physical_owner_region_iff actual frame v j bounds).trans (Iff.of_eq (congrArg (fun n => j≤n) (ownerPins v)))
  have native := selfcore_WHOLE_actual_canonical_prefix_exits_iff_original_source_tag levels state code size primitive matrix a j bounds
  apply Iff.trans ?_ native
  constructor
  · rintro ⟨w,earlier,edge⟩
    refine ⟨iso.backward w,?_,?_⟩
    · intro inside
      have after := (regions (iso.backward w)).mp inside
      have sameOwner := congrArg (selfcoreIndependentSizeOuterOwner sizes size) (iso.right_inverse w)
      omega
    · apply (iso.edge_iff _ _).mpr
      exact Eq.mpr (congrArg (fun x => (selfcoreIndependentRosterWholeGraphMap vertices point mark sizes size payload).val x (iso.forward (iso.backward w))) coordinates)
        (Eq.mpr (congrArg (fun y => (selfcoreIndependentRosterWholeGraphMap vertices point mark sizes size payload).val
          (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes a.val)) y) (iso.right_inverse w)) edge)
  · rintro ⟨v,outside,edge⟩
    refine ⟨iso.forward v,?_,?_⟩
    · have absent : ¬ j≤selfcoreIndependentSizeOuterOwner sizes size (iso.forward v) := fun after => outside ((regions v).mpr after)
      omega
    · exact Eq.mp (congrArg (fun x => (selfcoreIndependentRosterWholeGraphMap vertices point mark sizes size payload).val x (iso.forward v)) coordinates)
        ((iso.edge_iff _ v).mp edge)


theorem selfcore_independent_roster_WHOLE_graph_equality_recovers_ALL_initial_tags {C : Type}
    (vertices : FiniteListing C) (point mark : C) (sizes : List Nat) (size : Nat)
    (first second : SelfcoreIndependentRosterWholePayload vertices point mark sizes size)
    (same : selfcoreIndependentRosterWholeGraphMap vertices point mark sizes size first=
      selfcoreIndependentRosterWholeGraphMap vertices point mark sizes size second)
    (a : {a : C // first.snd.val.fst.graph.val (some a) none})
    (b : {a : C // second.snd.val.fst.graph.val (some a) none}) (vertex : a.val=b.val) :
    (first.snd.val.snd.snd.fst a).val=(second.snd.val.snd.snd.fst b).val := by
  have firstCount := congrArg List.length (selfcore_independent_M_primitive_roster_ALL_sizes_exact sizes first.fst)
  have secondCount := congrArg List.length (selfcore_independent_M_primitive_roster_ALL_sizes_exact sizes second.fst)
  simp only [List.length_map] at firstCount secondCount
  have firstBound := (first.snd.val.snd.snd.fst a).isLt
  have secondBound := (second.snd.val.snd.snd.fst b).isLt
  have tests : ∀ j,j≤sizes.length+1 →
      ((first.snd.val.snd.snd.fst a).val<j ↔ (second.snd.val.snd.snd.fst b).val<j) := by
    intro j bounded
    have firstTest := selfcore_independent_roster_WHOLE_graph_ALL_initial_tag_thresholds vertices point mark sizes size first a j bounded
    have secondTest := selfcore_independent_roster_WHOLE_graph_ALL_initial_tag_thresholds vertices point mark sizes size second b j bounded
    have relation := congrArg Subtype.val same
    have coordinates := congrArg (fun x => (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes x) : SelfcoreIndependentSizeOuterCarrier sizes C size)) vertex
    have edgeEq : ∀ w,
        (selfcoreIndependentRosterWholeGraphMap vertices point mark sizes size first).val
          (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes a.val)) w =
        (selfcoreIndependentRosterWholeGraphMap vertices point mark sizes size second).val
          (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes b.val)) w := by
      intro w
      exact (congrFun (congrFun relation _) w).trans
        (congrArg (fun x => (selfcoreIndependentRosterWholeGraphMap vertices point mark sizes size second).val x w) coordinates)
    apply firstTest.symm.trans
    apply Iff.trans ?_ secondTest
    constructor
    · rintro ⟨w,owner,edge⟩
      exact ⟨w,owner,Eq.mp (edgeEq w) edge⟩
    · rintro ⟨w,owner,edge⟩
      exact ⟨w,owner,Eq.mpr (edgeEq w) edge⟩
  have firstNext := tests ((first.snd.val.snd.snd.fst a).val+1) (by omega)
  have secondNext := tests ((second.snd.val.snd.snd.fst b).val+1) (by omega)
  omega

theorem selfcore_independent_roster_WHOLE_graph_ENTIRE_tagged_terminal_input_recovered {C : Type}
    (vertices : FiniteListing C) (point mark : C) (sizes : List Nat) (size : Nat)
    (first second : SelfcoreIndependentRosterWholePayload vertices point mark sizes size)
    (same : selfcoreIndependentRosterWholeGraphMap vertices point mark sizes size first=
      selfcoreIndependentRosterWholeGraphMap vertices point mark sizes size second) :
    first.snd.val.fst=second.snd.val.fst ∧
    ∀ (a : {a : C // first.snd.val.fst.graph.val (some a) none})
      (b : {a : C // second.snd.val.fst.graph.val (some a) none}),a.val=b.val →
      (first.snd.val.snd.snd.fst a).val=(second.snd.val.snd.snd.fst b).val := by
  exact ⟨selfcore_independent_roster_WHOLE_graph_equality_recovers_ENTIRE_returned_seed vertices point mark sizes size first second same,
    selfcore_independent_roster_WHOLE_graph_equality_recovers_ALL_initial_tags vertices point mark sizes size first second same⟩

noncomputable def selfcoreIndependentRosterWholeTerminalStock {C : Type}
    (vertices : FiniteListing C) (point mark : C) (sizes : List Nat) (size : Nat)
    (payload : SelfcoreIndependentRosterWholePayload vertices point mark sizes size) :
    SelfcoreOriginalIsTaggedReturn point mark (sizes.length+1) := by
  have count := congrArg List.length (selfcore_independent_M_primitive_roster_ALL_sizes_exact sizes payload.fst)
  rw [List.length_map] at count
  exact ⟨⟨payload.snd.val.fst,payload.snd.property⟩,
    fun a => ⟨(payload.snd.val.snd.snd.fst a).val,by
      have bound := (payload.snd.val.snd.snd.fst a).isLt
      omega⟩⟩

theorem selfcore_independent_roster_WHOLE_graph_equality_recovers_ENTIRE_terminal_stock {C : Type}
    (vertices : FiniteListing C) (point mark : C) (sizes : List Nat) (size : Nat)
    (first second : SelfcoreIndependentRosterWholePayload vertices point mark sizes size)
    (same : selfcoreIndependentRosterWholeGraphMap vertices point mark sizes size first=
      selfcoreIndependentRosterWholeGraphMap vertices point mark sizes size second) :
    selfcoreIndependentRosterWholeTerminalStock vertices point mark sizes size first=
      selfcoreIndependentRosterWholeTerminalStock vertices point mark sizes size second := by
  apply selfcore_independent_tagged_stock_ENTIRE_ext
  · exact selfcore_independent_roster_WHOLE_graph_equality_recovers_ENTIRE_returned_seed vertices point mark sizes size first second same
  · intro a b vertex
    apply Fin.ext
    exact selfcore_independent_roster_WHOLE_graph_equality_recovers_ALL_initial_tags vertices point mark sizes size first second same a b vertex
end ReducibleFlow.Formal

-- FR373: ordered original extraction recovers the entire varying-roster payload.
namespace ReducibleFlow.Formal
open Classical

theorem selfcore_literal_M_level_eq_from_size_AND_primitive_HEq
    (first second : SelfcoreLiteralMLevel) (sizes : first.size=second.size)
    (graphs : HEq first.graph second.graph) : first=second := by
  cases first with
  | mk fs fg => cases second with
    | mk ss sg =>
      change fs=ss at sizes
      cases sizes
      have equal : fg=sg := eq_of_heq graphs
      cases equal
      rfl

def selfcoreMPrimitiveRoleCast {A : Type} {h q r h' q' r' : A}
    (header : h=h') (child : q=q') (returned : r=r')
    (graph : FlatMarkedWholeIsGraph A h' q' r') : FlatMarkedWholeIsGraph A h q r := by
  cases header; cases child; cases returned; exact graph

theorem selfcore_M_primitive_role_cast_ALL_edges {A : Type} {h q r h' q' r' : A}
    (header : h=h') (child : q=q') (returned : r=r')
    (graph : FlatMarkedWholeIsGraph A h' q' r') :
    (selfcoreMPrimitiveRoleCast header child returned graph).val.val.val=graph.val.val.val := by
  cases header; cases child; cases returned; rfl

theorem selfcore_M_source_pin_role_cast_ENTIRE_primitive_HEq {A : Type}
    (vertices : FiniteListing A) {h q r h' q' r' : A}
    (header : h=h') (child : q=q') (returned : r=r')
    (different : q≠h) (fresh : h≠r) (separate : r≠q)
    (newDifferent : q'≠h') (newFresh : h'≠r') (newSeparate : r'≠q')
    (graph : FlatMarkedWholeIsGraph A h' q' r') :
    HEq (selfcoreMSourcePinnedFinPrimitive vertices h q r different fresh separate
      (selfcoreMPrimitiveRoleCast header child returned graph))
      (selfcoreMSourcePinnedFinPrimitive vertices h' q' r' newDifferent newFresh newSeparate graph) := by
  cases header; cases child; cases returned; rfl

theorem selfcore_original_node_M_source_ENTIRE_level_ordered_iso_transport
    (first second : MarkedStrongState.{0})
    (node : OriginalTowerReturnNode first) (other : OriginalTowerReturnNode second)
    (valid : (node.returnState first).AllMarksValid) (newValid : (other.returnState second).AllMarksValid)
    (iso : GraphIso (node.returnState first).relation (other.returnState second).relation)
    (roots : iso.forward (node.returnState first).header=(other.returnState second).header)
    (fresh : iso.forward none=none)
    (order : (node.returnState first).vertices.elements.map iso.forward=(other.returnState second).vertices.elements)
    (q : MarkedLevelVertex (node.returnState first)) (r : MarkedLevelVertex (other.returnState second))
    (different : q≠markedLevelLabel (node.returnState first) (node.returnState first).header)
    (newDifferent : r≠markedLevelLabel (other.returnState second) (other.returnState second).header)
    (fat : MarkedLevelFatChild (node.returnState first) q) (newFat : MarkedLevelFatChild (other.returnState second) r)
    (child : (selfcoreActualOrderedComponentLabels (node.returnState first) (other.returnState second) iso roots).forward q=r) :
    selfcoreOriginalNodeMSourceLiteralLevel first node valid q different fat=
      selfcoreOriginalNodeMSourceLiteralLevel second other newValid r newDifferent newFat := by
  let old := node.returnState first
  let new := other.returnState second
  let labels := selfcoreActualOrderedComponentLabels old new iso roots
  let h := markedLevelLabel old old.header
  let ret := markedLevelLabel old none
  have header : labels.forward h=markedLevelLabel new new.header := by
    exact (selfcore_actual_ordered_component_ALL_physical_coordinates old new iso roots old.header).trans
      (congrArg (markedLevelLabel new) roots)
  have returned : labels.forward ret=markedLevelLabel new none := by
    exact (selfcore_actual_ordered_component_ALL_physical_coordinates old new iso roots none).trans
      (congrArg (markedLevelLabel new) fresh)
  have noFresh : ret≠q := by
    intro same
    obtain ⟨a,marked,member⟩ := fat.2
    have impossible := (original_tower_return_fresh_fiber first node a).mp (member.trans same.symm)
    rw [impossible] at marked
    exact marked
  have newNoFresh : markedLevelLabel new none≠r := by
    intro same
    obtain ⟨a,marked,member⟩ := newFat.2
    have impossible := (original_tower_return_fresh_fiber second other a).mp (member.trans same.symm)
    rw [impossible] at marked
    exact marked
  let primitive := selfcoreOriginalNodeMPhysicalPrimitive first node valid q fat
  let newPrimitive := selfcoreOriginalNodeMPhysicalPrimitive second other newValid r newFat
  have quotientOrder := selfcore_actual_ordered_component_ENTIRE_quotient_order old new iso roots order
  have quotientEdges : ∀ a b,markedLevelRelation old a b ↔ markedLevelRelation new (labels.forward a) (labels.forward b) := by
    intro a b
    have edges := selfcore_quotient_ALL_physical_iso_backward_edges old.relation new.relation iso
      (markedLevelLabel old) (markedLevelLabel new) labels (fun _ => rfl) (labels.forward a) (labels.forward b)
    change markedLevelRelation new (labels.forward a) (labels.forward b) ↔ markedLevelRelation old (labels.backward (labels.forward a)) (labels.backward (labels.forward b)) at edges
    rw [labels.left_inverse,labels.left_inverse] at edges
    exact edges.symm
  let images := selfcoreMPrimitiveRoleCast header child returned newPrimitive
  have graphEdges : ∀ a b,primitive.val.val.val a b ↔ images.val.val.val (labels.forward a) (labels.forward b) := by
    intro a b
    have imageEdges := selfcore_M_primitive_role_cast_ALL_edges header child returned newPrimitive
    exact (quotientEdges a b).trans (Iff.of_eq (congrFun (congrFun imageEdges (labels.forward a)) (labels.forward b)).symm)
  have pinned := selfcore_M_ordered_pin_ENTIRE_primitive_package (markedLevelVertices old) (markedLevelVertices new) labels
    quotientOrder h q ret different (selfcore_original_node_physical_return_header_different first node) noFresh primitive images graphEdges
  have count := congrArg List.length quotientOrder
  simp only [List.length_map] at count
  have oldArity := selfcore_original_node_source_literal_M_level_exact_WHOLE_arity first node valid q different fat
  have newArity := selfcore_original_node_source_literal_M_level_exact_WHOLE_arity second other newValid r newDifferent newFat
  change (markedLevelVertices old).elements.length=_ at oldArity
  change (markedLevelVertices new).elements.length=_ at newArity
  apply selfcore_literal_M_level_eq_from_size_AND_primitive_HEq
  · omega
  · change HEq (selfcoreMSourcePinnedFinPrimitive (markedLevelVertices old) h q ret different
      (selfcore_original_node_physical_return_header_different first node) noFresh primitive)
      (selfcoreMSourcePinnedFinPrimitive (markedLevelVertices new) (markedLevelLabel new new.header) r (markedLevelLabel new none)
        newDifferent (selfcore_original_node_physical_return_header_different second other) newNoFresh newPrimitive)
    exact pinned.trans (selfcore_M_source_pin_role_cast_ENTIRE_primitive_HEq (markedLevelVertices new) header child returned
      (fun same => different (label_iso_injective labels same))
      (fun same => (selfcore_original_node_physical_return_header_different first node) (label_iso_injective labels same))
      (fun same => noFresh (label_iso_injective labels same))
      newDifferent (selfcore_original_node_physical_return_header_different second other) newNoFresh newPrimitive)

structure SelfcoreOriginalMNodeOrderedIso
    (first second : MarkedStrongState.{0})
    (node : OriginalTowerReturnNode first) (other : OriginalTowerReturnNode second)
    (q : MarkedLevelVertex (node.returnState first)) (r : MarkedLevelVertex (other.returnState second)) where
  graph : GraphIso (node.returnState first).relation (other.returnState second).relation
  root : graph.forward (node.returnState first).header=(other.returnState second).header
  fresh : graph.forward none=none
  order : (node.returnState first).vertices.elements.map graph.forward=(other.returnState second).vertices.elements
  child : (selfcoreActualOrderedComponentLabels (node.returnState first) (other.returnState second) graph root).forward q=r

theorem selfcore_original_ancestor_ENTIRE_M_roster_ordered_node_transport
    (first second : MarkedStrongState.{0}) (valid : first.AllMarksValid) (newValid : second.AllMarksValid)
    (m : first.carrier) (n : second.carrier) (marked : first.marks m) (newMarked : second.marks n)
    (terminal : OriginalTowerReturnNode first) (newTerminal : OriginalTowerReturnNode second)
    (least : OriginalLeastFatMarkNode first m terminal.region terminal.entry.val)
    (newLeast : OriginalLeastFatMarkNode second n newTerminal.region newTerminal.entry.val)
    {depth : Nat} (frame : TowerPhysicalAncestorFrame first depth) (newFrame : TowerPhysicalAncestorFrame second depth)
    (finalRegion : frame.region depth=terminal.region) (newFinalRegion : newFrame.region depth=newTerminal.region)
    (steps : ∀ (i : Nat) (positive : 0<i) (before : i<depth),
      Nonempty (SelfcoreOriginalMNodeOrderedIso first second
        (selfcoreOriginalAncestorNode first frame i positive (by omega))
        (selfcoreOriginalAncestorNode second newFrame i positive (by omega))
        (selfcoreOriginalAncestorSelectedChild first m terminal least frame finalRegion i positive before)
        (selfcoreOriginalAncestorSelectedChild second n newTerminal newLeast newFrame newFinalRegion i positive before))) :
    selfcoreOriginalAncestorNativeMLevels first valid m marked terminal least frame finalRegion=
      selfcoreOriginalAncestorNativeMLevels second newValid n newMarked newTerminal newLeast newFrame newFinalRegion := by
  have levels : ∀ (i : Nat) (positive : 0<i) (before : i<depth),
      selfcoreOriginalAncestorLiteralMLevel first valid m marked terminal least frame finalRegion i positive before=
      selfcoreOriginalAncestorLiteralMLevel second newValid n newMarked newTerminal newLeast newFrame newFinalRegion i positive before := by
    intro i positive before
    obtain ⟨transport⟩ := steps i positive before
    exact selfcore_original_node_M_source_ENTIRE_level_ordered_iso_transport first second _ _ _ _ transport.graph
      transport.root transport.fresh transport.order _ _ _ _ _ _ transport.child
  unfold selfcoreOriginalAncestorNativeMLevels
  apply congrArg List.reverse
  apply List.map_congr_left
  intro j _
  exact levels (j.val+1) (by omega) (by have bound := j.isLt; omega)

theorem selfcore_native_survivor_ENTIRE_raw_listing {Q C : Type}
    (targets : FiniteListing Q) (body : FiniteListing C) (point : C) (child returned : Q)
    (separate : returned≠child) :
    (subtypeListing (sumListing (subtypeListing targets (fun q => q≠child)) body)
      (fun a => a≠selfcoreNativeOneChildEntry child point returned)).elements.map
        (fun a => Sum.map Subtype.val id a.val)=
    (targets.elements.filter (fun q => decide (q≠child ∧ q≠returned))).map Sum.inl ++ body.elements.map Sum.inr := by
  rw [selfcoreNativeOneChildEntry,dite_eq_right separate]
  let raw : Sum {q : Q // q≠child} C → Sum Q C := Sum.map Subtype.val id
  let keep : Sum Q C → Bool := fun a => match a with | .inl q => decide (q≠returned) | .inr _ => true
  have moved := congrArg (List.map raw) (subtype_listing_values
    (sumListing (subtypeListing targets (fun q => q≠child)) body)
    (fun a => a≠Sum.inl (⟨returned,separate⟩ : {q : Q // q≠child})))
  rw [List.map_map] at moved
  refine moved.trans ?_
  have filters := selfcore_ordered_filter_map_bool raw
    (fun a => @decide (a≠Sum.inl (⟨returned,separate⟩ : {q : Q // q≠child})) (Classical.propDecidable _)) keep (by
      intro a
      cases a with
      | inl q => simp [raw,keep,Subtype.ext_iff]
      | inr a => simp [raw,keep])
    (sumListing (subtypeListing targets (fun q => q≠child)) body).elements
  refine filters.symm.trans ?_
  change (((subtypeListing targets (fun q => q≠child)).elements.map Sum.inl ++ body.elements.map Sum.inr).map raw).filter keep=_
  simp only [List.map_append,List.map_map,Function.comp_def,raw,Sum.map_inl,Sum.map_inr,id_eq,List.filter_append]
  have left : ((subtypeListing targets (fun q => q≠child)).elements.map (fun a => Sum.inl a.val)).filter keep=
      (targets.elements.filter (fun q => decide (q≠child ∧ q≠returned))).map Sum.inl := by
    have values := congrArg (List.map (Sum.inl : Q → Sum Q C)) (subtype_listing_values targets (fun q => q≠child))
    rw [List.map_map] at values
    simp only [Function.comp_def] at values
    rw [values]
    rw [selfcore_ordered_filter_map_bool Sum.inl (fun q => decide (q≠returned)) keep (fun _ => rfl)]
    simp only [List.filter_filter,keep]
    congr 2
    funext q
    simp [Bool.and_comm]
  rw [left]
  congr 1
  induction body.elements with
  | nil => rfl
  | cons a xs ih => simpa [keep] using congrArg (List.cons (Sum.inr a)) ih

theorem selfcore_finRange_ENTIRE_M_survivor_word (n : Nat) :
    (List.finRange (n+3)).filter (fun q => decide (q≠(⟨1,by omega⟩ : Fin (n+3)) ∧ q≠⟨2,by omega⟩))=
      (⟨0,by omega⟩ : Fin (n+3))::(List.finRange n).map (selfcoreFinSuffixLabel n 3) := by
  simp only [List.finRange_succ,List.map_cons,List.map_map,List.filter_cons,List.filter_map,Function.comp_def,
    Fin.ext_iff,Fin.val_succ]
  have keep : (fun a : Fin n => decide (a.val+1+1+1≠1 ∧ a.val+1+1+1≠2))=(fun _ => true) := by
    funext a
    simp only [decide_eq_true_eq]
    omega
  simp [Fin.ext_iff,Fin.val_succ]
  rw [List.filter_eq_self.mpr (fun _ _ => rfl)]
  apply List.map_congr_left
  intro a _
  apply Fin.ext
  change a.val+1+1+1=a.val+3
  omega

theorem selfcore_actual_M_fixed_physical_ENTIRE_listing_order
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) :
    (selfcoreLiteralNativeChainAdvance level remaining state choice).vertices.elements.map
      (selfcoreActualMFixedPhysicalLabels level remaining state choice).forward=
        (sumListing (finListing (level.size+1)) state.vertices).elements := by
  let labels := selfcoreActualMFixedPhysicalLabels level remaining state choice
  let raw : (selfcoreLiteralNativeChainAdvance level remaining state choice).carrier → Sum (Fin (level.size+3)) state.carrier :=
    fun a => Sum.map Subtype.val id a.val
  have injective : ∀ a b,raw a=raw b → a=b := by
    rintro ⟨a,ha⟩ ⟨b,hb⟩ same
    apply Subtype.ext
    change Sum.map Subtype.val id a=Sum.map Subtype.val id b at same
    cases a <;> cases b
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj same))
    · cases same
    · cases same
    · exact congrArg Sum.inr (Sum.inr.inj same)
  have backLeft : ∀ q : Fin (level.size+1),raw (labels.backward (.inl q))=
      Sum.inl (⟨if q.val=0 then 0 else q.val+2,by have bound := q.isLt; split <;> omega⟩ : Fin (level.size+3)) := by
    intro q
    rfl
  have backRight : ∀ a : state.carrier,raw (labels.backward (.inr a))=Sum.inr a := by intro a; rfl
  have rawNative := selfcore_native_survivor_ENTIRE_raw_listing (finListing (level.size+3)) state.vertices state.point
    (⟨1,by omega⟩ : Fin (level.size+3)) ⟨2,by omega⟩
    (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega)
  have rawActual : (selfcoreLiteralNativeChainAdvance level remaining state choice).vertices.elements.map raw=
      ((finListing (level.size+3)).elements.filter (fun q => decide (q≠(⟨1,by omega⟩ : Fin (level.size+3)) ∧ q≠⟨2,by omega⟩))).map Sum.inl ++ state.vertices.elements.map Sum.inr := by
    refine rawNative.trans ?_
    apply congrArg (fun xs : List (Fin (level.size+3)) => xs.map (Sum.inl : _ → Sum _ state.carrier) ++ state.vertices.elements.map Sum.inr)
    apply congrArg (fun f => (finListing (level.size+3)).elements.filter f)
    funext q
    exact decide_eq_decide.mpr Iff.rfl
  simp only [finListing] at rawActual
  rw [selfcore_finRange_ENTIRE_M_survivor_word,List.map_cons,List.map_map] at rawActual
  have rawTarget : ((sumListing (finListing (level.size+1)) state.vertices).elements.map labels.backward).map raw=
      (selfcoreLiteralNativeChainAdvance level remaining state choice).vertices.elements.map raw := by
    rw [List.map_map]
    change ((finListing (level.size+1)).elements.map Sum.inl ++ state.vertices.elements.map Sum.inr).map (raw ∘ labels.backward)=_
    simp only [List.map_append,List.map_map,Function.comp_def,backLeft,backRight]
    rw [rawActual]
    change ((List.finRange (level.size+1)).map (fun q => Sum.inl
      (⟨if q.val=0 then 0 else q.val+2,by have bound := q.isLt; split <;> omega⟩ : Fin (level.size+3)))) ++ _=_
    rw [List.finRange_succ,List.map_cons,List.map_map]
    simp only [Fin.val_zero,ite_true,Fin.val_succ,Function.comp_def]
    congr 2
  have backward := (List.map_inj_right injective).mp rawTarget
  have forward := congrArg (List.map labels.forward) backward
  simp only [List.map_map,Function.comp_def,labels.right_inverse,List.map_id] at forward
  simpa using forward.symm

theorem selfcore_fixed_physical_sum_ENTIRE_listing_order {A C D : Type}
    (atoms : FiniteListing A) (first : FiniteListing C) (second : FiniteListing D)
    (labels : LabelIso C D) (ordered : first.elements.map labels.forward=second.elements) :
    (sumListing atoms first).elements.map (selfcoreFixedPhysicalOrdinarySumLabels (A := A) labels).forward=
      (sumListing atoms second).elements := by
  change (atoms.elements.map Sum.inl ++ first.elements.map Sum.inr).map _=_
  rw [List.map_append,List.map_map,List.map_map]
  change atoms.elements.map (Sum.inl : A → Sum A D) ++
    first.elements.map (fun c => (Sum.inr (labels.forward c) : Sum A D))=
    atoms.elements.map Sum.inl ++ second.elements.map Sum.inr
  have body := congrArg (List.map (Sum.inr : D → Sum A D)) ordered
  exact congrArg (List.append (atoms.elements.map Sum.inl)) ((List.map_map).symm.trans body)

theorem selfcore_fixed_physical_chain_seed_relabel_ENTIRE_listing_order
    (levels : List SelfcoreLiteralMLevel) {C D : Type}
    (first : FiniteListing C) (second : FiniteListing D) (labels : LabelIso C D)
    (ordered : first.elements.map labels.forward=second.elements) :
    (selfcoreFixedPhysicalChainListing levels first).elements.map
      (selfcoreFixedPhysicalChainSeedRelabel levels labels).forward=
      (selfcoreFixedPhysicalChainListing levels second).elements := by
  induction levels generalizing C D with
  | nil => exact ordered
  | cons level remaining ih =>
    exact ih (sumListing (finListing (level.size+1)) first)
      (sumListing (finListing (level.size+1)) second) (selfcoreFixedPhysicalOrdinarySumLabels labels)
      (selfcore_fixed_physical_sum_ENTIRE_listing_order _ first second labels ordered)

theorem selfcore_WHOLE_native_fixed_physical_ENTIRE_listing_order
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) :
    (selfcoreLiteralNativeChainProduce levels state code).vertices.elements.map
      (selfcoreWHOLEChainFixedPhysicalLabels levels state code).forward=
      (selfcoreFixedPhysicalChainListing levels state.vertices).elements := by
  induction levels with
  | nil => exact List.map_id _
  | cons level remaining ih =>
    let step := selfcoreLiteralNativeChainAdvance level remaining state code.fst
    let labels := selfcoreActualMFixedPhysicalLabels level remaining state code.fst
    change (selfcoreLiteralNativeChainProduce remaining step code.snd).vertices.elements.map
      (fun a => (selfcoreFixedPhysicalChainSeedRelabel remaining labels).forward
        ((selfcoreWHOLEChainFixedPhysicalLabels remaining step code.snd).forward a))=_
    refine (List.map_map (f := (selfcoreWHOLEChainFixedPhysicalLabels remaining step code.snd).forward)
      (g := (selfcoreFixedPhysicalChainSeedRelabel remaining labels).forward)
      (l := (selfcoreLiteralNativeChainProduce remaining step code.snd).vertices.elements)).symm.trans ?_
    refine (congrArg (List.map (selfcoreFixedPhysicalChainSeedRelabel remaining labels).forward) (ih step code.snd)).trans ?_
    exact selfcore_fixed_physical_chain_seed_relabel_ENTIRE_listing_order remaining step.vertices
      (sumListing (finListing (level.size+1)) state.vertices) labels
      (selfcore_actual_M_fixed_physical_ENTIRE_listing_order level remaining state code.fst)

theorem selfcore_WHOLE_native_fixed_outer_physical_ENTIRE_listing_order
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat) :
    (sumListing (subtypeListing (finListing (size+2)) (fun q => q≠(⟨1,by omega⟩ : Fin (size+2))))
      (selfcoreLiteralNativeChainProduce levels state code).vertices).elements.map
        (selfcoreWHOLEChainFixedOuterPhysicalLabels levels state code size).forward=
      (selfcoreFixedPhysicalOuterListing levels state.vertices size).elements :=
  selfcore_fixed_physical_sum_ENTIRE_listing_order _ _ _ _
    (selfcore_WHOLE_native_fixed_physical_ENTIRE_listing_order levels state code)

noncomputable def selfcoreOriginalNodeAmbientBodyLabels
    (first second : MarkedStrongState.{0}) (iso : GraphIso first.relation second.relation)
    (node : OriginalTowerReturnNode first) (other : OriginalTowerReturnNode second)
    (regions : ∀ a,node.region a ↔ other.region (iso.forward a)) :
    LabelIso {a // node.region a} {a // other.region a} :=
  markedSubtypeLabels ⟨iso.forward,iso.backward,iso.left_inverse,iso.right_inverse⟩
    node.region other.region (fun a => (regions a).symm)

noncomputable def selfcoreOriginalNodeAmbientGraphIso
    (first second : MarkedStrongState.{0}) (iso : GraphIso first.relation second.relation)
    (node : OriginalTowerReturnNode first) (other : OriginalTowerReturnNode second)
    (regions : ∀ a,node.region a ↔ other.region (iso.forward a))
    (entries : iso.forward node.entry.val=other.entry.val) :
    GraphIso (node.returnState first).relation (other.returnState second).relation := by
  let body := selfcoreOriginalNodeAmbientBodyLabels first second iso node other regions
  have point : body.forward node.entry=other.entry := Subtype.ext entries
  refine ⟨Option.map body.forward,Option.map body.backward,?_,?_,?_⟩
  · intro a; cases a <;> simp only [Option.map_none,Option.map_some,body.left_inverse] <;> rfl
  · intro a; cases a <;> simp only [Option.map_none,Option.map_some,body.right_inverse] <;> rfl
  · intro a b
    cases a with
    | none => cases b with
      | none => exact Iff.rfl
      | some b =>
        change b=node.entry ↔ body.forward b=other.entry
        rw [← point]
        exact ⟨congrArg body.forward,label_iso_injective body⟩
    | some a => cases b with
      | some b => exact iso.edge_iff a.val b.val
      | none =>
        constructor
        · rintro ⟨b,outside,edge⟩
          exact ⟨iso.forward b,fun seen => outside ((regions b).mpr seen),(iso.edge_iff a.val b).mp edge⟩
        · rintro ⟨b,outside,edge⟩
          refine ⟨iso.backward b,?_,?_⟩
          · intro seen
            exact outside (by simpa only [iso.right_inverse] using (regions (iso.backward b)).mp seen)
          · change second.relation (iso.forward a.val) b at edge
            exact (iso.edge_iff a.val (iso.backward b)).mpr (by simpa only [iso.right_inverse] using edge)

theorem selfcore_original_node_ambient_iso_ENTIRE_return_listing_order
    (first second : MarkedStrongState.{0}) (iso : GraphIso first.relation second.relation)
    (ordered : first.vertices.elements.map iso.forward=second.vertices.elements)
    (node : OriginalTowerReturnNode first) (other : OriginalTowerReturnNode second)
    (regions : ∀ a,node.region a ↔ other.region (iso.forward a))
    (entries : iso.forward node.entry.val=other.entry.val) :
    (node.returnState first).vertices.elements.map
      (selfcoreOriginalNodeAmbientGraphIso first second iso node other regions entries).forward=
      (other.returnState second).vertices.elements := by
  let body := selfcoreOriginalNodeAmbientBodyLabels first second iso node other regions
  have word : (subtypeListing first.vertices node.region).elements.map body.forward=
      (subtypeListing second.vertices other.region).elements :=
    selfcore_ordered_subtype_listing_map first.vertices second.vertices
      ⟨iso.forward,iso.backward,iso.left_inverse,iso.right_inverse⟩ ordered
      node.region other.region (fun a => (regions a).symm)
  change (optionListing (subtypeListing first.vertices node.region)).elements.map (Option.map body.forward)=
    (optionListing (subtypeListing second.vertices other.region)).elements
  rw [selfcore_ordered_option_listing_exact,selfcore_ordered_option_listing_exact]
  simp only [List.map_cons,List.map_map,Function.comp_def,Option.map_none,Option.map_some]
  have moved := congrArg (List.map some) word
  exact congrArg (List.cons none) ((List.map_map).symm.trans moved)

theorem selfcore_original_ancestor_ENTIRE_M_roster_ambient_ordered_graph_iso_transport
    (first second : MarkedStrongState.{0}) (valid : first.AllMarksValid) (newValid : second.AllMarksValid)
    (iso : GraphIso first.relation second.relation)
    (ordered : first.vertices.elements.map iso.forward=second.vertices.elements)
    (m : first.carrier) (n : second.carrier) (marked : first.marks m) (newMarked : second.marks n)
    (markPin : iso.forward m=n)
    (terminal : OriginalTowerReturnNode first) (newTerminal : OriginalTowerReturnNode second)
    (least : OriginalLeastFatMarkNode first m terminal.region terminal.entry.val)
    (newLeast : OriginalLeastFatMarkNode second n newTerminal.region newTerminal.entry.val)
    {depth : Nat} (frame : TowerPhysicalAncestorFrame first depth) (newFrame : TowerPhysicalAncestorFrame second depth)
    (finalRegion : frame.region depth=terminal.region) (newFinalRegion : newFrame.region depth=newTerminal.region)
    (regions : ∀ i,i≤depth → ∀ a,frame.region i a ↔ newFrame.region i (iso.forward a))
    (entries : ∀ i,i≤depth → iso.forward (frame.header i)=newFrame.header i) :
    selfcoreOriginalAncestorNativeMLevels first valid m marked terminal least frame finalRegion=
      selfcoreOriginalAncestorNativeMLevels second newValid n newMarked newTerminal newLeast newFrame newFinalRegion := by
  apply selfcore_original_ancestor_ENTIRE_M_roster_ordered_node_transport
    first second valid newValid m n marked newMarked terminal newTerminal least newLeast frame newFrame finalRegion newFinalRegion
  intro i positive before
  let node := selfcoreOriginalAncestorNode first frame i positive (by omega)
  let other := selfcoreOriginalAncestorNode second newFrame i positive (by omega)
  let region := regions i (by omega)
  let entry := entries i (by omega)
  let graph := selfcoreOriginalNodeAmbientGraphIso first second iso node other region entry
  have root : graph.forward (node.returnState first).header=(other.returnState second).header :=
    congrArg some (Subtype.ext entry)
  refine ⟨⟨graph,root,rfl,selfcore_original_node_ambient_iso_ENTIRE_return_listing_order first second iso ordered node other region entry,?_⟩⟩
  unfold selfcoreOriginalAncestorSelectedChild
  refine (selfcore_actual_ordered_component_ALL_physical_coordinates _ _ graph root _).trans ?_
  apply congrArg (markedLevelLabel (other.returnState second))
  apply congrArg some
  exact Subtype.ext markPin

theorem selfcore_literal_roster_independent_size_ENTIRE_listing_order
    (levels : List SelfcoreLiteralMLevel) {C : Type} (vertices : FiniteListing C) :
    (selfcoreFixedPhysicalChainListing levels vertices).elements.map
      (selfcoreLiteralRosterIndependentSizeLabels levels C).forward=
      (selfcoreIndependentSizeChainListing (levels.map SelfcoreLiteralMLevel.size) vertices).elements := by
  induction levels generalizing C with
  | nil => exact List.map_id _
  | cons level remaining ih => exact ih (sumListing (finListing (level.size+1)) vertices)

theorem selfcore_literal_roster_size_cast_ENTIRE_listing_order
    (levels : List SelfcoreLiteralMLevel) (sizes : List Nat)
    (same : levels.map SelfcoreLiteralMLevel.size=sizes) {C : Type} (vertices : FiniteListing C) :
    (selfcoreFixedPhysicalChainListing levels vertices).elements.map
      ((same ▸ selfcoreLiteralRosterIndependentSizeLabels levels C) :
        LabelIso (SelfcoreFixedPhysicalChainCarrier levels C) (SelfcoreIndependentSizePhysicalChainCarrier sizes C)).forward=
      (selfcoreIndependentSizeChainListing sizes vertices).elements := by
  cases same
  exact selfcore_literal_roster_independent_size_ENTIRE_listing_order levels vertices

theorem selfcore_independent_roster_WHOLE_stock_ENTIRE_listing_order {C : Type}
    (vertices : FiniteListing C) (sizes : List Nat)
    (graphs : SelfcoreIndependentMPrimitiveRoster sizes) (size : Nat) :
    (selfcoreFixedPhysicalOuterListing (selfcoreIndependentMPrimitiveRosterAssemble sizes graphs) vertices size).elements.map
      (selfcoreIndependentRosterWholeStockLabels (C := C) sizes graphs size).forward=
      (selfcoreIndependentSizeOuterListing sizes vertices size).elements :=
  selfcore_fixed_physical_sum_ENTIRE_listing_order _ _ _ _
    (selfcore_literal_roster_size_cast_ENTIRE_listing_order _ sizes
      (selfcore_independent_M_primitive_roster_ALL_sizes_exact sizes graphs) vertices)

theorem selfcore_independent_roster_WHOLE_native_common_ENTIRE_listing_order {C : Type}
    (vertices : FiniteListing C) (point mark : C) (sizes : List Nat) (size : Nat)
    (payload : SelfcoreIndependentRosterWholePayload vertices point mark sizes size) :
    let levels := selfcoreIndependentMPrimitiveRosterAssemble sizes payload.fst
    let seed := selfcoreIndependentReturnedSeed vertices point mark payload.snd.val.fst
    let state := selfcoreNativeSeedRetag seed (levels.length+1) payload.snd.val.snd.snd.fst
    let code := payload.snd.val.snd.snd.snd.fst
    let primitive := payload.snd.val.snd.fst
    let matrix := payload.snd.val.snd.snd.snd.snd
    let actual := selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix
    let physical := selfcoreLiteralWHOLEFixedPhysicalOuterGraphIso levels state code size primitive matrix
    let common := selfcoreIndependentRosterWholeGraphIso vertices point mark sizes size payload
    actual.vertices.elements.map (physical.trans common).forward=
      (selfcoreIndependentSizeOuterListing sizes vertices size).elements := by
  intro levels seed state code primitive matrix actual physical common
  refine (List.map_map (f := physical.forward) (g := common.forward) (l := actual.vertices.elements)).symm.trans ?_
  have native : actual.vertices.elements.map physical.forward=
      (selfcoreFixedPhysicalOuterListing levels vertices size).elements :=
    selfcore_WHOLE_native_fixed_outer_physical_ENTIRE_listing_order levels state code size
  exact (congrArg (List.map common.forward) native).trans
    (selfcore_independent_roster_WHOLE_stock_ENTIRE_listing_order vertices sizes payload.fst size)

theorem selfcore_original_ancestor_ENTIRE_M_roster_ordered_whole_iso_transport
    (first second : MarkedStrongState.{0}) (valid : first.AllMarksValid) (newValid : second.AllMarksValid)
    (iso : GraphIso first.relation second.relation) (roots : iso.forward first.header=second.header)
    (ordered : first.vertices.elements.map iso.forward=second.vertices.elements)
    (m : first.carrier) (n : second.carrier) (marked : first.marks m) (newMarked : second.marks n)
    (markPin : iso.forward m=n)
    (terminal : OriginalTowerReturnNode first) (newTerminal : OriginalTowerReturnNode second)
    (least : OriginalLeastFatMarkNode first m terminal.region terminal.entry.val)
    (newLeast : OriginalLeastFatMarkNode second n newTerminal.region newTerminal.entry.val)
    {depth newDepth : Nat} (frame : TowerPhysicalAncestorFrame first depth) (newFrame : TowerPhysicalAncestorFrame second newDepth)
    (finalRegion : frame.region depth=terminal.region) (newFinalRegion : newFrame.region newDepth=newTerminal.region) :
    depth=newDepth ∧
    selfcoreOriginalAncestorNativeMLevels first valid m marked terminal least frame finalRegion=
      selfcoreOriginalAncestorNativeMLevels second newValid n newMarked newTerminal newLeast newFrame newFinalRegion := by
  have firstEntry : frame.header depth=terminal.entry.val := by
    have hierarchy := (hierarchy_characterization first.vertices.elements first.vertices.complete (first.strong first.header)).mp first.headerValid
    have flow : FlowOn first.relation (fun _ => True) first.header := by
      intro a _; simpa only [inside_true_eq] using first.strong first.header a
    have path := tower_ancestor_frame_node first frame depth (by omega)
    rw [finalRegion] at path
    exact hierarchy_descent_header_unique hierarchy flow path terminal.descent
  have secondEntry : newFrame.header newDepth=newTerminal.entry.val := by
    have hierarchy := (hierarchy_characterization second.vertices.elements second.vertices.complete (second.strong second.header)).mp second.headerValid
    have flow : FlowOn second.relation (fun _ => True) second.header := by
      intro a _; simpa only [inside_true_eq] using second.strong second.header a
    have path := tower_ancestor_frame_node second newFrame newDepth (by omega)
    rw [newFinalRegion] at path
    exact hierarchy_descent_header_unique hierarchy flow path newTerminal.descent
  have initialLeast : OriginalLeastFatMarkNode first m (frame.region depth) (frame.header depth) := by
    rw [finalRegion,firstEntry]; exact least
  have finalLeast : OriginalLeastFatMarkNode second (iso.forward m) (newFrame.region newDepth) (newFrame.header newDepth) := by
    rw [markPin,newFinalRegion,secondEntry]; exact newLeast
  have agreement := selfcore_original_least_frames_ENTIRE_graph_iso_prefix_transport first second iso roots m frame newFrame initialLeast finalLeast
  obtain ⟨same,steps⟩ := agreement
  cases same
  refine ⟨rfl,?_⟩
  exact selfcore_original_ancestor_ENTIRE_M_roster_ambient_ordered_graph_iso_transport
    first second valid newValid iso ordered m n marked newMarked markPin terminal newTerminal least newLeast frame newFrame finalRegion newFinalRegion
    (fun i bounded => (steps i bounded bounded).1) (fun i bounded => (steps i bounded bounded).2)

theorem selfcore_independent_roster_WHOLE_graph_equality_recovers_ENTIRE_literal_M_roster {C : Type}
    (vertices : FiniteListing C) (point mark : C) (sizes : List Nat) (size : Nat)
    (fat : ∃ a : C,a≠mark)
    (first second : SelfcoreIndependentRosterWholePayload vertices point mark sizes size)
    (same : selfcoreIndependentRosterWholeGraphMap vertices point mark sizes size first=
      selfcoreIndependentRosterWholeGraphMap vertices point mark sizes size second) :
    selfcoreIndependentMPrimitiveRosterAssemble sizes first.fst=
      selfcoreIndependentMPrimitiveRosterAssemble sizes second.fst := by
  let levels (p : SelfcoreIndependentRosterWholePayload vertices point mark sizes size) := selfcoreIndependentMPrimitiveRosterAssemble sizes p.fst
  let seed (p : SelfcoreIndependentRosterWholePayload vertices point mark sizes size) := selfcoreIndependentReturnedSeed vertices point mark p.snd.val.fst
  let state (p : SelfcoreIndependentRosterWholePayload vertices point mark sizes size) := selfcoreNativeSeedRetag (seed p) ((levels p).length+1) p.snd.val.snd.snd.fst
  let code (p : SelfcoreIndependentRosterWholePayload vertices point mark sizes size) := p.snd.val.snd.snd.snd.fst
  let primitive (p : SelfcoreIndependentRosterWholePayload vertices point mark sizes size) := p.snd.val.snd.fst
  let matrix (p : SelfcoreIndependentRosterWholePayload vertices point mark sizes size) := p.snd.val.snd.snd.snd.snd
  let actual (p : SelfcoreIndependentRosterWholePayload vertices point mark sizes size) := selfcoreLiteralWholeActualMarkedOuterState (levels p) (state p) (code p) size (primitive p) (matrix p)
  let frame (p : SelfcoreIndependentRosterWholePayload vertices point mark sizes size) := selfcoreLiteralWholeFinalAAncestorFrame (levels p) (state p) (code p) size (primitive p) (matrix p)
  let terminal (p : SelfcoreIndependentRosterWholePayload vertices point mark sizes size) := selfcoreWholeCanonicalTerminalNode (levels p) (state p) (code p) size (primitive p) (matrix p)
  let physical (p : SelfcoreIndependentRosterWholePayload vertices point mark sizes size) := selfcoreLiteralWHOLEFixedPhysicalOuterGraphIso (levels p) (state p) (code p) size (primitive p) (matrix p)
  let common (p : SelfcoreIndependentRosterWholePayload vertices point mark sizes size) := selfcoreIndependentRosterWholeGraphIso vertices point mark sizes size p
  let labels (p : SelfcoreIndependentRosterWholePayload vertices point mark sizes size) := (physical p).trans (common p)
  let wholeMark (p : SelfcoreIndependentRosterWholePayload vertices point mark sizes size) : (actual p).carrier := Sum.inr (selfcoreLiteralNativeChainProduce (levels p) (state p) (code p)).mark
  have pins (p : SelfcoreIndependentRosterWholePayload vertices point mark sizes size) :
      (labels p).forward (actual p).header=selfcoreIndependentSizeOuterRoot sizes C size ∧
      (labels p).forward (wholeMark p)=Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark) := by
    have fixed := selfcore_WHOLE_fixed_outer_physical_header_and_mark_exact (levels p) (state p) (code p) size
    refine ⟨congrArg (common p).forward fixed.1,?_⟩
    exact (congrArg (common p).forward fixed.2).trans
      (selfcore_independent_roster_WHOLE_graph_ALL_terminal_seed_coordinates vertices point mark sizes size p mark)
  let middle : GraphIso (selfcoreIndependentRosterWholeGraphMap vertices point mark sizes size first).val
      (selfcoreIndependentRosterWholeGraphMap vertices point mark sizes size second).val :=
    ⟨id,id,fun _ => rfl,fun _ => rfl,fun a b => Iff.of_eq (congrFun (congrFun (congrArg Subtype.val same) a) b)⟩
  let iso : GraphIso (actual first).relation (actual second).relation := ((labels first).trans middle).trans (labels second).symm
  have roots : iso.forward (actual first).header=(actual second).header := by
    change (labels second).backward ((labels first).forward (actual first).header)=_
    exact (congrArg (labels second).backward ((pins first).1.trans (pins second).1.symm)).trans ((labels second).left_inverse _)
  have marksPin : iso.forward (wholeMark first)=wholeMark second := by
    change (labels second).backward ((labels first).forward (wholeMark first))=_
    exact (congrArg (labels second).backward ((pins first).2.trans (pins second).2.symm)).trans ((labels second).left_inverse _)
  have order (p : SelfcoreIndependentRosterWholePayload vertices point mark sizes size) :
      (actual p).vertices.elements.map (labels p).forward=(selfcoreIndependentSizeOuterListing sizes vertices size).elements :=
    selfcore_independent_roster_WHOLE_native_common_ENTIRE_listing_order vertices point mark sizes size p
  have backwards : (selfcoreIndependentSizeOuterListing sizes vertices size).elements.map (labels second).backward=(actual second).vertices.elements := by
    have moved := congrArg (List.map (labels second).backward) (order second)
    have cancelled : ((actual second).vertices.elements.map (labels second).forward).map (labels second).backward=(actual second).vertices.elements := by
      exact (List.map_map (f := (labels second).forward) (g := (labels second).backward) (l := (actual second).vertices.elements)).trans
        ((List.map_congr_left (fun a _ => (labels second).left_inverse a)).trans (List.map_id _))
    exact moved.symm.trans cancelled
  have ordered : (actual first).vertices.elements.map iso.forward=(actual second).vertices.elements := by
    refine (List.map_map (f := (labels first).forward) (g := (labels second).backward) (l := (actual first).vertices.elements)).symm.trans ?_
    exact (congrArg (List.map (labels second).backward) (order first)).trans backwards
  let ready (p : SelfcoreIndependentRosterWholePayload vertices point mark sizes size) :=
    selfcore_literal_WHOLE_actual_chain_AND_outer_extraction_ready (levels p) (state p) (code p) size (primitive p) (matrix p) p.snd.property.2 fat
  let least (p : SelfcoreIndependentRosterWholePayload vertices point mark sizes size) :=
    selfcore_whole_canonical_terminal_seed_ENTIRE_least_node (levels p) (state p) (code p) size (primitive p) (matrix p) p.snd.property.1 fat
  have extracted := selfcore_original_ancestor_ENTIRE_M_roster_ordered_whole_iso_transport
    (actual first) (actual second) (ready first).2.1 (ready second).2.1 iso roots ordered
    (wholeMark first) (wholeMark second) rfl rfl marksPin (terminal first) (terminal second)
    (least first) (least second) (frame first) (frame second) rfl rfl
  have recovered (p : SelfcoreIndependentRosterWholePayload vertices point mark sizes size) :=
    selfcore_WHOLE_independent_original_canonical_M_schedule_recovered (levels p) (state p) (code p) size (primitive p) (matrix p)
      p.snd.property.1 p.snd.property.2 fat
  exact (recovered first).symm.trans (extracted.2.trans (recovered second))
theorem selfcore_independent_roster_WHOLE_graph_map_ENTIRE_payload_injective {C : Type}
    (vertices : FiniteListing C) (point mark : C) (sizes : List Nat) (size : Nat)
    (fat : ∃ a : C,a≠mark) :
    Function.Injective (selfcoreIndependentRosterWholeGraphMap vertices point mark sizes size) := by
  intro first second same
  have rosters := selfcore_independent_M_primitive_roster_assemble_injective sizes
    (selfcore_independent_roster_WHOLE_graph_equality_recovers_ENTIRE_literal_M_roster vertices point mark sizes size fat first second same)
  rcases first with ⟨firstRoster,firstPayload⟩
  rcases second with ⟨secondRoster,secondPayload⟩
  change firstRoster=secondRoster at rosters
  cases rosters
  let labels := selfcoreIndependentRosterWholeStockLabels (C := C) sizes firstRoster size
  have relations := congrArg Subtype.val same
  have fixed : selfcoreIndependentReturnedWholeGraphMap vertices point mark
      (selfcoreIndependentMPrimitiveRosterAssemble sizes firstRoster) size firstPayload.val=
    selfcoreIndependentReturnedWholeGraphMap vertices point mark
      (selfcoreIndependentMPrimitiveRosterAssemble sizes firstRoster) size secondPayload.val := by
    apply Subtype.ext
    funext a b
    have edge := congrFun (congrFun relations (labels.forward a)) (labels.forward b)
    change transportedRelation labels (selfcoreIndependentReturnedWholeGraphMap vertices point mark
      (selfcoreIndependentMPrimitiveRosterAssemble sizes firstRoster) size firstPayload.val).val (labels.forward a) (labels.forward b)=
      transportedRelation labels (selfcoreIndependentReturnedWholeGraphMap vertices point mark
      (selfcoreIndependentMPrimitiveRosterAssemble sizes firstRoster) size secondPayload.val).val (labels.forward a) (labels.forward b) at edge
    simpa only [transportedRelation,labels.left_inverse] using edge
  have payloads : firstPayload=secondPayload := Subtype.ext
    (selfcore_WHOLE_independent_seed_primitive_tags_M_matrix_graph_map_injective vertices point mark
      (selfcoreIndependentMPrimitiveRosterAssemble sizes firstRoster) size fixed)
  cases payloads
  rfl
end ReducibleFlow.Formal

-- FR374: genuine common-frame extraction has the prescribed stock parameters and seed coordinates.
namespace ReducibleFlow.Formal
open Classical

def selfcoreOwnerPopulationAdvance (size : Nat) (population : Nat → Nat) : Nat → Nat
  | 0 => size+1
  | k+1 => population k

def selfcoreSizeChainOwnerPopulation : List Nat → (Nat → Nat) → Nat → Nat
  | [],population => population
  | size::remaining,population => selfcoreSizeChainOwnerPopulation remaining (selfcoreOwnerPopulationAdvance size population)

theorem selfcore_size_chain_owner_population_append (first second : List Nat) (population : Nat → Nat) :
    selfcoreSizeChainOwnerPopulation (first++second) population=
      selfcoreSizeChainOwnerPopulation second (selfcoreSizeChainOwnerPopulation first population) := by
  induction first generalizing population with
  | nil => rfl
  | cons size remaining ih => exact ih _

theorem selfcore_size_chain_owner_population_ENTIRE_size_vector_recovered
    (first second : List Nat) (population newPopulation : Nat → Nat)
    (lengths : first.length=second.length)
    (same : selfcoreSizeChainOwnerPopulation first population=selfcoreSizeChainOwnerPopulation second newPopulation) :
    first=second ∧ population=newPopulation := by
  rcases List.eq_nil_or_concat first with empty | ⟨remaining,size,firstEq⟩
  · cases empty
    have empty : second=[] := List.eq_nil_of_length_eq_zero (by simpa using lengths.symm)
    cases empty
    exact ⟨rfl,same⟩
  · rw [List.concat_eq_append] at firstEq
    rcases List.eq_nil_or_concat second with empty | ⟨other,newSize,secondEq⟩
    · rw [firstEq,empty] at lengths
      simp at lengths
    · rw [List.concat_eq_append] at secondEq
      have tailLength : remaining.length=other.length := by simpa [firstEq,secondEq] using lengths
      rw [firstEq,secondEq,selfcore_size_chain_owner_population_append,selfcore_size_chain_owner_population_append] at same
      have heads := congrFun same 0
      change size+1=newSize+1 at heads
      have sizes : size=newSize := by omega
      have tails : selfcoreSizeChainOwnerPopulation remaining population=selfcoreSizeChainOwnerPopulation other newPopulation := by
        funext k
        exact congrFun same (k+1)
      obtain ⟨rosters,base⟩ := selfcore_size_chain_owner_population_ENTIRE_size_vector_recovered remaining other population newPopulation tailLength tails
      exact ⟨by rw [firstEq,secondEq,rosters,sizes],base⟩
termination_by first.length
decreasing_by simp [firstEq]

theorem selfcore_owner_population_filter_true {A : Type} (xs : List A) :
    xs.filter (fun _ => true)=xs := List.filter_eq_self.mpr (by intro a member; rfl)

theorem selfcore_owner_population_filter_false {A : Type} (xs : List A) :
    xs.filter (fun _ => false)=[] := List.filter_eq_nil_iff.mpr (by intro a member; simp)

theorem selfcore_independent_size_chain_owner_ENTIRE_population {C : Type}
    (sizes : List Nat) (vertices : FiniteListing C) (owner : C → Nat) (k : Nat) :
    selectionSize (selfcoreIndependentSizeChainListing sizes vertices).elements
      (fun a => selfcoreIndependentSizeChainOwner sizes owner a=k)=
    selfcoreSizeChainOwnerPopulation sizes (fun j => selectionSize vertices.elements (fun a => owner a=j)) k := by
  induction sizes generalizing C vertices owner k with
  | nil => rfl
  | cons size remaining ih =>
    change selectionSize (selfcoreIndependentSizeChainListing remaining (sumListing (finListing (size+1)) vertices)).elements
      (fun a => selfcoreIndependentSizeChainOwner remaining
        (fun b : Sum (Fin (size+1)) C => match b with | .inl _ => 0 | .inr old => owner old+1) a=k)=_
    rw [ih]
    apply congrArg (fun base => selfcoreSizeChainOwnerPopulation remaining base k)
    funext j
    cases j with
    | zero => simp [sumListing,selectionSize,selfcoreOwnerPopulationAdvance,List.filter_map,Function.comp_def,selfcore_owner_population_filter_true,selfcore_owner_population_filter_false,fin_listing_length]
    | succ j =>
      simp only [sumListing,selectionSize,selfcoreOwnerPopulationAdvance,List.filter_append,List.length_append,List.filter_map,List.length_map,Function.comp_def]
      simp only [Nat.zero_ne_add_one,decide_false,selfcore_owner_population_filter_false,List.length_nil,Nat.zero_add]
      apply congrArg List.length
      apply List.filter_congr
      intro a member
      exact decide_eq_decide.mpr (by omega)
theorem selfcore_owner_population_ALL_cells_label_iso {A B : Type}
    (first : FiniteListing A) (second : FiniteListing B) (labels : LabelIso A B)
    (owner : A → Nat) (other : B → Nat) (same : ∀ a,other (labels.forward a)=owner a) (k : Nat) :
    selectionSize first.elements (fun a => owner a=k)=selectionSize second.elements (fun b => other b=k) := by
  let forward (a : {a : A // owner a=k}) : {b : B // other b=k} := ⟨labels.forward a.val,(same a.val).trans a.property⟩
  let backward (b : {b : B // other b=k}) : {a : A // owner a=k} :=
    ⟨labels.backward b.val,(same (labels.backward b.val)).symm.trans ((congrArg other (labels.right_inverse b.val)).trans b.property)⟩
  exact (selection_size_listing first _).symm.trans
    ((bijection_listing_length (subtypeListing first _) (subtypeListing second _) forward backward
      (fun a => Subtype.ext (labels.left_inverse a.val)) (fun b => Subtype.ext (labels.right_inverse b.val))).trans
      (selection_size_listing second _))

theorem selfcore_fixed_physical_chain_owner_ENTIRE_population {C : Type}
    (levels : List SelfcoreLiteralMLevel) (vertices : FiniteListing C) (owner : C → Nat) (k : Nat) :
    selectionSize (selfcoreFixedPhysicalChainListing levels vertices).elements
      (fun a => selfcoreFixedPhysicalChainOwner levels owner a=k)=
    selfcoreSizeChainOwnerPopulation (levels.map SelfcoreLiteralMLevel.size)
      (fun j => selectionSize vertices.elements (fun a => owner a=j)) k := by
  exact (selfcore_owner_population_ALL_cells_label_iso
    (selfcoreFixedPhysicalChainListing levels vertices)
    (selfcoreIndependentSizeChainListing (levels.map SelfcoreLiteralMLevel.size) vertices)
    (selfcoreLiteralRosterIndependentSizeLabels levels C) (selfcoreFixedPhysicalChainOwner levels owner)
    (selfcoreIndependentSizeChainOwner (levels.map SelfcoreLiteralMLevel.size) owner)
    (selfcore_literal_roster_independent_size_ALL_owners levels owner) k).trans
    (selfcore_independent_size_chain_owner_ENTIRE_population _ vertices owner k)

def selfcoreTerminalOwnerPopulation (count : Nat) : Nat → Nat
  | 0 => count
  | _+1 => 0

theorem selfcore_terminal_owner_ENTIRE_population {C : Type} (vertices : FiniteListing C) (k : Nat) :
    selectionSize vertices.elements (fun _ => (0 : Nat)=k)=selfcoreTerminalOwnerPopulation vertices.elements.length k := by
  cases k <;> simp [selectionSize,selfcoreTerminalOwnerPopulation,selfcore_owner_population_filter_true,selfcore_owner_population_filter_false]

theorem selfcore_outer_ordinary_ENTIRE_population (size : Nat) :
    (subtypeListing (finListing (size+2)) (fun q => q≠(⟨1,by omega⟩ : Fin (size+2)))).elements.length=size+1 := by
  have divided := subset_and_complement_size (finListing (size+2)) (fun q => q=(⟨1,by omega⟩ : Fin (size+2)))
  have single : (subtypeListing (finListing (size+2)) (fun q => q=(⟨1,by omega⟩ : Fin (size+2)))).elements.length=1 := by
    exact bijection_listing_length _ unitListing (fun _ => ())
      (fun _ => ⟨⟨1,by omega⟩,rfl⟩) (fun a => Subtype.ext a.property.symm) (fun _ => rfl)
  rw [single,fin_listing_length] at divided
  change 1+(subtypeListing (finListing (size+2)) (fun q => q≠(⟨1,by omega⟩ : Fin (size+2)))).elements.length=size+2 at divided
  omega

theorem selfcore_independent_size_outer_owner_ENTIRE_population {C : Type}
    (sizes : List Nat) (vertices : FiniteListing C) (size k : Nat) :
    selectionSize (selfcoreIndependentSizeOuterListing sizes vertices size).elements
      (fun a => selfcoreIndependentSizeOuterOwner sizes size a=k)=
    selfcoreOwnerPopulationAdvance size (selfcoreSizeChainOwnerPopulation sizes
      (selfcoreTerminalOwnerPopulation vertices.elements.length)) k := by
  cases k with
  | zero =>
    simp only [selfcoreIndependentSizeOuterListing,selfcoreIndependentSizeOuterOwner,sumListing,selectionSize,
      List.filter_append,List.length_append,List.filter_map,List.length_map,Function.comp_def,
      Nat.add_one_ne_zero,decide_false,decide_true,selfcore_owner_population_filter_true,selfcore_owner_population_filter_false,
      List.length_nil,Nat.add_zero,selfcoreOwnerPopulationAdvance]
    exact selfcore_outer_ordinary_ENTIRE_population size
  | succ k =>
    change selectionSize (sumListing _ _).elements _=_
    -- Explicit predicate rewriting avoids competing numeric/classical decisions.
    have raw := selfcore_independent_size_chain_owner_ENTIRE_population sizes vertices (fun _ => 0) k
    have base : (fun j => selectionSize vertices.elements (fun _ => (0 : Nat)=j))=
        selfcoreTerminalOwnerPopulation vertices.elements.length := by
      funext j; exact selfcore_terminal_owner_ENTIRE_population vertices j
    rw [base] at raw
    simp only [selfcoreIndependentSizeOuterListing,selfcoreIndependentSizeOuterOwner,sumListing,selectionSize,
      List.filter_append,List.length_append,List.filter_map,List.length_map,Function.comp_def,
      Nat.zero_ne_add_one,decide_false,selfcore_owner_population_filter_false,List.length_nil,Nat.zero_add,
      selfcoreOwnerPopulationAdvance]
    refine Eq.trans ?_ raw
    unfold selectionSize
    apply congrArg List.length
    apply List.filter_congr
    intro a member
    exact decide_eq_decide.mpr (by omega)
theorem selfcore_fixed_physical_outer_owner_ENTIRE_population {C : Type}
    (levels : List SelfcoreLiteralMLevel) (vertices : FiniteListing C) (size k : Nat) :
    selectionSize (selfcoreFixedPhysicalOuterListing levels vertices size).elements
      (fun a => selfcoreFixedPhysicalOuterOwner levels size a=k)=
    selfcoreOwnerPopulationAdvance size (selfcoreSizeChainOwnerPopulation (levels.map SelfcoreLiteralMLevel.size)
      (selfcoreTerminalOwnerPopulation vertices.elements.length)) k := by
  cases k with
  | zero =>
    change selectionSize (sumListing _ _).elements _=_
    simp only [selfcoreFixedPhysicalOuterListing,selfcoreFixedPhysicalOuterOwner,sumListing,selectionSize,
      List.filter_append,List.length_append,List.filter_map,List.length_map,Function.comp_def,
      Nat.add_one_ne_zero,decide_false,decide_true,selfcore_owner_population_filter_true,selfcore_owner_population_filter_false,
      List.length_nil,Nat.add_zero,selfcoreOwnerPopulationAdvance]
    exact selfcore_outer_ordinary_ENTIRE_population size
  | succ k =>
    change selectionSize (sumListing _ _).elements _=_
    -- Explicit predicate rewriting avoids competing numeric/classical decisions.
    have raw := selfcore_fixed_physical_chain_owner_ENTIRE_population levels vertices (fun _ => 0) k
    have base : (fun j => selectionSize vertices.elements (fun _ => (0 : Nat)=j))=
        selfcoreTerminalOwnerPopulation vertices.elements.length := by
      funext j; exact selfcore_terminal_owner_ENTIRE_population vertices j
    rw [base] at raw
    simp only [selfcoreFixedPhysicalOuterListing,selfcoreFixedPhysicalOuterOwner,sumListing,selectionSize,
      List.filter_append,List.length_append,List.filter_map,List.length_map,Function.comp_def,
      Nat.zero_ne_add_one,decide_false,selfcore_owner_population_filter_false,List.length_nil,Nat.zero_add,
      selfcoreOwnerPopulationAdvance]
    refine Eq.trans ?_ raw
    unfold selectionSize
    apply congrArg List.length
    apply List.filter_congr
    intro a member
    exact decide_eq_decide.mpr (by omega)
theorem selfcore_independent_and_recovered_stock_ENTIRE_parameters {C D : Type}
    (sizes : List Nat) (levels : List SelfcoreLiteralMLevel) (vertices : FiniteListing C) (seedVertices : FiniteListing D)
    (size recoveredSize : Nat)
    (labels : LabelIso (SelfcoreIndependentSizeOuterCarrier sizes C size)
      (SelfcoreFixedPhysicalOuterCarrier levels D recoveredSize))
    (lengths : levels.length=sizes.length)
    (owners : ∀ a,selfcoreFixedPhysicalOuterOwner levels recoveredSize (labels.forward a)=
      selfcoreIndependentSizeOuterOwner sizes size a) :
    levels.map SelfcoreLiteralMLevel.size=sizes ∧ recoveredSize=size ∧ seedVertices.elements.length=vertices.elements.length := by
  have populations : selfcoreOwnerPopulationAdvance size (selfcoreSizeChainOwnerPopulation sizes
        (selfcoreTerminalOwnerPopulation vertices.elements.length))=
      selfcoreOwnerPopulationAdvance recoveredSize (selfcoreSizeChainOwnerPopulation (levels.map SelfcoreLiteralMLevel.size)
        (selfcoreTerminalOwnerPopulation seedVertices.elements.length)) := by
    funext k
    exact (selfcore_independent_size_outer_owner_ENTIRE_population sizes vertices size k).symm.trans
      ((selfcore_owner_population_ALL_cells_label_iso (selfcoreIndependentSizeOuterListing sizes vertices size)
        (selfcoreFixedPhysicalOuterListing levels seedVertices recoveredSize) labels
        (selfcoreIndependentSizeOuterOwner sizes size) (selfcoreFixedPhysicalOuterOwner levels recoveredSize) owners k).trans
        (selfcore_fixed_physical_outer_owner_ENTIRE_population levels seedVertices recoveredSize k))
  have outer := congrFun populations 0
  change size+1=recoveredSize+1 at outer
  have outerSizes : recoveredSize=size := by omega
  have chain : selfcoreSizeChainOwnerPopulation sizes (selfcoreTerminalOwnerPopulation vertices.elements.length)=
      selfcoreSizeChainOwnerPopulation (levels.map SelfcoreLiteralMLevel.size) (selfcoreTerminalOwnerPopulation seedVertices.elements.length) := by
    funext k
    exact congrFun populations (k+1)
  have recovered := selfcore_size_chain_owner_population_ENTIRE_size_vector_recovered sizes
    (levels.map SelfcoreLiteralMLevel.size) (selfcoreTerminalOwnerPopulation vertices.elements.length)
    (selfcoreTerminalOwnerPopulation seedVertices.elements.length) (by simpa using lengths.symm) chain
  exact ⟨recovered.1.symm,outerSizes,(congrFun recovered.2 0).symm⟩
theorem selfcore_original_GENUINE_common_frame_ENTIRE_stock_parameters
    {C : Type} (vertices : FiniteListing C) (mark : C) (sizes : List Nat) (size : Nat) {flag : Bool}
    (frame : SelfcoreChainLabelFrame (selfcoreIndependentSizeOuterRoot sizes C size)
      (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark)) sizes.length flag)
    (owners : ∀ a,(frame.owner a).val=selfcoreIndependentSizeOuterOwner sizes size a)
    (graph : SelfcoreOriginalIndependentFrameGraphs (selfcoreIndependentSizeOuterListing sizes vertices size) frame) :
    let actual := selfcoreOriginalTwoMarkGraphState (selfcoreIndependentSizeOuterListing sizes vertices size)
      (selfcoreIndependentSizeOuterRoot sizes C size) (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark)) graph.val
    let physical := selfcoreOriginalGenuineFiberAncestorFrame (selfcoreIndependentSizeOuterListing sizes vertices size) frame graph
    let terminal := selfcoreOriginalAncestorNode actual physical (sizes.length+1) (by omega) (by omega)
    let loopless := graph.val.property.2.1
    let shape := graph.property.2.1
    let valid := selfcore_original_genuine_frame_graph_ALL_marks_valid (selfcoreIndependentSizeOuterListing sizes vertices size) frame graph
    let m := Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark)
    let marked : actual.marks m := Or.inr rfl
    let marks : ∀ a,actual.marks a → a=actual.header ∨ a=m := fun _ hit => hit
    let least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val :=
      (Classical.choose_spec graph.property.2.2).1
    let finalRegion : physical.region (sizes.length+1)=terminal.region := rfl
    let roster := selfcoreOriginalAncestorNativeMLevels actual valid m marked terminal least physical finalRegion
    let seed := selfcoreOriginalCanonicalCompleteSeed actual loopless shape valid m marked marks terminal least physical finalRegion
    let recoveredSize := (subtypeListing (markedLevelVertices actual)
      (fun q => q≠markedLevelLabel actual actual.header ∧ q≠markedLevelLabel actual m)).elements.length
    roster.map SelfcoreLiteralMLevel.size=sizes ∧ recoveredSize=size ∧ seed.vertices.elements.length=vertices.elements.length := by
  intro actual physical terminal loopless shape valid m marked marks least finalRegion roster seed recoveredSize
  let source := selfcoreOriginalCanonicalCompleteSOURCEFixedPhysicalGraphIso actual loopless shape valid m marked marks terminal least physical finalRegion
  let labels : LabelIso (SelfcoreIndependentSizeOuterCarrier sizes C size)
      (SelfcoreFixedPhysicalOuterCarrier roster seed.carrier recoveredSize) :=
    ⟨source.forward,source.backward,source.left_inverse,source.right_inverse⟩
  have representation := selfcore_original_GENUINE_frame_fiber_ENTIRE_SOURCE_representation
    (selfcoreIndependentSizeOuterListing sizes vertices size) frame graph
  have lengths : roster.length=sizes.length := representation.1.symm
  have ownerPins : ∀ a,selfcoreFixedPhysicalOuterOwner roster recoveredSize (labels.forward a)=
      selfcoreIndependentSizeOuterOwner sizes size a := by
    intro a
    exact (representation.2.1 a).trans (owners a)
  exact selfcore_independent_and_recovered_stock_ENTIRE_parameters sizes roster vertices seed.vertices size recoveredSize labels lengths ownerPins
theorem selfcore_independent_size_chain_owner_ALL_terminal_coordinates {C : Type}
    (sizes : List Nat) (owner : C → Nat) (k : Nat)
    (v : SelfcoreIndependentSizePhysicalChainCarrier sizes C) :
    selfcoreIndependentSizeChainOwner sizes owner v=sizes.length+k ↔
      ∃ a : C,v=selfcoreIndependentSizeSeedEmbedding sizes a ∧ owner a=k := by
  induction sizes generalizing C owner k with
  | nil => simp only [selfcoreIndependentSizeChainOwner,List.length_nil,Nat.zero_add,selfcoreIndependentSizeSeedEmbedding]; exact ⟨fun hit => ⟨v,rfl,hit⟩,fun ⟨a,equal,hit⟩ => equal ▸ hit⟩
  | cons size remaining ih =>
    let nextOwner : Sum (Fin (size+1)) C → Nat := fun b => match b with | .inl _ => 0 | .inr a => owner a+1
    have count : (size::remaining).length+k=remaining.length+(k+1) := by simp only [List.length_cons]; omega
    change selfcoreIndependentSizeChainOwner remaining nextOwner v=(size::remaining).length+k ↔ _
    rw [count]
    refine (ih nextOwner (k+1) v).trans ?_
    constructor
    · rintro ⟨b,coordinate,tag⟩
      cases b with
      | inl q => change 0=k+1 at tag; omega
      | inr a => exact ⟨a,coordinate,by change owner a+1=k+1 at tag; omega⟩
    · rintro ⟨a,coordinate,tag⟩
      exact ⟨Sum.inr a,coordinate,congrArg (fun n => n+1) tag⟩

theorem selfcore_independent_size_seed_embedding_injective (sizes : List Nat) {C : Type} :
    Function.Injective (@selfcoreIndependentSizeSeedEmbedding sizes C) := by
  induction sizes generalizing C with
  | nil => intro a b same; exact same
  | cons size remaining ih => intro a b same; exact Sum.inr.inj (ih same)

theorem selfcore_independent_size_outer_owner_ENTIRE_terminal_stock {C : Type}
    (sizes : List Nat) (size : Nat) (v : SelfcoreIndependentSizeOuterCarrier sizes C size) :
    selfcoreIndependentSizeOuterOwner sizes size v=sizes.length+1 ↔
      ∃ a : C,v=Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes a) := by
  cases v with
  | inl q => simp [selfcoreIndependentSizeOuterOwner]
  | inr b =>
    have terminal := selfcore_independent_size_chain_owner_ALL_terminal_coordinates sizes (fun _ : C => 0) 0 b
    simp only [Nat.add_zero] at terminal
    constructor
    · intro owned
      have body : selfcoreIndependentSizeChainOwner sizes (fun _ : C => 0) b=sizes.length := by
        change selfcoreIndependentSizeChainOwner sizes (fun _ : C => 0) b+1=sizes.length+1 at owned; omega
      obtain ⟨a,coordinate,_⟩ := terminal.mp body
      exact ⟨a,congrArg Sum.inr coordinate⟩
    · rintro ⟨a,coordinate⟩
      have body := terminal.mpr ⟨a,Sum.inr.inj coordinate,trivial⟩
      exact congrArg (fun n => n+1) body

noncomputable def selfcoreIndependentCommonTerminalStockLabels (sizes : List Nat) (C : Type) (size : Nat) :
    LabelIso {v : SelfcoreIndependentSizeOuterCarrier sizes C size // selfcoreIndependentSizeOuterOwner sizes size v=sizes.length+1} C := by
  let forward (v : {v : SelfcoreIndependentSizeOuterCarrier sizes C size // selfcoreIndependentSizeOuterOwner sizes size v=sizes.length+1}) :=
    Classical.choose ((selfcore_independent_size_outer_owner_ENTIRE_terminal_stock sizes size v.val).mp v.property)
  have coordinate (v : {v : SelfcoreIndependentSizeOuterCarrier sizes C size // selfcoreIndependentSizeOuterOwner sizes size v=sizes.length+1}) :
      v.val=Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes (forward v)) :=
    Classical.choose_spec ((selfcore_independent_size_outer_owner_ENTIRE_terminal_stock sizes size v.val).mp v.property)
  let backward (a : C) : {v : SelfcoreIndependentSizeOuterCarrier sizes C size // selfcoreIndependentSizeOuterOwner sizes size v=sizes.length+1} :=
    ⟨Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes a),(selfcore_independent_size_outer_owner_ENTIRE_terminal_stock sizes size _).mpr ⟨a,rfl⟩⟩
  exact ⟨forward,backward,fun v => Subtype.ext (coordinate v).symm,
    fun a => (selfcore_independent_size_seed_embedding_injective sizes) (Sum.inr.inj (coordinate (backward a))).symm⟩
theorem selfcore_original_GENUINE_common_frame_ENTIRE_terminal_stock
    {C : Type} (vertices : FiniteListing C) (mark : C) (sizes : List Nat) (size : Nat) {flag : Bool}
    (frame : SelfcoreChainLabelFrame (selfcoreIndependentSizeOuterRoot sizes C size)
      (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark)) sizes.length flag)
    (owners : ∀ a,(frame.owner a).val=selfcoreIndependentSizeOuterOwner sizes size a)
    (graph : SelfcoreOriginalIndependentFrameGraphs (selfcoreIndependentSizeOuterListing sizes vertices size) frame)
    (v : SelfcoreIndependentSizeOuterCarrier sizes C size) :
    (selfcoreOriginalGenuineFiberAncestorFrame (selfcoreIndependentSizeOuterListing sizes vertices size) frame graph).region (sizes.length+1) v ↔
      ∃ a : C,v=Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes a) := by
  let actual := selfcoreOriginalTwoMarkGraphState (selfcoreIndependentSizeOuterListing sizes vertices size)
    (selfcoreIndependentSizeOuterRoot sizes C size) (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark)) graph.val
  let physical := selfcoreOriginalGenuineFiberAncestorFrame (selfcoreIndependentSizeOuterListing sizes vertices size) frame graph
  have physicalSpec := Classical.choose_spec graph.property.2.2
  have region := tower_physical_owner_region_iff actual physical v (sizes.length+1) (by omega)
  have owned : (towerPhysicalStratumOwner actual physical v).val=selfcoreIndependentSizeOuterOwner sizes size v :=
    (congrArg Fin.val (physicalSpec.2.1 v)).trans (owners v)
  have bounded : selfcoreIndependentSizeOuterOwner sizes size v≤sizes.length+1 := by
    have bound := (frame.owner v).isLt
    rw [owners v] at bound
    omega
  have population := selfcore_independent_size_outer_owner_ENTIRE_terminal_stock sizes size v
  exact region.trans ((show sizes.length+1≤(towerPhysicalStratumOwner actual physical v).val ↔
    selfcoreIndependentSizeOuterOwner sizes size v=sizes.length+1 by rw [owned]; omega).trans population)

noncomputable def selfcoreOriginalGenuineCommonTerminalBodyLabels
    {C : Type} (vertices : FiniteListing C) (mark : C) (sizes : List Nat) (size : Nat) {flag : Bool}
    (frame : SelfcoreChainLabelFrame (selfcoreIndependentSizeOuterRoot sizes C size)
      (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark)) sizes.length flag)
    (owners : ∀ a,(frame.owner a).val=selfcoreIndependentSizeOuterOwner sizes size a)
    (graph : SelfcoreOriginalIndependentFrameGraphs (selfcoreIndependentSizeOuterListing sizes vertices size) frame) :
    LabelIso {v : SelfcoreIndependentSizeOuterCarrier sizes C size //
      (selfcoreOriginalGenuineFiberAncestorFrame (selfcoreIndependentSizeOuterListing sizes vertices size) frame graph).region (sizes.length+1) v} C := by
  let forward (v : {v : SelfcoreIndependentSizeOuterCarrier sizes C size //
      (selfcoreOriginalGenuineFiberAncestorFrame (selfcoreIndependentSizeOuterListing sizes vertices size) frame graph).region (sizes.length+1) v}) :=
    Classical.choose ((selfcore_original_GENUINE_common_frame_ENTIRE_terminal_stock vertices mark sizes size frame owners graph v.val).mp v.property)
  have coordinate (v : {v : SelfcoreIndependentSizeOuterCarrier sizes C size //
      (selfcoreOriginalGenuineFiberAncestorFrame (selfcoreIndependentSizeOuterListing sizes vertices size) frame graph).region (sizes.length+1) v}) :
      v.val=Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes (forward v)) :=
    Classical.choose_spec ((selfcore_original_GENUINE_common_frame_ENTIRE_terminal_stock vertices mark sizes size frame owners graph v.val).mp v.property)
  let backward (a : C) : {v : SelfcoreIndependentSizeOuterCarrier sizes C size //
      (selfcoreOriginalGenuineFiberAncestorFrame (selfcoreIndependentSizeOuterListing sizes vertices size) frame graph).region (sizes.length+1) v} :=
    ⟨Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes a),
      (selfcore_original_GENUINE_common_frame_ENTIRE_terminal_stock vertices mark sizes size frame owners graph _).mpr ⟨a,rfl⟩⟩
  exact ⟨forward,backward,fun v => Subtype.ext (coordinate v).symm,
    fun a => (selfcore_independent_size_seed_embedding_injective sizes) (Sum.inr.inj (coordinate (backward a))).symm⟩

theorem selfcore_original_GENUINE_common_terminal_body_ALL_forward_coordinates
    {C : Type} (vertices : FiniteListing C) (mark : C) (sizes : List Nat) (size : Nat) {flag : Bool}
    (frame : SelfcoreChainLabelFrame (selfcoreIndependentSizeOuterRoot sizes C size)
      (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark)) sizes.length flag)
    (owners : ∀ a,(frame.owner a).val=selfcoreIndependentSizeOuterOwner sizes size a)
    (graph : SelfcoreOriginalIndependentFrameGraphs (selfcoreIndependentSizeOuterListing sizes vertices size) frame)
    (v : {v : SelfcoreIndependentSizeOuterCarrier sizes C size //
      (selfcoreOriginalGenuineFiberAncestorFrame (selfcoreIndependentSizeOuterListing sizes vertices size) frame graph).region (sizes.length+1) v}) :
    v.val=Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes
      ((selfcoreOriginalGenuineCommonTerminalBodyLabels vertices mark sizes size frame owners graph).forward v)) :=
  Classical.choose_spec ((selfcore_original_GENUINE_common_frame_ENTIRE_terminal_stock vertices mark sizes size frame owners graph v.val).mp v.property)

theorem selfcore_original_GENUINE_common_terminal_body_ALL_backward_coordinates
    {C : Type} (vertices : FiniteListing C) (mark : C) (sizes : List Nat) (size : Nat) {flag : Bool}
    (frame : SelfcoreChainLabelFrame (selfcoreIndependentSizeOuterRoot sizes C size)
      (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark)) sizes.length flag)
    (owners : ∀ a,(frame.owner a).val=selfcoreIndependentSizeOuterOwner sizes size a)
    (graph : SelfcoreOriginalIndependentFrameGraphs (selfcoreIndependentSizeOuterListing sizes vertices size) frame) (a : C) :
    ((selfcoreOriginalGenuineCommonTerminalBodyLabels vertices mark sizes size frame owners graph).backward a).val=
      Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes a) := rfl
theorem selfcore_independent_size_chain_last_entries_seed (sizes : List Nat) {C : Type}
    (entries : Nat → C) (n : Nat) :
    selfcoreIndependentSizeChainEntries sizes entries (sizes.length+n)=
      selfcoreIndependentSizeSeedEmbedding sizes (entries n) := by
  induction sizes generalizing C entries n with
  | nil => simp only [selfcoreIndependentSizeChainEntries,List.length_nil,Nat.zero_add,selfcoreIndependentSizeSeedEmbedding]; rfl
  | cons size remaining ih =>
    let next : Nat → Sum (Fin (size+1)) C := fun j => if j=0 then Sum.inl ⟨0,by omega⟩ else Sum.inr (entries (j-1))
    change selfcoreIndependentSizeChainEntries remaining next (remaining.length+1+n)=_
    have same : remaining.length+1+n=remaining.length+(n+1) := by omega
    rw [same,ih]
    simp only [next,Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel]
    rfl

theorem selfcore_original_GENUINE_common_frame_ENTIRE_seed_stock_coordinates
    {C : Type} (vertices : FiniteListing C) (point mark : C) (sizes : List Nat) (size : Nat) {flag : Bool}
    (frame : SelfcoreChainLabelFrame (selfcoreIndependentSizeOuterRoot sizes C size)
      (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark)) sizes.length flag)
    (owners : ∀ a,(frame.owner a).val=selfcoreIndependentSizeOuterOwner sizes size a)
    (entries : ∀ i : Fin (sizes.length+2),frame.entry i=selfcoreIndependentSizeOuterEntries sizes point size i.val)
    (graph : SelfcoreOriginalIndependentFrameGraphs (selfcoreIndependentSizeOuterListing sizes vertices size) frame) :
    let actual := selfcoreOriginalTwoMarkGraphState (selfcoreIndependentSizeOuterListing sizes vertices size)
      (selfcoreIndependentSizeOuterRoot sizes C size) (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark)) graph.val
    let physical := selfcoreOriginalGenuineFiberAncestorFrame (selfcoreIndependentSizeOuterListing sizes vertices size) frame graph
    let terminal := selfcoreOriginalAncestorNode actual physical (sizes.length+1) (by omega) (by omega)
    let loopless := graph.val.property.2.1
    let shape := graph.property.2.1
    let valid := selfcore_original_genuine_frame_graph_ALL_marks_valid (selfcoreIndependentSizeOuterListing sizes vertices size) frame graph
    let m := Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark)
    let marked : actual.marks m := Or.inr rfl
    let marks : ∀ a,actual.marks a → a=actual.header ∨ a=m := fun _ hit => hit
    let least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val :=
      (Classical.choose_spec graph.property.2.2).1
    let finalRegion : physical.region (sizes.length+1)=terminal.region := rfl
    let roster := selfcoreOriginalAncestorNativeMLevels actual valid m marked terminal least physical finalRegion
    let seed := selfcoreOriginalCanonicalCompleteSeed actual loopless shape valid m marked marks terminal least physical finalRegion
    let recoveredSize := (subtypeListing (markedLevelVertices actual)
      (fun q => q≠markedLevelLabel actual actual.header ∧ q≠markedLevelLabel actual m)).elements.length
    let source := selfcoreOriginalCanonicalCompleteSOURCEFixedPhysicalGraphIso actual loopless shape valid m marked marks terminal least physical finalRegion
    ∃ labels : LabelIso seed.carrier C,
      (∀ a : seed.carrier,source.backward (Sum.inr (selfcoreFixedPhysicalSeedEmbedding roster a))=
        Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes (labels.forward a))) ∧
      (∀ a : C,source.forward (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes a))=
        Sum.inr (selfcoreFixedPhysicalSeedEmbedding roster (labels.backward a))) ∧
      labels.forward seed.mark=mark ∧ labels.forward seed.point=point := by
  intro actual physical terminal loopless shape valid m marked marks least finalRegion roster seed recoveredSize source
  let seedIso := selfcoreOriginalCanonicalCompleteSeedIso actual loopless shape valid m marked marks terminal least physical finalRegion
  let seedBody := selfcoreReturnIsoWholeBodyLabels seedIso.graph seedIso.fresh
  have representation := selfcore_original_GENUINE_frame_fiber_ENTIRE_SOURCE_representation
    (selfcoreIndependentSizeOuterListing sizes vertices size) frame graph
  have count : roster.length=sizes.length := representation.1.symm
  let terminalLabels := selfcoreOriginalGenuineCommonTerminalBodyLabels vertices mark sizes size frame owners graph
  let castLabels : LabelIso {v : actual.carrier // physical.region (roster.length+1) v}
      {v : actual.carrier // physical.region (sizes.length+1) v} :=
    ⟨fun a => ⟨a.val,Eq.mp (congrArg (fun n => physical.region (n+1) a.val) count) a.property⟩,
      fun a => ⟨a.val,Eq.mpr (congrArg (fun n => physical.region (n+1) a.val) count) a.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  let labels : LabelIso seed.carrier C := (seedBody.symm.trans castLabels).trans terminalLabels
  have coordinates (a : seed.carrier) : source.backward (Sum.inr (selfcoreFixedPhysicalSeedEmbedding roster a))=
      Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes (labels.forward a)) := by
    have back := selfcore_original_COMPLETE_SOURCE_ALL_terminal_region_backward_coordinates actual loopless shape valid m marked marks terminal least physical finalRegion a
    have physicalCoordinates := selfcore_original_GENUINE_common_terminal_body_ALL_forward_coordinates vertices mark sizes size frame owners graph
      (castLabels.forward (seedBody.backward a))
    exact back.trans physicalCoordinates
  have forwardCoordinates (a : C) : source.forward (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes a))=
      Sum.inr (selfcoreFixedPhysicalSeedEmbedding roster (labels.backward a)) := by
    have back := coordinates (labels.backward a)
    have restored := congrArg (fun b : C => (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes b) : SelfcoreIndependentSizeOuterCarrier sizes C size)) (labels.right_inverse a)
    exact (congrArg source.forward (back.trans restored)).symm.trans (source.right_inverse _)
  refine ⟨labels,coordinates,forwardCoordinates,?_,?_⟩
  · have pins := selfcore_original_COMPLETE_SOURCE_fixed_graph_actual_header_AND_mark actual loopless shape valid m marked marks terminal least physical finalRegion
    have back : source.backward (Sum.inr (selfcoreFixedPhysicalSeedEmbedding roster seed.mark))=m :=
      (congrArg source.backward pins.2).symm.trans (source.left_inverse m)
    have markedCoordinate := back.symm.trans (coordinates seed.mark)
    exact selfcore_independent_size_seed_embedding_injective sizes (Sum.inr.inj markedCoordinate).symm
  · let last : Fin (sizes.length+2) := ⟨sizes.length+1,by omega⟩
    have framePoint : frame.entry last=Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes point) :=
      (entries last).trans (congrArg Sum.inr (selfcore_independent_size_chain_last_entries_seed sizes (fun _ => point) 0))
    have fixedPoint : selfcoreFixedPhysicalOuterEntries roster seed.point recoveredSize last.val=
        Sum.inr (selfcoreFixedPhysicalSeedEmbedding roster seed.point) := by
      have native := selfcore_fixed_physical_chain_last_entries_seed roster (fun _ => seed.point) 0
      have position : last.val=roster.length+1 := by change sizes.length+1=roster.length+1; omega
      exact (congrArg (selfcoreFixedPhysicalOuterEntries roster seed.point recoveredSize) position).trans (congrArg Sum.inr native)
    have written : source.forward (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes point))=
        Sum.inr (selfcoreFixedPhysicalSeedEmbedding roster seed.point) :=
      (congrArg source.forward framePoint).symm.trans ((representation.2.2.1 last).trans fixedPoint)
    have back : source.backward (Sum.inr (selfcoreFixedPhysicalSeedEmbedding roster seed.point))=
        Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes point) :=
      (congrArg source.backward written).symm.trans (source.left_inverse _)
    exact selfcore_independent_size_seed_embedding_injective sizes
      (Sum.inr.inj (back.symm.trans (coordinates seed.point))).symm
end ReducibleFlow.Formal

-- FR375: genuine original owner-fiber words through complete SOURCE, both directions.
namespace ReducibleFlow.Formal
open Classical

theorem selfcore_original_quotient_ENTIRE_singleton_entry_word
    (state : MarkedStrongState.{0}) (P : MarkedLevelVertex state → Prop)
    (singleton : ∀ q,P q → ∀ a,markedLevelLabel state a=q → a=markedLevelEntry state q) :
    (subtypeListing (markedLevelVertices state) P).elements.map (fun q => markedLevelEntry state q.val)=
      state.vertices.elements.filter (fun a => decide (P (markedLevelLabel state a))) := by
  have values := congrArg (List.map (markedLevelEntry state)) (subtype_listing_values (markedLevelVertices state) P)
  rw [List.map_map] at values
  refine values.trans ?_
  change ((uniqueList (state.vertices.elements.map (markedLevelLabel state))).filter (fun q => decide (P q))).map (markedLevelEntry state)=_
  rw [← selfcore_ordered_uniqueList_filter_source_word]
  have filters := selfcore_ordered_filter_map_bool (markedLevelLabel state)
    (fun a => decide (P (markedLevelLabel state a))) (fun q => decide (P q)) (fun _ => rfl) state.vertices.elements
  rw [filters]
  have injective : ∀ {a b : MarkedLevelVertex state},markedLevelEntry state a=markedLevelEntry state b → a=b := by
    intro a b same
    exact (marked_level_entry_spec state a).1.symm.trans ((congrArg (markedLevelLabel state) same).trans (marked_level_entry_spec state b).1)
  rw [selfcore_ordered_uniqueList_map (fun q => markedLevelEntry state q) injective,List.map_map]
  simp only [Function.comp_def]
  have raw : (state.vertices.elements.filter (fun a => decide (P (markedLevelLabel state a)))).map
      (fun a => markedLevelEntry state (markedLevelLabel state a))=
      state.vertices.elements.filter (fun a => decide (P (markedLevelLabel state a))) := by
    calc
      _ = (state.vertices.elements.filter (fun a => decide (P (markedLevelLabel state a)))).map id := by
        apply List.map_congr_left
        intro a member
        exact (singleton _ (of_decide_eq_true (List.mem_filter.mp member).2) a rfl).symm
      _ = _ := List.map_id _
  rw [raw]
  exact uniqueList_eq_of_nodup (state.vertices.nodup.sublist List.filter_sublist)

section
variable (state : MarkedStrongState.{0}) (shape : CoreSelfcoreShape state)
  (m : state.carrier) (marked : state.marks m)
  (marks : ∀ a,state.marks a → a=state.header ∨ a=m)
  (terminal : OriginalTowerReturnNode state)
  (least : OriginalLeastFatMarkNode state m terminal.region terminal.entry.val)
  {depth : Nat} (frame : TowerPhysicalAncestorFrame state depth)
  (finalRegion : frame.region depth=terminal.region)

include shape marked marks least finalRegion in
theorem selfcore_original_outer_A_ENTIRE_ordinary_owner_word :
    (subtypeListing (markedLevelVertices state)
      (fun q => q≠markedLevelLabel state state.header ∧ q≠markedLevelLabel state m)).elements.map
        (fun q => markedLevelEntry state q.val)=
    state.vertices.elements.filter (fun a => decide ((towerPhysicalStratumOwner state frame a).val=0 ∧ a≠frame.header 0)) := by
  have word := selfcore_original_quotient_ENTIRE_singleton_entry_word state
    (fun q => q≠markedLevelLabel state state.header ∧ q≠markedLevelLabel state m)
    (fun q selected => selfcore_original_outer_A_ALL_other_cells_singleton state shape m marked marks terminal least frame finalRegion q selected.2)
  refine word.trans (List.filter_congr ?_)
  intro a _
  apply decide_eq_decide.mpr
  have region := selfcore_original_outer_A_FULL_child_region_exact state m terminal least frame finalRegion
  have positive := selfcore_original_terminal_complete_frame_depth_positive state terminal frame finalRegion
  have inside := tower_physical_owner_region_iff state frame a 1 (by omega)
  have bounded := (towerPhysicalStratumOwner state frame a).isLt
  have root := marked_level_root_fiber state a
  have cell : markedLevelLabel state a=markedLevelLabel state m ↔ frame.region 1 a := Iff.of_eq (congrFun region a)
  simp only [ne_eq,root,cell,inside,frame.initialHeader]
  constructor
  · rintro ⟨root,cell⟩
    exact ⟨by omega,root⟩
  · rintro ⟨owner,root⟩
    exact ⟨root,by omega⟩

include least finalRegion in
theorem selfcore_original_ancestor_ordinary_ENTIRE_owner_membership
    (i : Nat) (positive : 0<i) (before : i<depth) :
    let node := selfcoreOriginalAncestorNode state frame i positive (by omega)
    let q := selfcoreOriginalAncestorSelectedChild state m terminal least frame finalRegion i positive before
    ∀ a : {v : state.carrier // frame.region i v},
      (markedLevelLabel (node.returnState state) (some a)≠markedLevelLabel (node.returnState state) (node.returnState state).header ∧
       markedLevelLabel (node.returnState state) (some a)≠q ∧
       markedLevelLabel (node.returnState state) (some a)≠markedLevelLabel (node.returnState state) none) ↔
      (towerPhysicalStratumOwner state frame a.val).val=i ∧ a.val≠frame.header i := by
  intro node q a
  have root := marked_level_root_fiber (node.returnState state) (some a)
  have fresh := original_tower_return_fresh_fiber state node (some a)
  have child : markedLevelLabel (node.returnState state) (some a)=q ↔ frame.region (i+1) a.val := by
    have region := selfcore_original_ancestor_selected_child_ENTIRE_next_region state m terminal least frame finalRegion i positive before
    constructor
    · intro selected
      exact (Iff.of_eq (congrFun region a.val)).mp ⟨a,rfl,selected⟩
    · intro member
      obtain ⟨b,same,selected⟩ := (Iff.of_eq (congrFun region a.val)).mpr member
      have equal : b=a := Subtype.ext same.symm
      exact equal ▸ selected
  have header : (some a : (node.returnState state).carrier)=(node.returnState state).header ↔ a.val=frame.header i := by
    change some a=some (⟨frame.header i,_⟩ : {v : state.carrier // frame.region i v}) ↔ _
    simp only [Option.some.injEq,Subtype.ext_iff]
  have parent := (tower_physical_owner_region_iff state frame a.val i (by omega)).mp a.property
  have next := tower_physical_owner_region_iff state frame a.val (i+1) (by omega)
  constructor
  · rintro ⟨different,outside,_⟩
    have absent : ¬ frame.region (i+1) a.val := fun member => outside (child.mpr member)
    have bound : ¬ i+1≤(towerPhysicalStratumOwner state frame a.val).val := fun member => absent (next.mpr member)
    exact ⟨by omega,fun same => different (root.mpr (header.mpr same))⟩
  · rintro ⟨owner,different⟩
    refine ⟨fun same => different (header.mp (root.mp same)),?_,?_⟩
    · intro selected
      have bound := next.mp (child.mp selected)
      omega
    · intro selected
      have impossible := fresh.mp selected
      cases impossible

include shape marks least finalRegion in
theorem selfcore_original_ancestor_ENTIRE_ordinary_owner_word
    (i : Nat) (positive : 0<i) (before : i<depth) :
    (selfcoreOriginalAncestorOrdinaryBodyWord state m terminal least frame finalRegion i positive before).map
      (Option.map (fun a => a.val))=
    (state.vertices.elements.filter (fun a => decide ((towerPhysicalStratumOwner state frame a).val=i ∧ a≠frame.header i))).map some := by
  let node := selfcoreOriginalAncestorNode state frame i positive (by omega)
  let q := selfcoreOriginalAncestorSelectedChild state m terminal least frame finalRegion i positive before
  let P := fun p : MarkedLevelVertex (node.returnState state) =>
    p≠markedLevelLabel (node.returnState state) (node.returnState state).header ∧ p≠q ∧ p≠markedLevelLabel (node.returnState state) none
  have word := selfcore_original_quotient_ENTIRE_singleton_entry_word (node.returnState state) P
    (fun p selected => selfcore_original_ancestor_ALL_other_cells_singleton state shape m marks terminal least frame finalRegion i positive before p selected.2.1)
  let raw : (node.returnState state).carrier → Option state.carrier := Option.map Subtype.val
  have moved := congrArg (List.map raw) word
  rw [List.map_map] at moved
  have start : (selfcoreOriginalAncestorOrdinaryBodyWord state m terminal least frame finalRegion i positive before).map
      (Option.map (fun a => a.val))=
      (subtypeListing (markedLevelVertices (node.returnState state)) P).elements.map (fun p => raw (markedLevelEntry (node.returnState state) p.val)) := by
    simp only [selfcoreOriginalAncestorOrdinaryBodyWord,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro p _
    change Option.map (fun a : {v : state.carrier // frame.region 1 v} => a.val)
      (Option.map (fun v : {v : state.carrier // frame.region i v} => (⟨v.val,_⟩ : {v : state.carrier // frame.region 1 v}))
        (markedLevelEntry (node.returnState state) p.val))=raw (markedLevelEntry (node.returnState state) p.val)
    cases markedLevelEntry (node.returnState state) p.val <;> rfl
  refine start.trans (moved.trans ?_)
  let keep : Option state.carrier → Bool := fun a => match a with
    | none => false
    | some a => @decide ((towerPhysicalStratumOwner state frame a).val=i ∧ a≠frame.header i) (Classical.propDecidable _)
  have filters := selfcore_ordered_filter_map_bool raw
    (fun a => @decide (P (markedLevelLabel (node.returnState state) a)) (Classical.propDecidable _)) keep (by
      intro a
      cases a with
      | none => simp [P,keep,raw]
      | some a => exact decide_eq_decide.mpr (selfcore_original_ancestor_ordinary_ENTIRE_owner_membership state m terminal least frame finalRegion i positive before a).symm)
    (node.returnState state).vertices.elements
  refine filters.symm.trans ?_
  change (((optionListing (subtypeListing state.vertices (frame.region i))).elements.map raw).filter keep)=_
  rw [selfcore_ordered_option_listing_exact]
  change ((none :: (subtypeListing state.vertices (frame.region i)).elements.map some).map
    (Option.map (fun a : {v : state.carrier // frame.region i v} => a.val))).filter keep=_
  rw [List.map_cons,List.map_map]
  change ((none :: (subtypeListing state.vertices (frame.region i)).elements.map
    (fun a => some a.val)).filter keep)=_
  rw [List.filter_cons]
  change (if false=true then _ else _)=_
  rw [ite_eq_right (by decide : ¬ false=true)]
  have body := selfcore_ordered_filtered_subtype_source_word state.vertices (frame.region i) id
    (fun a => (towerPhysicalStratumOwner state frame a).val=i ∧ a≠frame.header i) (by
      intro a owned
      change (towerPhysicalStratumOwner state frame a).val=i ∧ a≠frame.header i at owned
      apply (tower_physical_owner_region_iff state frame a i (by omega)).mpr
      omega)
  simp only [id_eq,List.map_id] at body
  have lifted := selfcore_ordered_filter_map_bool (some : state.carrier → Option state.carrier)
    (fun a => @decide ((towerPhysicalStratumOwner state frame a).val=i ∧ a≠frame.header i) (Classical.propDecidable _)) keep (fun _ => rfl)
    ((subtypeListing state.vertices (frame.region i)).elements.map Subtype.val)
  rw [List.map_map] at lifted
  refine lifted.trans ((congrArg (List.map some) body).trans ?_)
  apply congrArg (List.map some)
  apply List.filter_congr
  intro a _
  exact decide_eq_decide.mpr Iff.rfl

variable (loopless : Loopless state.relation) (valid : state.AllMarksValid)

include shape marked marks least finalRegion in
theorem selfcore_original_COMPLETE_SOURCE_ENTIRE_outer_owner_forward_word :
    let ordinary := subtypeListing (markedLevelVertices state)
      (fun q => q≠markedLevelLabel state state.header ∧ q≠markedLevelLabel state m)
    let source := selfcoreOriginalCanonicalCompleteSOURCEFixedPhysicalGraphIso state loopless shape valid m marked marks terminal least frame finalRegion
    (state.vertices.elements.filter (fun a => decide ((towerPhysicalStratumOwner state frame a).val=0 ∧ a≠frame.header 0))).map source.forward=
      (finListing ordinary.elements.length).elements.map (fun i =>
        Sum.inl (⟨⟨i.val+2,by have bound := i.isLt; omega⟩,by
          intro same; have values := congrArg Fin.val same; change i.val+2=1 at values; omega⟩ :
          {q : Fin (ordinary.elements.length+2) // q≠⟨1,by omega⟩})) := by
  intro ordinary source
  have raw := selfcore_original_outer_A_ENTIRE_ordinary_owner_word state shape m marked marks terminal least frame finalRegion
  have order := selfcore_original_COMPLETE_SOURCE_outer_ENTIRE_ordinary_pool_forward_order state loopless shape valid m marked marks terminal least frame finalRegion
  have moved := congrArg (List.map source.forward) raw
  rw [List.map_map] at moved
  exact moved.symm.trans order

include shape marked marks least finalRegion in
theorem selfcore_original_COMPLETE_SOURCE_ENTIRE_M_owner_forward_words :
    let levels := selfcoreOriginalAncestorNativeMLevels state valid m marked terminal least frame finalRegion
    let seed := selfcoreOriginalCanonicalCompleteSeed state loopless shape valid m marked marks terminal least frame finalRegion
    let source := selfcoreOriginalCanonicalCompleteSOURCEFixedPhysicalGraphIso state loopless shape valid m marked marks terminal least frame finalRegion
    ∀ (j : Nat) (before : j<levels.length),
      (state.vertices.elements.filter (fun a => decide ((towerPhysicalStratumOwner state frame a).val=levels.length-j ∧ a≠frame.header (levels.length-j)))).map source.forward=
        (selfcoreFixedPhysicalOrdinaryWord levels seed.carrier j).map Sum.inr := by
  intro levels seed source j before
  have count := selfcore_original_ancestor_NATIVE_M_list_exact_WHOLE_length state valid m marked terminal least frame finalRegion
  have positive := selfcore_original_terminal_complete_frame_depth_positive state terminal frame finalRegion
  have bounded : levels.length+1=depth := by dsimp only [levels]; rw [count]; omega
  have raw := selfcore_original_ancestor_ENTIRE_ordinary_owner_word state shape m marks terminal least frame finalRegion
    (levels.length-j) (by omega) (by omega)
  have order := selfcore_original_COMPLETE_SOURCE_ALL_ordinary_stratum_forward_words state loopless shape valid m marked marks terminal least frame finalRegion j before
  have moved := congrArg (List.map (Option.map source.forward)) raw
  simp only [List.map_map,Function.comp_def,Option.map_map,Option.map_some] at moved
  have joined : ((state.vertices.elements.filter (fun a => decide ((towerPhysicalStratumOwner state frame a).val=levels.length-j ∧ a≠frame.header (levels.length-j)))).map source.forward).map some=
      ((selfcoreFixedPhysicalOrdinaryWord levels seed.carrier j).map Sum.inr).map some := by
    rw [List.map_map,List.map_map]
    exact moved.symm.trans order
  exact (List.map_inj_right (fun _ _ same => Option.some.inj same)).mp joined

include shape marked marks least finalRegion in
theorem selfcore_original_COMPLETE_SOURCE_ENTIRE_M_owner_backward_words :
    let levels := selfcoreOriginalAncestorNativeMLevels state valid m marked terminal least frame finalRegion
    let seed := selfcoreOriginalCanonicalCompleteSeed state loopless shape valid m marked marks terminal least frame finalRegion
    let source := selfcoreOriginalCanonicalCompleteSOURCEFixedPhysicalGraphIso state loopless shape valid m marked marks terminal least frame finalRegion
    ∀ (j : Nat) (before : j<levels.length),
      (selfcoreFixedPhysicalOrdinaryWord levels seed.carrier j).map (fun a => source.backward (Sum.inr a))=
        state.vertices.elements.filter (fun a => decide ((towerPhysicalStratumOwner state frame a).val=levels.length-j ∧ a≠frame.header (levels.length-j))) := by
  intro levels seed source j before
  have word := selfcore_original_COMPLETE_SOURCE_ENTIRE_M_owner_forward_words state shape m marked marks terminal least frame finalRegion loopless valid j before
  change (state.vertices.elements.filter (fun a => decide ((towerPhysicalStratumOwner state frame a).val=levels.length-j ∧ a≠frame.header (levels.length-j)))).map source.forward=
    (selfcoreFixedPhysicalOrdinaryWord levels seed.carrier j).map Sum.inr at word
  have moved := congrArg (List.map source.backward) word
  simp only [List.map_map,Function.comp_def,source.left_inverse] at moved
  change (state.vertices.elements.filter (fun a => decide ((towerPhysicalStratumOwner state frame a).val=levels.length-j ∧ a≠frame.header (levels.length-j)))).map id=
    ((selfcoreFixedPhysicalOrdinaryWord levels seed.carrier j).map Sum.inr).map source.backward at moved
  rw [List.map_id] at moved
  let size := (subtypeListing (markedLevelVertices state) (fun q => q≠markedLevelLabel state state.header ∧ q≠markedLevelLabel state m)).elements.length
  let embed : SelfcoreFixedPhysicalChainCarrier levels seed.carrier → SelfcoreFixedPhysicalOuterCarrier levels seed.carrier size := Sum.inr
  exact (List.map_map (f := embed) (g := source.backward) (l := selfcoreFixedPhysicalOrdinaryWord levels seed.carrier j)).symm.trans moved.symm

end
end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical

theorem selfcore_original_GENUINE_frame_fiber_ENTIRE_M_owner_SOURCE_words
    {V : Type} (vertices : FiniteListing V) {h m : V} {depth : Nat} {flag : Bool}
    (frame : SelfcoreChainLabelFrame h m depth flag)
    (graph : SelfcoreOriginalIndependentFrameGraphs vertices frame) :
    let actual := selfcoreOriginalTwoMarkGraphState vertices h m graph.val
    let physical := selfcoreOriginalGenuineFiberAncestorFrame vertices frame graph
    let terminal := selfcoreOriginalAncestorNode actual physical (depth+1) (by omega) (by omega)
    let loopless := graph.val.property.2.1
    let shape := graph.property.2.1
    let valid := selfcore_original_genuine_frame_graph_ALL_marks_valid vertices frame graph
    let marked : actual.marks m := Or.inr rfl
    let marks : ∀ a,actual.marks a → a=actual.header ∨ a=m := fun _ hit => hit
    let least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val :=
      (Classical.choose_spec graph.property.2.2).1
    let finalRegion : physical.region (depth+1)=terminal.region := rfl
    let levels := selfcoreOriginalAncestorNativeMLevels actual valid m marked terminal least physical finalRegion
    let seed := selfcoreOriginalCanonicalCompleteSeed actual loopless shape valid m marked marks terminal least physical finalRegion
    let source := selfcoreOriginalCanonicalCompleteSOURCEFixedPhysicalGraphIso actual loopless shape valid m marked marks terminal least physical finalRegion
    levels.length=depth ∧ ∀ i : Fin depth,
      let word := vertices.elements.filter (fun a => decide ((frame.owner a).val=i.val+1 ∧ a≠frame.entry ⟨i.val+1,by omega⟩))
      word.map source.forward=(selfcoreFixedPhysicalOrdinaryWord levels seed.carrier (depth-1-i.val)).map Sum.inr ∧
      (selfcoreFixedPhysicalOrdinaryWord levels seed.carrier (depth-1-i.val)).map (fun a => source.backward (Sum.inr a))=word := by
  intro actual physical terminal loopless shape valid marked marks least finalRegion levels seed source
  have count := selfcore_original_ancestor_NATIVE_M_list_exact_WHOLE_length actual valid m marked terminal least physical finalRegion
  have length : levels.length=depth := by change _=depth at count; simpa only [Nat.add_sub_cancel] using count
  refine ⟨length,?_⟩
  intro i word
  have bound := i.isLt
  have before : depth-1-i.val<levels.length := by omega
  have index : levels.length-(depth-1-i.val)=i.val+1 := by omega
  have spec := Classical.choose_spec graph.property.2.2
  have words : vertices.elements.filter (fun a => decide ((towerPhysicalStratumOwner actual physical a).val=levels.length-(depth-1-i.val) ∧ a≠physical.header (levels.length-(depth-1-i.val))))=word := by
    apply List.filter_congr
    intro a _
    apply decide_eq_decide.mpr
    rw [index]
    have owner : (towerPhysicalStratumOwner actual physical a).val=(frame.owner a).val := congrArg Fin.val (spec.2.1 a)
    have entry : physical.header (i.val+1)=frame.entry (⟨i.val+1,by omega⟩ : Fin (depth+2)) := spec.2.2 (⟨i.val+1,by omega⟩ : Fin (depth+2))
    exact and_congr (Iff.of_eq (congrArg (fun n => n=i.val+1) owner))
      (Iff.of_eq (congrArg (fun v : V => a≠v) entry))
  have forward := selfcore_original_COMPLETE_SOURCE_ENTIRE_M_owner_forward_words actual shape m marked marks terminal least physical finalRegion loopless valid (depth-1-i.val) before
  have backward := selfcore_original_COMPLETE_SOURCE_ENTIRE_M_owner_backward_words actual shape m marked marks terminal least physical finalRegion loopless valid (depth-1-i.val) before
  change (vertices.elements.filter (fun a => decide ((towerPhysicalStratumOwner actual physical a).val=levels.length-(depth-1-i.val) ∧ a≠physical.header (levels.length-(depth-1-i.val))))).map source.forward=
    (selfcoreFixedPhysicalOrdinaryWord levels seed.carrier (depth-1-i.val)).map Sum.inr at forward
  change (selfcoreFixedPhysicalOrdinaryWord levels seed.carrier (depth-1-i.val)).map (fun a => source.backward (Sum.inr a))=
    vertices.elements.filter (fun a => decide ((towerPhysicalStratumOwner actual physical a).val=levels.length-(depth-1-i.val) ∧ a≠physical.header (levels.length-(depth-1-i.val)))) at backward
  exact ⟨(congrArg (List.map source.forward) words).symm.trans forward,backward.trans words⟩

theorem selfcore_original_GENUINE_frame_fiber_ENTIRE_outer_owner_SOURCE_words
    {V : Type} (vertices : FiniteListing V) {h m : V} {depth : Nat} {flag : Bool}
    (frame : SelfcoreChainLabelFrame h m depth flag)
    (graph : SelfcoreOriginalIndependentFrameGraphs vertices frame) :
    let actual := selfcoreOriginalTwoMarkGraphState vertices h m graph.val
    let physical := selfcoreOriginalGenuineFiberAncestorFrame vertices frame graph
    let terminal := selfcoreOriginalAncestorNode actual physical (depth+1) (by omega) (by omega)
    let loopless := graph.val.property.2.1
    let shape := graph.property.2.1
    let valid := selfcore_original_genuine_frame_graph_ALL_marks_valid vertices frame graph
    let marked : actual.marks m := Or.inr rfl
    let marks : ∀ a,actual.marks a → a=actual.header ∨ a=m := fun _ hit => hit
    let least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val :=
      (Classical.choose_spec graph.property.2.2).1
    let finalRegion : physical.region (depth+1)=terminal.region := rfl
    let levels := selfcoreOriginalAncestorNativeMLevels actual valid m marked terminal least physical finalRegion
    let seed := selfcoreOriginalCanonicalCompleteSeed actual loopless shape valid m marked marks terminal least physical finalRegion
    let size := (subtypeListing (markedLevelVertices actual)
      (fun q => q≠markedLevelLabel actual actual.header ∧ q≠markedLevelLabel actual m)).elements.length
    let source := selfcoreOriginalCanonicalCompleteSOURCEFixedPhysicalGraphIso actual loopless shape valid m marked marks terminal least physical finalRegion
    let original := vertices.elements.filter (fun a => decide ((frame.owner a).val=0 ∧ a≠frame.entry ⟨0,by omega⟩))
    let slots : List (SelfcoreFixedPhysicalOuterCarrier levels seed.carrier size) :=
      (finListing size).elements.map (fun i => Sum.inl (⟨⟨i.val+2,by have bound := i.isLt; omega⟩,by
        intro same; have values := congrArg Fin.val same; change i.val+2=1 at values; omega⟩ :
        {q : Fin (size+2) // q≠⟨1,by omega⟩}))
    original.map source.forward=slots ∧ slots.map source.backward=original := by
  intro actual physical terminal loopless shape valid marked marks least finalRegion levels seed size source original slots
  have spec := Classical.choose_spec graph.property.2.2
  have words : vertices.elements.filter (fun a => decide ((towerPhysicalStratumOwner actual physical a).val=0 ∧ a≠physical.header 0))=original := by
    apply List.filter_congr
    intro a _
    apply decide_eq_decide.mpr
    have owner : (towerPhysicalStratumOwner actual physical a).val=(frame.owner a).val := congrArg Fin.val (spec.2.1 a)
    have entry : physical.header 0=frame.entry (⟨0,by omega⟩ : Fin (depth+2)) := spec.2.2 (⟨0,by omega⟩ : Fin (depth+2))
    exact and_congr (Iff.of_eq (congrArg (fun n => n=0) owner)) (Iff.of_eq (congrArg (fun v : V => a≠v) entry))
  have word := selfcore_original_COMPLETE_SOURCE_ENTIRE_outer_owner_forward_word actual shape m marked marks terminal least physical finalRegion loopless valid
  change (vertices.elements.filter (fun a => decide ((towerPhysicalStratumOwner actual physical a).val=0 ∧ a≠physical.header 0))).map source.forward=slots at word
  have forward := (congrArg (List.map source.forward) words).symm.trans word
  refine ⟨forward,?_⟩
  have moved := congrArg (List.map source.backward) forward
  have flatten := List.map_map (f := source.forward) (g := source.backward) (l := original)
  have collapse : original.map (source.backward ∘ source.forward)=original := by
    calc
      _ = original.map id := List.map_congr_left (fun a _ => source.left_inverse a)
      _ = _ := List.map_id _
  exact moved.symm.trans (flatten.trans collapse)

end ReducibleFlow.Formal

-- FR376: structural normalization of the complete genuine common-carrier SOURCE.
namespace ReducibleFlow.Formal
open Classical

theorem selfcore_independent_size_chain_ENTIRE_terminal_owner_word
    (sizes : List Nat) {C : Type} (vertices : FiniteListing C) (owner : C → Nat)
    (entries : Nat → C) (k : Nat) :
    (selfcoreIndependentSizeChainListing sizes vertices).elements.filter (fun a =>
      @decide (selfcoreIndependentSizeChainOwner sizes owner a=sizes.length+k ∧
        a≠selfcoreIndependentSizeChainEntries sizes entries (sizes.length+k)) (Classical.propDecidable _))=
    (vertices.elements.filter (fun a => @decide (owner a=k ∧ a≠entries k) (Classical.propDecidable _))).map
      (selfcoreIndependentSizeSeedEmbedding sizes) := by
  induction sizes generalizing C k with
  | nil =>
    simp only [selfcoreIndependentSizeChainListing,selfcoreIndependentSizeChainOwner,
      selfcoreIndependentSizeChainEntries,selfcoreIndependentSizeSeedEmbedding,List.length_nil,Nat.zero_add]
    change vertices.elements.filter _=(vertices.elements.filter _).map id
    rw [List.map_id]
    apply List.filter_congr
    intro a _
    exact decide_eq_decide.mpr Iff.rfl
  | cons size remaining ih =>
    let nextOwner : Sum (Fin (size+1)) C → Nat := fun a => match a with
      | .inl _ => 0
      | .inr a => owner a+1
    let nextEntries : Nat → Sum (Fin (size+1)) C := fun j =>
      if j=0 then .inl ⟨0,by omega⟩ else .inr (entries (j-1))
    have step := ih (sumListing (finListing (size+1)) vertices) nextOwner nextEntries (k+1)
    have arity : (size::remaining).length+k=remaining.length+(k+1) := by simp only [List.length_cons]; omega
    change (selfcoreIndependentSizeChainListing remaining (sumListing (finListing (size+1)) vertices)).elements.filter _=_
    have left : (selfcoreIndependentSizeChainListing remaining (sumListing (finListing (size+1)) vertices)).elements.filter
        (fun a => @decide (selfcoreIndependentSizeChainOwner remaining nextOwner a=(size::remaining).length+k ∧
          a≠selfcoreIndependentSizeChainEntries remaining nextEntries ((size::remaining).length+k)) (Classical.propDecidable _))=
      (selfcoreIndependentSizeChainListing remaining (sumListing (finListing (size+1)) vertices)).elements.filter
        (fun a => @decide (selfcoreIndependentSizeChainOwner remaining nextOwner a=remaining.length+(k+1) ∧
          a≠selfcoreIndependentSizeChainEntries remaining nextEntries (remaining.length+(k+1))) (Classical.propDecidable _)) := by
      apply List.filter_congr
      intro a _
      exact decide_eq_decide.mpr (by rw [arity])
    refine left.trans (step.trans ?_)
    have base : (sumListing (finListing (size+1)) vertices).elements.filter
        (fun a => @decide (nextOwner a=k+1 ∧ a≠nextEntries (k+1)) (Classical.propDecidable _))=
      (vertices.elements.filter (fun a => @decide (owner a=k ∧ a≠entries k) (Classical.propDecidable _))).map Sum.inr := by
      change (((finListing (size+1)).elements.map Sum.inl ++ vertices.elements.map Sum.inr).filter _)=_
      rw [List.filter_append,List.filter_map,List.filter_map]
      simp only [Function.comp_def]
      have atom : ((finListing (size+1)).elements.filter
          (fun a => @decide (nextOwner (Sum.inl a)=k+1 ∧ Sum.inl a≠nextEntries (k+1)) (Classical.propDecidable _)))=[] := by
        apply List.filter_eq_nil_iff.mpr
        intro a _
        simp [nextOwner]
      rw [atom,List.map_nil,List.nil_append]
      apply congrArg (List.map Sum.inr)
      apply List.filter_congr
      intro a _
      apply decide_eq_decide.mpr
      simp [nextOwner,nextEntries]
    rw [base,List.map_map]
    rfl

noncomputable def selfcoreIndependentSizeOrdinaryWord :
    (sizes : List Nat) → (C : Type) → Nat → List (SelfcoreIndependentSizePhysicalChainCarrier sizes C)
  | [],_,_ => []
  | size::remaining,C,0 => (finListing size).elements.map (fun j =>
      selfcoreIndependentSizeSeedEmbedding remaining (Sum.inl (⟨j.val+1,by have bound := j.isLt; omega⟩ : Fin (size+1))))
  | _size::remaining,C,j+1 => selfcoreIndependentSizeOrdinaryWord remaining (Sum (Fin (_size+1)) C) j

theorem selfcore_independent_size_chain_ENTIRE_ordinary_owner_words
    (sizes : List Nat) {C : Type} (vertices : FiniteListing C) (owner : C → Nat)
    (entries : Nat → C) : ∀ (j : Nat) (_before : j<sizes.length),
    (selfcoreIndependentSizeChainListing sizes vertices).elements.filter (fun a =>
      @decide (selfcoreIndependentSizeChainOwner sizes owner a=sizes.length-1-j ∧
        a≠selfcoreIndependentSizeChainEntries sizes entries (sizes.length-1-j)) (Classical.propDecidable _))=
      selfcoreIndependentSizeOrdinaryWord sizes C j := by
  induction sizes generalizing C with
  | nil => intro j before; simp at before
  | cons size remaining ih =>
    intro j before
    let nextOwner : Sum (Fin (size+1)) C → Nat := fun a => match a with | .inl _ => 0 | .inr a => owner a+1
    let nextEntries : Nat → Sum (Fin (size+1)) C := fun j =>
      if j=0 then .inl ⟨0,by omega⟩ else .inr (entries (j-1))
    cases j with
    | zero =>
      have step := selfcore_independent_size_chain_ENTIRE_terminal_owner_word remaining
        (sumListing (finListing (size+1)) vertices) nextOwner nextEntries 0
      have index : (size::remaining).length-1-0=remaining.length+0 := by simp
      change (selfcoreIndependentSizeChainListing remaining (sumListing (finListing (size+1)) vertices)).elements.filter _=_
      have left : (selfcoreIndependentSizeChainListing remaining (sumListing (finListing (size+1)) vertices)).elements.filter
          (fun a => @decide (selfcoreIndependentSizeChainOwner remaining nextOwner a=(size::remaining).length-1-0 ∧
            a≠selfcoreIndependentSizeChainEntries remaining nextEntries ((size::remaining).length-1-0)) (Classical.propDecidable _))=
        (selfcoreIndependentSizeChainListing remaining (sumListing (finListing (size+1)) vertices)).elements.filter
          (fun a => @decide (selfcoreIndependentSizeChainOwner remaining nextOwner a=remaining.length+0 ∧
            a≠selfcoreIndependentSizeChainEntries remaining nextEntries (remaining.length+0)) (Classical.propDecidable _)) := by
        apply List.filter_congr
        intro a _
        exact decide_eq_decide.mpr (by rw [index])
      refine left.trans (step.trans ?_)
      have base : (sumListing (finListing (size+1)) vertices).elements.filter
          (fun a => @decide (nextOwner a=0 ∧ a≠nextEntries 0) (Classical.propDecidable _))=
          (finListing size).elements.map (fun j => Sum.inl (⟨j.val+1,by have bound := j.isLt; omega⟩ : Fin (size+1))) := by
        change (((finListing (size+1)).elements.map Sum.inl ++ vertices.elements.map Sum.inr).filter _)=_
        rw [List.filter_append,List.filter_map,List.filter_map]
        simp only [Function.comp_def]
        have old : (vertices.elements.filter (fun a => @decide (nextOwner (Sum.inr a)=0 ∧ Sum.inr a≠nextEntries 0) (Classical.propDecidable _)))=[] := by
          apply List.filter_eq_nil_iff.mpr
          intro a _
          simp [nextOwner]
        rw [old,List.map_nil,List.append_nil]
        have kept : (finListing (size+1)).elements.filter
            (fun a => @decide (nextOwner (Sum.inl a)=0 ∧ Sum.inl a≠nextEntries 0) (Classical.propDecidable _))=
            (List.finRange size).map Fin.succ := by
          change (List.finRange (size+1)).filter _=_
          rw [List.finRange_succ,List.filter_cons,List.filter_map]
          simp only [nextOwner,nextEntries,ite_true,Fin.zero_eta,ne_eq,Sum.inl.injEq,not_true_eq_false,
            true_and,decide_false,Bool.false_eq_true,ite_false]
          simp only [Function.comp_def]
          apply congrArg (List.map Fin.succ)
          apply List.filter_eq_self.mpr
          intro a _
          simp only [decide_eq_true_eq]
          intro same
          have values := congrArg Fin.val same
          change a.val+1=0 at values
          omega
        rw [kept,List.map_map]
        rfl
      rw [base,List.map_map]
      rfl
    | succ j =>
      have tail : j<remaining.length := by simp only [List.length_cons] at before; omega
      have index : (size::remaining).length-1-(j+1)=remaining.length-1-j := by simp only [List.length_cons]; omega
      have step := ih (sumListing (finListing (size+1)) vertices) nextOwner nextEntries j tail
      refine Eq.trans ?_ step
      apply List.filter_congr
      intro a _
      exact decide_eq_decide.mpr (by rw [index]; rfl)

theorem selfcore_independent_size_outer_ENTIRE_M_owner_words
    (sizes : List Nat) {C : Type} (vertices : FiniteListing C) (point : C)
    (size k : Nat) (before : k<sizes.length) :
    (selfcoreIndependentSizeOuterListing sizes vertices size).elements.filter (fun a =>
      @decide (selfcoreIndependentSizeOuterOwner sizes size a=k+1 ∧
        a≠selfcoreIndependentSizeOuterEntries sizes point size (k+1)) (Classical.propDecidable _))=
    (selfcoreIndependentSizeOrdinaryWord sizes C (sizes.length-1-k)).map Sum.inr := by
  change (((subtypeListing (finListing (size+2)) (fun q => q≠(⟨1,by omega⟩ : Fin (size+2)))).elements.map Sum.inl ++
    (selfcoreIndependentSizeChainListing sizes vertices).elements.map Sum.inr).filter _)=_
  rw [List.filter_append,List.filter_map,List.filter_map]
  simp only [Function.comp_def]
  have atoms : ((subtypeListing (finListing (size+2)) (fun q => q≠(⟨1,by omega⟩ : Fin (size+2)))).elements.filter
    (fun a => @decide (selfcoreIndependentSizeOuterOwner sizes (C := C) size (Sum.inl a)=k+1 ∧
      Sum.inl a≠selfcoreIndependentSizeOuterEntries sizes point size (k+1)) (Classical.propDecidable _)))=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro a _
    simp [selfcoreIndependentSizeOuterOwner]
  rw [atoms,List.map_nil,List.nil_append]
  apply congrArg (List.map Sum.inr)
  have word := selfcore_independent_size_chain_ENTIRE_ordinary_owner_words sizes vertices
    (fun _ => 0) (fun _ => point) (sizes.length-1-k) (by omega)
  refine Eq.trans ?_ word
  apply List.filter_congr
  intro a _
  apply decide_eq_decide.mpr
  have index : sizes.length-1-(sizes.length-1-k)=k := by omega
  rw [index]
  change (selfcoreIndependentSizeChainOwner sizes (fun _ : C => 0) a+1=k+1 ∧
    Sum.inr a≠(Sum.inr (selfcoreIndependentSizeChainEntries sizes (fun _ => point) k) : SelfcoreIndependentSizeOuterCarrier sizes C size)) ↔
    (selfcoreIndependentSizeChainOwner sizes (fun _ : C => 0) a=k ∧ a≠selfcoreIndependentSizeChainEntries sizes (fun _ => point) k)
  simp only [Nat.add_right_cancel_iff,ne_eq,Sum.inr.injEq]

theorem selfcore_literal_roster_independent_size_ENTIRE_ordinary_words
    (levels : List SelfcoreLiteralMLevel) (C : Type) (j : Nat) :
    (selfcoreFixedPhysicalOrdinaryWord levels C j).map
      (selfcoreLiteralRosterIndependentSizeLabels levels C).forward=
      selfcoreIndependentSizeOrdinaryWord (levels.map SelfcoreLiteralMLevel.size) C j := by
  induction levels generalizing C j with
  | nil => rfl
  | cons level remaining ih =>
    cases j with
    | zero =>
      simp only [selfcoreFixedPhysicalOrdinaryWord]
      change ((finListing level.size).elements.map (fun j => selfcoreFixedPhysicalSeedEmbedding remaining
        (Sum.inl (⟨j.val+1,by have bound := j.isLt; omega⟩ : Fin (level.size+1))))).map
        (selfcoreLiteralRosterIndependentSizeLabels remaining (Sum (Fin (level.size+1)) C)).forward=_
      rw [List.map_map]
      apply List.map_congr_left
      intro a _
      exact selfcore_literal_roster_independent_size_ALL_seed_coordinates remaining _
    | succ j => exact ih (Sum (Fin (level.size+1)) C) j

theorem selfcore_literal_roster_size_cast_ENTIRE_ordinary_words
    (levels : List SelfcoreLiteralMLevel) (sizes : List Nat)
    (same : levels.map SelfcoreLiteralMLevel.size=sizes) (C : Type) (j : Nat) :
    (selfcoreFixedPhysicalOrdinaryWord levels C j).map
      (((same ▸ selfcoreLiteralRosterIndependentSizeLabels levels C) :
        LabelIso (SelfcoreFixedPhysicalChainCarrier levels C) (SelfcoreIndependentSizePhysicalChainCarrier sizes C)).forward)=
      selfcoreIndependentSizeOrdinaryWord sizes C j := by
  cases same
  exact selfcore_literal_roster_independent_size_ENTIRE_ordinary_words levels C j

noncomputable def selfcoreRecoveredIndependentSizeChainLabels
    (levels : List SelfcoreLiteralMLevel) (sizes : List Nat)
    (same : levels.map SelfcoreLiteralMLevel.size=sizes) {C D : Type} (labels : LabelIso C D) :
    LabelIso (SelfcoreFixedPhysicalChainCarrier levels C) (SelfcoreIndependentSizePhysicalChainCarrier sizes D) :=
  (selfcoreFixedPhysicalChainSeedRelabel levels labels).trans
    ((same ▸ selfcoreLiteralRosterIndependentSizeLabels levels D) :
      LabelIso (SelfcoreFixedPhysicalChainCarrier levels D) (SelfcoreIndependentSizePhysicalChainCarrier sizes D))

theorem selfcore_recovered_independent_size_chain_ENTIRE_ordinary_words
    (levels : List SelfcoreLiteralMLevel) (sizes : List Nat)
    (same : levels.map SelfcoreLiteralMLevel.size=sizes) {C D : Type} (labels : LabelIso C D) (j : Nat) :
    (selfcoreFixedPhysicalOrdinaryWord levels C j).map
      (selfcoreRecoveredIndependentSizeChainLabels levels sizes same labels).forward=
      selfcoreIndependentSizeOrdinaryWord sizes D j := by
  change (selfcoreFixedPhysicalOrdinaryWord levels C j).map
    (((same ▸ selfcoreLiteralRosterIndependentSizeLabels levels D) :
      LabelIso (SelfcoreFixedPhysicalChainCarrier levels D) (SelfcoreIndependentSizePhysicalChainCarrier sizes D)).forward ∘
      (selfcoreFixedPhysicalChainSeedRelabel levels labels).forward)=_
  rw [← List.map_map,selfcore_fixed_physical_ordinary_word_ALL_seed_relabel]
  exact selfcore_literal_roster_size_cast_ENTIRE_ordinary_words levels sizes same D j

theorem selfcore_original_GENUINE_common_frame_ENTIRE_M_slot_SOURCE_coordinates
    {C : Type} (vertices : FiniteListing C) (point mark : C) (sizes : List Nat) (size : Nat) {flag : Bool}
    (frame : SelfcoreChainLabelFrame (selfcoreIndependentSizeOuterRoot sizes C size)
      (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark)) sizes.length flag)
    (owners : ∀ a,(frame.owner a).val=selfcoreIndependentSizeOuterOwner sizes size a)
    (entries : ∀ i : Fin (sizes.length+2),frame.entry i=selfcoreIndependentSizeOuterEntries sizes point size i.val)
    (graph : SelfcoreOriginalIndependentFrameGraphs (selfcoreIndependentSizeOuterListing sizes vertices size) frame) :
    let actual := selfcoreOriginalTwoMarkGraphState (selfcoreIndependentSizeOuterListing sizes vertices size)
      (selfcoreIndependentSizeOuterRoot sizes C size) (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark)) graph.val
    let physical := selfcoreOriginalGenuineFiberAncestorFrame (selfcoreIndependentSizeOuterListing sizes vertices size) frame graph
    let terminal := selfcoreOriginalAncestorNode actual physical (sizes.length+1) (by omega) (by omega)
    let loopless := graph.val.property.2.1
    let shape := graph.property.2.1
    let valid := selfcore_original_genuine_frame_graph_ALL_marks_valid (selfcoreIndependentSizeOuterListing sizes vertices size) frame graph
    let m := Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark)
    let marked : actual.marks m := Or.inr rfl
    let marks : ∀ a,actual.marks a → a=actual.header ∨ a=m := fun _ hit => hit
    let least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val :=
      (Classical.choose_spec graph.property.2.2).1
    let finalRegion : physical.region (sizes.length+1)=terminal.region := rfl
    let roster := selfcoreOriginalAncestorNativeMLevels actual valid m marked terminal least physical finalRegion
    let seed := selfcoreOriginalCanonicalCompleteSeed actual loopless shape valid m marked marks terminal least physical finalRegion
    let source := selfcoreOriginalCanonicalCompleteSOURCEFixedPhysicalGraphIso actual loopless shape valid m marked marks terminal least physical finalRegion
    ∃ same : roster.map SelfcoreLiteralMLevel.size=sizes,
      ∀ labels : LabelIso seed.carrier C, ∀ i : Fin sizes.length,
      ∀ a ∈ selfcoreFixedPhysicalOrdinaryWord roster seed.carrier (sizes.length-1-i.val),
        source.backward (Sum.inr a)=
          Sum.inr ((selfcoreRecoveredIndependentSizeChainLabels roster sizes same labels).forward a) ∧
        source.forward (Sum.inr ((selfcoreRecoveredIndependentSizeChainLabels roster sizes same labels).forward a))=Sum.inr a := by
  intro actual physical terminal loopless shape valid m marked marks least finalRegion roster seed source
  have parameters := selfcore_original_GENUINE_common_frame_ENTIRE_stock_parameters vertices mark sizes size frame owners graph
  have same : roster.map SelfcoreLiteralMLevel.size=sizes := parameters.1
  refine ⟨same,?_⟩
  intro labels i a member
  have words := selfcore_original_GENUINE_frame_fiber_ENTIRE_M_owner_SOURCE_words
    (selfcoreIndependentSizeOuterListing sizes vertices size) frame graph
  have back := (words.2 i).2
  have raw : (selfcoreIndependentSizeOuterListing sizes vertices size).elements.filter
      (fun a => decide ((frame.owner a).val=i.val+1 ∧ a≠frame.entry (⟨i.val+1,by omega⟩ : Fin (sizes.length+2))))=
    (selfcoreIndependentSizeOrdinaryWord sizes C (sizes.length-1-i.val)).map Sum.inr := by
    refine Eq.trans ?_ (selfcore_independent_size_outer_ENTIRE_M_owner_words sizes vertices point size i.val i.isLt)
    apply List.filter_congr
    intro v _
    apply decide_eq_decide.mpr
    rw [owners v,entries (⟨i.val+1,by omega⟩ : Fin (sizes.length+2))]
  have normalized := selfcore_recovered_independent_size_chain_ENTIRE_ordinary_words roster sizes same labels (sizes.length-1-i.val)
  have exactWords : (selfcoreFixedPhysicalOrdinaryWord roster seed.carrier (sizes.length-1-i.val)).map
      (fun a => source.backward (Sum.inr a))=
    (selfcoreFixedPhysicalOrdinaryWord roster seed.carrier (sizes.length-1-i.val)).map
      (fun a => Sum.inr ((selfcoreRecoveredIndependentSizeChainLabels roster sizes same labels).forward a)) := by
    refine back.trans (Eq.trans ?_ (raw.trans ((congrArg (List.map Sum.inr) normalized).symm.trans (List.map_map))))
    apply List.filter_congr
    intro v _
    exact decide_eq_decide.mpr Iff.rfl
  have coordinate := (List.map_inj_left.mp exactWords) a member
  refine ⟨coordinate,?_⟩
  exact (congrArg source.forward coordinate).symm.trans (source.right_inverse (Sum.inr a))

theorem selfcore_recovered_independent_size_chain_ALL_seed_coordinates
    (levels : List SelfcoreLiteralMLevel) (sizes : List Nat)
    (same : levels.map SelfcoreLiteralMLevel.size=sizes) {C D : Type} (labels : LabelIso C D) (a : C) :
    (selfcoreRecoveredIndependentSizeChainLabels levels sizes same labels).forward
      (selfcoreFixedPhysicalSeedEmbedding levels a)=selfcoreIndependentSizeSeedEmbedding sizes (labels.forward a) := by
  cases same
  change (selfcoreLiteralRosterIndependentSizeLabels levels D).forward
    ((selfcoreFixedPhysicalChainSeedRelabel levels labels).forward (selfcoreFixedPhysicalSeedEmbedding levels a))=_
  rw [selfcore_fixed_physical_chain_seed_relabel_ALL_seed_coordinates_exact]
  exact selfcore_literal_roster_independent_size_ALL_seed_coordinates levels _

theorem selfcore_recovered_independent_size_chain_ALL_entry_coordinates
    (levels : List SelfcoreLiteralMLevel) (sizes : List Nat)
    (same : levels.map SelfcoreLiteralMLevel.size=sizes) {C D : Type} (labels : LabelIso C D)
    (entries : Nat → C) (i : Nat) :
    (selfcoreRecoveredIndependentSizeChainLabels levels sizes same labels).forward
      (selfcoreFixedPhysicalChainEntries levels entries i)=
    selfcoreIndependentSizeChainEntries sizes (fun j => labels.forward (entries j)) i := by
  cases same
  change (selfcoreLiteralRosterIndependentSizeLabels levels D).forward
    ((selfcoreFixedPhysicalChainSeedRelabel levels labels).forward (selfcoreFixedPhysicalChainEntries levels entries i))=_
  rw [selfcore_fixed_physical_chain_entries_ENTIRE_relabel]
  exact selfcore_literal_roster_independent_size_ALL_entries levels _ i

theorem selfcore_original_GENUINE_common_frame_ENTIRE_inner_stock_SOURCE_normalization
    {C : Type} (vertices : FiniteListing C) (point mark : C) (sizes : List Nat) (size : Nat) {flag : Bool}
    (frame : SelfcoreChainLabelFrame (selfcoreIndependentSizeOuterRoot sizes C size)
      (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark)) sizes.length flag)
    (owners : ∀ a,(frame.owner a).val=selfcoreIndependentSizeOuterOwner sizes size a)
    (entries : ∀ i : Fin (sizes.length+2),frame.entry i=selfcoreIndependentSizeOuterEntries sizes point size i.val)
    (graph : SelfcoreOriginalIndependentFrameGraphs (selfcoreIndependentSizeOuterListing sizes vertices size) frame) :
    let actual := selfcoreOriginalTwoMarkGraphState (selfcoreIndependentSizeOuterListing sizes vertices size)
      (selfcoreIndependentSizeOuterRoot sizes C size) (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark)) graph.val
    let physical := selfcoreOriginalGenuineFiberAncestorFrame (selfcoreIndependentSizeOuterListing sizes vertices size) frame graph
    let terminal := selfcoreOriginalAncestorNode actual physical (sizes.length+1) (by omega) (by omega)
    let loopless := graph.val.property.2.1
    let shape := graph.property.2.1
    let valid := selfcore_original_genuine_frame_graph_ALL_marks_valid (selfcoreIndependentSizeOuterListing sizes vertices size) frame graph
    let m := Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark)
    let marked : actual.marks m := Or.inr rfl
    let marks : ∀ a,actual.marks a → a=actual.header ∨ a=m := fun _ hit => hit
    let least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val :=
      (Classical.choose_spec graph.property.2.2).1
    let finalRegion : physical.region (sizes.length+1)=terminal.region := rfl
    let roster := selfcoreOriginalAncestorNativeMLevels actual valid m marked terminal least physical finalRegion
    let seed := selfcoreOriginalCanonicalCompleteSeed actual loopless shape valid m marked marks terminal least physical finalRegion
    let source := selfcoreOriginalCanonicalCompleteSOURCEFixedPhysicalGraphIso actual loopless shape valid m marked marks terminal least physical finalRegion
    ∃ (same : roster.map SelfcoreLiteralMLevel.size=sizes) (labels : LabelIso seed.carrier C),
      labels.forward seed.mark=mark ∧ labels.forward seed.point=point ∧
      ∀ a : SelfcoreFixedPhysicalChainCarrier roster seed.carrier,
        source.backward (Sum.inr a)=
          Sum.inr ((selfcoreRecoveredIndependentSizeChainLabels roster sizes same labels).forward a) ∧
        source.forward (Sum.inr ((selfcoreRecoveredIndependentSizeChainLabels roster sizes same labels).forward a))=Sum.inr a := by
  intro actual physical terminal loopless shape valid m marked marks least finalRegion roster seed source
  have parameters := selfcore_original_GENUINE_common_frame_ENTIRE_stock_parameters vertices mark sizes size frame owners graph
  have same : roster.map SelfcoreLiteralMLevel.size=sizes := parameters.1
  rcases selfcore_original_GENUINE_common_frame_ENTIRE_seed_stock_coordinates vertices point mark sizes size frame owners entries graph with
    ⟨labels,seedBack,seedForward,markPin,pointPin⟩
  have slots := selfcore_original_GENUINE_common_frame_ENTIRE_M_slot_SOURCE_coordinates vertices point mark sizes size frame owners entries graph
  have length : roster.length=sizes.length := by
    have lengths := congrArg List.length same
    simpa only [List.length_map] using lengths
  have representation := selfcore_original_GENUINE_frame_fiber_ENTIRE_SOURCE_representation
    (selfcoreIndependentSizeOuterListing sizes vertices size) frame graph
  refine ⟨same,labels,markPin,pointPin,?_⟩
  intro a
  have back : source.backward (Sum.inr a)=
      Sum.inr ((selfcoreRecoveredIndependentSizeChainLabels roster sizes same labels).forward a) := by
    rcases selfcore_fixed_physical_chain_ENTIRE_stock_cover roster (fun _ => seed.point) a with
      ⟨c,equal⟩ | ⟨j,before,equal⟩ | ⟨j,before,member⟩
    · rw [equal]
      exact (seedBack c).trans (congrArg Sum.inr
        (selfcore_recovered_independent_size_chain_ALL_seed_coordinates roster sizes same labels c).symm)
    · rw [equal]
      let i : Fin (sizes.length+2) := ⟨j+1,by omega⟩
      have coordinate := representation.2.2.1 i
      change source.forward (frame.entry i)=Sum.inr (selfcoreFixedPhysicalChainEntries roster (fun _ => seed.point) j) at coordinate
      have backEntry := (congrArg source.backward coordinate).symm.trans (source.left_inverse (frame.entry i))
      have target : (selfcoreRecoveredIndependentSizeChainLabels roster sizes same labels).forward
          (selfcoreFixedPhysicalChainEntries roster (fun _ => seed.point) j)=
        selfcoreIndependentSizeChainEntries sizes (fun _ => point) j := by
        have transported := selfcore_recovered_independent_size_chain_ALL_entry_coordinates roster sizes same labels (fun _ => seed.point) j
        exact transported.trans (congrArg (fun e => selfcoreIndependentSizeChainEntries sizes e j)
          (funext (fun _ => pointPin)))
      exact backEntry.trans ((entries i).trans (congrArg Sum.inr target.symm))
    · let i : Fin sizes.length := ⟨sizes.length-1-j,by omega⟩
      have index : sizes.length-1-i.val=j := by dsimp only [i]; omega
      have slot := slots.choose_spec labels i a (by rw [index]; exact member)
      have casts : slots.choose=same := Subsingleton.elim _ _
      exact casts ▸ slot.1
  exact ⟨back,(congrArg source.forward back).symm.trans (source.right_inverse (Sum.inr a))⟩

noncomputable def selfcoreIndependentOuterOrdinaryAtoms (size : Nat) :
    List {q : Fin (size+2) // q≠(⟨1,by omega⟩ : Fin (size+2))} :=
  (finListing size).elements.map (fun i => ⟨⟨i.val+2,by have bound := i.isLt; omega⟩,by
    intro same; have values := congrArg Fin.val same; change i.val+2=1 at values; omega⟩)

theorem selfcore_independent_outer_atom_ENTIRE_ordinary_word (size : Nat) :
    (subtypeListing (finListing (size+2)) (fun q => q≠(⟨1,by omega⟩ : Fin (size+2)))).elements.filter
      (fun a => @decide (a.val.val≠0) (Classical.propDecidable _))=
    selfcoreIndependentOuterOrdinaryAtoms size := by
  apply (List.map_inj_right (f := Subtype.val) (fun _ _ same => Subtype.ext same)).mp
  have values := subtype_listing_values (finListing (size+2)) (fun q => q≠(⟨1,by omega⟩ : Fin (size+2)))
  have filtered := congrArg (fun xs : List (Fin (size+2)) => xs.filter (fun q => @decide (q.val≠0) (Classical.propDecidable _))) values
  rw [List.filter_map,List.filter_filter] at filtered
  change List.map Subtype.val _=List.map Subtype.val ((finListing size).elements.map _)
  refine Eq.trans filtered ?_
  rw [List.map_map]
  refine Eq.trans ?_ (selfcore_finRange_ENTIRE_suffix_order size 2)
  apply List.filter_congr
  intro q _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  have one : q≠(⟨1,by omega⟩ : Fin (size+2)) ↔ q.val≠1 := ⟨fun hit same => hit (Fin.ext same),fun hit same => hit (congrArg Fin.val same)⟩
  rw [one]
  omega

theorem selfcore_independent_size_outer_ENTIRE_A_owner_word
    (sizes : List Nat) {C : Type} (vertices : FiniteListing C) (point : C) (size : Nat) :
    (selfcoreIndependentSizeOuterListing sizes vertices size).elements.filter (fun a =>
      @decide (selfcoreIndependentSizeOuterOwner sizes size a=0 ∧
        a≠selfcoreIndependentSizeOuterEntries sizes point size 0) (Classical.propDecidable _))=
    (selfcoreIndependentOuterOrdinaryAtoms size).map Sum.inl := by
  change (((subtypeListing (finListing (size+2)) (fun q => q≠(⟨1,by omega⟩ : Fin (size+2)))).elements.map Sum.inl ++
    (selfcoreIndependentSizeChainListing sizes vertices).elements.map Sum.inr).filter _)=_
  rw [List.filter_append,List.filter_map,List.filter_map]
  simp only [Function.comp_def]
  have inner : ((selfcoreIndependentSizeChainListing sizes vertices).elements.filter
      (fun a => @decide (selfcoreIndependentSizeOuterOwner sizes size (Sum.inr a)=0 ∧
        Sum.inr a≠selfcoreIndependentSizeOuterEntries sizes point size 0) (Classical.propDecidable _)))=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro a _
    simp [selfcoreIndependentSizeOuterOwner]
  rw [inner,List.map_nil,List.append_nil]
  apply congrArg (List.map Sum.inl)
  refine Eq.trans ?_ (selfcore_independent_outer_atom_ENTIRE_ordinary_word size)
  apply List.filter_congr
  intro a _
  apply decide_eq_decide.mpr
  change (0=0 ∧ Sum.inl a≠(Sum.inl ⟨⟨0,by omega⟩,by intro same; have values := congrArg Fin.val same; change 0=1 at values; omega⟩ : SelfcoreIndependentSizeOuterCarrier sizes C size)) ↔ a.val.val≠0
  simp only [true_and,ne_eq,Sum.inl.injEq,Subtype.ext_iff,Fin.ext_iff]

noncomputable def selfcoreRecoveredIndependentSizeOuterLabels
    (levels : List SelfcoreLiteralMLevel) (sizes : List Nat)
    (same : levels.map SelfcoreLiteralMLevel.size=sizes) {C D : Type} (labels : LabelIso C D)
    (oldSize size : Nat) (outerSame : oldSize=size) :
    LabelIso (SelfcoreFixedPhysicalOuterCarrier levels C oldSize) (SelfcoreIndependentSizeOuterCarrier sizes D size) := by
  cases outerSame
  exact selfcoreFixedPhysicalOrdinarySumLabels (selfcoreRecoveredIndependentSizeChainLabels levels sizes same labels)

theorem selfcore_recovered_independent_size_outer_ALL_inner_coordinates
    (levels : List SelfcoreLiteralMLevel) (sizes : List Nat)
    (same : levels.map SelfcoreLiteralMLevel.size=sizes) {C D : Type} (labels : LabelIso C D)
    (oldSize size : Nat) (outerSame : oldSize=size) (a : SelfcoreFixedPhysicalChainCarrier levels C) :
    (selfcoreRecoveredIndependentSizeOuterLabels levels sizes same labels oldSize size outerSame).forward (Sum.inr a)=
    Sum.inr ((selfcoreRecoveredIndependentSizeChainLabels levels sizes same labels).forward a) := by
  cases outerSame
  rfl

theorem selfcore_recovered_independent_size_outer_root_coordinate
    (levels : List SelfcoreLiteralMLevel) (sizes : List Nat)
    (same : levels.map SelfcoreLiteralMLevel.size=sizes) {C D : Type} (labels : LabelIso C D)
    (oldSize size : Nat) (outerSame : oldSize=size) (point : C) :
    (selfcoreRecoveredIndependentSizeOuterLabels levels sizes same labels oldSize size outerSame).forward
      (selfcoreFixedPhysicalOuterEntries levels point oldSize 0)=selfcoreIndependentSizeOuterRoot sizes D size := by
  cases outerSame
  rfl

theorem selfcore_recovered_independent_size_outer_ENTIRE_ordinary_word
    (levels : List SelfcoreLiteralMLevel) (sizes : List Nat)
    (same : levels.map SelfcoreLiteralMLevel.size=sizes) {C D : Type} (labels : LabelIso C D)
    (oldSize size : Nat) (outerSame : oldSize=size) :
    ((selfcoreIndependentOuterOrdinaryAtoms oldSize).map
      (Sum.inl : _ → SelfcoreFixedPhysicalOuterCarrier levels C oldSize)).map
      (selfcoreRecoveredIndependentSizeOuterLabels levels sizes same labels oldSize size outerSame).forward=
    (selfcoreIndependentOuterOrdinaryAtoms size).map Sum.inl := by
  cases outerSame
  exact (List.map_map (l := selfcoreIndependentOuterOrdinaryAtoms oldSize)
    (f := (Sum.inl : _ → SelfcoreFixedPhysicalOuterCarrier levels C oldSize))
    (g := (selfcoreRecoveredIndependentSizeOuterLabels levels sizes same labels oldSize oldSize rfl).forward))

theorem selfcore_original_GENUINE_common_frame_ENTIRE_SOURCE_normalization
    {C : Type} (vertices : FiniteListing C) (point mark : C) (sizes : List Nat) (size : Nat) {flag : Bool}
    (frame : SelfcoreChainLabelFrame (selfcoreIndependentSizeOuterRoot sizes C size)
      (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark)) sizes.length flag)
    (owners : ∀ a,(frame.owner a).val=selfcoreIndependentSizeOuterOwner sizes size a)
    (entries : ∀ i : Fin (sizes.length+2),frame.entry i=selfcoreIndependentSizeOuterEntries sizes point size i.val)
    (graph : SelfcoreOriginalIndependentFrameGraphs (selfcoreIndependentSizeOuterListing sizes vertices size) frame) :
    let actual := selfcoreOriginalTwoMarkGraphState (selfcoreIndependentSizeOuterListing sizes vertices size)
      (selfcoreIndependentSizeOuterRoot sizes C size) (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark)) graph.val
    let physical := selfcoreOriginalGenuineFiberAncestorFrame (selfcoreIndependentSizeOuterListing sizes vertices size) frame graph
    let terminal := selfcoreOriginalAncestorNode actual physical (sizes.length+1) (by omega) (by omega)
    let loopless := graph.val.property.2.1
    let shape := graph.property.2.1
    let valid := selfcore_original_genuine_frame_graph_ALL_marks_valid (selfcoreIndependentSizeOuterListing sizes vertices size) frame graph
    let m := Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark)
    let marked : actual.marks m := Or.inr rfl
    let marks : ∀ a,actual.marks a → a=actual.header ∨ a=m := fun _ hit => hit
    let least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val :=
      (Classical.choose_spec graph.property.2.2).1
    let finalRegion : physical.region (sizes.length+1)=terminal.region := rfl
    let roster := selfcoreOriginalAncestorNativeMLevels actual valid m marked terminal least physical finalRegion
    let seed := selfcoreOriginalCanonicalCompleteSeed actual loopless shape valid m marked marks terminal least physical finalRegion
    let recoveredSize := (subtypeListing (markedLevelVertices actual)
      (fun q => q≠markedLevelLabel actual actual.header ∧ q≠markedLevelLabel actual m)).elements.length
    let source := selfcoreOriginalCanonicalCompleteSOURCEFixedPhysicalGraphIso actual loopless shape valid m marked marks terminal least physical finalRegion
    ∃ (same : roster.map SelfcoreLiteralMLevel.size=sizes) (outerSame : recoveredSize=size) (labels : LabelIso seed.carrier C),
      labels.forward seed.mark=mark ∧ labels.forward seed.point=point ∧
      ∀ a : SelfcoreFixedPhysicalOuterCarrier roster seed.carrier recoveredSize,
        source.backward a=(selfcoreRecoveredIndependentSizeOuterLabels roster sizes same labels recoveredSize size outerSame).forward a ∧
        source.forward ((selfcoreRecoveredIndependentSizeOuterLabels roster sizes same labels recoveredSize size outerSame).forward a)=a := by
  intro actual physical terminal loopless shape valid m marked marks least finalRegion roster seed recoveredSize source
  have parameters := selfcore_original_GENUINE_common_frame_ENTIRE_stock_parameters vertices mark sizes size frame owners graph
  have outerSame : recoveredSize=size := parameters.2.1
  rcases selfcore_original_GENUINE_common_frame_ENTIRE_inner_stock_SOURCE_normalization vertices point mark sizes size frame owners entries graph with
    ⟨same,labels,markPin,pointPin,inner⟩
  let normalized := selfcoreRecoveredIndependentSizeOuterLabels roster sizes same labels recoveredSize size outerSame
  have representation := selfcore_original_GENUINE_frame_fiber_ENTIRE_SOURCE_representation
    (selfcoreIndependentSizeOuterListing sizes vertices size) frame graph
  have words := selfcore_original_GENUINE_frame_fiber_ENTIRE_outer_owner_SOURCE_words
    (selfcoreIndependentSizeOuterListing sizes vertices size) frame graph
  have raw : (selfcoreIndependentSizeOuterListing sizes vertices size).elements.filter
      (fun a => decide ((frame.owner a).val=0 ∧ a≠frame.entry (⟨0,by omega⟩ : Fin (sizes.length+2))))=
    (selfcoreIndependentOuterOrdinaryAtoms size).map Sum.inl := by
    refine Eq.trans ?_ (selfcore_independent_size_outer_ENTIRE_A_owner_word sizes vertices point size)
    apply List.filter_congr
    intro v _
    apply decide_eq_decide.mpr
    rw [owners v,entries (⟨0,by omega⟩ : Fin (sizes.length+2))]
  have atomWords : ((selfcoreIndependentOuterOrdinaryAtoms recoveredSize).map
      (Sum.inl : _ → SelfcoreFixedPhysicalOuterCarrier roster seed.carrier recoveredSize)).map source.backward=
    ((selfcoreIndependentOuterOrdinaryAtoms recoveredSize).map Sum.inl).map normalized.forward := by
    have back := words.2
    have grouped : (selfcoreIndependentOuterOrdinaryAtoms recoveredSize).map
        (Sum.inl : _ → SelfcoreFixedPhysicalOuterCarrier roster seed.carrier recoveredSize)=
      (finListing recoveredSize).elements.map (fun i => Sum.inl (⟨⟨i.val+2,by have bound := i.isLt; omega⟩,by
        intro same; have values := congrArg Fin.val same; change i.val+2=1 at values; omega⟩ :
        {q : Fin (recoveredSize+2) // q≠⟨1,by omega⟩})) := List.map_map
    refine (congrArg (List.map source.backward) grouped).trans (back.trans (Eq.trans ?_ (raw.trans
      (selfcore_recovered_independent_size_outer_ENTIRE_ordinary_word roster sizes same labels recoveredSize size outerSame).symm)))
    apply List.filter_congr
    intro v _
    exact decide_eq_decide.mpr Iff.rfl
  refine ⟨same,outerSame,labels,markPin,pointPin,?_⟩
  intro a
  have back : source.backward a=normalized.forward a := by
    cases a with
    | inr a =>
      exact (inner a).1.trans
        (selfcore_recovered_independent_size_outer_ALL_inner_coordinates roster sizes same labels recoveredSize size outerSame a).symm
    | inl a =>
      by_cases zero : a.val.val=0
      · have root : (Sum.inl a : SelfcoreFixedPhysicalOuterCarrier roster seed.carrier recoveredSize)=
          selfcoreFixedPhysicalOuterEntries roster seed.point recoveredSize 0 := by
          apply congrArg Sum.inl
          apply Subtype.ext
          exact Fin.ext zero
        rw [root]
        have coordinate := representation.2.2.1 (⟨0,by omega⟩ : Fin (sizes.length+2))
        have backRoot := (congrArg source.backward coordinate).symm.trans (source.left_inverse _)
        exact backRoot.trans ((entries (⟨0,by omega⟩ : Fin (sizes.length+2))).trans
          (selfcore_recovered_independent_size_outer_root_coordinate roster sizes same labels recoveredSize size outerSame seed.point).symm)
      · have one : a.val.val≠1 := fun equal => a.property (Fin.ext equal)
        let index : Fin recoveredSize := ⟨a.val.val-2,by have bound := a.val.isLt; omega⟩
        have member : (Sum.inl a : SelfcoreFixedPhysicalOuterCarrier roster seed.carrier recoveredSize)∈
            (selfcoreIndependentOuterOrdinaryAtoms recoveredSize).map Sum.inl := by
          apply List.mem_map.mpr
          refine ⟨a,?_,rfl⟩
          apply List.mem_map.mpr
          refine ⟨index,(finListing recoveredSize).complete index,?_⟩
          apply Subtype.ext
          apply Fin.ext
          change index.val+2=a.val.val
          dsimp only [index]
          omega
        exact (List.map_inj_left.mp atomWords) (Sum.inl a) member
  exact ⟨back,(congrArg source.forward back).symm.trans (source.right_inverse a)⟩

end ReducibleFlow.Formal

-- FR377: whole independent payload reconstruction and genuine-fiber bijection.
namespace ReducibleFlow.Formal
open Classical
section
variable (levels : List SelfcoreLiteralMLevel)
  (first second : SelfcoreNativeChainState (levels.length+1))
  (iso : SelfcoreNativeChainStateIso first second)
  (code : SelfcoreLiteralNativeChainCode levels first) (size : Nat)
  (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
  (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements
    (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
    {a : (selfcoreLiteralNativeChainProduce levels first code).carrier //
      (selfcoreLiteralNativeChainProduce levels first code).returned.graph.val (some a) none} (fun _ => True))

noncomputable def selfcoreNativeWholeOuterTransportedMatrix :=
  let transported := selfcoreNativeChainWholeTaggedTransport levels first second iso code
  (selfcoreCountedAChildMatrixLabels (selfcoreReturnIsoShooterLabels transported.snd.graph transported.snd.fresh)).forward matrix

noncomputable def selfcoreNativeWholeOuterTransportedGraphIso :
    GraphIso (selfcoreLiteralNativeChainOuterGraph levels first code size primitive matrix).val
      (selfcoreLiteralNativeChainOuterGraph levels second
        (selfcoreNativeChainWholeTransportedCode levels first second iso code) size primitive
        (selfcoreNativeWholeOuterTransportedMatrix levels first second iso code size primitive matrix)).val := by
  let transported := selfcoreNativeChainWholeTaggedTransport levels first second iso code
  let old := selfcoreLiteralNativeChainProduce levels first code
  let new := selfcoreLiteralNativeChainProduce levels second transported.fst
  exact selfcoreCountedAChildWholeNativeGraphIso (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩
    (finListing (size+2)) old.vertices old.point primitive old.returned
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
    matrix new.vertices new.point new.returned transported.snd.graph transported.snd.fresh transported.snd.root

noncomputable def selfcoreNativeWholeFixedOuterTransportedGraphIso :
    GraphIso (selfcoreLiteralWHOLEFixedPhysicalOuterGraph levels first code size primitive matrix).val
      (selfcoreLiteralWHOLEFixedPhysicalOuterGraph levels second
        (selfcoreNativeChainWholeTransportedCode levels first second iso code) size primitive
        (selfcoreNativeWholeOuterTransportedMatrix levels first second iso code size primitive matrix)).val :=
  ((selfcoreLiteralWHOLEFixedPhysicalOuterGraphIso levels first code size primitive matrix).symm.trans
    (selfcoreNativeWholeOuterTransportedGraphIso levels first second iso code size primitive matrix)).trans
    (selfcoreLiteralWHOLEFixedPhysicalOuterGraphIso levels second
      (selfcoreNativeChainWholeTransportedCode levels first second iso code) size primitive
      (selfcoreNativeWholeOuterTransportedMatrix levels first second iso code size primitive matrix))

theorem selfcore_native_WHOLE_outer_transport_ALL_fixed_physical_coordinates
    (a : SelfcoreFixedPhysicalOuterCarrier levels first.carrier size) :
    (selfcoreNativeWholeFixedOuterTransportedGraphIso levels first second iso code size primitive matrix).forward a=
    (selfcoreFixedPhysicalOrdinarySumLabels
      (selfcoreFixedPhysicalChainSeedRelabel levels (selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh))).forward a := by
  let transported := selfcoreNativeChainWholeTaggedTransport levels first second iso code
  let left := selfcoreWHOLEChainFixedOuterPhysicalLabels levels first code size
  let right := selfcoreWHOLEChainFixedOuterPhysicalLabels levels second transported.fst size
  let body := selfcoreReturnIsoWholeBodyLabels transported.snd.graph transported.snd.fresh
  have nativeCoordinates : ∀ v,
      (selfcoreNativeWholeOuterTransportedGraphIso levels first second iso code size primitive matrix).forward v=
      (selfcoreFixedPhysicalOrdinarySumLabels body).forward v := by
    intro v
    cases v <;> rfl
  change right.forward ((selfcoreNativeWholeOuterTransportedGraphIso levels first second iso code size primitive matrix).forward (left.backward a))=_
  rw [nativeCoordinates]
  have coordinates := selfcore_native_WHOLE_tagged_transport_ENTIRE_outer_fixed_physical_coordinates
    levels first second iso code size (left.backward a)
  change right.forward ((selfcoreFixedPhysicalOrdinarySumLabels body).forward (left.backward a))=
    (selfcoreFixedPhysicalOrdinarySumLabels
      (selfcoreFixedPhysicalChainSeedRelabel levels (selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh))).forward
        (left.forward (left.backward a)) at coordinates
  exact coordinates.trans (congrArg
    (selfcoreFixedPhysicalOrdinarySumLabels
      (selfcoreFixedPhysicalChainSeedRelabel levels (selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh))).forward
    (left.right_inverse a))

theorem selfcore_native_WHOLE_outer_transport_ALL_fixed_physical_edges
    (a b : SelfcoreFixedPhysicalOuterCarrier levels first.carrier size) :
    let labels := selfcoreFixedPhysicalOrdinarySumLabels
      (selfcoreFixedPhysicalChainSeedRelabel levels (selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh))
    (selfcoreLiteralWHOLEFixedPhysicalOuterGraph levels first code size primitive matrix).val a b ↔
    (selfcoreLiteralWHOLEFixedPhysicalOuterGraph levels second
      (selfcoreNativeChainWholeTransportedCode levels first second iso code) size primitive
      (selfcoreNativeWholeOuterTransportedMatrix levels first second iso code size primitive matrix)).val
      (labels.forward a) (labels.forward b) := by
  dsimp only
  have edges := (selfcoreNativeWholeFixedOuterTransportedGraphIso levels first second iso code size primitive matrix).edge_iff a b
  rw [selfcore_native_WHOLE_outer_transport_ALL_fixed_physical_coordinates,
    selfcore_native_WHOLE_outer_transport_ALL_fixed_physical_coordinates] at edges
  exact edges
end

section
variable {C D : Type} (source : FiniteListing C) (target : FiniteListing D)
  (labels : LabelIso C D) (point mark : C) (newPoint newMark : D)
  (root : labels.forward point=newPoint) (marked : labels.forward mark=newMark)
  (levels : List SelfcoreLiteralMLevel) (size : Nat)
  (payload : SelfcoreIndependentFlatValidWholePayload source point mark levels size)

noncomputable def selfcoreIndependentWholePayloadTaggedStock : SelfcoreOriginalIsTaggedReturn point mark (levels.length+1) :=
  ⟨⟨payload.val.fst,payload.property⟩,payload.val.snd.snd.fst⟩

noncomputable def selfcoreIndependentFlatValidWholePayloadRelabel :
    SelfcoreIndependentFlatValidWholePayload target newPoint newMark levels size := by
  let stock := selfcoreIndependentWholePayloadTaggedStock source point mark levels size payload
  let moved := (selfcoreIndependentTaggedStockLabels source target labels point mark newPoint newMark root marked (levels.length+1)).forward stock
  let first := selfcoreIndependentTaggedStockNativeState source point mark (levels.length+1) stock
  let second := selfcoreIndependentTaggedStockNativeState target newPoint newMark (levels.length+1) moved
  let iso := selfcoreIndependentTaggedStockNativeIso source target labels point mark newPoint newMark root marked (levels.length+1) stock
  let code : SelfcoreLiteralNativeChainCode levels first := payload.val.snd.snd.snd.fst
  let primitive := payload.val.snd.fst
  let matrix := payload.val.snd.snd.snd.snd
  let movedCode := selfcoreNativeChainWholeTransportedCode levels first second iso code
  let movedMatrix := selfcoreNativeWholeOuterTransportedMatrix levels first second iso code size primitive matrix
  exact ⟨⟨moved.fst.val,primitive,⟨moved.snd,movedCode,movedMatrix⟩⟩,moved.fst.property⟩

theorem selfcore_independent_flat_valid_WHOLE_payload_relabel_ENTIRE_graph_edges
    (a b : SelfcoreFixedPhysicalOuterCarrier levels C size) :
    let moved := selfcoreIndependentFlatValidWholePayloadRelabel source target labels point mark newPoint newMark root marked levels size payload
    let physical := selfcoreFixedPhysicalOrdinarySumLabels (selfcoreFixedPhysicalChainSeedRelabel levels labels)
    (selfcoreIndependentReturnedWholeGraphMap source point mark levels size payload.val).val a b ↔
    (selfcoreIndependentReturnedWholeGraphMap target newPoint newMark levels size moved.val).val
      (physical.forward a) (physical.forward b) := by
  intro moved physical
  let stock := selfcoreIndependentWholePayloadTaggedStock source point mark levels size payload
  let newStock := (selfcoreIndependentTaggedStockLabels source target labels point mark newPoint newMark root marked (levels.length+1)).forward stock
  let first := selfcoreIndependentTaggedStockNativeState source point mark (levels.length+1) stock
  let second := selfcoreIndependentTaggedStockNativeState target newPoint newMark (levels.length+1) newStock
  let iso := selfcoreIndependentTaggedStockNativeIso source target labels point mark newPoint newMark root marked (levels.length+1) stock
  have bodyLabels : selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh=labels := by
    apply label_iso_ext
    intro a
    have coordinate := selfcore_return_iso_WHOLE_body_ALL_forward_coordinates iso.graph iso.fresh a
    change some (labels.forward a)=some ((selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh).forward a) at coordinate
    exact (Option.some.inj coordinate).symm
  have edges := selfcore_native_WHOLE_outer_transport_ALL_fixed_physical_edges levels first second iso
    payload.val.snd.snd.snd.fst size payload.val.snd.fst payload.val.snd.snd.snd.snd a b
  dsimp only at edges
  rw [bodyLabels] at edges
  exact edges
end

noncomputable def selfcoreIndependentRosterPayloadPack {C : Type}
    (vertices : FiniteListing C) (point mark : C) (sizes : List Nat) (size : Nat)
    (graphs : SelfcoreIndependentMPrimitiveRoster sizes) (levels : List SelfcoreLiteralMLevel)
    (assembled : selfcoreIndependentMPrimitiveRosterAssemble sizes graphs=levels)
    (payload : SelfcoreIndependentFlatValidWholePayload vertices point mark levels size) :
    SelfcoreIndependentRosterWholePayload vertices point mark sizes size := by
  cases assembled
  exact ⟨graphs,payload⟩

theorem selfcore_independent_roster_payload_pack_ENTIRE_graph_edges {C : Type}
    (vertices : FiniteListing C) (point mark : C) (sizes : List Nat) (size : Nat)
    (graphs : SelfcoreIndependentMPrimitiveRoster sizes) (levels : List SelfcoreLiteralMLevel)
    (assembled : selfcoreIndependentMPrimitiveRosterAssemble sizes graphs=levels)
    (same : levels.map SelfcoreLiteralMLevel.size=sizes)
    (payload : SelfcoreIndependentFlatValidWholePayload vertices point mark levels size)
    (a b : SelfcoreFixedPhysicalOuterCarrier levels C size) :
    let physical := selfcoreFixedPhysicalOrdinarySumLabels
      ((same ▸ selfcoreLiteralRosterIndependentSizeLabels levels C) :
        LabelIso (SelfcoreFixedPhysicalChainCarrier levels C) (SelfcoreIndependentSizePhysicalChainCarrier sizes C))
    (selfcoreIndependentReturnedWholeGraphMap vertices point mark levels size payload.val).val a b ↔
    (selfcoreIndependentRosterWholeGraphMap vertices point mark sizes size
      (selfcoreIndependentRosterPayloadPack vertices point mark sizes size graphs levels assembled payload)).val
      (physical.forward a) (physical.forward b) := by
  cases assembled
  exact (selfcoreIndependentRosterWholeGraphIso vertices point mark sizes size ⟨graphs,payload⟩).edge_iff a b

theorem selfcore_independent_flat_valid_WHOLE_payload_ANY_prescribed_stock_transport
    {C D : Type} (source : FiniteListing C) (target : FiniteListing D)
    (labels : LabelIso C D) (point mark : C) (newPoint newMark : D)
    (root : labels.forward point=newPoint) (marked : labels.forward mark=newMark)
    (levels : List SelfcoreLiteralMLevel) (sizes : List Nat)
    (same : levels.map SelfcoreLiteralMLevel.size=sizes) (oldSize size : Nat) (outerSame : oldSize=size)
    (payload : SelfcoreIndependentFlatValidWholePayload source point mark levels oldSize) :
    ∃ moved : SelfcoreIndependentRosterWholePayload target newPoint newMark sizes size,
      ∀ a b : SelfcoreFixedPhysicalOuterCarrier levels C oldSize,
      let normalized := selfcoreRecoveredIndependentSizeOuterLabels levels sizes same labels oldSize size outerSame
      (selfcoreIndependentReturnedWholeGraphMap source point mark levels oldSize payload.val).val a b ↔
        (selfcoreIndependentRosterWholeGraphMap target newPoint newMark sizes size moved).val
          (normalized.forward a) (normalized.forward b) := by
  cases outerSame
  let moved := selfcoreIndependentFlatValidWholePayloadRelabel source target labels point mark newPoint newMark root marked levels oldSize payload
  let graphs := selfcoreIndependentMPrimitiveRosterDecode sizes ⟨levels,same⟩
  have assembled : selfcoreIndependentMPrimitiveRosterAssemble sizes graphs=levels :=
    selfcore_independent_M_roster_decode_ENTIRE_assemble sizes ⟨levels,same⟩
  let packed := selfcoreIndependentRosterPayloadPack target newPoint newMark sizes oldSize graphs levels assembled moved
  refine ⟨packed,?_⟩
  intro a b normalized
  have relabeled := selfcore_independent_flat_valid_WHOLE_payload_relabel_ENTIRE_graph_edges
    source target labels point mark newPoint newMark root marked levels oldSize payload a b
  let physical : LabelIso (SelfcoreFixedPhysicalOuterCarrier levels C oldSize) (SelfcoreFixedPhysicalOuterCarrier levels D oldSize) := selfcoreFixedPhysicalOrdinarySumLabels (selfcoreFixedPhysicalChainSeedRelabel levels labels)
  have packedEdges := selfcore_independent_roster_payload_pack_ENTIRE_graph_edges target newPoint newMark sizes oldSize
    graphs levels assembled same moved (physical.forward a) (physical.forward b)
  have joined (v : SelfcoreFixedPhysicalOuterCarrier levels C oldSize) :
      (selfcoreFixedPhysicalOrdinarySumLabels
        ((same ▸ selfcoreLiteralRosterIndependentSizeLabels levels D) :
          LabelIso (SelfcoreFixedPhysicalChainCarrier levels D) (SelfcoreIndependentSizePhysicalChainCarrier sizes D))).forward
        (physical.forward v)=normalized.forward v := by
    cases v <;> rfl
  exact relabeled.trans (packedEdges.trans (by rw [joined,joined]))

theorem selfcore_independent_WHOLE_transported_payload_graph_reconstruction
    {C D : Type} (vertices : FiniteListing C) (target : FiniteListing D)
    (point mark : C) (newPoint newMark : D) (levels : List SelfcoreLiteralMLevel)
    (sizes : List Nat) (oldSize size : Nat) (same : levels.map SelfcoreLiteralMLevel.size=sizes)
    (outerSame : oldSize=size) (labels : LabelIso C D)
    (root : labels.forward point=newPoint) (marked : labels.forward mark=newMark)
    (payload : SelfcoreIndependentFlatValidWholePayload vertices point mark levels oldSize)
    (graph : StrongRootedGraph (SelfcoreIndependentSizeOuterCarrier sizes D size) (selfcoreIndependentSizeOuterRoot sizes D size))
    (source : GraphIso graph.val (selfcoreIndependentReturnedWholeGraphMap vertices point mark levels oldSize payload.val).val)
    (coordinates : ∀ a,source.backward a=(selfcoreRecoveredIndependentSizeOuterLabels levels sizes same labels oldSize size outerSame).forward a) :
    ∃ moved : SelfcoreIndependentRosterWholePayload target newPoint newMark sizes size,
      selfcoreIndependentRosterWholeGraphMap target newPoint newMark sizes size moved=graph := by
  rcases selfcore_independent_flat_valid_WHOLE_payload_ANY_prescribed_stock_transport vertices target labels
    point mark newPoint newMark root marked levels sizes same oldSize size outerSame payload with ⟨moved,edges⟩
  refine ⟨moved,Subtype.ext ?_⟩
  funext a b
  apply propext
  have joined := edges (source.forward a) (source.forward b)
  have left := (coordinates (source.forward a)).symm.trans (source.left_inverse a)
  have right := (coordinates (source.forward b)).symm.trans (source.left_inverse b)
  dsimp only at joined
  rw [left,right] at joined
  exact joined.symm.trans (source.edge_iff a b).symm

noncomputable def selfcoreNativeSeedIndependentWholePayload
    {h : Nat} (seed : SelfcoreNativeChainState h) (levels : List SelfcoreLiteralMLevel) (size : Nat)
    (decoded : (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩) ×
      SelfcoreLiteralNativeSeedWholeMatrixCode levels seed
        (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q))) :
    SelfcoreIndependentReturnedWholePayload seed.vertices seed.point seed.mark levels size :=
  ⟨seed.returned,decoded.fst,decoded.snd⟩

theorem selfcore_native_seed_independent_WHOLE_payload_ENTIRE_graph
    {h : Nat} (seed : SelfcoreNativeChainState h) (levels : List SelfcoreLiteralMLevel) (size : Nat)
    (decoded : (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩) ×
      SelfcoreLiteralNativeSeedWholeMatrixCode levels seed
        (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q))) :
    selfcoreIndependentReturnedWholeGraphMap seed.vertices seed.point seed.mark levels size
      (selfcoreNativeSeedIndependentWholePayload seed levels size decoded)=
      selfcoreNativeWholeSeedFixedPhysicalGraphMap levels seed size decoded.fst decoded.snd := rfl

theorem selfcore_native_seed_WHOLE_normalized_source_payload_reconstruction
    {C : Type} {h : Nat} (seed : SelfcoreNativeChainState h) (vertices : FiniteListing C)
    (point mark : C) (levels : List SelfcoreLiteralMLevel) (sizes : List Nat) (oldSize size : Nat)
    (same : levels.map SelfcoreLiteralMLevel.size=sizes) (outerSame : oldSize=size)
    (labels : LabelIso seed.carrier C) (root : labels.forward seed.point=point) (marked : labels.forward seed.mark=mark)
    (decoded : (primitive : FlatMarkedWholeValidGraph (Fin (oldSize+2)) ⟨0,by omega⟩ ⟨1,by omega⟩) ×
      SelfcoreLiteralNativeSeedWholeMatrixCode levels seed
        (selectionSize (finListing (oldSize+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ oldSize)⟩ q)))
    (flat : Acyclic (deleteVertex (fun a b => seed.returned.graph.val (some a) (some b)) seed.point))
    (valid : T1T2Collapse seed.returned.graph.val (some seed.mark))
    (graph : StrongRootedGraph (SelfcoreIndependentSizeOuterCarrier sizes C size) (selfcoreIndependentSizeOuterRoot sizes C size))
    (source : GraphIso graph.val (selfcoreNativeWholeSeedFixedPhysicalGraphMap levels seed oldSize decoded.fst decoded.snd).val)
    (coordinates : ∀ a,source.backward a=(selfcoreRecoveredIndependentSizeOuterLabels levels sizes same labels oldSize size outerSame).forward a) :
    ∃ moved : SelfcoreIndependentRosterWholePayload vertices point mark sizes size,
      selfcoreIndependentRosterWholeGraphMap vertices point mark sizes size moved=graph := by
  let recovered : SelfcoreIndependentFlatValidWholePayload seed.vertices seed.point seed.mark levels oldSize :=
    ⟨selfcoreNativeSeedIndependentWholePayload seed levels oldSize decoded,flat,valid⟩
  exact selfcore_independent_WHOLE_transported_payload_graph_reconstruction seed.vertices vertices
    seed.point seed.mark point mark levels sizes oldSize size same outerSame labels root marked
    recovered graph {
      forward := source.forward
      backward := source.backward
      left_inverse := source.left_inverse
      right_inverse := source.right_inverse
      edge_iff := fun a b => (source.edge_iff a b).trans (Iff.of_eq
        (congrFun (congrFun (congrArg Subtype.val
          (selfcore_native_seed_independent_WHOLE_payload_ENTIRE_graph seed levels oldSize decoded))
          (source.forward a)) (source.forward b)).symm)
    } coordinates

theorem selfcore_original_GENUINE_common_frame_ENTIRE_independent_payload_reconstruction
    {C : Type} (vertices : FiniteListing C) (point mark : C) (sizes : List Nat) (size : Nat) {flag : Bool}
    (frame : SelfcoreChainLabelFrame (selfcoreIndependentSizeOuterRoot sizes C size)
      (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark)) sizes.length flag)
    (owners : ∀ a,(frame.owner a).val=selfcoreIndependentSizeOuterOwner sizes size a)
    (entries : ∀ i : Fin (sizes.length+2),frame.entry i=selfcoreIndependentSizeOuterEntries sizes point size i.val)
    (graph : SelfcoreOriginalIndependentFrameGraphs (selfcoreIndependentSizeOuterListing sizes vertices size) frame) :
    ∃ payload : SelfcoreIndependentRosterWholePayload vertices point mark sizes size,
      selfcoreIndependentRosterWholeGraphMap vertices point mark sizes size payload=graph.val := by
  let actual := selfcoreOriginalTwoMarkGraphState (selfcoreIndependentSizeOuterListing sizes vertices size)
    (selfcoreIndependentSizeOuterRoot sizes C size) (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark)) graph.val
  let physical := selfcoreOriginalGenuineFiberAncestorFrame (selfcoreIndependentSizeOuterListing sizes vertices size) frame graph
  let terminal := selfcoreOriginalAncestorNode actual physical (sizes.length+1) (by omega) (by omega)
  let loopless := graph.val.property.2.1
  let shape := graph.property.2.1
  let valid := selfcore_original_genuine_frame_graph_ALL_marks_valid (selfcoreIndependentSizeOuterListing sizes vertices size) frame graph
  let m : actual.carrier := Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark)
  let marked : actual.marks m := Or.inr rfl
  let marks : ∀ a,actual.marks a → a=actual.header ∨ a=m := fun _ hit => hit
  let least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val :=
    (Classical.choose_spec graph.property.2.2).1
  let finalRegion : physical.region (sizes.length+1)=terminal.region := rfl
  let roster := selfcoreOriginalAncestorNativeMLevels actual valid m marked terminal least physical finalRegion
  let seed := selfcoreOriginalCanonicalCompleteSeed actual loopless shape valid m marked marks terminal least physical finalRegion
  let recoveredSize := (subtypeListing (markedLevelVertices actual)
    (fun q => q≠markedLevelLabel actual actual.header ∧ q≠markedLevelLabel actual m)).elements.length
  let source := selfcoreOriginalCanonicalCompleteSOURCEFixedPhysicalGraphIso actual loopless shape valid m marked marks terminal least physical finalRegion
  let written := selfcoreOriginalCanonicalCompleteAlignedOuterSourceCode actual loopless shape valid m marked marks terminal least physical finalRegion
  let decoded := (selfcoreSourceNativeWHOLEOuterSeedCodeLabels roster seed recoveredSize).forward written
  rcases selfcore_original_GENUINE_common_frame_ENTIRE_SOURCE_normalization vertices point mark sizes size frame owners entries graph with
    ⟨same,outerSame,labels,markPin,pointPin,coordinates⟩
  have flat := (selfcore_original_COMPLETE_canonical_seed_actual_flat_AND_fat actual loopless shape valid m marked marks terminal least physical finalRegion).1
  have seedValid := selfcore_original_COMPLETE_canonical_seed_actual_mark_valid actual loopless shape valid m marked marks terminal least physical finalRegion
  exact selfcore_native_seed_WHOLE_normalized_source_payload_reconstruction seed vertices point mark
    roster sizes recoveredSize size same outerSame labels pointPin markPin decoded flat seedValid
    graph.val source (fun a => (coordinates a).1)

theorem selfcore_independent_roster_WHOLE_GENUINE_graph_map_surjective
    {C : Type} (vertices : FiniteListing C) (point mark : C) (sizes : List Nat) (size : Nat)
    (fat : ∃ a : C,a≠mark) {flag : Bool}
    (frame : SelfcoreChainLabelFrame (selfcoreIndependentSizeOuterRoot sizes C size)
      (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark)) sizes.length flag)
    (owners : ∀ a,(frame.owner a).val=selfcoreIndependentSizeOuterOwner sizes size a)
    (entries : ∀ i : Fin (sizes.length+2),frame.entry i=selfcoreIndependentSizeOuterEntries sizes point size i.val) :
    Function.Surjective (selfcoreIndependentRosterWholeGenuineGraphMap vertices point mark sizes size fat frame owners entries) := by
  intro graph
  rcases selfcore_original_GENUINE_common_frame_ENTIRE_independent_payload_reconstruction vertices point mark sizes size frame owners entries graph with ⟨payload,equal⟩
  exact ⟨payload,Subtype.ext equal⟩

theorem selfcore_independent_roster_WHOLE_GENUINE_graph_map_bijective
    {C : Type} (vertices : FiniteListing C) (point mark : C) (sizes : List Nat) (size : Nat)
    (fat : ∃ a : C,a≠mark) {flag : Bool}
    (frame : SelfcoreChainLabelFrame (selfcoreIndependentSizeOuterRoot sizes C size)
      (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark)) sizes.length flag)
    (owners : ∀ a,(frame.owner a).val=selfcoreIndependentSizeOuterOwner sizes size a)
    (entries : ∀ i : Fin (sizes.length+2),frame.entry i=selfcoreIndependentSizeOuterEntries sizes point size i.val) :
    Function.Injective (selfcoreIndependentRosterWholeGenuineGraphMap vertices point mark sizes size fat frame owners entries) ∧
    Function.Surjective (selfcoreIndependentRosterWholeGenuineGraphMap vertices point mark sizes size fat frame owners entries) := by
  constructor
  · intro first second equal
    apply selfcore_independent_roster_WHOLE_graph_map_ENTIRE_payload_injective vertices point mark sizes size fat
    exact congrArg Subtype.val equal
  · exact selfcore_independent_roster_WHOLE_GENUINE_graph_map_surjective vertices point mark sizes size fat frame owners entries

end ReducibleFlow.Formal

-- FR378: entire genuine fiber cardinality and native whole fsum population sum.
namespace ReducibleFlow.Formal
open Classical

noncomputable def selfcoreTowerReturnGraphListing {C : Type} (vertices : FiniteListing C) (point : C) :
    FiniteListing (SelfcoreTowerReturnGraph C point) := by
  let graphs := subtypeListing (strongRootedGraphListing (optionListing vertices) (some point))
    (fun graph => Strong (fun a b => graph.val (some a) (some b)) ∧ ∀ a,graph.val none (some a) ↔ a=point)
  let build (graph : {graph : StrongRootedGraph (Option C) (some point) //
      Strong (fun a b => graph.val (some a) (some b)) ∧ ∀ a,graph.val none (some a) ↔ a=point}) :
      SelfcoreTowerReturnGraph C point := ⟨graph.val,graph.property.1,graph.property.2⟩
  exact listingFromCover (graphs.elements.map build) (fun returned => List.mem_map.mpr
    ⟨⟨returned.graph,returned.bodyStrong,returned.returnRow⟩,graphs.complete _,by cases returned; rfl⟩)

noncomputable def selfcoreIndependentFlatValidReturnedListing {C : Type} (vertices : FiniteListing C) (point mark : C) :
    FiniteListing {returned : SelfcoreTowerReturnGraph C point //
      Acyclic (deleteVertex (fun a b => returned.graph.val (some a) (some b)) point) ∧
        T1T2Collapse returned.graph.val (some mark)} :=
  subtypeListing (selfcoreTowerReturnGraphListing vertices point) _

noncomputable def selfcoreIndependentReturnedWholePayloadListing {C : Type}
    (vertices : FiniteListing C) (point mark : C) (levels : List SelfcoreLiteralMLevel) (size : Nat) :
    FiniteListing (SelfcoreIndependentReturnedWholePayload vertices point mark levels size) :=
  sigmaListing (selfcoreTowerReturnGraphListing vertices point) (fun returned =>
    sigmaListing (flatMarkedWholeValidGraphListing (finListing (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩) (fun primitive =>
      selfcoreLiteralNativeSeedWholeMatrixCodeListing levels (selfcoreIndependentReturnedSeed vertices point mark returned)
        (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q))))

noncomputable def SelfcoreIndependentFlatValidWholeProduct {C : Type}
    (vertices : FiniteListing C) (point mark : C) (levels : List SelfcoreLiteralMLevel) (size : Nat) :=
  (returned : {returned : SelfcoreTowerReturnGraph C point //
      Acyclic (deleteVertex (fun a b => returned.graph.val (some a) (some b)) point) ∧
        T1T2Collapse returned.graph.val (some mark)}) ×
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩) ×
      SelfcoreLiteralNativeSeedWholeMatrixCode levels
        (selfcoreIndependentReturnedSeed vertices point mark returned.val)
        (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q))

noncomputable def selfcoreIndependentFlatValidWholeProductLabels {C : Type}
    (vertices : FiniteListing C) (point mark : C) (levels : List SelfcoreLiteralMLevel) (size : Nat) :
    LabelIso (SelfcoreIndependentFlatValidWholePayload vertices point mark levels size)
      (SelfcoreIndependentFlatValidWholeProduct vertices point mark levels size) where
  forward := fun payload => ⟨⟨payload.val.fst,payload.property⟩,payload.val.snd⟩
  backward := fun product => ⟨⟨product.fst.val,product.snd⟩,product.fst.property⟩
  left_inverse := by rintro ⟨⟨returned,primitive,code⟩,valid⟩; rfl
  right_inverse := by rintro ⟨⟨returned,valid⟩,primitive,code⟩; rfl

noncomputable def selfcoreIndependentFlatValidWholeProductListing {C : Type}
    (vertices : FiniteListing C) (point mark : C) (levels : List SelfcoreLiteralMLevel) (size : Nat) :
    FiniteListing (SelfcoreIndependentFlatValidWholeProduct vertices point mark levels size) :=
  sigmaListing (selfcoreIndependentFlatValidReturnedListing vertices point mark) (fun returned =>
    sigmaListing (flatMarkedWholeValidGraphListing (finListing (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩) (fun primitive =>
      selfcoreLiteralNativeSeedWholeMatrixCodeListing levels (selfcoreIndependentReturnedSeed vertices point mark returned.val)
        (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q))))

noncomputable def selfcoreIndependentFlatValidWholePayloadListing {C : Type}
    (vertices : FiniteListing C) (point mark : C) (levels : List SelfcoreLiteralMLevel) (size : Nat) :
    FiniteListing (SelfcoreIndependentFlatValidWholePayload vertices point mark levels size) :=
  listingViaLabels (selfcoreIndependentFlatValidWholeProductLabels vertices point mark levels size)
    (selfcoreIndependentFlatValidWholeProductListing vertices point mark levels size)

noncomputable def selfcoreIndependentRosterWholePayloadListing {C : Type}
    (vertices : FiniteListing C) (point mark : C) (sizes : List Nat) (size : Nat) :
    FiniteListing (SelfcoreIndependentRosterWholePayload vertices point mark sizes size) :=
  sigmaListing (selfcoreIndependentMPrimitiveRosterListing sizes) (fun graphs =>
    selfcoreIndependentFlatValidWholePayloadListing vertices point mark (selfcoreIndependentMPrimitiveRosterAssemble sizes graphs) size)

noncomputable def selfcoreIndependentFlatValidWholePopulationCount {C : Type}
    (vertices : FiniteListing C) (point mark : C) (levels : List SelfcoreLiteralMLevel) (size : Nat) : Nat :=
  ((selfcoreIndependentFlatValidReturnedListing vertices point mark).elements.map (fun returned =>
    ((flatMarkedWholeValidGraphListing (finListing (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩).elements.map (fun primitive =>
      (selfcoreLiteralNativeSeedWholeMatrixCodeListing levels (selfcoreIndependentReturnedSeed vertices point mark returned.val)
        (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q))).elements.length)).sum)).sum

theorem selfcore_independent_nested_population_listing_length
    {A : Type} {B : A → Type} {D : (a : A) → B a → Type}
    (first : FiniteListing A) (second : ∀ a, FiniteListing (B a))
    (third : ∀ a b, FiniteListing (D a b)) :
    (sigmaListing first (fun a => sigmaListing (second a) (third a))).elements.length=
      (first.elements.map (fun a => ((second a).elements.map (fun b => (third a b).elements.length)).sum)).sum := by
  refine (listSigma_length first.elements (fun a => (sigmaListing (second a) (third a)).elements)).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  exact listSigma_length (second a).elements (fun b => (third a b).elements)

theorem selfcore_independent_flat_valid_WHOLE_population_count {C : Type}
    (vertices : FiniteListing C) (point mark : C) (levels : List SelfcoreLiteralMLevel) (size : Nat) :
    finiteCardinality ⟨selfcoreIndependentFlatValidWholePayloadListing vertices point mark levels size⟩=
      selfcoreIndependentFlatValidWholePopulationCount vertices point mark levels size := by
  let labels := selfcoreIndependentFlatValidWholeProductLabels vertices point mark levels size
  have moved := cardinality_bijection ⟨selfcoreIndependentFlatValidWholePayloadListing vertices point mark levels size⟩
    ⟨selfcoreIndependentFlatValidWholeProductListing vertices point mark levels size⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [moved,cardinality_from_listing _ (selfcoreIndependentFlatValidWholeProductListing vertices point mark levels size)]
  exact selfcore_independent_nested_population_listing_length
    (selfcoreIndependentFlatValidReturnedListing vertices point mark)
    (fun _ => flatMarkedWholeValidGraphListing (finListing (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (fun returned primitive => selfcoreLiteralNativeSeedWholeMatrixCodeListing levels
      (selfcoreIndependentReturnedSeed vertices point mark returned.val)
      (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))

noncomputable def selfcoreIndependentRosterWholePopulationCount {C : Type}
    (vertices : FiniteListing C) (point mark : C) (sizes : List Nat) (size : Nat) : Nat :=
  ((selfcoreIndependentMPrimitiveRosterListing sizes).elements.map (fun graphs =>
    selfcoreIndependentFlatValidWholePopulationCount vertices point mark (selfcoreIndependentMPrimitiveRosterAssemble sizes graphs) size)).sum

theorem selfcore_independent_roster_WHOLE_population_count {C : Type}
    (vertices : FiniteListing C) (point mark : C) (sizes : List Nat) (size : Nat) :
    finiteCardinality ⟨selfcoreIndependentRosterWholePayloadListing vertices point mark sizes size⟩=
      selfcoreIndependentRosterWholePopulationCount vertices point mark sizes size := by
  refine (cardinality_sigma (selfcoreIndependentMPrimitiveRosterListing sizes)
    (fun graphs => ⟨selfcoreIndependentFlatValidWholePayloadListing vertices point mark (selfcoreIndependentMPrimitiveRosterAssemble sizes graphs) size⟩)
    ⟨selfcoreIndependentRosterWholePayloadListing vertices point mark sizes size⟩).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro graphs _
  exact selfcore_independent_flat_valid_WHOLE_population_count vertices point mark _ size

section
variable {C : Type} (vertices : FiniteListing C) (point mark : C) (sizes : List Nat) (size : Nat)
  (fat : ∃ a : C,a≠mark) {flag : Bool}
  (frame : SelfcoreChainLabelFrame (selfcoreIndependentSizeOuterRoot sizes C size)
    (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark)) sizes.length flag)
  (owners : ∀ a,(frame.owner a).val=selfcoreIndependentSizeOuterOwner sizes size a)
  (entries : ∀ i : Fin (sizes.length+2),frame.entry i=selfcoreIndependentSizeOuterEntries sizes point size i.val)

noncomputable def selfcoreIndependentRosterWholeGenuinePopulationLabels :
    LabelIso (SelfcoreIndependentRosterWholePayload vertices point mark sizes size)
      (SelfcoreOriginalIndependentFrameGraphs (selfcoreIndependentSizeOuterListing sizes vertices size) frame) where
  forward := selfcoreIndependentRosterWholeGenuineGraphMap vertices point mark sizes size fat frame owners entries
  backward := fun graph => Classical.choose
    (selfcore_independent_roster_WHOLE_GENUINE_graph_map_surjective vertices point mark sizes size fat frame owners entries graph)
  right_inverse := fun graph => Classical.choose_spec
    (selfcore_independent_roster_WHOLE_GENUINE_graph_map_surjective vertices point mark sizes size fat frame owners entries graph)
  left_inverse := by
    intro payload
    apply (selfcore_independent_roster_WHOLE_GENUINE_graph_map_bijective vertices point mark sizes size fat frame owners entries).1
    exact Classical.choose_spec
      (selfcore_independent_roster_WHOLE_GENUINE_graph_map_surjective vertices point mark sizes size fat frame owners entries _)

include fat owners entries in
theorem selfcore_original_GENUINE_common_frame_ENTIRE_population_count :
    finiteCardinality ⟨selfcoreOriginalIndependentFrameGraphListing
      (selfcoreIndependentSizeOuterListing sizes vertices size) frame⟩=
      selfcoreIndependentRosterWholePopulationCount vertices point mark sizes size := by
  let labels := selfcoreIndependentRosterWholeGenuinePopulationLabels vertices point mark sizes size fat frame owners entries
  have moved := cardinality_bijection ⟨selfcoreIndependentRosterWholePayloadListing vertices point mark sizes size⟩
    ⟨selfcoreOriginalIndependentFrameGraphListing (selfcoreIndependentSizeOuterListing sizes vertices size) frame⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact moved.symm.trans (selfcore_independent_roster_WHOLE_population_count vertices point mark sizes size)
end

theorem selfcore_independent_population_sum_integer {A : Type} (items : List A) (weight : A → Nat) :
    ((items.map weight).sum : Int)=(items.map (fun a => (weight a : Int))).sum := by
  induction items with
  | nil => rfl
  | cons a rest ih => simp only [List.map_cons,List.sum_cons,Int.natCast_add,ih]

noncomputable def selfcoreIndependentWholeSeedNativeFsum {C : Type}
    (vertices : FiniteListing C) (point mark : C) (levels : List SelfcoreLiteralMLevel) (size : Nat)
    (returned : SelfcoreTowerReturnGraph C point)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩) : Int :=
  let seed := selfcoreIndependentReturnedSeed vertices point mark returned
  standaloneValidHeaderSelfcoreFsumRaw
    (selfcoreNativeChainSourceHistory levels
      [(subtypeListing seed.vertices (fun a => seed.returned.graph.val (some a) none)).elements.length])
    (selfcoreNativeChainSourceDegrees levels
      (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))

theorem selfcore_independent_WHOLE_seed_population_native_fsum_count {C : Type}
    (vertices : FiniteListing C) (point mark : C) (levels : List SelfcoreLiteralMLevel) (size : Nat)
    (returned : SelfcoreTowerReturnGraph C point)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩) :
    ((selfcoreLiteralNativeSeedWholeMatrixCodeListing levels
      (selfcoreIndependentReturnedSeed vertices point mark returned)
      (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q))).elements.length : Int)=
      selfcoreIndependentWholeSeedNativeFsum vertices point mark levels size returned primitive := by
  let seed := selfcoreIndependentReturnedSeed vertices point mark returned
  let degree := selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)
  exact (congrArg (fun n : Nat => (n : Int)) (cardinality_from_listing
    ⟨selfcoreLiteralNativeSeedWholeMatrixCodeListing levels seed degree⟩
    (selfcoreLiteralNativeSeedWholeMatrixCodeListing levels seed degree))).symm.trans
      (selfcore_actual_NATIVE_WHOLE_seed_chain_final_A_literal_raw_fsum_count levels seed [] degree)

noncomputable def selfcoreIndependentFlatValidWholeNativeCount {C : Type}
    (vertices : FiniteListing C) (point mark : C) (levels : List SelfcoreLiteralMLevel) (size : Nat) : Int :=
  ((selfcoreIndependentFlatValidReturnedListing vertices point mark).elements.map (fun returned =>
    ((flatMarkedWholeValidGraphListing (finListing (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩).elements.map (fun primitive =>
      selfcoreIndependentWholeSeedNativeFsum vertices point mark levels size returned.val primitive)).sum)).sum

theorem selfcore_independent_flat_valid_WHOLE_population_native_count {C : Type}
    (vertices : FiniteListing C) (point mark : C) (levels : List SelfcoreLiteralMLevel) (size : Nat) :
    (selfcoreIndependentFlatValidWholePopulationCount vertices point mark levels size : Int)=
      selfcoreIndependentFlatValidWholeNativeCount vertices point mark levels size := by
  refine (selfcore_independent_population_sum_integer
    (selfcoreIndependentFlatValidReturnedListing vertices point mark).elements _).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro returned _
  refine (selfcore_independent_population_sum_integer
    (flatMarkedWholeValidGraphListing (finListing (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩).elements _).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro primitive _
  exact selfcore_independent_WHOLE_seed_population_native_fsum_count vertices point mark levels size returned.val primitive

noncomputable def selfcoreIndependentRosterWholeNativeCount {C : Type}
    (vertices : FiniteListing C) (point mark : C) (sizes : List Nat) (size : Nat) : Int :=
  ((selfcoreIndependentMPrimitiveRosterListing sizes).elements.map (fun graphs =>
    selfcoreIndependentFlatValidWholeNativeCount vertices point mark (selfcoreIndependentMPrimitiveRosterAssemble sizes graphs) size)).sum

theorem selfcore_independent_roster_WHOLE_population_native_count {C : Type}
    (vertices : FiniteListing C) (point mark : C) (sizes : List Nat) (size : Nat) :
    (selfcoreIndependentRosterWholePopulationCount vertices point mark sizes size : Int)=
      selfcoreIndependentRosterWholeNativeCount vertices point mark sizes size := by
  refine (selfcore_independent_population_sum_integer (selfcoreIndependentMPrimitiveRosterListing sizes).elements _).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro graphs _
  exact selfcore_independent_flat_valid_WHOLE_population_native_count vertices point mark _ size

theorem selfcore_original_GENUINE_common_frame_ENTIRE_native_fsum_population_count
    {C : Type} (vertices : FiniteListing C) (point mark : C) (sizes : List Nat) (size : Nat)
    (fat : ∃ a : C,a≠mark) {flag : Bool}
    (frame : SelfcoreChainLabelFrame (selfcoreIndependentSizeOuterRoot sizes C size)
      (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark)) sizes.length flag)
    (owners : ∀ a,(frame.owner a).val=selfcoreIndependentSizeOuterOwner sizes size a)
    (entries : ∀ i : Fin (sizes.length+2),frame.entry i=selfcoreIndependentSizeOuterEntries sizes point size i.val) :
    (finiteCardinality ⟨selfcoreOriginalIndependentFrameGraphListing
      (selfcoreIndependentSizeOuterListing sizes vertices size) frame⟩ : Int)=
      selfcoreIndependentRosterWholeNativeCount vertices point mark sizes size :=
  (congrArg (fun n : Nat => (n : Int))
    (selfcore_original_GENUINE_common_frame_ENTIRE_population_count vertices point mark sizes size fat frame owners entries)).trans
    (selfcore_independent_roster_WHOLE_population_native_count vertices point mark sizes size)

end ReducibleFlow.Formal

-- FR379: original graph frame uniqueness and exact physical-profile grouping.
namespace ReducibleFlow.Formal
open Classical

theorem selfcore_original_GENUINE_graph_ENTIRE_physical_frame_unique
    {V : Type} (vertices : FiniteListing V) {h m : V} {depth : Nat} {flag : Bool}
    (first second : SelfcoreChainLabelFrame h m depth flag) (graph : StrongRootedGraph V h)
    (left : SelfcoreOriginalIndependentFrameGraphCondition vertices first graph)
    (right : SelfcoreOriginalIndependentFrameGraphCondition vertices second graph) : first=second := by
  let actual := selfcoreOriginalTwoMarkGraphState vertices h m graph
  obtain ⟨_,_,physical,least,owners,entries⟩ := left
  obtain ⟨_,_,other,otherLeast,otherOwners,otherEntries⟩ := right
  have hierarchy := (hierarchy_characterization actual.vertices.elements actual.vertices.complete
    (actual.strong actual.header)).mp actual.headerValid
  have flow : FlowOn actual.relation (fun _ => True) actual.header :=
    fun a _ => by simpa only [inside_true_eq] using actual.strong actual.header a
  have terminal := hierarchy_least_fat_mark_node_unique hierarchy flow m least.1 otherLeast.1
    least.2.1 otherLeast.2.1 least.2.2.1 otherLeast.2.2.1 least.2.2.2 otherLeast.2.2.2
  have joined := fun i bound => tower_ancestor_same_terminal_prefix actual physical other terminal.1 i bound bound
  apply selfcore_chain_label_frame_ext first second
  · funext a
    have stratum := (tower_physical_stratum_owner_iff actual physical a (first.owner a)).mp (owners a)
    have moved : TowerPhysicalStratum actual other (first.owner a) a := by
      refine ⟨?_,?_⟩
      · exact (joined (first.owner a).val (by omega)).1 ▸ stratum.1
      · intro before
        have regions := (joined ((first.owner a).val+1) (by omega)).1
        exact fun hit => stratum.2 before (regions.symm ▸ hit)
    exact ((tower_physical_stratum_owner_iff actual other a (first.owner a)).mpr moved).symm.trans (otherOwners a)
  · funext i
    exact (entries i).symm.trans ((joined i.val (by omega)).2.trans (otherEntries i))

noncomputable def SelfcoreOriginalGenuineProfileGraphs {V : Type} (vertices : FiniteListing V)
    {h m : V} {depth : Nat} {flag : Bool}
    (profile : ColorPopulationVector (selfcoreChainOrdinaryListing vertices h m) (Fin (depth+2))) :=
  {graph : StrongRootedGraph V h // ∃ frame : SelfcoreChainLabelFrame h m depth flag,
    selfcoreChainFramePopulation vertices frame=profile ∧ SelfcoreOriginalIndependentFrameGraphCondition vertices frame graph}

noncomputable def selfcoreOriginalGenuineProfileGraphListing {V : Type} (vertices : FiniteListing V)
    {h m : V} {depth : Nat} {flag : Bool}
    (profile : ColorPopulationVector (selfcoreChainOrdinaryListing vertices h m) (Fin (depth+2))) :
    FiniteListing (SelfcoreOriginalGenuineProfileGraphs vertices (flag := flag) profile) :=
  subtypeListing (strongRootedGraphListing vertices h) _

noncomputable def SelfcoreOriginalGenuineProfileFramedGraphs {V : Type} (vertices : FiniteListing V)
    {h m : V} {depth : Nat} {flag : Bool}
    (profile : ColorPopulationVector (selfcoreChainOrdinaryListing vertices h m) (Fin (depth+2))) :=
  (frame : {frame : SelfcoreChainLabelFrame h m depth flag // selfcoreChainFramePopulation vertices frame=profile}) ×
    SelfcoreOriginalIndependentFrameGraphs vertices frame.val

theorem selfcore_original_genuine_profile_framed_ENTIRE_ext {V : Type} (vertices : FiniteListing V)
    {h m : V} {depth : Nat} {flag : Bool}
    {profile : ColorPopulationVector (selfcoreChainOrdinaryListing vertices h m) (Fin (depth+2))}
    (first second : SelfcoreOriginalGenuineProfileFramedGraphs vertices (flag := flag) profile)
    (frames : first.fst.val=second.fst.val) (graphs : first.snd.val=second.snd.val) : first=second := by
  rcases first with ⟨⟨first,fp⟩,fg⟩
  rcases second with ⟨⟨second,sp⟩,sg⟩
  dsimp only at frames
  cases frames
  have same : fg=sg := Subtype.ext graphs
  cases same
  rfl

noncomputable def selfcoreOriginalGenuineProfileFrameGraphLabels {V : Type} (vertices : FiniteListing V)
    {h m : V} {depth : Nat} {flag : Bool}
    (profile : ColorPopulationVector (selfcoreChainOrdinaryListing vertices h m) (Fin (depth+2))) :
    LabelIso (SelfcoreOriginalGenuineProfileFramedGraphs vertices (flag := flag) profile)
      (SelfcoreOriginalGenuineProfileGraphs vertices (flag := flag) profile) where
  forward := fun data => ⟨data.snd.val,data.fst.val,data.fst.property,data.snd.property⟩
  backward := fun graph => ⟨⟨Classical.choose graph.property,(Classical.choose_spec graph.property).1⟩,
    ⟨graph.val,(Classical.choose_spec graph.property).2⟩⟩
  right_inverse := fun _ => rfl
  left_inverse := by
    intro data
    apply selfcore_original_genuine_profile_framed_ENTIRE_ext vertices
    · exact selfcore_original_GENUINE_graph_ENTIRE_physical_frame_unique vertices _ data.fst.val data.snd.val
        (Classical.choose_spec (show ∃ frame, selfcoreChainFramePopulation vertices frame=profile ∧
          SelfcoreOriginalIndependentFrameGraphCondition vertices frame data.snd.val from
          ⟨data.fst.val,data.fst.property,data.snd.property⟩)).2 data.snd.property
    · rfl

noncomputable def selfcoreOriginalGenuineProfileFramedGraphListing {V : Type} (vertices : FiniteListing V)
    {h m : V} (different : m≠h) (depth : Nat) (flag : Bool)
    (profile : ColorPopulationVector (selfcoreChainOrdinaryListing vertices h m) (Fin (depth+2))) :
    FiniteListing (SelfcoreOriginalGenuineProfileFramedGraphs vertices (flag := flag) profile) :=
  sigmaListing (selfcoreChainFixedProfileListing vertices different depth flag profile) (fun frame =>
    selfcoreOriginalIndependentFrameGraphListing vertices frame.val)

theorem selfcore_original_GENUINE_fixed_profile_ENTIRE_graph_count
    {V : Type} (vertices : FiniteListing V) {h m : V} (different : m≠h) {depth : Nat} {flag : Bool}
    (chosen : SelfcoreChainLabelFrame h m depth flag) :
    (finiteCardinality ⟨selfcoreOriginalGenuineProfileGraphListing vertices (flag := flag)
      (selfcoreChainFramePopulation vertices chosen)⟩ : Int)=
    (numericPopulationSequentialCoefficient (selfcoreChainOrdinaryListing vertices h m).elements.length
      (finListing (depth+2)).elements (fun i => (selfcoreChainFramePopulation vertices chosen i).val) : Int)*
      selfcoreChainProfileWeight vertices h m depth flag (selfcoreChainFramePopulation vertices chosen)*
      (finiteCardinality ⟨selfcoreOriginalIndependentFrameGraphListing vertices chosen⟩ : Int) := by
  let profile := selfcoreChainFramePopulation vertices chosen
  let frames := selfcoreChainFixedProfileListing vertices different depth flag profile
  let fibers := fun frame : {frame : SelfcoreChainLabelFrame h m depth flag // selfcoreChainFramePopulation vertices frame=profile} =>
    selfcoreOriginalIndependentFrameGraphListing vertices frame.val
  let labels := selfcoreOriginalGenuineProfileFrameGraphLabels vertices (flag := flag) profile
  have moved := cardinality_bijection ⟨selfcoreOriginalGenuineProfileFramedGraphListing vertices different depth flag profile⟩
    ⟨selfcoreOriginalGenuineProfileGraphListing vertices (flag := flag) profile⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  have parts := cardinality_sigma frames (fun frame => ⟨fibers frame⟩)
    ⟨selfcoreOriginalGenuineProfileFramedGraphListing vertices different depth flag profile⟩
  have grouped := (congrArg (fun n : Nat => (n : Int)) (moved.symm.trans parts)).trans
    (sum_map_nat_cast frames.elements (fun frame => finiteCardinality ⟨fibers frame⟩)).symm
  have values : ∀ frame ∈ frames.elements,
      (finiteCardinality ⟨fibers frame⟩ : Int)=(finiteCardinality ⟨selfcoreOriginalIndependentFrameGraphListing vertices chosen⟩ : Int) := by
    intro frame _
    apply congrArg (fun n : Nat => (n : Int))
    apply selfcore_original_ANY_equal_profile_frames_GENUINE_graph_fiber_count vertices different frame.val chosen
    intro i
    exact congrArg (fun profile => (profile i).val) frame.property
  have constant := congrArg List.sum (List.map_congr_left values)
  have count := selfcore_chain_fixed_profile_exact_label_count vertices different depth flag profile
  have result := grouped.trans (constant.trans (finite_listing_constant_integer frames
    (finiteCardinality ⟨selfcoreOriginalIndependentFrameGraphListing vertices chosen⟩ : Int)))
  exact (result.trans (Int.mul_comm _ _)).trans (congrArg (fun n : Int => n*(finiteCardinality ⟨selfcoreOriginalIndependentFrameGraphListing vertices chosen⟩ : Int)) count)

theorem selfcore_original_GENUINE_common_stock_fixed_profile_ENTIRE_native_count
    {C : Type} (vertices : FiniteListing C) (point mark : C) (sizes : List Nat) (size : Nat)
    (fat : ∃ a : C,a≠mark) {flag : Bool}
    (frame : SelfcoreChainLabelFrame (selfcoreIndependentSizeOuterRoot sizes C size)
      (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark)) sizes.length flag)
    (owners : ∀ a,(frame.owner a).val=selfcoreIndependentSizeOuterOwner sizes size a)
    (entries : ∀ i : Fin (sizes.length+2),frame.entry i=selfcoreIndependentSizeOuterEntries sizes point size i.val) :
    (finiteCardinality ⟨selfcoreOriginalGenuineProfileGraphListing
      (selfcoreIndependentSizeOuterListing sizes vertices size) (flag := flag)
      (selfcoreChainFramePopulation (selfcoreIndependentSizeOuterListing sizes vertices size) frame)⟩ : Int)=
    (numericPopulationSequentialCoefficient
      (selfcoreChainOrdinaryListing (selfcoreIndependentSizeOuterListing sizes vertices size)
        (selfcoreIndependentSizeOuterRoot sizes C size) (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark))).elements.length
      (finListing (sizes.length+2)).elements (fun i =>
        (selfcoreChainFramePopulation (selfcoreIndependentSizeOuterListing sizes vertices size) frame i).val) : Int)*
    selfcoreChainProfileWeight (selfcoreIndependentSizeOuterListing sizes vertices size)
      (selfcoreIndependentSizeOuterRoot sizes C size) (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark))
      sizes.length flag (selfcoreChainFramePopulation (selfcoreIndependentSizeOuterListing sizes vertices size) frame)*
    selfcoreIndependentRosterWholeNativeCount vertices point mark sizes size := by
  have different : (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark) : SelfcoreIndependentSizeOuterCarrier sizes C size)≠
      selfcoreIndependentSizeOuterRoot sizes C size := by intro same; cases same
  have grouped := selfcore_original_GENUINE_fixed_profile_ENTIRE_graph_count
    (selfcoreIndependentSizeOuterListing sizes vertices size) different frame
  have native := selfcore_original_GENUINE_common_frame_ENTIRE_native_fsum_population_count
    vertices point mark sizes size fat frame owners entries
  exact grouped.trans (congrArg (fun n : Int =>
    (numericPopulationSequentialCoefficient
      (selfcoreChainOrdinaryListing (selfcoreIndependentSizeOuterListing sizes vertices size)
        (selfcoreIndependentSizeOuterRoot sizes C size) (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark))).elements.length
      (finListing (sizes.length+2)).elements (fun i =>
        (selfcoreChainFramePopulation (selfcoreIndependentSizeOuterListing sizes vertices size) frame i).val) : Int)*
    selfcoreChainProfileWeight (selfcoreIndependentSizeOuterListing sizes vertices size)
      (selfcoreIndependentSizeOuterRoot sizes C size) (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark))
      sizes.length flag (selfcoreChainFramePopulation (selfcoreIndependentSizeOuterListing sizes vertices size) frame)*n) native)

noncomputable def SelfcoreOriginalGenuineDepthGraphs {V : Type} (vertices : FiniteListing V)
    (h m : V) (depth : Nat) (flag : Bool) :=
  {graph : StrongRootedGraph V h // ∃ frame : SelfcoreChainLabelFrame h m depth flag,
    SelfcoreOriginalIndependentFrameGraphCondition vertices frame graph}

noncomputable def selfcoreOriginalGenuineDepthGraphListing {V : Type} (vertices : FiniteListing V)
    (h m : V) (depth : Nat) (flag : Bool) : FiniteListing (SelfcoreOriginalGenuineDepthGraphs vertices h m depth flag) :=
  subtypeListing (strongRootedGraphListing vertices h) _

noncomputable def SelfcoreOriginalGenuineDepthProfileGraphs {V : Type} (vertices : FiniteListing V)
    (h m : V) (depth : Nat) (flag : Bool) :=
  (profile : ColorPopulationVector (selfcoreChainOrdinaryListing vertices h m) (Fin (depth+2))) ×
    SelfcoreOriginalGenuineProfileGraphs vertices (flag := flag) profile

theorem selfcore_original_genuine_depth_profile_ENTIRE_ext {V : Type} (vertices : FiniteListing V)
    {h m : V} {depth : Nat} {flag : Bool}
    (first second : SelfcoreOriginalGenuineDepthProfileGraphs vertices h m depth flag)
    (graphs : first.snd.val=second.snd.val) : first=second := by
  obtain ⟨ff,fp,fg⟩ := first.snd.property
  obtain ⟨sf,sp,sg⟩ := second.snd.property
  have frames := selfcore_original_GENUINE_graph_ENTIRE_physical_frame_unique vertices ff sf first.snd.val fg (graphs.symm ▸ sg)
  have profiles : first.fst=second.fst := fp.symm.trans ((congrArg (selfcoreChainFramePopulation vertices) frames).trans sp)
  rcases first with ⟨first,firstGraph⟩
  rcases second with ⟨second,secondGraph⟩
  dsimp only at profiles
  cases profiles
  have same : firstGraph=secondGraph := Subtype.ext graphs
  cases same
  rfl

noncomputable def selfcoreOriginalGenuineDepthProfileLabels {V : Type} (vertices : FiniteListing V)
    (h m : V) (depth : Nat) (flag : Bool) :
    LabelIso (SelfcoreOriginalGenuineDepthProfileGraphs vertices h m depth flag)
      (SelfcoreOriginalGenuineDepthGraphs vertices h m depth flag) where
  forward := fun data => ⟨data.snd.val,by obtain ⟨frame,_,condition⟩ := data.snd.property; exact ⟨frame,condition⟩⟩
  backward := fun graph => ⟨selfcoreChainFramePopulation vertices (Classical.choose graph.property),
    ⟨graph.val,Classical.choose graph.property,rfl,Classical.choose_spec graph.property⟩⟩
  right_inverse := fun _ => rfl
  left_inverse := fun data => selfcore_original_genuine_depth_profile_ENTIRE_ext vertices _ data rfl

noncomputable def selfcoreOriginalGenuineDepthProfileGraphListing {V : Type} (vertices : FiniteListing V)
    (h m : V) (depth : Nat) (flag : Bool) : FiniteListing (SelfcoreOriginalGenuineDepthProfileGraphs vertices h m depth flag) :=
  sigmaListing (colorPopulationVectorListing (selfcoreChainOrdinaryListing vertices h m) (finListing (depth+2)))
    (fun profile => selfcoreOriginalGenuineProfileGraphListing vertices (flag := flag) profile)

theorem selfcore_original_GENUINE_depth_ENTIRE_profile_graph_sum {V : Type} (vertices : FiniteListing V)
    (h m : V) (depth : Nat) (flag : Bool) :
    (finiteCardinality ⟨selfcoreOriginalGenuineDepthGraphListing vertices h m depth flag⟩ : Int)=
      ((colorPopulationVectorListing (selfcoreChainOrdinaryListing vertices h m) (finListing (depth+2))).elements.map
        (fun profile => (finiteCardinality ⟨selfcoreOriginalGenuineProfileGraphListing vertices (flag := flag) profile⟩ : Int))).sum := by
  let labels := selfcoreOriginalGenuineDepthProfileLabels vertices h m depth flag
  have moved := cardinality_bijection ⟨selfcoreOriginalGenuineDepthProfileGraphListing vertices h m depth flag⟩
    ⟨selfcoreOriginalGenuineDepthGraphListing vertices h m depth flag⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  have parts := cardinality_sigma
    (colorPopulationVectorListing (selfcoreChainOrdinaryListing vertices h m) (finListing (depth+2)))
    (fun profile => ⟨selfcoreOriginalGenuineProfileGraphListing vertices (flag := flag) profile⟩)
    ⟨selfcoreOriginalGenuineDepthProfileGraphListing vertices h m depth flag⟩
  exact (congrArg (fun n : Nat => (n : Int)) (moved.symm.trans parts)).trans (sum_map_nat_cast _ _).symm

end ReducibleFlow.Formal

-- FR380: cross-carrier genuine graph inverses and original-label native count.
namespace ReducibleFlow.Formal
open Classical
theorem selfcore_original_cross_carrier_frame_graph_condition_TRANSPORT
    {V W : Type} (vertices : FiniteListing V) (others : FiniteListing W) {h m : V} {j n : W} {depth : Nat} {flag : Bool}
    (first : SelfcoreChainLabelFrame h m depth flag)
    (second : SelfcoreChainLabelFrame j n depth flag)
    (labels : ColoredLabelIso first.owner second.owner)
    (entries : ∀ i,labels.val.forward (first.entry i)=second.entry i)
    (roots : labels.val.forward h=j) (marked : labels.val.forward m=n)
    (graph : StrongRootedGraph V h)
    (condition : SelfcoreOriginalIndependentFrameGraphCondition vertices first graph) :
    SelfcoreOriginalIndependentFrameGraphCondition others second
      (transportStrongRootedGraph labels.val others roots graph) := by
  let old := selfcoreOriginalTwoMarkGraphState vertices h m graph
  let newGraph := transportStrongRootedGraph labels.val others roots graph
  let new := selfcoreOriginalTwoMarkGraphState others j n newGraph
  let iso : GraphIso old.relation new.relation := transportedRelationIso labels.val graph.val
  have rootIso : iso.forward old.header=new.header := roots
  have markIso : iso.forward m=n := marked
  have marks : ∀ a,old.marks a ↔ new.marks (iso.forward a) := by
    intro a
    change (a=h ∨ a=m) ↔ (labels.val.forward a=j ∨ labels.val.forward a=n)
    constructor
    · rintro (atRoot | atMark)
      · exact Or.inl ((congrArg labels.val.forward atRoot).trans roots)
      · exact Or.inr ((congrArg labels.val.forward atMark).trans marked)
    · rintro (atRoot | atMark)
      · exact Or.inl (label_iso_injective labels.val (atRoot.trans roots.symm))
      · exact Or.inr (label_iso_injective labels.val (atMark.trans marked.symm))
  obtain ⟨valid,shape,physical,least,owners,oldEntries⟩ := condition
  let moved := selfcoreOriginalAncestorFrameGraphIsoTransport old new iso rootIso physical
  have movedLeast : OriginalLeastFatMarkNode new n (moved.region (depth+1)) (moved.header (depth+1)) := by
    have result := selfcore_original_least_fat_node_graph_iso_transport old new iso rootIso m _ _ least
    change OriginalLeastFatMarkNode new (iso.forward m) (moved.region (depth+1)) (moved.header (depth+1)) at result
    simpa only [markIso] using result
  refine ⟨?_,marked_core_selfcore_shape_relabel old new iso rootIso marks shape,moved,movedLeast,?_,?_⟩
  · have movedValid := (marked_state_root_validity_relabel old new iso m).mp valid
    change T1T2Collapse newGraph.val (iso.forward m) at movedValid
    rw [markIso] at movedValid
    exact movedValid
  · intro a
    have oldOwner := (tower_physical_stratum_owner_iff old physical (labels.val.backward a)
      (towerPhysicalStratumOwner old physical (labels.val.backward a))).mp rfl
    have newOwner : TowerPhysicalStratum new moved
        (towerPhysicalStratumOwner old physical (labels.val.backward a)) a := oldOwner
    have chosen := (tower_physical_stratum_owner_iff new moved a _).mpr newOwner
    exact chosen.trans ((owners (labels.val.backward a)).trans
      (colored_label_inverse_tag first.owner second.owner labels a))
  · intro i
    change labels.val.forward (physical.header i.val)=second.entry i
    exact (congrArg labels.val.forward (oldEntries i)).trans (entries i)

noncomputable def selfcoreOriginalCrossCarrierFrameGraphTransport
    {V W : Type} (vertices : FiniteListing V) (others : FiniteListing W) {h m : V} {j n : W} {depth : Nat} {flag : Bool}
    (first : SelfcoreChainLabelFrame h m depth flag)
    (second : SelfcoreChainLabelFrame j n depth flag)
    (labels : ColoredLabelIso first.owner second.owner)
    (entries : ∀ i,labels.val.forward (first.entry i)=second.entry i)
    (roots : labels.val.forward h=j) (marked : labels.val.forward m=n)
    (graph : SelfcoreOriginalIndependentFrameGraphs vertices first) :
    SelfcoreOriginalIndependentFrameGraphs others second :=
  ⟨transportStrongRootedGraph labels.val others roots graph.val,
    selfcore_original_cross_carrier_frame_graph_condition_TRANSPORT vertices others first second labels entries roots marked graph.val graph.property⟩

noncomputable def selfcoreOriginalCrossCarrierFrameGraphLabels
    {V W : Type} (vertices : FiniteListing V) (others : FiniteListing W) {h m : V} {j n : W} {depth : Nat} {flag : Bool}
    (first : SelfcoreChainLabelFrame h m depth flag)
    (second : SelfcoreChainLabelFrame j n depth flag)
    (labels : ColoredLabelIso first.owner second.owner)
    (entries : ∀ i,labels.val.forward (first.entry i)=second.entry i)
    (roots : labels.val.forward h=j) (marked : labels.val.forward m=n) :
    LabelIso (SelfcoreOriginalIndependentFrameGraphs vertices first) (SelfcoreOriginalIndependentFrameGraphs others second) := by
  let inverse : ColoredLabelIso second.owner first.owner :=
    ⟨labels.val.symm,colored_label_inverse_tag first.owner second.owner labels⟩
  have inverseEntries : ∀ i,labels.val.backward (second.entry i)=first.entry i :=
    fun i => (congrArg labels.val.backward (entries i)).symm.trans (labels.val.left_inverse _)
  have inverseRoot : labels.val.backward j=h := (congrArg labels.val.backward roots).symm.trans (labels.val.left_inverse h)
  have inverseMark : labels.val.backward n=m := (congrArg labels.val.backward marked).symm.trans (labels.val.left_inverse m)
  exact {
    forward := selfcoreOriginalCrossCarrierFrameGraphTransport vertices others first second labels entries roots marked
    backward := selfcoreOriginalCrossCarrierFrameGraphTransport others vertices second first inverse inverseEntries inverseRoot inverseMark
    left_inverse := fun graph => Subtype.ext (Subtype.ext (transported_relation_roundtrip labels.val graph.val.val))
    right_inverse := fun graph => Subtype.ext (Subtype.ext (transported_relation_roundtrip labels.val.symm graph.val.val)) }

theorem selfcore_original_CROSS_carrier_equal_profile_GENUINE_graph_fiber_count
    {V W : Type} (vertices : FiniteListing V) (others : FiniteListing W) {h m : V} {j n : W} (different : m≠h) (otherDifferent : n≠j) {depth : Nat} {flag : Bool}
    (first : SelfcoreChainLabelFrame h m depth flag)
    (second : SelfcoreChainLabelFrame j n depth flag)
    (profiles : ∀ i,(selfcoreChainFramePopulation vertices first i).val=(selfcoreChainFramePopulation others second i).val) :
    finiteCardinality ⟨selfcoreOriginalIndependentFrameGraphListing vertices first⟩=
      finiteCardinality ⟨selfcoreOriginalIndependentFrameGraphListing others second⟩ := by
  let same := selfcore_independent_frame_equal_ordinary_profiles_ALL_fiber_sizes vertices others different otherDifferent first second profiles
  let labels := selfcoreIndependentEqualPopulationFrameLabels vertices others first second same
  have pins := selfcore_independent_equal_population_frame_ALL_coordinates vertices others first second same
  let graphs := selfcoreOriginalCrossCarrierFrameGraphLabels vertices others first second labels pins.1 pins.2.1 pins.2.2
  exact cardinality_bijection _ _ graphs.forward graphs.backward graphs.left_inverse graphs.right_inverse

section
variable {V C : Type} (original : FiniteListing V) {h m : V} (different : m≠h)
  (vertices : FiniteListing C) (point mark : C) (sizes : List Nat) (size : Nat)
  (fat : ∃ a : C,a≠mark) {flag : Bool}
  (chosen : SelfcoreChainLabelFrame h m sizes.length flag)
  (stock : SelfcoreChainLabelFrame (selfcoreIndependentSizeOuterRoot sizes C size)
    (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark)) sizes.length flag)
  (owners : ∀ a,(stock.owner a).val=selfcoreIndependentSizeOuterOwner sizes size a)
  (entries : ∀ i : Fin (sizes.length+2),stock.entry i=selfcoreIndependentSizeOuterEntries sizes point size i.val)
  (profiles : ∀ i,(selfcoreChainFramePopulation original chosen i).val=
    (selfcoreChainFramePopulation (selfcoreIndependentSizeOuterListing sizes vertices size) stock i).val)
include different fat owners entries profiles in
theorem selfcore_original_ANY_carrier_realized_profile_GENUINE_native_fiber_count :
    (finiteCardinality ⟨selfcoreOriginalIndependentFrameGraphListing original chosen⟩ : Int)=
      selfcoreIndependentRosterWholeNativeCount vertices point mark sizes size := by
  have otherDifferent : (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark) : SelfcoreIndependentSizeOuterCarrier sizes C size)≠
      selfcoreIndependentSizeOuterRoot sizes C size := by intro same; cases same
  have moved := selfcore_original_CROSS_carrier_equal_profile_GENUINE_graph_fiber_count
    original (selfcoreIndependentSizeOuterListing sizes vertices size) different otherDifferent chosen stock profiles
  exact (congrArg (fun n : Nat => (n : Int)) moved).trans
    (selfcore_original_GENUINE_common_frame_ENTIRE_native_fsum_population_count vertices point mark sizes size fat stock owners entries)

include different fat owners entries profiles in
theorem selfcore_original_ANY_carrier_realized_profile_ENTIRE_native_graph_count :
    (finiteCardinality ⟨selfcoreOriginalGenuineProfileGraphListing original (flag := flag)
      (selfcoreChainFramePopulation original chosen)⟩ : Int)=
      (numericPopulationSequentialCoefficient
        (selfcoreChainOrdinaryListing original h m).elements.length
        (finListing (sizes.length+2)).elements (fun i => (selfcoreChainFramePopulation original chosen i).val) : Int)*
      selfcoreChainProfileWeight original h m sizes.length flag (selfcoreChainFramePopulation original chosen)*
      selfcoreIndependentRosterWholeNativeCount vertices point mark sizes size := by
  have grouped := selfcore_original_GENUINE_fixed_profile_ENTIRE_graph_count original different chosen
  have native := selfcore_original_ANY_carrier_realized_profile_GENUINE_native_fiber_count
    original different vertices point mark sizes size fat chosen stock owners entries profiles
  exact grouped.trans (congrArg (fun n : Int =>
    (numericPopulationSequentialCoefficient
        (selfcoreChainOrdinaryListing original h m).elements.length
        (finListing (sizes.length+2)).elements (fun i => (selfcoreChainFramePopulation original chosen i).val) : Int)*
      selfcoreChainProfileWeight original h m sizes.length flag (selfcoreChainFramePopulation original chosen)*n) native)
end
end ReducibleFlow.Formal

-- FR381: independent size-stock frame construction and unconditional stock/native counts.
namespace ReducibleFlow.Formal
open Classical

theorem selfcore_independent_size_chain_ALL_owner_bound {C : Type}
    (sizes : List Nat) (owner : C → Nat) (bound : Nat) (bounded : ∀ a,owner a≤bound)
    (a : SelfcoreIndependentSizePhysicalChainCarrier sizes C) :
    selfcoreIndependentSizeChainOwner sizes owner a≤sizes.length+bound := by
  induction sizes generalizing C owner bound with
  | nil => simpa only [selfcoreIndependentSizeChainOwner,List.length_nil,Nat.zero_add] using bounded a
  | cons size rest ih =>
    have next : ∀ b : Sum (Fin (size+1)) C,
        (match b with | .inl _ => 0 | .inr a => owner a+1)≤bound+1 := by
      intro b; cases b with
      | inl q => change 0≤bound+1; omega
      | inr a => exact Nat.add_le_add_right (bounded a) 1
    have moved := ih (fun b : Sum (Fin (size+1)) C => match b with | .inl _ => 0 | .inr old => owner old+1) (bound+1) next a
    change selfcoreIndependentSizeChainOwner rest (fun b : Sum (Fin (size+1)) C => match b with | .inl _ => 0 | .inr old => owner old+1) a≤(size::rest).length+bound
    simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using moved

theorem selfcore_independent_size_chain_ALL_entry_owner {C : Type}
    (sizes : List Nat) (owner : C → Nat) (entries : Nat → C) (bound : Nat)
    (owned : ∀ i,i≤bound → owner (entries i)=i) (i : Nat) (bounded : i≤sizes.length+bound) :
    selfcoreIndependentSizeChainOwner sizes owner (selfcoreIndependentSizeChainEntries sizes entries i)=i := by
  induction sizes generalizing C owner entries bound with
  | nil => exact owned i (by simpa only [List.length_nil,Nat.zero_add] using bounded)
  | cons size rest ih =>
    let nextOwner : Sum (Fin (size+1)) C → Nat := fun b => match b with | .inl _ => 0 | .inr a => owner a+1
    let nextEntries : Nat → Sum (Fin (size+1)) C := fun j => if j=0 then Sum.inl ⟨0,by omega⟩ else Sum.inr (entries (j-1))
    have next : ∀ j,j≤bound+1 → nextOwner (nextEntries j)=j := by
      intro j hj
      cases j with
      | zero => rfl
      | succ j =>
        simp only [nextEntries,Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel,nextOwner]
        rw [owned j (by omega)]
    exact ih nextOwner nextEntries (bound+1) next (by simp only [List.length_cons] at bounded; omega)

noncomputable def selfcoreIndependentSizeStockFrame {C : Type}
    (point mark : C) (sizes : List Nat) (size : Nat) (fat : ∃ a : C,a≠mark) :
    SelfcoreChainLabelFrame (selfcoreIndependentSizeOuterRoot sizes C size)
      (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark)) sizes.length (decide (point=mark)) where
  owner := fun a => ⟨selfcoreIndependentSizeOuterOwner sizes size a,by
    cases a with
    | inl q => change 0<sizes.length+2; omega
    | inr a =>
      have bounded := selfcore_independent_size_chain_ALL_owner_bound sizes (fun _ : C => 0) 0 (fun _ => Nat.le_refl 0) a
      change selfcoreIndependentSizeChainOwner sizes (fun _ : C => 0) a+1<sizes.length+2
      omega⟩
  entry := fun i => selfcoreIndependentSizeOuterEntries sizes point size i.val
  root := rfl
  mark := by
    apply Fin.ext
    have owned := (selfcore_independent_size_outer_owner_ENTIRE_terminal_stock sizes size
      (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark))).mpr ⟨mark,rfl⟩
    exact owned
  entryIn := by
    intro i
    apply Fin.ext
    cases i with
    | mk i hi =>
      cases i with
      | zero => rfl
      | succ i =>
        change selfcoreIndependentSizeChainOwner sizes (fun _ : C => 0)
          (selfcoreIndependentSizeChainEntries sizes (fun _ => point) i)+1=i+1
        apply congrArg (fun n => n+1)
        apply selfcore_independent_size_chain_ALL_entry_owner sizes (fun _ : C => 0) (fun _ => point) 0
        · intro j hj; omega
        · omega
  rootEntry := rfl
  terminal := by
    change Sum.inr (selfcoreIndependentSizeChainEntries sizes (fun _ : Nat => point) sizes.length)=
      Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark) ↔ decide (point=mark)=true
    have last := selfcore_independent_size_chain_last_entries_seed sizes (fun _ : Nat => point) 0
    simp only [Nat.add_zero] at last
    rw [last]
    simp only [Sum.inr.injEq,decide_eq_true_eq]
    exact ⟨fun same => selfcore_independent_size_seed_embedding_injective sizes same,congrArg (selfcoreIndependentSizeSeedEmbedding sizes)⟩
  terminalFat := by
    obtain ⟨a,different⟩ := fat
    refine ⟨Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes a),?_,?_⟩
    · apply Fin.ext
      exact (selfcore_independent_size_outer_owner_ENTIRE_terminal_stock sizes size _).mpr ⟨a,rfl⟩
    · intro same
      exact different (selfcore_independent_size_seed_embedding_injective sizes (Sum.inr.inj same))


theorem selfcore_independent_size_stock_frame_ALL_owner_coordinates {C : Type}
    (point mark : C) (sizes : List Nat) (size : Nat) (fat : ∃ a : C,a≠mark)
    (a : SelfcoreIndependentSizeOuterCarrier sizes C size) :
    ((selfcoreIndependentSizeStockFrame point mark sizes size fat).owner a).val=
      selfcoreIndependentSizeOuterOwner sizes size a := rfl

theorem selfcore_independent_size_stock_frame_ALL_entry_coordinates {C : Type}
    (point mark : C) (sizes : List Nat) (size : Nat) (fat : ∃ a : C,a≠mark)
    (i : Fin (sizes.length+2)) :
    (selfcoreIndependentSizeStockFrame point mark sizes size fat).entry i=
      selfcoreIndependentSizeOuterEntries sizes point size i.val := rfl

theorem selfcore_original_CONSTRUCTED_stock_ENTIRE_native_fsum_population_count {C : Type}
    (vertices : FiniteListing C) (point mark : C) (sizes : List Nat) (size : Nat)
    (fat : ∃ a : C,a≠mark) :
    (finiteCardinality ⟨selfcoreOriginalIndependentFrameGraphListing
      (selfcoreIndependentSizeOuterListing sizes vertices size)
      (selfcoreIndependentSizeStockFrame point mark sizes size fat)⟩ : Int)=
      selfcoreIndependentRosterWholeNativeCount vertices point mark sizes size :=
  selfcore_original_GENUINE_common_frame_ENTIRE_native_fsum_population_count
    vertices point mark sizes size fat (selfcoreIndependentSizeStockFrame point mark sizes size fat)
    (fun _ => rfl) (fun _ => rfl)

theorem selfcore_original_ANY_carrier_CONSTRUCTED_stock_ENTIRE_native_graph_count
    {V C : Type} (original : FiniteListing V) {h m : V} (different : m≠h)
    (vertices : FiniteListing C) (point mark : C) (sizes : List Nat) (size : Nat)
    (fat : ∃ a : C,a≠mark)
    (chosen : SelfcoreChainLabelFrame h m sizes.length (decide (point=mark)))
    (profiles : ∀ i,(selfcoreChainFramePopulation original chosen i).val=
      (selfcoreChainFramePopulation (selfcoreIndependentSizeOuterListing sizes vertices size)
        (selfcoreIndependentSizeStockFrame point mark sizes size fat) i).val) :
    (finiteCardinality ⟨selfcoreOriginalGenuineProfileGraphListing original (flag := decide (point=mark))
      (selfcoreChainFramePopulation original chosen)⟩ : Int)=
      (numericPopulationSequentialCoefficient
        (selfcoreChainOrdinaryListing original h m).elements.length
        (finListing (sizes.length+2)).elements (fun i => (selfcoreChainFramePopulation original chosen i).val) : Int)*
      selfcoreChainProfileWeight original h m sizes.length (decide (point=mark)) (selfcoreChainFramePopulation original chosen)*
      selfcoreIndependentRosterWholeNativeCount vertices point mark sizes size :=
  selfcore_original_ANY_carrier_realized_profile_ENTIRE_native_graph_count
    original different vertices point mark sizes size fat chosen
    (selfcoreIndependentSizeStockFrame point mark sizes size fat) (fun _ => rfl) (fun _ => rfl) profiles


theorem selfcore_original_CONSTRUCTED_stock_fixed_profile_ENTIRE_native_count {C : Type}
    (vertices : FiniteListing C) (point mark : C) (sizes : List Nat) (size : Nat)
    (fat : ∃ a : C,a≠mark) :
    let listing := selfcoreIndependentSizeOuterListing sizes vertices size
    let root := selfcoreIndependentSizeOuterRoot sizes C size
    let marked := Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark)
    let profile := selfcoreChainFramePopulation listing (selfcoreIndependentSizeStockFrame point mark sizes size fat)
    (finiteCardinality ⟨selfcoreOriginalGenuineProfileGraphListing listing (flag := decide (point=mark)) profile⟩ : Int)=
      (numericPopulationSequentialCoefficient
        (selfcoreChainOrdinaryListing listing root marked).elements.length
        (finListing (sizes.length+2)).elements (fun i => (profile i).val) : Int)*
      selfcoreChainProfileWeight listing root marked sizes.length (decide (point=mark)) profile*
      selfcoreIndependentRosterWholeNativeCount vertices point mark sizes size :=
  selfcore_original_GENUINE_common_stock_fixed_profile_ENTIRE_native_count
    vertices point mark sizes size fat (selfcoreIndependentSizeStockFrame point mark sizes size fat)
    (fun _ => rfl) (fun _ => rfl)
end ReducibleFlow.Formal

-- FR382: every original frame derives its entire stock and native graph count.
namespace ReducibleFlow.Formal
open Classical

def selfcoreOriginalPopulationStockSizes (population : Nat → Nat) : Nat → List Nat
  | 0 => []
  | depth+1 => (population (depth+1)-1)::selfcoreOriginalPopulationStockSizes population depth

theorem selfcore_original_population_stock_sizes_length (population : Nat → Nat) (depth : Nat) :
    (selfcoreOriginalPopulationStockSizes population depth).length=depth := by
  induction depth with
  | zero => rfl
  | succ depth ih => simp only [selfcoreOriginalPopulationStockSizes,List.length_cons,ih]

theorem selfcore_size_chain_population_ALL_terminal_values (sizes : List Nat) (population : Nat → Nat) (k : Nat) :
    selfcoreSizeChainOwnerPopulation sizes population (sizes.length+k)=population k := by
  induction sizes generalizing population k with
  | nil => simp only [selfcoreSizeChainOwnerPopulation,List.length_nil,Nat.zero_add]
  | cons size rest ih =>
    change selfcoreSizeChainOwnerPopulation rest (selfcoreOwnerPopulationAdvance size population) (rest.length+1+k)=_
    have same : rest.length+1+k=rest.length+(k+1) := by omega
    rw [same,ih]
    rfl

theorem selfcore_original_population_stock_sizes_ALL_strata (population : Nat → Nat)
    (depth : Nat) (positive : ∀ k,1≤k → k≤depth → 0<population k)
    (base : Nat → Nat) (terminal : base 0=population (depth+1))
    (k : Nat) (bounded : k≤depth) :
    selfcoreSizeChainOwnerPopulation (selfcoreOriginalPopulationStockSizes population depth) base k=population (k+1) := by
  induction depth generalizing base k with
  | zero =>
    have same : k=0 := by omega
    subst k
    exact terminal
  | succ depth ih =>
    by_cases last : k=depth+1
    · subst k
      have result := selfcore_size_chain_population_ALL_terminal_values
        (selfcoreOriginalPopulationStockSizes population (depth+1)) base 0
      rw [selfcore_original_population_stock_sizes_length,Nat.add_zero] at result
      exact result.trans terminal
    · have pk := positive (depth+1) (by omega) (by omega)
      have next : selfcoreOwnerPopulationAdvance (population (depth+1)-1) base 0=population (depth+1) := by
        change population (depth+1)-1+1=population (depth+1); omega
      exact ih (fun j hj hd => positive j hj (by omega))
        (selfcoreOwnerPopulationAdvance (population (depth+1)-1) base) next k (by omega)

noncomputable def selfcoreChainFrameReindex {V : Type} {h m : V} {depth other : Nat} {flag otherFlag : Bool}
    (same : depth=other) (flags : flag=otherFlag) (frame : SelfcoreChainLabelFrame h m depth flag) :
    SelfcoreChainLabelFrame h m other otherFlag := by
  cases same; cases flags; exact frame

theorem selfcore_chain_frame_reindex_ALL_owners {V : Type} {h m : V} {depth other : Nat} {flag otherFlag : Bool}
    (same : depth=other) (flags : flag=otherFlag) (frame : SelfcoreChainLabelFrame h m depth flag) (a : V) :
    ((selfcoreChainFrameReindex same flags frame).owner a).val=(frame.owner a).val := by
  cases same; cases flags; rfl

theorem selfcore_original_frame_reindex_GENUINE_fiber_count {V : Type} (vertices : FiniteListing V)
    {h m : V} {depth other : Nat} {flag otherFlag : Bool}
    (same : depth=other) (flags : flag=otherFlag) (frame : SelfcoreChainLabelFrame h m depth flag) :
    finiteCardinality ⟨selfcoreOriginalIndependentFrameGraphListing vertices (selfcoreChainFrameReindex same flags frame)⟩=
      finiteCardinality ⟨selfcoreOriginalIndependentFrameGraphListing vertices frame⟩ := by
  cases same; cases flags; rfl

noncomputable def selfcoreOriginalFramePhysicalPopulation {V : Type} (vertices : FiniteListing V)
    {h m : V} {depth : Nat} {flag : Bool} (frame : SelfcoreChainLabelFrame h m depth flag) (k : Nat) : Nat :=
  selectionSize vertices.elements (fun a => (frame.owner a).val=k)

theorem selfcore_original_frame_ALL_physical_populations_positive {V : Type} (vertices : FiniteListing V)
    {h m : V} {depth : Nat} {flag : Bool} (frame : SelfcoreChainLabelFrame h m depth flag)
    (k : Nat) (bounded : k<depth+2) : 0<selfcoreOriginalFramePhysicalPopulation vertices frame k := by
  apply (selection_size_positive_iff_exists vertices _).mpr
  exact ⟨frame.entry ⟨k,bounded⟩,congrArg Fin.val (frame.entryIn ⟨k,bounded⟩)⟩

abbrev SelfcoreOriginalFrameTerminalStock {V : Type} {h m : V} {depth : Nat} {flag : Bool}
    (frame : SelfcoreChainLabelFrame h m depth flag) :=
  {v : V // frame.owner v=(⟨depth+1,by omega⟩ : Fin (depth+2))}

noncomputable def selfcoreOriginalFrameTerminalStockListing {V : Type} (vertices : FiniteListing V)
    {h m : V} {depth : Nat} {flag : Bool} (frame : SelfcoreChainLabelFrame h m depth flag) :
    FiniteListing (SelfcoreOriginalFrameTerminalStock frame) := subtypeListing vertices _

def selfcoreOriginalFrameTerminalStockPoint {V : Type} {h m : V} {depth : Nat} {flag : Bool}
    (frame : SelfcoreChainLabelFrame h m depth flag) : SelfcoreOriginalFrameTerminalStock frame :=
  ⟨frame.entry ⟨depth+1,by omega⟩,frame.entryIn _⟩

def selfcoreOriginalFrameTerminalStockMark {V : Type} {h m : V} {depth : Nat} {flag : Bool}
    (frame : SelfcoreChainLabelFrame h m depth flag) : SelfcoreOriginalFrameTerminalStock frame := ⟨m,frame.mark⟩

theorem selfcore_original_frame_terminal_stock_fat {V : Type} {h m : V} {depth : Nat} {flag : Bool}
    (frame : SelfcoreChainLabelFrame h m depth flag) :
    ∃ a : SelfcoreOriginalFrameTerminalStock frame,a≠selfcoreOriginalFrameTerminalStockMark frame := by
  obtain ⟨a,owned,different⟩ := frame.terminalFat
  exact ⟨⟨a,owned⟩,fun same => different (congrArg Subtype.val same)⟩

theorem selfcore_original_frame_terminal_stock_flag {V : Type} {h m : V} {depth : Nat} {flag : Bool}
    (frame : SelfcoreChainLabelFrame h m depth flag) :
    @decide (selfcoreOriginalFrameTerminalStockPoint frame=selfcoreOriginalFrameTerminalStockMark frame) (Classical.propDecidable _)=flag := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact (Subtype.ext_iff).trans frame.terminal

theorem selfcore_original_frame_terminal_stock_ENTIRE_population {V : Type} (vertices : FiniteListing V)
    {h m : V} {depth : Nat} {flag : Bool} (frame : SelfcoreChainLabelFrame h m depth flag) :
    (selfcoreOriginalFrameTerminalStockListing vertices frame).elements.length=
      selfcoreOriginalFramePhysicalPopulation vertices frame (depth+1) := by
  rw [selfcoreOriginalFrameTerminalStockListing,selection_size_listing]
  apply congrArg (selectionSize vertices.elements)
  funext a
  exact propext Fin.ext_iff

noncomputable def selfcoreOriginalFrameStockSizes {V : Type} (vertices : FiniteListing V)
    {h m : V} {depth : Nat} {flag : Bool} (frame : SelfcoreChainLabelFrame h m depth flag) : List Nat :=
  selfcoreOriginalPopulationStockSizes (selfcoreOriginalFramePhysicalPopulation vertices frame) depth

noncomputable def selfcoreOriginalFrameStockOuterSize {V : Type} (vertices : FiniteListing V)
    {h m : V} {depth : Nat} {flag : Bool} (frame : SelfcoreChainLabelFrame h m depth flag) : Nat :=
  selfcoreOriginalFramePhysicalPopulation vertices frame 0-1

noncomputable def selfcoreOriginalFrameStockFrame {V : Type} (vertices : FiniteListing V)
    {h m : V} {depth : Nat} {flag : Bool} (frame : SelfcoreChainLabelFrame h m depth flag) :
    SelfcoreChainLabelFrame
      (selfcoreIndependentSizeOuterRoot (selfcoreOriginalFrameStockSizes vertices frame)
        (SelfcoreOriginalFrameTerminalStock frame) (selfcoreOriginalFrameStockOuterSize vertices frame))
      (Sum.inr (selfcoreIndependentSizeSeedEmbedding (selfcoreOriginalFrameStockSizes vertices frame)
        (selfcoreOriginalFrameTerminalStockMark frame))) depth flag :=
  selfcoreChainFrameReindex
    (selfcore_original_population_stock_sizes_length (selfcoreOriginalFramePhysicalPopulation vertices frame) depth)
    (selfcore_original_frame_terminal_stock_flag frame)
    (selfcoreIndependentSizeStockFrame (selfcoreOriginalFrameTerminalStockPoint frame)
      (selfcoreOriginalFrameTerminalStockMark frame) (selfcoreOriginalFrameStockSizes vertices frame)
      (selfcoreOriginalFrameStockOuterSize vertices frame) (selfcore_original_frame_terminal_stock_fat frame))


noncomputable def selfcoreOriginalFrameStockListing {V : Type} (vertices : FiniteListing V)
    {h m : V} {depth : Nat} {flag : Bool} (frame : SelfcoreChainLabelFrame h m depth flag) :=
  selfcoreIndependentSizeOuterListing (selfcoreOriginalFrameStockSizes vertices frame)
    (selfcoreOriginalFrameTerminalStockListing vertices frame) (selfcoreOriginalFrameStockOuterSize vertices frame)

theorem selfcore_original_frame_stock_ALL_owner_coordinates {V : Type} (vertices : FiniteListing V)
    {h m : V} {depth : Nat} {flag : Bool} (frame : SelfcoreChainLabelFrame h m depth flag)
    (a : SelfcoreIndependentSizeOuterCarrier (selfcoreOriginalFrameStockSizes vertices frame)
      (SelfcoreOriginalFrameTerminalStock frame) (selfcoreOriginalFrameStockOuterSize vertices frame)) :
    ((selfcoreOriginalFrameStockFrame vertices frame).owner a).val=
      selfcoreIndependentSizeOuterOwner (selfcoreOriginalFrameStockSizes vertices frame)
        (selfcoreOriginalFrameStockOuterSize vertices frame) a :=
  selfcore_chain_frame_reindex_ALL_owners _ _ _ a

theorem selfcore_original_frame_stock_ENTIRE_physical_populations {V : Type} (vertices : FiniteListing V)
    {h m : V} {depth : Nat} {flag : Bool} (frame : SelfcoreChainLabelFrame h m depth flag)
    (k : Nat) (bounded : k<depth+2) :
    selfcoreOriginalFramePhysicalPopulation (selfcoreOriginalFrameStockListing vertices frame)
      (selfcoreOriginalFrameStockFrame vertices frame) k=selfcoreOriginalFramePhysicalPopulation vertices frame k := by
  let population := selfcoreOriginalFramePhysicalPopulation vertices frame
  let sizes := selfcoreOriginalFrameStockSizes vertices frame
  let seed := selfcoreOriginalFrameTerminalStockListing vertices frame
  let size := selfcoreOriginalFrameStockOuterSize vertices frame
  have coordinates : (fun a => ((selfcoreOriginalFrameStockFrame vertices frame).owner a).val=k)=
      (fun a => selfcoreIndependentSizeOuterOwner sizes size a=k) := by
    funext a
    rw [selfcore_original_frame_stock_ALL_owner_coordinates]
  change selectionSize (selfcoreIndependentSizeOuterListing sizes seed size).elements _=population k
  rw [coordinates,selfcore_independent_size_outer_owner_ENTIRE_population]
  cases k with
  | zero =>
    change population 0-1+1=population 0
    have positive := selfcore_original_frame_ALL_physical_populations_positive vertices frame 0 (by omega)
    change 0<population 0 at positive
    omega
  | succ k =>
    change selfcoreSizeChainOwnerPopulation sizes (selfcoreTerminalOwnerPopulation seed.elements.length) k=population (k+1)
    apply selfcore_original_population_stock_sizes_ALL_strata population depth
    · intro j low high
      exact selfcore_original_frame_ALL_physical_populations_positive vertices frame j (by omega)
    · exact selfcore_original_frame_terminal_stock_ENTIRE_population vertices frame
    · omega

theorem selfcore_fin_owner_selection_ALL_values {A : Type} (vertices : FiniteListing A) {n : Nat}
    (owner : A → Fin n) (i : Fin n) :
    selectionSize vertices.elements (fun a => owner a=i)=
      selectionSize vertices.elements (fun a => (owner a).val=i.val) := by
  apply congrArg (selectionSize vertices.elements)
  funext a
  exact propext Fin.ext_iff

theorem selfcore_original_frame_stock_ENTIRE_ordinary_profiles {V : Type} (vertices : FiniteListing V)
    {h m : V} (different : m≠h) {depth : Nat} {flag : Bool}
    (frame : SelfcoreChainLabelFrame h m depth flag) (i : Fin (depth+2)) :
    (selfcoreChainFramePopulation vertices frame i).val=
      (selfcoreChainFramePopulation (selfcoreOriginalFrameStockListing vertices frame)
        (selfcoreOriginalFrameStockFrame vertices frame) i).val := by
  have otherDifferent : (Sum.inr (selfcoreIndependentSizeSeedEmbedding (selfcoreOriginalFrameStockSizes vertices frame)
      (selfcoreOriginalFrameTerminalStockMark frame)) :
      SelfcoreIndependentSizeOuterCarrier (selfcoreOriginalFrameStockSizes vertices frame)
        (SelfcoreOriginalFrameTerminalStock frame) (selfcoreOriginalFrameStockOuterSize vertices frame))≠
      selfcoreIndependentSizeOuterRoot (selfcoreOriginalFrameStockSizes vertices frame)
        (SelfcoreOriginalFrameTerminalStock frame) (selfcoreOriginalFrameStockOuterSize vertices frame) := by
    intro same; cases same
  have first := selfcore_chain_label_frame_ALL_ordinary_fiber_populations vertices different frame i
  have second := selfcore_chain_label_frame_ALL_ordinary_fiber_populations
    (selfcoreOriginalFrameStockListing vertices frame) otherDifferent (selfcoreOriginalFrameStockFrame vertices frame) i
  rw [selfcore_fin_owner_selection_ALL_values] at first second
  have population := selfcore_original_frame_stock_ENTIRE_physical_populations vertices frame i.val i.isLt
  change selectionSize (selfcoreOriginalFrameStockListing vertices frame).elements
    (fun a => ((selfcoreOriginalFrameStockFrame vertices frame).owner a).val=i.val)=
    selectionSize vertices.elements (fun a => (frame.owner a).val=i.val) at population
  rw [population] at second
  omega

noncomputable def selfcoreOriginalFrameDerivedNativeCount {V : Type} (vertices : FiniteListing V)
    {h m : V} {depth : Nat} {flag : Bool} (frame : SelfcoreChainLabelFrame h m depth flag) : Int :=
  selfcoreIndependentRosterWholeNativeCount
    (selfcoreOriginalFrameTerminalStockListing vertices frame)
    (selfcoreOriginalFrameTerminalStockPoint frame) (selfcoreOriginalFrameTerminalStockMark frame)
    (selfcoreOriginalFrameStockSizes vertices frame) (selfcoreOriginalFrameStockOuterSize vertices frame)

noncomputable def selfcoreOriginalFrameWholeStockGraphLabels {V : Type} (vertices : FiniteListing V)
    {h m : V} (different : m≠h) {depth : Nat} {flag : Bool}
    (frame : SelfcoreChainLabelFrame h m depth flag) :
    LabelIso (SelfcoreOriginalIndependentFrameGraphs vertices frame)
      (SelfcoreOriginalIndependentFrameGraphs (selfcoreOriginalFrameStockListing vertices frame)
        (selfcoreOriginalFrameStockFrame vertices frame)) := by
  let target := selfcoreOriginalFrameStockFrame vertices frame
  have otherDifferent : (Sum.inr (selfcoreIndependentSizeSeedEmbedding (selfcoreOriginalFrameStockSizes vertices frame)
      (selfcoreOriginalFrameTerminalStockMark frame)) :
      SelfcoreIndependentSizeOuterCarrier (selfcoreOriginalFrameStockSizes vertices frame)
        (SelfcoreOriginalFrameTerminalStock frame) (selfcoreOriginalFrameStockOuterSize vertices frame))≠
      selfcoreIndependentSizeOuterRoot (selfcoreOriginalFrameStockSizes vertices frame)
        (SelfcoreOriginalFrameTerminalStock frame) (selfcoreOriginalFrameStockOuterSize vertices frame) := by
    intro same; cases same
  let same := selfcore_independent_frame_equal_ordinary_profiles_ALL_fiber_sizes
    vertices (selfcoreOriginalFrameStockListing vertices frame) different otherDifferent frame target
    (selfcore_original_frame_stock_ENTIRE_ordinary_profiles vertices different frame)
  let labels := selfcoreIndependentEqualPopulationFrameLabels
    vertices (selfcoreOriginalFrameStockListing vertices frame) frame target same
  have pins := selfcore_independent_equal_population_frame_ALL_coordinates
    vertices (selfcoreOriginalFrameStockListing vertices frame) frame target same
  exact selfcoreOriginalCrossCarrierFrameGraphLabels vertices (selfcoreOriginalFrameStockListing vertices frame)
    frame target labels pins.1 pins.2.1 pins.2.2

theorem selfcore_original_DERIVED_stock_ENTIRE_native_fiber_count {V : Type} (vertices : FiniteListing V)
    {h m : V} {depth : Nat} {flag : Bool} (frame : SelfcoreChainLabelFrame h m depth flag) :
    (finiteCardinality ⟨selfcoreOriginalIndependentFrameGraphListing
      (selfcoreOriginalFrameStockListing vertices frame) (selfcoreOriginalFrameStockFrame vertices frame)⟩ : Int)=
      selfcoreOriginalFrameDerivedNativeCount vertices frame := by
  have moved := selfcore_original_frame_reindex_GENUINE_fiber_count
    (selfcoreOriginalFrameStockListing vertices frame)
    (selfcore_original_population_stock_sizes_length (selfcoreOriginalFramePhysicalPopulation vertices frame) depth)
    (selfcore_original_frame_terminal_stock_flag frame)
    (selfcoreIndependentSizeStockFrame (selfcoreOriginalFrameTerminalStockPoint frame)
      (selfcoreOriginalFrameTerminalStockMark frame) (selfcoreOriginalFrameStockSizes vertices frame)
      (selfcoreOriginalFrameStockOuterSize vertices frame) (selfcore_original_frame_terminal_stock_fat frame))
  exact (congrArg (fun n : Nat => (n : Int)) moved).trans
    (selfcore_original_CONSTRUCTED_stock_ENTIRE_native_fsum_population_count
      (selfcoreOriginalFrameTerminalStockListing vertices frame)
      (selfcoreOriginalFrameTerminalStockPoint frame) (selfcoreOriginalFrameTerminalStockMark frame)
      (selfcoreOriginalFrameStockSizes vertices frame) (selfcoreOriginalFrameStockOuterSize vertices frame)
      (selfcore_original_frame_terminal_stock_fat frame))

theorem selfcore_original_EVERY_frame_ENTIRE_native_fiber_count {V : Type} (vertices : FiniteListing V)
    {h m : V} (different : m≠h) {depth : Nat} {flag : Bool}
    (frame : SelfcoreChainLabelFrame h m depth flag) :
    (finiteCardinality ⟨selfcoreOriginalIndependentFrameGraphListing vertices frame⟩ : Int)=
      selfcoreOriginalFrameDerivedNativeCount vertices frame := by
  let labels := selfcoreOriginalFrameWholeStockGraphLabels vertices different frame
  have moved := cardinality_bijection ⟨selfcoreOriginalIndependentFrameGraphListing vertices frame⟩
    ⟨selfcoreOriginalIndependentFrameGraphListing (selfcoreOriginalFrameStockListing vertices frame)
      (selfcoreOriginalFrameStockFrame vertices frame)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact (congrArg (fun n : Nat => (n : Int)) moved).trans
    (selfcore_original_DERIVED_stock_ENTIRE_native_fiber_count vertices frame)

theorem selfcore_original_EVERY_frame_profile_ENTIRE_native_graph_count {V : Type} (vertices : FiniteListing V)
    {h m : V} (different : m≠h) {depth : Nat} {flag : Bool}
    (frame : SelfcoreChainLabelFrame h m depth flag) :
    (finiteCardinality ⟨selfcoreOriginalGenuineProfileGraphListing vertices (flag := flag)
      (selfcoreChainFramePopulation vertices frame)⟩ : Int)=
      (numericPopulationSequentialCoefficient
        (selfcoreChainOrdinaryListing vertices h m).elements.length
        (finListing (depth+2)).elements (fun i => (selfcoreChainFramePopulation vertices frame i).val) : Int)*
      selfcoreChainProfileWeight vertices h m depth flag (selfcoreChainFramePopulation vertices frame)*
      selfcoreOriginalFrameDerivedNativeCount vertices frame := by
  have grouped := selfcore_original_GENUINE_fixed_profile_ENTIRE_graph_count vertices different frame
  have native := selfcore_original_EVERY_frame_ENTIRE_native_fiber_count vertices different frame
  exact grouped.trans (congrArg (fun n : Int =>
    (numericPopulationSequentialCoefficient
        (selfcoreChainOrdinaryListing vertices h m).elements.length
        (finListing (depth+2)).elements (fun i => (selfcoreChainFramePopulation vertices frame i).val) : Int)*
      selfcoreChainProfileWeight vertices h m depth flag (selfcoreChainFramePopulation vertices frame)*n) native)

noncomputable def SelfcoreOriginalGenuineDepthFramedGraphs {V : Type} (vertices : FiniteListing V)
    (h m : V) (depth : Nat) (flag : Bool) :=
  (frame : SelfcoreChainLabelFrame h m depth flag) × SelfcoreOriginalIndependentFrameGraphs vertices frame

theorem selfcore_original_genuine_depth_framed_ENTIRE_ext {V : Type} (vertices : FiniteListing V)
    {h m : V} {depth : Nat} {flag : Bool}
    (first second : SelfcoreOriginalGenuineDepthFramedGraphs vertices h m depth flag)
    (same : first.snd.val=second.snd.val) : first=second := by
  have frames := selfcore_original_GENUINE_graph_ENTIRE_physical_frame_unique
    vertices first.fst second.fst first.snd.val first.snd.property (same.symm ▸ second.snd.property)
  rcases first with ⟨first,graph⟩
  rcases second with ⟨second,other⟩
  change first=second at frames
  cases frames
  have graphs : graph=other := Subtype.ext same
  cases graphs
  rfl

noncomputable def selfcoreOriginalGenuineDepthFrameLabels {V : Type} (vertices : FiniteListing V)
    (h m : V) (depth : Nat) (flag : Bool) :
    LabelIso (SelfcoreOriginalGenuineDepthFramedGraphs vertices h m depth flag)
      (SelfcoreOriginalGenuineDepthGraphs vertices h m depth flag) where
  forward := fun graph => ⟨graph.snd.val,graph.fst,graph.snd.property⟩
  backward := fun graph => ⟨Classical.choose graph.property,graph.val,Classical.choose_spec graph.property⟩
  left_inverse := fun graph => selfcore_original_genuine_depth_framed_ENTIRE_ext vertices _ graph rfl
  right_inverse := fun graph => Subtype.ext rfl

noncomputable def selfcoreOriginalGenuineDepthFramedGraphListing {V : Type} (vertices : FiniteListing V)
    {h m : V} (different : m≠h) (depth : Nat) (flag : Bool) :
    FiniteListing (SelfcoreOriginalGenuineDepthFramedGraphs vertices h m depth flag) :=
  sigmaListing (selfcoreChainFrameListing vertices different depth flag)
    (fun frame => selfcoreOriginalIndependentFrameGraphListing vertices frame)

theorem selfcore_original_GENUINE_depth_ALL_frames_ENTIRE_native_graph_count {V : Type} (vertices : FiniteListing V)
    {h m : V} (different : m≠h) (depth : Nat) (flag : Bool) :
    (finiteCardinality ⟨selfcoreOriginalGenuineDepthGraphListing vertices h m depth flag⟩ : Int)=
      ((selfcoreChainFrameListing vertices different depth flag).elements.map
        (fun frame => selfcoreOriginalFrameDerivedNativeCount vertices frame)).sum := by
  let frames := selfcoreChainFrameListing vertices different depth flag
  let labels := selfcoreOriginalGenuineDepthFrameLabels vertices h m depth flag
  have joined := cardinality_bijection ⟨selfcoreOriginalGenuineDepthFramedGraphListing vertices different depth flag⟩
    ⟨selfcoreOriginalGenuineDepthGraphListing vertices h m depth flag⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  have parts := cardinality_sigma frames (fun frame => ⟨selfcoreOriginalIndependentFrameGraphListing vertices frame⟩)
    ⟨selfcoreOriginalGenuineDepthFramedGraphListing vertices different depth flag⟩
  have grouped := (congrArg (fun n : Nat => (n : Int)) (joined.symm.trans parts)).trans
    (sum_map_nat_cast frames.elements (fun frame => finiteCardinality ⟨selfcoreOriginalIndependentFrameGraphListing vertices frame⟩)).symm
  refine grouped.trans (congrArg List.sum ?_)
  apply List.map_congr_left
  intro frame _
  exact selfcore_original_EVERY_frame_ENTIRE_native_fiber_count vertices different frame
end ReducibleFlow.Formal

-- FR383: canonical numeric seed normalization and entire profile native sum.
namespace ReducibleFlow.Formal
open Classical

theorem selfcore_independent_stock_EQUAL_seed_size_ALL_ordinary_profiles
    {C D : Type} (vertices : FiniteListing C) (others : FiniteListing D)
    (point mark : C) (otherPoint otherMark : D) (sizes : List Nat) (size : Nat)
    (fat : ∃ a : C,a≠mark) (otherFat : ∃ a : D,a≠otherMark)
    (same : vertices.elements.length=others.elements.length)
    (flags : decide (otherPoint=otherMark)=decide (point=mark))
    (i : Fin (sizes.length+2)) :
    let first := selfcoreIndependentSizeStockFrame point mark sizes size fat
    let second := selfcoreChainFrameReindex rfl flags
      (selfcoreIndependentSizeStockFrame otherPoint otherMark sizes size otherFat)
    (selfcoreChainFramePopulation (selfcoreIndependentSizeOuterListing sizes vertices size) first i).val=
      (selfcoreChainFramePopulation (selfcoreIndependentSizeOuterListing sizes others size) second i).val := by
  intro first second
  have different : (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark) : SelfcoreIndependentSizeOuterCarrier sizes C size)≠
      selfcoreIndependentSizeOuterRoot sizes C size := by intro e; cases e
  have otherDifferent : (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes otherMark) : SelfcoreIndependentSizeOuterCarrier sizes D size)≠
      selfcoreIndependentSizeOuterRoot sizes D size := by intro e; cases e
  have left := selfcore_chain_label_frame_ALL_ordinary_fiber_populations
    (selfcoreIndependentSizeOuterListing sizes vertices size) different first i
  have right := selfcore_chain_label_frame_ALL_ordinary_fiber_populations
    (selfcoreIndependentSizeOuterListing sizes others size) otherDifferent second i
  rw [selfcore_fin_owner_selection_ALL_values] at left right
  have leftCoords : (fun a => (first.owner a).val=i.val)=
      (fun a => selfcoreIndependentSizeOuterOwner sizes size a=i.val) := rfl
  have rightCoords : (fun a => (second.owner a).val=i.val)=
      (fun a => selfcoreIndependentSizeOuterOwner sizes size a=i.val) := by
    funext a
    have owner := selfcore_chain_frame_reindex_ALL_owners rfl flags
      (selfcoreIndependentSizeStockFrame otherPoint otherMark sizes size otherFat) a
    exact congrArg (fun n => n=i.val) owner
  rw [leftCoords,selfcore_independent_size_outer_owner_ENTIRE_population] at left
  rw [rightCoords,selfcore_independent_size_outer_owner_ENTIRE_population,←same] at right
  omega

theorem selfcore_independent_COMPLETE_native_population_seed_relabel_invariant
    {C D : Type} (vertices : FiniteListing C) (others : FiniteListing D)
    (point mark : C) (otherPoint otherMark : D) (sizes : List Nat) (size : Nat)
    (fat : ∃ a : C,a≠mark) (otherFat : ∃ a : D,a≠otherMark)
    (same : vertices.elements.length=others.elements.length)
    (flags : decide (otherPoint=otherMark)=decide (point=mark)) :
    selfcoreIndependentRosterWholeNativeCount vertices point mark sizes size=
      selfcoreIndependentRosterWholeNativeCount others otherPoint otherMark sizes size := by
  let first := selfcoreIndependentSizeStockFrame point mark sizes size fat
  let other := selfcoreIndependentSizeStockFrame otherPoint otherMark sizes size otherFat
  let second := selfcoreChainFrameReindex rfl flags other
  have different : (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes mark) : SelfcoreIndependentSizeOuterCarrier sizes C size)≠
      selfcoreIndependentSizeOuterRoot sizes C size := by intro e; cases e
  have otherDifferent : (Sum.inr (selfcoreIndependentSizeSeedEmbedding sizes otherMark) : SelfcoreIndependentSizeOuterCarrier sizes D size)≠
      selfcoreIndependentSizeOuterRoot sizes D size := by intro e; cases e
  have moved := selfcore_original_CROSS_carrier_equal_profile_GENUINE_graph_fiber_count
    (selfcoreIndependentSizeOuterListing sizes vertices size) (selfcoreIndependentSizeOuterListing sizes others size)
    different otherDifferent first second
    (selfcore_independent_stock_EQUAL_seed_size_ALL_ordinary_profiles vertices others point mark otherPoint otherMark sizes size fat otherFat same flags)
  have uncast := selfcore_original_frame_reindex_GENUINE_fiber_count
    (selfcoreIndependentSizeOuterListing sizes others size) rfl flags other
  exact (selfcore_original_CONSTRUCTED_stock_ENTIRE_native_fsum_population_count vertices point mark sizes size fat).symm.trans
    ((congrArg (fun n : Nat => (n : Int)) (moved.trans uncast)).trans
      (selfcore_original_CONSTRUCTED_stock_ENTIRE_native_fsum_population_count others otherPoint otherMark sizes size otherFat))

theorem selfcore_fat_seed_listing_length_at_least_two {C : Type} (vertices : FiniteListing C)
    (mark : C) (fat : ∃ a : C,a≠mark) : 2≤vertices.elements.length := by
  obtain ⟨a,different⟩ := fat
  have marked := vertices.complete mark
  have other := vertices.complete a
  cases items : vertices.elements with
  | nil => simp only [items,List.not_mem_nil] at marked
  | cons first rest =>
    cases rest with
    | nil =>
      simp only [items,List.mem_cons,List.not_mem_nil,or_false] at marked other
      exact False.elim (different (other.trans marked.symm))
    | cons second rest => simp only [items,List.length_cons]; omega

def selfcoreNumericTerminalMark (count : Nat) (fat : 2≤count) : Fin count := ⟨0,by omega⟩

def selfcoreNumericTerminalPoint (count : Nat) (fat : 2≤count) (flag : Bool) : Fin count :=
  if flag=true then selfcoreNumericTerminalMark count fat else ⟨1,by omega⟩

theorem selfcore_numeric_terminal_stock_flag (count : Nat) (fat : 2≤count) (flag : Bool) :
    @decide (selfcoreNumericTerminalPoint count fat flag=selfcoreNumericTerminalMark count fat)
      (Classical.propDecidable _)=flag := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  cases flag <;> simp [selfcoreNumericTerminalPoint,selfcoreNumericTerminalMark]

theorem selfcore_numeric_terminal_stock_fat (count : Nat) (fat : 2≤count) :
    ∃ a : Fin count,a≠selfcoreNumericTerminalMark count fat := by
  refine ⟨⟨1,by omega⟩,?_⟩
  intro same
  have values := congrArg Fin.val same
  change 1=0 at values
  omega

noncomputable def selfcoreNumericStockWholeNativeCount (count : Nat) (flag : Bool) (sizes : List Nat) (size : Nat) : Int :=
  if fat : 2≤count then
    selfcoreIndependentRosterWholeNativeCount (finListing count)
      (selfcoreNumericTerminalPoint count fat flag) (selfcoreNumericTerminalMark count fat) sizes size
  else 0

theorem selfcore_independent_COMPLETE_native_population_numeric_seed_normalization
    {C : Type} (vertices : FiniteListing C) (point mark : C) (sizes : List Nat) (size : Nat)
    (fat : ∃ a : C,a≠mark) :
    selfcoreIndependentRosterWholeNativeCount vertices point mark sizes size=
      selfcoreNumericStockWholeNativeCount vertices.elements.length (decide (point=mark)) sizes size := by
  have length := selfcore_fat_seed_listing_length_at_least_two vertices mark fat
  unfold selfcoreNumericStockWholeNativeCount
  rw [dite_eq_left length]
  apply selfcore_independent_COMPLETE_native_population_seed_relabel_invariant
    vertices (finListing vertices.elements.length) point mark
    (selfcoreNumericTerminalPoint vertices.elements.length length (decide (point=mark)))
    (selfcoreNumericTerminalMark vertices.elements.length length) sizes size fat
    (selfcore_numeric_terminal_stock_fat vertices.elements.length length)
  · exact (fin_listing_length _).symm
  · exact selfcore_numeric_terminal_stock_flag _ _ _

theorem selfcore_original_EVERY_frame_ENTIRE_numeric_native_fiber_count {V : Type} (vertices : FiniteListing V)
    {h m : V} (different : m≠h) {depth : Nat} {flag : Bool}
    (frame : SelfcoreChainLabelFrame h m depth flag) :
    (finiteCardinality ⟨selfcoreOriginalIndependentFrameGraphListing vertices frame⟩ : Int)=
      selfcoreNumericStockWholeNativeCount
        (selfcoreOriginalFramePhysicalPopulation vertices frame (depth+1)) flag
        (selfcoreOriginalFrameStockSizes vertices frame) (selfcoreOriginalFrameStockOuterSize vertices frame) := by
  have native := selfcore_original_EVERY_frame_ENTIRE_native_fiber_count vertices different frame
  have numeric := selfcore_independent_COMPLETE_native_population_numeric_seed_normalization
    (selfcoreOriginalFrameTerminalStockListing vertices frame)
    (selfcoreOriginalFrameTerminalStockPoint frame) (selfcoreOriginalFrameTerminalStockMark frame)
    (selfcoreOriginalFrameStockSizes vertices frame) (selfcoreOriginalFrameStockOuterSize vertices frame)
    (selfcore_original_frame_terminal_stock_fat frame)
  rw [selfcore_original_frame_terminal_stock_ENTIRE_population,selfcore_original_frame_terminal_stock_flag] at numeric
  exact native.trans numeric

def selfcoreNumericProfilePopulation {depth : Nat} (counts : Fin (depth+2) → Nat) (k : Nat) : Nat :=
  if bounded : k<depth+2 then counts ⟨k,bounded⟩ else 0

noncomputable def selfcoreNumericProfileWholeNativeCount (depth : Nat) (flag : Bool)
    (counts : Fin (depth+2) → Nat) : Int :=
  selfcoreNumericStockWholeNativeCount (counts ⟨depth+1,by omega⟩+1) flag
    (selfcoreOriginalPopulationStockSizes (selfcoreNumericProfilePopulation counts) depth) (counts 0)

theorem selfcore_original_population_stock_sizes_ALL_prefix_congr (first second : Nat → Nat)
    (depth : Nat) (same : ∀ k,1≤k → k≤depth → first k=second k) :
    selfcoreOriginalPopulationStockSizes first depth=selfcoreOriginalPopulationStockSizes second depth := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
    change (first (depth+1)-1)::selfcoreOriginalPopulationStockSizes first depth=
      (second (depth+1)-1)::selfcoreOriginalPopulationStockSizes second depth
    rw [same (depth+1) (by omega) (by omega),ih (fun k low high => same k low (by omega))]

theorem selfcore_original_frame_ALL_numeric_physical_populations {V : Type} (vertices : FiniteListing V)
    {h m : V} (different : m≠h) {depth : Nat} {flag : Bool}
    (frame : SelfcoreChainLabelFrame h m depth flag) (i : Fin (depth+2)) :
    selfcoreOriginalFramePhysicalPopulation vertices frame i.val=
      (selfcoreChainFramePopulation vertices frame i).val+(if i=0 then 1 else 0)+
        (if i=⟨depth+1,by omega⟩ then 1 else 0) := by
  have count := selfcore_chain_label_frame_ALL_ordinary_fiber_populations vertices different frame i
  rw [selfcore_fin_owner_selection_ALL_values] at count
  exact count.symm

theorem selfcore_original_frame_stock_sizes_ENTIRE_numeric_profile {V : Type} (vertices : FiniteListing V)
    {h m : V} (different : m≠h) {depth : Nat} {flag : Bool}
    (frame : SelfcoreChainLabelFrame h m depth flag) :
    selfcoreOriginalFrameStockSizes vertices frame=
      selfcoreOriginalPopulationStockSizes
        (selfcoreNumericProfilePopulation (fun i => (selfcoreChainFramePopulation vertices frame i).val)) depth := by
  apply selfcore_original_population_stock_sizes_ALL_prefix_congr
  intro k low high
  let i : Fin (depth+2) := ⟨k,by omega⟩
  have count := selfcore_original_frame_ALL_numeric_physical_populations vertices different frame i
  have notRoot : i≠0 := by intro same; have values := congrArg Fin.val same; change k=0 at values; omega
  have notTerminal : i≠(⟨depth+1,by omega⟩ : Fin (depth+2)) := by
    intro same; have values := congrArg Fin.val same; change k=depth+1 at values; omega
  simp only [ite_eq_right notRoot,ite_eq_right notTerminal,Nat.add_zero] at count
  unfold selfcoreNumericProfilePopulation
  rw [dite_eq_left (by omega)]
  exact count

theorem selfcore_original_frame_stock_outer_size_numeric_profile {V : Type} (vertices : FiniteListing V)
    {h m : V} (different : m≠h) {depth : Nat} {flag : Bool}
    (frame : SelfcoreChainLabelFrame h m depth flag) :
    selfcoreOriginalFrameStockOuterSize vertices frame=(selfcoreChainFramePopulation vertices frame 0).val := by
  have count := selfcore_original_frame_ALL_numeric_physical_populations vertices different frame 0
  have separate : (0 : Fin (depth+2))≠⟨depth+1,by omega⟩ := by
    intro same; have values := congrArg Fin.val same; change 0=depth+1 at values; omega
  simp only [ite_true,ite_eq_right separate,Nat.add_zero,Fin.val_zero] at count
  change selfcoreOriginalFramePhysicalPopulation vertices frame 0-1=_
  omega

theorem selfcore_original_frame_terminal_population_numeric_profile {V : Type} (vertices : FiniteListing V)
    {h m : V} (different : m≠h) {depth : Nat} {flag : Bool}
    (frame : SelfcoreChainLabelFrame h m depth flag) :
    selfcoreOriginalFramePhysicalPopulation vertices frame (depth+1)=
      (selfcoreChainFramePopulation vertices frame ⟨depth+1,by omega⟩).val+1 := by
  have count := selfcore_original_frame_ALL_numeric_physical_populations vertices different frame ⟨depth+1,by omega⟩
  have separate : (⟨depth+1,by omega⟩ : Fin (depth+2))≠0 := by
    intro same; have values := congrArg Fin.val same; change depth+1=0 at values; omega
  simpa only [ite_eq_right separate,ite_true,Nat.add_zero] using count

theorem selfcore_original_EVERY_frame_ENTIRE_numeric_profile_fiber_count {V : Type} (vertices : FiniteListing V)
    {h m : V} (different : m≠h) {depth : Nat} {flag : Bool}
    (frame : SelfcoreChainLabelFrame h m depth flag) :
    (finiteCardinality ⟨selfcoreOriginalIndependentFrameGraphListing vertices frame⟩ : Int)=
      selfcoreNumericProfileWholeNativeCount depth flag (fun i => (selfcoreChainFramePopulation vertices frame i).val) := by
  have count := selfcore_original_EVERY_frame_ENTIRE_numeric_native_fiber_count vertices different frame
  rw [selfcore_original_frame_terminal_population_numeric_profile vertices different frame,
    selfcore_original_frame_stock_sizes_ENTIRE_numeric_profile vertices different frame,
    selfcore_original_frame_stock_outer_size_numeric_profile vertices different frame] at count
  exact count

theorem selfcore_original_frame_derived_native_ENTIRE_numeric_profile {V : Type} (vertices : FiniteListing V)
    {h m : V} (different : m≠h) {depth : Nat} {flag : Bool}
    (frame : SelfcoreChainLabelFrame h m depth flag) :
    selfcoreOriginalFrameDerivedNativeCount vertices frame=
      selfcoreNumericProfileWholeNativeCount depth flag (fun i => (selfcoreChainFramePopulation vertices frame i).val) :=
  (selfcore_original_EVERY_frame_ENTIRE_native_fiber_count vertices different frame).symm.trans
    (selfcore_original_EVERY_frame_ENTIRE_numeric_profile_fiber_count vertices different frame)

theorem selfcore_original_GENUINE_depth_ALL_numeric_profiles_ENTIRE_native_graph_count {V : Type}
    (vertices : FiniteListing V) {h m : V} (different : m≠h) (depth : Nat) (flag : Bool) :
    (finiteCardinality ⟨selfcoreOriginalGenuineDepthGraphListing vertices h m depth flag⟩ : Int)=
      ((colorPopulationVectorListing (selfcoreChainOrdinaryListing vertices h m) (finListing (depth+2))).elements.map
        (fun counts =>
          (numericPopulationSequentialCoefficient (selfcoreChainOrdinaryListing vertices h m).elements.length
            (finListing (depth+2)).elements (fun i => (counts i).val) : Int)*
          selfcoreChainProfileWeight vertices h m depth flag counts*
          selfcoreNumericProfileWholeNativeCount depth flag (fun i => (counts i).val))).sum := by
  have frames := selfcore_original_GENUINE_depth_ALL_frames_ENTIRE_native_graph_count vertices different depth flag
  have numeric :
      ((selfcoreChainFrameListing vertices different depth flag).elements.map
        (fun frame => selfcoreOriginalFrameDerivedNativeCount vertices frame)).sum=
      ((selfcoreChainFrameListing vertices different depth flag).elements.map
        (fun frame => selfcoreNumericProfileWholeNativeCount depth flag
          (fun i => (selfcoreChainFramePopulation vertices frame i).val))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro frame _
    exact selfcore_original_frame_derived_native_ENTIRE_numeric_profile vertices different frame
  exact frames.trans (numeric.trans
    (selfcore_chain_WHOLE_label_frame_profile_observation vertices different depth flag
      (fun counts => selfcoreNumericProfileWholeNativeCount depth flag (fun i => (counts i).val))))

/-! FR384: genuine FS terminal populations and the literal raw/packed mid sum. -/
theorem selfcore_native_EMPTY_terminal_WHOLE_source_code_impossible
    (levels : List SelfcoreLiteralMLevel) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
    (code : SelfcorePhysicalTaggedReverseCode
      (selfcoreNativeChainParentAlignedSchedule levels [0]
        (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      (Fin 0) (finListing 0) (fun a => Fin.elim0 a)) : False := by
  let degree := selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)
  cases levels with
  | nil =>
    change SelfcorePhysicalTaggedReverseCode [([0],degree)] _ _ _ at code
    obtain ⟨source⟩ := selfcore_actual_A_incidence_force_nonempty_terminal_shooters
      (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩ (by intro e; have := congrArg Fin.val e; simp at this)
      (finListing (size+2)) primitive.val.val primitive.val.property.1 (by
        have same : (fun a : Sum (Fin 0) (Fin 0) => ¬ (Sum.elim (fun a => Fin.elim0 a) code.fst a).val<0)=(fun _ => True) := by
          funext a; cases a <;> rename_i x <;> exact Fin.elim0 x
        exact same ▸ code.snd.fst.val)
    cases source with
    | inl a => exact Fin.elim0 a
    | inr a => exact Fin.elim0 a
  | cons level remaining =>
    let rest := selfcoreNativeChainParentAlignedSchedule remaining (selfcoreNativeMSourceRow level) degree
    change SelfcorePhysicalTaggedReverseCode (([0],(selfcoreLiteralMLevelKey level).2.2)::rest) _ _ _ at code
    have accepted := code.snd.fst.property
    have coordinates := selfcore_primitive_M_source_key_exact_physical_shooter_target_coordinates
      (finListing (level.size+3)) level.graph.val.val.val ⟨1,by omega⟩ ⟨2,by omega⟩
    have shotKey : (selfcoreLiteralMLevelKey level).2.1 = bitValue (levelActualReturnShot level.graph.val.val.val (some ⟨2,by omega⟩) ⟨1,by omega⟩) :=
      congrArg (fun key : StandaloneValidHeaderFMMP2bMKey => key.2.1) coordinates
    have guard : standaloneValidHeaderSelfcoreReverseGuard
      (([(selfcoreLiteralMLevelKey level).1,
          bitValue (levelActualReturnShot level.graph.val.val.val (some ⟨2,by omega⟩) ⟨1,by omega⟩)],
         (selfcoreLiteralMLevelKey level).2.2)::remaining.map selfcoreLiteralMLevelFrame)
      (selectionSize (sumListing (finListing 0) (finListing 0)).elements
        (fun a => (Sum.elim (fun a => Fin.elim0 a) code.fst a).val<rest.length))=true := by
      rw [← shotKey]
      exact (selfcore_native_ACTUAL_parent_aligned_previous_child_shot_guard_exact level remaining degree _).symm.trans accepted
    let emptyAssignment : Sum (Fin 0) (Fin 0) → Fin (remaining.length+2) := fun a => by
      cases a <;> rename_i x <;> exact Fin.elim0 x
    have emptySelection : selectionSize (sumListing (finListing 0) (finListing 0)).elements
        (fun a => (Sum.elim (fun a => Fin.elim0 a) code.fst a).val<rest.length)=
        selectionSize (sumListing (finListing 0) (finListing 0)).elements
        (fun a => (emptyAssignment a).val<remaining.length+1) := by
      apply congrArg (selectionSize _)
      funext a; cases a <;> rename_i x <;> exact Fin.elim0 x
    rw [emptySelection] at guard
    have same : (fun a : Sum (Fin 0) (Fin 0) => ¬ (Sum.elim (fun a => Fin.elim0 a) code.fst a).val<rest.length)=
        (fun a => ¬ (emptyAssignment a).val<remaining.length+1) := by
      funext a; cases a <;> rename_i x <;> exact Fin.elim0 x
    have matrix : ExitLiftEdges (Fin (selfcoreLiteralMLevelKey level).2.2) (Sum (Fin 0) (Fin 0))
        (fun a => ¬ (emptyAssignment a).val<remaining.length+1) := same ▸ code.snd.fst.val
    obtain ⟨source⟩ := selfcore_actual_guard_and_incidence_force_nonempty_terminal_shooters
      (⟨0,by omega⟩ : Fin (level.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩
      (by intro e; have := congrArg Fin.val e; simp at this)
      (finListing (level.size+3)) level.graph.val.val.val level.graph.val.val.property.1
      (sumListing (finListing 0) (finListing 0)) (remaining.length+1)
      emptyAssignment (remaining.map selfcoreLiteralMLevelFrame) guard matrix
    cases source with
    | inl a => exact Fin.elim0 a
    | inr a => exact Fin.elim0 a

theorem selfcore_native_EMPTY_terminal_WHOLE_raw_fsum_zero
    (levels : List SelfcoreLiteralMLevel) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩) :
    standaloneValidHeaderSelfcoreFsumRaw (selfcoreNativeChainSourceHistory levels [0])
      (selfcoreNativeChainSourceDegrees levels
        (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))=0 := by
  let degree := selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)
  let frames := selfcoreNativeChainParentAlignedSchedule levels [0] degree
  let rows := selfcorePhysicalReverseCodeListing frames (Fin 0) (finListing 0) (fun a => Fin.elim0 a)
  have empty : rows.elements=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro code _
    exact selfcore_native_EMPTY_terminal_WHOLE_source_code_impossible levels size primitive
      ((selfcorePhysicalWHOLETaggedReverseCodeLabels frames (Fin 0) (finListing 0)
        (fun a => Fin.elim0 a)).forward code)
  have count := selfcore_physical_reverse_CODES_WHOLE_actual_fsum_initial_count
    (selfcoreNativeChainSourceHistory levels [0]) (selfcoreNativeChainSourceDegrees levels degree)
  rw [selfcore_native_WHOLE_literal_context_schedule_parent_degrees_exact] at count
  rw [← count,cardinality_from_listing _ rows,empty]
  rfl

theorem selfcore_native_EMPTY_terminal_WHOLE_packed_fsum_zero
    (levels : List SelfcoreLiteralMLevel) (size n : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
    (budget : (levels.map (fun level => (selfcoreLiteralMLevelKey level).1)).sum≤n) :
    standaloneValidHeaderSelfcoreFsumPacked (n+1) (selfcoreNativeChainSourceHistory levels [0])
      (selfcoreNativeChainSourceDegrees levels
        (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))=0 := by
  rw [standalone_valid_header_selfcore_FULL_fsum_code_zero_raw_packed_equal n _ _ (by
    rw [selfcore_native_COMPLETE_literal_zipped_source_Q_mass_exact]
    simpa only [List.headD_cons,Nat.zero_add] using budget)]
  exact selfcore_native_EMPTY_terminal_WHOLE_raw_fsum_zero levels size primitive

theorem selfcore_native_FS_terminal_ENTIRE_raw_sum_positive_subsets
    (levels : List SelfcoreLiteralMLevel) (size terminalSize : Nat) (flatStrong : Int)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩) :
    ((List.range (terminalSize+2)).map (fun q => flatStrong*(Binomial (terminalSize+1) q : Int)*
      standaloneValidHeaderSelfcoreFsumRaw (selfcoreNativeChainSourceHistory levels [q])
        (selfcoreNativeChainSourceDegrees levels
          (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q))))).sum =
    ((List.range (terminalSize+1)).map (fun q => flatStrong*(Binomial (terminalSize+1) (q+1) : Int)*
      standaloneValidHeaderSelfcoreFsumRaw (selfcoreNativeChainSourceHistory levels [q+1])
        (selfcoreNativeChainSourceDegrees levels
          (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q))))).sum := by
  rw [show terminalSize+2=(terminalSize+1)+1 by omega,List.range_succ_eq_map]
  simp only [List.map_cons,List.sum_cons,List.map_map,Function.comp_def,
    selfcore_native_EMPTY_terminal_WHOLE_raw_fsum_zero,Int.mul_zero,Int.zero_add]

theorem selfcore_native_FS_terminal_ACTUAL_mid_raw_positive_subset_sum
    (levels : List SelfcoreLiteralMLevel) (size terminalSize : Nat) (flatStrong : Int)
    (inner : FiniteWeightedTable Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩) :
    standaloneValidHeaderSelfcoreMidTerminal true terminalSize flatStrong inner
      (levels.reverse.map selfcoreNativeMSourceRow)
      (selfcoreNativeChainSourceDegrees levels
        (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      standaloneValidHeaderSelfcoreFsumRaw =
    ((List.range (terminalSize+1)).map (fun q => flatStrong*(Binomial (terminalSize+1) (q+1) : Int)*
      standaloneValidHeaderSelfcoreFsumRaw (selfcoreNativeChainSourceHistory levels [q+1])
        (selfcoreNativeChainSourceDegrees levels
          (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q))))).sum := by
  exact selfcore_native_FS_terminal_ENTIRE_raw_sum_positive_subsets levels size terminalSize flatStrong primitive

theorem selfcore_native_FS_terminal_ACTUAL_mid_packed_positive_subset_sum
    (levels : List SelfcoreLiteralMLevel) (size terminalSize n : Nat) (flatStrong : Int)
    (inner : FiniteWeightedTable Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
    (budget : terminalSize+1+(levels.map (fun level => (selfcoreLiteralMLevelKey level).1)).sum≤n) :
    standaloneValidHeaderSelfcoreMidTerminal true terminalSize flatStrong inner
      (levels.reverse.map selfcoreNativeMSourceRow)
      (selfcoreNativeChainSourceDegrees levels
        (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      (standaloneValidHeaderSelfcoreFsumPacked (n+1)) =
    ((List.range (terminalSize+1)).map (fun q => flatStrong*(Binomial (terminalSize+1) (q+1) : Int)*
      standaloneValidHeaderSelfcoreFsumRaw (selfcoreNativeChainSourceHistory levels [q+1])
        (selfcoreNativeChainSourceDegrees levels
          (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q))))).sum := by
  rw [← selfcore_native_FS_terminal_ACTUAL_mid_raw_positive_subset_sum levels size terminalSize flatStrong inner primitive]
  unfold standaloneValidHeaderSelfcoreMidTerminal
  simp only [ite_true]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q member
  have bound := List.mem_range.mp member
  have equal := standalone_valid_header_selfcore_FULL_fsum_code_zero_raw_packed_equal n
    (selfcoreNativeChainSourceHistory levels [q])
    (selfcoreNativeChainSourceDegrees levels
      (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q))) (by
      rw [selfcore_native_COMPLETE_literal_zipped_source_Q_mass_exact]
      simp only [List.headD_cons]
      omega)
  exact congrArg (fun count => flatStrong*(Binomial (terminalSize+1) q : Int)*count) equal

theorem selfcore_native_FS_terminal_ALL_nonempty_subset_observation
    {C : Type} (vertices : FiniteListing C) (levels : List SelfcoreLiteralMLevel) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩) :
    ((subtypeListing (predicateListing vertices.elements vertices.complete)
      (fun selected => ∃ a,selected a)).elements.map (fun selected =>
        standaloneValidHeaderSelfcoreFsumRaw
          (selfcoreNativeChainSourceHistory levels [selectionSize vertices.elements selected.val])
          (selfcoreNativeChainSourceDegrees levels
            (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q))))).sum =
    ((List.range (vertices.elements.length+1)).map (fun q => (Binomial vertices.elements.length q : Int)*
      standaloneValidHeaderSelfcoreFsumRaw (selfcoreNativeChainSourceHistory levels [q])
        (selfcoreNativeChainSourceDegrees levels
          (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q))))).sum := by
  let value := fun q => standaloneValidHeaderSelfcoreFsumRaw (selfcoreNativeChainSourceHistory levels [q])
    (selfcoreNativeChainSourceDegrees levels
      (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
  rw [weighted_subtype_sum_integer (predicateListing vertices.elements vertices.complete)
    (fun selected => ∃ a,selected a) (fun selected => value (selectionSize vertices.elements selected))]
  have terms : (predicateListing vertices.elements vertices.complete).elements.map
      (fun selected => if ∃ a,selected a then value (selectionSize vertices.elements selected) else 0) =
      (predicateCandidates vertices.elements).map (fun selected => value (selectionSize vertices.elements selected)) := by
    change (uniqueList (predicateCandidates vertices.elements)).map
      (fun selected => if ∃ a,selected a then value (selectionSize vertices.elements selected) else 0)=_
    rw [uniqueList_eq_of_nodup (predicateCandidates_nodup vertices.nodup)]
    apply List.map_congr_left
    intro selected _
    by_cases nonempty : ∃ a,selected a
    · rw [ite_eq_left nonempty]
    · rw [ite_eq_right nonempty]
      have zero : selectionSize vertices.elements selected=0 := by
        unfold selectionSize
        have empty : vertices.elements.filter (fun a => decide (selected a))=[] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro a member
          exact nonempty ⟨a,of_decide_eq_true (List.mem_filter.mp member).2⟩
        rw [empty]; rfl
      rw [zero]
      exact (selfcore_native_EMPTY_terminal_WHOLE_raw_fsum_zero levels size primitive).symm
  rw [terms]
  exact (subset_integer_size_sum vertices value).trans (standalone_cfg_prefix_as_range _ _)

theorem selfcore_native_FS_terminal_ENTIRE_actual_return_graph_population_mid_count
    (levels : List SelfcoreLiteralMLevel) (size terminalSize : Nat)
    (inner : FiniteWeightedTable Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩) :
    let vertices := optionVertexListing (finListing terminalSize)
    ((productListing (flatStrongGraphListing vertices none)
      (subtypeListing (predicateListing vertices.elements vertices.complete) (fun selected => ∃ a,selected a))).elements.map
      (fun seed => standaloneValidHeaderSelfcoreFsumRaw
        (selfcoreNativeChainSourceHistory levels
          [(subtypeListing vertices (fun a =>
            (selfcoreLiteralFSTerminalReturnGraph vertices none seed.fst seed.snd.val seed.snd.property).graph.val
              (some a) none)).elements.length])
        (selfcoreNativeChainSourceDegrees levels
          (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q))))).sum =
    standaloneValidHeaderSelfcoreMidTerminal true terminalSize (FlatStrongNumber (terminalSize+1) : Int) inner
      (levels.reverse.map selfcoreNativeMSourceRow)
      (selfcoreNativeChainSourceDegrees levels
        (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      standaloneValidHeaderSelfcoreFsumRaw := by
  dsimp only
  rw [weighted_product_sum_integer]
  have population : ∀ graph : FlatStrongGraph (Option (Fin terminalSize)) none,
      ((subtypeListing (predicateListing (optionVertexListing (finListing terminalSize)).elements
        (optionVertexListing (finListing terminalSize)).complete) (fun selected => ∃ a,selected a)).elements.map
        (fun selected => standaloneValidHeaderSelfcoreFsumRaw
          (selfcoreNativeChainSourceHistory levels
            [(subtypeListing (optionVertexListing (finListing terminalSize)) (fun a =>
              (selfcoreLiteralFSTerminalReturnGraph (optionVertexListing (finListing terminalSize)) none graph selected.val selected.property).graph.val
                (some a) none)).elements.length])
          (selfcoreNativeChainSourceDegrees levels
            (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q))))).sum =
      ((List.range (terminalSize+2)).map (fun q => (Binomial (terminalSize+1) q : Int)*
        standaloneValidHeaderSelfcoreFsumRaw (selfcoreNativeChainSourceHistory levels [q])
          (selfcoreNativeChainSourceDegrees levels
            (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q))))).sum := by
    intro graph
    have coordinates : ∀ selected : {s : Option (Fin terminalSize) → Prop // ∃ a,s a},
        (subtypeListing (optionVertexListing (finListing terminalSize)) (fun a =>
          (selfcoreLiteralFSTerminalReturnGraph (optionVertexListing (finListing terminalSize)) none graph selected.val selected.property).graph.val
            (some a) none)).elements.length=selectionSize (optionVertexListing (finListing terminalSize)).elements selected.val :=
      fun selected => selfcore_literal_FS_terminal_WHOLE_actual_selected_shooter_count _ _ _ _ _
    have grouped := selfcore_native_FS_terminal_ALL_nonempty_subset_observation
      (optionVertexListing (finListing terminalSize)) levels size primitive
    have adjusted := grouped
    have length : (optionVertexListing (finListing terminalSize)).elements.length=terminalSize+1 := by
      rw [option_vertex_listing_length,fin_listing_length,Nat.add_comm]
    rw [length] at adjusted
    refine Eq.trans ?_ adjusted
    apply congrArg List.sum
    apply List.map_congr_left
    intro selected _
    exact congrArg (fun q => standaloneValidHeaderSelfcoreFsumRaw (selfcoreNativeChainSourceHistory levels [q])
      (selfcoreNativeChainSourceDegrees levels
        (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))) (coordinates selected)
  refine Eq.trans (congrArg List.sum (List.map_congr_left (fun graph _ => population graph))) ?_
  rw [finite_listing_constant_integer]
  unfold standaloneValidHeaderSelfcoreMidTerminal
  simp only [ite_true]
  change _ * (FlatStrongNumber (terminalSize+1) : Int)=_
  rw [Int.mul_comm,← sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q _
  exact (Int.mul_assoc _ _ _).symm

theorem selfcore_native_FS_terminal_ENTIRE_actual_return_graph_population_PACKED_mid_count
    (levels : List SelfcoreLiteralMLevel) (size terminalSize n : Nat)
    (inner : FiniteWeightedTable Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
    (budget : terminalSize+1+(levels.map (fun level => (selfcoreLiteralMLevelKey level).1)).sum≤n) :
    let vertices := optionVertexListing (finListing terminalSize)
    ((productListing (flatStrongGraphListing vertices none)
      (subtypeListing (predicateListing vertices.elements vertices.complete) (fun selected => ∃ a,selected a))).elements.map
      (fun seed => standaloneValidHeaderSelfcoreFsumRaw
        (selfcoreNativeChainSourceHistory levels
          [(subtypeListing vertices (fun a =>
            (selfcoreLiteralFSTerminalReturnGraph vertices none seed.fst seed.snd.val seed.snd.property).graph.val
              (some a) none)).elements.length])
        (selfcoreNativeChainSourceDegrees levels
          (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q))))).sum =
    standaloneValidHeaderSelfcoreMidTerminal true terminalSize (FlatStrongNumber (terminalSize+1) : Int) inner
      (levels.reverse.map selfcoreNativeMSourceRow)
      (selfcoreNativeChainSourceDegrees levels
        (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      (standaloneValidHeaderSelfcoreFsumPacked (n+1)) := by
  have raw := selfcore_native_FS_terminal_ENTIRE_actual_return_graph_population_mid_count levels size terminalSize inner primitive
  have packed := selfcore_native_FS_terminal_ACTUAL_mid_packed_positive_subset_sum levels size terminalSize n
    (FlatStrongNumber (terminalSize+1) : Int) inner primitive budget
  have positive := selfcore_native_FS_terminal_ACTUAL_mid_raw_positive_subset_sum levels size terminalSize
    (FlatStrongNumber (terminalSize+1) : Int) inner primitive
  exact raw.trans (positive.trans packed.symm)


/-! FR385: entire Is returned populations to actual packed terminal observations. -/
noncomputable def selfcoreSingletonTaggedBaseLabels {A B : Type} (S : A → Type) (T : B → Type)
    (labels : LabelIso ((a : A) × (S a → Fin 1)) ((b : B) × (T b → Fin 1))) : LabelIso A B where
  forward a := (labels.forward ⟨a,fun _ => ⟨0,by omega⟩⟩).fst
  backward b := (labels.backward ⟨b,fun _ => ⟨0,by omega⟩⟩).fst
  left_inverse a := by
    have same : (⟨(labels.forward ⟨a,fun _ => ⟨0,by omega⟩⟩).fst,fun _ => ⟨0,by omega⟩⟩ :
        (b : B) × (T b → Fin 1))=labels.forward ⟨a,fun _ => ⟨0,by omega⟩⟩ := by
      apply Sigma.ext
      · rfl
      apply heq_of_eq
      funext x
      apply Fin.ext
      have := ((labels.forward ⟨a,fun _ => ⟨0,by omega⟩⟩).snd x).isLt
      omega
    exact (congrArg (fun s => (labels.backward s).fst) same).trans
      (congrArg Sigma.fst (labels.left_inverse ⟨a,fun _ => ⟨0,by omega⟩⟩))
  right_inverse b := by
    have same : (⟨(labels.backward ⟨b,fun _ => ⟨0,by omega⟩⟩).fst,fun _ => ⟨0,by omega⟩⟩ :
        (a : A) × (S a → Fin 1))=labels.backward ⟨b,fun _ => ⟨0,by omega⟩⟩ := by
      apply Sigma.ext
      · rfl
      apply heq_of_eq
      funext x
      apply Fin.ext
      have := ((labels.backward ⟨b,fun _ => ⟨0,by omega⟩⟩).snd x).isLt
      omega
    exact (congrArg (fun s => (labels.forward s).fst) same).trans
      (congrArg Sigma.fst (labels.right_inverse ⟨b,fun _ => ⟨0,by omega⟩⟩))

noncomputable def selfcorePhysicalIsEntireReturnedPopulationLabels {Q : Type}
    (vertices : FiniteListing Q) (h child r : Q) (childDifferent : child≠h)
    (returnDifferent : h≠r) (returnNotChild : r≠child) :
    LabelIso (FlatMarkedWholeIsGraph Q h child r)
      {returned : SelfcoreTowerReturnGraph (LevelReturnSurvivor Q r) ⟨h,returnDifferent⟩ //
        Acyclic (deleteVertex (fun a b => returned.graph.val (some a) (some b)) ⟨h,returnDifferent⟩) ∧
        T1T2Collapse returned.graph.val (some ⟨child,Ne.symm returnNotChild⟩)} :=
  selfcoreSingletonTaggedBaseLabels _ _
    (selfcoreArbitraryIsSeedActualReturnLabels vertices h child r childDifferent returnDifferent returnNotChild 1)

theorem selfcore_physical_Is_ENTIRE_returned_population_ALL_graph_coordinates {Q : Type}
    (vertices : FiniteListing Q) (h child r : Q) (childDifferent : child≠h)
    (returnDifferent : h≠r) (returnNotChild : r≠child) (graph : FlatMarkedWholeIsGraph Q h child r) :
    ((selfcorePhysicalIsEntireReturnedPopulationLabels vertices h child r childDifferent returnDifferent returnNotChild).forward graph).val.graph.val =
      (selfcoreLiteralIsTerminalReturnGraph h child r childDifferent returnDifferent returnNotChild vertices graph).graph.val :=
  selfcore_arbitrary_Is_seed_actual_return_ENTIRE_literal_native_graph vertices h child r childDifferent returnDifferent returnNotChild 1
    ⟨graph,fun _ => ⟨0,by omega⟩⟩

theorem selfcore_physical_Is_ENTIRE_returned_population_source_observation {Q : Type}
    (vertices : FiniteListing Q) (h child r : Q) (childDifferent : child≠h)
    (returnDifferent : h≠r) (returnNotChild : r≠child) (observe : Nat → Int) :
    ((selfcoreIndependentFlatValidReturnedListing (subtypeListing vertices (fun a => a≠r))
      (⟨h,returnDifferent⟩ : LevelReturnSurvivor Q r) ⟨child,Ne.symm returnNotChild⟩).elements.map (fun returned =>
        observe (subtypeListing (subtypeListing vertices (fun a => a≠r))
          (fun a => returned.val.graph.val (some a) none)).elements.length)).sum =
    ((flatMarkedWholeIsGraphListing vertices h child r).elements.map
      (fun graph => observe (graphInDegree vertices graph.val.val.val r))).sum := by
  let labels := selfcorePhysicalIsEntireReturnedPopulationLabels vertices h child r childDifferent returnDifferent returnNotChild
  have transported := weighted_sum_relabel_integer (flatMarkedWholeIsGraphListing vertices h child r)
    (selfcoreIndependentFlatValidReturnedListing (subtypeListing vertices (fun a => a≠r))
      (⟨h,returnDifferent⟩ : LevelReturnSurvivor Q r) ⟨child,Ne.symm returnNotChild⟩) labels
    (fun graph => observe (graphInDegree vertices graph.val.val.val r))
    (fun returned => observe (subtypeListing (subtypeListing vertices (fun a => a≠r))
      (fun a => returned.val.graph.val (some a) none)).elements.length) (by
      intro graph
      have same := selfcore_physical_Is_ENTIRE_returned_population_ALL_graph_coordinates vertices h child r childDifferent returnDifferent returnNotChild graph
      have rows : (fun a : LevelReturnSurvivor Q r => (labels.forward graph).val.graph.val (some a) none)=
          (fun a => (selfcoreLiteralIsTerminalReturnGraph h child r childDifferent returnDifferent returnNotChild vertices graph).graph.val (some a) none) :=
        congrArg (fun E => fun a : LevelReturnSurvivor Q r => E (some a) none) same
      rw [rows,selfcore_literal_Is_terminal_WHOLE_return_shooter_count_FULL_Q])
  exact transported.symm

theorem selfcore_physical_Is_ENTIRE_native_seed_population_source_mid_raw
    (levels : List SelfcoreLiteralMLevel) (size terminalSize : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩) :
    let vertices := finListing (terminalSize+3)
    let root : LevelReturnSurvivor (Fin (terminalSize+3)) ⟨2,by omega⟩ := ⟨⟨0,by omega⟩,by intro e; have := congrArg Fin.val e; simp at this⟩
    let mark : LevelReturnSurvivor (Fin (terminalSize+3)) ⟨2,by omega⟩ := ⟨⟨1,by omega⟩,by intro e; have := congrArg Fin.val e; simp at this⟩
    ((selfcoreIndependentFlatValidReturnedListing (subtypeListing vertices (fun a => a≠⟨2,by omega⟩)) root mark).elements.map
      (fun returned => selfcoreIndependentWholeSeedNativeFsum
        (subtypeListing vertices (fun a => a≠⟨2,by omega⟩)) root mark levels size returned.val primitive)).sum =
    standaloneValidHeaderSelfcoreMidTerminal false (terminalSize+1) 0
      (standaloneValidHeaderSelfcorePhysicalIsTable (terminalSize+1))
      (levels.reverse.map selfcoreNativeMSourceRow)
      (selfcoreNativeChainSourceDegrees levels
        (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      standaloneValidHeaderSelfcoreFsumRaw := by
  have observed := selfcore_physical_Is_ENTIRE_returned_population_source_observation
    (finListing (terminalSize+3)) (⟨0,by omega⟩ : Fin (terminalSize+3)) ⟨1,by omega⟩ ⟨2,by omega⟩
    (by intro e; have := congrArg Fin.val e; simp at this)
    (by intro e; have := congrArg Fin.val e; simp at this)
    (by intro e; have := congrArg Fin.val e; simp at this)
    (fun q => standaloneValidHeaderSelfcoreFsumRaw (selfcoreNativeChainSourceHistory levels [q])
      (selfcoreNativeChainSourceDegrees levels
        (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q))))
  dsimp only
  refine observed.trans ?_
  simp only [standaloneValidHeaderSelfcoreMidTerminal,
    standaloneValidHeaderSelfcorePhysicalIsTable,weightedTableObservation,List.map_map,Function.comp_def,Int.one_mul]
  rfl

theorem selfcore_physical_Is_ACTUAL_terminal_mid_raw_packed_equal
    (levels : List SelfcoreLiteralMLevel) (size terminalSize n : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
    (budget : terminalSize+2+(levels.map (fun level => (selfcoreLiteralMLevelKey level).1)).sum≤n) :
    standaloneValidHeaderSelfcoreMidTerminal false (terminalSize+1) 0
      (standaloneValidHeaderSelfcorePhysicalIsTable (terminalSize+1))
      (levels.reverse.map selfcoreNativeMSourceRow)
      (selfcoreNativeChainSourceDegrees levels
        (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      standaloneValidHeaderSelfcoreFsumRaw =
    standaloneValidHeaderSelfcoreMidTerminal false (terminalSize+1) 0
      (standaloneValidHeaderSelfcorePhysicalIsTable (terminalSize+1))
      (levels.reverse.map selfcoreNativeMSourceRow)
      (selfcoreNativeChainSourceDegrees levels
        (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      (standaloneValidHeaderSelfcoreFsumPacked (n+1)) := by
  simp only [standaloneValidHeaderSelfcoreMidTerminal,
    standaloneValidHeaderSelfcorePhysicalIsTable,weightedTableObservation,List.map_map,Function.comp_def,Int.one_mul]
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  have bound := standalone_valid_header_selfcore_Is_physical_FULL_Q_budget (terminalSize+1)
    (finListing (terminalSize+3)) (fin_listing_length _) (⟨0,by omega⟩ : Fin (terminalSize+3))
    ⟨1,by omega⟩ ⟨2,by omega⟩ (by intro e; have := congrArg Fin.val e; simp at this) graph
  exact (standalone_valid_header_selfcore_FULL_fsum_code_zero_raw_packed_equal n
    (selfcoreNativeChainSourceHistory levels [graphInDegree (finListing (terminalSize+3)) graph.val.val.val ⟨2,by omega⟩])
    (selfcoreNativeChainSourceDegrees levels
      (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q))) (by
      rw [selfcore_native_COMPLETE_literal_zipped_source_Q_mass_exact]
      simp only [List.headD_cons]
      omega)).symm

theorem selfcore_physical_Is_ENTIRE_native_seed_population_source_mid_PACKED
    (levels : List SelfcoreLiteralMLevel) (size terminalSize n : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
    (budget : terminalSize+2+(levels.map (fun level => (selfcoreLiteralMLevelKey level).1)).sum≤n) :
    let vertices := finListing (terminalSize+3)
    let root : LevelReturnSurvivor (Fin (terminalSize+3)) ⟨2,by omega⟩ := ⟨⟨0,by omega⟩,by intro e; have := congrArg Fin.val e; simp at this⟩
    let mark : LevelReturnSurvivor (Fin (terminalSize+3)) ⟨2,by omega⟩ := ⟨⟨1,by omega⟩,by intro e; have := congrArg Fin.val e; simp at this⟩
    ((selfcoreIndependentFlatValidReturnedListing (subtypeListing vertices (fun a => a≠⟨2,by omega⟩)) root mark).elements.map
      (fun returned => selfcoreIndependentWholeSeedNativeFsum
        (subtypeListing vertices (fun a => a≠⟨2,by omega⟩)) root mark levels size returned.val primitive)).sum =
    standaloneValidHeaderSelfcoreMidTerminal false (terminalSize+1) 0
      (standaloneValidHeaderSelfcorePhysicalIsTable (terminalSize+1))
      (levels.reverse.map selfcoreNativeMSourceRow)
      (selfcoreNativeChainSourceDegrees levels
        (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      (standaloneValidHeaderSelfcoreFsumPacked (n+1)) :=
  (selfcore_physical_Is_ENTIRE_native_seed_population_source_mid_raw levels size terminalSize primitive).trans
    (selfcore_physical_Is_ACTUAL_terminal_mid_raw_packed_equal levels size terminalSize n primitive budget)

noncomputable def selfcorePhysicalIsTerminalBodyListing (s : Nat) :
    FiniteListing (LevelReturnSurvivor (Fin (s+3)) ⟨2,by omega⟩) :=
  subtypeListing (finListing (s+3)) (fun a => a≠⟨2,by omega⟩)
def selfcorePhysicalIsTerminalPoint (s : Nat) : LevelReturnSurvivor (Fin (s+3)) ⟨2,by omega⟩ :=
  ⟨⟨0,by omega⟩,by intro e; have := congrArg Fin.val e; simp at this⟩
def selfcorePhysicalIsTerminalMark (s : Nat) : LevelReturnSurvivor (Fin (s+3)) ⟨2,by omega⟩ :=
  ⟨⟨1,by omega⟩,by intro e; have := congrArg Fin.val e; simp at this⟩

theorem selfcore_physical_Is_terminal_stock_size_and_flag (s : Nat) :
    (selfcorePhysicalIsTerminalBodyListing s).elements.length=s+2 ∧
      selfcorePhysicalIsTerminalPoint s≠selfcorePhysicalIsTerminalMark s := by
  constructor
  · rw [selfcorePhysicalIsTerminalBodyListing,split_root_complement_size,fin_listing_length]
    omega
  · intro same
    have values := congrArg (fun a : LevelReturnSurvivor (Fin (s+3)) ⟨2,by omega⟩ => a.val.val) same
    change 0=1 at values
    omega

theorem selfcore_physical_Is_ENTIRE_flat_valid_native_population_source_mid_PACKED
    (levels : List SelfcoreLiteralMLevel) (size terminalSize n : Nat)
    (budget : terminalSize+2+(levels.map (fun level => (selfcoreLiteralMLevelKey level).1)).sum≤n) :
    selfcoreIndependentFlatValidWholeNativeCount (selfcorePhysicalIsTerminalBodyListing terminalSize)
      (selfcorePhysicalIsTerminalPoint terminalSize) (selfcorePhysicalIsTerminalMark terminalSize) levels size =
    ((flatMarkedWholeValidGraphListing (finListing (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩).elements.map
      (fun primitive => standaloneValidHeaderSelfcoreMidTerminal false (terminalSize+1) 0
        (standaloneValidHeaderSelfcorePhysicalIsTable (terminalSize+1))
        (levels.reverse.map selfcoreNativeMSourceRow)
        (selfcoreNativeChainSourceDegrees levels
          (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
        (standaloneValidHeaderSelfcoreFsumPacked (n+1)))).sum := by
  unfold selfcoreIndependentFlatValidWholeNativeCount
  rw [sum_map_exchange_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro primitive _
  exact selfcore_physical_Is_ENTIRE_native_seed_population_source_mid_PACKED levels size terminalSize n primitive budget

theorem selfcore_numeric_Is_ENTIRE_roster_native_population_actual_terminal_mid
    (sizes : List Nat) (size terminalSize n : Nat)
    (budget : terminalSize+2+(sizes.map (fun s => s+1)).sum≤n) :
    selfcoreNumericStockWholeNativeCount (terminalSize+2) false sizes size =
    ((selfcoreIndependentMPrimitiveRosterListing sizes).elements.map (fun graphs =>
      let levels := selfcoreIndependentMPrimitiveRosterAssemble sizes graphs
      ((flatMarkedWholeValidGraphListing (finListing (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩).elements.map
        (fun primitive => standaloneValidHeaderSelfcoreMidTerminal false (terminalSize+1) 0
          (standaloneValidHeaderSelfcorePhysicalIsTable (terminalSize+1))
          (levels.reverse.map selfcoreNativeMSourceRow)
          (selfcoreNativeChainSourceDegrees levels
            (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
          (standaloneValidHeaderSelfcoreFsumPacked (n+1)))).sum)).sum := by
  have stock := selfcore_physical_Is_terminal_stock_size_and_flag terminalSize
  have normalized := selfcore_independent_COMPLETE_native_population_numeric_seed_normalization
    (selfcorePhysicalIsTerminalBodyListing terminalSize) (selfcorePhysicalIsTerminalPoint terminalSize)
    (selfcorePhysicalIsTerminalMark terminalSize) sizes size ⟨selfcorePhysicalIsTerminalPoint terminalSize,stock.2⟩
  rw [stock.1,show @decide (selfcorePhysicalIsTerminalPoint terminalSize=selfcorePhysicalIsTerminalMark terminalSize)
    (Classical.propDecidable _)=false from @decide_eq_false _ (Classical.propDecidable _) stock.2] at normalized
  rw [← normalized]
  unfold selfcoreIndependentRosterWholeNativeCount
  apply congrArg List.sum
  apply List.map_congr_left
  intro graphs _
  apply selfcore_physical_Is_ENTIRE_flat_valid_native_population_source_mid_PACKED
  have bounded := selfcore_literal_ALL_M_source_Q_mass_bounded_by_level_sizes
    (selfcoreIndependentMPrimitiveRosterAssemble sizes graphs)
  have exactSizes := selfcore_independent_M_primitive_roster_ALL_sizes_exact sizes graphs
  have same : ((selfcoreIndependentMPrimitiveRosterAssemble sizes graphs).map (fun level => level.size+1))=
      sizes.map (fun s => s+1) := by
    exact (List.map_map).symm.trans (congrArg (List.map (fun s => s+1)) exactSizes)
  rw [same] at bounded
  omega

end ReducibleFlow.Formal

-- FR386: entire independent M rosters to literal recursive physical mid.
namespace ReducibleFlow.Formal
open Classical

noncomputable def selfcorePhysicalMWordSum : List Nat → (List StandaloneValidHeaderFMMP2bMKey → Int) → Int
  | [], observe => observe []
  | size::rest, observe => ((flatMarkedWholeIsGraphListing (finListing (size+3)) ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩).elements.map
      (fun graph => selfcorePhysicalMWordSum rest (fun keys => observe (selfcoreLiteralMLevelKey ⟨size,graph⟩::keys)))).sum

theorem selfcore_physical_M_word_sum_append (first second : List Nat)
    (observe : List StandaloneValidHeaderFMMP2bMKey → Int) :
    selfcorePhysicalMWordSum (first++second) observe =
      selfcorePhysicalMWordSum first (fun a => selfcorePhysicalMWordSum second (fun b => observe (a++b))) := by
  induction first generalizing observe with
  | nil => rfl
  | cons size rest ih =>
    simp only [List.cons_append,selfcorePhysicalMWordSum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro graph _
    let key := selfcoreLiteralMLevelKey ⟨size,graph⟩
    simpa only [List.cons_append] using ih (fun keys => observe (key::keys))

theorem selfcore_physical_M_word_sum_exchange (first second : List Nat)
    (observe : List StandaloneValidHeaderFMMP2bMKey → List StandaloneValidHeaderFMMP2bMKey → Int) :
    selfcorePhysicalMWordSum first (fun a => selfcorePhysicalMWordSum second (observe a)) =
      selfcorePhysicalMWordSum second (fun b => selfcorePhysicalMWordSum first (fun a => observe a b)) := by
  induction first generalizing observe with
  | nil => rfl
  | cons size rest ih =>
    simp only [selfcorePhysicalMWordSum]
    have moved : ∀ key, selfcorePhysicalMWordSum rest (fun a => selfcorePhysicalMWordSum second (observe (key::a))) =
        selfcorePhysicalMWordSum second (fun b => selfcorePhysicalMWordSum rest (fun a => observe (key::a) b)) :=
      fun key => ih (fun a b => observe (key::a) b)
    simp only [moved]
    clear moved ih
    induction second generalizing observe with
    | nil => rfl
    | cons other tail ih =>
      simp only [selfcorePhysicalMWordSum]
      rw [sum_map_exchange_integer]
      apply congrArg List.sum
      apply List.map_congr_left
      intro graph _
      exact ih (fun a b => observe a (selfcoreLiteralMLevelKey ⟨other,graph⟩::b))

theorem selfcore_physical_M_word_sum_reverse (sizes : List Nat)
    (observe : List StandaloneValidHeaderFMMP2bMKey → Int) :
    selfcorePhysicalMWordSum sizes (fun keys => observe keys.reverse) =
      selfcorePhysicalMWordSum sizes.reverse observe := by
  induction sizes generalizing observe with
  | nil => rfl
  | cons size rest ih =>
    simp only [selfcorePhysicalMWordSum,List.reverse_cons]
    rw [selfcore_physical_M_word_sum_append]
    change ((flatMarkedWholeIsGraphListing (finListing (size+3)) ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩).elements.map (fun graph => selfcorePhysicalMWordSum rest (fun keys => observe (keys.reverse++[selfcoreLiteralMLevelKey ⟨size,graph⟩])))).sum = _
    have each : ∀ key, selfcorePhysicalMWordSum rest (fun keys => observe (keys.reverse++[key])) =
      selfcorePhysicalMWordSum rest.reverse (fun keys => observe (keys++[key])) :=
      fun key => ih (fun keys => observe (keys++[key]))
    simp only [each]
    exact selfcore_physical_M_word_sum_exchange [size] rest.reverse (fun a b => observe (b++a))

theorem selfcore_independent_ENTIRE_M_roster_key_observation (sizes : List Nat)
    (observe : List StandaloneValidHeaderFMMP2bMKey → Int) :
    ((selfcoreIndependentMPrimitiveRosterListing sizes).elements.map (fun graphs =>
      observe ((selfcoreIndependentMPrimitiveRosterAssemble sizes graphs).map selfcoreLiteralMLevelKey))).sum =
      selfcorePhysicalMWordSum sizes observe := by
  induction sizes generalizing observe with
  | nil => change observe [] + 0 = observe []; exact Int.add_zero _
  | cons size rest ih =>
    simp only [selfcoreIndependentMPrimitiveRosterListing,selfcoreIndependentMPrimitiveRosterAssemble,List.map_cons]
    change ((productListing
      (flatMarkedWholeIsGraphListing (finListing (size+3)) ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩)
      (selfcoreIndependentMPrimitiveRosterListing rest)).elements.map
      (fun (graphs : FlatMarkedWholeIsGraph (Fin (size+3)) ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩ × SelfcoreIndependentMPrimitiveRoster rest) =>
        observe (selfcoreLiteralMLevelKey ⟨size,graphs.1⟩::
          (selfcoreIndependentMPrimitiveRosterAssemble rest graphs.2).map selfcoreLiteralMLevelKey))).sum = _
    rw [weighted_product_sum_integer]
    change ((_ : List _).map (fun graph =>
      ((selfcoreIndependentMPrimitiveRosterListing rest).elements.map (fun graphs =>
        observe (selfcoreLiteralMLevelKey ⟨size,graph⟩::
          (selfcoreIndependentMPrimitiveRosterAssemble rest graphs).map selfcoreLiteralMLevelKey))).sum)).sum = _
    rw [selfcorePhysicalMWordSum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro graph _
    exact ih (fun keys => observe (selfcoreLiteralMLevelKey ⟨size,graph⟩::keys))

theorem selfcore_physical_M_word_sum_actual_table (size : Nat) (rest : List Nat)
    (observe : List StandaloneValidHeaderFMMP2bMKey → Int) :
    selfcorePhysicalMWordSum (size::rest) observe =
      weightedTableObservation (standaloneValidHeaderSelfcorePhysicalMTable size)
        (fun key => selfcorePhysicalMWordSum rest (fun keys => observe (key::keys))) := by
  simp only [selfcorePhysicalMWordSum,standaloneValidHeaderSelfcorePhysicalMTable,
    weightedTableObservation,List.map_map,Function.comp_def,Int.one_mul,selfcoreLiteralMLevelKey]

theorem selfcore_ENTIRE_M_word_population_actual_mid_recursion
    (k : Nat) (sizes : Nat → Nat) (entryMark : Bool) (terminalSize : Nat)
    (flatStrong : Int) (inner : FiniteWeightedTable Nat)
    (histograms : StandaloneValidHeaderSelfcoreMidHistory → List Nat → Int)
    (j : Fin (k+1)) (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat) :
    selfcorePhysicalMWordSum ((List.range' j.val (k-j.val)).map sizes) (fun keys =>
      standaloneValidHeaderSelfcoreMidTerminal entryMark terminalSize flatStrong inner
        (history++keys.map (fun key => [key.1,key.2.1]))
        (degrees++keys.map (fun key => key.2.2)) histograms) =
    standaloneValidHeaderSelfcoreMidDecorationSum k
      (fun index => standaloneValidHeaderSelfcorePhysicalMTable (sizes index))
      entryMark terminalSize flatStrong inner histograms j history degrees := by
  have all : ∀ distance, ∀ index : Fin (k+1), k-index.val=distance → ∀ history degrees,
      selfcorePhysicalMWordSum ((List.range' index.val distance).map sizes) (fun keys =>
        standaloneValidHeaderSelfcoreMidTerminal entryMark terminalSize flatStrong inner
          (history++keys.map (fun key => [key.1,key.2.1]))
          (degrees++keys.map (fun key => key.2.2)) histograms) =
      standaloneValidHeaderSelfcoreMidDecorationSum k
        (fun index => standaloneValidHeaderSelfcorePhysicalMTable (sizes index))
        entryMark terminalSize flatStrong inner histograms index history degrees := by
    intro distance
    induction distance with
    | zero =>
      intro index measured history degrees
      have terminal : index.val=k := by omega
      rw [standaloneValidHeaderSelfcoreMidDecorationSum.eq_def]
      simp only [dite_eq_left terminal,List.range'_zero,List.map_nil,selfcorePhysicalMWordSum,List.append_nil]
    | succ distance ih =>
      intro index measured history degrees
      have terminal : index.val≠k := by omega
      have bounded : index.val+1<k+1 := by omega
      have child : k-(index.val+1)=distance := by omega
      rw [standaloneValidHeaderSelfcoreMidDecorationSum.eq_def]
      simp only [dite_eq_right terminal,List.range'_succ,List.map_cons]
      rw [selfcore_physical_M_word_sum_actual_table]
      apply congrArg (weightedTableObservation _)
      funext key
      simpa only [List.map_cons,List.append_assoc,List.singleton_append] using
        ih ⟨index.val+1,bounded⟩ child (history++[[key.1,key.2.1]]) (degrees++[key.2.2])
  exact all (k-j.val) j rfl history degrees

theorem selfcore_physical_M_sizes_source_index_exact (sizes : List Nat) :
    (List.range' 0 sizes.length).map (fun index => sizes.getD index 0)=sizes := by
  apply List.ext_getElem
  · simp only [List.length_map,List.length_range']
  · intro i first second
    rw [List.getElem_map,List.getElem_range']
    simp only [Nat.one_mul,Nat.zero_add]
    simp [List.getD,List.getElem?_eq_getElem second]

theorem selfcore_independent_ENTIRE_M_roster_actual_mid
    (sizes : List Nat) (entryMark : Bool) (terminalSize : Nat)
    (flatStrong : Int) (inner : FiniteWeightedTable Nat)
    (histograms : StandaloneValidHeaderSelfcoreMidHistory → List Nat → Int)
    (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat) :
    ((selfcoreIndependentMPrimitiveRosterListing sizes).elements.map (fun graphs =>
      let levels := selfcoreIndependentMPrimitiveRosterAssemble sizes graphs
      standaloneValidHeaderSelfcoreMidTerminal entryMark terminalSize flatStrong inner
        (history++levels.reverse.map selfcoreNativeMSourceRow)
        (degrees++levels.reverse.map (fun level => (selfcoreLiteralMLevelKey level).2.2)) histograms)).sum =
    standaloneValidHeaderSelfcoreMidDecorationSum sizes.length
      (fun index => standaloneValidHeaderSelfcorePhysicalMTable (sizes.reverse.getD index 0))
      entryMark terminalSize flatStrong inner histograms ⟨0,by omega⟩ history degrees := by
  let observe := fun keys : List StandaloneValidHeaderFMMP2bMKey =>
    standaloneValidHeaderSelfcoreMidTerminal entryMark terminalSize flatStrong inner
      (history++keys.map (fun key => [key.1,key.2.1]))
      (degrees++keys.map (fun key => key.2.2)) histograms
  have roster := selfcore_independent_ENTIRE_M_roster_key_observation sizes (fun keys => observe keys.reverse)
  have coordinates : ((selfcoreIndependentMPrimitiveRosterListing sizes).elements.map (fun graphs =>
      let levels := selfcoreIndependentMPrimitiveRosterAssemble sizes graphs
      standaloneValidHeaderSelfcoreMidTerminal entryMark terminalSize flatStrong inner
        (history++levels.reverse.map selfcoreNativeMSourceRow)
        (degrees++levels.reverse.map (fun level => (selfcoreLiteralMLevelKey level).2.2)) histograms)).sum =
      ((selfcoreIndependentMPrimitiveRosterListing sizes).elements.map (fun graphs =>
        observe (((selfcoreIndependentMPrimitiveRosterAssemble sizes graphs).map selfcoreLiteralMLevelKey).reverse))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro graphs _
    simp only [observe,List.map_reverse,List.map_map,Function.comp_def]
    rfl
  rw [coordinates,roster,selfcore_physical_M_word_sum_reverse]
  have indexed := selfcore_physical_M_sizes_source_index_exact sizes.reverse
  have counted := selfcore_ENTIRE_M_word_population_actual_mid_recursion sizes.length
    (fun index => sizes.reverse.getD index 0) entryMark terminalSize flatStrong inner histograms
    ⟨0,by omega⟩ history degrees
  simp only [Nat.sub_zero,List.length_reverse] at indexed counted
  rw [indexed] at counted
  exact counted

theorem selfcore_numeric_Is_ENTIRE_native_population_actual_recursive_mid
    (sizes : List Nat) (size terminalSize n : Nat)
    (budget : terminalSize+2+(sizes.map (fun s => s+1)).sum≤n) :
    selfcoreNumericStockWholeNativeCount (terminalSize+2) false sizes size =
      ((flatMarkedWholeValidGraphListing (finListing (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩).elements.map
        (fun primitive => standaloneValidHeaderSelfcoreMidDecorationSum sizes.length
          (fun index => standaloneValidHeaderSelfcorePhysicalMTable (sizes.reverse.getD index 0))
          false (terminalSize+1) 0 (standaloneValidHeaderSelfcorePhysicalIsTable (terminalSize+1))
          (standaloneValidHeaderSelfcoreFsumPacked (n+1)) ⟨0,by omega⟩ []
          [selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)])).sum := by
  rw [selfcore_numeric_Is_ENTIRE_roster_native_population_actual_terminal_mid sizes size terminalSize n budget]
  rw [sum_map_exchange_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro primitive _
  simpa only [List.nil_append,List.singleton_append,selfcoreNativeChainSourceDegrees] using
    selfcore_independent_ENTIRE_M_roster_actual_mid sizes false (terminalSize+1) 0
      (standaloneValidHeaderSelfcorePhysicalIsTable (terminalSize+1))
      (standaloneValidHeaderSelfcoreFsumPacked (n+1)) []
      [selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)]

noncomputable def selfcoreNativeWholeStockSourceSizes (sizes : List Nat)
    (outer terminal : Nat) (index : Nat) : Nat :=
  if index=0 then outer else if index=sizes.length+1 then terminal
  else sizes.reverse.getD (index-1) 0

theorem selfcore_native_whole_stock_source_M_sizes_exact
    (sizes : List Nat) (outer terminal : Nat) :
    (List.range' 1 sizes.length).map (selfcoreNativeWholeStockSourceSizes sizes outer terminal)=sizes.reverse := by
  apply List.ext_getElem
  · simp only [List.length_map,List.length_range',List.length_reverse]
  · intro i first second
    have bounded : i<sizes.length := by simpa only [List.length_reverse] using second
    rw [List.getElem_map,List.getElem_range']
    simp only [Nat.one_mul]
    have nonzero : 1+i≠0 := by omega
    have nonterminal : 1+i≠sizes.length+1 := by omega
    have previous : 1+i-1=i := by omega
    simp only [selfcoreNativeWholeStockSourceSizes,ite_eq_right nonzero,ite_eq_right nonterminal,previous]
    simp [List.getD,List.getElem?_eq_getElem second]

theorem selfcore_native_whole_stock_source_mid_start_one
    (sizes : List Nat) (outer terminal base : Nat) (entryMark : Bool)
    (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat) :
    standaloneValidHeaderSelfcoreMidDecorationSum sizes.length
      (fun index => standaloneValidHeaderSelfcorePhysicalMTable (sizes.reverse.getD index 0))
      entryMark terminal (FlatStrongNumber (terminal+1) : Int)
      (standaloneValidHeaderSelfcorePhysicalIsTable terminal)
      (standaloneValidHeaderSelfcoreFsumPacked base) ⟨0,by omega⟩ history degrees =
    standaloneValidHeaderSelfcorePhysicalMidSum (sizes.length+1)
      (selfcoreNativeWholeStockSourceSizes sizes outer terminal) entryMark base
      ⟨1,by omega⟩ history degrees := by
  have first := selfcore_ENTIRE_M_word_population_actual_mid_recursion sizes.length
    (fun index => sizes.reverse.getD index 0) entryMark terminal (FlatStrongNumber (terminal+1) : Int)
    (standaloneValidHeaderSelfcorePhysicalIsTable terminal)
    (standaloneValidHeaderSelfcoreFsumPacked base) ⟨0,by omega⟩ history degrees
  have second := selfcore_ENTIRE_M_word_population_actual_mid_recursion (sizes.length+1)
    (selfcoreNativeWholeStockSourceSizes sizes outer terminal) entryMark terminal (FlatStrongNumber (terminal+1) : Int)
    (standaloneValidHeaderSelfcorePhysicalIsTable terminal)
    (standaloneValidHeaderSelfcoreFsumPacked base) ⟨1,by omega⟩ history degrees
  have one : sizes.length+1-1=sizes.length := by omega
  simp only [Nat.sub_zero] at first
  rw [one,selfcore_native_whole_stock_source_M_sizes_exact] at second
  have indexed := selfcore_physical_M_sizes_source_index_exact sizes.reverse
  simp only [List.length_reverse] at indexed
  rw [indexed] at first
  rw [← first,second]
  unfold standaloneValidHeaderSelfcorePhysicalMidSum
  have terminalSize : selfcoreNativeWholeStockSourceSizes sizes outer terminal (sizes.length+1)=terminal := by
    simp [selfcoreNativeWholeStockSourceSizes]
  rw [terminalSize]

theorem selfcore_physical_M_mid_Is_flatStrong_irrelevant
    (k : Nat) (sizes : Nat → Nat) (terminal : Nat) (first second : Int)
    (inner : FiniteWeightedTable Nat)
    (histograms : StandaloneValidHeaderSelfcoreMidHistory → List Nat → Int)
    (j : Fin (k+1)) (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat) :
    standaloneValidHeaderSelfcoreMidDecorationSum k
      (fun index => standaloneValidHeaderSelfcorePhysicalMTable (sizes index))
      false terminal first inner histograms j history degrees =
    standaloneValidHeaderSelfcoreMidDecorationSum k
      (fun index => standaloneValidHeaderSelfcorePhysicalMTable (sizes index))
      false terminal second inner histograms j history degrees := by
  rw [← selfcore_ENTIRE_M_word_population_actual_mid_recursion k sizes false terminal first inner histograms j history degrees,
    ← selfcore_ENTIRE_M_word_population_actual_mid_recursion k sizes false terminal second inner histograms j history degrees]
  apply congrArg (selfcorePhysicalMWordSum _)
  funext keys
  simp [standaloneValidHeaderSelfcoreMidTerminal]

theorem selfcore_numeric_Is_ENTIRE_native_population_actual_physical_mid
    (sizes : List Nat) (size terminalSize n : Nat)
    (budget : terminalSize+2+(sizes.map (fun s => s+1)).sum≤n) :
    selfcoreNumericStockWholeNativeCount (terminalSize+2) false sizes size =
      ((flatMarkedWholeValidGraphListing (finListing (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩).elements.map
        (fun primitive => standaloneValidHeaderSelfcorePhysicalMidSum (sizes.length+1)
          (selfcoreNativeWholeStockSourceSizes sizes size (terminalSize+1)) false (n+1)
          ⟨1,by omega⟩ []
          [selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)])).sum := by
  rw [selfcore_numeric_Is_ENTIRE_native_population_actual_recursive_mid sizes size terminalSize n budget]
  apply congrArg List.sum
  apply List.map_congr_left
  intro primitive _
  have joined := selfcore_native_whole_stock_source_mid_start_one sizes size (terminalSize+1) (n+1) false []
    [selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)]
  rw [selfcore_physical_M_mid_Is_flatStrong_irrelevant sizes.length
    (fun index => sizes.reverse.getD index 0) (terminalSize+1) 0 (FlatStrongNumber (terminalSize+1+1) : Int)]
  exact joined

end ReducibleFlow.Formal

-- FR387: complete canonical FS population and both flags to physical source mid.
namespace ReducibleFlow.Formal
open Classical

noncomputable def selfcorePhysicalFSEntireReturnedPopulationLabels {C : Type}
    (vertices : FiniteListing C) (point : C) :
    LabelIso (FlatStrongGraph C point × {selected : C → Prop // ∃ a,selected a})
      {returned : SelfcoreTowerReturnGraph C point //
        Acyclic (deleteVertex (fun a b => returned.graph.val (some a) (some b)) point) ∧
          T1T2Collapse returned.graph.val (some point)} where
  forward seed :=
    let returned := (selfcoreLiteralFSSeedActualReturnLabels vertices point 1).forward
      ⟨seed.1,seed.2,fun _ => ⟨0,by omega⟩⟩
    ⟨returned.1.val,returned.1.property,returned.1.val.graph.property.2.2⟩
  backward original :=
    let seed := (selfcoreLiteralFSSeedActualReturnLabels vertices point 1).backward
      ⟨⟨original.val,original.property.1⟩,fun _ => ⟨0,by omega⟩⟩
    ⟨seed.1,seed.2.1⟩
  left_inverse seed := by cases seed; rfl
  right_inverse original := by
    apply Subtype.ext
    exact congrArg (fun returned : SelfcoreOriginalFlatTaggedReturn point 1 => returned.1.val)
      ((selfcoreLiteralFSSeedActualReturnLabels vertices point 1).right_inverse
        ⟨⟨original.val,original.property.1⟩,fun _ => ⟨0,by omega⟩⟩)

theorem selfcore_physical_FS_ENTIRE_returned_population_ALL_graph_coordinates {C : Type}
    (vertices : FiniteListing C) (point : C)
    (seed : FlatStrongGraph C point × {selected : C → Prop // ∃ a,selected a}) :
    ((selfcorePhysicalFSEntireReturnedPopulationLabels vertices point).forward seed).val.graph.val =
      (selfcoreLiteralFSTerminalReturnGraph vertices point seed.1 seed.2.val seed.2.property).graph.val := rfl

theorem selfcore_physical_FS_ENTIRE_native_seed_population_source_mid_PACKED
    (levels : List SelfcoreLiteralMLevel) (size terminalSize n : Nat)
    (inner : FiniteWeightedTable Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
    (budget : terminalSize+1+(levels.map (fun level => (selfcoreLiteralMLevelKey level).1)).sum≤n) :
    let vertices := optionVertexListing (finListing terminalSize)
    ((selfcoreIndependentFlatValidReturnedListing vertices none none).elements.map
      (fun returned => selfcoreIndependentWholeSeedNativeFsum vertices none none levels size returned.val primitive)).sum =
    standaloneValidHeaderSelfcoreMidTerminal true terminalSize (FlatStrongNumber (terminalSize+1) : Int) inner
      (levels.reverse.map selfcoreNativeMSourceRow)
      (selfcoreNativeChainSourceDegrees levels
        (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      (standaloneValidHeaderSelfcoreFsumPacked (n+1)) := by
  dsimp only
  let vertices := optionVertexListing (finListing terminalSize)
  have transport := weighted_sum_relabel_integer
    (productListing (flatStrongGraphListing vertices none)
      (subtypeListing (predicateListing vertices.elements vertices.complete) (fun selected => ∃ a,selected a)))
    (selfcoreIndependentFlatValidReturnedListing vertices none none)
    (selfcorePhysicalFSEntireReturnedPopulationLabels vertices none)
    (fun seed => selfcoreIndependentWholeSeedNativeFsum vertices none none levels size
      (selfcoreLiteralFSTerminalReturnGraph vertices none seed.1 seed.2.val seed.2.property) primitive)
    (fun returned => selfcoreIndependentWholeSeedNativeFsum vertices none none levels size returned.val primitive)
    (fun _ => rfl)
  exact transport.symm.trans
    (selfcore_native_FS_terminal_ENTIRE_actual_return_graph_population_PACKED_mid_count
      levels size terminalSize n inner primitive budget)

theorem selfcore_physical_FS_ENTIRE_flat_valid_native_population_source_mid_PACKED
    (levels : List SelfcoreLiteralMLevel) (size terminalSize n : Nat)
    (inner : FiniteWeightedTable Nat)
    (budget : terminalSize+1+(levels.map (fun level => (selfcoreLiteralMLevelKey level).1)).sum≤n) :
    selfcoreIndependentFlatValidWholeNativeCount (optionVertexListing (finListing terminalSize))
      none none levels size =
    ((flatMarkedWholeValidGraphListing (finListing (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩).elements.map
      (fun primitive => standaloneValidHeaderSelfcoreMidTerminal true terminalSize (FlatStrongNumber (terminalSize+1) : Int) inner
        (levels.reverse.map selfcoreNativeMSourceRow)
        (selfcoreNativeChainSourceDegrees levels
          (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
        (standaloneValidHeaderSelfcoreFsumPacked (n+1)))).sum := by
  unfold selfcoreIndependentFlatValidWholeNativeCount
  rw [sum_map_exchange_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro primitive _
  exact selfcore_physical_FS_ENTIRE_native_seed_population_source_mid_PACKED levels size terminalSize n inner primitive budget

theorem selfcore_numeric_FS_ENTIRE_roster_native_population_actual_terminal_mid
    (sizes : List Nat) (size terminalSize n : Nat) (inner : FiniteWeightedTable Nat)
    (budget : terminalSize+2+(sizes.map (fun s => s+1)).sum≤n) :
    selfcoreNumericStockWholeNativeCount (terminalSize+2) true sizes size =
    ((selfcoreIndependentMPrimitiveRosterListing sizes).elements.map (fun graphs =>
      let levels := selfcoreIndependentMPrimitiveRosterAssemble sizes graphs
      ((flatMarkedWholeValidGraphListing (finListing (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩).elements.map
        (fun primitive => standaloneValidHeaderSelfcoreMidTerminal true (terminalSize+1)
          (FlatStrongNumber (terminalSize+2) : Int) inner
          (levels.reverse.map selfcoreNativeMSourceRow)
          (selfcoreNativeChainSourceDegrees levels
            (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
          (standaloneValidHeaderSelfcoreFsumPacked (n+1)))).sum)).sum := by
  let vertices := optionVertexListing (finListing (terminalSize+1))
  have fat : ∃ a : Option (Fin (terminalSize+1)), a≠none := ⟨some ⟨0,by omega⟩,by intro e; cases e⟩
  have normalized := selfcore_independent_COMPLETE_native_population_numeric_seed_normalization
    vertices none none sizes size fat
  have length : vertices.elements.length=terminalSize+2 := by
    rw [option_vertex_listing_length,fin_listing_length]
    omega
  rw [length,show @decide ((none : Option (Fin (terminalSize+1)))=none)
    (Classical.propDecidable _)=true from @decide_eq_true _ (Classical.propDecidable _) rfl] at normalized
  rw [← normalized]
  unfold selfcoreIndependentRosterWholeNativeCount
  apply congrArg List.sum
  apply List.map_congr_left
  intro graphs _
  apply selfcore_physical_FS_ENTIRE_flat_valid_native_population_source_mid_PACKED
  have bounded := selfcore_literal_ALL_M_source_Q_mass_bounded_by_level_sizes
    (selfcoreIndependentMPrimitiveRosterAssemble sizes graphs)
  have exactSizes := selfcore_independent_M_primitive_roster_ALL_sizes_exact sizes graphs
  have same : ((selfcoreIndependentMPrimitiveRosterAssemble sizes graphs).map (fun level => level.size+1))=
      sizes.map (fun s => s+1) := by
    exact (List.map_map).symm.trans (congrArg (List.map (fun s => s+1)) exactSizes)
  rw [same] at bounded
  omega

theorem selfcore_numeric_FS_ENTIRE_native_population_actual_physical_mid
    (sizes : List Nat) (size terminalSize n : Nat)
    (budget : terminalSize+2+(sizes.map (fun s => s+1)).sum≤n) :
    selfcoreNumericStockWholeNativeCount (terminalSize+2) true sizes size =
      ((flatMarkedWholeValidGraphListing (finListing (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩).elements.map
        (fun primitive => standaloneValidHeaderSelfcorePhysicalMidSum (sizes.length+1)
          (selfcoreNativeWholeStockSourceSizes sizes size (terminalSize+1)) true (n+1)
          ⟨1,by omega⟩ []
          [selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)])).sum := by
  rw [selfcore_numeric_FS_ENTIRE_roster_native_population_actual_terminal_mid sizes size terminalSize n
    (standaloneValidHeaderSelfcorePhysicalIsTable (terminalSize+1)) budget]
  rw [sum_map_exchange_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro primitive _
  have roster := selfcore_independent_ENTIRE_M_roster_actual_mid sizes true (terminalSize+1)
    (FlatStrongNumber (terminalSize+2) : Int)
    (standaloneValidHeaderSelfcorePhysicalIsTable (terminalSize+1))
    (standaloneValidHeaderSelfcoreFsumPacked (n+1)) []
    [selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)]
  have start := selfcore_native_whole_stock_source_mid_start_one sizes size (terminalSize+1) (n+1) true []
    [selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)]
  simpa only [List.nil_append,List.singleton_append,selfcoreNativeChainSourceDegrees] using roster.trans start

theorem selfcore_numeric_ENTIRE_FS_Is_native_population_actual_physical_mid
    (flag : Bool) (sizes : List Nat) (size terminalSize n : Nat)
    (budget : terminalSize+2+(sizes.map (fun s => s+1)).sum≤n) :
    selfcoreNumericStockWholeNativeCount (terminalSize+2) flag sizes size =
      ((flatMarkedWholeValidGraphListing (finListing (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩).elements.map
        (fun primitive => standaloneValidHeaderSelfcorePhysicalMidSum (sizes.length+1)
          (selfcoreNativeWholeStockSourceSizes sizes size (terminalSize+1)) flag (n+1)
          ⟨1,by omega⟩ []
          [selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)])).sum := by
  cases flag with
  | false => exact selfcore_numeric_Is_ENTIRE_native_population_actual_physical_mid sizes size terminalSize n budget
  | true => exact selfcore_numeric_FS_ENTIRE_native_population_actual_physical_mid sizes size terminalSize n budget

end ReducibleFlow.Formal

-- FR388: original fixed-depth graph populations to actual-size physical mid.
namespace ReducibleFlow.Formal
open Classical

theorem selfcore_native_stock_M_mass_exact_profile_prefix (population : Nat → Nat) (depth : Nat)
    (positive : ∀ k,1≤k → k≤depth → 0<population k) :
    ((selfcoreOriginalPopulationStockSizes population depth).map (fun s => s+1)).sum+population 0=
      NatPrefixSum (depth+1) population := by
  induction depth with
  | zero => simp only [selfcoreOriginalPopulationStockSizes,List.map_nil,List.sum_nil,Nat.zero_add,nat_prefix_sum_succ,nat_prefix_sum_zero]
  | succ depth ih =>
    have last := positive (depth+1) (by omega) (by omega)
    have rest := ih (fun k low high => positive k low (by omega))
    rw [selfcoreOriginalPopulationStockSizes,List.map_cons,List.sum_cons,nat_prefix_sum_succ]
    omega

theorem selfcore_numeric_profile_ALL_population_prefix_total {depth : Nat} (counts : Fin (depth+2) → Nat) :
    NatPrefixSum (depth+2) (selfcoreNumericProfilePopulation counts)=
      ((finListing (depth+2)).elements.map counts).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simp only [selfcoreNumericProfilePopulation,dite_eq_left i.isLt]

theorem selfcore_numeric_profile_source_caller_mass_budget {depth : Nat} (counts : Fin (depth+2) → Nat)
    (positive : ∀ k,(low : 1≤k) → (high : k≤depth) → 0<counts ⟨k,by omega⟩) :
    counts ⟨depth+1,by omega⟩+1+
      ((selfcoreOriginalPopulationStockSizes (selfcoreNumericProfilePopulation counts) depth).map (fun s => s+1)).sum ≤
        ((finListing (depth+2)).elements.map counts).sum+1 := by
  have mass := selfcore_native_stock_M_mass_exact_profile_prefix (selfcoreNumericProfilePopulation counts) depth (by
    intro k low high
    simpa only [selfcoreNumericProfilePopulation,dite_eq_left (show k<depth+2 by omega)] using positive k low high)
  have total := selfcore_numeric_profile_ALL_population_prefix_total counts
  rw [nat_prefix_sum_succ] at total
  have zero : selfcoreNumericProfilePopulation counts 0=counts 0 := by
    simp only [selfcoreNumericProfilePopulation,dite_eq_left (show 0<depth+2 by omega)]
    rfl
  have last : selfcoreNumericProfilePopulation counts (depth+1)=counts ⟨depth+1,by omega⟩ := by
    simp only [selfcoreNumericProfilePopulation,dite_eq_left (show depth+1<depth+2 by omega)]
  rw [zero] at mass
  rw [last] at total
  omega

theorem selfcore_chain_nonzero_profile_weight_ALL_cell_positivity {V : Type}
    (vertices : FiniteListing V) (h m : V) (depth : Nat) (flag : Bool)
    (counts : ColorPopulationVector (selfcoreChainOrdinaryListing vertices h m) (Fin (depth+2)))
    (nonzero : selfcoreChainProfileWeight vertices h m depth flag counts≠0) :
    0<(counts ⟨depth+1,by omega⟩).val ∧
      ∀ k,(low : 1≤k) → (high : k≤depth) → 0<(counts ⟨k,by omega⟩).val := by
  have terminal : 0<(counts ⟨depth+1,by omega⟩).val := by
    by_cases present : 0<(counts ⟨depth+1,by omega⟩).val
    · exact present
    · exact False.elim (nonzero (by simp only [selfcoreChainProfileWeight,ite_eq_right present]))
  refine ⟨terminal,?_⟩
  intro k low high
  by_cases present : 0<(counts ⟨k,by omega⟩).val
  · exact present
  have zero : (counts ⟨k,by omega⟩).val=0 := by omega
  let index : Fin (depth+1) := ⟨k-1,by omega⟩
  have separate : ¬ (index.val=depth ∧ flag=true) := by dsimp only [index]; omega
  have slot : index.succ=(⟨k,by omega⟩ : Fin (depth+2)) := Fin.ext (by dsimp only [index]; simp only [Fin.val_succ]; omega)
  have member : 0 ∈ ((finListing (depth+1)).elements.map (fun i =>
      if i.val=depth ∧ flag=true then 1 else (counts i.succ).val)) :=
    List.mem_map.mpr ⟨index,(finListing (depth+1)).complete index,by rw [ite_eq_right separate,slot,zero]⟩
  exact False.elim (nonzero (by rw [selfcoreChainProfileWeight,ite_eq_left terminal,list_product_zero_member member]; rfl))

noncomputable def selfcoreNumericProfileWholePhysicalMid (depth : Nat) (flag : Bool)
    (counts : Fin (depth+2) → Nat) (n : Nat) : Int :=
  let sizes := selfcoreOriginalPopulationStockSizes (selfcoreNumericProfilePopulation counts) depth
  ((flatMarkedWholeValidGraphListing (finListing (counts 0+2)) ⟨0,by omega⟩ ⟨1,by omega⟩).elements.map
    (fun primitive => standaloneValidHeaderSelfcorePhysicalMidSum (sizes.length+1)
      (selfcoreNativeWholeStockSourceSizes sizes (counts 0) (counts ⟨depth+1,by omega⟩)) flag (n+1)
      ⟨1,by omega⟩ []
      [selectionSize (finListing (counts 0+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ (counts 0))⟩ q)])).sum

theorem selfcore_numeric_profile_ENTIRE_native_count_actual_physical_mid {depth : Nat}
    (flag : Bool) (counts : Fin (depth+2) → Nat) (n : Nat)
    (terminal : 0<counts ⟨depth+1,by omega⟩)
    (positive : ∀ k,(low : 1≤k) → (high : k≤depth) → 0<counts ⟨k,by omega⟩)
    (budget : ((finListing (depth+2)).elements.map counts).sum+1≤n) :
    selfcoreNumericProfileWholeNativeCount depth flag counts=
      selfcoreNumericProfileWholePhysicalMid depth flag counts n := by
  let sizes := selfcoreOriginalPopulationStockSizes (selfcoreNumericProfilePopulation counts) depth
  have mass := selfcore_numeric_profile_source_caller_mass_budget counts positive
  have bound : counts ⟨depth+1,by omega⟩-1+2+(sizes.map (fun s => s+1)).sum≤n := by dsimp only [sizes]; omega
  have joined := selfcore_numeric_ENTIRE_FS_Is_native_population_actual_physical_mid flag sizes (counts 0)
    (counts ⟨depth+1,by omega⟩-1) n bound
  have stock : counts ⟨depth+1,by omega⟩-1+2=counts ⟨depth+1,by omega⟩+1 := by omega
  have source : counts ⟨depth+1,by omega⟩-1+1=counts ⟨depth+1,by omega⟩ := by omega
  rw [stock,source] at joined
  exact joined

theorem selfcore_original_ALL_numeric_profile_weighted_physical_mid {V : Type}
    (vertices : FiniteListing V) (h m : V) (depth : Nat) (flag : Bool)
    (counts : ColorPopulationVector (selfcoreChainOrdinaryListing vertices h m) (Fin (depth+2)))
    (n : Nat) (budget : (selfcoreChainOrdinaryListing vertices h m).elements.length+1≤n) :
    (numericPopulationSequentialCoefficient (selfcoreChainOrdinaryListing vertices h m).elements.length
      (finListing (depth+2)).elements (fun i => (counts i).val) : Int)*
      selfcoreChainProfileWeight vertices h m depth flag counts*
      selfcoreNumericProfileWholeNativeCount depth flag (fun i => (counts i).val) =
    (numericPopulationSequentialCoefficient (selfcoreChainOrdinaryListing vertices h m).elements.length
      (finListing (depth+2)).elements (fun i => (counts i).val) : Int)*
      selfcoreChainProfileWeight vertices h m depth flag counts*
      selfcoreNumericProfileWholePhysicalMid depth flag (fun i => (counts i).val) n := by
  by_cases total : ((finListing (depth+2)).elements.map (fun i => (counts i).val)).sum=
      (selfcoreChainOrdinaryListing vertices h m).elements.length
  · by_cases zero : selfcoreChainProfileWeight vertices h m depth flag counts=0
    · rw [zero,Int.mul_zero,Int.zero_mul,Int.zero_mul]
    · have cells := selfcore_chain_nonzero_profile_weight_ALL_cell_positivity vertices h m depth flag counts zero
      rw [selfcore_numeric_profile_ENTIRE_native_count_actual_physical_mid flag (fun i => (counts i).val) n
        cells.1 cells.2 (by rw [total]; exact budget)]
  · simp only [numericPopulationSequentialCoefficient,ite_eq_right total,Int.natCast_zero,Int.zero_mul]

theorem selfcore_original_GENUINE_depth_ALL_numeric_profiles_ENTIRE_physical_mid_graph_count {V : Type}
    (vertices : FiniteListing V) {h m : V} (different : m≠h) (depth : Nat) (flag : Bool)
    (n : Nat) (budget : (selfcoreChainOrdinaryListing vertices h m).elements.length+1≤n) :
    (finiteCardinality ⟨selfcoreOriginalGenuineDepthGraphListing vertices h m depth flag⟩ : Int)=
      ((colorPopulationVectorListing (selfcoreChainOrdinaryListing vertices h m) (finListing (depth+2))).elements.map
        (fun counts =>
          (numericPopulationSequentialCoefficient (selfcoreChainOrdinaryListing vertices h m).elements.length
            (finListing (depth+2)).elements (fun i => (counts i).val) : Int)*
          selfcoreChainProfileWeight vertices h m depth flag counts*
          selfcoreNumericProfileWholePhysicalMid depth flag (fun i => (counts i).val) n)).sum := by
  rw [selfcore_original_GENUINE_depth_ALL_numeric_profiles_ENTIRE_native_graph_count vertices different depth flag]
  apply congrArg List.sum
  apply List.map_congr_left
  intro counts _
  exact selfcore_original_ALL_numeric_profile_weighted_physical_mid vertices h m depth flag counts n budget

theorem selfcore_original_GENUINE_depth_ENTIRE_actual_size_physical_mid_graph_count {V : Type}
    (vertices : FiniteListing V) {h m : V} (different : m≠h) (depth : Nat) (flag : Bool) :
    (finiteCardinality ⟨selfcoreOriginalGenuineDepthGraphListing vertices h m depth flag⟩ : Int)=
      ((colorPopulationVectorListing (selfcoreChainOrdinaryListing vertices h m) (finListing (depth+2))).elements.map
        (fun counts =>
          (numericPopulationSequentialCoefficient (selfcoreChainOrdinaryListing vertices h m).elements.length
            (finListing (depth+2)).elements (fun i => (counts i).val) : Int)*
          selfcoreChainProfileWeight vertices h m depth flag counts*
          selfcoreNumericProfileWholePhysicalMid depth flag (fun i => (counts i).val) vertices.elements.length)).sum := by
  apply selfcore_original_GENUINE_depth_ALL_numeric_profiles_ENTIRE_physical_mid_graph_count vertices different depth flag
  rw [flat_marked_ordinary_label_population vertices different]
  have populated : 0<vertices.elements.length := List.length_pos_iff.mpr (by
    intro empty
    have member := vertices.complete h
    rw [empty] at member
    cases member)
  omega


theorem selfcore_original_population_stock_sizes_SOURCE_order (population : Nat → Nat) (depth : Nat) :
    (selfcoreOriginalPopulationStockSizes population depth).reverse=
      (List.range' 1 depth).map (fun k => population k-1) := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
    rw [selfcoreOriginalPopulationStockSizes,List.reverse_cons,ih,List.range'_1_concat,List.map_append]
    simp only [List.map_cons,List.map_nil,Nat.add_comm]

theorem selfcore_numeric_profile_SOURCE_M_coordinates {depth : Nat} (counts : Fin (depth+2) → Nat) :
    (List.range' 1 depth).map
      (selfcoreNativeWholeStockSourceSizes
        (selfcoreOriginalPopulationStockSizes (selfcoreNumericProfilePopulation counts) depth)
        (counts 0) (counts ⟨depth+1,by omega⟩))=
      (List.range' 1 depth).map (fun k => selfcoreNumericProfilePopulation counts k-1) := by
  have ordered := selfcore_native_whole_stock_source_M_sizes_exact
    (selfcoreOriginalPopulationStockSizes (selfcoreNumericProfilePopulation counts) depth)
    (counts 0) (counts ⟨depth+1,by omega⟩)
  rw [selfcore_original_population_stock_sizes_length,
    selfcore_original_population_stock_sizes_SOURCE_order] at ordered
  exact ordered

theorem selfcore_numeric_profile_SOURCE_ALL_size_coordinates {depth : Nat}
    (counts : Fin (depth+2) → Nat) :
    let source := selfcoreNativeWholeStockSourceSizes
      (selfcoreOriginalPopulationStockSizes (selfcoreNumericProfilePopulation counts) depth)
      (counts 0) (counts ⟨depth+1,by omega⟩)
    source 0=counts 0 ∧ source (depth+1)=counts ⟨depth+1,by omega⟩ ∧
      ∀ k,(low : 1≤k) → (high : k≤depth) → source k=counts ⟨k,by omega⟩-1 := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · simp [selfcoreNativeWholeStockSourceSizes]
  · simp only [selfcoreNativeWholeStockSourceSizes,selfcore_original_population_stock_sizes_length]
    simp
  · intro k low high
    have order := selfcore_numeric_profile_SOURCE_M_coordinates counts
    have bounded : k-1<depth := by omega
    have left : k-1<((List.range' 1 depth).map
      (selfcoreNativeWholeStockSourceSizes
        (selfcoreOriginalPopulationStockSizes (selfcoreNumericProfilePopulation counts) depth)
        (counts 0) (counts ⟨depth+1,by omega⟩))).length := by
      simpa only [List.length_map,List.length_range'] using bounded
    have right : k-1<((List.range' 1 depth).map
      (fun j => selfcoreNumericProfilePopulation counts j-1)).length := by
      simpa only [List.length_map,List.length_range'] using bounded
    have coord := congrArg (fun xs : List Nat => xs[k-1]?) order
    rw [List.getElem?_eq_getElem left,List.getElem?_eq_getElem right,
      List.getElem_map,List.getElem_map,List.getElem_range'] at coord
    have index : 1+1*(k-1)=k := by omega
    rw [index] at coord
    have value := Option.some.inj coord
    simpa only [selfcoreNumericProfilePopulation,dif_pos (show k<depth+2 by omega)] using value

theorem selfcore_numeric_profile_ENTIRE_physical_mid_actual_A_query {Other : Type}
    (depth : Nat) (flag : Bool) (counts : Fin (depth+2) → Nat) (n : Nat)
    (cache : StandaloneValidHeaderFMMSharedCache Other)
    (valid : StandaloneValidHeaderFMMSharedCacheModels cache) :
    selfcoreNumericProfileWholePhysicalMid depth flag counts n=
      weightedTableObservation (standaloneValidHeaderFMMASharedQuery (counts 0) cache).1
        (fun degree =>
          let sizes := selfcoreOriginalPopulationStockSizes (selfcoreNumericProfilePopulation counts) depth
          standaloneValidHeaderSelfcorePhysicalMidSum (sizes.length+1)
            (selfcoreNativeWholeStockSourceSizes sizes (counts 0) (counts ⟨depth+1,by omega⟩))
            flag (n+1) ⟨1,by omega⟩ [] [degree]) := by
  have counted := standalone_valid_header_fmm_A_shared_WHOLE_original_items
    (finListing (counts 0+2))
    (h := (⟨0,by omega⟩ : Fin (counts 0+2))) (x := ⟨1,by omega⟩)
    (by intro equal; have values := congrArg Fin.val equal; change 1=0 at values; omega)
    (counts 0) (fin_listing_length _) cache valid
    (fun degree =>
      let sizes := selfcoreOriginalPopulationStockSizes (selfcoreNumericProfilePopulation counts) depth
      standaloneValidHeaderSelfcorePhysicalMidSum (sizes.length+1)
        (selfcoreNativeWholeStockSourceSizes sizes (counts 0) (counts ⟨depth+1,by omega⟩))
        flag (n+1) ⟨1,by omega⟩ [] [degree])
  simpa only [selfcoreNumericProfileWholePhysicalMid,flatMarkedWholeOriginalDegreeHistogram,
    weightedTableObservation,List.map_map,Function.comp_def,Int.one_mul] using counted.symm

theorem selfcore_original_GENUINE_depth_ENTIRE_actual_A_query_graph_count {V Other : Type}
    (vertices : FiniteListing V) {h m : V} (different : m≠h) (depth : Nat) (flag : Bool)
    (cache : StandaloneValidHeaderFMMSharedCache Other)
    (valid : StandaloneValidHeaderFMMSharedCacheModels cache) :
    (finiteCardinality ⟨selfcoreOriginalGenuineDepthGraphListing vertices h m depth flag⟩ : Int)=
      ((colorPopulationVectorListing (selfcoreChainOrdinaryListing vertices h m) (finListing (depth+2))).elements.map
        (fun counts =>
          (numericPopulationSequentialCoefficient (selfcoreChainOrdinaryListing vertices h m).elements.length
            (finListing (depth+2)).elements (fun i => (counts i).val) : Int)*
          selfcoreChainProfileWeight vertices h m depth flag counts*
          weightedTableObservation (standaloneValidHeaderFMMASharedQuery ((counts 0).val) cache).1
            (fun degree =>
              let sizes := selfcoreOriginalPopulationStockSizes
                (selfcoreNumericProfilePopulation (fun i => (counts i).val)) depth
              standaloneValidHeaderSelfcorePhysicalMidSum (sizes.length+1)
                (selfcoreNativeWholeStockSourceSizes sizes ((counts 0).val) ((counts ⟨depth+1,by omega⟩).val))
                flag (vertices.elements.length+1) ⟨1,by omega⟩ [] [degree]))).sum := by
  rw [selfcore_original_GENUINE_depth_ENTIRE_actual_size_physical_mid_graph_count vertices different depth flag]
  apply congrArg List.sum
  apply List.map_congr_left
  intro counts _
  rw [selfcore_numeric_profile_ENTIRE_physical_mid_actual_A_query depth flag (fun i => (counts i).val)
    vertices.elements.length cache valid]

open Classical

noncomputable def SelfcoreOriginalNonflatGraphCondition {V : Type}
    (vertices : FiniteListing V) (h m : V) (graph : StrongRootedGraph V h) : Prop :=
  let actual := selfcoreOriginalTwoMarkGraphState vertices h m graph
  T1T2Collapse graph.val m ∧ CoreSelfcoreShape actual ∧
    ∃ node : OriginalTowerReturnNode actual, ∃ a b, node.region a ∧ node.region b ∧ a≠b

theorem selfcore_original_NONFLAT_ENTIRE_depth_frame_exists {V : Type}
    (vertices : FiniteListing V) {h m : V} (different : m≠h) (graph : StrongRootedGraph V h)
    (condition : SelfcoreOriginalNonflatGraphCondition vertices h m graph) :
    ∃ depth, ∃ flag, ∃ frame : SelfcoreChainLabelFrame h m depth flag,
      SelfcoreOriginalIndependentFrameGraphCondition vertices frame graph := by
  let actual := selfcoreOriginalTwoMarkGraphState vertices h m graph
  obtain ⟨valid,shape,node,a,b,first,second,separate⟩ := condition
  have split := selfcore_actual_chain_extraction_dichotomy actual shape m different (fun _ hit => hit)
  rcases split with flat | ⟨terminal,least,unique,rest⟩
  · exact False.elim (separate (flat node a b first second))
  · obtain ⟨length,physical,region,header⟩ := tower_canonical_ancestor_frame_exists actual terminal.descent
    have nonzero : length≠0 := by
      intro zero
      subst length
      have whole := region.symm.trans physical.initial
      exact terminal.outsideHeader (by rw [whole]; trivial)
    obtain ⟨depth,same⟩ := Nat.exists_eq_succ_of_ne_zero nonzero
    subst length
    have recovered : OriginalLeastFatMarkNode actual m (physical.region (depth+1)) (physical.header (depth+1)) := by
      rw [region,header]; exact least
    exact ⟨depth,_,selfcoreActualChainLabelFrame actual physical m recovered.2.1 recovered.2.2.1,
      selfcore_original_genuine_frame_fiber_extraction_MEMBERSHIP vertices graph valid shape physical recovered⟩

theorem selfcore_original_GENUINE_depth_NONFLAT_original_domain {V : Type}
    (vertices : FiniteListing V) {h m : V} {depth : Nat} {flag : Bool}
    (frame : SelfcoreChainLabelFrame h m depth flag) (graph : StrongRootedGraph V h)
    (condition : SelfcoreOriginalIndependentFrameGraphCondition vertices frame graph) :
    SelfcoreOriginalNonflatGraphCondition vertices h m graph := by
  obtain ⟨valid,shape,physical,least,owners,entries⟩ := condition
  let actual := selfcoreOriginalTwoMarkGraphState vertices h m graph
  let terminal := selfcoreOriginalAncestorNode actual physical (depth+1) (by omega) (by omega)
  obtain ⟨v,member,separate⟩ := least.2.2.1
  exact ⟨valid,shape,terminal,v,m,member,least.2.1,separate⟩

theorem selfcore_original_GENUINE_graph_ALL_depth_flag_unique {V : Type}
    (vertices : FiniteListing V) {h m : V} {firstDepth secondDepth : Nat} {firstFlag secondFlag : Bool}
    (first : SelfcoreChainLabelFrame h m firstDepth firstFlag)
    (second : SelfcoreChainLabelFrame h m secondDepth secondFlag) (graph : StrongRootedGraph V h)
    (left : SelfcoreOriginalIndependentFrameGraphCondition vertices first graph)
    (right : SelfcoreOriginalIndependentFrameGraphCondition vertices second graph) :
    firstDepth=secondDepth ∧ firstFlag=secondFlag := by
  let actual := selfcoreOriginalTwoMarkGraphState vertices h m graph
  obtain ⟨_,_,physical,least,owners,entries⟩ := left
  obtain ⟨_,_,other,otherLeast,otherOwners,otherEntries⟩ := right
  have hierarchy := (hierarchy_characterization actual.vertices.elements actual.vertices.complete
    (actual.strong actual.header)).mp actual.headerValid
  have flow : FlowOn actual.relation (fun _ => True) actual.header :=
    fun a _ => by simpa only [inside_true_eq] using actual.strong actual.header a
  have terminal := hierarchy_least_fat_mark_node_unique hierarchy flow m least.1 otherLeast.1
    least.2.1 otherLeast.2.1 least.2.2.1 otherLeast.2.2.1 least.2.2.2 otherLeast.2.2.2
  have depths := tower_ancestor_same_terminal_depth actual physical other terminal.1
  have same : firstDepth=secondDepth := by omega
  cases same
  refine ⟨rfl,?_⟩
  have atEnd := (entries ⟨firstDepth+1,by omega⟩).symm.trans
    (terminal.2.trans (otherEntries ⟨firstDepth+1,by omega⟩))
  apply Bool.eq_iff_iff.mpr
  exact first.terminal.symm.trans ((Iff.of_eq (congrArg (fun a => a=m) atEnd)).trans second.terminal)

theorem selfcore_original_independent_frame_depth_physical_bound {V : Type}
    (vertices : FiniteListing V) {h m : V} {depth : Nat} {flag : Bool}
    (frame : SelfcoreChainLabelFrame h m depth flag) : depth+2≤vertices.elements.length := by
  have injective : ∀ i j,frame.entry i=frame.entry j → i=j := by
    intro i j same
    exact (frame.entryIn i).symm.trans ((congrArg frame.owner same).trans (frame.entryIn j))
  have nodup : ((finListing (depth+2)).elements.map frame.entry).Nodup :=
    List.Pairwise.map frame.entry (fun i j separate same => separate (injective i j same)) (finListing _).nodup
  have bound := nodup.length_le_of_subset (fun v _ => vertices.complete v)
  simpa only [List.length_map,fin_listing_length] using bound

noncomputable def SelfcoreOriginalNonflatGraphs {V : Type}
    (vertices : FiniteListing V) (h m : V) :=
  {graph : StrongRootedGraph V h // SelfcoreOriginalNonflatGraphCondition vertices h m graph}

noncomputable def selfcoreOriginalNonflatGraphListing {V : Type}
    (vertices : FiniteListing V) (h m : V) : FiniteListing (SelfcoreOriginalNonflatGraphs vertices h m) :=
  subtypeListing (strongRootedGraphListing vertices h) _

noncomputable def SelfcoreOriginalAllDepthGraphs {V : Type} (vertices : FiniteListing V) (h m : V) :=
  (depth : Fin vertices.elements.length) × (flag : Bool) ×
    SelfcoreOriginalGenuineDepthGraphs vertices h m depth.val flag

noncomputable def selfcoreOriginalAllDepthGraphListing {V : Type}
    (vertices : FiniteListing V) (h m : V) : FiniteListing (SelfcoreOriginalAllDepthGraphs vertices h m) :=
  sigmaListing (finListing vertices.elements.length) (fun depth =>
    sigmaListing boolListing (fun flag => selfcoreOriginalGenuineDepthGraphListing vertices h m depth.val flag))

theorem selfcore_original_ALL_depth_graph_ENTIRE_ext {V : Type}
    (vertices : FiniteListing V) {h m : V}
    (first second : SelfcoreOriginalAllDepthGraphs vertices h m)
    (same : first.snd.snd.val=second.snd.snd.val) : first=second := by
  rcases first with ⟨firstDepth,firstFlag,firstGraph⟩
  rcases second with ⟨secondDepth,secondFlag,secondGraph⟩
  obtain ⟨firstFrame,left⟩ := firstGraph.property
  obtain ⟨secondFrame,right⟩ := secondGraph.property
  have unique := selfcore_original_GENUINE_graph_ALL_depth_flag_unique vertices firstFrame secondFrame
    firstGraph.val left (same.symm ▸ right)
  have depths : firstDepth=secondDepth := Fin.ext unique.1
  cases depths
  cases unique.2
  have graphs : firstGraph=secondGraph := Subtype.ext same
  cases graphs
  rfl

noncomputable def selfcoreOriginalNonflatAllDepthLabels {V : Type}
    (vertices : FiniteListing V) {h m : V} (different : m≠h) :
    LabelIso (SelfcoreOriginalNonflatGraphs vertices h m) (SelfcoreOriginalAllDepthGraphs vertices h m) where
  forward := fun graph => by
    let existence := selfcore_original_NONFLAT_ENTIRE_depth_frame_exists vertices different graph.val graph.property
    let depth := Classical.choose existence
    let flag := Classical.choose (Classical.choose_spec existence)
    let frame := Classical.choose (Classical.choose_spec (Classical.choose_spec existence))
    have condition := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec existence))
    have bound := selfcore_original_independent_frame_depth_physical_bound vertices frame
    exact ⟨⟨depth,by omega⟩,flag,graph.val,frame,condition⟩
  backward := fun data => ⟨data.snd.snd.val,by
    obtain ⟨frame,condition⟩ := data.snd.snd.property
    exact selfcore_original_GENUINE_depth_NONFLAT_original_domain vertices frame data.snd.snd.val condition⟩
  left_inverse := fun graph => Subtype.ext rfl
  right_inverse := fun data => selfcore_original_ALL_depth_graph_ENTIRE_ext vertices _ data rfl

theorem selfcore_original_NONFLAT_ENTIRE_depth_flag_graph_count {V : Type}
    (vertices : FiniteListing V) {h m : V} (different : m≠h) :
    finiteCardinality ⟨selfcoreOriginalNonflatGraphListing vertices h m⟩=
      ((finListing vertices.elements.length).elements.map (fun depth =>
        (boolListing.elements.map (fun flag =>
          finiteCardinality ⟨selfcoreOriginalGenuineDepthGraphListing vertices h m depth.val flag⟩)).sum)).sum := by
  let labels := selfcoreOriginalNonflatAllDepthLabels vertices different
  have counted := cardinality_sigma (finListing vertices.elements.length)
    (B := fun (depth : Fin vertices.elements.length) => (flag : Bool) × SelfcoreOriginalGenuineDepthGraphs vertices h m depth.val flag)
    (fun depth => ⟨sigmaListing boolListing (fun flag => selfcoreOriginalGenuineDepthGraphListing vertices h m depth.val flag)⟩)
    ⟨selfcoreOriginalAllDepthGraphListing vertices h m⟩
  refine (cardinality_bijection ⟨selfcoreOriginalNonflatGraphListing vertices h m⟩
    ⟨selfcoreOriginalAllDepthGraphListing vertices h m⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse).trans (counted.trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro depth _
  exact cardinality_sigma boolListing
    (fun flag => ⟨selfcoreOriginalGenuineDepthGraphListing vertices h m depth.val flag⟩) _

theorem selfcore_original_NONFLAT_ALL_depth_flags_ENTIRE_actual_A_query_graph_count {V Other : Type}
    (vertices : FiniteListing V) {h m : V} (different : m≠h)
    (cache : StandaloneValidHeaderFMMSharedCache Other)
    (valid : StandaloneValidHeaderFMMSharedCacheModels cache) :
    (finiteCardinality ⟨selfcoreOriginalNonflatGraphListing vertices h m⟩ : Int)=
      ((finListing vertices.elements.length).elements.map (fun depth =>
        (boolListing.elements.map (fun flag =>
          ((colorPopulationVectorListing (selfcoreChainOrdinaryListing vertices h m)
            (finListing (depth.val+2))).elements.map (fun counts =>
              (numericPopulationSequentialCoefficient (selfcoreChainOrdinaryListing vertices h m).elements.length
                (finListing (depth.val+2)).elements (fun i => (counts i).val) : Int)*
              selfcoreChainProfileWeight vertices h m depth.val flag counts*
              weightedTableObservation (standaloneValidHeaderFMMASharedQuery ((counts 0).val) cache).1
                (fun degree =>
                  let sizes := selfcoreOriginalPopulationStockSizes
                    (selfcoreNumericProfilePopulation (fun i => (counts i).val)) depth.val
                  standaloneValidHeaderSelfcorePhysicalMidSum (sizes.length+1)
                    (selfcoreNativeWholeStockSourceSizes sizes ((counts 0).val)
                      ((counts ⟨depth.val+1,by omega⟩).val))
                    flag (vertices.elements.length+1) ⟨1,by omega⟩ [] [degree]))).sum)).sum)).sum := by
  rw [selfcore_original_NONFLAT_ENTIRE_depth_flag_graph_count vertices different,← sum_map_nat_cast]
  apply congrArg List.sum
  apply List.map_congr_left
  intro depth _
  rw [← sum_map_nat_cast]
  apply congrArg List.sum
  apply List.map_congr_left
  intro flag _
  exact selfcore_original_GENUINE_depth_ENTIRE_actual_A_query_graph_count vertices different depth.val flag cache valid

open Classical

noncomputable def SelfcoreOriginalWholeGraphCondition {V : Type}
    (vertices : FiniteListing V) (h m : V) (graph : StrongRootedGraph V h) : Prop :=
  T1T2Collapse graph.val m ∧ CoreSelfcoreShape (selfcoreOriginalTwoMarkGraphState vertices h m graph)

noncomputable def SelfcoreOriginalWholeGraphs {V : Type} (vertices : FiniteListing V) (h m : V) :=
  {graph : StrongRootedGraph V h // SelfcoreOriginalWholeGraphCondition vertices h m graph}

noncomputable def selfcoreOriginalWholeGraphListing {V : Type}
    (vertices : FiniteListing V) (h m : V) : FiniteListing (SelfcoreOriginalWholeGraphs vertices h m) :=
  subtypeListing (strongRootedGraphListing vertices h) _

theorem selfcore_original_NONFLAT_not_root_deleted_acyclic {V : Type}
    (vertices : FiniteListing V) {h m : V} (graph : SelfcoreOriginalNonflatGraphs vertices h m) :
    ¬ Acyclic (deleteVertex graph.val.val h) := by
  intro flat
  obtain ⟨_,_,node,a,b,first,second,separate⟩ := graph.property
  have localFlat : Acyclic (deleteVertex (inside graph.val.val (fun _ => True)) h) := by
    simpa only [inside_true_eq] using flat
  have singleton := selfcore_flat_hierarchy_ALL_proper_regions_singleton trivial localFlat node.descent node.outsideHeader
  have ae : a=node.entry.val := (Iff.of_eq (congrFun singleton a)).mp first
  have be : b=node.entry.val := (Iff.of_eq (congrFun singleton b)).mp second
  exact separate (ae.trans be.symm)

theorem selfcore_original_WHOLE_not_flat_ENTIRE_nonflat_domain {V : Type}
    (vertices : FiniteListing V) {h m : V} (graph : SelfcoreOriginalWholeGraphs vertices h m)
    (notFlat : ¬ Acyclic (deleteVertex graph.val.val h)) :
    SelfcoreOriginalNonflatGraphCondition vertices h m graph.val := by
  by_cases nonflat : SelfcoreOriginalNonflatGraphCondition vertices h m graph.val
  · exact nonflat
  · have singletons : ∀ node : OriginalTowerReturnNode (selfcoreOriginalTwoMarkGraphState vertices h m graph.val),
        ∀ a b,node.region a → node.region b → a=b := by
      intro node a b first second
      by_cases same : a=b
      · exact same
      · exact False.elim (nonflat ⟨graph.property.1,graph.property.2,node,a,b,first,second,same⟩)
    exact False.elim (notFlat (selfcore_original_all_proper_nodes_singleton_actual_flat
      (selfcoreOriginalTwoMarkGraphState vertices h m graph.val) graph.val.property.2.1 singletons))

noncomputable def selfcoreOriginalFlatWholeGraph {V : Type} (vertices : FiniteListing V) (h m : V)
    (graph : FlatMarkedWholeValidGraph V h m) : SelfcoreOriginalWholeGraphs vertices h m := by
  let strong : StrongRootedGraph V h := ⟨graph.val.val,graph.val.property.1,graph.val.property.2.2,
    flat_root_reducible vertices.elements vertices.complete (graph.val.property.1 h) graph.val.property.2.1⟩
  exact ⟨strong,graph.property,selfcore_native_flat_graph_original_core_shape vertices h strong
    graph.val.property.2.1 (fun a => a=h ∨ a=m)⟩

noncomputable def selfcoreOriginalWholeToFlatNonflat {V : Type} (vertices : FiniteListing V) (h m : V)
    (graph : SelfcoreOriginalWholeGraphs vertices h m) :
    Sum (FlatMarkedWholeValidGraph V h m) (SelfcoreOriginalNonflatGraphs vertices h m) :=
  if flat : Acyclic (deleteVertex graph.val.val h) then
    Sum.inl ⟨⟨graph.val.val,graph.val.property.1,flat,graph.val.property.2.1⟩,graph.property.1⟩
  else Sum.inr ⟨graph.val,selfcore_original_WHOLE_not_flat_ENTIRE_nonflat_domain vertices graph flat⟩

noncomputable def selfcoreOriginalFlatNonflatToWhole {V : Type} (vertices : FiniteListing V) (h m : V) :
    Sum (FlatMarkedWholeValidGraph V h m) (SelfcoreOriginalNonflatGraphs vertices h m) →
      SelfcoreOriginalWholeGraphs vertices h m
  | Sum.inl graph => selfcoreOriginalFlatWholeGraph vertices h m graph
  | Sum.inr graph => ⟨graph.val,graph.property.1,graph.property.2.1⟩

noncomputable def selfcoreOriginalWholeFlatNonflatLabels {V : Type} (vertices : FiniteListing V) (h m : V) :
    LabelIso (SelfcoreOriginalWholeGraphs vertices h m)
      (Sum (FlatMarkedWholeValidGraph V h m) (SelfcoreOriginalNonflatGraphs vertices h m)) where
  forward := selfcoreOriginalWholeToFlatNonflat vertices h m
  backward := selfcoreOriginalFlatNonflatToWhole vertices h m
  left_inverse := fun graph => by
    unfold selfcoreOriginalWholeToFlatNonflat
    split
    · apply Subtype.ext; apply Subtype.ext; rfl
    · rfl
  right_inverse := fun data => by
    cases data with
    | inl graph =>
      change selfcoreOriginalWholeToFlatNonflat vertices h m (selfcoreOriginalFlatWholeGraph vertices h m graph)=_
      unfold selfcoreOriginalWholeToFlatNonflat
      split
      · apply congrArg Sum.inl
        apply Subtype.ext
        apply Subtype.ext
        rfl
      · rename_i absent
        exact False.elim (absent graph.val.property.2.1)
    | inr graph =>
      have notFlat := selfcore_original_NONFLAT_not_root_deleted_acyclic vertices graph
      change selfcoreOriginalWholeToFlatNonflat vertices h m ⟨graph.val,graph.property.1,graph.property.2.1⟩=_
      unfold selfcoreOriginalWholeToFlatNonflat
      split
      · rename_i flat
        exact False.elim (notFlat flat)
      · rfl

theorem selfcore_original_WHOLE_ENTIRE_flat_plus_nonflat_graph_count {V : Type}
    (vertices : FiniteListing V) {h m : V} (different : m≠h) :
    finiteCardinality ⟨selfcoreOriginalWholeGraphListing vertices h m⟩=
      flatMarkedWholeShapeNative vertices.elements.length+
        finiteCardinality ⟨selfcoreOriginalNonflatGraphListing vertices h m⟩ := by
  let labels := selfcoreOriginalWholeFlatNonflatLabels vertices h m
  have joined := cardinality_bijection ⟨selfcoreOriginalWholeGraphListing vertices h m⟩
    ⟨sumListing (flatMarkedWholeValidGraphListing vertices h m) (selfcoreOriginalNonflatGraphListing vertices h m)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  have split := cardinality_sum ⟨flatMarkedWholeValidGraphListing vertices h m⟩
    ⟨selfcoreOriginalNonflatGraphListing vertices h m⟩
    ⟨sumListing (flatMarkedWholeValidGraphListing vertices h m) (selfcoreOriginalNonflatGraphListing vertices h m)⟩
  rw [flat_marked_WHOLE_original_native_shape_sum vertices different] at split
  exact joined.trans split

theorem selfcore_original_WHOLE_ALL_orders_ENTIRE_actual_A_query_graph_count {V Other : Type}
    (vertices : FiniteListing V) {h m : V} (different : m≠h)
    (cache : StandaloneValidHeaderFMMSharedCache Other)
    (valid : StandaloneValidHeaderFMMSharedCacheModels cache) :
    (finiteCardinality ⟨selfcoreOriginalWholeGraphListing vertices h m⟩ : Int)=
      (flatMarkedWholeShapeNative vertices.elements.length : Int)+
      ((finListing vertices.elements.length).elements.map (fun depth =>
        (boolListing.elements.map (fun flag =>
          ((colorPopulationVectorListing (selfcoreChainOrdinaryListing vertices h m)
            (finListing (depth.val+2))).elements.map (fun counts =>
              (numericPopulationSequentialCoefficient (selfcoreChainOrdinaryListing vertices h m).elements.length
                (finListing (depth.val+2)).elements (fun i => (counts i).val) : Int)*
              selfcoreChainProfileWeight vertices h m depth.val flag counts*
              weightedTableObservation (standaloneValidHeaderFMMASharedQuery ((counts 0).val) cache).1
                (fun degree =>
                  let sizes := selfcoreOriginalPopulationStockSizes
                    (selfcoreNumericProfilePopulation (fun i => (counts i).val)) depth.val
                  standaloneValidHeaderSelfcorePhysicalMidSum (sizes.length+1)
                    (selfcoreNativeWholeStockSourceSizes sizes ((counts 0).val)
                      ((counts ⟨depth.val+1,by omega⟩).val))
                    flag (vertices.elements.length+1) ⟨1,by omega⟩ [] [degree]))).sum)).sum)).sum := by
  rw [selfcore_original_WHOLE_ENTIRE_flat_plus_nonflat_graph_count vertices different,Int.natCast_add]
  rw [selfcore_original_NONFLAT_ALL_depth_flags_ENTIRE_actual_A_query_graph_count vertices different cache valid]


theorem selfcore_source_fin_shift_word (n start : Nat) (f : Nat → Nat) :
    ((finListing n).elements.map (fun i => f (start+i.val)))=
      (List.range' start n).map f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((List.finRange (n+1)).map _)=_
    rw [List.finRange_succ_last,List.map_append,List.map_map,List.map_singleton,
      List.range'_1_concat,List.map_append,List.map_singleton]
    simpa only [Function.comp_def,Fin.val_castSucc,Fin.val_last,finListing] using
      congrArg (fun xs => xs++[f (start+n)]) ih

/-- The literal source ts vector: add the fixed root and mark only at its endpoints. -/
def selfcoreSourceBlockSizes {depth : Nat} (counts : Fin (depth+2) → Nat)
    (i : Fin (depth+2)) : Nat :=
  if i.val=0 ∨ i.val=depth+1 then counts i+1 else counts i

/-- The source pools loop removes the fixed endpoint labels. -/
def selfcoreSourceOrdinaryPools {depth : Nat} (ts : Fin (depth+2) → Nat) : List Nat :=
  (finListing (depth+2)).elements.map (fun i =>
    if i.val=0 ∨ i.val=depth+1 then ts i-1 else ts i)

theorem selfcore_profile_SOURCE_ENTIRE_ordered_pools {depth : Nat}
    (counts : Fin (depth+2) → Nat) :
    selfcoreSourceOrdinaryPools (selfcoreSourceBlockSizes counts)=
      (finListing (depth+2)).elements.map counts := by
  unfold selfcoreSourceOrdinaryPools
  apply List.map_congr_left
  intro i _
  unfold selfcoreSourceBlockSizes
  split <;> simp_all

/-- The two source entry-designation loops, after the sequential binomial loop. -/
def selfcoreSourceEntryDesignation {depth : Nat} (flag : Bool)
    (ts : Fin (depth+2) → Nat) : Nat :=
  (((finListing depth).elements.map (fun i => ts ⟨i.val+1,by omega⟩)).prod)*
    (if flag=true then 1 else ts ⟨depth+1,by omega⟩-1)

theorem selfcore_profile_SOURCE_ENTIRE_entry_designations {V : Type}
    (vertices : FiniteListing V) (h m : V) (depth : Nat) (flag : Bool)
    (counts : ColorPopulationVector (selfcoreChainOrdinaryListing vertices h m) (Fin (depth+2)))
    (fat : 0<(counts ⟨depth+1,by omega⟩).val) :
    selfcoreChainProfileWeight vertices h m depth flag counts=
      (selfcoreSourceEntryDesignation flag (selfcoreSourceBlockSizes (fun i => (counts i).val)) : Int) := by
  unfold selfcoreChainProfileWeight
  rw [ite_eq_left fat]
  unfold selfcoreSourceEntryDesignation
  apply congrArg (fun a : Nat => (a : Int))
  change ((List.finRange (depth+1)).map _).prod=_
  rw [List.finRange_succ_last,List.map_append,List.map_map,List.map_singleton,List.prod_append]
  simp only [List.prod_cons,List.prod_nil,Nat.mul_one]
  congr 1
  · apply congrArg List.prod
    apply List.map_congr_left
    intro i _
    have different : ¬(i.val=depth ∧ flag=true) := by omega
    have internal : ¬((i.val+1=0) ∨ (i.val+1=depth+1)) := by omega
    simp only [Function.comp_def,Fin.val_castSucc,ite_eq_right different,
      selfcoreSourceBlockSizes,ite_eq_right internal]
    rfl
  · by_cases marked : flag=true
    · simp [Fin.val_last,marked]
    · simp [Fin.val_last,marked,selfcoreSourceBlockSizes]
      rfl

/-- Exact source lf, retaining its composition/fat guards for arbitrary candidates. -/
def selfcoreSourceLabelFactor (n depth : Nat) (flag : Bool)
    (ts : Fin (depth+2) → Nat) : Int :=
  if (selfcoreSourceOrdinaryPools ts).sum=n-2 ∧ 2≤ts ⟨depth+1,by omega⟩ then
    (numericSequentialMultinomial (n-2) (selfcoreSourceOrdinaryPools ts)*
      selfcoreSourceEntryDesignation flag ts : Nat)
  else 0

theorem selfcore_profile_SOURCE_ENTIRE_label_factor {V : Type}
    (vertices : FiniteListing V) (h m : V) (depth : Nat) (flag : Bool)
    (counts : ColorPopulationVector (selfcoreChainOrdinaryListing vertices h m) (Fin (depth+2)))
    (ordinary : (selfcoreChainOrdinaryListing vertices h m).elements.length=vertices.elements.length-2) :
    (numericPopulationSequentialCoefficient (selfcoreChainOrdinaryListing vertices h m).elements.length
      (finListing (depth+2)).elements (fun i => (counts i).val) : Int)*
      selfcoreChainProfileWeight vertices h m depth flag counts=
    selfcoreSourceLabelFactor vertices.elements.length depth flag
      (selfcoreSourceBlockSizes (fun i => (counts i).val)) := by
  classical
  unfold numericPopulationSequentialCoefficient selfcoreSourceLabelFactor
  rw [selfcore_profile_SOURCE_ENTIRE_ordered_pools]
  simp only [ordinary]
  have endpoint : selfcoreSourceBlockSizes (fun i => (counts i).val) ⟨depth+1,by omega⟩=
      (counts ⟨depth+1,by omega⟩).val+1 := by
    unfold selfcoreSourceBlockSizes
    rw [ite_eq_left (Or.inr rfl)]
  rw [endpoint]
  by_cases total : ((finListing (depth+2)).elements.map (fun i => (counts i).val)).sum=vertices.elements.length-2
  · rw [ite_eq_left total]
    by_cases fat : 0<(counts ⟨depth+1,by omega⟩).val
    · rw [ite_eq_left (And.intro total (by omega)),
        selfcore_profile_SOURCE_ENTIRE_entry_designations vertices h m depth flag counts fat,Int.natCast_mul]
    · rw [ite_eq_right (by omega)]
      simp only [selfcoreChainProfileWeight,ite_eq_right fat,Int.mul_zero]
  · rw [ite_eq_right total,ite_eq_right (by intro h; exact total h.1),Int.natCast_zero,Int.zero_mul]

theorem selfcore_original_ordinary_population_SOURCE_remainder {V : Type}
    (vertices : FiniteListing V) {h m : V} (different : m≠h) :
    (selfcoreChainOrdinaryListing vertices h m).elements.length=vertices.elements.length-2 := by
  classical
  have count := allowed_two_length vertices h m (Ne.symm different)
  rw [allowedLoopListing,subtypeListing_length] at count
  rw [selfcoreChainOrdinaryListing,subtypeListing_length]
  simpa only [not_or] using count

/-- The literal source svec=[t-1 for t in ts], with zero outside the vector. -/
def selfcoreSourceSizeVector {depth : Nat} (ts : Fin (depth+2) → Nat) (j : Nat) : Nat :=
  if bound : j<depth+2 then ts ⟨j,bound⟩-1 else 0

theorem selfcore_profile_SOURCE_ENTIRE_size_vector {depth : Nat}
    (counts : Fin (depth+2) → Nat) :
    selfcoreNativeWholeStockSourceSizes
      (selfcoreOriginalPopulationStockSizes (selfcoreNumericProfilePopulation counts) depth)
      (counts 0) (counts ⟨depth+1,by omega⟩)=
        selfcoreSourceSizeVector (selfcoreSourceBlockSizes counts) := by
  funext j
  have coordinates := selfcore_numeric_profile_SOURCE_ALL_size_coordinates counts
  dsimp only at coordinates
  by_cases bound : j<depth+2
  · unfold selfcoreSourceSizeVector
    rw [dite_eq_left bound]
    by_cases zero : j=0
    · subst j
      rw [coordinates.1]
      simp [selfcoreSourceBlockSizes]
    · by_cases last : j=depth+1
      · subst j
        rw [coordinates.2.1]
        simp [selfcoreSourceBlockSizes]
      · rw [coordinates.2.2 j (by omega) (by omega)]
        unfold selfcoreSourceBlockSizes
        rw [ite_eq_right (show ¬(j=0 ∨ j=depth+1) by omega)]
  · unfold selfcoreSourceSizeVector selfcoreNativeWholeStockSourceSizes
    rw [dite_eq_right bound,ite_eq_right (by omega)]
    rw [selfcore_original_population_stock_sizes_length,ite_eq_right (by omega)]
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none]
    · rfl
    · rw [List.length_reverse,selfcore_original_population_stock_sizes_length]
      omega

/-- Each original physical profile gives exactly the literal source lf*sub row.
No positivity or total premise is needed: excluded candidates contribute zero. -/
theorem selfcore_original_profile_ENTIRE_actual_SOURCE_row {V Other : Type}
    (vertices : FiniteListing V) {h m : V} (different : m≠h) (depth : Nat) (flag : Bool)
    (counts : ColorPopulationVector (selfcoreChainOrdinaryListing vertices h m) (Fin (depth+2)))
    (cache : StandaloneValidHeaderFMMSharedCache Other)
    (valid : StandaloneValidHeaderFMMSharedCacheModels cache) :
    (numericPopulationSequentialCoefficient (selfcoreChainOrdinaryListing vertices h m).elements.length
      (finListing (depth+2)).elements (fun i => (counts i).val) : Int)*
      selfcoreChainProfileWeight vertices h m depth flag counts*
      selfcoreNumericProfileWholePhysicalMid depth flag (fun i => (counts i).val) vertices.elements.length=
    let ts := selfcoreSourceBlockSizes (fun i => (counts i).val)
    selfcoreSourceLabelFactor vertices.elements.length depth flag ts*
      weightedTableObservation (standaloneValidHeaderFMMASharedQuery (ts 0-1) cache).1
        (fun degree => standaloneValidHeaderSelfcorePhysicalMidSum (depth+1)
          (selfcoreSourceSizeVector ts) flag (vertices.elements.length+1) ⟨1,by omega⟩ [] [degree]) := by
  dsimp only
  rw [selfcore_profile_SOURCE_ENTIRE_label_factor vertices h m depth flag counts
    (selfcore_original_ordinary_population_SOURCE_remainder vertices different)]
  rw [selfcore_numeric_profile_ENTIRE_physical_mid_actual_A_query depth flag
    (fun i => (counts i).val) vertices.elements.length cache valid]
  simp only [selfcore_profile_SOURCE_ENTIRE_size_vector]
  have outer : selfcoreSourceBlockSizes (fun i => (counts i).val) 0-1=(counts 0).val := by
    simp [selfcoreSourceBlockSizes]
  rw [outer]
  have arity := selfcore_original_population_stock_sizes_length
    (selfcoreNumericProfilePopulation (fun i => (counts i).val)) depth
  apply congrArg (fun x : Int => selfcoreSourceLabelFactor vertices.elements.length depth flag
    (selfcoreSourceBlockSizes (fun i => (counts i).val))*x)
  apply congrArg (weightedTableObservation (standaloneValidHeaderFMMASharedQuery ((counts 0).val) cache).1)
  funext degree
  have transport : ∀ a b : Nat, a=b →
      standaloneValidHeaderSelfcorePhysicalMidSum (a+1)
        (selfcoreSourceSizeVector (selfcoreSourceBlockSizes (fun i => (counts i).val)))
        flag (vertices.elements.length+1) ⟨1,by omega⟩ [] [degree]=
      standaloneValidHeaderSelfcorePhysicalMidSum (b+1)
        (selfcoreSourceSizeVector (selfcoreSourceBlockSizes (fun i => (counts i).val)))
        flag (vertices.elements.length+1) ⟨1,by omega⟩ [] [degree] := by
    intro a b same
    cases same
    rfl
  exact transport _ _ arity

noncomputable def selfcoreSourceActualSizeRow {Other : Type} (n depth : Nat) (flag : Bool)
    (ts : Fin (depth+2) → Nat) (cache : StandaloneValidHeaderFMMSharedCache Other) : Int :=
  selfcoreSourceLabelFactor n depth flag ts*
    weightedTableObservation (standaloneValidHeaderFMMASharedQuery (ts 0-1) cache).1
      (fun degree => standaloneValidHeaderSelfcorePhysicalMidSum (depth+1)
        (selfcoreSourceSizeVector ts) flag (n+1) ⟨1,by omega⟩ [] [degree])

/-- Complete ORIGINAL graph count with every summand transferred to the actual
source ordered size vector, binomial/entry lf loop and A-query/mid callback.
The independent profile indexing is retained pending the composition-loop bijection. -/
theorem selfcore_original_WHOLE_ALL_orders_ENTIRE_actual_SOURCE_size_rows {V Other : Type}
    (vertices : FiniteListing V) {h m : V} (different : m≠h)
    (cache : StandaloneValidHeaderFMMSharedCache Other)
    (valid : StandaloneValidHeaderFMMSharedCacheModels cache) :
    (finiteCardinality ⟨selfcoreOriginalWholeGraphListing vertices h m⟩ : Int)=
      (flatMarkedWholeShapeNative vertices.elements.length : Int)+
      ((finListing vertices.elements.length).elements.map (fun depth =>
        (boolListing.elements.map (fun flag =>
          ((colorPopulationVectorListing (selfcoreChainOrdinaryListing vertices h m)
            (finListing (depth.val+2))).elements.map (fun counts =>
              selfcoreSourceActualSizeRow vertices.elements.length depth.val flag
                (selfcoreSourceBlockSizes (fun i => (counts i).val)) cache)).sum)).sum)).sum := by
  rw [selfcore_original_WHOLE_ALL_orders_ENTIRE_actual_A_query_graph_count vertices different cache valid]
  apply congrArg (fun x : Int => (flatMarkedWholeShapeNative vertices.elements.length : Int)+x)
  apply congrArg List.sum
  apply List.map_congr_left
  intro depth _
  apply congrArg List.sum
  apply List.map_congr_left
  intro flag _
  apply congrArg List.sum
  apply List.map_congr_left
  intro counts _
  have row := selfcore_original_profile_ENTIRE_actual_SOURCE_row vertices different depth.val flag counts cache valid
  rw [selfcore_numeric_profile_ENTIRE_physical_mid_actual_A_query depth.val flag
    (fun i => (counts i).val) vertices.elements.length cache valid] at row
  exact row

theorem selfcore_SOURCE_pools_literal_loop {depth : Nat} (ts : Fin (depth+2) → Nat) :
    selfcoreSourceOrdinaryPools ts=
      (ts 0-1)::(((finListing depth).elements.map (fun i => ts ⟨i.val+1,by omega⟩))++
        [ts ⟨depth+1,by omega⟩-1]) := by
  unfold selfcoreSourceOrdinaryPools
  change ((List.finRange ((depth+1)+1)).map _)=_
  rw [List.finRange_succ,List.map_cons,List.map_map]
  simp only [Fin.val_zero]
  simp only [true_or,ite_true]
  apply congrArg (fun xs => (ts 0-1)::xs)
  rw [List.finRange_succ_last,List.map_append,List.map_map,List.map_singleton]
  congr 1
  · apply List.map_congr_left
    intro i _
    have internal : ¬(i.val+1=0 ∨ i.val+1=depth+1) := by omega
    simp only [Function.comp_def,Fin.val_succ,Fin.val_castSucc,ite_eq_right internal]
    rfl
  · simp only [Function.comp_def,Fin.val_succ,Fin.val_last,or_true,ite_true]
    rfl

theorem selfcore_SOURCE_entry_literal_range_loop {depth : Nat} (flag : Bool)
    (ts : Fin (depth+2) → Nat) :
    selfcoreSourceEntryDesignation flag ts=
      ((List.range' 1 depth).map (fun j => if bound : j<depth+2 then ts ⟨j,bound⟩ else 0)).prod*
        (if flag=true then 1 else ts ⟨depth+1,by omega⟩-1) := by
  unfold selfcoreSourceEntryDesignation
  apply congrArg (fun a => a*(if flag=true then 1 else ts ⟨depth+1,by omega⟩-1))
  apply congrArg List.prod
  have word := selfcore_source_fin_shift_word depth 1
    (fun j => if bound : j<depth+2 then ts ⟨j,bound⟩ else 0)
  rw [←word]
  apply List.map_congr_left
  intro i _
  rw [dite_eq_left (show 1+i.val<depth+2 by omega)]
  have same : (⟨i.val+1,by omega⟩ : Fin (depth+2))=⟨1+i.val,by omega⟩ := Fin.ext (by dsimp only; omega)
  rw [same]


/-- Literal _compositions_pos: arity-one shortcut and the source ascending first loop. -/
def selfcoreSourcePositiveCompositions : Nat → Nat → List (List Nat)
  | 0, _ => []
  | 1, n => [[n]]
  | k+2, n => (List.range' 1 (n-(k+1))).flatMap (fun first =>
      (selfcoreSourcePositiveCompositions (k+1) (n-first)).map (fun rest => first::rest))

theorem selfcore_source_positive_list_length_bound (row : List Nat)
    (positive : ∀ a∈row,0<a) : row.length≤row.sum := by
  induction row with
  | nil => simp
  | cons a rest ih =>
    have head := positive a (List.mem_cons_self)
    have tail := ih (fun b member => positive b (List.mem_cons_of_mem a member))
    simp only [List.length_cons,List.sum_cons]
    omega

theorem selfcore_source_positive_compositions_ENTIRE_membership (arity n : Nat)
    (nonempty : 0<arity) (nonzero : 0<n) (row : List Nat) :
    row∈selfcoreSourcePositiveCompositions arity n ↔
      row.length=arity ∧ row.sum=n ∧ ∀ a∈row,0<a := by
  induction arity generalizing n row with
  | zero => omega
  | succ arity ih =>
    cases arity with
    | zero =>
      cases row with
      | nil => simp [selfcoreSourcePositiveCompositions]
      | cons a rest =>
        cases rest with
        | nil =>
          simp [selfcoreSourcePositiveCompositions,eq_comm]
          intro same
          omega
        | cons b rest => simp [selfcoreSourcePositiveCompositions]
    | succ arity =>
      cases row with
      | nil => simp [selfcoreSourcePositiveCompositions]
      | cons a rest =>
        constructor
        · intro member
          obtain ⟨first,bounded,tailMember⟩ := List.mem_flatMap.mp member
          obtain ⟨tail,included,same⟩ := List.mem_map.mp tailMember
          obtain ⟨headEq,tailEq⟩ := List.cons.inj same
          subst first
          subst tail
          have bounds := List.mem_range'_1.mp bounded
          have tailPositive : 0<n-a := by omega
          have facts := (ih (n-a) (by omega) tailPositive rest).mp included
          refine ⟨by simp only [List.length_cons]; omega,by simp only [List.sum_cons]; omega,?_⟩
          intro b member
          rcases List.mem_cons.mp member with equal|later
          · subst b; omega
          · exact facts.2.2 b later
        · intro facts
          have headPositive := facts.2.2 a List.mem_cons_self
          have tailPositive := fun b member => facts.2.2 b (List.mem_cons_of_mem a member)
          have tailLength : rest.length=arity+1 := by simp only [List.length_cons] at facts; omega
          have tailBound := selfcore_source_positive_list_length_bound rest tailPositive
          have total : a+rest.sum=n := by simpa only [List.sum_cons] using facts.2.1
          have tailTotal : rest.sum=n-a := by simp only [List.sum_cons] at facts; omega
          have firstBound : a∈List.range' 1 (n-(arity+1)) := List.mem_range'_1.mpr (by omega)
          apply List.mem_flatMap.mpr
          refine ⟨a,firstBound,?_⟩
          exact List.mem_map.mpr ⟨rest,(ih (n-a) (by omega) (by omega) rest).mpr
            ⟨tailLength,tailTotal,tailPositive⟩,rfl⟩

theorem selfcore_source_positive_compositions_ENTIRE_nodup (arity n : Nat) :
    (selfcoreSourcePositiveCompositions arity n).Nodup := by
  induction arity generalizing n with
  | zero => simp [selfcoreSourcePositiveCompositions]
  | succ arity ih =>
    cases arity with
    | zero => simp [selfcoreSourcePositiveCompositions]
    | succ arity =>
      unfold selfcoreSourcePositiveCompositions
      apply List.pairwise_flatMap.mpr
      constructor
      · intro first _
        exact List.Pairwise.map (fun rest => first::rest)
          (fun left right different same => different (List.cons.inj same).2) (ih (n-first))
      · refine List.Pairwise.imp ?_ (List.nodup_range')
        intro first second different left leftMember right rightMember same
        obtain ⟨leftTail,_,leftShape⟩ := List.mem_map.mp leftMember
        obtain ⟨rightTail,_,rightShape⟩ := List.mem_map.mp rightMember
        rw [←leftShape,←rightShape] at same
        exact different (List.cons.inj same).1

theorem selfcore_source_vector_ENTIRE_word {depth : Nat} (f : Fin (depth+2) → Nat) :
    (finListing (depth+2)).elements.map f=
      f 0::(((finListing depth).elements.map (fun i => f ⟨i.val+1,by omega⟩))++
        [f ⟨depth+1,by omega⟩]) := by
  change ((List.finRange ((depth+1)+1)).map f)=_
  rw [List.finRange_succ,List.map_cons,List.map_map,List.finRange_succ_last,
    List.map_append,List.map_map,List.map_singleton]
  rfl

theorem selfcore_source_vector_ENTIRE_word_getD {arity : Nat} (f : Fin arity → Nat)
    (i : Fin arity) : ((finListing arity).elements.map f).getD i.val 0=f i := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp only [List.length_map,fin_listing_length]; exact i.isLt)]
  simp only [Option.getD_some,List.getElem_map]
  change f ((List.finRange arity)[i.val]'(by simpa only [List.length_finRange] using i.isLt))=f i
  rw [List.getElem_finRange]
  rfl

theorem selfcore_source_vector_ENTIRE_word_reconstruct {arity : Nat} (row : List Nat)
    (length : row.length=arity) :
    (finListing arity).elements.map (fun i => row.getD i.val 0)=row := by
  apply List.ext_getElem (by simp only [List.length_map,fin_listing_length]; exact length.symm)
  intro i left right
  rw [List.getElem_map]
  change row.getD ((List.finRange arity)[i]'(by simp only [List.length_map,fin_listing_length] at left; simpa only [List.length_finRange] using left)).val 0=row[i]
  rw [List.getElem_finRange]
  simp only [Fin.val_cast,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem right,Option.getD_some]

theorem selfcore_source_block_sizes_ENTIRE_sum {depth : Nat} (counts : Fin (depth+2) → Nat) :
    ((finListing (depth+2)).elements.map (selfcoreSourceBlockSizes counts)).sum=
      ((finListing (depth+2)).elements.map counts).sum+2 := by
  rw [selfcore_source_vector_ENTIRE_word,selfcore_source_vector_ENTIRE_word]
  have middle : ((finListing depth).elements.map (fun i => selfcoreSourceBlockSizes counts ⟨i.val+1,by omega⟩))=
      (finListing depth).elements.map (fun i => counts ⟨i.val+1,by omega⟩) := by
    apply List.map_congr_left
    intro i _
    unfold selfcoreSourceBlockSizes
    rw [ite_eq_right (show ¬(i.val+1=0 ∨ i.val+1=depth+1) by omega)]
  rw [middle]
  have first : selfcoreSourceBlockSizes counts 0=counts 0+1 := by simp [selfcoreSourceBlockSizes]
  have last : selfcoreSourceBlockSizes counts ⟨depth+1,by omega⟩=counts ⟨depth+1,by omega⟩+1 := by simp [selfcoreSourceBlockSizes]
  rw [first,last]
  simp only [List.sum_cons,List.sum_append,List.sum_nil,Nat.add_zero]
  omega

def selfcoreSourcePoolCounts {depth : Nat} (ts : Fin (depth+2) → Nat) (i : Fin (depth+2)) : Nat :=
  if i.val=0 ∨ i.val=depth+1 then ts i-1 else ts i

theorem selfcore_source_block_pool_ENTIRE_left_inverse {depth : Nat}
    (counts : Fin (depth+2) → Nat) :
    selfcoreSourcePoolCounts (selfcoreSourceBlockSizes counts)=counts := by
  funext i
  unfold selfcoreSourcePoolCounts selfcoreSourceBlockSizes
  split <;> simp_all

theorem selfcore_source_block_pool_ENTIRE_right_inverse {depth : Nat}
    (ts : Fin (depth+2) → Nat) (positive : ∀i,0<ts i) :
    selfcoreSourceBlockSizes (selfcoreSourcePoolCounts ts)=ts := by
  funext i
  have pos := positive i
  by_cases endpoint : i.val=0 ∨ i.val=depth+1
  · simp only [selfcoreSourcePoolCounts,selfcoreSourceBlockSizes,ite_eq_left endpoint]
    omega
  · simp only [selfcoreSourcePoolCounts,selfcoreSourceBlockSizes,ite_eq_right endpoint]

theorem selfcore_source_positive_blocks_ENTIRE_pool_sum {depth : Nat}
    (ts : Fin (depth+2) → Nat) (positive : ∀i,0<ts i) :
    ((finListing (depth+2)).elements.map (selfcoreSourcePoolCounts ts)).sum+2=
      ((finListing (depth+2)).elements.map ts).sum := by
  have sum := selfcore_source_block_sizes_ENTIRE_sum (selfcoreSourcePoolCounts ts)
  rw [selfcore_source_block_pool_ENTIRE_right_inverse ts positive] at sum
  exact sum.symm

/-- Exactly the nonzero physical population support, independently of graph codes. -/
def SelfcoreSourceAcceptedProfile (total depth : Nat) (counts : Fin (depth+2) → Fin (total+1)) : Prop :=
  ((finListing (depth+2)).elements.map (fun i => (counts i).val)).sum=total ∧
    0<(counts ⟨depth+1,by omega⟩).val ∧
      ∀ i : Fin depth,0<(counts ⟨i.val+1,by omega⟩).val

abbrev SelfcoreSourcePositiveFatRow (total depth : Nat) :=
  {row : List Nat // row∈selfcoreSourcePositiveCompositions (depth+2) (total+2) ∧
    2≤row.getD (depth+1) 0}

noncomputable def selfcoreSourceProfileToPositiveRow (total depth : Nat)
    (counts : {counts : Fin (depth+2) → Fin (total+1) // SelfcoreSourceAcceptedProfile total depth counts}) :
    SelfcoreSourcePositiveFatRow total depth := by
  let ts := selfcoreSourceBlockSizes (fun i => (counts.val i).val)
  have positive : ∀i,0<ts i := by
    intro i
    unfold ts selfcoreSourceBlockSizes
    split
    · omega
    · have internal : 0<i.val ∧ i.val<depth+1 := by omega
      have mid := counts.property.2.2 ⟨i.val-1,by omega⟩
      have same : (⟨(i.val-1)+1,by omega⟩ : Fin (depth+2))=i := Fin.ext (by dsimp only; omega)
      rw [same] at mid
      exact mid
  refine ⟨(finListing (depth+2)).elements.map ts,?_,?_⟩
  · apply (selfcore_source_positive_compositions_ENTIRE_membership (depth+2) (total+2) (by omega) (by omega) _).mpr
    refine ⟨by simp only [List.length_map,fin_listing_length],?_,?_⟩
    · dsimp only [ts]
      rw [selfcore_source_block_sizes_ENTIRE_sum,counts.property.1]
    · intro a member
      obtain ⟨i,_,same⟩ := List.mem_map.mp member
      subst a
      exact positive i
  · have coord := selfcore_source_vector_ENTIRE_word_getD ts (⟨depth+1,by omega⟩ : Fin (depth+2))
    rw [coord]
    dsimp only [ts]
    simp only [selfcoreSourceBlockSizes,or_true,ite_true]
    have fat := counts.property.2.1
    omega

theorem selfcore_source_positive_row_ENTIRE_coordinates {total depth : Nat}
    (row : SelfcoreSourcePositiveFatRow total depth) :
    let ts := fun i : Fin (depth+2) => row.val.getD i.val 0
    (∀i,0<ts i) ∧ ((finListing (depth+2)).elements.map ts).sum=total+2 ∧
      (finListing (depth+2)).elements.map ts=row.val := by
  have facts := (selfcore_source_positive_compositions_ENTIRE_membership (depth+2) (total+2)
    (by omega) (by omega) row.val).mp row.property.1
  have word := selfcore_source_vector_ENTIRE_word_reconstruct row.val facts.1
  dsimp only
  refine ⟨?_,?_,word⟩
  · intro i
    have bound : i.val<row.val.length := by rw [facts.1]; exact i.isLt
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem bound,Option.getD_some]
    exact facts.2.2 _ (List.getElem_mem bound)
  · rw [word,facts.2.1]

theorem selfcore_source_positive_row_ENTIRE_pool_facts {total depth : Nat}
    (row : SelfcoreSourcePositiveFatRow total depth) :
    let pool : Fin (depth+2) → Nat := selfcoreSourcePoolCounts (fun i => row.val.getD i.val 0)
    ((finListing (depth+2)).elements.map pool).sum=total ∧
      0<pool ⟨depth+1,by omega⟩ ∧ ∀ i : Fin depth,0<pool ⟨i.val+1,by omega⟩ := by
  have coords := selfcore_source_positive_row_ENTIRE_coordinates row
  dsimp only at coords ⊢
  refine ⟨?_,?_,?_⟩
  · have summed := selfcore_source_positive_blocks_ENTIRE_pool_sum
      (fun i => row.val.getD i.val 0) coords.1
    rw [coords.2.1] at summed
    omega
  · simp only [selfcoreSourcePoolCounts,or_true,ite_true]
    have fat := row.property.2
    omega
  · intro i
    have internal : ¬(i.val+1=0 ∨ i.val+1=depth+1) := by omega
    simp only [selfcoreSourcePoolCounts,ite_eq_right internal]
    exact coords.1 (⟨i.val+1,by omega⟩ : Fin (depth+2))

noncomputable def selfcoreSourcePositiveRowToProfile (total depth : Nat)
    (row : SelfcoreSourcePositiveFatRow total depth) :
    {counts : Fin (depth+2) → Fin (total+1) // SelfcoreSourceAcceptedProfile total depth counts} := by
  let pool : Fin (depth+2) → Nat := selfcoreSourcePoolCounts (fun i => row.val.getD i.val 0)
  have facts := selfcore_source_positive_row_ENTIRE_pool_facts row
  dsimp only at facts
  have bound : ∀i,pool i<total+1 := by
    intro i
    have le := numeric_sum_term_le (finListing (depth+2)).elements pool i
      ((finListing (depth+2)).complete i)
    rw [facts.1] at le
    omega
  exact ⟨fun i => ⟨pool i,bound i⟩,facts⟩

noncomputable def selfcoreSourceProfilePositiveRowLabels (total depth : Nat) :
    LabelIso {counts : Fin (depth+2) → Fin (total+1) // SelfcoreSourceAcceptedProfile total depth counts}
      (SelfcoreSourcePositiveFatRow total depth) where
  forward := selfcoreSourceProfileToPositiveRow total depth
  backward := selfcoreSourcePositiveRowToProfile total depth
  left_inverse := by
    intro counts
    apply Subtype.ext
    funext i
    apply Fin.ext
    change selfcoreSourcePoolCounts
      (fun j => ((finListing (depth+2)).elements.map
        (selfcoreSourceBlockSizes (fun k => (counts.val k).val))).getD j.val 0) i=(counts.val i).val
    have word : (fun j => ((finListing (depth+2)).elements.map
        (selfcoreSourceBlockSizes (fun k => (counts.val k).val))).getD j.val 0)=
      selfcoreSourceBlockSizes (fun k => (counts.val k).val) := by
      funext j
      exact selfcore_source_vector_ENTIRE_word_getD _ j
    rw [word,selfcore_source_block_pool_ENTIRE_left_inverse]
  right_inverse := by
    intro row
    apply Subtype.ext
    change ((finListing (depth+2)).elements.map
      (selfcoreSourceBlockSizes (selfcoreSourcePoolCounts (fun i => row.val.getD i.val 0))))=row.val
    have coords := selfcore_source_positive_row_ENTIRE_coordinates row
    dsimp only at coords
    rw [selfcore_source_block_pool_ENTIRE_right_inverse _ coords.1]
    exact coords.2.2

noncomputable def selfcoreSourcePositiveCompositionListing (total depth : Nat) :
    FiniteListing {row : List Nat // row∈selfcoreSourcePositiveCompositions (depth+2) (total+2)} where
  elements := (selfcoreSourcePositiveCompositions (depth+2) (total+2)).attach
  nodup := by
    have mapped : ((selfcoreSourcePositiveCompositions (depth+2) (total+2)).attach.map Subtype.val).Nodup := by
      rw [List.attach_map_subtype_val]
      exact selfcore_source_positive_compositions_ENTIRE_nodup _ _
    exact List.Pairwise.of_map Subtype.val
      (fun a b different same => different (congrArg Subtype.val same)) mapped
  complete := List.mem_attach _

noncomputable def selfcoreSourcePositiveFatNestedLabels (total depth : Nat) :
    LabelIso {row : {row : List Nat // row∈selfcoreSourcePositiveCompositions (depth+2) (total+2)} //
      2≤row.val.getD (depth+1) 0} (SelfcoreSourcePositiveFatRow total depth) where
  forward := fun row => ⟨row.val.val,row.val.property,row.property⟩
  backward := fun row => ⟨⟨row.val,row.property.1⟩,row.property.2⟩
  left_inverse := by intro row; rfl
  right_inverse := by intro row; rfl

noncomputable def selfcoreSourcePositiveFatRowListing (total depth : Nat) :
    FiniteListing (SelfcoreSourcePositiveFatRow total depth) :=
  selfcoreOrderedListingRelabel
    (subtypeListing (selfcoreSourcePositiveCompositionListing total depth) (fun row => 2≤row.val.getD (depth+1) 0))
    (selfcoreSourcePositiveFatNestedLabels total depth)

theorem selfcore_source_positive_fat_rows_ENTIRE_literal_sum (total depth : Nat) (weight : List Nat → Int) :
    ((selfcoreSourcePositiveFatRowListing total depth).elements.map (fun row => weight row.val)).sum=
      ((selfcoreSourcePositiveCompositions (depth+2) (total+2)).map
        (fun row => if 2≤row.getD (depth+1) 0 then weight row else 0)).sum := by
  classical
  unfold selfcoreSourcePositiveFatRowListing selfcoreOrderedListingRelabel
  rw [List.map_map]
  change ((subtypeListing (selfcoreSourcePositiveCompositionListing total depth)
    (fun row => 2≤row.val.getD (depth+1) 0)).elements.map (fun row => weight row.val.val)).sum=_
  rw [weighted_subtype_sum_integer (selfcoreSourcePositiveCompositionListing total depth)
    (fun row => 2≤row.val.getD (depth+1) 0) (fun row => weight row.val)]
  change (((selfcoreSourcePositiveCompositions (depth+2) (total+2)).attach).map
    (fun row => if 2≤row.val.getD (depth+1) 0 then weight row.val else 0)).sum=_
  rw [List.attach_map_val (f := fun row => if 2≤row.getD (depth+1) 0 then weight row else 0)]

theorem selfcore_original_profile_actual_SOURCE_row_ZERO_off_support {V Other : Type}
    (vertices : FiniteListing V) {h m : V} (different : m≠h) (depth : Nat) (flag : Bool)
    (counts : ColorPopulationVector (selfcoreChainOrdinaryListing vertices h m) (Fin (depth+2)))
    (cache : StandaloneValidHeaderFMMSharedCache Other)
    (valid : StandaloneValidHeaderFMMSharedCacheModels cache)
    (excluded : ¬SelfcoreSourceAcceptedProfile (selfcoreChainOrdinaryListing vertices h m).elements.length depth counts) :
    selfcoreSourceActualSizeRow vertices.elements.length depth flag
      (selfcoreSourceBlockSizes (fun i => (counts i).val)) cache=0 := by
  classical
  have row := selfcore_original_profile_ENTIRE_actual_SOURCE_row vertices different depth flag counts cache valid
  have zero : (numericPopulationSequentialCoefficient (selfcoreChainOrdinaryListing vertices h m).elements.length
      (finListing (depth+2)).elements (fun i => (counts i).val) : Int)*
      selfcoreChainProfileWeight vertices h m depth flag counts=0 := by
    by_cases coefficient : numericPopulationSequentialCoefficient (selfcoreChainOrdinaryListing vertices h m).elements.length
        (finListing (depth+2)).elements (fun i => (counts i).val)=0
    · rw [coefficient,Int.natCast_zero,Int.zero_mul]
    · by_cases entries : selfcoreChainProfileWeight vertices h m depth flag counts=0
      · rw [entries,Int.mul_zero]
      · have total : ((finListing (depth+2)).elements.map (fun i => (counts i).val)).sum=
            (selfcoreChainOrdinaryListing vertices h m).elements.length := by
          by_cases same : ((finListing (depth+2)).elements.map (fun i => (counts i).val)).sum=
              (selfcoreChainOrdinaryListing vertices h m).elements.length
          · exact same
          · exact False.elim (coefficient (by simp only [numericPopulationSequentialCoefficient,ite_eq_right same]))
        have positives := selfcore_chain_nonzero_profile_weight_ALL_cell_positivity vertices h m depth flag counts entries
        exact False.elim (excluded ⟨total,positives.1,fun i => by
          have positive := positives.2 (i.val+1) (by omega) (by omega)
          exact positive⟩)
  rw [zero,Int.zero_mul] at row
  exact row.symm

/-- ALL physical profiles regroup into the literal positive-composition loop;
fatness filtering and all zero-weight exclusions are proved, not assumed. -/
theorem selfcore_original_ALL_profiles_actual_SOURCE_positive_composition_rows {V Other : Type}
    (vertices : FiniteListing V) {h m : V} (different : m≠h) (depth : Nat) (flag : Bool)
    (cache : StandaloneValidHeaderFMMSharedCache Other)
    (valid : StandaloneValidHeaderFMMSharedCacheModels cache) :
    ((colorPopulationVectorListing (selfcoreChainOrdinaryListing vertices h m) (finListing (depth+2))).elements.map
      (fun counts => selfcoreSourceActualSizeRow vertices.elements.length depth flag
        (selfcoreSourceBlockSizes (fun i => (counts i).val)) cache)).sum=
      ((selfcoreSourcePositiveCompositions (depth+2) vertices.elements.length).map
        (fun row => if 2≤row.getD (depth+1) 0 then
          selfcoreSourceActualSizeRow vertices.elements.length depth flag
            (fun i => row.getD i.val 0) cache else 0)).sum := by
  classical
  let ordinary := selfcoreChainOrdinaryListing vertices h m
  let profiles := colorPopulationVectorListing ordinary (finListing (depth+2))
  let accepted := subtypeListing profiles (SelfcoreSourceAcceptedProfile ordinary.elements.length depth)
  let weight := fun counts : ColorPopulationVector ordinary (Fin (depth+2)) =>
    selfcoreSourceActualSizeRow vertices.elements.length depth flag
      (selfcoreSourceBlockSizes (fun i => (counts i).val)) cache
  have restricted := weighted_subtype_sum_integer profiles
    (SelfcoreSourceAcceptedProfile ordinary.elements.length depth) weight
  have entire : (profiles.elements.map weight).sum=(accepted.elements.map (fun counts => weight counts.val)).sum := by
    rw [restricted]
    apply congrArg List.sum
    apply List.map_congr_left
    intro counts _
    by_cases keep : SelfcoreSourceAcceptedProfile ordinary.elements.length depth counts
    · rw [ite_eq_left keep]
    · rw [ite_eq_right keep]
      exact selfcore_original_profile_actual_SOURCE_row_ZERO_off_support vertices different depth flag counts cache valid keep
  have regrouped := weighted_sum_relabel_integer accepted
    (selfcoreSourcePositiveFatRowListing ordinary.elements.length depth)
    (selfcoreSourceProfilePositiveRowLabels ordinary.elements.length depth)
    (fun counts => weight counts.val)
    (fun row => selfcoreSourceActualSizeRow vertices.elements.length depth flag (fun i => row.val.getD i.val 0) cache)
    (by
      intro counts
      dsimp only [weight]
      change selfcoreSourceActualSizeRow vertices.elements.length depth flag
          (selfcoreSourceBlockSizes (fun i => (counts.val i).val)) cache=
        selfcoreSourceActualSizeRow vertices.elements.length depth flag
          (fun i => ((finListing (depth+2)).elements.map
            (selfcoreSourceBlockSizes (fun i => (counts.val i).val))).getD i.val 0) cache
      have coordinates : (fun i => ((finListing (depth+2)).elements.map
            (selfcoreSourceBlockSizes (fun i => (counts.val i).val))).getD i.val 0)=
          selfcoreSourceBlockSizes (fun i => (counts.val i).val) := by
        funext i
        exact selfcore_source_vector_ENTIRE_word_getD _ i
      rw [coordinates])
  have bounded := selfcore_fat_seed_listing_length_at_least_two vertices h ⟨m,different⟩
  have remainder := selfcore_original_ordinary_population_SOURCE_remainder vertices different
  have full : ordinary.elements.length+2=vertices.elements.length := by dsimp only [ordinary]; omega
  change (profiles.elements.map weight).sum=_
  rw [entire,regrouped]
  rw [selfcore_source_positive_fat_rows_ENTIRE_literal_sum ordinary.elements.length depth
    (fun row => selfcoreSourceActualSizeRow vertices.elements.length depth flag
      (fun i => row.getD i.val 0) cache)]
  rw [full]

theorem selfcore_source_positive_fat_list_STRICT_length_bound (row : List Nat)
    (positive : ∀a∈row,0<a) (fat : ∃a∈row,2≤a) : row.length+1≤row.sum := by
  induction row with
  | nil => obtain ⟨a,member,_⟩ := fat; simp only [List.not_mem_nil] at member
  | cons a rest ih =>
    have head := positive a List.mem_cons_self
    have tailPos := fun b member => positive b (List.mem_cons_of_mem a member)
    obtain ⟨b,member,big⟩ := fat
    rcases List.mem_cons.mp member with same|later
    · subst b
      have bound := selfcore_source_positive_list_length_bound rest tailPos
      simp only [List.length_cons,List.sum_cons]
      omega
    · have bound := ih tailPos ⟨b,later,big⟩
      simp only [List.length_cons,List.sum_cons]
      omega

theorem selfcore_source_positive_fat_composition_EXACT_depth_bound (n depth : Nat)
    (positive : 0<n) (row : List Nat)
    (member : row∈selfcoreSourcePositiveCompositions (depth+2) n)
    (fat : 2≤row.getD (depth+1) 0) : depth+3≤n := by
  have facts := (selfcore_source_positive_compositions_ENTIRE_membership (depth+2) n (by omega) positive row).mp member
  have bound : depth+1<row.length := by rw [facts.1]; omega
  have fatValue : ∃a∈row,2≤a := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem bound,Option.getD_some] at fat
    exact ⟨row[depth+1],List.getElem_mem bound,fat⟩
  have size := selfcore_source_positive_fat_list_STRICT_length_bound row facts.2.2 fatValue
  rw [facts.1,facts.2.1] at size
  exact size

/-- Source composition/fatness filter, then mpos=(entry,single), in its actual loop order. -/
noncomputable def selfcoreSourceLiteralDepthSizeSum {Other : Type} (n depth : Nat)
    (cache : StandaloneValidHeaderFMMSharedCache Other) : Int :=
  ((selfcoreSourcePositiveCompositions (depth+2) n).map (fun row =>
    if 2≤row.getD (depth+1) 0 then
      ([true,false].map (fun flag => selfcoreSourceActualSizeRow n depth flag
        (fun i => row.getD i.val 0) cache)).sum else 0)).sum

theorem selfcore_source_literal_depth_size_sum_ZERO_outside_loop {Other : Type}
    (n depth : Nat) (atLeastTwo : 2≤n) (outside : n-2≤depth)
    (cache : StandaloneValidHeaderFMMSharedCache Other) :
    selfcoreSourceLiteralDepthSizeSum n depth cache=0 := by
  unfold selfcoreSourceLiteralDepthSizeSum
  calc
    _ = ((selfcoreSourcePositiveCompositions (depth+2) n).map (fun _ => (0 : Int))).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro row member
      rw [ite_eq_right (by
        intro fat
        have bound := selfcore_source_positive_fat_composition_EXACT_depth_bound n depth (by omega) row member fat
        omega)]
    _ = 0 := sum_map_zero_integer _

theorem selfcore_original_ALL_profiles_flags_actual_SOURCE_depth_loop {V Other : Type}
    (vertices : FiniteListing V) {h m : V} (different : m≠h) (depth : Nat)
    (cache : StandaloneValidHeaderFMMSharedCache Other)
    (valid : StandaloneValidHeaderFMMSharedCacheModels cache) :
    (boolListing.elements.map (fun flag =>
      ((colorPopulationVectorListing (selfcoreChainOrdinaryListing vertices h m) (finListing (depth+2))).elements.map
        (fun counts => selfcoreSourceActualSizeRow vertices.elements.length depth flag
          (selfcoreSourceBlockSizes (fun i => (counts i).val)) cache)).sum)).sum=
    selfcoreSourceLiteralDepthSizeSum vertices.elements.length depth cache := by
  have rows : (boolListing.elements.map (fun flag =>
      ((colorPopulationVectorListing (selfcoreChainOrdinaryListing vertices h m) (finListing (depth+2))).elements.map
        (fun counts => selfcoreSourceActualSizeRow vertices.elements.length depth flag
          (selfcoreSourceBlockSizes (fun i => (counts i).val)) cache)).sum)).sum=
      (boolListing.elements.map (fun flag =>
        ((selfcoreSourcePositiveCompositions (depth+2) vertices.elements.length).map
          (fun row => if 2≤row.getD (depth+1) 0 then selfcoreSourceActualSizeRow vertices.elements.length depth flag
            (fun i => row.getD i.val 0) cache else 0)).sum)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro flag _
    exact selfcore_original_ALL_profiles_actual_SOURCE_positive_composition_rows vertices different depth flag cache valid
  rw [rows,sum_map_exchange_integer]
  unfold selfcoreSourceLiteralDepthSizeSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro row _
  by_cases fat : 2≤row.getD (depth+1) 0
  · simp only [ite_eq_left fat,boolListing,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]
    exact Int.add_comm _ _
  · simp only [ite_eq_right fat,sum_map_zero_integer]

noncomputable def selfcoreSourceLiteralSizeLoopCount {Other : Type} (n : Nat)
    (cache : StandaloneValidHeaderFMMSharedCache Other) : Int :=
  (flatMarkedWholeShapeNative n : Int)+
    ((List.range' 1 (n-2)).map (fun k => selfcoreSourceLiteralDepthSizeSum n (k-1) cache)).sum

end ReducibleFlow.Formal

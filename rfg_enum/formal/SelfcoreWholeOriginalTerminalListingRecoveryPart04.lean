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
public import SelfcoreWholeOriginalTerminalListingRecoveryPart03
import all SelfcoreWholeOriginalTerminalListingRecoveryPart03

@[expose] public section

-- FR388: original fixed-depth graph populations to actual-size physical mid.
namespace ReducibleFlow.Formal
open Classical

open Classical

open Classical


/-! Exact physical exit listings, all original ancestor histogram lift factors and accepted simultaneous counts. -/
open Classical


section OriginalWholeIndependentVaryingChildJoin
universe u
open Classical

theorem marked_tower_independent_cells_ENTIRE_literal_outgoing (state : MarkedStrongState.{u})
    (cells : MarkedTowerIndependentVaryingCellChoices state) (q : MarkedLevelVertex state)
    (a : SelfcoreTowerCell (markedLevelLabel state) q) (r : {r // markedLevelRelation state q r}) :
    selfcoreTowerReturnOutgoing (markedTowerIndependentCellsRawChoices state cells) a.val r.val ↔
      (cells q).snd.val a r := by
  constructor
  · rintro ⟨arc,member,target,hit⟩
    have source : arc.val.1=q := member.symm.trans a.property
    cases arc with
    | mk pair edge =>
      cases pair with
      | mk first second =>
        change first=q at source
        change second=r.val at target
        subst first
        subst second
        exact hit
  · intro hit
    exact ⟨⟨(q,r.val),r.property⟩,a.property,rfl,hit⟩

noncomputable def markedTowerIndependentCellsToVaryingChoices (state : MarkedStrongState.{u})
    (cells : MarkedTowerIndependentVaryingCellChoices state) : MarkedTowerVaryingReturnChoices state := by
  refine ⟨markedTowerIndependentCellsRawChoices state cells,?_⟩
  intro q a
  have original := (cells q).snd.property.2 a
  simp only [false_or] at original
  apply Iff.trans ?_ original
  constructor
  · rintro ⟨r,arc,member,target,hit⟩
    have source : arc.val.1=q := member.symm.trans a.property
    have edge : markedLevelRelation state q r := by rw [← source,← target]; exact arc.property
    exact ⟨⟨r,edge⟩,(marked_tower_independent_cells_ENTIRE_literal_outgoing state cells q a ⟨r,edge⟩).mp
      ⟨arc,member,target,hit⟩⟩
  · rintro ⟨r,hit⟩
    exact ⟨r.val,(marked_tower_independent_cells_ENTIRE_literal_outgoing state cells q a r).mpr hit⟩

theorem marked_tower_independent_cells_ENTIRE_cells_choices_cells (state : MarkedStrongState.{u})
    (cells : MarkedTowerIndependentVaryingCellChoices state) :
    markedTowerVaryingChoicesToIndependentCells state (markedTowerIndependentCellsToVaryingChoices state cells)=cells := by
  funext q
  apply Sigma.ext (show (markedTowerVaryingChoicesToIndependentCells state (markedTowerIndependentCellsToVaryingChoices state cells) q).fst=(cells q).fst from rfl)
  apply heq_of_eq
  apply Subtype.ext
  funext a r
  apply propext
  exact marked_tower_independent_cells_ENTIRE_literal_outgoing state cells q a r

theorem marked_tower_independent_cells_ENTIRE_choices_cells_choices (state : MarkedStrongState.{u})
    (choices : MarkedTowerVaryingReturnChoices state) :
    markedTowerIndependentCellsToVaryingChoices state (markedTowerVaryingChoicesToIndependentCells state choices)=choices := by
  apply Subtype.ext
  cases choices with
  | mk choices cover =>
    cases choices with
    | mk returns sources =>
      change SelfcoreTowerReturnChoices.mk returns _=SelfcoreTowerReturnChoices.mk returns sources
      congr 1
      funext arc
      apply Subtype.ext
      funext a
      apply propext
      constructor
      · rintro ⟨other,member,target,hit⟩
        have first : other.val.1=arc.val.1 := member.symm.trans a.property
        have same : other=arc := Subtype.ext (Prod.ext first target)
        subst other
        exact hit
      · intro hit
        exact ⟨arc,a.property,rfl,hit⟩

noncomputable def markedTowerVaryingIndependentCellsLabels (state : MarkedStrongState.{u}) :
    LabelIso (MarkedTowerVaryingReturnChoices state) (MarkedTowerIndependentVaryingCellChoices state) where
  forward := markedTowerVaryingChoicesToIndependentCells state
  backward := markedTowerIndependentCellsToVaryingChoices state
  left_inverse := marked_tower_independent_cells_ENTIRE_choices_cells_choices state
  right_inverse := marked_tower_independent_cells_ENTIRE_cells_choices_cells state

noncomputable def markedTowerIndependentReturnGraphListing {C : Type u}
    (vertices : FiniteListing C) (root : C) : FiniteListing (SelfcoreTowerReturnGraph C root) := by
  let graphs := subtypeListing (strongRootedGraphListing (optionListing vertices) (some root))
    (fun graph => Strong (fun a b => graph.val (some a) (some b)) ∧ ∀ a,graph.val none (some a) ↔ a=root)
  let build := fun graph : {graph : StrongRootedGraph (Option C) (some root) //
    Strong (fun a b => graph.val (some a) (some b)) ∧ ∀ a,graph.val none (some a) ↔ a=root} =>
    (⟨graph.val,graph.property.1,graph.property.2⟩ : SelfcoreTowerReturnGraph C root)
  exact listingFromCover (graphs.elements.map build) (fun child => List.mem_map.mpr
    ⟨⟨child.graph,child.bodyStrong,child.returnRow⟩,graphs.complete _,by cases child; rfl⟩)

noncomputable def markedTowerIndependentVaryingCellsListing (state : MarkedStrongState.{u}) :
    FiniteListing (MarkedTowerIndependentVaryingCellChoices state) :=
  markedTowerIndependentOrderedChildSourceListing (markedLevelVertices state)
    (fun q => SelfcoreTowerCell (markedLevelLabel state) q)
    (fun q => {r // markedLevelRelation state q r})
    (fun q => ⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩)
    (fun q => subtypeListing state.vertices (fun a => markedLevelLabel state a=q))
    (markedTowerVaryingChildTargetListing state)
    (fun q => markedTowerIndependentReturnGraphListing
      (subtypeListing state.vertices (fun a => markedLevelLabel state a=q))
      ⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩)
    (fun _ _ _ => False) (fun _ _ _ => False.elim)

noncomputable def markedTowerOriginalVaryingIndependentCellsLabels (state : MarkedStrongState.{u})
    (a : state.carrier) (different : a≠state.header) :
    LabelIso (MarkedTowerVaryingGraph state) (MarkedTowerIndependentVaryingCellChoices state) where
  forward graph := markedTowerVaryingChoicesToIndependentCells state
    ((markedTowerVaryingPhysicalVertexReturnLabels state a different).forward graph)
  backward cells := (markedTowerVaryingPhysicalVertexReturnLabels state a different).backward
    (markedTowerIndependentCellsToVaryingChoices state cells)
  left_inverse graph := by
    rw [marked_tower_independent_cells_ENTIRE_choices_cells_choices]
    exact (markedTowerVaryingPhysicalVertexReturnLabels state a different).left_inverse graph
  right_inverse cells := by
    rw [(markedTowerVaryingPhysicalVertexReturnLabels state a different).right_inverse]
    exact marked_tower_independent_cells_ENTIRE_cells_choices_cells state cells

noncomputable def markedTowerIndependentCellMarkedState (state : MarkedStrongState.{u})
    (q : MarkedLevelVertex state)
    (child : SelfcoreTowerReturnGraph (SelfcoreTowerCell (markedLevelLabel state) q)
      ⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩) : MarkedStrongState.{u} where
  carrier := Option (SelfcoreTowerCell (markedLevelLabel state) q)
  vertices := optionListing (subtypeListing state.vertices (fun a => markedLevelLabel state a=q))
  relation := child.graph.val
  header := some ⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩
  marks := fun v => match v with
    | none => False
    | some a => state.marks a.val ∧ a≠⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩
  strong := child.graph.property.1
  headerValid := child.graph.property.2.2

def MarkedTowerIndependentCellsOriginalCoreSpec (state : MarkedStrongState.{u})
    (cells : MarkedTowerIndependentVaryingCellChoices state) : Prop :=
  LevelMarkedFlatSpec (markedLevelRelation state) (markedLevelLabel state state.header)
    (fun q => markedLevelSingletonMarks state q ∨ markedLevelChildSlots state q) none ∧
  (∀ q,q≠markedLevelLabel state state.header → MarkedLevelFatChild state q →
    MarkedLevelNativeTreeConditions (markedTowerIndependentCellMarkedState state q (cells q).fst)
      (some (markedLevelLabel (markedTowerIndependentCellMarkedState state q (cells q).fst) none))) ∧
  (∀ q,q≠markedLevelLabel state state.header →
    CoreSelfcoreShape (markedTowerIndependentCellMarkedState state q (cells q).fst)) ∧
  (∀ q,q≠markedLevelLabel state state.header → ¬ MarkedLevelRoots state q →
    ∀ a,markedLevelLabel state a=q → a=markedLevelEntry state q)

theorem marked_tower_independent_ENTIRE_native_core_acceptance (state : MarkedStrongState.{u})
    (cells : MarkedTowerIndependentVaryingCellChoices state) :
    MarkedTowerVaryingActualRecursiveCoreChoices state (markedTowerIndependentCellsToVaryingChoices state cells) ↔
      MarkedTowerIndependentCellsOriginalCoreSpec state cells := by
  change (( _ ∧ _) ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _)
  exact ⟨fun ⟨⟨flat,child⟩,core,clean⟩ => ⟨flat,child,core,clean⟩,
    fun ⟨flat,child,core,clean⟩ => ⟨⟨flat,child⟩,core,clean⟩⟩

theorem marked_tower_independent_ENTIRE_original_graph_core_iff (state : MarkedStrongState.{u})
    (cells : MarkedTowerIndependentVaryingCellChoices state) :
    ((markedTowerVaryingState state (markedTowerVaryingChoicesToGraph state
      (markedTowerIndependentCellsToVaryingChoices state cells))).AllMarksValid ∧
      CoreSelfcoreShape (markedTowerVaryingState state (markedTowerVaryingChoicesToGraph state
        (markedTowerIndependentCellsToVaryingChoices state cells)))) ↔
      MarkedTowerIndependentCellsOriginalCoreSpec state cells :=
  (marked_tower_varying_ENTIRE_original_joint_core_actual_recursive_choices state _).trans
    (marked_tower_independent_ENTIRE_native_core_acceptance state cells)

noncomputable def markedTowerOriginalCoreIndependentCellsLabels (state : MarkedStrongState.{u})
    (a : state.carrier) (different : a≠state.header) :
    LabelIso {graph : MarkedTowerVaryingGraph state //
      (markedTowerVaryingState state graph).AllMarksValid ∧ CoreSelfcoreShape (markedTowerVaryingState state graph)}
      {cells : MarkedTowerIndependentVaryingCellChoices state // MarkedTowerIndependentCellsOriginalCoreSpec state cells} where
  forward graph := ⟨(markedTowerOriginalVaryingIndependentCellsLabels state a different).forward graph.val,by
    apply (marked_tower_independent_ENTIRE_original_graph_core_iff state _).mp
    have inverse := (markedTowerOriginalVaryingIndependentCellsLabels state a different).left_inverse graph.val
    change markedTowerVaryingChoicesToGraph state (markedTowerIndependentCellsToVaryingChoices state
      ((markedTowerOriginalVaryingIndependentCellsLabels state a different).forward graph.val))=graph.val at inverse
    rw [inverse]
    exact graph.property⟩
  backward cells := ⟨(markedTowerOriginalVaryingIndependentCellsLabels state a different).backward cells.val,
    (marked_tower_independent_ENTIRE_original_graph_core_iff state cells.val).mpr cells.property⟩
  left_inverse graph := Subtype.ext ((markedTowerOriginalVaryingIndependentCellsLabels state a different).left_inverse graph.val)
  right_inverse cells := Subtype.ext ((markedTowerOriginalVaryingIndependentCellsLabels state a different).right_inverse cells.val)

def MarkedTowerIndependentLevelCoreBase (state : MarkedStrongState.{u}) : Prop :=
  LevelMarkedFlatSpec (markedLevelRelation state) (markedLevelLabel state state.header)
    (fun q => markedLevelSingletonMarks state q ∨ markedLevelChildSlots state q) none ∧
  (∀ q,q≠markedLevelLabel state state.header → ¬ MarkedLevelRoots state q →
    ∀ a,markedLevelLabel state a=q → a=markedLevelEntry state q)

def MarkedTowerIndependentReturnedChildAccepted (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state)
    (child : SelfcoreTowerReturnGraph (SelfcoreTowerCell (markedLevelLabel state) q)
      ⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩) : Prop :=
  (q≠markedLevelLabel state state.header → MarkedLevelFatChild state q →
    MarkedLevelNativeTreeConditions (markedTowerIndependentCellMarkedState state q child)
      (some (markedLevelLabel (markedTowerIndependentCellMarkedState state q child) none))) ∧
  (q≠markedLevelLabel state state.header → CoreSelfcoreShape (markedTowerIndependentCellMarkedState state q child))

abbrev MarkedTowerIndependentAcceptedCellChoices (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state) :=
  Σ child : {child : SelfcoreTowerReturnGraph (SelfcoreTowerCell (markedLevelLabel state) q)
      ⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩ //
      MarkedTowerIndependentReturnedChildAccepted state q child},
    markedTowerIndependentChildSources (R := {r // markedLevelRelation state q r}) child.val (fun _ => False)

noncomputable def markedTowerIndependentCoreCellsAcceptedLabels (state : MarkedStrongState.{u}) :
    LabelIso {cells : MarkedTowerIndependentVaryingCellChoices state // MarkedTowerIndependentCellsOriginalCoreSpec state cells}
      {cells : ∀ q, MarkedTowerIndependentAcceptedCellChoices state q // MarkedTowerIndependentLevelCoreBase state} where
  forward cells := ⟨fun q => ⟨⟨(cells.val q).fst,cells.property.2.1 q,cells.property.2.2.1 q⟩,(cells.val q).snd⟩,
    cells.property.1,cells.property.2.2.2⟩
  backward cells := ⟨fun q => ⟨(cells.val q).fst.val,(cells.val q).snd⟩,cells.property.1,
    (fun q => (cells.val q).fst.property.1),(fun q => (cells.val q).fst.property.2),cells.property.2⟩
  left_inverse cells := by apply Subtype.ext; funext q; cases cells.val q; rfl
  right_inverse cells := by apply Subtype.ext; funext q; cases cells.val q with | mk child sources => cases child; rfl

noncomputable def markedTowerIndependentAcceptedCellListing (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state) :
    FiniteListing (MarkedTowerIndependentAcceptedCellChoices state q) :=
  sigmaListing (subtypeListing (markedTowerIndependentReturnGraphListing
    (subtypeListing state.vertices (fun a => markedLevelLabel state a=q))
    ⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩)
    (MarkedTowerIndependentReturnedChildAccepted state q))
    (fun child => markedTowerIndependentChildSourcesListing
      (subtypeListing state.vertices (fun a => markedLevelLabel state a=q))
      (markedTowerVaryingChildTargetListing state q) child.val (fun _ => False) (fun _ => False.elim))

theorem marked_tower_independent_ENTIRE_accepted_child_scalar_sum (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state) :
    (finiteCardinality ⟨markedTowerIndependentAcceptedCellListing state q⟩ : Int) =
    ((subtypeListing (markedTowerIndependentReturnGraphListing
      (subtypeListing state.vertices (fun a => markedLevelLabel state a=q))
      ⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩)
      (MarkedTowerIndependentReturnedChildAccepted state q)).elements.map (fun child =>
      standaloneSelfcoreLift (markedTowerVaryingChildTargetListing state q).elements.length
        (subtypeListing (subtypeListing (subtypeListing state.vertices (fun a => markedLevelLabel state a=q))
          (fun a => child.val.graph.val (some a) none)) (fun _ => False)).elements.length
        (subtypeListing (subtypeListing (subtypeListing state.vertices (fun a => markedLevelLabel state a=q))
          (fun a => child.val.graph.val (some a) none)) (fun _ => ¬ False)).elements.length)).sum := by
  have count := cardinality_sigma
    (subtypeListing (markedTowerIndependentReturnGraphListing
      (subtypeListing state.vertices (fun a => markedLevelLabel state a=q))
      ⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩) (MarkedTowerIndependentReturnedChildAccepted state q))
    (fun child => ⟨markedTowerIndependentChildSourcesListing
      (subtypeListing state.vertices (fun a => markedLevelLabel state a=q))
      (markedTowerVaryingChildTargetListing state q) child.val (fun _ => False) (fun _ => False.elim)⟩)
    ⟨markedTowerIndependentAcceptedCellListing state q⟩
  rw [count, ← sum_map_nat_cast]
  apply congrArg List.sum
  apply List.map_congr_left
  intro child _
  exact marked_tower_independent_ENTIRE_child_source_scalar_count _ _ child.val (fun _ => False) (fun _ => False.elim)

noncomputable def markedTowerOriginalAcceptedVaryingGraphListing (state : MarkedStrongState.{u})
    (a : state.carrier) (different : a≠state.header) :
    FiniteListing {graph : MarkedTowerVaryingGraph state //
      (markedTowerVaryingState state graph).AllMarksValid ∧ CoreSelfcoreShape (markedTowerVaryingState state graph)} := by
  let cells := subtypeListing (markedTowerIndependentVaryingCellsListing state)
    (MarkedTowerIndependentCellsOriginalCoreSpec state)
  let labels := markedTowerOriginalCoreIndependentCellsLabels state a different
  exact listingFromCover (cells.elements.map labels.backward) (fun graph =>
    List.mem_map.mpr ⟨labels.forward graph,cells.complete _,labels.left_inverse graph⟩)

theorem marked_tower_original_ENTIRE_accepted_varying_graph_child_product
    (state : MarkedStrongState.{u}) (a : state.carrier) (different : a≠state.header) :
    finiteCardinality ⟨markedTowerOriginalAcceptedVaryingGraphListing state a different⟩ =
      if MarkedTowerIndependentLevelCoreBase state then
        ((markedLevelVertices state).elements.map (fun q => finiteCardinality ⟨markedTowerIndependentAcceptedCellListing state q⟩)).prod
      else 0 := by
  let all := generalPiListing (markedLevelVertices state) (markedTowerIndependentAcceptedCellListing state)
  let selected := subtypeListing all (fun _ => MarkedTowerIndependentLevelCoreBase state)
  let first := markedTowerOriginalCoreIndependentCellsLabels state a different
  let second := markedTowerIndependentCoreCellsAcceptedLabels state
  have moved := cardinality_bijection ⟨markedTowerOriginalAcceptedVaryingGraphListing state a different⟩ ⟨selected⟩
    (fun graph => second.forward (first.forward graph)) (fun cells => first.backward (second.backward cells))
    (by intro graph; rw [second.left_inverse,first.left_inverse])
    (by intro cells; rw [first.right_inverse,second.right_inverse])
  rw [moved,cardinality_from_listing ⟨selected⟩ selected,selection_size_listing]
  by_cases valid : MarkedTowerIndependentLevelCoreBase state
  · rw [ite_eq_left valid]
    have count : selectionSize all.elements (fun _ => MarkedTowerIndependentLevelCoreBase state)=all.elements.length := by
      simp [selectionSize,valid]
    rw [count,← cardinality_from_listing ⟨all⟩ all]
    exact cardinality_pi_general (markedLevelVertices state) (fun q => ⟨markedTowerIndependentAcceptedCellListing state q⟩) ⟨all⟩
  · simp [selectionSize,valid]

noncomputable def markedTowerIndependentAcceptedChildLiftSum (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state) : Int :=
  ((subtypeListing (markedTowerIndependentReturnGraphListing
    (subtypeListing state.vertices (fun a => markedLevelLabel state a=q))
    ⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩)
    (MarkedTowerIndependentReturnedChildAccepted state q)).elements.map (fun child =>
      standaloneSelfcoreLift (levelActualNonReturnDegree (markedLevelVertices state) (markedLevelRelation state) none q) 0
        (subtypeListing (subtypeListing state.vertices (fun a => markedLevelLabel state a=q))
          (fun a => child.val.graph.val (some a) none)).elements.length)).sum

theorem marked_tower_independent_ENTIRE_accepted_child_native_lift_sum (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state) :
    (finiteCardinality ⟨markedTowerIndependentAcceptedCellListing state q⟩ : Int) =
      markedTowerIndependentAcceptedChildLiftSum state q := by
  rw [marked_tower_independent_ENTIRE_accepted_child_scalar_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro child _
  have degree : (markedTowerVaryingChildTargetListing state q).elements.length=
      levelActualNonReturnDegree (markedLevelVertices state) (markedLevelRelation state) none q := by
    rw [markedTowerVaryingChildTargetListing,selection_size_listing]
    simp [levelActualNonReturnDegree]
  have free : (subtypeListing (subtypeListing (subtypeListing state.vertices (fun a => markedLevelLabel state a=q))
      (fun a => child.val.graph.val (some a) none)) (fun _ => False)).elements.length=0 := by
    rw [selection_size_listing]; simp [selectionSize]
  have mandatory : (subtypeListing (subtypeListing (subtypeListing state.vertices (fun a => markedLevelLabel state a=q))
      (fun a => child.val.graph.val (some a) none)) (fun _ => ¬ False)).elements.length=
      (subtypeListing (subtypeListing state.vertices (fun a => markedLevelLabel state a=q))
      (fun a => child.val.graph.val (some a) none)).elements.length := by
    rw [selection_size_listing]; simp [selectionSize]
  rw [degree,free,mandatory]

theorem marked_tower_original_ENTIRE_accepted_varying_graph_native_lift_product
    (state : MarkedStrongState.{u}) (a : state.carrier) (different : a≠state.header) :
    (finiteCardinality ⟨markedTowerOriginalAcceptedVaryingGraphListing state a different⟩ : Int) =
      if MarkedTowerIndependentLevelCoreBase state then
        ((markedLevelVertices state).elements.map (markedTowerIndependentAcceptedChildLiftSum state)).prod else 0 := by
  rw [marked_tower_original_ENTIRE_accepted_varying_graph_child_product state a different]
  by_cases valid : MarkedTowerIndependentLevelCoreBase state
  · rw [ite_eq_left valid,ite_eq_left valid,← product_map_nat_cast]
    apply congrArg List.prod
    apply List.map_congr_left
    intro q _
    exact marked_tower_independent_ENTIRE_accepted_child_native_lift_sum state q
  · simp [valid]

end OriginalWholeIndependentVaryingChildJoin

section OriginalWholeIndependentAboveColumnJoin
universe u

abbrev MarkedTowerIndependentAboveCellChoices (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state)) :=
  ∀ q : MarkedLevelVertex state, Σ child : {child : SelfcoreTowerReturnGraph
    (SelfcoreTowerCell (markedLevelLabel state) q) ⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩ //
    ∀ a, MarkedTowerAboveExit state loopless ret a.val → child.graph.val (some a) none},
    markedTowerIndependentChildSources (R := MarkedTowerTargetSlot state q ret) child.val
      (fun a => MarkedTowerAboveExit state loopless ret a.val)

def MarkedTowerVaryingFixedAboveChoices (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state)) :=
  {choices : MarkedTowerVaryingReturnChoices state // ∀ a r,ret=some r →
    (selfcoreTowerReturnOutgoing choices.val a r ↔ (markedTowerLevelData state loopless).outgoing a r)}

noncomputable def markedTowerFixedAboveChoicesToCells (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (choices : MarkedTowerVaryingFixedAboveChoices state loopless ret) :
    MarkedTowerIndependentAboveCellChoices state loopless ret := by
  intro q
  refine ⟨⟨choices.val.val.returns q,?_⟩,⟨fun a r => selfcoreTowerReturnOutgoing choices.val.val a.val r.val,?_,?_⟩⟩
  · intro a above
    obtain ⟨r,returned,edge⟩ := above
    exact (choices.val.property q a).mp ⟨r,(choices.property a.val r returned).mpr edge⟩
  · intro r
    let arc : SelfcoreTowerArc (markedLevelRelation state) := ⟨(q,r.val),r.property.1⟩
    obtain ⟨a,hit⟩ := (choices.val.val.sources arc).property
    exact ⟨a,arc,a.property,rfl,hit⟩
  · intro a
    constructor
    · rintro (above | ⟨r,edge⟩)
      · obtain ⟨r,returned,edge⟩ := above
        exact (choices.val.property q a).mp ⟨r,(choices.property a.val r returned).mpr edge⟩
      · exact (choices.val.property q a).mp ⟨r.val,edge⟩
    · intro shot
      obtain ⟨r,edge⟩ := (choices.val.property q a).mpr shot
      by_cases returned : ret=some r
      · exact Or.inl ⟨r,returned,(choices.property a.val r returned).mp edge⟩
      · obtain ⟨arc,member,target,hit⟩ := edge
        have source : arc.val.1=q := member.symm.trans a.property
        have outer : markedLevelRelation state q r := by rw [← source,← target]; exact arc.property
        exact Or.inr ⟨⟨r,outer,returned⟩,arc,member,target,hit⟩

noncomputable def markedTowerAboveCellsRawChoices (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (cells : MarkedTowerIndependentAboveCellChoices state loopless ret) :
    SelfcoreTowerReturnChoices (markedLevelRelation state) (markedLevelLabel state) (markedLevelEntry state)
      (fun q => (marked_level_entry_spec state q).1) where
  returns q := (cells q).fst.val
  sources arc := ⟨fun a => (ret=some arc.val.2 ∧ MarkedTowerAboveExit state loopless ret a.val) ∨
    ∃ remaining : ret≠some arc.val.2, (cells arc.val.1).snd.val a ⟨arc.val.2,arc.property,remaining⟩,by
      by_cases returned : ret=some arc.val.2
      · obtain ⟨a,member,edge⟩ := (markedTowerLevelData state loopless).outgoing_covered arc.val.1 arc.val.2 arc.property
        exact ⟨⟨a,member⟩,Or.inl ⟨returned,arc.val.2,returned,edge⟩⟩
      · obtain ⟨a,edge⟩ := (cells arc.val.1).snd.property.1 ⟨arc.val.2,arc.property,returned⟩
        exact ⟨a,Or.inr ⟨returned,edge⟩⟩⟩

theorem marked_tower_above_cells_ENTIRE_literal_outgoing (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (cells : MarkedTowerIndependentAboveCellChoices state loopless ret)
    (q : MarkedLevelVertex state) (a : SelfcoreTowerCell (markedLevelLabel state) q) (r : MarkedLevelVertex state) :
    selfcoreTowerReturnOutgoing (markedTowerAboveCellsRawChoices state loopless ret cells) a.val r ↔
      (ret=some r ∧ MarkedTowerAboveExit state loopless ret a.val) ∨
        ∃ target : MarkedTowerTargetSlot state q ret,target.val=r ∧ (cells q).snd.val a target := by
  constructor
  · rintro ⟨arc,member,target,hit⟩
    have source : arc.val.1=q := member.symm.trans a.property
    cases arc with
    | mk pair edge =>
      cases pair with
      | mk first second =>
        change first=q at source
        change second=r at target
        subst first
        subst second
        rcases hit with returned | ⟨remaining,shot⟩
        · exact Or.inl returned
        · exact Or.inr ⟨⟨r,edge,remaining⟩,rfl,shot⟩
  · rintro (⟨returned,above⟩ | ⟨target,same,shot⟩)
    · obtain ⟨other,same,edge⟩ := above
      have equal : other=r := Option.some.inj (same.symm.trans returned)
      subst other
      have outer := (markedTowerLevelData state loopless).outgoing_supported a.val r edge
      rw [a.property] at outer
      exact ⟨⟨(q,r),outer⟩,a.property,rfl,Or.inl ⟨returned,r,returned,edge⟩⟩
    · subst r
      exact ⟨⟨(q,target.val),target.property.1⟩,a.property,rfl,Or.inr ⟨target.property.2,shot⟩⟩

noncomputable def markedTowerAboveCellsToVaryingChoices (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (cells : MarkedTowerIndependentAboveCellChoices state loopless ret) : MarkedTowerVaryingReturnChoices state := by
  refine ⟨markedTowerAboveCellsRawChoices state loopless ret cells,?_⟩
  intro q a
  apply Iff.trans ?_ ((cells q).snd.property.2 a)
  constructor
  · rintro ⟨r,edge⟩
    rcases (marked_tower_above_cells_ENTIRE_literal_outgoing state loopless ret cells q a r).mp edge with
      returned | ⟨target,_,shot⟩
    · exact Or.inl returned.2
    · exact Or.inr ⟨target,shot⟩
  · rintro (⟨r,returned,edge⟩ | ⟨target,shot⟩)
    · exact ⟨r,(marked_tower_above_cells_ENTIRE_literal_outgoing state loopless ret cells q a r).mpr
        (Or.inl ⟨returned,r,returned,edge⟩)⟩
    · exact ⟨target.val,(marked_tower_above_cells_ENTIRE_literal_outgoing state loopless ret cells q a target.val).mpr
        (Or.inr ⟨target,rfl,shot⟩)⟩

noncomputable def markedTowerAboveCellsToFixedChoices (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (cells : MarkedTowerIndependentAboveCellChoices state loopless ret) :
    MarkedTowerVaryingFixedAboveChoices state loopless ret := by
  refine ⟨markedTowerAboveCellsToVaryingChoices state loopless ret cells,?_⟩
  intro a r returned
  have law := marked_tower_above_cells_ENTIRE_literal_outgoing state loopless ret cells (markedLevelLabel state a) ⟨a,rfl⟩ r
  change selfcoreTowerReturnOutgoing (markedTowerAboveCellsRawChoices state loopless ret cells) a r ↔ _
  rw [law]
  constructor
  · rintro (⟨_,other,same,edge⟩ | ⟨target,equal,_⟩)
    · have target : other=r := Option.some.inj (same.symm.trans returned)
      exact target ▸ edge
    · exact False.elim (target.property.2 (equal ▸ returned))
  · intro edge; exact Or.inl ⟨returned,r,returned,edge⟩

theorem marked_tower_above_cells_ENTIRE_nonreturn_coordinates (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (cells : MarkedTowerIndependentAboveCellChoices state loopless ret)
    (q : MarkedLevelVertex state) (a : SelfcoreTowerCell (markedLevelLabel state) q) (r : MarkedTowerTargetSlot state q ret) :
    selfcoreTowerReturnOutgoing (markedTowerAboveCellsRawChoices state loopless ret cells) a.val r.val ↔ (cells q).snd.val a r := by
  rw [marked_tower_above_cells_ENTIRE_literal_outgoing]
  constructor
  · rintro (returned | ⟨target,same,edge⟩)
    · exact False.elim (r.property.2 returned.1)
    · have equal : target=r := Subtype.ext same
      exact equal ▸ edge
  · intro edge; exact Or.inr ⟨r,rfl,edge⟩

theorem marked_tower_above_cells_ENTIRE_cells_choices_cells (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (cells : MarkedTowerIndependentAboveCellChoices state loopless ret) :
    markedTowerFixedAboveChoicesToCells state loopless ret (markedTowerAboveCellsToFixedChoices state loopless ret cells)=cells := by
  funext q
  apply Sigma.ext (show (markedTowerFixedAboveChoicesToCells state loopless ret
    (markedTowerAboveCellsToFixedChoices state loopless ret cells) q).fst=(cells q).fst from rfl)
  apply heq_of_eq
  apply Subtype.ext
  funext a r
  exact propext (marked_tower_above_cells_ENTIRE_nonreturn_coordinates state loopless ret cells q a r)

theorem marked_tower_literal_ENTIRE_arc_source_outgoing (state : MarkedStrongState.{u})
    (choices : SelfcoreTowerReturnChoices (markedLevelRelation state) (markedLevelLabel state) (markedLevelEntry state)
      (fun q => (marked_level_entry_spec state q).1))
    (arc : SelfcoreTowerArc (markedLevelRelation state)) (a : SelfcoreTowerCell (markedLevelLabel state) arc.val.1) :
    selfcoreTowerReturnOutgoing choices a.val arc.val.2 ↔ (choices.sources arc).val a := by
  constructor
  · rintro ⟨other,member,target,hit⟩
    have first : other.val.1=arc.val.1 := member.symm.trans a.property
    have same : other=arc := Subtype.ext (Prod.ext first target)
    subst other
    exact hit
  · intro hit; exact ⟨arc,a.property,rfl,hit⟩

theorem marked_tower_above_cells_ENTIRE_choices_cells_choices (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (choices : MarkedTowerVaryingFixedAboveChoices state loopless ret) :
    markedTowerAboveCellsToFixedChoices state loopless ret (markedTowerFixedAboveChoicesToCells state loopless ret choices)=choices := by
  apply Subtype.ext
  apply Subtype.ext
  cases choices with
  | mk choices fixed =>
    cases choices with
    | mk choices cover =>
      cases choices with
      | mk returns sources =>
        change SelfcoreTowerReturnChoices.mk returns _=SelfcoreTowerReturnChoices.mk returns sources
        congr 1
        funext arc
        apply Subtype.ext
        funext a
        apply propext
        change ((ret=some arc.val.2 ∧ MarkedTowerAboveExit state loopless ret a.val) ∨
          ∃ remaining : ret≠some arc.val.2,
            selfcoreTowerReturnOutgoing ⟨returns,sources⟩ a.val arc.val.2) ↔ (sources arc).val a
        constructor
        · rintro (⟨returned,other,same,edge⟩ | ⟨_,edge⟩)
          · have equal : other=arc.val.2 := Option.some.inj (same.symm.trans returned)
            subst other
            exact (marked_tower_literal_ENTIRE_arc_source_outgoing state ⟨returns,sources⟩ arc a).mp
              ((fixed a.val arc.val.2 returned).mpr edge)
          · exact (marked_tower_literal_ENTIRE_arc_source_outgoing state ⟨returns,sources⟩ arc a).mp edge
        · intro hit
          have outgoing := (marked_tower_literal_ENTIRE_arc_source_outgoing state ⟨returns,sources⟩ arc a).mpr hit
          by_cases returned : ret=some arc.val.2
          · exact Or.inl ⟨returned,arc.val.2,returned,(fixed a.val arc.val.2 returned).mp outgoing⟩
          · exact Or.inr ⟨returned,outgoing⟩

noncomputable def markedTowerVaryingAboveIndependentCellsLabels (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state)) :
    LabelIso (MarkedTowerVaryingFixedAboveChoices state loopless ret)
      (MarkedTowerIndependentAboveCellChoices state loopless ret) where
  forward := markedTowerFixedAboveChoicesToCells state loopless ret
  backward := markedTowerAboveCellsToFixedChoices state loopless ret
  left_inverse := marked_tower_above_cells_ENTIRE_choices_cells_choices state loopless ret
  right_inverse := marked_tower_above_cells_ENTIRE_cells_choices_cells state loopless ret

def MarkedTowerVaryingFixedAboveGraphs (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state)) :=
  {graph : MarkedTowerVaryingGraph state // ∀ a r,ret=some r →
    ((graph.val a (markedLevelEntry state r) ∧ markedLevelLabel state a≠r) ↔
      (markedTowerLevelData state loopless).outgoing a r)}

theorem marked_tower_varying_ENTIRE_physical_source_column (state : MarkedStrongState.{u})
    (choices : MarkedTowerVaryingReturnChoices state) (a : state.carrier) (r : MarkedLevelVertex state) :
    ((markedTowerVaryingChoicesToGraph state choices).val a (markedLevelEntry state r) ∧
      markedLevelLabel state a≠r) ↔ selfcoreTowerReturnOutgoing choices.val a r :=
  single_entry_inflation_outgoing_iff (selfcoreTowerReturnChoicesToInflationData state.vertices _ choices.val)
    (fun q => (marked_level_entry_spec state q).1) (marked_level_relation_loopless state) a r

noncomputable def markedTowerOriginalAboveChoicesLabels (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (a : state.carrier) (different : a≠state.header) :
    LabelIso (MarkedTowerVaryingFixedAboveGraphs state loopless ret)
      (MarkedTowerVaryingFixedAboveChoices state loopless ret) where
  forward graph := ⟨(markedTowerVaryingPhysicalVertexReturnLabels state a different).forward graph.val,by
    intro b r returned
    have column := marked_tower_varying_ENTIRE_physical_source_column state
      ((markedTowerVaryingPhysicalVertexReturnLabels state a different).forward graph.val) b r
    change ((markedTowerVaryingPhysicalVertexReturnLabels state a different).backward
      ((markedTowerVaryingPhysicalVertexReturnLabels state a different).forward graph.val)).val b
        (markedLevelEntry state r) ∧ markedLevelLabel state b≠r ↔ _ at column
    rw [(markedTowerVaryingPhysicalVertexReturnLabels state a different).left_inverse] at column
    exact column.symm.trans (graph.property b r returned)⟩
  backward choices := ⟨markedTowerVaryingChoicesToGraph state choices.val,by
    intro b r returned
    exact (marked_tower_varying_ENTIRE_physical_source_column state choices.val b r).trans
      (choices.property b r returned)⟩
  left_inverse graph := Subtype.ext ((markedTowerVaryingPhysicalVertexReturnLabels state a different).left_inverse graph.val)
  right_inverse choices := Subtype.ext ((markedTowerVaryingPhysicalVertexReturnLabels state a different).right_inverse choices.val)

noncomputable def markedTowerOriginalAboveIndependentCellsLabels (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (a : state.carrier) (different : a≠state.header) :
    LabelIso (MarkedTowerVaryingFixedAboveGraphs state loopless ret)
      (MarkedTowerIndependentAboveCellChoices state loopless ret) where
  forward graph := (markedTowerVaryingAboveIndependentCellsLabels state loopless ret).forward
    ((markedTowerOriginalAboveChoicesLabels state loopless ret a different).forward graph)
  backward cells := (markedTowerOriginalAboveChoicesLabels state loopless ret a different).backward
    ((markedTowerVaryingAboveIndependentCellsLabels state loopless ret).backward cells)
  left_inverse graph := by
    rw [(markedTowerVaryingAboveIndependentCellsLabels state loopless ret).left_inverse]
    exact (markedTowerOriginalAboveChoicesLabels state loopless ret a different).left_inverse graph
  right_inverse cells := by
    rw [(markedTowerOriginalAboveChoicesLabels state loopless ret a different).right_inverse]
    exact (markedTowerVaryingAboveIndependentCellsLabels state loopless ret).right_inverse cells

theorem marked_tower_above_independent_ENTIRE_returned_child_free_population
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (q : MarkedLevelVertex state)
    (child : SelfcoreTowerReturnGraph (SelfcoreTowerCell (markedLevelLabel state) q)
      ⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩)
    (supported : ∀ a,MarkedTowerAboveExit state loopless ret a.val → child.graph.val (some a) none) :
    (subtypeListing (subtypeListing (subtypeListing state.vertices (fun a => markedLevelLabel state a=q))
      (fun a => child.graph.val (some a) none)) (fun a => MarkedTowerAboveExit state loopless ret a.val.val)).elements.length =
      markedTowerPhysicalFreeExitCount state loopless q ret := by
  rw [selection_size_listing]
  exact contained_selection_size (subtypeListing state.vertices (fun a => markedLevelLabel state a=q)) supported

noncomputable def markedTowerAboveIndependentCellSourcesListing
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (q : MarkedLevelVertex state)
    (child : SelfcoreTowerReturnGraph (SelfcoreTowerCell (markedLevelLabel state) q)
      ⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩)
    (supported : ∀ a,MarkedTowerAboveExit state loopless ret a.val → child.graph.val (some a) none) :=
  markedTowerIndependentChildSourcesListing
    (subtypeListing state.vertices (fun a => markedLevelLabel state a=q))
    (markedTowerTargetSlots state q ret) child (fun a => MarkedTowerAboveExit state loopless ret a.val) supported

theorem marked_tower_above_independent_ENTIRE_child_native_lift_count
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (q : MarkedLevelVertex state)
    (child : SelfcoreTowerReturnGraph (SelfcoreTowerCell (markedLevelLabel state) q)
      ⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩)
    (supported : ∀ a,MarkedTowerAboveExit state loopless ret a.val → child.graph.val (some a) none) :
    (finiteCardinality ⟨markedTowerAboveIndependentCellSourcesListing state loopless ret q child supported⟩ : Int) =
      standaloneSelfcoreLift (levelActualNonReturnDegree (markedLevelVertices state) (markedLevelRelation state) ret q)
        (markedTowerPhysicalFreeExitCount state loopless q ret)
        (subtypeListing (subtypeListing (subtypeListing state.vertices (fun a => markedLevelLabel state a=q))
          (fun a => child.graph.val (some a) none)) (fun a => ¬ MarkedTowerAboveExit state loopless ret a.val.val)).elements.length := by
  have count := marked_tower_independent_ENTIRE_child_source_scalar_count
    (subtypeListing state.vertices (fun a => markedLevelLabel state a=q)) (markedTowerTargetSlots state q ret)
    child (fun a => MarkedTowerAboveExit state loopless ret a.val) supported
  rw [marked_tower_target_slot_count,
    marked_tower_above_independent_ENTIRE_returned_child_free_population state loopless ret q child supported] at count
  exact count

def MarkedTowerIndependentAboveCoreSpec (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (cells : MarkedTowerIndependentAboveCellChoices state loopless ret) : Prop :=
  MarkedTowerIndependentLevelCoreBase state ∧
    ∀ q,MarkedTowerIndependentReturnedChildAccepted state q (cells q).fst.val

theorem marked_tower_above_independent_ENTIRE_original_graph_core_iff
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (ret : Option (MarkedLevelVertex state))
    (cells : MarkedTowerIndependentAboveCellChoices state loopless ret) :
    ((markedTowerVaryingState state (markedTowerVaryingChoicesToGraph state
      (markedTowerAboveCellsToVaryingChoices state loopless ret cells))).AllMarksValid ∧
      CoreSelfcoreShape (markedTowerVaryingState state (markedTowerVaryingChoicesToGraph state
        (markedTowerAboveCellsToVaryingChoices state loopless ret cells)))) ↔
      MarkedTowerIndependentAboveCoreSpec state loopless ret cells := by
  apply (marked_tower_varying_ENTIRE_original_joint_core_actual_recursive_choices state _).trans
  change (((_ ∧ _) ∧ _ ∧ _) ↔ ((_ ∧ _) ∧ ∀ q,_ ∧ _))
  constructor
  · rintro ⟨⟨flat,native⟩,core,clean⟩
    exact ⟨⟨flat,clean⟩,fun q => ⟨native q,core q⟩⟩
  · rintro ⟨⟨flat,clean⟩,child⟩
    exact ⟨⟨flat,fun q => (child q).1⟩,(fun q => (child q).2),clean⟩

noncomputable def markedTowerOriginalAboveCoreIndependentCellsLabels
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (ret : Option (MarkedLevelVertex state)) (a : state.carrier) (different : a≠state.header) :
    LabelIso {graph : MarkedTowerVaryingFixedAboveGraphs state loopless ret //
      (markedTowerVaryingState state graph.val).AllMarksValid ∧ CoreSelfcoreShape (markedTowerVaryingState state graph.val)}
      {cells : MarkedTowerIndependentAboveCellChoices state loopless ret //
        MarkedTowerIndependentAboveCoreSpec state loopless ret cells} where
  forward graph := ⟨(markedTowerOriginalAboveIndependentCellsLabels state loopless ret a different).forward graph.val,by
    apply (marked_tower_above_independent_ENTIRE_original_graph_core_iff state loopless ret _).mp
    have inverse := congrArg (fun g : MarkedTowerVaryingFixedAboveGraphs state loopless ret => g.val)
      ((markedTowerOriginalAboveIndependentCellsLabels state loopless ret a different).left_inverse graph.val)
    change markedTowerVaryingChoicesToGraph state (markedTowerAboveCellsToVaryingChoices state loopless ret
      ((markedTowerOriginalAboveIndependentCellsLabels state loopless ret a different).forward graph.val))=graph.val.val at inverse
    rw [inverse]
    exact graph.property⟩
  backward cells := ⟨(markedTowerOriginalAboveIndependentCellsLabels state loopless ret a different).backward cells.val,
    (marked_tower_above_independent_ENTIRE_original_graph_core_iff state loopless ret cells.val).mpr cells.property⟩
  left_inverse graph := Subtype.ext ((markedTowerOriginalAboveIndependentCellsLabels state loopless ret a different).left_inverse graph.val)
  right_inverse cells := Subtype.ext ((markedTowerOriginalAboveIndependentCellsLabels state loopless ret a different).right_inverse cells.val)

section IndependentAboveAncestorHistogram
variable (state : MarkedStrongState.{u}) (d : Nat)
variable (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d)
variable (loopless : Loopless (OriginalTowerReturnNode.returnState state
  (markedTowerOriginalAncestorNode state d ancestor positive)).relation)

include loopless in
 theorem marked_tower_above_independent_ENTIRE_ancestor_returned_child_free_histogram
    (child : SelfcoreTowerReturnGraph
      (SelfcoreTowerCell (markedLevelLabel (OriginalTowerReturnNode.returnState state
        (markedTowerOriginalAncestorNode state d ancestor positive))) (markedTowerAncestorCanonicalChild state d ancestor positive))
      ⟨markedLevelEntry (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive))
        (markedTowerAncestorCanonicalChild state d ancestor positive),(marked_level_entry_spec _ _).1⟩)
    (supported : ∀ a,MarkedTowerAboveExit (OriginalTowerReturnNode.returnState state
      (markedTowerOriginalAncestorNode state d ancestor positive)) loopless
      (some (markedLevelLabel (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) none)) a.val →
      child.graph.val (some a) none) :
    let parent := OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)
    let q := markedTowerAncestorCanonicalChild state d ancestor positive
    let ret := some (markedLevelLabel parent none)
    (subtypeListing (subtypeListing (subtypeListing parent.vertices (fun a => markedLevelLabel parent a=q))
      (fun a => child.graph.val (some a) none)) (fun a => MarkedTowerAboveExit parent loopless ret a.val.val)).elements.length =
      ((finListing d).elements.map (fun i => towerAncestorHistogram state d ancestor i.castSucc)).sum := by
  dsimp only
  rw [marked_tower_above_independent_ENTIRE_returned_child_free_population _ loopless _ _ child supported]
  exact marked_tower_ancestor_ENTIRE_free_exit_histogram state d ancestor positive loopless

end IndependentAboveAncestorHistogram

end OriginalWholeIndependentAboveColumnJoin

section OriginalWholeAcceptedAboveColumnCensus
universe u

def MarkedTowerAboveAcceptedReturnedChild (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (q : MarkedLevelVertex state)
    (child : SelfcoreTowerReturnGraph (SelfcoreTowerCell (markedLevelLabel state) q)
      ⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩) : Prop :=
  (∀ a,MarkedTowerAboveExit state loopless ret a.val → child.graph.val (some a) none) ∧
    MarkedTowerIndependentReturnedChildAccepted state q child

abbrev MarkedTowerAboveAcceptedCellChoices (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (q : MarkedLevelVertex state) :=
  Σ child : {child : SelfcoreTowerReturnGraph (SelfcoreTowerCell (markedLevelLabel state) q)
      ⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩ //
        MarkedTowerAboveAcceptedReturnedChild state loopless ret q child},
    markedTowerIndependentChildSources (R := MarkedTowerTargetSlot state q ret) child.val
      (fun a => MarkedTowerAboveExit state loopless ret a.val)

noncomputable def markedTowerAboveAcceptedChildrenListing (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state)) (q : MarkedLevelVertex state) :=
  subtypeListing (markedTowerIndependentReturnGraphListing
    (subtypeListing state.vertices (fun a => markedLevelLabel state a=q))
    ⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩)
    (MarkedTowerAboveAcceptedReturnedChild state loopless ret q)

noncomputable def markedTowerAboveAcceptedCellListing (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state)) (q : MarkedLevelVertex state) :
    FiniteListing (MarkedTowerAboveAcceptedCellChoices state loopless ret q) :=
  sigmaListing (markedTowerAboveAcceptedChildrenListing state loopless ret q)
    (fun child => markedTowerAboveIndependentCellSourcesListing state loopless ret q child.val child.property.1)

noncomputable def markedTowerAboveCoreCellsAcceptedLabels (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state)) :
    LabelIso {cells : MarkedTowerIndependentAboveCellChoices state loopless ret //
      MarkedTowerIndependentAboveCoreSpec state loopless ret cells}
      {cells : ∀ q,MarkedTowerAboveAcceptedCellChoices state loopless ret q //
        MarkedTowerIndependentLevelCoreBase state} where
  forward cells := ⟨fun q => ⟨⟨(cells.val q).fst.val,(cells.val q).fst.property,cells.property.2 q⟩,(cells.val q).snd⟩,
    cells.property.1⟩
  backward cells := ⟨fun q => ⟨⟨(cells.val q).fst.val,(cells.val q).fst.property.1⟩,(cells.val q).snd⟩,
    cells.property,(fun q => (cells.val q).fst.property.2)⟩
  left_inverse cells := by apply Subtype.ext; funext q; cases cells.val q with | mk child sources => cases child; rfl
  right_inverse cells := by apply Subtype.ext; funext q; cases cells.val q with | mk child sources => cases child; rfl

noncomputable def markedTowerAboveAcceptedChildLiftSum (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state)) (q : MarkedLevelVertex state) : Int :=
  ((markedTowerAboveAcceptedChildrenListing state loopless ret q).elements.map (fun child =>
    standaloneSelfcoreLift (levelActualNonReturnDegree (markedLevelVertices state) (markedLevelRelation state) ret q)
      (markedTowerPhysicalFreeExitCount state loopless q ret)
      (subtypeListing (subtypeListing (subtypeListing state.vertices (fun a => markedLevelLabel state a=q))
        (fun a => child.val.graph.val (some a) none))
        (fun a => ¬ MarkedTowerAboveExit state loopless ret a.val.val)).elements.length)).sum

theorem marked_tower_above_ENTIRE_accepted_child_native_lift_sum
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (ret : Option (MarkedLevelVertex state)) (q : MarkedLevelVertex state) :
    (finiteCardinality ⟨markedTowerAboveAcceptedCellListing state loopless ret q⟩ : Int) =
      markedTowerAboveAcceptedChildLiftSum state loopless ret q := by
  have count := cardinality_sigma (markedTowerAboveAcceptedChildrenListing state loopless ret q)
    (fun child => ⟨markedTowerAboveIndependentCellSourcesListing state loopless ret q child.val child.property.1⟩)
    ⟨markedTowerAboveAcceptedCellListing state loopless ret q⟩
  rw [count, ← sum_map_nat_cast]
  apply congrArg List.sum
  apply List.map_congr_left
  intro child _
  exact marked_tower_above_independent_ENTIRE_child_native_lift_count state loopless ret q child.val child.property.1

noncomputable def markedTowerOriginalAboveAcceptedGraphListing (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (a : state.carrier) (different : a≠state.header) :
    FiniteListing {graph : MarkedTowerVaryingFixedAboveGraphs state loopless ret //
      (markedTowerVaryingState state graph.val).AllMarksValid ∧ CoreSelfcoreShape (markedTowerVaryingState state graph.val)} := by
  let all := generalPiListing (markedLevelVertices state) (markedTowerAboveAcceptedCellListing state loopless ret)
  let selected := subtypeListing all (fun _ => MarkedTowerIndependentLevelCoreBase state)
  let first := markedTowerOriginalAboveCoreIndependentCellsLabels state loopless ret a different
  let second := markedTowerAboveCoreCellsAcceptedLabels state loopless ret
  exact listingFromCover (selected.elements.map (fun cells => first.backward (second.backward cells)))
    (fun graph => List.mem_map.mpr ⟨second.forward (first.forward graph),selected.complete _,by
      rw [second.left_inverse,first.left_inverse]⟩)

theorem marked_tower_original_ENTIRE_accepted_ancestor_column_graph_child_product
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (ret : Option (MarkedLevelVertex state)) (a : state.carrier) (different : a≠state.header) :
    finiteCardinality ⟨markedTowerOriginalAboveAcceptedGraphListing state loopless ret a different⟩ =
      if MarkedTowerIndependentLevelCoreBase state then
        ((markedLevelVertices state).elements.map (fun q => finiteCardinality
          ⟨markedTowerAboveAcceptedCellListing state loopless ret q⟩)).prod else 0 := by
  let all := generalPiListing (markedLevelVertices state) (markedTowerAboveAcceptedCellListing state loopless ret)
  let selected := subtypeListing all (fun _ => MarkedTowerIndependentLevelCoreBase state)
  let first := markedTowerOriginalAboveCoreIndependentCellsLabels state loopless ret a different
  let second := markedTowerAboveCoreCellsAcceptedLabels state loopless ret
  have moved := cardinality_bijection ⟨markedTowerOriginalAboveAcceptedGraphListing state loopless ret a different⟩ ⟨selected⟩
    (fun graph => second.forward (first.forward graph)) (fun cells => first.backward (second.backward cells))
    (by intro graph; rw [second.left_inverse,first.left_inverse])
    (by intro cells; rw [first.right_inverse,second.right_inverse])
  rw [moved,cardinality_from_listing ⟨selected⟩ selected,selection_size_listing]
  by_cases valid : MarkedTowerIndependentLevelCoreBase state
  · rw [ite_eq_left valid]
    have count : selectionSize all.elements (fun _ => MarkedTowerIndependentLevelCoreBase state)=all.elements.length := by
      simp [selectionSize,valid]
    rw [count,← cardinality_from_listing ⟨all⟩ all]
    exact cardinality_pi_general (markedLevelVertices state)
      (fun q => ⟨markedTowerAboveAcceptedCellListing state loopless ret q⟩) ⟨all⟩
  · simp [selectionSize,valid]

theorem marked_tower_original_ENTIRE_accepted_ancestor_column_graph_native_lift_product
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (ret : Option (MarkedLevelVertex state)) (a : state.carrier) (different : a≠state.header) :
    (finiteCardinality ⟨markedTowerOriginalAboveAcceptedGraphListing state loopless ret a different⟩ : Int) =
      if MarkedTowerIndependentLevelCoreBase state then
        ((markedLevelVertices state).elements.map (markedTowerAboveAcceptedChildLiftSum state loopless ret)).prod else 0 := by
  rw [marked_tower_original_ENTIRE_accepted_ancestor_column_graph_child_product state loopless ret a different]
  by_cases valid : MarkedTowerIndependentLevelCoreBase state
  · rw [ite_eq_left valid,ite_eq_left valid,← product_map_nat_cast]
    apply congrArg List.prod
    apply List.map_congr_left
    intro q _
    exact marked_tower_above_ENTIRE_accepted_child_native_lift_sum state loopless ret q
  · simp [valid]

section OriginalAncestorAcceptedCensus
variable (state : MarkedStrongState.{u}) (d : Nat)
variable (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d)
variable (loopless : Loopless (OriginalTowerReturnNode.returnState state
  (markedTowerOriginalAncestorNode state d ancestor positive)).relation)

include loopless in
theorem marked_tower_above_ENTIRE_accepted_ancestor_child_histogram_lift_sum :
    let parent := OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)
    let q := markedTowerAncestorCanonicalChild state d ancestor positive
    let ret := some (markedLevelLabel parent none)
    (finiteCardinality ⟨markedTowerAboveAcceptedCellListing parent loopless ret q⟩ : Int) =
      ((markedTowerAboveAcceptedChildrenListing parent loopless ret q).elements.map (fun child =>
        standaloneSelfcoreLift (levelActualNonReturnDegree (markedLevelVertices parent) (markedLevelRelation parent) ret q)
          ((finListing d).elements.map (fun i => towerAncestorHistogram state d ancestor i.castSucc)).sum
          (subtypeListing (subtypeListing (subtypeListing parent.vertices (fun a => markedLevelLabel parent a=q))
            (fun a => child.val.graph.val (some a) none))
            (fun a => ¬ MarkedTowerAboveExit parent loopless ret a.val.val)).elements.length)).sum := by
  dsimp only
  rw [marked_tower_above_ENTIRE_accepted_child_native_lift_sum]
  unfold markedTowerAboveAcceptedChildLiftSum
  rw [marked_tower_ancestor_ENTIRE_free_exit_histogram state d ancestor positive loopless]

include loopless in
theorem marked_tower_original_ENTIRE_accepted_ancestor_graph_native_lift_census :
    let parent := OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)
    let ret := some (markedLevelLabel parent none)
    (finiteCardinality ⟨markedTowerOriginalAboveAcceptedGraphListing parent loopless ret none (by
      change none ≠ some _
      simp)⟩ : Int) =
      if MarkedTowerIndependentLevelCoreBase parent then
        ((markedLevelVertices parent).elements.map (markedTowerAboveAcceptedChildLiftSum parent loopless ret)).prod else 0 := by
  dsimp only
  exact marked_tower_original_ENTIRE_accepted_ancestor_column_graph_native_lift_product _ loopless _ none
    (by change none ≠ some _; simp)

end OriginalAncestorAcceptedCensus

end OriginalWholeAcceptedAboveColumnCensus

section OriginalWholeMandatorySignatureCensus
universe u

noncomputable def markedTowerAboveChildMandatorySize (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (q : MarkedLevelVertex state)
    (child : SelfcoreTowerReturnGraph (SelfcoreTowerCell (markedLevelLabel state) q)
      ⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩) : Nat :=
  (subtypeListing (subtypeListing (subtypeListing state.vertices (fun a => markedLevelLabel state a=q))
    (fun a => child.graph.val (some a) none))
    (fun a => ¬ MarkedTowerAboveExit state loopless ret a.val.val)).elements.length

theorem marked_tower_above_ENTIRE_mandatory_size_bound (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (q : MarkedLevelVertex state)
    (child : SelfcoreTowerReturnGraph (SelfcoreTowerCell (markedLevelLabel state) q)
      ⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩) :
    markedTowerAboveChildMandatorySize state loopless ret q child ≤
      (subtypeListing state.vertices (fun a => markedLevelLabel state a=q)).elements.length := by
  unfold markedTowerAboveChildMandatorySize
  rw [selection_size_listing]
  have last := selection_size_bound
    (subtypeListing (subtypeListing state.vertices (fun a => markedLevelLabel state a=q))
      (fun a => child.graph.val (some a) none)).elements
    (fun a => ¬ MarkedTowerAboveExit state loopless ret a.val.val)
  have first := selection_size_bound
    (subtypeListing state.vertices (fun a => markedLevelLabel state a=q)).elements
    (fun a => child.graph.val (some a) none)
  rw [← selection_size_listing] at first
  exact Nat.le_trans last first

noncomputable def markedTowerAboveChildMandatoryTag (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (q : MarkedLevelVertex state)
    (child : SelfcoreTowerReturnGraph (SelfcoreTowerCell (markedLevelLabel state) q)
      ⟨markedLevelEntry state q,(marked_level_entry_spec state q).1⟩) :
    Fin ((subtypeListing state.vertices (fun a => markedLevelLabel state a=q)).elements.length+1) :=
  ⟨markedTowerAboveChildMandatorySize state loopless ret q child,
    Nat.lt_succ_of_le (marked_tower_above_ENTIRE_mandatory_size_bound state loopless ret q child)⟩

noncomputable def markedTowerAboveAcceptedChildSignatureListing (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (q : MarkedLevelVertex state)
    (signature : Fin ((subtypeListing state.vertices (fun a => markedLevelLabel state a=q)).elements.length+1)) :=
  subtypeListing (markedTowerAboveAcceptedChildrenListing state loopless ret q)
    (fun child => markedTowerAboveChildMandatoryTag state loopless ret q child.val=signature)

noncomputable def markedTowerAboveAcceptedChildSignatureCount (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state))
    (q : MarkedLevelVertex state)
    (signature : Fin ((subtypeListing state.vertices (fun a => markedLevelLabel state a=q)).elements.length+1)) : Nat :=
  finiteCardinality ⟨markedTowerAboveAcceptedChildSignatureListing state loopless ret q signature⟩

theorem marked_tower_above_ENTIRE_accepted_child_signature_fiber_count
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (ret : Option (MarkedLevelVertex state)) (q : MarkedLevelVertex state)
    (signature : Fin ((subtypeListing state.vertices (fun a => markedLevelLabel state a=q)).elements.length+1)) :
    (((markedTowerAboveAcceptedChildrenListing state loopless ret q).elements.map (fun child =>
      if markedTowerAboveChildMandatoryTag state loopless ret q child.val=signature then (1 : Int) else 0)).sum) =
      (markedTowerAboveAcceptedChildSignatureCount state loopless ret q signature : Int) := by
  have selected := weighted_subtype_sum_integer (markedTowerAboveAcceptedChildrenListing state loopless ret q)
    (fun child => markedTowerAboveChildMandatoryTag state loopless ret q child.val=signature) (fun _ => (1 : Int))
  exact selected.symm.trans (finite_listing_ones_integer (markedTowerAboveAcceptedChildSignatureListing state loopless ret q signature))

noncomputable def markedTowerAboveAcceptedSignatureLiftSum (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (ret : Option (MarkedLevelVertex state)) (q : MarkedLevelVertex state) : Int :=
  ((finListing ((subtypeListing state.vertices (fun a => markedLevelLabel state a=q)).elements.length+1)).elements.map
    (fun signature => (markedTowerAboveAcceptedChildSignatureCount state loopless ret q signature : Int) *
      standaloneSelfcoreLift (levelActualNonReturnDegree (markedLevelVertices state) (markedLevelRelation state) ret q)
        (markedTowerPhysicalFreeExitCount state loopless q ret) signature.val)).sum

theorem marked_tower_above_ENTIRE_accepted_child_mandatory_signature_lift_sum
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (ret : Option (MarkedLevelVertex state)) (q : MarkedLevelVertex state) :
    (finiteCardinality ⟨markedTowerAboveAcceptedCellListing state loopless ret q⟩ : Int) =
      markedTowerAboveAcceptedSignatureLiftSum state loopless ret q := by
  rw [marked_tower_above_ENTIRE_accepted_child_native_lift_sum]
  have grouped := weighted_tag_grouping_integer
    (markedTowerAboveAcceptedChildrenListing state loopless ret q).elements
    (finListing ((subtypeListing state.vertices (fun a => markedLevelLabel state a=q)).elements.length+1))
    (fun child => markedTowerAboveChildMandatoryTag state loopless ret q child.val)
    (fun _ => (1 : Int))
    (fun signature => standaloneSelfcoreLift
      (levelActualNonReturnDegree (markedLevelVertices state) (markedLevelRelation state) ret q)
      (markedTowerPhysicalFreeExitCount state loopless q ret) signature.val)
  simp only [Int.one_mul] at grouped
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro signature _
  apply congrArg (fun number : Int => number * standaloneSelfcoreLift
    (levelActualNonReturnDegree (markedLevelVertices state) (markedLevelRelation state) ret q)
    (markedTowerPhysicalFreeExitCount state loopless q ret) signature.val)
  rw [← marked_tower_above_ENTIRE_accepted_child_signature_fiber_count state loopless ret q signature]
  apply congrArg List.sum
  apply List.map_congr_left
  intro child _
  by_cases same : markedTowerAboveChildMandatoryTag state loopless ret q child.val=signature
  · simp only [same,if_true]
  · simp only [same,if_false]

theorem marked_tower_original_ENTIRE_accepted_ancestor_column_graph_signature_product
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (ret : Option (MarkedLevelVertex state)) (a : state.carrier) (different : a≠state.header) :
    (finiteCardinality ⟨markedTowerOriginalAboveAcceptedGraphListing state loopless ret a different⟩ : Int) =
      if MarkedTowerIndependentLevelCoreBase state then
        ((markedLevelVertices state).elements.map (markedTowerAboveAcceptedSignatureLiftSum state loopless ret)).prod else 0 := by
  rw [marked_tower_original_ENTIRE_accepted_ancestor_column_graph_native_lift_product state loopless ret a different]
  by_cases valid : MarkedTowerIndependentLevelCoreBase state
  · rw [ite_eq_left valid,ite_eq_left valid]
    apply congrArg List.prod
    apply List.map_congr_left
    intro q _
    exact (marked_tower_above_ENTIRE_accepted_child_native_lift_sum state loopless ret q).symm.trans
      (marked_tower_above_ENTIRE_accepted_child_mandatory_signature_lift_sum state loopless ret q)
  · simp [valid]

noncomputable def markedTowerAboveMandatorySignatureVectorListing
    (state : MarkedStrongState.{u}) :
    FiniteListing (∀ q : MarkedLevelVertex state,
      Fin ((subtypeListing state.vertices (fun a => markedLevelLabel state a=q)).elements.length+1)) :=
  generalPiListing (markedLevelVertices state) (fun q =>
    finListing ((subtypeListing state.vertices (fun a => markedLevelLabel state a=q)).elements.length+1))

theorem marked_tower_original_ENTIRE_accepted_ancestor_column_graph_signature_vector_census
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (ret : Option (MarkedLevelVertex state)) (a : state.carrier) (different : a≠state.header) :
    (finiteCardinality ⟨markedTowerOriginalAboveAcceptedGraphListing state loopless ret a different⟩ : Int) =
      if MarkedTowerIndependentLevelCoreBase state then
        ((markedTowerAboveMandatorySignatureVectorListing state).elements.map (fun signatures =>
          ((markedLevelVertices state).elements.map (fun q =>
            (markedTowerAboveAcceptedChildSignatureCount state loopless ret q (signatures q) : Int) *
              standaloneSelfcoreLift
                (levelActualNonReturnDegree (markedLevelVertices state) (markedLevelRelation state) ret q)
                (markedTowerPhysicalFreeExitCount state loopless q ret) (signatures q).val)).prod)).sum else 0 := by
  rw [marked_tower_original_ENTIRE_accepted_ancestor_column_graph_signature_product state loopless ret a different]
  by_cases valid : MarkedTowerIndependentLevelCoreBase state
  · rw [ite_eq_left valid,ite_eq_left valid]
    exact (weighted_pi_sum_general_integer (markedLevelVertices state)
      (fun q => finListing ((subtypeListing state.vertices (fun a => markedLevelLabel state a=q)).elements.length+1))
      (fun q signature => (markedTowerAboveAcceptedChildSignatureCount state loopless ret q signature : Int) *
        standaloneSelfcoreLift
          (levelActualNonReturnDegree (markedLevelVertices state) (markedLevelRelation state) ret q)
          (markedTowerPhysicalFreeExitCount state loopless q ret) signature.val)).symm
  · simp [valid]

section OriginalAncestorMandatorySignatureCensus
variable (state : MarkedStrongState.{u}) (d : Nat)
variable (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d)
variable (loopless : Loopless (OriginalTowerReturnNode.returnState state
  (markedTowerOriginalAncestorNode state d ancestor positive)).relation)

include loopless in
theorem marked_tower_above_ENTIRE_accepted_ancestor_child_histogram_signature_census :
    let parent := OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)
    let q := markedTowerAncestorCanonicalChild state d ancestor positive
    let ret := some (markedLevelLabel parent none)
    (finiteCardinality ⟨markedTowerAboveAcceptedCellListing parent loopless ret q⟩ : Int) =
      ((finListing ((subtypeListing parent.vertices (fun a => markedLevelLabel parent a=q)).elements.length+1)).elements.map
        (fun signature => (markedTowerAboveAcceptedChildSignatureCount parent loopless ret q signature : Int) *
          standaloneSelfcoreLift
            (levelActualNonReturnDegree (markedLevelVertices parent) (markedLevelRelation parent) ret q)
            ((finListing d).elements.map (fun i => towerAncestorHistogram state d ancestor i.castSucc)).sum signature.val)).sum := by
  dsimp only
  rw [marked_tower_above_ENTIRE_accepted_child_mandatory_signature_lift_sum]
  unfold markedTowerAboveAcceptedSignatureLiftSum
  rw [marked_tower_ancestor_ENTIRE_free_exit_histogram state d ancestor positive loopless]

end OriginalAncestorMandatorySignatureCensus

end OriginalWholeMandatorySignatureCensus

section OriginalWholeInheritedStratumRoutingCensus
universe u
section InheritedStratumRouting
variable (state : MarkedStrongState.{u}) (d : Nat)
variable (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d)

abbrev MarkedTowerAncestorIndependentCell :=
  SelfcoreTowerCell (markedLevelLabel (OriginalTowerReturnNode.returnState state
    (markedTowerOriginalAncestorNode state d ancestor positive)))
    (markedTowerAncestorCanonicalChild state d ancestor positive)

noncomputable def markedTowerAncestorInheritedStratum (i : Fin d)
    (a : MarkedTowerAncestorIndependentCell state d ancestor positive) : Prop :=
  towerPhysicalMinimumExit state ancestor
    ((markedTowerAncestorPhysicalChildLabels state d ancestor positive).backward a).val=some i.castSucc

variable (loopless : Loopless (OriginalTowerReturnNode.returnState state
  (markedTowerOriginalAncestorNode state d ancestor positive)).relation)

include loopless in
theorem marked_tower_ancestor_ENTIRE_labelled_above_prefix
    (a : {v // ancestor.region (d+1) v}) :
    MarkedTowerAboveExit (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive))
      loopless (some (markedLevelLabel (OriginalTowerReturnNode.returnState state
        (markedTowerOriginalAncestorNode state d ancestor positive)) none))
      ((markedTowerAncestorPhysicalChildLabels state d ancestor positive).forward a).val ↔
      ∃ i,towerPhysicalMinimumExit state ancestor a.val=some i ∧ i.val<d := by
  apply (marked_tower_original_node_ENTIRE_above_exit_fresh_edge state
    (markedTowerOriginalAncestorNode state d ancestor positive) loopless _).trans
  exact (tower_ancestor_return_free state d ancestor
    (markedTowerOriginalAncestorNode state d ancestor positive).entry
    (towerAncestorParentSource state d ancestor a)).symm

include loopless in
theorem marked_tower_ancestor_ENTIRE_cell_above_individual_strata
    (a : MarkedTowerAncestorIndependentCell state d ancestor positive) :
    MarkedTowerAboveExit (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive))
      loopless (some (markedLevelLabel (OriginalTowerReturnNode.returnState state
        (markedTowerOriginalAncestorNode state d ancestor positive)) none)) a.val ↔
      ∃ i : Fin d,markedTowerAncestorInheritedStratum state d ancestor positive i a := by
  have abovePrefix := marked_tower_ancestor_ENTIRE_labelled_above_prefix state d ancestor positive loopless
    ((markedTowerAncestorPhysicalChildLabels state d ancestor positive).backward a)
  rw [(markedTowerAncestorPhysicalChildLabels state d ancestor positive).right_inverse] at abovePrefix
  apply abovePrefix.trans
  constructor
  · rintro ⟨i,found,before⟩
    exact ⟨⟨i.val,before⟩,found.trans (congrArg some (Fin.ext rfl))⟩
  · rintro ⟨i,found⟩
    exact ⟨i.castSucc,found,i.isLt⟩

variable (child : SelfcoreTowerReturnGraph (MarkedTowerAncestorIndependentCell state d ancestor positive)
  ⟨markedLevelEntry (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive))
    (markedTowerAncestorCanonicalChild state d ancestor positive),(marked_level_entry_spec _ _).1⟩)
variable (supported : ∀ a,MarkedTowerAboveExit (OriginalTowerReturnNode.returnState state
  (markedTowerOriginalAncestorNode state d ancestor positive)) loopless
  (some (markedLevelLabel (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) none)) a.val →
  child.graph.val (some a) none)

include loopless supported in
theorem marked_tower_ancestor_ENTIRE_independent_child_individual_stratum_count (i : Fin d) :
    selectionSize (subtypeListing (subtypeListing
      (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)).vertices
      (fun a => markedLevelLabel (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) a=
        markedTowerAncestorCanonicalChild state d ancestor positive))
      (fun a => child.graph.val (some a) none)).elements
      (fun a => markedTowerAncestorInheritedStratum state d ancestor positive i a.val) =
      towerAncestorHistogram state d ancestor i.castSucc := by
  have contained : ∀ a,markedTowerAncestorInheritedStratum state d ancestor positive i a → child.graph.val (some a) none := by
    intro a member
    exact supported a ((marked_tower_ancestor_ENTIRE_cell_above_individual_strata state d ancestor positive loopless a).mpr ⟨i,member⟩)
  have retained := contained_selection_size
    (subtypeListing (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)).vertices
      (fun a => markedLevelLabel (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) a=
        markedTowerAncestorCanonicalChild state d ancestor positive)) contained
  apply retained.trans
  exact (retained_selection_size_relabel (towerAncestorPhysicalChildren state d ancestor)
    (subtypeListing (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)).vertices
      (fun a => markedLevelLabel (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) a=
        markedTowerAncestorCanonicalChild state d ancestor positive))
    (markedTowerAncestorPhysicalChildLabels state d ancestor positive)
    (fun a => towerPhysicalMinimumExit state ancestor a.val=some i.castSucc)).symm

noncomputable def markedTowerAncestorIndependentChildSignature (i : Fin (d+1)) : Nat :=
  if before : i.val<d then
    selectionSize (subtypeListing (subtypeListing
      (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)).vertices
      (fun a => markedLevelLabel (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) a=
        markedTowerAncestorCanonicalChild state d ancestor positive))
      (fun a => child.graph.val (some a) none)).elements
      (fun a => markedTowerAncestorInheritedStratum state d ancestor positive ⟨i.val,before⟩ a.val)
  else markedTowerAboveChildMandatorySize
    (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) loopless
    (some (markedLevelLabel (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) none))
    (markedTowerAncestorCanonicalChild state d ancestor positive) child

include supported in
theorem marked_tower_ancestor_ENTIRE_independent_child_FULL_signature (i : Fin (d+1)) :
    markedTowerAncestorIndependentChildSignature state d ancestor positive loopless child i =
      if before : i.val<d then towerAncestorHistogram state d ancestor ⟨i.val,by omega⟩
      else markedTowerAboveChildMandatorySize
        (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) loopless
        (some (markedLevelLabel (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) none))
        (markedTowerAncestorCanonicalChild state d ancestor positive) child := by
  unfold markedTowerAncestorIndependentChildSignature
  by_cases before : i.val<d
  · rw [dite_eq_left before,dite_eq_left before]
    exact marked_tower_ancestor_ENTIRE_independent_child_individual_stratum_count state d ancestor positive loopless child supported ⟨i.val,before⟩
  · rw [dite_eq_right before,dite_eq_right before]

noncomputable def markedTowerAncestorInheritedSignatureKey (mandatory : Nat) (i : Fin (d+1)) : Nat :=
  if before : i.val<d then towerAncestorHistogram state d ancestor ⟨i.val,by omega⟩ else mandatory

include supported in
theorem marked_tower_ancestor_ENTIRE_independent_child_signature_fiber_iff (mandatory : Nat) :
    markedTowerAncestorIndependentChildSignature state d ancestor positive loopless child =
      markedTowerAncestorInheritedSignatureKey state d ancestor mandatory ↔
    markedTowerAboveChildMandatorySize
      (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) loopless
      (some (markedLevelLabel (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) none))
      (markedTowerAncestorCanonicalChild state d ancestor positive) child=mandatory := by
  constructor
  · intro same
    have last := congrFun same ⟨d,by omega⟩
    simpa only [markedTowerAncestorIndependentChildSignature,markedTowerAncestorInheritedSignatureKey,
      Nat.lt_irrefl,dite_eq_right,dite_false] using last
  · intro same
    funext i
    rw [marked_tower_ancestor_ENTIRE_independent_child_FULL_signature state d ancestor positive loopless child supported i]
    unfold markedTowerAncestorInheritedSignatureKey
    rw [same]

end InheritedStratumRouting
section InheritedStratumAcceptedCensus
variable (state : MarkedStrongState.{u}) (d : Nat)
variable (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d)
variable (loopless : Loopless (OriginalTowerReturnNode.returnState state
  (markedTowerOriginalAncestorNode state d ancestor positive)).relation)

noncomputable def markedTowerAncestorAcceptedFULLSignatureListing (mandatory : Nat) :=
  subtypeListing (markedTowerAboveAcceptedChildrenListing
    (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) loopless
    (some (markedLevelLabel (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) none))
    (markedTowerAncestorCanonicalChild state d ancestor positive))
    (fun child => markedTowerAncestorIndependentChildSignature state d ancestor positive loopless child.val =
      markedTowerAncestorInheritedSignatureKey state d ancestor mandatory)

noncomputable def markedTowerAncestorAcceptedFULLSignatureCount (mandatory : Nat) : Nat :=
  finiteCardinality ⟨markedTowerAncestorAcceptedFULLSignatureListing state d ancestor positive loopless mandatory⟩

theorem marked_tower_ancestor_ENTIRE_accepted_FULL_signature_fiber_count
    (signature : Fin ((subtypeListing
      (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)).vertices
      (fun a => markedLevelLabel (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) a=
        markedTowerAncestorCanonicalChild state d ancestor positive)).elements.length+1)) :
    markedTowerAncestorAcceptedFULLSignatureCount state d ancestor positive loopless signature.val =
      markedTowerAboveAcceptedChildSignatureCount
        (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) loopless
        (some (markedLevelLabel (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) none))
        (markedTowerAncestorCanonicalChild state d ancestor positive) signature := by
  apply cardinality_bijection
    ⟨markedTowerAncestorAcceptedFULLSignatureListing state d ancestor positive loopless signature.val⟩
    ⟨markedTowerAboveAcceptedChildSignatureListing
      (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) loopless
      (some (markedLevelLabel (OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)) none))
      (markedTowerAncestorCanonicalChild state d ancestor positive) signature⟩
    (fun child => ⟨child.val,Fin.ext ((marked_tower_ancestor_ENTIRE_independent_child_signature_fiber_iff
      state d ancestor positive loopless child.val.val child.val.property.1 signature.val).mp child.property)⟩)
    (fun child => ⟨child.val,(marked_tower_ancestor_ENTIRE_independent_child_signature_fiber_iff
      state d ancestor positive loopless child.val.val child.val.property.1 signature.val).mpr
        (congrArg Fin.val child.property)⟩)
    (fun _ => rfl) (fun _ => rfl)

include loopless in
theorem marked_tower_ancestor_ENTIRE_accepted_child_FULL_histogram_census :
    let parent := OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d ancestor positive)
    let q := markedTowerAncestorCanonicalChild state d ancestor positive
    let ret := some (markedLevelLabel parent none)
    (finiteCardinality ⟨markedTowerAboveAcceptedCellListing parent loopless ret q⟩ : Int) =
      ((finListing ((subtypeListing parent.vertices (fun a => markedLevelLabel parent a=q)).elements.length+1)).elements.map
        (fun signature => (markedTowerAncestorAcceptedFULLSignatureCount state d ancestor positive loopless signature.val : Int) *
          standaloneSelfcoreLift
            (levelActualNonReturnDegree (markedLevelVertices parent) (markedLevelRelation parent) ret q)
            ((finListing d).elements.map (fun i => towerAncestorHistogram state d ancestor i.castSucc)).sum signature.val)).sum := by
  dsimp only
  rw [marked_tower_above_ENTIRE_accepted_ancestor_child_histogram_signature_census state d ancestor positive loopless]
  apply congrArg List.sum
  apply List.map_congr_left
  intro signature _
  rw [marked_tower_ancestor_ENTIRE_accepted_FULL_signature_fiber_count state d ancestor positive loopless signature]

end InheritedStratumAcceptedCensus

end OriginalWholeInheritedStratumRoutingCensus

end ReducibleFlow.Formal


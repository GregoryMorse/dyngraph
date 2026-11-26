module
public import SelfcoreWholeOriginalTerminalListingRecovery
public import NumericMultinomialWeights
public import LevelReturnShooterCoordinates
public import LevelNamedReturnCoordinateTables
public import FiniteWeightedObservationExt
public import LevelReducedReturnNativeTables
public import TowerOriginalIndependentPhysicalGraftPart08
import all TowerOriginalIndependentPhysicalGraftPart08

@[expose] public section

/-! FR465: ENTIRE original graph and all-fuel native census over ALL distinct
numeric physical profiles, with both naming divisions and reference independence.
Returned-node routed recurrence and SOURCE/cache/PROGRAM remain open. -/

set_option autoImplicit false


/-! FR548: complete all-sibling source census and exact ordered-children DP quotient. -/

set_option autoImplicit false


/-! FR549: whole physical child-stratum census with actual assembled-parent degrees. -/

set_option autoImplicit false

/-! FR550: whole ordinary-parent source census, including singleton/root
contributions, every child vertex, and exact independent source-tag fibers.
Varying-child W recurrence and whole PROGRAM joins remain open. -/

set_option autoImplicit false


/-! Refined ALL-child source census on the entire original returned graph domain. -/

set_option autoImplicit false


/-! FR552: full refined physical-label/profile grouping of the original returned-graph source census. -/

set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


/-! FR555: actual child hierarchies and complete selected-key source contraction. -/

set_option autoImplicit false
set_option autoImplicit false


/-! FR556: contracted hierarchy census, numeric profiles and mixed entry. -/

set_option autoImplicit false


/-! FR557: independent child W factorization, numeric physical normalization and whole parent census. -/

set_option autoImplicit false

set_option autoImplicit false

set_option autoImplicit false


/-! FR558: entire ordered child DP and actual physical graph/source bridge. -/

set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


/-! Original M own-tag and ordered-child production numerator census. -/

set_option autoImplicit false


/-! Actual M owner/entry, own tags and whole parent graph/source census. -/

set_option autoImplicit false


/-! Simultaneous actual child-row sorting and the literal M whole-parent census. -/

set_option autoImplicit false


/-! Actual sorted M allocation coefficients and whole-naming key division. -/

set_option autoImplicit false


/-! Production row support, exact fresh/profile/naming divisions and the whole original graph census. -/

set_option autoImplicit false


/-! Entire arithmetic ordered-row/full-output graph census. -/

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical


section ArithmeticLiteralWholeOutputCensus
variable {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
variable (different : fresh≠header) (unmarked : ¬marks fresh)

/-- Every complete output of the original returned graph stock equals the
literal independent arithmetic ordered-row census. Actual outer schedules have
not yet been identified with the cached production M graph loop. -/
theorem marked_tower_returned_ENTIRE_literal_arithmetic_rows_full_output_original_graph
    (depth : Nat) (childW : MarkedTowerRefinedWDictionaryTable)
    (agree : ∀ child,child<vertices.elements.length-1 → ∀ childMarks em childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (childW child childMarks em childDepth) observe=
        weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW child childMarks em childDepth) observe)
    (positive : 0<depth) (consume : MarkedTowerRefinedSourceSignature → Int) :
    ((markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth).elements.map
      (fun data => consume (markedTowerRefinedOriginalHierarchySignature vertices header marks fresh depth data))).sum=
    markedTowerReturnedArithmeticLiteralRowsGroupedObservation vertices header fresh marks
      different unmarked depth childW consume := by
  refine (marked_tower_returned_ENTIRE_arithmetic_sigma_J_sing_full_output_original_graph
    vertices header fresh marks different unmarked depth childW agree positive consume).trans ?_
  dsimp only [markedTowerReturnedArithmeticWholeOutputGroupedObservation,
    markedTowerReturnedArithmeticLiteralRowsGroupedObservation]
  apply congrArg List.sum
  apply List.map_congr_left
  intro sigma sigmaMember
  apply congrArg List.sum
  apply List.map_congr_left
  intro j jMember
  apply congrArg List.sum
  apply List.map_congr_left
  intro sing singMember
  exact congrArg (fun z : Int => z/(Factorial j : Int))
    (marked_tower_returned_ENTIRE_arithmetic_dimension_full_output_literal_rows
      vertices header fresh marks different unmarked sigma j sing depth childW
      (List.mem_range.mp sigmaMember) (List.mem_range.mp jMember) (List.mem_range.mp singMember) consume)

/-- Exact J! numerator, quotient and remainder for EACH complete bounded
arithmetic child-row group, under every signed complete-output observation. -/
theorem marked_tower_returned_ENTIRE_literal_arithmetic_rows_full_output_group_division
    (sigma j sing depth : Nat) (childW : MarkedTowerRefinedWDictionaryTable)
    (agree : ∀ child,child<vertices.elements.length-1 → ∀ childMarks em childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (childW child childMarks em childDepth) observe=
        weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW child childMarks em childDepth) observe)
    (positive : 0<depth)
    (sigmaBound : sigma<(markedTowerNumericProperColorPool vertices header marks true).elements.length+1)
    (arityBound : j<(markedTowerNumericProperColorPool vertices header marks false).elements.length+
      (markedTowerNumericProperColorPool vertices header marks true).elements.length+1)
    (singBound : sing<(markedTowerNumericProperColorPool vertices header marks false).elements.length+1)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    let numerator := markedTowerReturnedArithmeticSignedOrderedRowWeight
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length sigma j sing
      (fun loop => weightedTableObservation (markedTowerReturnedArithmeticWholeOutputRowDictionary
        vertices header fresh marks different unmarked loop depth childW) consume)
    let census := ((markedTowerReturnedArithmeticProfilesListing
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header))).elements.map
      (fun profile => if MarkedTowerReturnedNumericDimensionSelect sigma j sing (Classical.choose profile.property) then
        markedTowerReturnedArithmeticWholeProfileObservation vertices header fresh marks different unmarked depth profile consume
          else 0)).sum
    numerator=(Factorial j : Int)*census ∧ numerator/(Factorial j : Int)=census ∧ numerator%(Factorial j : Int)=0 := by
  dsimp only
  rw [←marked_tower_returned_ENTIRE_arithmetic_dimension_full_output_literal_rows
    vertices header fresh marks different unmarked sigma j sing depth childW sigmaBound arityBound singBound consume]
  exact ⟨marked_tower_returned_ENTIRE_arithmetic_full_output_dimension_scaled
    vertices header fresh marks different unmarked sigma j sing depth childW agree positive consume,
    marked_tower_returned_ENTIRE_arithmetic_full_output_dimension_exact_division
      vertices header fresh marks different unmarked sigma j sing depth childW agree positive consume⟩

end ArithmeticLiteralWholeOutputCensus

end ReducibleFlow.Formal


/-! FR565: literal raw M stock and complete dynamic-row/cached numerator join. -/

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The row and actual degree/return input are indexed together. -/
noncomputable def markedTowerActualMIndexedPairedChildren
    {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (fresh : C)
    (outer : MarkedTowerPhysicalNativeOuter frame marks ((some fresh).map frame.owner))
    (indexing : MarkedTowerFiniteNativeChildIndexing frame) :
    List (MarkedTowerNumericChildRow × (Nat × Bool)) :=
  (finListing (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements.map
    (fun i =>
      let q := (indexing.forward i).val
      let cell := subtypeListing vertices (fun a => frame.owner a=q)
      ((cell.elements.length,selectionSize cell.elements (fun a => marks a.val),decide (marks (frame.entry q))),
        (levelActualNonReturnDegree frame.vertices outer.val ((some fresh).map frame.owner) q,
          levelActualReturnShot outer.val ((some fresh).map frame.owner) q)))

theorem marked_tower_actual_M_ENTIRE_indexed_pairs_permutation
    {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (fresh : C)
    (outer : MarkedTowerPhysicalNativeOuter frame marks ((some fresh).map frame.owner))
    (indexing : MarkedTowerFiniteNativeChildIndexing frame) :
    (markedTowerActualMSortedPairedChildren vertices frame marks fresh outer).Perm
      (markedTowerActualMIndexedPairedChildren vertices frame marks fresh outer indexing) := by
  let roster := subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)
  let pair := fun q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q} =>
    let cell := subtypeListing vertices (fun a => frame.owner a=q.val)
    ((cell.elements.length,selectionSize cell.elements (fun a => marks a.val),decide (marks (frame.entry q.val))),
      (levelActualNonReturnDegree frame.vertices outer.val ((some fresh).map frame.owner) q.val,
        levelActualReturnShot outer.val ((some fresh).map frame.owner) q.val))
  have actual := (label_iso_listing_permutation (finListing roster.elements.length) roster
    (listingLabelIso roster).symm).map pair
  have indexed := (label_iso_listing_permutation
    (finListing (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) roster
    (markedTowerPhysicalNativeFatChildIndexLabels frame indexing)).map pair
  apply (List.mergeSort_perm _ _).trans
  apply List.Perm.trans (l₂ := roster.elements.map pair)
  · simpa only [List.map_map,Function.comp_def,LabelIso.symm,markedTowerHierarchyActualOrderedChildRow,
      markedTowerHierarchyActualOrderedChildInput,markedTowerFiniteReturnedNonReturnTargetsListing,
      selection_size_listing,levelActualNonReturnDegree,roster,pair] using actual
  · exact (show (markedTowerActualMIndexedPairedChildren vertices frame marks fresh outer indexing).Perm
        (roster.elements.map pair) from by
      simpa only [List.map_map,Function.comp_def,markedTowerActualMIndexedPairedChildren,
        markedTowerPhysicalNativeFatChildIndexLabels,pair] using indexed).symm

theorem marked_tower_actual_M_ENTIRE_sorted_parent_indexed_dictionary
    {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (fresh : C)
    (outer : MarkedTowerPhysicalNativeOuter frame marks ((some fresh).map frame.owner))
    (indexing : MarkedTowerFiniteNativeChildIndexing frame)
    (depth : Nat) (childW : MarkedTowerRefinedWDictionaryTable)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation
      (markedTowerActualMSortedPhysicalParentDictionary vertices frame marks fresh outer depth childW) consume=
    weightedTableObservation (markedTowerRefinedOwnSignatureDictionary depth
      (markedTowerOriginalRefinedMOrbitKey frame.vertices (markedTowerPhysicalSingletonSlots frame marks)
        (markedTowerPhysicalChildSlots frame) outer)) (fun own =>
      weightedTableObservation (markedTowerRefinedFixedRowChildrenFromW childW depth
        ((markedTowerActualMIndexedPairedChildren vertices frame marks fresh outer indexing).map Prod.fst)
        ((markedTowerActualMIndexedPairedChildren vertices frame marks fresh outer indexing).map Prod.snd)
        (markedTowerRefinedChildrenZero depth))
        (fun added => consume (markedTowerRefinedChildrenMerge depth own added))) := by
  rw [markedTowerActualMSortedPhysicalParentDictionary,weighted_table_coalesce_observation,
    weighted_table_bind_observation]
  apply weighted_table_observation_congr
  intro own
  rw [weighted_table_pushforward_observation,
    ←marked_tower_actual_M_sorted_pairs_ENTIRE_literal_schedule vertices frame marks fresh outer]
  exact (show weightedTableObservation _ _=weightedTableObservation _ _ from by
    simpa only [marked_tower_refined_children_direct_ENTIRE_empty] using
      marked_tower_refined_children_fixed_rows_ENTIRE_paired_permutation childW depth
        (marked_tower_actual_M_ENTIRE_indexed_pairs_permutation vertices frame marks fresh outer indexing) []
        (fun added => consume (markedTowerRefinedChildrenMerge depth own added)))

theorem marked_tower_refined_children_ENTIRE_ordered_label_permutation
    {first second : List MarkedTowerNumericChildRow} (same : first.Perm second) (free proper : Nat)
    (plain : (first.map (fun row => row.1-row.2.1)).sum=free)
    (marked : (first.map (fun row => row.2.1)).sum=proper) :
    markedTowerRefinedOrderedChildLabelProduct first free proper=
      markedTowerRefinedOrderedChildLabelProduct second free proper := by
  rw [marked_tower_refined_children_ENTIRE_ordered_label_multinomials,
    marked_tower_refined_children_ENTIRE_ordered_label_multinomials,
    marked_tower_refined_children_ENTIRE_sequential_multinomial_permutation (same.map _) free plain,
    marked_tower_refined_children_ENTIRE_sequential_multinomial_permutation (same.map _) proper marked,
    permutation_product_nat (same.map (fun row => if row.2.2 then row.2.1 else 1))]

/-- Sum all actual FULL-key fibers once, retaining arbitrary signed graph data. -/
theorem marked_tower_returned_ENTIRE_outer_FULL_key_partition
    {C : Type} (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
    (indexing : MarkedTowerFiniteNativeChildIndexing frame)
    (weight : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner) → Int) :
    ((levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
      (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements.map (fun key =>
      ((markedTowerFiniteReturnedNativeOuterFULLKeyListing frame marks ret indexing key).elements.map
        (fun outer => weight outer.val)).sum)).sum=
    ((levelMarkedFlatGraphListing frame.vertices frame.root
      (fun q => markedTowerPhysicalSingletonSlots frame marks q ∨ markedTowerPhysicalChildSlots frame q)
      (ret.map frame.owner)).elements.map weight).sum := by
  have grouped := weighted_tag_grouping_integer
    (levelMarkedFlatGraphListing frame.vertices frame.root
      (fun q => markedTowerPhysicalSingletonSlots frame marks q ∨ markedTowerPhysicalChildSlots frame q)
      (ret.map frame.owner)).elements
    (levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
      (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))
    (fun outer => levelActualNamedChildInputKey frame.vertices indexing outer) weight (fun _ => 1)
  simp only [Int.mul_one] at grouped
  apply Eq.trans ?_ grouped.symm
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  let graphs := levelMarkedFlatGraphListing frame.vertices frame.root
    (fun q => markedTowerPhysicalSingletonSlots frame marks q ∨ markedTowerPhysicalChildSlots frame q)
    (ret.map frame.owner)
  let predicate := fun (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner)) => levelActualNamedChildInputKey frame.vertices indexing outer=key
  have fiber := @weighted_subtype_sum_integer _ graphs predicate (fun _ => Classical.propDecidable _) weight
  apply fiber.trans
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  by_cases hit : predicate graph
  · simp only [predicate] at hit
    simp only [predicate,hit,ite_true]
  · simp only [predicate] at hit
    simp only [predicate,hit,ite_false]

/-- The literal quotient stock has no dependence on child sizes or marks. -/
abbrev MarkedTowerReturnedArithmeticOuterSlot (sing sigma j : Nat) :=
  Option (Option (Sum (Fin sing) (Sum (Fin sigma) (Fin j))))

noncomputable def markedTowerReturnedArithmeticOuterSlotListing (sing sigma j : Nat) :
    FiniteListing (MarkedTowerReturnedArithmeticOuterSlot sing sigma j) :=
  optionListing (optionListing (sumListing (finListing sing)
    (sumListing (finListing sigma) (finListing j))))

abbrev markedTowerReturnedArithmeticSingletonSlots (sing sigma j : Nat) :
    MarkedTowerReturnedArithmeticOuterSlot sing sigma j → Prop
  | some (some (.inr (.inl _))) => True
  | _ => False

abbrev markedTowerReturnedArithmeticChildSlots (sing sigma j : Nat) :
    MarkedTowerReturnedArithmeticOuterSlot sing sigma j → Prop
  | some (some (.inr (.inr _))) => True
  | _ => False

section LiteralArithmeticM
variable {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
variable (different : fresh≠header) (unmarked : ¬marks fresh)
variable (loop : MarkedTowerNumericReturnedProfileLoop
  (markedTowerNumericProperColorPool vertices header marks false).elements.length
  (markedTowerNumericProperColorPool vertices header marks true).elements.length)

theorem marked_tower_returned_ENTIRE_arithmetic_slot_colors
    (q : MarkedTowerNumericReturnedProfileSlot loop) :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
    let names := markedTowerNumericReturnedEntrySlotLabels vertices header fresh marks different unmarked loop
    (markedTowerPhysicalSingletonSlots frame marks (names.forward q) ↔
      markedTowerReturnedArithmeticSingletonSlots loop.sing loop.sigma loop.children.length q) ∧
    (markedTowerPhysicalChildSlots frame (names.forward q) ↔
      markedTowerReturnedArithmeticChildSlots loop.sing loop.sigma loop.children.length q) := by
  dsimp only
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
  let names := markedTowerNumericReturnedEntrySlotLabels vertices header fresh marks different unmarked loop
  have fat := marked_tower_numeric_returned_ENTIRE_entry_shape_fat_slots vertices header fresh marks different unmarked loop q
  have child := marked_tower_numeric_returned_ENTIRE_entry_shape_child_slots vertices header fresh marks different unmarked loop q
  dsimp only at fat child
  have color := (marked_tower_numeric_returned_ENTIRE_physical_entry_coordinates vertices header fresh marks different unmarked loop q).2
  have single : markedTowerPhysicalSingletonSlots frame marks (names.forward q) ↔
      names.forward q≠frame.root ∧ marks (frame.entry (names.forward q)) ∧
        ¬MarkedTowerPhysicalCellFat frame (names.forward q) := by
    constructor
    · rintro ⟨proper,⟨a,marked,owned⟩,thin⟩
      have point := marked_tower_physical_ENTIRE_thin_cell_entry_coordinate frame _ thin ⟨a,owned⟩
      exact ⟨proper,point ▸ marked,thin⟩
    · rintro ⟨proper,marked,thin⟩
      exact ⟨proper,⟨_,marked,frame.entryIn _⟩,thin⟩
  have root : names.forward q≠frame.root ↔ q≠none :=
    not_congr ⟨label_iso_injective names,congrArg names.forward⟩
  have marked : marks (frame.entry (names.forward q)) ↔
      markedTowerNumericReturnedProfileEntryColor loop (decide (marks header)) q=true := by
    change marks (markedTowerNumericReturnedPhysicalEntry vertices header fresh marks different unmarked loop q) ↔ _
    rw [←color,decide_eq_true_eq]
  rw [single,root,marked]
  constructor
  · rw [fat]
    cases q with
    | none => simp [markedTowerReturnedArithmeticSingletonSlots]
    | some q =>
      cases q with
      | none => simp [markedTowerNumericReturnedProfileEntryColor,markedTowerReturnedArithmeticSingletonSlots]
      | some q =>
        cases q with
        | inl i => simp [markedTowerNumericReturnedProfileEntryColor,markedTowerReturnedArithmeticSingletonSlots]
        | inr q =>
          cases q with
          | inl i => simp [markedTowerNumericReturnedProfileEntryColor,markedTowerReturnedArithmeticSingletonSlots]
          | inr i => simp [markedTowerNumericReturnedProfileEntryColor,markedTowerReturnedArithmeticSingletonSlots]
  · exact child.trans (by
      cases q with
      | none => simp [markedTowerReturnedArithmeticChildSlots]
      | some q =>
        cases q with
        | none => simp [markedTowerReturnedArithmeticChildSlots]
        | some q =>
          cases q with
          | inl i => simp [markedTowerReturnedArithmeticChildSlots]
          | inr q =>
            cases q <;> simp [markedTowerReturnedArithmeticChildSlots])

/-- Both full original outer-graph maps preserve the actual roots, seeds and fresh return. -/
noncomputable def markedTowerReturnedArithmeticOuterGraphLabels :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
    LabelIso
      (LevelMarkedFlatGraph (MarkedTowerNumericReturnedProfileSlot loop) none
        (fun q => markedTowerReturnedArithmeticSingletonSlots loop.sing loop.sigma loop.children.length q ∨
          markedTowerReturnedArithmeticChildSlots loop.sing loop.sigma loop.children.length q) (some (some none)))
      (MarkedTowerPhysicalNativeOuter frame marks ((some fresh).map frame.owner)) := by
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
  let names := markedTowerNumericReturnedEntrySlotLabels vertices header fresh marks different unmarked loop
  have returns : (some (some none)).map names.forward=(some fresh).map frame.owner := by
    change some (names.forward (some none))=some (frame.owner fresh)
    exact congrArg some (congrArg names.forward
      (marked_tower_numeric_returned_ENTIRE_physical_owner_fresh vertices header fresh marks different unmarked loop).symm)
  exact levelMarkedFlatGraphRelabelLabels (markedTowerNumericReturnedProfileSlotListing loop) frame.vertices
    names none frame.root _ _ (some (some none)) ((some fresh).map frame.owner) rfl
    (fun q => or_congr
      (marked_tower_returned_ENTIRE_arithmetic_slot_colors vertices header fresh marks different unmarked loop q).1
      (marked_tower_returned_ENTIRE_arithmetic_slot_colors vertices header fresh marks different unmarked loop q).2) returns

/-- FULL M keys survive these actual quotient-label inverse maps. -/
theorem marked_tower_returned_ENTIRE_arithmetic_outer_M_key
    (graph : LevelMarkedFlatGraph (MarkedTowerNumericReturnedProfileSlot loop) none
      (fun q => markedTowerReturnedArithmeticSingletonSlots loop.sing loop.sigma loop.children.length q ∨
        markedTowerReturnedArithmeticChildSlots loop.sing loop.sigma loop.children.length q) (some (some none))) :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
    markedTowerOriginalRefinedMOrbitKey frame.vertices (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame)
      ((markedTowerReturnedArithmeticOuterGraphLabels vertices header fresh marks different unmarked loop).forward graph)=
    markedTowerOriginalRefinedMOrbitKey (markedTowerNumericReturnedProfileSlotListing loop)
      (markedTowerReturnedArithmeticSingletonSlots loop.sing loop.sigma loop.children.length)
      (markedTowerReturnedArithmeticChildSlots loop.sing loop.sigma loop.children.length) graph := by
  dsimp only
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
  let names := markedTowerNumericReturnedEntrySlotLabels vertices header fresh marks different unmarked loop
  have returns : (some (some none)).map names.forward=(some fresh).map frame.owner := by
    change some (names.forward (some none))=some (frame.owner fresh)
    exact congrArg some (congrArg names.forward
      (marked_tower_numeric_returned_ENTIRE_physical_owner_fresh vertices header fresh marks different unmarked loop).symm)
  have full := marked_tower_original_refined_key_ENTIRE_relabel
    (markedTowerNumericReturnedProfileSlotListing loop) frame.vertices names none frame.root
    (markedTowerReturnedArithmeticSingletonSlots loop.sing loop.sigma loop.children.length)
    (markedTowerReturnedArithmeticChildSlots loop.sing loop.sigma loop.children.length)
    (markedTowerPhysicalSingletonSlots frame marks) (markedTowerPhysicalChildSlots frame)
    (some (some none)) ((some fresh).map frame.owner) rfl
    (fun q => (marked_tower_returned_ENTIRE_arithmetic_slot_colors vertices header fresh marks different unmarked loop q).1)
    (fun q => (marked_tower_returned_ENTIRE_arithmetic_slot_colors vertices header fresh marks different unmarked loop q).2)
    returns graph
  have projected := congrArg markedTowerRefinedMOrbitKey full
  simp only [Option.map_some] at projected
  rw [marked_tower_original_refined_M_ENTIRE_physical_coordinate,
    marked_tower_original_refined_M_ENTIRE_physical_coordinate] at projected
  exact projected

/-- Independent arithmetic rows, paired with native inputs on the common outer stock. -/
noncomputable def markedTowerReturnedArithmeticPairedChildren
    {plain count : Nat} (arithmetic : MarkedTowerNumericReturnedProfileLoop plain count)
    (graph : LevelMarkedFlatGraph (MarkedTowerNumericReturnedProfileSlot arithmetic) none
      (fun q => markedTowerReturnedArithmeticSingletonSlots arithmetic.sing arithmetic.sigma arithmetic.children.length q ∨
        markedTowerReturnedArithmeticChildSlots arithmetic.sing arithmetic.sigma arithmetic.children.length q)
      (some (some none))) : List (MarkedTowerNumericChildRow × (Nat × Bool)) :=
  (finListing arithmetic.children.length).elements.map (fun i =>
    let q : MarkedTowerNumericReturnedProfileSlot arithmetic := some (some (.inr (.inr i)))
    (markedTowerNumericReturnedProfileRow arithmetic i,
      (levelActualNonReturnDegree (markedTowerNumericReturnedProfileSlotListing arithmetic) graph.val (some (some none)) q,
        levelActualReturnShot graph.val (some (some none)) q)))

theorem marked_tower_returned_ENTIRE_arithmetic_outer_child_input
    (graph : LevelMarkedFlatGraph (MarkedTowerNumericReturnedProfileSlot loop) none
      (fun q => markedTowerReturnedArithmeticSingletonSlots loop.sing loop.sigma loop.children.length q ∨
        markedTowerReturnedArithmeticChildSlots loop.sing loop.sigma loop.children.length q) (some (some none)))
    (i : Fin loop.children.length) :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
    let names := markedTowerNumericReturnedEntrySlotLabels vertices header fresh marks different unmarked loop
    let physical := (markedTowerReturnedArithmeticOuterGraphLabels vertices header fresh marks different unmarked loop).forward graph
    let q : MarkedTowerNumericReturnedProfileSlot loop := some (some (.inr (.inr i)))
    (levelActualNonReturnDegree frame.vertices physical.val ((some fresh).map frame.owner) (names.forward q),
      levelActualReturnShot physical.val ((some fresh).map frame.owner) (names.forward q))=
    (levelActualNonReturnDegree (markedTowerNumericReturnedProfileSlotListing loop) graph.val (some (some none)) q,
      levelActualReturnShot graph.val (some (some none)) q) := by
  dsimp only
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
  let names := markedTowerNumericReturnedEntrySlotLabels vertices header fresh marks different unmarked loop
  let q : MarkedTowerNumericReturnedProfileSlot loop := some (some (.inr (.inr i)))
  have returns : (some (some none)).map names.forward=(some fresh).map frame.owner := by
    change some (names.forward (some none))=some (frame.owner fresh)
    exact congrArg some (congrArg names.forward
      (marked_tower_numeric_returned_ENTIRE_physical_owner_fresh vertices header fresh marks different unmarked loop).symm)
  have degree := level_actual_nonreturn_degree_iso (markedTowerNumericReturnedProfileSlotListing loop)
    frame.vertices (transportedRelationIso names graph.val) (some (some none)) q
  have shot := level_actual_return_shot_iso (transportedRelationIso names graph.val) (some (some none)) q
  change levelActualNonReturnDegree frame.vertices (transportedRelation names graph.val)
    ((some (some none)).map names.forward) (names.forward q)=_ at degree
  change levelActualReturnShot (transportedRelation names graph.val)
    ((some (some none)).map names.forward) (names.forward q)=_ at shot
  have movedDegree := congrArg (fun r => levelActualNonReturnDegree frame.vertices
    (transportedRelation names graph.val) r (names.forward q)) returns
  have movedShot := congrArg (fun r => levelActualReturnShot
    (transportedRelation names graph.val) r (names.forward q)) returns
  exact Prod.ext (movedDegree.symm.trans degree) (movedShot.symm.trans shot)

/-- Actual physical indexing and the independent arithmetic index have BOTH finite
label maps; each row moves with its own literal edge-derived input. -/
theorem marked_tower_returned_ENTIRE_arithmetic_indexed_pairs
    (graph : LevelMarkedFlatGraph (MarkedTowerNumericReturnedProfileSlot loop) none
      (fun q => markedTowerReturnedArithmeticSingletonSlots loop.sing loop.sigma loop.children.length q ∨
        markedTowerReturnedArithmeticChildSlots loop.sing loop.sigma loop.children.length q) (some (some none))) :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
    let physical := (markedTowerReturnedArithmeticOuterGraphLabels vertices header fresh marks different unmarked loop).forward graph
    (markedTowerActualMIndexedPairedChildren vertices frame marks fresh physical
      (markedTowerNumericReturnedChildIndexing vertices header fresh marks different unmarked loop)).Perm
    (markedTowerReturnedArithmeticPairedChildren loop graph) := by
  dsimp only
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
  let physical := (markedTowerReturnedArithmeticOuterGraphLabels vertices header fresh marks different unmarked loop).forward graph
  let indexing := markedTowerNumericReturnedChildIndexing vertices header fresh marks different unmarked loop
  have count : selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)=loop.children.length :=
    marked_tower_numeric_returned_ENTIRE_entry_shape_child_arity vertices header fresh marks different unmarked loop
  let read := fun i : Fin loop.children.length =>
    let q : MarkedTowerNumericReturnedProfileSlot loop := some (some (.inr (.inr i)))
    (markedTowerNumericReturnedProfileRow loop i,
      (levelActualNonReturnDegree (markedTowerNumericReturnedProfileSlotListing loop) graph.val (some (some none)) q,
        levelActualReturnShot graph.val (some (some none)) q))
  have reindex := (label_iso_listing_permutation
    (finListing (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))
    (finListing loop.children.length) (finLabelIso count)).map read
  apply List.Perm.trans (l₂ := (finListing (selectionSize frame.vertices.elements
    (markedTowerPhysicalChildSlots frame))).elements.map (fun i => read ((finLabelIso count).forward i)))
  · apply List.Perm.of_eq
    apply List.map_congr_left
    intro i _
    let j := (finLabelIso count).forward i
    have row := marked_tower_numeric_returned_ENTIRE_entry_shape_child_row_coordinates
      vertices header fresh marks different unmarked loop j
    have input := marked_tower_returned_ENTIRE_arithmetic_outer_child_input
      vertices header fresh marks different unmarked loop graph j
    exact Prod.ext row input
  · simpa only [List.map_map,Function.comp_def,markedTowerReturnedArithmeticPairedChildren,read] using reindex

abbrev MarkedTowerReturnedArithmeticOuterGraph (sing sigma j : Nat) :=
  LevelMarkedFlatGraph (MarkedTowerReturnedArithmeticOuterSlot sing sigma j) none
    (fun q => markedTowerReturnedArithmeticSingletonSlots sing sigma j q ∨
      markedTowerReturnedArithmeticChildSlots sing sigma j q) (some (some none))

noncomputable def markedTowerReturnedArithmeticOuterGraphListing (sing sigma j : Nat) :
    FiniteListing (MarkedTowerReturnedArithmeticOuterGraph sing sigma j) :=
  levelMarkedFlatGraphListing (markedTowerReturnedArithmeticOuterSlotListing sing sigma j) none
    (fun q => markedTowerReturnedArithmeticSingletonSlots sing sigma j q ∨
      markedTowerReturnedArithmeticChildSlots sing sigma j q) (some (some none))

noncomputable def markedTowerReturnedArithmeticOuterInputs (sing sigma j : Nat)
    (graph : MarkedTowerReturnedArithmeticOuterGraph sing sigma j) : List (Nat × Bool) :=
  (finListing j).elements.map (fun i =>
    let q : MarkedTowerReturnedArithmeticOuterSlot sing sigma j := some (some (.inr (.inr i)))
    (levelActualNonReturnDegree (markedTowerReturnedArithmeticOuterSlotListing sing sigma j)
        graph.val (some (some none)) q,
      levelActualReturnShot graph.val (some (some none)) q))

noncomputable def markedTowerReturnedArithmeticFixedRowParentDictionary
    (sing sigma j : Nat) (rows : List MarkedTowerNumericChildRow)
    (graph : MarkedTowerReturnedArithmeticOuterGraph sing sigma j)
    (depth : Nat) (childW : MarkedTowerRefinedWDictionaryTable) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  weightedTableCoalesce (weightedTableBind (markedTowerRefinedOwnSignatureDictionary depth
    (markedTowerOriginalRefinedMOrbitKey (markedTowerReturnedArithmeticOuterSlotListing sing sigma j)
      (markedTowerReturnedArithmeticSingletonSlots sing sigma j)
      (markedTowerReturnedArithmeticChildSlots sing sigma j) graph))
    (fun own => weightedTablePushforward (markedTowerRefinedChildrenMerge depth own)
      (markedTowerRefinedFixedRowChildrenFromW childW depth rows
        (markedTowerReturnedArithmeticOuterInputs sing sigma j graph) (markedTowerRefinedChildrenZero depth))))

theorem marked_tower_returned_ENTIRE_arithmetic_pair_rows
    {plain count : Nat} (arithmetic : MarkedTowerNumericReturnedProfileLoop plain count)
    (graph : MarkedTowerReturnedArithmeticOuterGraph arithmetic.sing arithmetic.sigma arithmetic.children.length) :
    (markedTowerReturnedArithmeticPairedChildren arithmetic graph).map Prod.fst=arithmetic.children := by
  simp only [markedTowerReturnedArithmeticPairedChildren,List.map_map,Function.comp_def]
  apply List.ext_getElem
  · simp only [List.length_map,fin_listing_length]
  · intro k first second
    simp only [finListing,List.getElem_map,List.getElem_finRange,Fin.val_cast,
      markedTowerNumericReturnedProfileRow]

theorem marked_tower_returned_ENTIRE_arithmetic_sorted_parent_literal_rows
    (graph : MarkedTowerReturnedArithmeticOuterGraph loop.sing loop.sigma loop.children.length)
    (depth : Nat) (childW : MarkedTowerRefinedWDictionaryTable)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
    let physical := (markedTowerReturnedArithmeticOuterGraphLabels vertices header fresh marks different unmarked loop).forward graph
    weightedTableObservation
      (markedTowerActualMSortedPhysicalParentDictionary vertices frame marks fresh physical depth childW) consume=
    weightedTableObservation (markedTowerReturnedArithmeticFixedRowParentDictionary
      loop.sing loop.sigma loop.children.length loop.children graph depth childW) consume := by
  dsimp only
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
  let physical := (markedTowerReturnedArithmeticOuterGraphLabels vertices header fresh marks different unmarked loop).forward graph
  let indexing := markedTowerNumericReturnedChildIndexing vertices header fresh marks different unmarked loop
  rw [marked_tower_actual_M_ENTIRE_sorted_parent_indexed_dictionary vertices frame marks fresh physical indexing,
    marked_tower_returned_ENTIRE_arithmetic_outer_M_key vertices header fresh marks different unmarked loop]
  rw [markedTowerReturnedArithmeticFixedRowParentDictionary,weighted_table_coalesce_observation,
    weighted_table_bind_observation]
  apply weighted_table_observation_congr
  intro own
  rw [weighted_table_pushforward_observation]
  have joined := marked_tower_refined_children_fixed_rows_ENTIRE_paired_permutation childW depth
    (marked_tower_returned_ENTIRE_arithmetic_indexed_pairs vertices header fresh marks different unmarked loop graph) []
    (fun added => consume (markedTowerRefinedChildrenMerge depth own added))
  rw [marked_tower_refined_children_direct_ENTIRE_empty,
    marked_tower_returned_ENTIRE_arithmetic_pair_rows] at joined
  simpa only [markedTowerReturnedArithmeticPairedChildren,List.map_map,Function.comp_def,
    markedTowerReturnedArithmeticOuterInputs,markedTowerNumericReturnedProfileSlotListing,
    markedTowerReturnedArithmeticOuterSlotListing] using joined

end LiteralArithmeticM

/-- The independent dynamic row stock retains its entire multiplicity under
simultaneous permutations; all size/color guards are preserved. -/
theorem marked_tower_refined_children_ENTIRE_dynamic_rows_permutation
    {first second : List MarkedTowerNumericChildRow} (same : first.Perm second) (j size proper : Nat) :
    first∈markedTowerNumericWChildRowIteration j size proper ↔
      second∈markedTowerNumericWChildRowIteration j size proper := by
  rw [marked_tower_numeric_W_ENTIRE_dynamic_child_rows_membership,
    marked_tower_numeric_W_ENTIRE_dynamic_child_rows_membership]
  have sizes := permutation_sum_nat (same.map (fun row => row.1))
  have marks := permutation_sum_nat (same.map (fun row => row.2.1))
  rw [same.length_eq,sizes,marks]
  exact and_congr_right (fun _ => and_congr_right (fun _ => and_congr_right (fun _ =>
    ⟨fun valid row hit => valid row (same.mem_iff.mpr hit),
      fun valid row hit => valid row (same.mem_iff.mp hit)⟩)))

section ArithmeticRowOuterCensus
variable {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
variable (different : fresh≠header) (unmarked : ¬marks fresh)
variable (loop : MarkedTowerNumericReturnedProfileLoop
  (markedTowerNumericProperColorPool vertices header marks false).elements.length
  (markedTowerNumericProperColorPool vertices header marks true).elements.length)

theorem marked_tower_returned_ENTIRE_arithmetic_remaining_pools (color : Bool) :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
    (loop.children.map (fun row => if color then row.2.1 else row.1-row.2.1)).sum=
      (markedTowerPhysicalLabelPool vertices frame marks color).elements.length-
        markedTowerPhysicalOwnColorCount vertices frame marks color := by
  dsimp only
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
  let indexing := markedTowerNumericReturnedChildIndexing vertices header fresh marks different unmarked loop
  have pools := marked_tower_physical_ENTIRE_ordered_child_remaining_pool_sum vertices frame marks indexing color
  rw [marked_tower_physical_ENTIRE_ordered_numeric_child_color_rows,
    marked_tower_numeric_returned_ENTIRE_original_ordered_child_rows] at pools
  exact pools

/-- The entire independently enumerated arithmetic row uses one original outer
stock depending only on sing/sigma/J. FULL-key fibers, physical names, canonical
fat rosters and simultaneous sorting have all been removed through genuine maps.
Every complete output weight and repeated child occurrence is retained. -/
theorem marked_tower_returned_ENTIRE_arithmetic_row_literal_outer_census
    (depth : Nat) (childW : MarkedTowerRefinedWDictionaryTable)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    let free := (loop.children.map (fun row => row.1-row.2.1)).sum
    let proper := (loop.children.map (fun row => row.2.1)).sum
    weightedTableObservation (markedTowerReturnedArithmeticWholeOutputRowDictionary
      vertices header fresh marks different unmarked loop depth childW) consume=
    if loop.children∈markedTowerNumericWChildRowIteration loop.children.length (free+proper) proper then
      ((markedTowerReturnedArithmeticFreshOwnFactor loop *
        markedTowerRefinedOrderedChildLabelProduct loop.children free proper : Nat) : Int) *
      ((markedTowerReturnedArithmeticOuterGraphListing loop.sing loop.sigma loop.children.length).elements.map
        (fun graph => weightedTableObservation (markedTowerReturnedArithmeticFixedRowParentDictionary
          loop.sing loop.sigma loop.children.length loop.children graph depth childW) consume)).sum
    else 0 := by
  dsimp only
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
  let indexing := markedTowerNumericReturnedChildIndexing vertices header fresh marks different unmarked loop
  let free := (loop.children.map (fun row => row.1-row.2.1)).sum
  let proper := (loop.children.map (fun row => row.2.1)).sum
  have poolFree : free=(markedTowerPhysicalLabelPool vertices frame marks false).elements.length-
      markedTowerPhysicalOwnColorCount vertices frame marks false :=
    marked_tower_returned_ENTIRE_arithmetic_remaining_pools vertices header fresh marks different unmarked loop false
  have poolProper : proper=(markedTowerPhysicalLabelPool vertices frame marks true).elements.length-
      markedTowerPhysicalOwnColorCount vertices frame marks true :=
    marked_tower_returned_ENTIRE_arithmetic_remaining_pools vertices header fresh marks different unmarked loop true
  have arity : selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)=loop.children.length :=
    marked_tower_numeric_returned_ENTIRE_entry_shape_child_arity vertices header fresh marks different unmarked loop
  let coefficient := ((markedTowerReturnedArithmeticFreshOwnFactor loop *
    markedTowerRefinedOrderedChildLabelProduct loop.children free proper : Nat) : Int)
  have each (outer : MarkedTowerPhysicalNativeOuter frame marks ((some fresh).map frame.owner)) :
      weightedTableObservation
        (if (markedTowerActualMSortedPairedChildren vertices frame marks fresh outer).map Prod.fst∈
            markedTowerNumericWChildRowIteration
              (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))
              ((markedTowerPhysicalLabelPool vertices frame marks false).elements.length-
                markedTowerPhysicalOwnColorCount vertices frame marks false+
                ((markedTowerPhysicalLabelPool vertices frame marks true).elements.length-
                  markedTowerPhysicalOwnColorCount vertices frame marks true))
              ((markedTowerPhysicalLabelPool vertices frame marks true).elements.length-
                markedTowerPhysicalOwnColorCount vertices frame marks true)
        then weightedTableScale ((markedTowerReturnedArithmeticFreshOwnFactor loop *
          markedTowerRefinedOrderedChildLabelProduct
            ((markedTowerActualMSortedPairedChildren vertices frame marks fresh outer).map Prod.fst)
            ((markedTowerPhysicalLabelPool vertices frame marks false).elements.length-
              markedTowerPhysicalOwnColorCount vertices frame marks false)
            ((markedTowerPhysicalLabelPool vertices frame marks true).elements.length-
              markedTowerPhysicalOwnColorCount vertices frame marks true) : Nat) : Int)
          (markedTowerActualMSortedPhysicalParentDictionary vertices frame marks fresh outer depth childW)
        else []) consume=
      if loop.children∈markedTowerNumericWChildRowIteration loop.children.length (free+proper) proper then
        coefficient*weightedTableObservation
          (markedTowerActualMSortedPhysicalParentDictionary vertices frame marks fresh outer depth childW) consume
      else 0 := by
    have perm := marked_tower_actual_M_sorted_rows_ENTIRE_physical_indexing vertices frame marks fresh outer indexing
    rw [marked_tower_numeric_returned_ENTIRE_original_ordered_child_rows] at perm
    have plainSum := (permutation_sum_nat (perm.map (fun row => row.1-row.2.1))).trans poolFree
    have markSum := (permutation_sum_nat (perm.map (fun row => row.2.1))).trans poolProper
    have factors := marked_tower_refined_children_ENTIRE_ordered_label_permutation perm _ _ plainSum markSum
    have support := marked_tower_refined_children_ENTIRE_dynamic_rows_permutation perm
      (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))
      ((markedTowerPhysicalLabelPool vertices frame marks false).elements.length-
        markedTowerPhysicalOwnColorCount vertices frame marks false+
        ((markedTowerPhysicalLabelPool vertices frame marks true).elements.length-
          markedTowerPhysicalOwnColorCount vertices frame marks true))
      ((markedTowerPhysicalLabelPool vertices frame marks true).elements.length-
        markedTowerPhysicalOwnColorCount vertices frame marks true)
    rw [factors]
    rw [←poolFree,←poolProper,arity] at support ⊢
    by_cases hit : loop.children∈markedTowerNumericWChildRowIteration loop.children.length (free+proper) proper
    · rw [ite_eq_left (support.mpr hit),ite_eq_left hit,weighted_table_scale_observation]
    · rw [ite_eq_right (fun h => hit (support.mp h)),ite_eq_right hit]
      rfl
  let weight := fun (outer : MarkedTowerPhysicalNativeOuter frame marks ((some fresh).map frame.owner)) =>
    if loop.children∈markedTowerNumericWChildRowIteration loop.children.length (free+proper) proper then
      coefficient*weightedTableObservation
        (markedTowerActualMSortedPhysicalParentDictionary vertices frame marks fresh outer depth childW) consume
    else 0
  have collapsed : weightedTableObservation (markedTowerReturnedArithmeticWholeOutputRowDictionary
      vertices header fresh marks different unmarked loop depth childW) consume=
      ((levelMarkedFlatGraphListing frame.vertices frame.root
        (fun q => markedTowerPhysicalSingletonSlots frame marks q ∨ markedTowerPhysicalChildSlots frame q)
        ((some fresh).map frame.owner)).elements.map weight).sum := by
    rw [markedTowerReturnedArithmeticWholeOutputRowDictionary,weighted_table_coalesce_observation]
    simp only [weighted_table_ENTIRE_flat_map_observation]
    apply Eq.trans ?_ (marked_tower_returned_ENTIRE_outer_FULL_key_partition frame marks (some fresh) indexing weight)
    apply congrArg List.sum
    apply List.map_congr_left
    intro key _
    apply congrArg List.sum
    apply List.map_congr_left
    intro outer _
    exact each outer.val
  rw [collapsed]
  dsimp only [weight]
  change _ = if loop.children∈markedTowerNumericWChildRowIteration loop.children.length (free+proper) proper then
    coefficient*((markedTowerReturnedArithmeticOuterGraphListing loop.sing loop.sigma loop.children.length).elements.map
      (fun graph => weightedTableObservation (markedTowerReturnedArithmeticFixedRowParentDictionary
        loop.sing loop.sigma loop.children.length loop.children graph depth childW) consume)).sum else 0
  by_cases hit : loop.children∈markedTowerNumericWChildRowIteration loop.children.length (free+proper) proper
  · simp only [hit,ite_true]
    rw [sum_map_mul_left_integer]
    apply congrArg (fun n => coefficient*n)
    apply Eq.symm
    apply weighted_sum_relabel_integer _ _
      (markedTowerReturnedArithmeticOuterGraphLabels vertices header fresh marks different unmarked loop)
    intro graph
    exact (marked_tower_returned_ENTIRE_arithmetic_sorted_parent_literal_rows
      vertices header fresh marks different unmarked loop graph depth childW consume).symm
  · simp only [hit,ite_false]
    have zero {A : Type} (xs : List A) : (xs.map (fun _ => (0 : Int))).sum=0 := by
      induction xs with
      | nil => rfl
      | cons a xs ih => simp only [List.map_cons,List.sum_cons,ih,Int.zero_add]
    exact zero _

end ArithmeticRowOuterCensus
/-- Position relabeling of entire row words; both inverses are literal coordinate inverses. -/
def markedTowerChildRowWordLabels {A : Type} {n m : Nat} (labels : LabelIso (Fin n) (Fin m)) :
    LabelIso (FixedLengthWord A n) (FixedLengthWord A m) where
  forward rows := ⟨(finListing m).elements.map
    (fun j => rows.val[(labels.backward j).val]'(by rw [rows.property]; exact (labels.backward j).isLt)), by
      simp only [List.length_map,fin_listing_length]⟩
  backward rows := ⟨(finListing n).elements.map
    (fun i => rows.val[(labels.forward i).val]'(by rw [rows.property]; exact (labels.forward i).isLt)), by
      simp only [List.length_map,fin_listing_length]⟩
  left_inverse rows := by
    apply Subtype.ext
    apply List.ext_getElem
    · simp only [List.length_map,fin_listing_length,rows.property]
    · intro k first second
      simp only [List.getElem_map,finListing,List.getElem_finRange,Fin.cast_mk,Fin.eta,labels.left_inverse]
  right_inverse rows := by
    apply Subtype.ext
    apply List.ext_getElem
    · simp only [List.length_map,fin_listing_length,rows.property]
    · intro k first second
      simp only [List.getElem_map,finListing,List.getElem_finRange,Fin.cast_mk,Fin.eta,labels.right_inverse]

theorem marked_tower_child_row_word_ENTIRE_index_coordinates
    {A : Type} {n : Nat} (rows : FixedLengthWord A n) :
    (finListing n).elements.map
      (fun i => rows.val[i.val]'(by rw [rows.property]; exact i.isLt))=rows.val := by
  apply List.ext_getElem
  · simp only [List.length_map,fin_listing_length,rows.property]
  · intro k first second
    simp only [List.getElem_map,finListing,List.getElem_finRange,Fin.val_cast]

theorem marked_tower_child_row_word_ENTIRE_reindex_permutation
    {A : Type} {n m : Nat} (labels : LabelIso (Fin n) (Fin m)) (rows : FixedLengthWord A n) :
    rows.val.Perm ((markedTowerChildRowWordLabels labels).forward rows).val := by
  have reindex := (label_iso_listing_permutation (finListing m) (finListing n) labels.symm).map
    (fun i => rows.val[i.val]'(by rw [rows.property]; exact i.isLt))
  simp only [List.map_map,Function.comp_def,LabelIso.symm,
    marked_tower_child_row_word_ENTIRE_index_coordinates rows] at reindex
  exact reindex.symm

/-- Equal full input words have a color-preserving bijection of positions,
including repeated inputs. Rank is used only within an equal-input bucket. -/
noncomputable def markedTowerChildInputPositionLabels
    {first second : List (Nat × Bool)} (same : first.Perm second) :
    ColoredLabelIso
      (fun i : Fin first.length => first[i.val])
      (fun j : Fin second.length => second[j.val]) := by
  apply nativeEqualTagLabels (finListing first.length) (finListing second.length)
  intro color
  have bucket (inputs : List (Nat × Bool)) :
      ((finListing inputs.length).elements.filter
        (fun i => decide (inputs[i.val]=color))).length=
      (inputs.filter (fun input => decide (input=color))).length := by
    have coords := marked_tower_child_row_word_ENTIRE_index_coordinates
      (⟨inputs,rfl⟩ : FixedLengthWord (Nat × Bool) inputs.length)
    have counted := congrArg (fun xs => (xs.filter (fun input => decide (input=color))).length) coords
    rw [List.filter_map,List.length_map] at counted
    exact counted
  exact (bucket first).trans ((same.filter (fun input => decide (input=color))).length_eq.trans (bucket second).symm)

/-- A child row and its input use the SAME position bijection. -/
theorem marked_tower_child_row_word_ENTIRE_paired_coordinates
    {first second : List (Nat × Bool)}
    (labels : ColoredLabelIso (fun i : Fin first.length => first[i.val])
      (fun j : Fin second.length => second[j.val]))
    (rows : FixedLengthWord MarkedTowerNumericChildRow first.length) :
    ((finListing first.length).elements.map
      (fun i => (rows.val[i.val]'(by rw [rows.property]; exact i.isLt),first[i.val]))).Perm
    ((finListing second.length).elements.map
      (fun j => (((markedTowerChildRowWordLabels labels.val).forward rows).val[j.val]'(by
        rw [((markedTowerChildRowWordLabels labels.val).forward rows).property]; exact j.isLt),second[j.val]))) := by
  let next := (markedTowerChildRowWordLabels labels.val).forward rows
  let read := fun j : Fin second.length =>
    (next.val[j.val]'(by rw [next.property]; exact j.isLt),second[j.val])
  have reindex := (label_iso_listing_permutation (finListing first.length)
    (finListing second.length) labels.val).map read
  apply List.Perm.trans (l₂ := ((finListing first.length).elements.map labels.val.forward).map read)
  · apply List.Perm.of_eq
    simp only [List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro i _
    apply Prod.ext
    · simp only [read,next,markedTowerChildRowWordLabels,List.getElem_map,
        finListing,List.getElem_finRange,Fin.cast_mk,Fin.eta,labels.val.left_inverse]
    · exact (labels.property i).symm
  · exact reindex

abbrev MarkedTowerChildDynamicRowStock (j size proper : Nat) :=
  {rows : FixedLengthWord MarkedTowerNumericChildRow j //
    rows.val∈markedTowerNumericWChildRowIteration j size proper}

noncomputable def markedTowerChildDynamicRowStockListing (j size proper : Nat) :
    FiniteListing (MarkedTowerChildDynamicRowStock j size proper) where
  elements := (markedTowerNumericWChildRowIteration j size proper).attach.map (fun rows =>
    ⟨⟨rows.val,((marked_tower_numeric_W_ENTIRE_dynamic_child_rows_membership j size proper rows.val).mp rows.property).1⟩,
      rows.property⟩)
  nodup := by
    have attached : (markedTowerNumericWChildRowIteration j size proper).attach.Nodup := by
      have mapped : ((markedTowerNumericWChildRowIteration j size proper).attach.map Subtype.val).Nodup := by
        rw [List.attach_map_subtype_val]
        exact marked_tower_numeric_W_ENTIRE_dynamic_child_rows_nodup j size proper
      exact List.Pairwise.of_map Subtype.val
        (fun a b different same => different (congrArg Subtype.val same)) mapped
    apply nodup_map_on attached
    intro a _ b _ same
    exact Subtype.ext (congrArg (fun rows : MarkedTowerChildDynamicRowStock j size proper => rows.val.val) same)
  complete rows := List.mem_map.mpr ⟨⟨rows.val.val,rows.property⟩,List.mem_attach _ _,rfl⟩

noncomputable def markedTowerChildDynamicRowPositionLabels
    {n m : Nat} (labels : LabelIso (Fin n) (Fin m)) (size proper : Nat) :
    LabelIso (MarkedTowerChildDynamicRowStock n size proper) (MarkedTowerChildDynamicRowStock m size proper) := by
  apply markedSubtypeLabels (markedTowerChildRowWordLabels labels)
  intro rows
  have dims := bijection_listing_length (finListing n) (finListing m)
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [fin_listing_length,fin_listing_length] at dims
  have perm := marked_tower_child_row_word_ENTIRE_reindex_permutation labels rows
  change ((markedTowerChildRowWordLabels labels).forward rows).val∈
      markedTowerNumericWChildRowIteration m size proper ↔
    rows.val∈markedTowerNumericWChildRowIteration n size proper
  have schedules := congrArg (fun j => markedTowerNumericWChildRowIteration j size proper) dims
  rw [←schedules]
  exact (marked_tower_refined_children_ENTIRE_dynamic_rows_permutation perm n size proper).symm

theorem marked_tower_child_dynamic_row_stock_ENTIRE_sum (j size proper : Nat)
    (weight : List MarkedTowerNumericChildRow → Int) :
    ((markedTowerChildDynamicRowStockListing j size proper).elements.map (fun rows => weight rows.val.val)).sum=
    ((markedTowerNumericWChildRowIteration j size proper).map weight).sum := by
  simp only [markedTowerChildDynamicRowStockListing,List.map_map,Function.comp_def]
  simpa only [List.map_map,Function.comp_def] using congrArg (fun xs => (xs.map weight).sum)
    (List.attach_map_subtype_val (markedTowerNumericWChildRowIteration j size proper))

/-- A complete dynamic row consumes exactly the two remaining physical colors. -/
theorem marked_tower_child_dynamic_rows_ENTIRE_color_pools
    (j size proper free : Nat) (exhaust : size=free+proper)
    (rows : MarkedTowerChildDynamicRowStock j size proper) :
    (rows.val.val.map (fun row => row.1-row.2.1)).sum=free ∧
      (rows.val.val.map (fun row => row.2.1)).sum=proper := by
  have valid := (marked_tower_numeric_W_ENTIRE_dynamic_child_rows_membership j size proper rows.val.val).mp rows.property
  have split (word : List MarkedTowerNumericChildRow)
      (bounds : ∀ row∈word,row.2.1≤row.1) :
      (word.map (fun row => row.1-row.2.1)).sum+(word.map (fun row => row.2.1)).sum=
        (word.map (fun row => row.1)).sum := by
    induction word with
    | nil => rfl
    | cons row rest ih =>
      have first := bounds row List.mem_cons_self
      have tail := ih (fun r member => bounds r (List.mem_cons_of_mem row member))
      simp only [List.map_cons,List.sum_cons]
      omega
  have totals := split rows.val.val (fun row member => (valid.2.2.2 row member).2.2)
  exact ⟨by omega,valid.2.2.1⟩

/-- The complete child DP is invariant under a permutation of its actual input
word. Rows, both successive color pools and every complete signed output travel
through the same position bijection, including repeated input/row occurrences. -/
theorem marked_tower_refined_children_DP_ENTIRE_input_permutation
    (childW : MarkedTowerRefinedWDictionaryTable) (depth : Nat)
    {first second : List (Nat × Bool)} (same : first.Perm second)
    (size proper free : Nat) (exhaust : size=free+proper)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedChildrenDictionary childW depth first size proper free) consume=
      weightedTableObservation (markedTowerRefinedChildrenDictionary childW depth second size proper free) consume := by
  rw [marked_tower_refined_children_DP_ENTIRE_ordered_row_census,
    marked_tower_refined_children_DP_ENTIRE_ordered_row_census]
  rw [←marked_tower_child_dynamic_row_stock_ENTIRE_sum first.length size proper,
    ←marked_tower_child_dynamic_row_stock_ENTIRE_sum second.length size proper]
  let positions := markedTowerChildInputPositionLabels same
  let labels := markedTowerChildDynamicRowPositionLabels positions.val size proper
  apply weighted_sum_relabel_integer
    (markedTowerChildDynamicRowStockListing first.length size proper)
    (markedTowerChildDynamicRowStockListing second.length size proper) labels
  intro rows
  have perm := marked_tower_child_row_word_ENTIRE_reindex_permutation positions.val rows.val
  have pools := marked_tower_child_dynamic_rows_ENTIRE_color_pools first.length size proper free exhaust rows
  have coefficient := marked_tower_refined_children_ENTIRE_ordered_label_permutation perm free proper pools.1 pools.2
  change markedTowerRefinedOrderedChildLabelProduct rows.val.val free proper=_ at coefficient
  change ((markedTowerRefinedOrderedChildLabelProduct rows.val.val free proper : Nat) : Int)*_=
    ((markedTowerRefinedOrderedChildLabelProduct ((markedTowerChildRowWordLabels positions.val).forward rows.val).val free proper : Nat) : Int)*_
  rw [coefficient]
  congr 1
  change weightedTableObservation (markedTowerRefinedFixedRowChildrenFromW childW depth rows.val.val first
    (markedTowerRefinedChildrenZero depth)) consume=
    weightedTableObservation (markedTowerRefinedFixedRowChildrenFromW childW depth
      ((markedTowerChildRowWordLabels positions.val).forward rows.val).val second
      (markedTowerRefinedChildrenZero depth)) consume
  have paired := marked_tower_refined_children_fixed_rows_ENTIRE_paired_permutation childW depth
    (marked_tower_child_row_word_ENTIRE_paired_coordinates positions rows.val) [] consume
  have firstCoordinates := marked_tower_child_row_word_ENTIRE_index_coordinates
    (⟨first,rfl⟩ : FixedLengthWord (Nat × Bool) first.length)
  have secondCoordinates := marked_tower_child_row_word_ENTIRE_index_coordinates
    (⟨second,rfl⟩ : FixedLengthWord (Nat × Bool) second.length)
  simpa only [List.map_map,Function.comp_def,marked_tower_child_row_word_ENTIRE_index_coordinates,
    firstCoordinates,secondCoordinates,marked_tower_refined_children_direct_ENTIRE_empty] using paired

/-- The independent raw quotient stock in its literal root/fresh/three-color order. -/
theorem marked_tower_returned_ENTIRE_arithmetic_outer_slot_word (sing sigma j : Nat) :
    (markedTowerReturnedArithmeticOuterSlotListing sing sigma j).elements=
      [none,some none] ++
      (finListing sing).elements.map (fun i => some (some (.inl i))) ++
      (finListing sigma).elements.map (fun i => some (some (.inr (.inl i)))) ++
      (finListing j).elements.map (fun i => some (some (.inr (.inr i)))) := by
  have optionWord {A : Type} (listing : FiniteListing A) :
      (optionListing listing).elements=none::listing.elements.map some := by
    change uniqueList (none::listing.elements.map some)=_
    apply uniqueList_eq_of_nodup
    apply List.nodup_cons.mpr
    refine ⟨by simp,?_⟩
    exact nodup_map_on listing.nodup (fun _ _ _ _ same => Option.some.inj same)
  simp only [markedTowerReturnedArithmeticOuterSlotListing,optionWord,sumListing,List.map_cons,
    List.map_append,List.map_map,Function.comp_def,List.cons_append,List.nil_append,List.append_assoc]

/-- Exact dimensions and color populations of the same independent raw M stock. -/
theorem marked_tower_returned_ENTIRE_arithmetic_outer_dimensions (sing sigma j : Nat) :
    (markedTowerReturnedArithmeticOuterSlotListing sing sigma j).elements.length-1=sing+sigma+j+1 ∧
    selectionSize (markedTowerReturnedArithmeticOuterSlotListing sing sigma j).elements
      (markedTowerReturnedArithmeticSingletonSlots sing sigma j)=sigma ∧
    selectionSize (markedTowerReturnedArithmeticOuterSlotListing sing sigma j).elements
      (markedTowerReturnedArithmeticChildSlots sing sigma j)=j := by
  constructor
  · rw [marked_tower_returned_ENTIRE_arithmetic_outer_slot_word]
    simp only [List.length_append,List.length_cons,List.length_nil,List.length_map,fin_listing_length]
    omega
  · simp only [selectionSize]
    rw [marked_tower_returned_ENTIRE_arithmetic_outer_slot_word]
    have keep {A : Type} (xs : List A) : xs.filter (fun _ => true)=xs :=
      List.filter_eq_self.mpr (fun _ _ => rfl)
    have drop {A : Type} (xs : List A) : xs.filter (fun _ => false)=[] :=
      List.filter_eq_nil_iff.mpr (fun _ _ => Bool.false_ne_true)
    simp only [List.filter_append,List.filter_map,List.filter_cons,Function.comp_def,
      markedTowerReturnedArithmeticSingletonSlots,markedTowerReturnedArithmeticChildSlots,
      decide_true,decide_false,ite_false,Bool.false_eq_true,keep,drop,List.filter_nil,
      List.map_nil,List.length_map,List.length_nil,List.length_append,fin_listing_length,
      Nat.zero_add,Nat.add_zero]
    trivial

theorem marked_tower_returned_ENTIRE_arithmetic_outer_colors (sing sigma j : Nat) :
    LevelSlotColorSpec (none : MarkedTowerReturnedArithmeticOuterSlot sing sigma j)
      (markedTowerReturnedArithmeticSingletonSlots sing sigma j)
      (markedTowerReturnedArithmeticChildSlots sing sigma j) (some (some none)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro q hit; cases q <;> simp_all [markedTowerReturnedArithmeticSingletonSlots]
  · intro q hit; cases q <;> simp_all [markedTowerReturnedArithmeticChildSlots]
  · intro q hit
    cases q with
    | none => cases hit
    | some q =>
      cases q with
      | none => cases hit
      | some q =>
        cases q with
        | inl i => cases hit
        | inr q => cases q <;> simp_all [markedTowerReturnedArithmeticSingletonSlots,markedTowerReturnedArithmeticChildSlots]
  · intro r same
    cases same
    simp [markedTowerReturnedArithmeticSingletonSlots,markedTowerReturnedArithmeticChildSlots]

/-- The unsorted actual Fin-J inputs are exactly the literal full M child word
up to its proved sort. Repeated degree/return inputs remain separate positions. -/
theorem marked_tower_returned_ENTIRE_arithmetic_outer_child_schedule
    (sing sigma j : Nat) (graph : MarkedTowerReturnedArithmeticOuterGraph sing sigma j) :
    (markedTowerReturnedArithmeticOuterInputs sing sigma j graph).Perm
      (markedTowerOriginalRefinedMOrbitKey (markedTowerReturnedArithmeticOuterSlotListing sing sigma j)
        (markedTowerReturnedArithmeticSingletonSlots sing sigma j)
        (markedTowerReturnedArithmeticChildSlots sing sigma j) graph).2.1 := by
  change (markedTowerReturnedArithmeticOuterInputs sing sigma j graph).Perm
    (markedTowerFlatRefinedChildWord (markedTowerReturnedArithmeticOuterSlotListing sing sigma j)
      graph.val none (markedTowerReturnedArithmeticChildSlots sing sigma j) (some (some none)))
  unfold markedTowerFlatRefinedChildWord
  refine List.Perm.trans ?_ (List.mergeSort_perm _ _).symm
  apply List.Perm.of_eq
  unfold markedTowerReturnedArithmeticOuterInputs
  rw [marked_tower_returned_ENTIRE_arithmetic_outer_slot_word]
  have keep {A : Type} (xs : List A) : xs.filter (fun _ => true)=xs :=
    List.filter_eq_self.mpr (fun _ _ => rfl)
  have drop {A : Type} (xs : List A) : xs.filter (fun _ => false)=[] :=
    List.filter_eq_nil_iff.mpr (fun _ _ => Bool.false_ne_true)
  simp only [List.filter_append,List.filter_map,List.filter_cons,Function.comp_def,
    markedTowerReturnedArithmeticChildSlots]
  simp only [false_and,true_and,decide_false,
    ite_false,Bool.false_eq_true,drop,List.filter_nil,List.map_nil,List.nil_append,
    List.map_map,Function.comp_def]
  rw [List.filter_eq_self.mpr (fun _ _ => decide_eq_true (by intro same; cases same))]

/-- Bind the literal own dictionary to the complete child DP before regrouping.
Every signed own/output weight is retained through the ordered-row exchange. -/
theorem marked_tower_refined_parent_DP_ENTIRE_ordered_row_census
    (ownTable : FiniteWeightedTable MarkedTowerRefinedSourceSignature)
    (childW : MarkedTowerRefinedWDictionaryTable) (depth : Nat) (inputs : List (Nat × Bool))
    (size proper free : Nat) (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (weightedTableBind ownTable (fun own =>
      weightedTablePushforward (markedTowerRefinedChildrenMerge depth own)
        (markedTowerRefinedChildrenDictionary childW depth inputs size proper free))) consume=
    ((markedTowerNumericWChildRowIteration inputs.length size proper).map (fun rows =>
      (markedTowerRefinedOrderedChildLabelProduct rows free proper : Int)*
        weightedTableObservation (weightedTableBind ownTable (fun own =>
          weightedTablePushforward (markedTowerRefinedChildrenMerge depth own)
            (markedTowerRefinedFixedRowChildrenFromW childW depth rows inputs
              (markedTowerRefinedChildrenZero depth)))) consume)).sum := by
  simp only [weighted_table_bind_observation,weighted_table_pushforward_observation,
    marked_tower_refined_children_DP_ENTIRE_ordered_row_census]
  simp only [weightedTableObservation,←sum_map_mul_left_integer]
  rw [sum_map_exchange_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro rows _
  apply congrArg List.sum
  apply List.map_congr_left
  intro own _
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry _
  ac_rfl

/-- The genuine cached M numerator is the complete independent arithmetic-row
and original raw outer-graph census, with both physical color pools and ALL
full output keys. The sorted native M schedule is discharged by the actual
position bijection; no shape/grammar assumption is supplied. -/
theorem marked_tower_refined_M_children_numerator_ENTIRE_literal_arithmetic_rows
    (sing sigma j depth size proper free : Nat) (exhaust : size=free+proper)
    (childW : MarkedTowerRefinedWDictionaryTable)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedMChildrenNumerator childW
      (sing+sigma+j+1) j sigma depth size proper free cache) consume=
    ((markedTowerNumericWChildRowIteration j size proper).map (fun rows =>
      (markedTowerRefinedOrderedChildLabelProduct rows free proper : Int)*
        ((markedTowerReturnedArithmeticOuterGraphListing sing sigma j).elements.map (fun graph =>
          weightedTableObservation (markedTowerReturnedArithmeticFixedRowParentDictionary
            sing sigma j rows graph depth childW) consume)).sum)).sum := by
  let vertices := markedTowerReturnedArithmeticOuterSlotListing sing sigma j
  let marks := markedTowerReturnedArithmeticSingletonSlots sing sigma j
  let children := markedTowerReturnedArithmeticChildSlots sing sigma j
  let parent := fun key : MarkedTowerRefinedMOrbitKey => weightedTableBind
    (markedTowerRefinedOwnSignatureDictionary depth key) (fun own =>
      weightedTablePushforward (markedTowerRefinedChildrenMerge depth own)
        (markedTowerRefinedChildrenDictionary childW depth key.2.1 size proper free))
  have native := (marked_tower_refined_M_orbit_cached_ENTIRE_physical_consumer vertices
    (marked_tower_returned_ENTIRE_arithmetic_outer_colors sing sigma j) cache valid
    (fun key => weightedTableObservation (parent key) consume)).1
  have dims := marked_tower_returned_ENTIRE_arithmetic_outer_dimensions sing sigma j
  change weightedTableObservation (markedTowerRefinedMOrbitCached
    (vertices.elements.length-1) (selectionSize vertices.elements children)
    (selectionSize vertices.elements marks) cache).1
    (fun key => weightedTableObservation (parent key) consume)=_ at native
  rw [dims.1,dims.2.1,dims.2.2] at native
  rw [markedTowerRefinedMChildrenNumerator,weighted_table_coalesce_observation,
    weighted_table_bind_observation]
  refine native.trans ?_
  have each (graph : MarkedTowerReturnedArithmeticOuterGraph sing sigma j) :
      weightedTableObservation (parent (markedTowerOriginalRefinedMOrbitKey vertices marks children graph)) consume=
      ((markedTowerNumericWChildRowIteration j size proper).map (fun rows =>
        (markedTowerRefinedOrderedChildLabelProduct rows free proper : Int)*
          weightedTableObservation (markedTowerReturnedArithmeticFixedRowParentDictionary
            sing sigma j rows graph depth childW) consume)).sum := by
    let inputs := markedTowerReturnedArithmeticOuterInputs sing sigma j graph
    have arity : inputs.length=j := by
      simp only [inputs,markedTowerReturnedArithmeticOuterInputs,List.length_map,fin_listing_length]
    have sorted := marked_tower_returned_ENTIRE_arithmetic_outer_child_schedule sing sigma j graph
    have joined : weightedTableObservation (parent (markedTowerOriginalRefinedMOrbitKey vertices marks children graph)) consume=
        weightedTableObservation (weightedTableBind
          (markedTowerRefinedOwnSignatureDictionary depth (markedTowerOriginalRefinedMOrbitKey vertices marks children graph))
          (fun own => weightedTablePushforward (markedTowerRefinedChildrenMerge depth own)
            (markedTowerRefinedChildrenDictionary childW depth inputs size proper free))) consume := by
      simp only [parent,weighted_table_bind_observation,weighted_table_pushforward_observation]
      apply weighted_table_observation_congr
      intro own
      exact (marked_tower_refined_children_DP_ENTIRE_input_permutation childW depth sorted
        size proper free exhaust _).symm
    refine joined.trans ?_
    rw [marked_tower_refined_parent_DP_ENTIRE_ordered_row_census,arity]
    simp only [markedTowerReturnedArithmeticFixedRowParentDictionary,weighted_table_coalesce_observation]
    rfl
  have expanded := congrArg List.sum (List.map_congr_left
    (l := (markedTowerReturnedArithmeticOuterGraphListing sing sigma j).elements)
    (fun graph _ => each graph))
  refine expanded.trans ?_
  rw [sum_map_exchange_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro rows _
  exact sum_map_mul_left_integer _ _ _

end ReducibleFlow.Formal


/-! FR566: guarded arithmetic row stock to entire original graph/cached M recurrence. -/

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- One zero child W population annihilates the complete ordered convolution,
including all signed output collisions. -/
theorem marked_tower_refined_fixed_rows_ENTIRE_zero_child
    (childW : MarkedTowerRefinedWDictionaryTable) (depth : Nat)
    (rows : List MarkedTowerNumericChildRow)
    (zero : ∃ row∈rows,∀ observe,weightedTableObservation
      (childW row.1 row.2.1 row.2.2 (depth+1)) observe=0)
    (inputs : List (Nat×Bool)) (acc : MarkedTowerRefinedSourceSignature)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation
      (markedTowerRefinedFixedRowChildrenFromW childW depth rows inputs acc) consume=0 := by
  induction rows generalizing inputs acc with
  | nil => obtain ⟨row,member,_⟩ := zero; cases member
  | cons row rows ih =>
    rw [markedTowerRefinedFixedRowChildrenFromW,weighted_table_coalesce_observation,
      weighted_table_bind_observation]
    obtain ⟨bad,member,empty⟩ := zero
    rcases List.mem_cons.mp member with same | member
    · subst bad
      rw [markedTowerRefinedChildrenRowOptions,marked_tower_refined_child_options_ENTIRE_consumer]
      exact empty _
    · rw [weighted_table_observation_congr _ _ _ (fun added => ih ⟨bad,member,empty⟩ _ _)]
      simp only [weightedTableObservation,Int.mul_zero,sum_map_zero_integer]

/-- A row impossible for the actual marked/unmarked entry population has
zero weight in the whole raw outer-graph dictionary, using smaller W only. -/
theorem marked_tower_returned_ENTIRE_fixed_row_invalid_entry_zero
    (childW : MarkedTowerRefinedWDictionaryTable) (parent depth sing sigma j : Nat)
    (agree : ∀ child,child<parent → ∀ childMarks em childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (childW child childMarks em childDepth) observe=
        weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW child childMarks em childDepth) observe)
    (rows : List MarkedTowerNumericChildRow)
    (bad : ∃ row∈rows,row.1<parent ∧
      ¬(bitValue row.2.2≤row.2.1 ∧ row.2.1+bitValue (!row.2.2)≤row.1))
    (graph : MarkedTowerReturnedArithmeticOuterGraph sing sigma j)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerReturnedArithmeticFixedRowParentDictionary
      sing sigma j rows graph depth childW) consume=0 := by
  obtain ⟨row,member,smaller,invalid⟩ := bad
  have zero : ∀ observe,weightedTableObservation
      (childW row.1 row.2.1 row.2.2 (depth+1)) observe=0 := by
    intro observe
    rw [agree _ smaller _ _ _ (by omega),markedTowerNumericMixedEntryHierarchyGraphW,
      ite_eq_right invalid]
    rfl
  rw [markedTowerReturnedArithmeticFixedRowParentDictionary,
    weighted_table_coalesce_observation,weighted_table_bind_observation]
  rw [weighted_table_observation_congr _ _ (fun _ => 0) (fun own => by
    rw [weighted_table_pushforward_observation]
    exact marked_tower_refined_fixed_rows_ENTIRE_zero_child childW depth rows
      ⟨row,member,zero⟩ _ _ _)]
  simp only [weightedTableObservation,Int.mul_zero,sum_map_zero_integer]

/-- Same accepted row stock under independent bounded arithmetic words and
literal size/mark-conserving iteration. No syntactic graph grammar is assumed. -/
theorem marked_tower_returned_ENTIRE_guarded_dynamic_row_stock
    (plain proper sigma j sing : Nat) (fresh : 0<plain)
    (sigmaBound : sigma≤proper) (singBound : sing<plain) :
    let accepted := fun rows => MarkedTowerReturnedArithmeticLoopCandidateValid
      plain proper (sing,sigma,rows) ∧ ∀ row∈rows,0<row.2.1
    ((fixedWordCandidates (markedTowerReturnedArithmeticChildCandidates plain proper) j).filter
      (fun rows => decide (accepted rows))).Perm
    ((markedTowerNumericWChildRowIteration j ((plain-1-sing)+(proper-sigma)) (proper-sigma)).filter
      (fun rows => decide (accepted rows))) := by
  dsimp only
  have state : bitValue true≤proper+1 ∧ proper+1+bitValue (!true)≤plain+proper := by
    simp only [bitValue,Bool.not_true,Nat.add_zero]
    omega
  have stock := marked_tower_numeric_W_ENTIRE_dynamic_child_rows_stock_permutation
    (plain+proper) (proper+1) true state sigma j sing
  have p : plain+proper-(proper+1)-bitValue (!true)+1=plain := by
    simp only [bitValue,Bool.not_true]; omega
  have m : proper+1-bitValue true=proper := by simp [bitValue]
  have n : plain+proper-1-sigma-sing=(plain-1-sing)+(proper-sigma) := by omega
  simpa only [MarkedTowerNumericWAcceptedOrderedRows,p,m,n] using stock

/-- Literal complete output weight of one dynamic arithmetic child word. The
same independent original raw outer stock is used for all words of its arity. -/
noncomputable def markedTowerReturnedProductionRowObservation
    (plain proper sigma sing depth : Nat) (childW : MarkedTowerRefinedWDictionaryTable)
    (rows : List MarkedTowerNumericChildRow) (consume : MarkedTowerRefinedSourceSignature → Int) : Int :=
  ((Binomial (plain-1) sing * Binomial proper sigma : Nat) : Int)*
    (markedTowerRefinedOrderedChildLabelProduct rows (plain-1-sing) (proper-sigma) : Int)*
      ((markedTowerReturnedArithmeticOuterGraphListing sing sigma rows.length).elements.map (fun graph =>
        weightedTableObservation (markedTowerReturnedArithmeticFixedRowParentDictionary
          sing sigma rows.length rows graph depth childW) consume)).sum

/-- Within an actual guarded arithmetic word, the dynamic support test is
exactly positive marked population in every fat child. -/
theorem marked_tower_returned_ENTIRE_guarded_rows_dynamic_support
    {plain proper : Nat} (loop : MarkedTowerNumericReturnedProfileLoop plain proper) :
    loop.children∈markedTowerNumericWChildRowIteration loop.children.length
      ((loop.children.map (fun row => row.1-row.2.1)).sum+
        (loop.children.map (fun row => row.2.1)).sum)
      (loop.children.map (fun row => row.2.1)).sum ↔
      ∀ row∈loop.children,0<row.2.1 := by
  have bounded : ∀ row∈loop.children,2≤row.1 ∧ row.2.1≤row.1 := by
    intro row member
    have guard := loop.guards row member
    exact ⟨guard.1,by omega⟩
  have total : (loop.children.map (fun row => row.1)).sum=
      (loop.children.map (fun row => row.1-row.2.1)).sum+
        (loop.children.map (fun row => row.2.1)).sum := by
    have split : loop.children.map (fun row => row.1)=
        loop.children.map (fun row => (row.1-row.2.1)+row.2.1) := by
      apply List.map_congr_left
      intro row member
      have le := (bounded row member).2
      omega
    rw [split,sum_map_add_weights]
  rw [marked_tower_numeric_W_ENTIRE_dynamic_child_rows_membership]
  constructor
  · intro supported row member
    exact (supported.2.2.2 row member).2.1
  · intro positive
    exact ⟨rfl,total,rfl,fun row member =>
      ⟨(bounded row member).1,positive row member,(bounded row member).2⟩⟩

section GuardedLiteralRowWeight
variable {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
variable (different : fresh≠header) (unmarked : ¬marks fresh)

/-- The bounded raw arithmetic row is precisely the literal whole M row,
restricted by the original entry guards and positive-fat population support. -/
theorem marked_tower_returned_ENTIRE_guarded_raw_literal_row_observation
    (sigma sing depth : Nat) (childW : MarkedTowerRefinedWDictionaryTable)
    (rows : List MarkedTowerNumericChildRow) (consume : MarkedTowerRefinedSourceSignature → Int) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    markedTowerReturnedArithmeticSignedRawWeight plain proper
      (fun loop => weightedTableObservation (markedTowerReturnedArithmeticWholeOutputRowDictionary
        vertices header fresh marks different unmarked loop depth childW) consume) (sing,sigma,rows)=
    if MarkedTowerReturnedArithmeticLoopCandidateValid plain proper (sing,sigma,rows) ∧
        ∀ row∈rows,0<row.2.1 then
      markedTowerReturnedProductionRowObservation plain proper sigma sing depth childW rows consume
    else 0 := by
  dsimp only
  let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
  let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
  unfold markedTowerReturnedArithmeticSignedRawWeight
  by_cases valid : MarkedTowerReturnedArithmeticLoopCandidateValid plain proper (sing,sigma,rows)
  · rw [dite_eq_left valid]
    let loop := markedTowerReturnedArithmeticLoopFromRaw ⟨(sing,sigma,rows),valid⟩
    have free : (rows.map (fun row => row.1-row.2.1)).sum=plain-1-sing := by
      have equation : sing+1+(rows.map (fun row => row.1-row.2.1)).sum=plain := valid.1
      omega
    have properPool : (rows.map (fun row => row.2.1)).sum=proper-sigma := by
      have equation : sigma+(rows.map (fun row => row.2.1)).sum=proper := valid.2.1
      omega
    change weightedTableObservation (markedTowerReturnedArithmeticWholeOutputRowDictionary
      vertices header fresh marks different unmarked loop depth childW) consume=
      if MarkedTowerReturnedArithmeticLoopCandidateValid plain proper (sing,sigma,rows) ∧
        ∀ row∈rows,0<row.2.1 then
          markedTowerReturnedProductionRowObservation plain proper sigma sing depth childW rows consume else 0
    rw [marked_tower_returned_ENTIRE_arithmetic_row_literal_outer_census]
    have support := marked_tower_returned_ENTIRE_guarded_rows_dynamic_support loop
    by_cases positive : ∀ row∈loop.children,0<row.2.1
    · rw [ite_eq_left (support.mpr positive),ite_eq_left ⟨valid,positive⟩]
      dsimp only [loop,markedTowerReturnedArithmeticLoopFromRaw,markedTowerReturnedArithmeticFreshOwnFactor]
      simp only [markedTowerReturnedProductionRowObservation,Int.natCast_mul,Int.mul_assoc,free,properPool]
      rfl
    · rw [ite_eq_right (fun member => positive (support.mp member)),
        ite_eq_right (fun accepted => positive accepted.2)]
  · rw [dite_eq_right valid,ite_eq_right (fun accepted => valid accepted.1)]

end GuardedLiteralRowWeight

/-- Dynamic words already enforce both complete color totals. Under the
actual fresh/own bounds, any remaining rejected guard is an impossible entry
state, and its entire signed literal M contribution is zero. -/
theorem marked_tower_returned_ENTIRE_dynamic_rejected_literal_row_zero
    (plain proper sigma sing depth parent : Nat) (_fresh : 0<plain)
    (sigmaBound : sigma≤proper) (singBound : sing<plain)
    (smaller : (plain-1-sing)+(proper-sigma)<parent)
    (childW : MarkedTowerRefinedWDictionaryTable)
    (agree : ∀ child,child<parent → ∀ childMarks em childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (childW child childMarks em childDepth) observe=
        weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW child childMarks em childDepth) observe)
    (j : Nat) (rows : List MarkedTowerNumericChildRow)
    (member : rows∈markedTowerNumericWChildRowIteration j ((plain-1-sing)+(proper-sigma)) (proper-sigma))
    (rejected : ¬(MarkedTowerReturnedArithmeticLoopCandidateValid plain proper (sing,sigma,rows) ∧
      ∀ row∈rows,0<row.2.1)) (consume : MarkedTowerRefinedSourceSignature → Int) :
    markedTowerReturnedProductionRowObservation plain proper sigma sing depth childW rows consume=0 := by
  have supported := (marked_tower_numeric_W_ENTIRE_dynamic_child_rows_membership j _ _ rows).mp member
  have positive : ∀ row∈rows,0<row.2.1 := fun row hit => (supported.2.2.2 row hit).2.1
  have split : (rows.map (fun row => row.1-row.2.1)).sum+
      (rows.map (fun row => row.2.1)).sum=(rows.map (fun row => row.1)).sum := by
    rw [←sum_map_add_weights]
    apply congrArg List.sum
    apply List.map_congr_left
    intro row hit
    have bound := (supported.2.2.2 row hit).2.2
    omega
  have invalid : ¬∀ row∈rows,
      bitValue row.2.2≤row.2.1 ∧ row.2.1+bitValue (!row.2.2)≤row.1 := by
    intro guards
    apply rejected
    refine ⟨⟨?_,?_,fun row hit => ⟨(supported.2.2.2 row hit).1,guards row hit⟩⟩,positive⟩
    · change sing+1+(rows.map (fun row => row.1-row.2.1)).sum=plain
      have sizeTotal := supported.2.1
      have markTotal := supported.2.2.1
      omega
    · change sigma+(rows.map (fun row => row.2.1)).sum=proper
      have markTotal := supported.2.2.1
      omega
  obtain ⟨row,failure⟩ := not_forall.mp invalid
  obtain ⟨hit,invalid⟩ := not_imp.mp failure
  have bound : row.1<parent := by
    have below := nat_member_le_list_sum (List.mem_map.mpr ⟨row,hit,rfl⟩ : row.1∈rows.map (fun row => row.1))
    omega
  unfold markedTowerReturnedProductionRowObservation
  have empty :
      ((markedTowerReturnedArithmeticOuterGraphListing sing sigma rows.length).elements.map (fun graph =>
        weightedTableObservation (markedTowerReturnedArithmeticFixedRowParentDictionary
          sing sigma rows.length rows graph depth childW) consume)).sum=0 := by
    have each : ∀ graph : MarkedTowerReturnedArithmeticOuterGraph sing sigma rows.length,
        weightedTableObservation (markedTowerReturnedArithmeticFixedRowParentDictionary
          sing sigma rows.length rows graph depth childW) consume=0 := fun graph =>
      marked_tower_returned_ENTIRE_fixed_row_invalid_entry_zero childW parent depth sing sigma rows.length
        agree rows ⟨row,hit,bound,invalid⟩ graph consume
    simp only [each,sum_map_zero_integer]
  rw [empty,Int.mul_zero]

/-- Exact dynamic-row census of the genuine cached M numerator, retaining
both independent color allocations and the actual fixed-fresh own factor. -/
theorem marked_tower_refined_M_ENTIRE_dynamic_literal_row_sum
    (plain proper sigma sing j depth : Nat) (childW : MarkedTowerRefinedWDictionaryTable)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    ((markedTowerNumericWChildRowIteration j ((plain-1-sing)+(proper-sigma)) (proper-sigma)).map
      (fun rows => markedTowerReturnedProductionRowObservation plain proper sigma sing depth childW rows consume)).sum=
    ((Binomial (plain-1) sing*Binomial proper sigma : Nat) : Int)*
      weightedTableObservation (markedTowerRefinedMChildrenNumerator childW
        (sing+sigma+j+1) j sigma depth ((plain-1-sing)+(proper-sigma))
          (proper-sigma) (plain-1-sing) cache) consume := by
  rw [marked_tower_refined_M_children_numerator_ENTIRE_literal_arithmetic_rows
    sing sigma j depth _ _ _ rfl childW cache valid consume,←sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro rows member
  have length := ((marked_tower_numeric_W_ENTIRE_dynamic_child_rows_membership j _ _ rows).mp member).1
  unfold markedTowerReturnedProductionRowObservation
  rw [length,Int.mul_assoc]

section GuardedMWholeGroup
variable {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
variable (different : fresh≠header) (unmarked : ¬marks fresh)

/-- EVERY complete guarded arithmetic group is the genuine cached M numerator,
including impossible entry rows at zero weight and the fixed-fresh own factor.
Only strictly smaller W correctness is used; no parent grammar is supplied. -/
theorem marked_tower_returned_ENTIRE_guarded_group_cached_M_numerator
    (sigma sing j depth : Nat) (childW : MarkedTowerRefinedWDictionaryTable)
    (agree : ∀ child,child<vertices.elements.length-1 → ∀ childMarks em childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (childW child childMarks em childDepth) observe=
        weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW child childMarks em childDepth) observe)
    (sigmaBound : sigma≤(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (singBound : sing<(markedTowerNumericProperColorPool vertices header marks false).elements.length)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    markedTowerReturnedArithmeticSignedOrderedRowWeight plain proper sigma j sing
      (fun loop => weightedTableObservation (markedTowerReturnedArithmeticWholeOutputRowDictionary
        vertices header fresh marks different unmarked loop depth childW) consume)=
    ((Binomial (plain-1) sing*Binomial proper sigma : Nat) : Int)*
      weightedTableObservation (markedTowerRefinedMChildrenNumerator childW
        (sing+sigma+j+1) j sigma depth ((plain-1-sing)+(proper-sigma))
          (proper-sigma) (plain-1-sing) cache) consume := by
  dsimp only
  let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
  let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
  let accepted := fun rows => MarkedTowerReturnedArithmeticLoopCandidateValid plain proper (sing,sigma,rows) ∧
    ∀ row∈rows,0<row.2.1
  let weight := fun rows => markedTowerReturnedProductionRowObservation plain proper sigma sing depth childW rows consume
  let bounded := fixedWordCandidates (markedTowerReturnedArithmeticChildCandidates plain proper) j
  let dynamic := markedTowerNumericWChildRowIteration j ((plain-1-sing)+(proper-sigma)) (proper-sigma)
  have positive : 0<plain := by omega
  have total : plain+proper+1=vertices.elements.length :=
    marked_tower_original_root_ENTIRE_proper_color_total vertices header marks
  have smaller : (plain-1-sing)+(proper-sigma)<vertices.elements.length-1 := by omega
  have raw : markedTowerReturnedArithmeticSignedOrderedRowWeight plain proper sigma j sing
      (fun loop => weightedTableObservation (markedTowerReturnedArithmeticWholeOutputRowDictionary
        vertices header fresh marks different unmarked loop depth childW) consume)=
      (bounded.map (fun rows => if accepted rows then weight rows else 0)).sum := by
    unfold markedTowerReturnedArithmeticSignedOrderedRowWeight
    apply congrArg List.sum
    apply List.map_congr_left
    intro rows _
    exact marked_tower_returned_ENTIRE_guarded_raw_literal_row_observation
      vertices header fresh marks different unmarked sigma sing depth childW rows consume
  have perm := marked_tower_returned_ENTIRE_guarded_dynamic_row_stock plain proper sigma j sing positive sigmaBound singBound
  have sums := permutation_sum_integer (perm.map weight)
  rw [filtered_weighted_sum_integer,filtered_weighted_sum_integer] at sums
  have unguarded : (dynamic.map (fun rows => if accepted rows then weight rows else 0)).sum=
      (dynamic.map weight).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro rows member
    by_cases good : accepted rows
    · exact ite_eq_left good
    · rw [ite_eq_right good]
      exact (marked_tower_returned_ENTIRE_dynamic_rejected_literal_row_zero
        plain proper sigma sing depth (vertices.elements.length-1) positive sigmaBound singBound
        smaller childW agree j rows member good consume).symm
  exact raw.trans (sums.trans (unguarded.trans
    (marked_tower_refined_M_ENTIRE_dynamic_literal_row_sum plain proper sigma sing j depth childW cache valid consume)))

/-- Reserving the fresh return makes every oversize ordinary-own allocation
empty in the independent bounded arithmetic stock. -/
theorem marked_tower_returned_ENTIRE_guarded_group_oversize_own_zero
    (sigma sing j depth : Nat) (childW : MarkedTowerRefinedWDictionaryTable)
    (large : (markedTowerNumericProperColorPool vertices header marks false).elements.length≤sing)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    markedTowerReturnedArithmeticSignedOrderedRowWeight
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length sigma j sing
      (fun loop => weightedTableObservation (markedTowerReturnedArithmeticWholeOutputRowDictionary
        vertices header fresh marks different unmarked loop depth childW) consume)=0 := by
  unfold markedTowerReturnedArithmeticSignedOrderedRowWeight
  have each : ∀ rows : List MarkedTowerNumericChildRow,
      markedTowerReturnedArithmeticSignedRawWeight
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length
        (fun loop => weightedTableObservation (markedTowerReturnedArithmeticWholeOutputRowDictionary
          vertices header fresh marks different unmarked loop depth childW) consume) (sing,sigma,rows)=0 := by
    intro rows
    unfold markedTowerReturnedArithmeticSignedRawWeight
    apply dite_eq_right
    intro valid
    have equation : sing+1+(rows.map (fun row => row.1-row.2.1)).sum=
        (markedTowerNumericProperColorPool vertices header marks false).elements.length := valid.1
    omega
  simp only [each,sum_map_zero_integer]

/-- The genuine cached M complete-group numerator has exact J! quotient and
zero remainder. Repeated child rows are retained before division. -/
theorem marked_tower_returned_ENTIRE_cached_M_group_exact_division
    (sigma sing j depth : Nat) (childW : MarkedTowerRefinedWDictionaryTable)
    (agree : ∀ child,child<vertices.elements.length-1 → ∀ childMarks em childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (childW child childMarks em childDepth) observe=
        weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW child childMarks em childDepth) observe)
    (positive : 0<depth)
    (sigmaBound : sigma≤(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (singBound : sing<(markedTowerNumericProperColorPool vertices header marks false).elements.length)
    (arityBound : j<(markedTowerNumericProperColorPool vertices header marks false).elements.length+
      (markedTowerNumericProperColorPool vertices header marks true).elements.length+1)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let numerator := ((Binomial (plain-1) sing*Binomial proper sigma : Nat) : Int)*
      weightedTableObservation (markedTowerRefinedMChildrenNumerator childW
        (sing+sigma+j+1) j sigma depth ((plain-1-sing)+(proper-sigma))
          (proper-sigma) (plain-1-sing) cache) consume
    let census := ((markedTowerReturnedArithmeticProfilesListing plain proper (decide (marks header))).elements.map
      (fun profile => if MarkedTowerReturnedNumericDimensionSelect sigma j sing (Classical.choose profile.property) then
        markedTowerReturnedArithmeticWholeProfileObservation vertices header fresh marks different unmarked depth profile consume
          else 0)).sum
    numerator=(Factorial j : Int)*census ∧
      numerator/(Factorial j : Int)=census ∧ numerator%(Factorial j : Int)=0 := by
  have whole := marked_tower_returned_ENTIRE_literal_arithmetic_rows_full_output_group_division
    vertices header fresh marks different unmarked sigma j sing depth childW agree positive
    (by omega) arityBound (by omega) consume
  dsimp only at whole ⊢
  rw [marked_tower_returned_ENTIRE_guarded_group_cached_M_numerator
    vertices header fresh marks different unmarked sigma sing j depth childW agree sigmaBound singBound cache valid consume] at whole
  exact whole

end GuardedMWholeGroup

/-- Complete returned-node recurrence expression using the actual cached M,
own tags and ordered child DP. Every complete group is divided only after
aggregation; this expression retains the arithmetic arity bound. -/
noncomputable def markedTowerRefinedReturnedCachedMGroupedObservation
    (plain proper depth : Nat) (childW : MarkedTowerRefinedWDictionaryTable)
    (cache : MarkedTowerRefinedOrbitCache) (consume : MarkedTowerRefinedSourceSignature → Int) : Int :=
  ((List.range (proper+1)).map (fun sigma =>
    ((List.range (plain+proper+1)).map (fun j =>
      ((List.range plain).map (fun sing =>
        (((Binomial (plain-1) sing*Binomial proper sigma : Nat) : Int)*
          weightedTableObservation (markedTowerRefinedMChildrenNumerator childW
            (sing+sigma+j+1) j sigma depth ((plain-1-sing)+(proper-sigma))
              (proper-sigma) (plain-1-sing) cache) consume)/(Factorial j : Int))).sum)).sum)).sum

section WholeOriginalCachedMRecurrence
variable {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
variable (different : fresh≠header) (unmarked : ¬marks fresh)
variable (depth : Nat) (childW : MarkedTowerRefinedWDictionaryTable)
variable (agree : ∀ child,child<vertices.elements.length-1 → ∀ childMarks em childDepth,0<childDepth → ∀ observe,
  weightedTableObservation (childW child childMarks em childDepth) observe=
    weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW child childMarks em childDepth) observe)
variable (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
include different unmarked agree valid

/-- The entire original guarded arithmetic recurrence is the actual cached M
recurrence, including empty extra singleton groups. No profile/fiber enumeration
or sorted physical child schedule remains in the production expression. -/
theorem marked_tower_returned_ENTIRE_literal_groups_cached_M_recurrence
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    markedTowerReturnedArithmeticLiteralRowsGroupedObservation vertices header fresh marks
      different unmarked depth childW consume=
    markedTowerRefinedReturnedCachedMGroupedObservation
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length depth childW cache consume := by
  unfold markedTowerReturnedArithmeticLiteralRowsGroupedObservation markedTowerRefinedReturnedCachedMGroupedObservation
  dsimp only
  apply congrArg List.sum
  apply List.map_congr_left
  intro sigma sigmaMember
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  rw [List.range_succ,List.map_append,List.sum_append]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    marked_tower_returned_ENTIRE_guarded_group_oversize_own_zero vertices header fresh marks different unmarked
      sigma _ j depth childW (Nat.le_refl _) consume,Int.zero_ediv,Int.add_zero]
  apply congrArg List.sum
  apply List.map_congr_left
  intro sing singMember
  apply congrArg (fun z : Int => z/(Factorial j : Int))
  exact marked_tower_returned_ENTIRE_guarded_group_cached_M_numerator
    vertices header fresh marks different unmarked sigma sing j depth childW agree
    (by have bound := List.mem_range.mp sigmaMember; omega) (List.mem_range.mp singMember) cache valid consume

/-- Whole original returned-graph census equals the genuine cached M/own/DP
recurrence at EVERY positive depth and EVERY signed complete-output consumer.
Only strictly smaller W correctness is assumed; no desired grammar is imposed. -/
theorem marked_tower_returned_ENTIRE_original_graph_cached_M_recurrence
    (positive : 0<depth) (consume : MarkedTowerRefinedSourceSignature → Int) :
    ((markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth).elements.map
      (fun data => consume (markedTowerRefinedOriginalHierarchySignature vertices header marks fresh depth data))).sum=
    markedTowerRefinedReturnedCachedMGroupedObservation
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length depth childW cache consume :=
  (marked_tower_returned_ENTIRE_literal_arithmetic_rows_full_output_original_graph vertices header fresh marks
    different unmarked depth childW agree positive consume).trans
    (marked_tower_returned_ENTIRE_literal_groups_cached_M_recurrence vertices header fresh marks
      different unmarked depth childW agree cache valid consume)

/-- Every complete refined output fiber of the original returned graph stock
is evaluated by the same literal cached M recurrence, including absent outputs. -/
theorem marked_tower_returned_ENTIRE_original_graph_cached_M_output_fiber
    (positive : 0<depth) (wanted : MarkedTowerRefinedSourceSignature) :
    markedTowerRefinedReturnedCachedMGroupedObservation
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length depth childW cache
        (fun signature => if signature=wanted then 1 else 0)=
    (finiteCardinality ⟨subtypeListing
      (markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth)
      (fun data => markedTowerRefinedOriginalHierarchySignature vertices header marks fresh depth data=wanted)⟩ : Int) :=
  (marked_tower_returned_ENTIRE_original_graph_cached_M_recurrence vertices header fresh marks
    different unmarked depth childW agree cache valid positive _).symm.trans
      (finite_listing_indicator_count_integer _ _)

/-- The actual independent mixed-entry graph population keeps its entire
unmarked-entry multiplicity in the cached M recurrence. -/
theorem marked_tower_returned_ENTIRE_mixed_entry_graph_cached_M_recurrence
    (positive : 0<depth) (entryMarked : Bool) (entryColor : entryMarked=decide (marks header))
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    ((markedTowerRefinedMixedEntryStockListing vertices header marks fresh depth entryMarked).elements.map
      (fun data => consume (markedTowerHierarchyMixedEntryStockSignature
        vertices header marks fresh depth entryMarked data))).sum=
    ((if entryMarked then 1 else (vertices.elements.length-1)-selectionSize vertices.elements marks : Nat) : Int)*
      markedTowerRefinedReturnedCachedMGroupedObservation
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length depth childW cache consume := by
  rw [marked_tower_hierarchy_mixed_entry_ENTIRE_signed_census vertices header marks fresh depth entryMarked
    (Ne.symm different) unmarked entryColor consume]
  rw [marked_tower_returned_ENTIRE_original_graph_cached_M_recurrence vertices header fresh marks
    different unmarked depth childW agree cache valid positive consume]

end WholeOriginalCachedMRecurrence
end ReducibleFlow.Formal


/-! FR567: entire complete-signature recursive W evaluator and actual physical graph census. -/

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Every dynamically accepted fat child consumes a proper marked vertex. -/
theorem marked_tower_numeric_W_ENTIRE_dynamic_arity_mark_bound
    (j size proper : Nat) (rows : List MarkedTowerNumericChildRow)
    (member : rows∈markedTowerNumericWChildRowIteration j size proper) : j≤proper := by
  have supported := (marked_tower_numeric_W_ENTIRE_dynamic_child_rows_membership j size proper rows).mp member
  have bound : rows.length≤(rows.map (fun row => row.2.1)).sum := by
    have positive := supported.2.2.2
    clear supported member
    induction rows with
    | nil => simp
    | cons row rows ih =>
      have first := positive row List.mem_cons_self
      have tail := ih (fun r m => positive r (List.mem_cons_of_mem row m))
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      omega
  rw [supported.1,supported.2.2.1] at bound
  exact bound

/-- Excess arities vanish in the complete cached M numerator for arbitrary W;
this is support of the actual ordered iterator, not an assumed grammar. -/
theorem marked_tower_refined_M_ENTIRE_excess_mark_arity_zero
    (sing sigma j depth size proper free : Nat) (exhaust : size=free+proper)
    (large : proper<j) (childW : MarkedTowerRefinedWDictionaryTable)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedMChildrenNumerator childW
      (sing+sigma+j+1) j sigma depth size proper free cache) consume=0 := by
  rw [marked_tower_refined_M_children_numerator_ENTIRE_literal_arithmetic_rows
    sing sigma j depth size proper free exhaust childW cache valid consume]
  have empty : markedTowerNumericWChildRowIteration j size proper=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro rows member
    have bound := marked_tower_numeric_W_ENTIRE_dynamic_arity_mark_bound j size proper rows member
    omega
  rw [empty]
  rfl

/-- Integer range normalization retaining every complete contributing group. -/
theorem marked_tower_refined_ENTIRE_range_zero_tail
    (first last : Nat) (within : first≤last) (weight : Nat → Int)
    (zero : ∀ k,first≤k → weight k=0) :
    ((List.range last).map weight).sum=((List.range first).map weight).sum := by
  obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le within
  clear within
  induction extra with
  | zero => rfl
  | succ extra ih =>
    rw [show first+(extra+1)=(first+extra)+1 by omega,List.range_succ,
      List.map_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      zero (first+extra) (by omega),Int.add_zero,ih]

/-- Literal remaining-mark arity limit, with all repeated child words retained. -/
noncomputable def markedTowerRefinedReturnedPrunedMObservation
    (plain proper depth : Nat) (childW : MarkedTowerRefinedWDictionaryTable)
    (cache : MarkedTowerRefinedOrbitCache) (consume : MarkedTowerRefinedSourceSignature → Int) : Int :=
  ((List.range (proper+1)).map (fun sigma =>
    ((List.range (proper-sigma+1)).map (fun j =>
      ((List.range plain).map (fun sing =>
        (((Binomial (plain-1) sing*Binomial proper sigma : Nat) : Int)*
          weightedTableObservation (markedTowerRefinedMChildrenNumerator childW
            (sing+sigma+j+1) j sigma depth ((plain-1-sing)+(proper-sigma))
              (proper-sigma) (plain-1-sing) cache) consume)/(Factorial j : Int))).sum)).sum)).sum

theorem marked_tower_refined_returned_ENTIRE_cached_M_remaining_mark_pruning
    (plain proper depth : Nat) (childW : MarkedTowerRefinedWDictionaryTable)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    markedTowerRefinedReturnedCachedMGroupedObservation plain proper depth childW cache consume=
      markedTowerRefinedReturnedPrunedMObservation plain proper depth childW cache consume := by
  unfold markedTowerRefinedReturnedCachedMGroupedObservation markedTowerRefinedReturnedPrunedMObservation
  apply congrArg List.sum
  apply List.map_congr_left
  intro sigma _
  apply marked_tower_refined_ENTIRE_range_zero_tail
  · omega
  · intro j large
    have each : ∀ sing : Nat,
        (((Binomial (plain-1) sing*Binomial proper sigma : Nat) : Int)*
          weightedTableObservation (markedTowerRefinedMChildrenNumerator childW
            (sing+sigma+j+1) j sigma depth ((plain-1-sing)+(proper-sigma))
              (proper-sigma) (plain-1-sing) cache) consume)/(Factorial j : Int)=0 := by
      intro sing
      rw [marked_tower_refined_M_ENTIRE_excess_mark_arity_zero sing sigma j depth _ _ _ rfl
        (by omega) childW cache valid consume,Int.mul_zero,Int.zero_ediv]
    simp only [each,sum_map_zero_integer]

/-- The full numeric fixed-entry graph W has the cached M recurrence with its
actual proper/free pools, at every positive ancestor depth. -/
theorem marked_tower_numeric_hierarchy_ENTIRE_fixed_W_cached_M_recurrence
    (size marks : Nat) (em : Bool)
    (state : bitValue em≤marks ∧ marks+bitValue (!em)≤size)
    (depth : Nat) (positive : 0<depth) (childW : MarkedTowerRefinedWDictionaryTable)
    (agree : ∀ child,child<size → ∀ childMarks childEntry childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (childW child childMarks childEntry childDepth) observe=
        weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW child childMarks childEntry childDepth) observe)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerNumericFixedEntryHierarchyGraphW size marks em depth) consume=
      markedTowerRefinedReturnedPrunedMObservation (size-marks-bitValue (!em)+1)
        (marks-bitValue em) depth childW cache consume := by
  let vertices := optionListing (markedTowerNumericReturnedCellListing
    (marks-bitValue em) (size-marks-bitValue (!em)))
  let header := some (markedTowerNumericReturnedCellEntry
    (marks-bitValue em) (size-marks-bitValue (!em)))
  let colored := markedTowerNumericReturnedCellMarks
    (marks-bitValue em) (size-marks-bitValue (!em))
  have pools := marked_tower_numeric_returned_ENTIRE_canonical_proper_color_pool_sizes
    (marks-bitValue em) (size-marks-bitValue (!em))
  have population := marked_tower_numeric_W_ENTIRE_canonical_full_population_size size marks em state
  have step := marked_tower_returned_ENTIRE_original_graph_cached_M_recurrence
    vertices header none colored (by simp [header]) (by exact not_false) depth childW
    (by intro child smaller; apply agree child; dsimp only [vertices] at smaller; rw [population] at smaller; omega)
    cache valid positive consume
  dsimp only at pools
  rw [pools.1,pools.2] at step
  rw [markedTowerNumericFixedEntryHierarchyGraphW,weighted_table_coalesce_observation]
  simp only [weightedTableObservation,List.map_map,Function.comp_def,Int.one_mul]
  exact step.trans (marked_tower_refined_returned_ENTIRE_cached_M_remaining_mark_pruning
    _ _ _ _ cache valid consume)

/-- Numeric W keeps its original entry guards and independent unmarked-entry
multiplicity, with the genuine cached M and remaining-mark arity limit. -/
noncomputable def markedTowerRefinedNumericWRecurrenceObservation
    (childW : MarkedTowerRefinedWDictionaryTable) (size marks : Nat) (em : Bool) (depth : Nat)
    (cache : MarkedTowerRefinedOrbitCache) (consume : MarkedTowerRefinedSourceSignature → Int) : Int :=
  if bitValue em≤marks ∧ marks+bitValue (!em)≤size then
    ((if em then 1 else size-marks : Nat) : Int)*
      markedTowerRefinedReturnedPrunedMObservation (size-marks-bitValue (!em)+1)
        (marks-bitValue em) depth childW cache consume
  else 0

/-- Every numeric state, invalid states included, satisfies the complete
original graph-to-W recurrence using strictly smaller W correctness only. -/
theorem marked_tower_numeric_hierarchy_ENTIRE_mixed_W_cached_M_recurrence
    (size marks : Nat) (em : Bool) (depth : Nat) (positive : 0<depth)
    (childW : MarkedTowerRefinedWDictionaryTable)
    (agree : ∀ child,child<size → ∀ childMarks childEntry childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (childW child childMarks childEntry childDepth) observe=
        weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW child childMarks childEntry childDepth) observe)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW size marks em depth) consume=
      markedTowerRefinedNumericWRecurrenceObservation childW size marks em depth cache consume := by
  unfold markedTowerNumericMixedEntryHierarchyGraphW markedTowerRefinedNumericWRecurrenceObservation
  split
  · rename_i state
    rw [weighted_table_scale_observation,
      marked_tower_numeric_hierarchy_ENTIRE_fixed_W_cached_M_recurrence
        size marks em state depth positive childW agree cache valid consume]
  · rfl

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical

/-- Exact dictionary division is linear on EVERY signed observation when
all complete coalesced coefficients are divisible. -/
theorem marked_tower_refined_ENTIRE_exact_quotient_observation
    {K : Type} [DecidableEq K] (table : FiniteWeightedTable K)
    (unique : (table.map Prod.fst).Nodup) (divisor : Int) (nonzero : divisor≠0)
    (exactKeys : ∀ key,divisor∣weightedTableLookup table key) (consume : K → Int) :
    weightedTableObservation (table.map (fun entry => (entry.1,entry.2/divisor))) consume=
      weightedTableObservation table consume/divisor := by
  have scaled : divisor*weightedTableObservation
      (table.map (fun entry => (entry.1,entry.2/divisor))) consume=
      weightedTableObservation table consume := by
    simp only [weightedTableObservation,List.map_map,Function.comp_def]
    rw [←sum_map_mul_left_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro entry member
    have divisible : divisor∣entry.2 := by
      rw [←marked_tower_source_table_ENTIRE_entry_lookup table unique entry member]
      exact exactKeys entry.1
    rw [←Int.mul_assoc,Int.mul_ediv_cancel' divisible]
  exact (Int.ediv_eq_of_eq_mul_left nonzero
    ((Int.mul_comm _ _).trans scaled).symm).symm

/-- Fixed-fresh normalization gives exactly the source's own-free/entry
binomial factor, for both entry colors and all singleton counts. -/
theorem marked_tower_refined_numeric_W_ENTIRE_parent_label_factor
    (size marks : Nat) (em : Bool)
    (state : bitValue em≤marks ∧ marks+bitValue (!em)≤size) (sigma sing : Nat) :
    markedTowerNumericWParentLabelFactor size marks em sigma sing=
      (if em then 1 else size-marks)*
        (Binomial (size-marks-bitValue (!em)) sing*Binomial (marks-bitValue em) sigma) := by
  cases em with
  | true => simp [markedTowerNumericWParentLabelFactor,bitValue]
  | false =>
    have positive : 0<size-marks := by simp only [Bool.not_false,bitValue] at state; omega
    have free : size-marks-1+1=size-marks := by omega
    have pointed := marked_tower_numeric_W_binomial_entry_pointing (size-marks-1) sing
    rw [free] at pointed
    simp only [markedTowerNumericWParentLabelFactor,Bool.not_false,bitValue,
      Bool.false_eq_true,ite_false,Nat.sub_zero]
    calc
      _=(Binomial (size-marks) (sing+1)*(sing+1))*Binomial marks sigma := by ac_rfl
      _=_ := by rw [←pointed]; ac_rfl

/-- Full numeric fixed-fresh group coefficients are divisible by J!, using
only strictly smaller W correctness. No clipping/cancellation is assumed. -/
theorem marked_tower_numeric_hierarchy_ENTIRE_fixed_W_group_divisible
    (size marks : Nat) (em : Bool)
    (state : bitValue em≤marks ∧ marks+bitValue (!em)≤size)
    (sigma sing j depth : Nat) (positive : 0<depth)
    (sigmaBound : sigma≤marks-bitValue em)
    (singBound : sing<size-marks-bitValue (!em)+1)
    (arityBound : j≤marks-bitValue em-sigma)
    (childW : MarkedTowerRefinedWDictionaryTable)
    (agree : ∀ child,child<size → ∀ childMarks childEntry childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (childW child childMarks childEntry childDepth) observe=
        weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW child childMarks childEntry childDepth) observe)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    (Factorial j : Int)∣
      ((Binomial (size-marks-bitValue (!em)) sing*Binomial (marks-bitValue em) sigma : Nat) : Int)*
        weightedTableObservation (markedTowerRefinedMChildrenNumerator childW
          (sing+sigma+j+1) j sigma depth
          ((size-marks-bitValue (!em)-sing)+(marks-bitValue em-sigma))
          (marks-bitValue em-sigma) (size-marks-bitValue (!em)-sing) cache) consume := by
  let vertices := optionListing (markedTowerNumericReturnedCellListing
    (marks-bitValue em) (size-marks-bitValue (!em)))
  let header := some (markedTowerNumericReturnedCellEntry
    (marks-bitValue em) (size-marks-bitValue (!em)))
  let colored := markedTowerNumericReturnedCellMarks
    (marks-bitValue em) (size-marks-bitValue (!em))
  have pools := marked_tower_numeric_returned_ENTIRE_canonical_proper_color_pool_sizes
    (marks-bitValue em) (size-marks-bitValue (!em))
  have population := marked_tower_numeric_W_ENTIRE_canonical_full_population_size size marks em state
  have counted := marked_tower_returned_ENTIRE_cached_M_group_exact_division
    vertices header none colored (by simp [header]) (by exact not_false)
    sigma sing j depth childW
    (by intro child smaller; apply agree child; dsimp only [vertices] at smaller; rw [population] at smaller; omega)
    positive (by exact pools.1.symm ▸ sigmaBound) (by exact pools.2.symm ▸ singBound)
    (by rw [pools.1,pools.2]; omega) cache valid consume
  dsimp only at pools
  have divisible : (Factorial j : Int)∣_ := ⟨_,counted.1⟩
  dsimp only [vertices,header,colored] at divisible
  simpa only [pools.1,pools.2,Nat.add_sub_cancel] using divisible

/-- Actual coalesced complete-group tmp and per-key integer J! division.
The parent factor retains the original free-entry designation. -/
noncomputable def markedTowerRefinedNumericWDividedGroup
    (childW : MarkedTowerRefinedWDictionaryTable) (size marks : Nat) (em : Bool)
    (sigma sing j depth : Nat) (cache : MarkedTowerRefinedOrbitCache) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  let tmp := weightedTableCoalesce (weightedTableScale
    (markedTowerNumericWParentLabelFactor size marks em sigma sing : Int)
    (markedTowerRefinedMChildrenNumerator childW (sing+sigma+j+1) j sigma depth
      ((size-marks-bitValue (!em)-sing)+(marks-bitValue em-sigma))
      (marks-bitValue em-sigma) (size-marks-bitValue (!em)-sing) cache))
  tmp.map (fun entry => (entry.1,entry.2/(Factorial j : Int)))

theorem marked_tower_refined_numeric_W_ENTIRE_divided_group_observation
    (size marks : Nat) (em : Bool)
    (state : bitValue em≤marks ∧ marks+bitValue (!em)≤size)
    (sigma sing j depth : Nat) (positive : 0<depth)
    (sigmaBound : sigma≤marks-bitValue em)
    (singBound : sing<size-marks-bitValue (!em)+1)
    (arityBound : j≤marks-bitValue em-sigma)
    (childW : MarkedTowerRefinedWDictionaryTable)
    (agree : ∀ child,child<size → ∀ childMarks childEntry childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (childW child childMarks childEntry childDepth) observe=
        weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW child childMarks childEntry childDepth) observe)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation
      (markedTowerRefinedNumericWDividedGroup childW size marks em sigma sing j depth cache) consume=
      ((if em then 1 else size-marks : Nat) : Int)*
        ((((Binomial (size-marks-bitValue (!em)) sing*Binomial (marks-bitValue em) sigma : Nat) : Int)*
          weightedTableObservation (markedTowerRefinedMChildrenNumerator childW
            (sing+sigma+j+1) j sigma depth
            ((size-marks-bitValue (!em)-sing)+(marks-bitValue em-sigma))
            (marks-bitValue em-sigma) (size-marks-bitValue (!em)-sing) cache) consume)/(Factorial j : Int)) := by
  have exactObservation := marked_tower_numeric_hierarchy_ENTIRE_fixed_W_group_divisible
    size marks em state sigma sing j depth positive sigmaBound singBound arityBound childW agree cache valid
  unfold markedTowerRefinedNumericWDividedGroup
  rw [marked_tower_refined_ENTIRE_exact_quotient_observation _
    (marked_tower_source_table_coalesce_ENTIRE_unique _)
    (Factorial j : Int) (Int.natCast_ne_zero.mpr (Nat.ne_of_gt (factorial_positive _)))]
  · rw [weighted_table_coalesce_observation,weighted_table_scale_observation,
      marked_tower_refined_numeric_W_ENTIRE_parent_label_factor size marks em state,
      Int.natCast_mul,Int.mul_assoc,Int.mul_ediv_assoc _ (exactObservation consume)]
  · intro wanted
    unfold weightedTableLookup
    rw [weighted_table_coalesce_observation,weighted_table_scale_observation,
      marked_tower_refined_numeric_W_ENTIRE_parent_label_factor size marks em state,
      Int.natCast_mul,Int.mul_assoc]
    exact Int.dvd_mul_of_dvd_right (exactObservation _)

/-- Normalized literal W dictionary step: genuine cached M, complete own tags,
ordered children, actual entry guards/label factor and complete-group division.
No original-graph stock is enumerated in this evaluator. -/
noncomputable def markedTowerRefinedNumericWStep
    (childW : MarkedTowerRefinedWDictionaryTable) (cache : MarkedTowerRefinedOrbitCache) :
    MarkedTowerRefinedWDictionaryTable := fun size marks em depth =>
  if bitValue em≤marks ∧ marks+bitValue (!em)≤size then
    weightedTableCoalesce
      ((List.range (marks-bitValue em+1)).flatMap (fun sigma =>
        (List.range (marks-bitValue em-sigma+1)).flatMap (fun j =>
          (List.range (size-marks-bitValue (!em)+1)).flatMap (fun sing =>
            markedTowerRefinedNumericWDividedGroup childW size marks em sigma sing j depth cache))))
  else []

/-- The complete normalized dictionary evaluator has the ENTIRE original
numeric graph census at every positive depth, on smaller-state correctness. -/
theorem marked_tower_refined_numeric_W_ENTIRE_step_original_graph
    (size marks : Nat) (em : Bool) (depth : Nat) (positive : 0<depth)
    (childW : MarkedTowerRefinedWDictionaryTable)
    (agree : ∀ child,child<size → ∀ childMarks childEntry childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (childW child childMarks childEntry childDepth) observe=
        weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW child childMarks childEntry childDepth) observe)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedNumericWStep childW cache size marks em depth) consume=
      weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW size marks em depth) consume := by
  have flatten {I : Type} (indices : List I)
      (table : I → FiniteWeightedTable MarkedTowerRefinedSourceSignature) :
      weightedTableObservation (indices.flatMap table) consume=
        (indices.map (fun i => weightedTableObservation (table i) consume)).sum :=
    flat_map_weight_sum_integer indices table (fun entry => entry.2*consume entry.1)
  rw [marked_tower_numeric_hierarchy_ENTIRE_mixed_W_cached_M_recurrence
    size marks em depth positive childW agree cache valid consume]
  unfold markedTowerRefinedNumericWStep markedTowerRefinedNumericWRecurrenceObservation
  split
  · rename_i state
    rw [weighted_table_coalesce_observation]
    unfold markedTowerRefinedReturnedPrunedMObservation
    rw [←sum_map_mul_left_integer]
    rw [flatten]
    apply congrArg List.sum
    apply List.map_congr_left
    intro sigma sigmaMember
    rw [←sum_map_mul_left_integer,flatten]
    apply congrArg List.sum
    apply List.map_congr_left
    intro j jMember
    rw [←sum_map_mul_left_integer,flatten]
    apply congrArg List.sum
    apply List.map_congr_left
    intro sing singMember
    change weightedTableObservation
      (markedTowerRefinedNumericWDividedGroup childW size marks em sigma sing j depth cache) consume=_
    simpa only [Nat.add_sub_cancel] using
      marked_tower_refined_numeric_W_ENTIRE_divided_group_observation size marks em state
        sigma sing j depth positive (by have bound := List.mem_range.mp sigmaMember; omega)
        (List.mem_range.mp singMember) (by have bound := List.mem_range.mp jMember; omega)
        childW agree cache valid consume
  · rfl

/-- Iteration of the actual normalized complete-signature W dictionary step. -/
noncomputable def markedTowerRefinedNumericWFuelEvaluator
    (cache : MarkedTowerRefinedOrbitCache) : Nat → MarkedTowerRefinedWDictionaryTable
  | 0 => fun _ _ _ _ => []
  | fuel+1 => markedTowerRefinedNumericWStep (markedTowerRefinedNumericWFuelEvaluator cache fuel) cache

/-- At every adequate fuel, EVERY complete output dictionary observation
counts the ENTIRE original returned graph/tag population. This is all sizes,
not finite-prefix agreement; only physical child-size descent drives induction. -/
theorem marked_tower_refined_numeric_W_ENTIRE_fuel_evaluator_original_graph
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (fuel size marks : Nat) (em : Bool) (depth : Nat) (positive : 0<depth)
    (enough : size≤fuel) (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedNumericWFuelEvaluator cache fuel size marks em depth) consume=
      weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW size marks em depth) consume := by
  induction fuel generalizing size marks em depth consume with
  | zero =>
    have empty : size=0 := by omega
    subst size
    have invalid : ¬(bitValue em≤marks ∧ marks+bitValue (!em)≤0) := by
      cases em <;> simp only [Bool.not_true,Bool.not_false,bitValue] <;> omega
    simp only [markedTowerRefinedNumericWFuelEvaluator,markedTowerNumericMixedEntryHierarchyGraphW,
      ite_eq_right invalid]
  | succ fuel ih =>
    apply marked_tower_refined_numeric_W_ENTIRE_step_original_graph
      size marks em depth positive (markedTowerRefinedNumericWFuelEvaluator cache fuel)
      (fun child smaller childMarks childEntry childDepth childPositive observe =>
        ih child childMarks childEntry childDepth childPositive (by omega) observe) cache valid consume

/-- The terminating size-indexed complete W dictionary evaluator. -/
noncomputable def markedTowerRefinedNumericWSizeEvaluator
    (cache : MarkedTowerRefinedOrbitCache) : MarkedTowerRefinedWDictionaryTable :=
  fun size marks em depth => markedTowerRefinedNumericWFuelEvaluator cache size size marks em depth

theorem marked_tower_refined_numeric_W_ENTIRE_size_evaluator_original_graph
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (size marks : Nat) (em : Bool) (depth : Nat) (positive : 0<depth)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedNumericWSizeEvaluator cache size marks em depth) consume=
      weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW size marks em depth) consume :=
  marked_tower_refined_numeric_W_ENTIRE_fuel_evaluator_original_graph
    cache valid size size marks em depth positive (Nat.le_refl _) consume

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical

/-- The terminating W evaluator counts EVERY complete original graph/tag
fiber, including absent keys, preserving the independent entry multiplicity. -/
theorem marked_tower_refined_numeric_W_ENTIRE_size_evaluator_output_fiber
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (size marks : Nat) (em : Bool) (depth : Nat) (positive : 0<depth)
    (wanted : MarkedTowerRefinedSourceSignature) :
    weightedTableLookup (markedTowerRefinedNumericWSizeEvaluator cache size marks em depth) wanted=
      if bitValue em≤marks ∧ marks+bitValue (!em)≤size then
        ((if em then 1 else size-marks : Nat) : Int)*
          (finiteCardinality ⟨subtypeListing
            (markedTowerNumericHierarchyGraphDataListing (size,marks,em) depth)
            (fun data => markedTowerNumericHierarchyGraphDataSignature (size,marks,em) depth data=wanted)⟩ : Int)
      else 0 := by
  unfold weightedTableLookup
  rw [marked_tower_refined_numeric_W_ENTIRE_size_evaluator_original_graph
    cache valid size marks em depth positive]
  unfold markedTowerNumericMixedEntryHierarchyGraphW
  split
  · rw [weighted_table_scale_observation,
      marked_tower_numeric_hierarchy_ENTIRE_fixed_entry_graph_W_observation (size,marks,em) depth,
      finite_listing_indicator_count_integer]
  · rfl

/-- The actual independent physical returned graph/tag census is evaluated
with the now-proved recursively computed child W dictionaries. No smaller-state
correctness, graph grammar, key profile or sorted schedule is a hypothesis. -/
theorem marked_tower_refined_W_ENTIRE_actual_physical_graph_recurrence
    {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
    (different : fresh≠header) (unmarked : ¬marks fresh)
    (depth : Nat) (positive : 0<depth)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    ((markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth).elements.map
      (fun data => consume (markedTowerRefinedOriginalHierarchySignature vertices header marks fresh depth data))).sum=
      markedTowerRefinedReturnedPrunedMObservation
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length depth
        (markedTowerRefinedNumericWSizeEvaluator cache) cache consume :=
  (marked_tower_returned_ENTIRE_original_graph_cached_M_recurrence vertices header fresh marks
    different unmarked depth (markedTowerRefinedNumericWSizeEvaluator cache)
    (fun child _ childMarks childEntry childDepth childPositive observe =>
      marked_tower_refined_numeric_W_ENTIRE_size_evaluator_original_graph
        cache valid child childMarks childEntry childDepth childPositive observe)
    cache valid positive consume).trans
      (marked_tower_refined_returned_ENTIRE_cached_M_remaining_mark_pruning _ _ _ _ cache valid consume)

/-- All physical output fibers are evaluated by the actual recursive W/M
expression, retaining original physical labels, fresh return and every route tag. -/
theorem marked_tower_refined_W_ENTIRE_actual_physical_graph_output_fiber
    {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
    (different : fresh≠header) (unmarked : ¬marks fresh)
    (depth : Nat) (positive : 0<depth)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (wanted : MarkedTowerRefinedSourceSignature) :
    markedTowerRefinedReturnedPrunedMObservation
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length depth
        (markedTowerRefinedNumericWSizeEvaluator cache) cache
        (fun signature => if signature=wanted then 1 else 0)=
      (finiteCardinality ⟨subtypeListing
        (markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth)
        (fun data => markedTowerRefinedOriginalHierarchySignature vertices header marks fresh depth data=wanted)⟩ : Int) :=
  (marked_tower_refined_W_ENTIRE_actual_physical_graph_recurrence vertices header fresh marks
    different unmarked depth positive cache valid _).symm.trans (finite_listing_indicator_count_integer _ _)

end ReducibleFlow.Formal


/-! FR568: literal full-signature W source loops, exact group division and original graph census. -/

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The literal signed-size rejection in `_ttd_W`, expressed without truncated
subtraction. In particular a negative Python `sz_rem` is always rejected. -/
def MarkedTowerRefinedLiteralWGroupRejected
    (size marks : Nat) (em : Bool) (sigma sing j : Nat) : Prop :=
  (j=0 ∧ marks-bitValue em-sigma≠0) ∨
  (0<j ∧ marks-bitValue em-sigma<j) ∨
  size<1+sigma+sing+2*j ∨ (j=0 ∧ size≠1+sigma+sing)

/-- The full-signature source `tmp`, with the original early guards, own-free
factor, source remaining pools, cached M, own tags and ordered child DP. -/
noncomputable def markedTowerRefinedLiteralWTmp
    (childW : MarkedTowerRefinedWDictionaryTable) (size marks : Nat) (em : Bool)
    (sigma sing j depth : Nat) (cache : MarkedTowerRefinedOrbitCache) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  if MarkedTowerRefinedLiteralWGroupRejected size marks em sigma sing j ∨
      markedTowerNumericWParentLabelFactor size marks em sigma sing=0 then [] else
    weightedTableCoalesce (weightedTableScale
      (markedTowerNumericWParentLabelFactor size marks em sigma sing : Int)
      (markedTowerRefinedMChildrenNumerator childW (sing+sigma+j+1) j sigma depth
        (size-1-sigma-sing) (marks-bitValue em-sigma)
        (size-marks-(sing+bitValue (!em))) cache))

/-- The source performs division only after the complete group is coalesced. -/
noncomputable def markedTowerRefinedLiteralWDividedGroup
    (childW : MarkedTowerRefinedWDictionaryTable) (size marks : Nat) (em : Bool)
    (sigma sing j depth : Nat) (cache : MarkedTowerRefinedOrbitCache) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  (markedTowerRefinedLiteralWTmp childW size marks em sigma sing j depth cache).map
    (fun entry => (entry.1,entry.2/(Factorial j : Int)))

/-- The actual source sigma/J/singleton ranges. The outer guard is precisely
the empty Python sigma range when `marks-ownmk+1` is nonpositive. -/
noncomputable def markedTowerRefinedLiteralWOut
    (childW : MarkedTowerRefinedWDictionaryTable) (size marks : Nat) (em : Bool)
    (depth : Nat) (cache : MarkedTowerRefinedOrbitCache) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  if bitValue em≤marks then
    weightedTableCoalesce
      ((List.range (marks-bitValue em+1)).flatMap (fun sigma =>
        (List.range (marks-bitValue em+1)).flatMap (fun j =>
          (List.range size).flatMap (fun sing =>
            markedTowerRefinedLiteralWDividedGroup childW size marks em sigma sing j depth cache))))
  else []

/-- Every accepted dynamic word has the original minimum physical child mass. -/
theorem marked_tower_numeric_W_ENTIRE_dynamic_minimum_size_bound
    (j size proper : Nat) (rows : List MarkedTowerNumericChildRow)
    (member : rows∈markedTowerNumericWChildRowIteration j size proper) : 2*j≤size := by
  have supported := (marked_tower_numeric_W_ENTIRE_dynamic_child_rows_membership j size proper rows).mp member
  have bound : 2*rows.length≤(rows.map (fun row => row.1)).sum := by
    have positive := supported.2.2.2
    clear supported member
    induction rows with
    | nil => simp
    | cons row rows ih =>
      have first := positive row List.mem_cons_self
      have tail := ih (fun r m => positive r (List.mem_cons_of_mem row m))
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      omega
  rw [supported.1,supported.2.1] at bound
  exact bound

/-- Each source early rejection has empty actual child-word support, for
arbitrary signed child W dictionaries. -/
theorem marked_tower_refined_M_ENTIRE_impossible_child_pools_zero
    (sing sigma j depth size proper free : Nat) (exhaust : size=free+proper)
    (impossible : (j=0 ∧ (size≠0 ∨ proper≠0)) ∨ proper<j ∨ size<2*j)
    (childW : MarkedTowerRefinedWDictionaryTable)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedMChildrenNumerator childW
      (sing+sigma+j+1) j sigma depth size proper free cache) consume=0 := by
  rw [marked_tower_refined_M_children_numerator_ENTIRE_literal_arithmetic_rows
    sing sigma j depth size proper free exhaust childW cache valid consume]
  have empty : markedTowerNumericWChildRowIteration j size proper=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro rows member
    have supported := (marked_tower_numeric_W_ENTIRE_dynamic_child_rows_membership j size proper rows).mp member
    rcases impossible with ⟨zero,missing⟩ | large | large
    · have nil : rows=[] := List.length_eq_zero_iff.mp (supported.1.trans zero)
      subst rows
      simp only [List.map_nil,List.sum_nil] at supported
      rcases missing with missing | missing <;> omega
    · have bound := marked_tower_numeric_W_ENTIRE_dynamic_arity_mark_bound j size proper rows member
      omega
    · have bound := marked_tower_numeric_W_ENTIRE_dynamic_minimum_size_bound j size proper rows member
      omega
  rw [empty]
  rfl

/-- The two actual physical pools equal the source's signed remaining size
after the parent owns its header, singleton marks and singleton frees. -/
theorem marked_tower_refined_literal_W_ENTIRE_remaining_pools
    (size marks : Nat) (em : Bool)
    (state : bitValue em≤marks ∧ marks+bitValue (!em)≤size)
    (sigma sing : Nat) (sigmaBound : sigma≤marks-bitValue em)
    (singBound : sing<size-marks-bitValue (!em)+1) :
    size-1-sigma-sing=(size-marks-bitValue (!em)-sing)+(marks-bitValue em-sigma) ∧
    size-marks-(sing+bitValue (!em))=size-marks-bitValue (!em)-sing ∧
    1+sigma+sing≤size := by
  cases em <;> simp only [Bool.not_true,Bool.not_false,bitValue] at * <;> omega

/-- All extra singleton indices in the literal range have zero parent factor. -/
theorem marked_tower_refined_literal_W_ENTIRE_excess_singletons_zero
    (size marks : Nat) (em : Bool)
    (state : bitValue em≤marks ∧ marks+bitValue (!em)≤size)
    (sigma sing : Nat) (large : size-marks-bitValue (!em)+1≤sing) :
    markedTowerNumericWParentLabelFactor size marks em sigma sing=0 := by
  have bound : size-marks<sing+bitValue (!em) := by
    cases em <;> simp only [Bool.not_true,Bool.not_false,bitValue] at * <;> omega
  unfold markedTowerNumericWParentLabelFactor
  rw [binomial_above _ _ bound,Nat.zero_mul,Nat.zero_mul]

/-- The exact signed source guard implies an impossible child iterator on
every normalized, physically supported singleton group. -/
theorem marked_tower_refined_literal_W_ENTIRE_rejection_zero
    (size marks : Nat) (em : Bool)
    (state : bitValue em≤marks ∧ marks+bitValue (!em)≤size)
    (sigma sing j depth : Nat) (sigmaBound : sigma≤marks-bitValue em)
    (singBound : sing<size-marks-bitValue (!em)+1)
    (rejected : MarkedTowerRefinedLiteralWGroupRejected size marks em sigma sing j)
    (childW : MarkedTowerRefinedWDictionaryTable)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedMChildrenNumerator childW
      (sing+sigma+j+1) j sigma depth
      ((size-marks-bitValue (!em)-sing)+(marks-bitValue em-sigma))
      (marks-bitValue em-sigma) (size-marks-bitValue (!em)-sing) cache) consume=0 := by
  have pools := marked_tower_refined_literal_W_ENTIRE_remaining_pools size marks em state sigma sing sigmaBound singBound
  apply marked_tower_refined_M_ENTIRE_impossible_child_pools_zero sing sigma j depth _ _ _ rfl
    _ childW cache valid consume
  unfold MarkedTowerRefinedLiteralWGroupRejected at rejected
  rcases rejected with ⟨zero,missing⟩ | ⟨positive,large⟩ | small | ⟨zero,missing⟩
  · exact Or.inl ⟨zero,Or.inr missing⟩
  · exact Or.inr (Or.inl large)
  · exact Or.inr (Or.inr (by omega))
  · exact Or.inl ⟨zero,Or.inl (by omega)⟩

/-- A zero complete coalesced group stays zero under literal per-key division. -/
theorem marked_tower_refined_ENTIRE_zero_quotient_observation
    {K : Type} [DecidableEq K] (table : FiniteWeightedTable K)
    (unique : (table.map Prod.fst).Nodup) (divisor : Int) (nonzero : divisor≠0)
    (zero : ∀ consume,weightedTableObservation table consume=0) (consume : K → Int) :
    weightedTableObservation (table.map (fun entry => (entry.1,entry.2/divisor))) consume=0 := by
  rw [marked_tower_refined_ENTIRE_exact_quotient_observation table unique divisor nonzero
    (fun key => by unfold weightedTableLookup; rw [zero]; exact ⟨0,by simp⟩),zero,Int.zero_ediv]

/-- Each original rejected or zero-factor group vanishes before and after
complete per-key division, for arbitrary child dictionaries. -/
theorem marked_tower_refined_literal_W_ENTIRE_normalized_zero_group
    (size marks : Nat) (em : Bool)
    (state : bitValue em≤marks ∧ marks+bitValue (!em)≤size)
    (sigma sing j depth : Nat) (sigmaBound : sigma≤marks-bitValue em)
    (singBound : sing<size-marks-bitValue (!em)+1)
    (zero : MarkedTowerRefinedLiteralWGroupRejected size marks em sigma sing j ∨
      markedTowerNumericWParentLabelFactor size marks em sigma sing=0)
    (childW : MarkedTowerRefinedWDictionaryTable)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation
      (markedTowerRefinedNumericWDividedGroup childW size marks em sigma sing j depth cache) consume=0 := by
  unfold markedTowerRefinedNumericWDividedGroup
  apply marked_tower_refined_ENTIRE_zero_quotient_observation _
    (marked_tower_source_table_coalesce_ENTIRE_unique _) _
    (Int.natCast_ne_zero.mpr (Nat.ne_of_gt (factorial_positive _))) _ consume
  intro observe
  rw [weighted_table_coalesce_observation,weighted_table_scale_observation]
  rcases zero with rejected | factor
  · rw [marked_tower_refined_literal_W_ENTIRE_rejection_zero size marks em state sigma sing j depth
      sigmaBound singBound rejected childW cache valid observe,Int.mul_zero]
  · rw [factor,Int.natCast_zero,Int.zero_mul]

/-- The complete original source group and normalized physical-pool group
agree, retaining arbitrary signed child tables and all repeated output keys. -/
theorem marked_tower_refined_literal_W_ENTIRE_group_normalization
    (size marks : Nat) (em : Bool)
    (state : bitValue em≤marks ∧ marks+bitValue (!em)≤size)
    (sigma sing j depth : Nat) (sigmaBound : sigma≤marks-bitValue em)
    (singBound : sing<size-marks-bitValue (!em)+1)
    (childW : MarkedTowerRefinedWDictionaryTable)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation
      (markedTowerRefinedLiteralWDividedGroup childW size marks em sigma sing j depth cache) consume=
    weightedTableObservation
      (markedTowerRefinedNumericWDividedGroup childW size marks em sigma sing j depth cache) consume := by
  unfold markedTowerRefinedLiteralWDividedGroup markedTowerRefinedLiteralWTmp
  split
  · rename_i zero
    have vanished := marked_tower_refined_literal_W_ENTIRE_normalized_zero_group size marks em state
      sigma sing j depth sigmaBound singBound zero childW cache valid consume
    exact vanished.symm
  · have pools := marked_tower_refined_literal_W_ENTIRE_remaining_pools size marks em state
      sigma sing sigmaBound singBound
    rw [pools.1,pools.2.1]
    rfl

/-- Literal source guards discard every extra J before its child DP is run. -/
theorem marked_tower_refined_literal_W_ENTIRE_excess_arity_empty
    (childW : MarkedTowerRefinedWDictionaryTable) (size marks : Nat) (em : Bool)
    (sigma sing j depth : Nat) (large : marks-bitValue em-sigma<j)
    (cache : MarkedTowerRefinedOrbitCache) :
    markedTowerRefinedLiteralWDividedGroup childW size marks em sigma sing j depth cache=[] := by
  have rejected : MarkedTowerRefinedLiteralWGroupRejected size marks em sigma sing j :=
    Or.inr (Or.inl ⟨by omega,large⟩)
  simp only [markedTowerRefinedLiteralWDividedGroup,markedTowerRefinedLiteralWTmp,
    ite_eq_left (Or.inl rejected),List.map_nil]

/-- Literal source factor guards discard every extra singleton. -/
theorem marked_tower_refined_literal_W_ENTIRE_excess_singletons_empty
    (size marks : Nat) (em : Bool)
    (state : bitValue em≤marks ∧ marks+bitValue (!em)≤size)
    (sigma sing j depth : Nat) (large : size-marks-bitValue (!em)+1≤sing)
    (childW : MarkedTowerRefinedWDictionaryTable) (cache : MarkedTowerRefinedOrbitCache) :
    markedTowerRefinedLiteralWDividedGroup childW size marks em sigma sing j depth cache=[] := by
  have factor := marked_tower_refined_literal_W_ENTIRE_excess_singletons_zero size marks em state sigma sing large
  simp only [markedTowerRefinedLiteralWDividedGroup,markedTowerRefinedLiteralWTmp,
    ite_eq_left (Or.inr factor),List.map_nil]

/-- The ENTIRE source's broad J/singleton loops, signed remaining-size guards,
remaining pools and complete-group division equal the proved normalized step.
There is no smaller-W correctness or prescribed grammar hypothesis. -/
theorem marked_tower_refined_literal_W_ENTIRE_source_loop_normalization
    (size marks : Nat) (em : Bool)
    (state : bitValue em≤marks ∧ marks+bitValue (!em)≤size)
    (depth : Nat) (childW : MarkedTowerRefinedWDictionaryTable)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedLiteralWOut childW size marks em depth cache) consume=
      weightedTableObservation (markedTowerRefinedNumericWStep childW cache size marks em depth) consume := by
  have flatten {I : Type} (indices : List I)
      (table : I → FiniteWeightedTable MarkedTowerRefinedSourceSignature) :
      weightedTableObservation (indices.flatMap table) consume=
        (indices.map (fun i => weightedTableObservation (table i) consume)).sum :=
    flat_map_weight_sum_integer indices table (fun entry => entry.2*consume entry.1)
  have singletonRange : size-marks-bitValue (!em)+1≤size := by
    cases em <;> simp only [Bool.not_true,Bool.not_false,bitValue] at * <;> omega
  unfold markedTowerRefinedLiteralWOut markedTowerRefinedNumericWStep
  rw [ite_eq_left state.1,ite_eq_left state,weighted_table_coalesce_observation,
    weighted_table_coalesce_observation,flatten,flatten]
  apply congrArg List.sum
  apply List.map_congr_left
  intro sigma sigmaMember
  have sigmaBound : sigma≤marks-bitValue em := by have bound := List.mem_range.mp sigmaMember; omega
  rw [flatten,flatten]
  calc
    _=((List.range (marks-bitValue em-sigma+1)).map (fun j =>
        weightedTableObservation ((List.range size).flatMap (fun sing =>
          markedTowerRefinedLiteralWDividedGroup childW size marks em sigma sing j depth cache)) consume)).sum := by
      apply marked_tower_refined_ENTIRE_range_zero_tail
      · omega
      · intro j large
        rw [flatten]
        have zero : ∀ sing,weightedTableObservation
            (markedTowerRefinedLiteralWDividedGroup childW size marks em sigma sing j depth cache) consume=0 := by
          intro sing
          rw [marked_tower_refined_literal_W_ENTIRE_excess_arity_empty childW size marks em sigma sing j depth
            (by omega) cache]
          rfl
        simp only [zero,sum_map_zero_integer]
    _=_ := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro j _
      rw [flatten,flatten]
      calc
        _=((List.range (size-marks-bitValue (!em)+1)).map (fun sing =>
            weightedTableObservation
              (markedTowerRefinedLiteralWDividedGroup childW size marks em sigma sing j depth cache) consume)).sum := by
          apply marked_tower_refined_ENTIRE_range_zero_tail _ _ singletonRange
          intro sing large
          rw [marked_tower_refined_literal_W_ENTIRE_excess_singletons_empty size marks em state
            sigma sing j depth large childW cache]
          rfl
        _=_ := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro sing singMember
          exact marked_tower_refined_literal_W_ENTIRE_group_normalization size marks em state
            sigma sing j depth sigmaBound (List.mem_range.mp singMember) childW cache valid consume

/-- The natural guard is exactly the source guard with Python signed
remaining marks/size, on every actual sigma loop index. -/
theorem marked_tower_refined_literal_W_ENTIRE_signed_guard
    (size marks : Nat) (em : Bool) (sigma sing j : Nat)
    (marked : bitValue em≤marks) (sigmaBound : sigma≤marks-bitValue em) :
    MarkedTowerRefinedLiteralWGroupRejected size marks em sigma sing j ↔
      (j=0 ∧ (marks : Int)-(bitValue em : Int)-(sigma : Int)≠0) ∨
      (0<j ∧ (marks : Int)-(bitValue em : Int)-(sigma : Int)<(j : Int)) ∨
      (size : Int)-1-(sigma : Int)-(sing : Int)<2*(j : Int) ∨
      (j=0 ∧ (size : Int)-1-(sigma : Int)-(sing : Int)≠0) := by
  unfold MarkedTowerRefinedLiteralWGroupRejected
  omega

/-- Every complete literal source tmp has exact J! division, at every output
key, including collisions, repeated rows and absent keys. -/
theorem marked_tower_refined_literal_W_ENTIRE_tmp_divisible
    (size marks : Nat) (em : Bool)
    (state : bitValue em≤marks ∧ marks+bitValue (!em)≤size)
    (sigma sing j depth : Nat) (positive : 0<depth) (sigmaBound : sigma≤marks-bitValue em)
    (childW : MarkedTowerRefinedWDictionaryTable)
    (agree : ∀ child,child<size → ∀ childMarks childEntry childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (childW child childMarks childEntry childDepth) observe=
        weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW child childMarks childEntry childDepth) observe)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (wanted : MarkedTowerRefinedSourceSignature) :
    (Factorial j : Int)∣weightedTableLookup
      (markedTowerRefinedLiteralWTmp childW size marks em sigma sing j depth cache) wanted := by
  unfold markedTowerRefinedLiteralWTmp
  split
  · exact ⟨0,rfl⟩
  · rename_i accepted
    have factor : markedTowerNumericWParentLabelFactor size marks em sigma sing≠0 :=
      fun zero => accepted (Or.inr zero)
    have singBound : sing<size-marks-bitValue (!em)+1 := by
      by_cases bounded : sing<size-marks-bitValue (!em)+1
      · exact bounded
      · exact False.elim (factor (marked_tower_refined_literal_W_ENTIRE_excess_singletons_zero size marks em state
          sigma sing (by omega)))
    have arityBound : j≤marks-bitValue em-sigma := by
      by_cases bounded : j≤marks-bitValue em-sigma
      · exact bounded
      · exact False.elim (accepted (Or.inl (Or.inr (Or.inl ⟨by omega,by omega⟩))))
    have pools := marked_tower_refined_literal_W_ENTIRE_remaining_pools size marks em state
      sigma sing sigmaBound singBound
    unfold weightedTableLookup
    rw [weighted_table_coalesce_observation,weighted_table_scale_observation,pools.1,pools.2.1,
      marked_tower_refined_numeric_W_ENTIRE_parent_label_factor size marks em state,
      Int.natCast_mul,Int.mul_assoc]
    exact Int.dvd_mul_of_dvd_right
      (marked_tower_numeric_hierarchy_ENTIRE_fixed_W_group_divisible size marks em state
        sigma sing j depth positive sigmaBound singBound arityBound childW agree cache valid _)

/-- Literal per-complete-group `divmod` always has zero remainder and yields
exactly the whole tmp observation divided by J!, not a termwise truncation. -/
theorem marked_tower_refined_literal_W_ENTIRE_group_divmod
    (size marks : Nat) (em : Bool)
    (state : bitValue em≤marks ∧ marks+bitValue (!em)≤size)
    (sigma sing j depth : Nat) (positive : 0<depth) (sigmaBound : sigma≤marks-bitValue em)
    (childW : MarkedTowerRefinedWDictionaryTable)
    (agree : ∀ child,child<size → ∀ childMarks childEntry childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (childW child childMarks childEntry childDepth) observe=
        weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW child childMarks childEntry childDepth) observe)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation
      (markedTowerRefinedLiteralWDividedGroup childW size marks em sigma sing j depth cache) consume=
      weightedTableObservation
        (markedTowerRefinedLiteralWTmp childW size marks em sigma sing j depth cache) consume/(Factorial j : Int) ∧
    ∀ wanted,weightedTableLookup
      (markedTowerRefinedLiteralWTmp childW size marks em sigma sing j depth cache) wanted % (Factorial j : Int)=0 := by
  constructor
  · unfold markedTowerRefinedLiteralWDividedGroup
    apply marked_tower_refined_ENTIRE_exact_quotient_observation _ _ _
      (Int.natCast_ne_zero.mpr (Nat.ne_of_gt (factorial_positive _)))
      (marked_tower_refined_literal_W_ENTIRE_tmp_divisible size marks em state sigma sing j depth
        positive sigmaBound childW agree cache valid) consume
    unfold markedTowerRefinedLiteralWTmp
    split
    · exact List.nodup_nil
    · exact marked_tower_source_table_coalesce_ENTIRE_unique _
  · intro wanted
    obtain ⟨multiple,same⟩ := marked_tower_refined_literal_W_ENTIRE_tmp_divisible size marks em state
      sigma sing j depth positive sigmaBound childW agree cache valid wanted
    rw [same]
    exact Int.mul_emod_right _ _

/-- Caller-valid source arguments with an impossible entry color have an
empty entire source table; no default-zero graph assumption is used. -/
theorem marked_tower_refined_literal_W_ENTIRE_invalid_entry_empty
    (size marks : Nat) (em : Bool) (within : marks≤size)
    (invalid : ¬(bitValue em≤marks ∧ marks+bitValue (!em)≤size))
    (depth : Nat) (childW : MarkedTowerRefinedWDictionaryTable)
    (cache : MarkedTowerRefinedOrbitCache) :
    markedTowerRefinedLiteralWOut childW size marks em depth cache=[] := by
  by_cases marked : bitValue em≤marks
  · cases em with
    | true => exact False.elim (invalid ⟨marked,by simpa only [Bool.not_true,bitValue,Nat.add_zero] using within⟩)
    | false =>
      have same : size=marks := by simp only [Bool.not_false,bitValue] at invalid; omega
      subst size
      have empty : ∀ sigma sing j,
          markedTowerRefinedLiteralWDividedGroup childW marks marks false sigma sing j depth cache=[] := by
        intro sigma sing j
        have factor : markedTowerNumericWParentLabelFactor marks marks false sigma sing=0 := by
          unfold markedTowerNumericWParentLabelFactor
          simp only [Nat.sub_self,Bool.not_false,bitValue]
          rw [binomial_above 0 (sing+1) (by omega),Nat.zero_mul,Nat.zero_mul]
        simp only [markedTowerRefinedLiteralWDividedGroup,markedTowerRefinedLiteralWTmp,
          ite_eq_left (Or.inr factor),List.map_nil]
      have erase {I K : Type} (rows : List I) : rows.flatMap (fun _ => ([] : List K))=[] := by
        induction rows with
        | nil => rfl
        | cons row rows ih => simpa only [List.flatMap_cons,List.nil_append] using ih
      simp only [markedTowerRefinedLiteralWOut,ite_eq_left marked,empty,erase,weightedTableCoalesce]
  · simp only [markedTowerRefinedLiteralWOut,ite_eq_right marked]

/-- On EVERY actual caller-valid size/mark pair, the literal broad source
loops count the ENTIRE original graph/tag population using smaller W only. -/
theorem marked_tower_refined_literal_W_ENTIRE_source_out_original_graph
    (size marks : Nat) (em : Bool) (within : marks≤size)
    (depth : Nat) (positive : 0<depth) (childW : MarkedTowerRefinedWDictionaryTable)
    (agree : ∀ child,child<size → ∀ childMarks childEntry childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (childW child childMarks childEntry childDepth) observe=
        weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW child childMarks childEntry childDepth) observe)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedLiteralWOut childW size marks em depth cache) consume=
      weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW size marks em depth) consume := by
  by_cases state : bitValue em≤marks ∧ marks+bitValue (!em)≤size
  · rw [marked_tower_refined_literal_W_ENTIRE_source_loop_normalization size marks em state
      depth childW cache valid consume]
    exact marked_tower_refined_numeric_W_ENTIRE_step_original_graph
      size marks em depth positive childW agree cache valid consume
  · rw [marked_tower_refined_literal_W_ENTIRE_invalid_entry_empty size marks em within state depth childW cache]
    simp only [markedTowerNumericMixedEntryHierarchyGraphW,ite_eq_right state]

/-- A total mathematical W port: the source loops on their full actual caller
domain `marks≤size`, with an empty extension outside that domain. The Python
source is not claimed to define negative-binomial calls outside its domain. -/
noncomputable def markedTowerRefinedLiteralWStep
    (childW : MarkedTowerRefinedWDictionaryTable) (cache : MarkedTowerRefinedOrbitCache) :
    MarkedTowerRefinedWDictionaryTable := fun size marks em depth =>
  if marks≤size then markedTowerRefinedLiteralWOut childW size marks em depth cache else []

theorem marked_tower_refined_literal_W_ENTIRE_step_original_graph
    (size marks : Nat) (em : Bool) (depth : Nat) (positive : 0<depth)
    (childW : MarkedTowerRefinedWDictionaryTable)
    (agree : ∀ child,child<size → ∀ childMarks childEntry childDepth,0<childDepth → ∀ observe,
      weightedTableObservation (childW child childMarks childEntry childDepth) observe=
        weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW child childMarks childEntry childDepth) observe)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedLiteralWStep childW cache size marks em depth) consume=
      weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW size marks em depth) consume := by
  unfold markedTowerRefinedLiteralWStep
  split
  · rename_i within
    exact marked_tower_refined_literal_W_ENTIRE_source_out_original_graph size marks em within
      depth positive childW agree cache valid consume
  · rename_i outside
    have invalid : ¬(bitValue em≤marks ∧ marks+bitValue (!em)≤size) := by omega
    simp only [markedTowerNumericMixedEntryHierarchyGraphW,ite_eq_right invalid]

/-- The literal complete-signature W loops iterated by physical-size fuel. -/
noncomputable def markedTowerRefinedLiteralWFuelEvaluator
    (cache : MarkedTowerRefinedOrbitCache) : Nat → MarkedTowerRefinedWDictionaryTable
  | 0 => fun _ _ _ _ => []
  | fuel+1 => markedTowerRefinedLiteralWStep (markedTowerRefinedLiteralWFuelEvaluator cache fuel) cache

/-- Every size and positive ancestor depth, EVERY complete signed consumer and
EVERY adequate fuel have the ENTIRE original graph census under the literal
source loops. No smaller-W correctness premise remains. -/
theorem marked_tower_refined_literal_W_ENTIRE_fuel_evaluator_original_graph
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (fuel size marks : Nat) (em : Bool) (depth : Nat) (positive : 0<depth)
    (enough : size≤fuel) (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedLiteralWFuelEvaluator cache fuel size marks em depth) consume=
      weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW size marks em depth) consume := by
  induction fuel generalizing size marks em depth consume with
  | zero =>
    have empty : size=0 := by omega
    subst size
    have invalid : ¬(bitValue em≤marks ∧ marks+bitValue (!em)≤0) := by
      cases em <;> simp only [Bool.not_true,Bool.not_false,bitValue] <;> omega
    simp only [markedTowerRefinedLiteralWFuelEvaluator,markedTowerNumericMixedEntryHierarchyGraphW,
      ite_eq_right invalid]
  | succ fuel ih =>
    apply marked_tower_refined_literal_W_ENTIRE_step_original_graph
      size marks em depth positive (markedTowerRefinedLiteralWFuelEvaluator cache fuel)
      (fun child smaller childMarks childEntry childDepth childPositive observe =>
        ih child childMarks childEntry childDepth childPositive (by omega) observe) cache valid consume

noncomputable def markedTowerRefinedLiteralWSizeEvaluator
    (cache : MarkedTowerRefinedOrbitCache) : MarkedTowerRefinedWDictionaryTable :=
  fun size marks em depth => markedTowerRefinedLiteralWFuelEvaluator cache size size marks em depth

theorem marked_tower_refined_literal_W_ENTIRE_size_evaluator_original_graph
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (size marks : Nat) (em : Bool) (depth : Nat) (positive : 0<depth)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedLiteralWSizeEvaluator cache size marks em depth) consume=
      weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW size marks em depth) consume :=
  marked_tower_refined_literal_W_ENTIRE_fuel_evaluator_original_graph
    cache valid size size marks em depth positive (Nat.le_refl _) consume

/-- On the entire genuine caller domain, the computed W dictionary obeys the
literal source's broad loops, exact signed guard and remaining-pool formulas. -/
theorem marked_tower_refined_literal_W_ENTIRE_size_evaluator_source_equation
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (size marks : Nat) (em : Bool) (within : marks≤size)
    (depth : Nat) (positive : 0<depth) (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedLiteralWSizeEvaluator cache size marks em depth) consume=
      weightedTableObservation
        (markedTowerRefinedLiteralWOut (markedTowerRefinedLiteralWSizeEvaluator cache)
          size marks em depth cache) consume :=
  (marked_tower_refined_literal_W_ENTIRE_size_evaluator_original_graph
    cache valid size marks em depth positive consume).trans
      (marked_tower_refined_literal_W_ENTIRE_source_out_original_graph size marks em within depth positive
        (markedTowerRefinedLiteralWSizeEvaluator cache)
        (fun child _ childMarks childEntry childDepth childPositive observe =>
          marked_tower_refined_literal_W_ENTIRE_size_evaluator_original_graph
            cache valid child childMarks childEntry childDepth childPositive observe) cache valid consume).symm

/-- Every full original graph/tag output fiber is counted by the literal W
loops, absent outputs included, with the independent entry multiplicity. -/
theorem marked_tower_refined_literal_W_ENTIRE_size_evaluator_output_fiber
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (size marks : Nat) (em : Bool) (depth : Nat) (positive : 0<depth)
    (wanted : MarkedTowerRefinedSourceSignature) :
    weightedTableLookup (markedTowerRefinedLiteralWSizeEvaluator cache size marks em depth) wanted=
      if bitValue em≤marks ∧ marks+bitValue (!em)≤size then
        ((if em then 1 else size-marks : Nat) : Int)*
          (finiteCardinality ⟨subtypeListing
            (markedTowerNumericHierarchyGraphDataListing (size,marks,em) depth)
            (fun data => markedTowerNumericHierarchyGraphDataSignature (size,marks,em) depth data=wanted)⟩ : Int)
      else 0 := by
  unfold weightedTableLookup
  rw [marked_tower_refined_literal_W_ENTIRE_size_evaluator_original_graph
    cache valid size marks em depth positive]
  unfold markedTowerNumericMixedEntryHierarchyGraphW
  split
  · rw [weighted_table_scale_observation,
      marked_tower_numeric_hierarchy_ENTIRE_fixed_entry_graph_W_observation (size,marks,em) depth,
      finite_listing_indicator_count_integer]
  · rfl

/-- The actual source divmod assertion is discharged at EVERY literal W
outer-loop group by the recursively computed W dictionaries themselves. -/
theorem marked_tower_refined_literal_W_ENTIRE_size_evaluator_group_divmod
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (size marks : Nat) (em : Bool)
    (state : bitValue em≤marks ∧ marks+bitValue (!em)≤size)
    (sigma sing j depth : Nat) (positive : 0<depth) (sigmaBound : sigma≤marks-bitValue em)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation
      (markedTowerRefinedLiteralWDividedGroup (markedTowerRefinedLiteralWSizeEvaluator cache)
        size marks em sigma sing j depth cache) consume=
      weightedTableObservation
        (markedTowerRefinedLiteralWTmp (markedTowerRefinedLiteralWSizeEvaluator cache)
          size marks em sigma sing j depth cache) consume/(Factorial j : Int) ∧
    ∀ wanted,weightedTableLookup
      (markedTowerRefinedLiteralWTmp (markedTowerRefinedLiteralWSizeEvaluator cache)
        size marks em sigma sing j depth cache) wanted % (Factorial j : Int)=0 :=
  marked_tower_refined_literal_W_ENTIRE_group_divmod size marks em state sigma sing j depth positive
    sigmaBound (markedTowerRefinedLiteralWSizeEvaluator cache)
    (fun child _ childMarks childEntry childDepth childPositive observe =>
      marked_tower_refined_literal_W_ENTIRE_size_evaluator_original_graph
        cache valid child childMarks childEntry childDepth childPositive observe) cache valid consume

/-- The entire actual physical returned graph population is evaluated using
literal-source W recursion, not an assumed child graph dictionary. -/
theorem marked_tower_refined_literal_W_ENTIRE_actual_physical_graph_recurrence
    {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
    (different : fresh≠header) (unmarked : ¬marks fresh)
    (depth : Nat) (positive : 0<depth)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    ((markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth).elements.map
      (fun data => consume (markedTowerRefinedOriginalHierarchySignature vertices header marks fresh depth data))).sum=
      markedTowerRefinedReturnedPrunedMObservation
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length depth
        (markedTowerRefinedLiteralWSizeEvaluator cache) cache consume :=
  (marked_tower_returned_ENTIRE_original_graph_cached_M_recurrence vertices header fresh marks
    different unmarked depth (markedTowerRefinedLiteralWSizeEvaluator cache)
    (fun child _ childMarks childEntry childDepth childPositive observe =>
      marked_tower_refined_literal_W_ENTIRE_size_evaluator_original_graph
        cache valid child childMarks childEntry childDepth childPositive observe)
    cache valid positive consume).trans
      (marked_tower_refined_returned_ENTIRE_cached_M_remaining_mark_pruning _ _ _ _ cache valid consume)

/-- Every full output fiber of the original physical returned graph domain
has the literal-source W/M value, with all physical labels and pins retained. -/
theorem marked_tower_refined_literal_W_ENTIRE_actual_physical_graph_output_fiber
    {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
    (different : fresh≠header) (unmarked : ¬marks fresh)
    (depth : Nat) (positive : 0<depth)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (wanted : MarkedTowerRefinedSourceSignature) :
    markedTowerRefinedReturnedPrunedMObservation
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length depth
        (markedTowerRefinedLiteralWSizeEvaluator cache) cache
        (fun signature => if signature=wanted then 1 else 0)=
      (finiteCardinality ⟨subtypeListing
        (markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth)
        (fun data => markedTowerRefinedOriginalHierarchySignature vertices header marks fresh depth data=wanted)⟩ : Int) :=
  (marked_tower_refined_literal_W_ENTIRE_actual_physical_graph_recurrence vertices header fresh marks
    different unmarked depth positive cache valid _).symm.trans (finite_listing_indicator_count_integer _ _)

end ReducibleFlow.Formal


/-! FR569: actual child-options/lift/children memo execution and whole physical child graph/source census. -/

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

abbrev MarkedTowerRefinedChildOptionsCacheKey := MarkedTowerNumericChildRow × Nat × (Nat×Bool)
abbrev MarkedTowerRefinedChildrenCacheKey := Nat × Nat × Nat × Nat × Nat × List (Nat×Bool)

def MarkedTowerRefinedWRuntimeTableCorrect (key : MarkedTowerWCacheKey)
    (table : FiniteWeightedTable MarkedTowerRefinedSourceSignature) : Prop :=
  ∀ _depthPositive : 0<key.2.2.2,∀ consume,weightedTableObservation table consume=
    weightedTableObservation
      (markedTowerNumericMixedEntryHierarchyGraphW key.1 key.2.1 key.2.2.1 key.2.2.2) consume

def MarkedTowerRefinedChildOptionsRuntimeTableCorrect (key : MarkedTowerRefinedChildOptionsCacheKey)
    (table : FiniteWeightedTable MarkedTowerRefinedSourceSignature) : Prop :=
  ∀ consume,weightedTableObservation table consume=weightedTableObservation
    (markedTowerRefinedChildrenRowOptions markedTowerNumericMixedEntryHierarchyGraphW key.2.1 key.1 key.2.2) consume

def MarkedTowerRefinedChildrenRuntimeTableCorrect (key : MarkedTowerRefinedChildrenCacheKey)
    (table : FiniteWeightedTable MarkedTowerRefinedSourceSignature) : Prop :=
  key.2.2.2.2.2.length=key.2.2.1 → ∀ consume,weightedTableObservation table consume=
    weightedTableObservation (markedTowerRefinedChildrenDictionary markedTowerNumericMixedEntryHierarchyGraphW
      key.2.2.2.1 key.2.2.2.2.2 key.1 key.2.1 key.2.2.2.2.1) consume

/-- The distinct source namespaces are retained through every nested call. -/
structure MarkedTowerRefinedRuntimeCache where
  orbits : MarkedTowerRefinedOrbitCache
  lift : MarkedTowerRefinedLiftCache
  w : List (MarkedTowerWCacheKey × FiniteWeightedTable MarkedTowerRefinedSourceSignature)
  options : List (MarkedTowerRefinedChildOptionsCacheKey × FiniteWeightedTable MarkedTowerRefinedSourceSignature)
  children : List (MarkedTowerRefinedChildrenCacheKey × FiniteWeightedTable MarkedTowerRefinedSourceSignature)

structure MarkedTowerRefinedRuntimeCacheModels (cache : MarkedTowerRefinedRuntimeCache) : Prop where
  orbits : MarkedTowerRefinedOrbitCacheModels cache.orbits
  lift : MarkedTowerRefinedLiftCacheModels cache.lift
  w : MarkedTowerSourceMemoModels MarkedTowerRefinedWRuntimeTableCorrect cache.w
  options : MarkedTowerSourceMemoModels MarkedTowerRefinedChildOptionsRuntimeTableCorrect cache.options
  children : MarkedTowerSourceMemoModels MarkedTowerRefinedChildrenRuntimeTableCorrect cache.children

abbrev MarkedTowerRefinedRuntimeWQuery := Nat → Nat → Bool → Nat →
  MarkedTowerRefinedRuntimeCache → FiniteWeightedTable MarkedTowerRefinedSourceSignature × MarkedTowerRefinedRuntimeCache

def MarkedTowerRefinedRuntimeWQueryModels (parent : Nat) (query : MarkedTowerRefinedRuntimeWQuery) : Prop :=
  ∀ size,size<parent → ∀ marks em depth,0<depth → ∀ cache,MarkedTowerRefinedRuntimeCacheModels cache →
    (∀ consume,weightedTableObservation (query size marks em depth cache).1 consume=
      weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW size marks em depth) consume) ∧
    MarkedTowerRefinedRuntimeCacheModels (query size marks em depth cache).2

/-- An actual child-options miss visits each stored W row and calls the
coverage-lift LRU before adding the signed row product to its own dictionary. -/
noncomputable def markedTowerRefinedRuntimeChildOptionAt (targets depth : Nat) (flag : Bool)
    (entry : MarkedTowerRefinedSourceSignature × Int) (cache : MarkedTowerRefinedRuntimeCache) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × MarkedTowerRefinedRuntimeCache :=
  let signature := entry.1
  let hp := signature.1.take depth
  let op := signature.2.1.take depth
  let ac := hp.sum+(op.map List.length).sum
  if decide (0<ac)=flag then
    let run := markedTowerRefinedLiftCached targets op
      (signature.1.getD depth 0) hp.sum (signature.2.1.getD depth []) cache.lift
    (weightedTableScale entry.2 (weightedTablePushforward
      (fun lifted => (hp,lifted.1,sortedMassList (signature.2.2++lifted.2)))
      (weightedTableRemoveZeros run.1)),{cache with lift := run.2})
  else ([],cache)

theorem marked_tower_refined_runtime_child_option_ENTIRE_lift_cache
    (targets depth : Nat) (flag : Bool) (entry : MarkedTowerRefinedSourceSignature × Int)
    (cache : MarkedTowerRefinedRuntimeCache) (valid : MarkedTowerRefinedRuntimeCacheModels cache)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedRuntimeChildOptionAt targets depth flag entry cache).1 consume=
      entry.2*weightedTableObservation (markedTowerRefinedChildOptionAt targets depth flag entry.1) consume ∧
    MarkedTowerRefinedRuntimeCacheModels (markedTowerRefinedRuntimeChildOptionAt targets depth flag entry cache).2 := by
  unfold markedTowerRefinedRuntimeChildOptionAt markedTowerRefinedChildOptionAt
  dsimp only
  split
  · have lifted := marked_tower_refined_lift_cached_ENTIRE_payload targets (entry.1.2.1.take depth)
      (entry.1.1.getD depth 0) (entry.1.1.take depth).sum (entry.1.2.1.getD depth []) cache.lift valid.lift
    exact ⟨by rw [weighted_table_scale_observation,lifted.1],
      ⟨valid.orbits,lifted.2,valid.w,valid.options,valid.children⟩⟩
  · exact ⟨(Int.mul_zero _).symm,valid⟩

noncomputable def markedTowerRefinedRuntimeChildOptions
    (query : MarkedTowerRefinedRuntimeWQuery) (row : MarkedTowerNumericChildRow)
    (depth : Nat) (input : Nat×Bool) (cache : MarkedTowerRefinedRuntimeCache) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × MarkedTowerRefinedRuntimeCache :=
  let key := (row,depth,input)
  match markedTowerSourceMemoFind key cache.options with
  | some table => (table,cache)
  | none =>
    let sub := query row.1 row.2.1 row.2.2 (depth+1) cache
    let run := markedTowerLevelStateFlatMap (markedTowerRefinedRuntimeChildOptionAt input.1 depth input.2) sub.1 sub.2
    let table := weightedTableCoalesce run.1
    (table,{run.2 with options := markedTowerSourceMemoStore key table run.2.options})

/-- The whole child-options LRU has the exact original graph/source value,
retaining the called W state and EVERY visited lift-cache update. -/
theorem marked_tower_refined_runtime_child_options_ENTIRE_execution
    (query : MarkedTowerRefinedRuntimeWQuery) (parent : Nat)
    (callback : MarkedTowerRefinedRuntimeWQueryModels parent query)
    (row : MarkedTowerNumericChildRow) (smaller : row.1<parent) (depth : Nat) (input : Nat×Bool)
    (cache : MarkedTowerRefinedRuntimeCache) (valid : MarkedTowerRefinedRuntimeCacheModels cache) :
    (∀ consume,weightedTableObservation (markedTowerRefinedRuntimeChildOptions query row depth input cache).1 consume=
      weightedTableObservation
        (markedTowerRefinedChildrenRowOptions markedTowerNumericMixedEntryHierarchyGraphW depth row input) consume) ∧
    MarkedTowerRefinedRuntimeCacheModels (markedTowerRefinedRuntimeChildOptions query row depth input cache).2 := by
  cases found : markedTowerSourceMemoFind (row,depth,input) cache.options with
  | some table =>
    simp only [markedTowerRefinedRuntimeChildOptions,found]
    exact ⟨marked_tower_source_memo_ENTIRE_find _ _ _ valid.options table found,valid⟩
  | none =>
    let sub := query row.1 row.2.1 row.2.2 (depth+1) cache
    let run := markedTowerLevelStateFlatMap (markedTowerRefinedRuntimeChildOptionAt input.1 depth input.2) sub.1 sub.2
    have called := callback row.1 smaller row.2.1 row.2.2 (depth+1) (by omega) cache valid
    have executed : ∀ consume,weightedTableObservation run.1 consume=
        weightedTableObservation
          (markedTowerRefinedChildrenRowOptions markedTowerNumericMixedEntryHierarchyGraphW depth row input) consume ∧
        MarkedTowerRefinedRuntimeCacheModels run.2 := by
      intro consume
      have loop := marked_tower_refined_state_flatMap_ENTIRE_observation MarkedTowerRefinedRuntimeCacheModels
        (markedTowerRefinedRuntimeChildOptionAt input.1 depth input.2)
        (fun entry => weightedTableScale entry.2 (markedTowerRefinedChildOptionAt input.1 depth input.2 entry.1))
        consume sub.1 (fun entry _ current models =>
          (marked_tower_refined_runtime_child_option_ENTIRE_lift_cache input.1 depth input.2 entry current models consume).imp
            (fun h => h.trans (weighted_table_scale_observation _ _ _).symm) id) sub.2 called.2
      refine ⟨loop.1.trans ?_,loop.2⟩
      change weightedTableObservation
        (weightedTableBind sub.1 (markedTowerRefinedChildOptionAt input.1 depth input.2)) consume=_
      rw [weighted_table_bind_observation,called.1]
      exact (marked_tower_refined_child_options_ENTIRE_consumer input.1 depth input.2 _ consume).symm
    have tableCorrect : MarkedTowerRefinedChildOptionsRuntimeTableCorrect (row,depth,input)
        (weightedTableCoalesce run.1) := by
      intro consume
      rw [weighted_table_coalesce_observation]
      exact (executed consume).1
    have last := (executed (fun _ => 0)).2
    simp only [markedTowerRefinedRuntimeChildOptions,found]
    exact ⟨tableCorrect,⟨last.orbits,last.lift,last.w,
      marked_tower_source_memo_ENTIRE_store _ _ _ _ last.options tableCorrect,last.children⟩⟩

/-- Child options are queried before the label-factor skip. Their cache state
is retained even when the current remaining-label factor vanishes. -/
noncomputable def markedTowerRefinedRuntimeRow
    (query : MarkedTowerRefinedRuntimeWQuery) (depth : Nat) (input : Nat×Bool)
    (state : MarkedTowerRefinedChildrenState) (row : MarkedTowerNumericChildRow)
    (cache : MarkedTowerRefinedRuntimeCache) :
    FiniteWeightedTable MarkedTowerRefinedChildrenState × MarkedTowerRefinedRuntimeCache :=
  if state.2.2.1<row.1-row.2.1 then ([],cache) else
    let run := markedTowerRefinedRuntimeChildOptions query row depth input cache
    let labels := markedTowerRefinedChildrenLabelFactor state.2.2.1 state.2.1 row
    (if labels=0 then [] else weightedTableScale (labels : Int)
      (weightedTablePushforward (markedTowerRefinedChildrenAdvance depth row state) run.1),run.2)

theorem marked_tower_refined_runtime_row_ENTIRE_execution
    (query : MarkedTowerRefinedRuntimeWQuery) (parent : Nat)
    (callback : MarkedTowerRefinedRuntimeWQueryModels parent query)
    (depth : Nat) (input : Nat×Bool) (state : MarkedTowerRefinedChildrenState)
    (row : MarkedTowerNumericChildRow) (smaller : row.1<parent)
    (cache : MarkedTowerRefinedRuntimeCache) (valid : MarkedTowerRefinedRuntimeCacheModels cache) :
    (∀ consume,weightedTableObservation (markedTowerRefinedRuntimeRow query depth input state row cache).1 consume=
      weightedTableObservation
        (markedTowerRefinedChildrenRowTransition markedTowerNumericMixedEntryHierarchyGraphW depth input state row) consume) ∧
    MarkedTowerRefinedRuntimeCacheModels (markedTowerRefinedRuntimeRow query depth input state row cache).2 := by
  unfold markedTowerRefinedRuntimeRow markedTowerRefinedChildrenRowTransition
  split
  · exact ⟨fun _ => rfl,valid⟩
  · have run := marked_tower_refined_runtime_child_options_ENTIRE_execution
      query parent callback row smaller depth input cache valid
    refine ⟨?_,run.2⟩
    intro consume
    dsimp only
    split
    · rfl
    · rw [weighted_table_scale_observation,weighted_table_scale_observation,
        weighted_table_pushforward_observation,weighted_table_pushforward_observation,run.1]

/-- Physical remaining size never increases, including zero-weight rows and
arbitrary cache payloads. This is a property of the actual update expression. -/
theorem marked_tower_refined_runtime_row_ENTIRE_remaining_bound
    (query : MarkedTowerRefinedRuntimeWQuery) (depth : Nat) (input : Nat×Bool)
    (state : MarkedTowerRefinedChildrenState) (row : MarkedTowerNumericChildRow)
    (cache : MarkedTowerRefinedRuntimeCache) :
    WeightedTableKeyProperty (fun next : MarkedTowerRefinedChildrenState => next.1≤state.1)
      (markedTowerRefinedRuntimeRow query depth input state row cache).1 := by
  unfold markedTowerRefinedRuntimeRow
  split
  · intro entry member; cases member
  · dsimp only
    split
    · intro entry member; cases member
    · intro entry member
      obtain ⟨scaled,inside,rfl⟩ := List.mem_map.mp member
      obtain ⟨original,_,rfl⟩ := List.mem_map.mp inside
      exact Nat.sub_le _ _

/-- Cache-threaded flatMap preserves a literal key property through every
visited branch, independent of coefficients and dictionary collision order. -/
theorem marked_tower_refined_runtime_flatMap_ENTIRE_key_property
    {I K : Type} (visit : I → MarkedTowerRefinedRuntimeCache → FiniteWeightedTable K × MarkedTowerRefinedRuntimeCache)
    (indices : List I) (allowed : K → Prop)
    (correct : ∀ i∈indices,∀ cache,WeightedTableKeyProperty allowed (visit i cache).1)
    (cache : MarkedTowerRefinedRuntimeCache) :
    WeightedTableKeyProperty allowed (markedTowerLevelStateFlatMap visit indices cache).1 := by
  induction indices generalizing cache with
  | nil => intro entry member; cases member
  | cons i rest ih =>
    intro entry member
    rcases List.mem_append.mp member with first | later
    · exact correct i List.mem_cons_self cache entry first
    · exact ih (fun j included => correct j (List.mem_cons_of_mem _ included)) _ entry later

noncomputable def markedTowerRefinedRuntimeTransition
    (query : MarkedTowerRefinedRuntimeWQuery) (depth : Nat) (input : Nat×Bool)
    (state : MarkedTowerRefinedChildrenState) : MarkedTowerRefinedRuntimeCache →
    FiniteWeightedTable MarkedTowerRefinedChildrenState × MarkedTowerRefinedRuntimeCache :=
  markedTowerLevelStateFlatMap (fun size =>
    markedTowerLevelStateFlatMap (fun marks =>
      markedTowerLevelStateFlatMap (fun em => markedTowerRefinedRuntimeRow query depth input state (size,marks,em))
        boolListing.elements) (List.range' 1 (min state.2.1 size))) (List.range' 2 (state.1-1))

theorem marked_tower_refined_runtime_transition_ENTIRE_execution
    (query : MarkedTowerRefinedRuntimeWQuery) (parent : Nat)
    (callback : MarkedTowerRefinedRuntimeWQueryModels parent query)
    (depth : Nat) (input : Nat×Bool) (state : MarkedTowerRefinedChildrenState) (smaller : state.1<parent)
    (cache : MarkedTowerRefinedRuntimeCache) (valid : MarkedTowerRefinedRuntimeCacheModels cache)
    (consume : MarkedTowerRefinedChildrenState → Int) :
    weightedTableObservation (markedTowerRefinedRuntimeTransition query depth input state cache).1 consume=
      weightedTableObservation
        (markedTowerRefinedChildrenTransition markedTowerNumericMixedEntryHierarchyGraphW depth input state) consume ∧
    MarkedTowerRefinedRuntimeCacheModels (markedTowerRefinedRuntimeTransition query depth input state cache).2 := by
  unfold markedTowerRefinedRuntimeTransition markedTowerRefinedChildrenTransition
  apply marked_tower_refined_state_flatMap_ENTIRE_observation
  intro size member current models
  have small := marked_tower_native_ENTIRE_traversed_child_physical_size_smaller parent state.1 size smaller member
  apply marked_tower_refined_state_flatMap_ENTIRE_observation
  intro marks _ current models
  apply marked_tower_refined_state_flatMap_ENTIRE_observation
  intro em _ current models
  have row := marked_tower_refined_runtime_row_ENTIRE_execution query parent callback
    depth input state (size,marks,em) small current models
  exact ⟨row.1 consume,row.2⟩
  all_goals assumption

theorem marked_tower_refined_runtime_transition_ENTIRE_remaining_bound
    (query : MarkedTowerRefinedRuntimeWQuery) (depth : Nat) (input : Nat×Bool)
    (state : MarkedTowerRefinedChildrenState) (cache : MarkedTowerRefinedRuntimeCache) :
    WeightedTableKeyProperty (fun next : MarkedTowerRefinedChildrenState => next.1≤state.1)
      (markedTowerRefinedRuntimeTransition query depth input state cache).1 := by
  unfold markedTowerRefinedRuntimeTransition
  apply marked_tower_refined_runtime_flatMap_ENTIRE_key_property
  intro size _ current
  apply marked_tower_refined_runtime_flatMap_ENTIRE_key_property
  intro marks _ current
  apply marked_tower_refined_runtime_flatMap_ENTIRE_key_property
  intro em _ current
  exact marked_tower_refined_runtime_row_ENTIRE_remaining_bound query depth input state (size,marks,em) current

/-- One actual `nxt` loop, including every incoming state coefficient and
coalescing collisions of all three remaining pools and the entire signature. -/
noncomputable def markedTowerRefinedRuntimeStatesStep
    (query : MarkedTowerRefinedRuntimeWQuery) (depth : Nat) (input : Nat×Bool)
    (states : FiniteWeightedTable MarkedTowerRefinedChildrenState)
    (cache : MarkedTowerRefinedRuntimeCache) :
    FiniteWeightedTable MarkedTowerRefinedChildrenState × MarkedTowerRefinedRuntimeCache :=
  let run := markedTowerLevelStateFlatMap (fun entry current =>
    let next := markedTowerRefinedRuntimeTransition query depth input entry.1 current
    (weightedTableScale entry.2 next.1,next.2)) states cache
  (weightedTableCoalesce run.1,run.2)

theorem marked_tower_refined_runtime_states_step_ENTIRE_execution
    (query : MarkedTowerRefinedRuntimeWQuery) (parent : Nat)
    (callback : MarkedTowerRefinedRuntimeWQueryModels parent query)
    (depth : Nat) (input : Nat×Bool) (states : FiniteWeightedTable MarkedTowerRefinedChildrenState)
    (bounded : WeightedTableKeyProperty (fun state : MarkedTowerRefinedChildrenState => state.1<parent) states)
    (cache : MarkedTowerRefinedRuntimeCache) (valid : MarkedTowerRefinedRuntimeCacheModels cache) :
    (∀ consume,weightedTableObservation (markedTowerRefinedRuntimeStatesStep query depth input states cache).1 consume=
      weightedTableObservation (weightedTableCoalesce (weightedTableBind states
        (markedTowerRefinedChildrenTransition markedTowerNumericMixedEntryHierarchyGraphW depth input))) consume) ∧
    MarkedTowerRefinedRuntimeCacheModels (markedTowerRefinedRuntimeStatesStep query depth input states cache).2 := by
  have executed : ∀ consume,
      weightedTableObservation
        (markedTowerLevelStateFlatMap (fun entry current =>
          let next := markedTowerRefinedRuntimeTransition query depth input entry.1 current
          (weightedTableScale entry.2 next.1,next.2)) states cache).1 consume=
        weightedTableObservation (weightedTableBind states
          (markedTowerRefinedChildrenTransition markedTowerNumericMixedEntryHierarchyGraphW depth input)) consume ∧
      MarkedTowerRefinedRuntimeCacheModels
        (markedTowerLevelStateFlatMap (fun entry current =>
          let next := markedTowerRefinedRuntimeTransition query depth input entry.1 current
          (weightedTableScale entry.2 next.1,next.2)) states cache).2 := by
    intro consume
    apply marked_tower_refined_state_flatMap_ENTIRE_observation
    intro entry member current models
    have transitioned := marked_tower_refined_runtime_transition_ENTIRE_execution query parent callback depth input
      entry.1 (bounded entry member) current models consume
    exact ⟨by rw [weighted_table_scale_observation,weighted_table_scale_observation,transitioned.1],transitioned.2⟩
    all_goals assumption
  exact ⟨fun consume => by
    unfold markedTowerRefinedRuntimeStatesStep
    rw [weighted_table_coalesce_observation,weighted_table_coalesce_observation]
    exact (executed consume).1,(executed (fun _ => 0)).2⟩

theorem marked_tower_refined_runtime_states_step_ENTIRE_remaining_bound
    (query : MarkedTowerRefinedRuntimeWQuery) (parent depth : Nat) (input : Nat×Bool)
    (states : FiniteWeightedTable MarkedTowerRefinedChildrenState)
    (bounded : WeightedTableKeyProperty (fun state : MarkedTowerRefinedChildrenState => state.1<parent) states)
    (cache : MarkedTowerRefinedRuntimeCache) :
    WeightedTableKeyProperty (fun state : MarkedTowerRefinedChildrenState => state.1<parent)
      (markedTowerRefinedRuntimeStatesStep query depth input states cache).1 := by
  unfold markedTowerRefinedRuntimeStatesStep
  apply weighted_table_coalesce_key_property
  apply marked_tower_refined_runtime_flatMap_ENTIRE_key_property
  intro entry member current next inside
  change next∈weightedTableScale entry.2
    (markedTowerRefinedRuntimeTransition query depth input entry.1 current).1 at inside
  unfold weightedTableScale at inside
  obtain ⟨original,originalMember,rfl⟩ := List.mem_map.mp inside
  have smaller := marked_tower_refined_runtime_transition_ENTIRE_remaining_bound query depth input entry.1 current original originalMember
  have before := bounded entry member
  exact Nat.lt_of_le_of_lt smaller before

noncomputable def markedTowerRefinedRuntimeChildrenDP
    (query : MarkedTowerRefinedRuntimeWQuery) (depth : Nat) : List (Nat×Bool) →
    FiniteWeightedTable MarkedTowerRefinedChildrenState → MarkedTowerRefinedRuntimeCache →
    FiniteWeightedTable MarkedTowerRefinedChildrenState × MarkedTowerRefinedRuntimeCache
  | [],states,cache => (states,cache)
  | input::inputs,states,cache =>
    let run := markedTowerRefinedRuntimeStatesStep query depth input states cache
    markedTowerRefinedRuntimeChildrenDP query depth inputs run.1 run.2

/-- Entire states/nxt execution, with every called option/lift state retained.
The callback needs only strictly smaller physical W calls at positive depths. -/
theorem marked_tower_refined_runtime_children_DP_ENTIRE_execution
    (query : MarkedTowerRefinedRuntimeWQuery) (parent : Nat)
    (callback : MarkedTowerRefinedRuntimeWQueryModels parent query)
    (depth : Nat) (inputs : List (Nat×Bool)) (states : FiniteWeightedTable MarkedTowerRefinedChildrenState)
    (bounded : WeightedTableKeyProperty (fun state : MarkedTowerRefinedChildrenState => state.1<parent) states)
    (cache : MarkedTowerRefinedRuntimeCache) (valid : MarkedTowerRefinedRuntimeCacheModels cache) :
    (∀ consume,weightedTableObservation (markedTowerRefinedRuntimeChildrenDP query depth inputs states cache).1 consume=
      weightedTableObservation (markedTowerRefinedChildrenDP
        markedTowerNumericMixedEntryHierarchyGraphW depth inputs states) consume) ∧
    MarkedTowerRefinedRuntimeCacheModels (markedTowerRefinedRuntimeChildrenDP query depth inputs states cache).2 := by
  induction inputs generalizing states cache with
  | nil => exact ⟨fun _ => rfl,valid⟩
  | cons input inputs ih =>
    have step := marked_tower_refined_runtime_states_step_ENTIRE_execution query parent callback
      depth input states bounded cache valid
    have remain := marked_tower_refined_runtime_states_step_ENTIRE_remaining_bound query parent depth input states bounded cache
    have later := ih _ remain _ step.2
    refine ⟨?_,later.2⟩
    intro consume
    refine (later.1 consume).trans ?_
    rw [markedTowerRefinedChildrenDP,marked_tower_refined_children_DP_ENTIRE_derivation_quotient,
      marked_tower_refined_children_DP_ENTIRE_derivation_quotient]
    exact step.1 _

/-- The actual children LRU key includes J as well as its ordered target word.
The actual caller word has exactly J slots; its cache key retains that length. -/
noncomputable def markedTowerRefinedRuntimeChildren
    (query : MarkedTowerRefinedRuntimeWQuery) (depth : Nat) (inputs : List (Nat×Bool))
    (size proper free : Nat) (cache : MarkedTowerRefinedRuntimeCache) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × MarkedTowerRefinedRuntimeCache :=
  let key := (size,proper,inputs.length,depth,free,inputs)
  match markedTowerSourceMemoFind key cache.children with
  | some table => (table,cache)
  | none =>
    let run := markedTowerRefinedRuntimeChildrenDP query depth inputs
      [((size,proper,free,markedTowerRefinedChildrenZero depth),1)] cache
    let table := markedTowerRefinedChildrenFinal run.1
    (table,{run.2 with children := markedTowerSourceMemoStore key table run.2.children})

/-- The entire actual children memo miss executes states/nxt coalescing after
EVERY slot, then the source's final size/mark test, with all intermediate W,
child-options and lift updates available to the next sibling and caller. -/
theorem marked_tower_refined_runtime_children_ENTIRE_execution
    (query : MarkedTowerRefinedRuntimeWQuery) (parent : Nat)
    (callback : MarkedTowerRefinedRuntimeWQueryModels parent query)
    (depth : Nat) (inputs : List (Nat×Bool)) (size proper free : Nat) (smaller : size<parent)
    (cache : MarkedTowerRefinedRuntimeCache) (valid : MarkedTowerRefinedRuntimeCacheModels cache) :
    (∀ consume,weightedTableObservation
      (markedTowerRefinedRuntimeChildren query depth inputs size proper free cache).1 consume=
      weightedTableObservation (markedTowerRefinedChildrenDictionary
        markedTowerNumericMixedEntryHierarchyGraphW depth inputs size proper free) consume) ∧
    MarkedTowerRefinedRuntimeCacheModels (markedTowerRefinedRuntimeChildren query depth inputs size proper free cache).2 := by
  cases found : markedTowerSourceMemoFind (size,proper,inputs.length,depth,free,inputs) cache.children with
  | some table =>
    simp only [markedTowerRefinedRuntimeChildren,found]
    exact ⟨marked_tower_source_memo_ENTIRE_find _ _ _ valid.children table found rfl,valid⟩
  | none =>
    have bounded : WeightedTableKeyProperty (fun state : MarkedTowerRefinedChildrenState => state.1<parent)
        [((size,proper,free,markedTowerRefinedChildrenZero depth),1)] := by
      intro entry member
      have same := List.mem_singleton.mp member
      subst entry
      exact smaller
    have executed := marked_tower_refined_runtime_children_DP_ENTIRE_execution query parent callback depth inputs
      [((size,proper,free,markedTowerRefinedChildrenZero depth),1)] bounded cache valid
    let run := markedTowerRefinedRuntimeChildrenDP query depth inputs
      [((size,proper,free,markedTowerRefinedChildrenZero depth),1)] cache
    have tableCorrect : MarkedTowerRefinedChildrenRuntimeTableCorrect
        (size,proper,inputs.length,depth,free,inputs) (markedTowerRefinedChildrenFinal run.1) := by
      intro _ consume
      rw [markedTowerRefinedChildrenDictionary,marked_tower_refined_children_final_ENTIRE_consumer,
        marked_tower_refined_children_final_ENTIRE_consumer,executed.1]
    simp only [markedTowerRefinedRuntimeChildren,found]
    exact ⟨tableCorrect rfl,⟨executed.2.orbits,executed.2.lift,executed.2.w,executed.2.options,
      marked_tower_source_memo_ENTIRE_store _ _ _ _ executed.2.children tableCorrect⟩⟩

/-- Memo hits return the stored child-options payload without any recursive
W call or mutation of any runtime namespace. -/
theorem marked_tower_refined_runtime_child_options_ENTIRE_hit
    (query : MarkedTowerRefinedRuntimeWQuery) (row : MarkedTowerNumericChildRow) (depth : Nat) (input : Nat×Bool)
    (cache : MarkedTowerRefinedRuntimeCache) (table : FiniteWeightedTable MarkedTowerRefinedSourceSignature)
    (found : markedTowerSourceMemoFind (row,depth,input) cache.options=some table) :
    markedTowerRefinedRuntimeChildOptions query row depth input cache=(table,cache) := by
  simp only [markedTowerRefinedRuntimeChildOptions,found]

theorem marked_tower_refined_runtime_child_options_ENTIRE_stored
    (query : MarkedTowerRefinedRuntimeWQuery) (row : MarkedTowerNumericChildRow) (depth : Nat) (input : Nat×Bool)
    (cache : MarkedTowerRefinedRuntimeCache) :
    markedTowerSourceMemoFind (row,depth,input)
      (markedTowerRefinedRuntimeChildOptions query row depth input cache).2.options=
      some (markedTowerRefinedRuntimeChildOptions query row depth input cache).1 := by
  cases found : markedTowerSourceMemoFind (row,depth,input) cache.options with
  | some table => simp only [markedTowerRefinedRuntimeChildOptions,found]
  | none => simp only [markedTowerRefinedRuntimeChildOptions,found,marked_tower_source_memo_ENTIRE_stored_find]

theorem marked_tower_refined_runtime_children_ENTIRE_hit
    (query : MarkedTowerRefinedRuntimeWQuery) (depth : Nat) (inputs : List (Nat×Bool))
    (size proper free : Nat) (cache : MarkedTowerRefinedRuntimeCache)
    (table : FiniteWeightedTable MarkedTowerRefinedSourceSignature)
    (found : markedTowerSourceMemoFind (size,proper,inputs.length,depth,free,inputs) cache.children=some table) :
    markedTowerRefinedRuntimeChildren query depth inputs size proper free cache=(table,cache) := by
  simp only [markedTowerRefinedRuntimeChildren,found]

theorem marked_tower_refined_runtime_children_ENTIRE_stored
    (query : MarkedTowerRefinedRuntimeWQuery) (depth : Nat) (inputs : List (Nat×Bool))
    (size proper free : Nat) (cache : MarkedTowerRefinedRuntimeCache) :
    markedTowerSourceMemoFind (size,proper,inputs.length,depth,free,inputs)
      (markedTowerRefinedRuntimeChildren query depth inputs size proper free cache).2.children=
      some (markedTowerRefinedRuntimeChildren query depth inputs size proper free cache).1 := by
  cases found : markedTowerSourceMemoFind (size,proper,inputs.length,depth,free,inputs) cache.children with
  | some table => simp only [markedTowerRefinedRuntimeChildren,found]
  | none => simp only [markedTowerRefinedRuntimeChildren,found,marked_tower_source_memo_ENTIRE_stored_find]

/-- A discharged W callback using the already proved literal size recursion.
This reference callback does not execute the global recursive W memo. -/
noncomputable def markedTowerRefinedRuntimeComputedWQuery : MarkedTowerRefinedRuntimeWQuery :=
  fun size marks em depth cache =>
    (markedTowerRefinedLiteralWSizeEvaluator cache.orbits size marks em depth,cache)

theorem marked_tower_refined_runtime_computed_W_ENTIRE_query_models (parent : Nat) :
    MarkedTowerRefinedRuntimeWQueryModels parent markedTowerRefinedRuntimeComputedWQuery := by
  intro size _ marks em depth positive cache valid
  exact ⟨fun consume => marked_tower_refined_literal_W_ENTIRE_size_evaluator_original_graph
    cache.orbits valid.orbits size marks em depth positive consume,valid⟩

/-- The genuine child-options LRU with computed source W has the whole
original graph/source value, without an assumed W-correctness premise. -/
theorem marked_tower_refined_runtime_child_options_ENTIRE_computed_original_graph
    (row : MarkedTowerNumericChildRow) (depth : Nat) (input : Nat×Bool)
    (cache : MarkedTowerRefinedRuntimeCache) (valid : MarkedTowerRefinedRuntimeCacheModels cache) :
    (∀ consume,weightedTableObservation
      (markedTowerRefinedRuntimeChildOptions markedTowerRefinedRuntimeComputedWQuery row depth input cache).1 consume=
      weightedTableObservation
        (markedTowerRefinedChildrenRowOptions markedTowerNumericMixedEntryHierarchyGraphW depth row input) consume) ∧
    MarkedTowerRefinedRuntimeCacheModels
      (markedTowerRefinedRuntimeChildOptions markedTowerRefinedRuntimeComputedWQuery row depth input cache).2 :=
  marked_tower_refined_runtime_child_options_ENTIRE_execution markedTowerRefinedRuntimeComputedWQuery (row.1+1)
    (marked_tower_refined_runtime_computed_W_ENTIRE_query_models _) row (by omega) depth input cache valid

/-- The actual memoized dynamic-programming child loop counts the ENTIRE
independent physical child graph/source stock, including signed collisions and
all repeated ordered rows. The W callback is the proved source size recursion. -/
theorem marked_tower_refined_runtime_children_ENTIRE_computed_original_graph_census
    (depth : Nat) (inputs : List (Nat×Bool)) (size proper free : Nat)
    (cache : MarkedTowerRefinedRuntimeCache) (valid : MarkedTowerRefinedRuntimeCacheModels cache)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation
      (markedTowerRefinedRuntimeChildren markedTowerRefinedRuntimeComputedWQuery depth inputs size proper free cache).1 consume=
      ((markedTowerNumericWChildRowIteration inputs.length size proper).map (fun rows =>
        (markedTowerRefinedOrderedGraphChildrenLabelFactor rows free proper : Int)*
          markedTowerRefinedOrderedGraphChildrenSourceObservation depth rows inputs
            (markedTowerRefinedChildrenZero depth) consume)).sum ∧
    MarkedTowerRefinedRuntimeCacheModels
      (markedTowerRefinedRuntimeChildren markedTowerRefinedRuntimeComputedWQuery depth inputs size proper free cache).2 := by
  have executed := marked_tower_refined_runtime_children_ENTIRE_execution markedTowerRefinedRuntimeComputedWQuery (size+1)
    (marked_tower_refined_runtime_computed_W_ENTIRE_query_models _) depth inputs size proper free (by omega) cache valid
  exact ⟨(executed.1 consume).trans
    (marked_tower_refined_children_DP_ENTIRE_original_graph_source_census depth inputs size proper free consume),executed.2⟩

/-- Every complete cached child-loop output fiber, absent keys included,
retains both physical color allocations and all source coverage multiplicities. -/
theorem marked_tower_refined_runtime_children_ENTIRE_computed_original_graph_output_fiber
    (depth : Nat) (inputs : List (Nat×Bool)) (size proper free : Nat)
    (cache : MarkedTowerRefinedRuntimeCache) (valid : MarkedTowerRefinedRuntimeCacheModels cache)
    (wanted : MarkedTowerRefinedSourceSignature) :
    weightedTableLookup
      (markedTowerRefinedRuntimeChildren markedTowerRefinedRuntimeComputedWQuery depth inputs size proper free cache).1 wanted=
      ((markedTowerNumericWChildRowIteration inputs.length size proper).map (fun rows =>
        (markedTowerRefinedOrderedGraphChildrenLabelFactor rows free proper : Int)*
          markedTowerRefinedOrderedGraphChildrenSourceObservation depth rows inputs
            (markedTowerRefinedChildrenZero depth) (fun signature => if signature=wanted then 1 else 0))).sum :=
  (marked_tower_refined_runtime_children_ENTIRE_computed_original_graph_census depth inputs size proper free cache valid _).1

def markedTowerRefinedRuntimeColdCache : MarkedTowerRefinedRuntimeCache :=
  ⟨markedTowerRefinedOrbitColdCache,[],[],[],[]⟩

theorem marked_tower_refined_runtime_ENTIRE_cold_models :
    MarkedTowerRefinedRuntimeCacheModels markedTowerRefinedRuntimeColdCache :=
  ⟨marked_tower_refined_orbit_ENTIRE_cold_models,marked_tower_refined_lift_ENTIRE_cold_models,
    marked_tower_source_memo_ENTIRE_empty _,marked_tower_source_memo_ENTIRE_empty _,marked_tower_source_memo_ENTIRE_empty _⟩

end ReducibleFlow.Formal


/-! FR570: genuine recursive global W memo, warm M groups and entire original physical graph census. -/

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- M dictionaries from any two valid warm states have the same entire
parent numerator, with every own/child output retained. -/
theorem marked_tower_refined_runtime_M_ENTIRE_orbit_cache_independence
    (childW : MarkedTowerRefinedWDictionaryTable) (m j sigma depth size proper free : Nat)
    (first second : MarkedTowerRefinedOrbitCache)
    (firstValid : MarkedTowerRefinedOrbitCacheModels first)
    (secondValid : MarkedTowerRefinedOrbitCacheModels second)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedMChildrenNumerator childW m j sigma depth size proper free first) consume=
      weightedTableObservation (markedTowerRefinedMChildrenNumerator childW m j sigma depth size proper free second) consume := by
  have same := (marked_tower_refined_M_orbit_cached_ENTIRE_dictionary m j sigma first firstValid).1.trans
    (marked_tower_refined_M_orbit_cached_ENTIRE_dictionary m j sigma second secondValid).1.symm
  unfold markedTowerRefinedMChildrenNumerator
  rw [weighted_table_coalesce_observation,weighted_table_coalesce_observation,
    weighted_table_bind_observation,weighted_table_bind_observation]
  exact marked_tower_source_table_ENTIRE_permutation_observation _ _ same _

/-- One actual M row calls the whole memoized children loop once, before its
own histogram/open-split convolution. Every child-cache update is returned. -/
noncomputable def markedTowerRefinedRuntimeMItem
    (query : MarkedTowerRefinedRuntimeWQuery) (depth size proper free : Nat) (factor : Int)
    (entry : MarkedTowerRefinedMOrbitKey × Int) (cache : MarkedTowerRefinedRuntimeCache) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × MarkedTowerRefinedRuntimeCache :=
  let run := markedTowerRefinedRuntimeChildren query depth entry.1.2.1 size proper free cache
  (weightedTableScale entry.2 (weightedTableScale factor
    (weightedTableBind (markedTowerRefinedOwnSignatureDictionary depth entry.1)
      (fun own => weightedTablePushforward (markedTowerRefinedChildrenMerge depth own) run.1))),run.2)

theorem marked_tower_refined_runtime_M_item_ENTIRE_execution
    (query : MarkedTowerRefinedRuntimeWQuery) (parent : Nat)
    (callback : MarkedTowerRefinedRuntimeWQueryModels parent query)
    (depth size proper free : Nat) (smaller : size<parent) (factor : Int)
    (entry : MarkedTowerRefinedMOrbitKey × Int)
    (cache : MarkedTowerRefinedRuntimeCache) (valid : MarkedTowerRefinedRuntimeCacheModels cache)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedRuntimeMItem query depth size proper free factor entry cache).1 consume=
      weightedTableObservation (weightedTableScale entry.2 (weightedTableScale factor
        (weightedTableBind (markedTowerRefinedOwnSignatureDictionary depth entry.1)
          (fun own => weightedTablePushforward (markedTowerRefinedChildrenMerge depth own)
            (markedTowerRefinedChildrenDictionary markedTowerNumericMixedEntryHierarchyGraphW
              depth entry.1.2.1 size proper free))))) consume ∧
    MarkedTowerRefinedRuntimeCacheModels
      (markedTowerRefinedRuntimeMItem query depth size proper free factor entry cache).2 := by
  have run := marked_tower_refined_runtime_children_ENTIRE_execution query parent callback depth entry.1.2.1
    size proper free smaller cache valid
  refine ⟨?_,run.2⟩
  unfold markedTowerRefinedRuntimeMItem
  simp only [weighted_table_scale_observation,weighted_table_bind_observation,weighted_table_pushforward_observation,run.1]

/-- Warm M is queried before the parent label-factor skip, as in the source.
The signed-size guard precedes M; its physical child remaining size is strict. -/
noncomputable def markedTowerRefinedRuntimeWTmp
    (query : MarkedTowerRefinedRuntimeWQuery) (size marks : Nat) (em : Bool)
    (sigma sing j depth : Nat) (cache : MarkedTowerRefinedRuntimeCache) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × MarkedTowerRefinedRuntimeCache :=
  if MarkedTowerRefinedLiteralWGroupRejected size marks em sigma sing j then ([],cache) else
    let called := markedTowerRefinedMOrbitCached (sing+sigma+j+1) j sigma cache.orbits
    let current := {cache with orbits := called.2}
    let factor := markedTowerNumericWParentLabelFactor size marks em sigma sing
    if factor=0 then ([],current) else
      let run := markedTowerLevelStateFlatMap
        (markedTowerRefinedRuntimeMItem query depth (size-1-sigma-sing)
          (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em))) (factor : Int)) called.1 current
      (weightedTableCoalesce run.1,run.2)

/-- Every actual warm M/children group has the exact complete source tmp,
independently of its initial orbit-cache insertion order. -/
theorem marked_tower_refined_runtime_W_tmp_ENTIRE_execution
    (query : MarkedTowerRefinedRuntimeWQuery) (size marks : Nat) (em : Bool)
    (callback : MarkedTowerRefinedRuntimeWQueryModels size query)
    (sigma sing j depth : Nat) (cache : MarkedTowerRefinedRuntimeCache)
    (valid : MarkedTowerRefinedRuntimeCacheModels cache) :
    (∀ consume,weightedTableObservation
      (markedTowerRefinedRuntimeWTmp query size marks em sigma sing j depth cache).1 consume=
      weightedTableObservation
        (markedTowerRefinedLiteralWTmp markedTowerNumericMixedEntryHierarchyGraphW size marks em sigma sing j depth
          markedTowerRefinedOrbitColdCache) consume) ∧
    MarkedTowerRefinedRuntimeCacheModels (markedTowerRefinedRuntimeWTmp query size marks em sigma sing j depth cache).2 := by
  by_cases rejected : MarkedTowerRefinedLiteralWGroupRejected size marks em sigma sing j
  · simp only [markedTowerRefinedRuntimeWTmp,ite_eq_left rejected,markedTowerRefinedLiteralWTmp,
      ite_eq_left (Or.inl rejected)]
    exact ⟨fun _ => trivial,valid⟩
  · have smaller : size-1-sigma-sing<size := by
      have positive : 0<size := by
        have notSmall : ¬size<1+sigma+sing+2*j := fun small => rejected (Or.inr (Or.inr (Or.inl small)))
        omega
      omega
    let called := markedTowerRefinedMOrbitCached (sing+sigma+j+1) j sigma cache.orbits
    let current : MarkedTowerRefinedRuntimeCache := {cache with orbits := called.2}
    have queried := marked_tower_refined_M_orbit_cached_ENTIRE_dictionary (sing+sigma+j+1) j sigma cache.orbits valid.orbits
    have models : MarkedTowerRefinedRuntimeCacheModels current :=
      ⟨queried.2,valid.lift,valid.w,valid.options,valid.children⟩
    by_cases factor : markedTowerNumericWParentLabelFactor size marks em sigma sing=0
    · simp only [markedTowerRefinedRuntimeWTmp,ite_eq_right rejected,ite_eq_left factor,
        markedTowerRefinedLiteralWTmp,ite_eq_left (Or.inr factor)]
      exact ⟨fun _ => trivial,models⟩
    · let visit := markedTowerRefinedRuntimeMItem query depth (size-1-sigma-sing)
        (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em)))
        (markedTowerNumericWParentLabelFactor size marks em sigma sing : Int)
      have executed : ∀ consume,
          weightedTableObservation (markedTowerLevelStateFlatMap visit called.1 current).1 consume=
            weightedTableObservation
              (weightedTableScale (markedTowerNumericWParentLabelFactor size marks em sigma sing : Int)
                (markedTowerRefinedMChildrenNumerator markedTowerNumericMixedEntryHierarchyGraphW
                  (sing+sigma+j+1) j sigma depth (size-1-sigma-sing)
                  (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em))) cache.orbits)) consume ∧
          MarkedTowerRefinedRuntimeCacheModels (markedTowerLevelStateFlatMap visit called.1 current).2 := by
        intro consume
        have loop := marked_tower_refined_state_flatMap_ENTIRE_observation MarkedTowerRefinedRuntimeCacheModels visit
          (fun entry => weightedTableScale entry.2
            (weightedTableScale (markedTowerNumericWParentLabelFactor size marks em sigma sing : Int)
              (weightedTableBind (markedTowerRefinedOwnSignatureDictionary depth entry.1)
                (fun own => weightedTablePushforward (markedTowerRefinedChildrenMerge depth own)
                  (markedTowerRefinedChildrenDictionary markedTowerNumericMixedEntryHierarchyGraphW depth entry.1.2.1
                    (size-1-sigma-sing) (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em))))))))
          consume called.1 (fun entry _ state stateValid =>
            marked_tower_refined_runtime_M_item_ENTIRE_execution query size callback depth _ _ _ smaller _ entry state stateValid consume)
          current models
        refine ⟨loop.1.trans ?_,loop.2⟩
        change weightedTableObservation (weightedTableBind called.1
          (fun key => weightedTableScale (markedTowerNumericWParentLabelFactor size marks em sigma sing : Int)
            (weightedTableBind (markedTowerRefinedOwnSignatureDictionary depth key)
              (fun own => weightedTablePushforward (markedTowerRefinedChildrenMerge depth own)
                (markedTowerRefinedChildrenDictionary markedTowerNumericMixedEntryHierarchyGraphW depth key.2.1
                  (size-1-sigma-sing) (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em)))))))) consume=_
        rw [weighted_table_bind_observation,weighted_table_scale_observation,
          markedTowerRefinedMChildrenNumerator,weighted_table_coalesce_observation,weighted_table_bind_observation]
        simp only [weighted_table_scale_observation]
        unfold weightedTableObservation
        rw [←sum_map_mul_left_integer]
        apply congrArg List.sum
        apply List.map_congr_left
        intro entry _
        dsimp only
        ac_rfl
      have accepted : ¬(MarkedTowerRefinedLiteralWGroupRejected size marks em sigma sing j ∨
          markedTowerNumericWParentLabelFactor size marks em sigma sing=0) :=
        fun bad => bad.elim rejected factor
      refine ⟨?_,by
        simpa only [markedTowerRefinedRuntimeWTmp,ite_eq_right rejected,ite_eq_right factor]
          using (executed (fun _ => 0)).2⟩
      intro consume
      simp only [markedTowerRefinedRuntimeWTmp,ite_eq_right rejected,ite_eq_right factor,
        markedTowerRefinedLiteralWTmp,ite_eq_right accepted]
      rw [weighted_table_coalesce_observation,(executed consume).1,
        weighted_table_coalesce_observation,weighted_table_scale_observation,weighted_table_scale_observation]
      rw [marked_tower_refined_runtime_M_ENTIRE_orbit_cache_independence _ _ _ _ _ _ _ _
        cache.orbits markedTowerRefinedOrbitColdCache valid.orbits marked_tower_refined_orbit_ENTIRE_cold_models]

theorem marked_tower_refined_runtime_W_tmp_ENTIRE_unique
    (query : MarkedTowerRefinedRuntimeWQuery) (size marks : Nat) (em : Bool)
    (sigma sing j depth : Nat) (cache : MarkedTowerRefinedRuntimeCache) :
    ((markedTowerRefinedRuntimeWTmp query size marks em sigma sing j depth cache).1.map Prod.fst).Nodup := by
  unfold markedTowerRefinedRuntimeWTmp
  split
  · exact List.nodup_nil
  · dsimp only
    split
    · exact List.nodup_nil
    · exact marked_tower_source_table_coalesce_ENTIRE_unique _

noncomputable def markedTowerRefinedRuntimeWDividedGroup
    (query : MarkedTowerRefinedRuntimeWQuery) (size marks : Nat) (em : Bool)
    (sigma sing j depth : Nat) (cache : MarkedTowerRefinedRuntimeCache) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × MarkedTowerRefinedRuntimeCache :=
  let run := markedTowerRefinedRuntimeWTmp query size marks em sigma sing j depth cache
  (run.1.map (fun entry => (entry.1,entry.2/(Factorial j : Int))),run.2)

/-- Division transports the entire coalesced tmp, not individual derivations;
all cache state survives this nonlinear dictionary operation. -/
theorem marked_tower_refined_runtime_W_group_ENTIRE_execution
    (query : MarkedTowerRefinedRuntimeWQuery) (size marks : Nat) (em : Bool)
    (callback : MarkedTowerRefinedRuntimeWQueryModels size query)
    (sigma sing j depth : Nat) (cache : MarkedTowerRefinedRuntimeCache)
    (valid : MarkedTowerRefinedRuntimeCacheModels cache) :
    (∀ consume,weightedTableObservation
      (markedTowerRefinedRuntimeWDividedGroup query size marks em sigma sing j depth cache).1 consume=
      weightedTableObservation
        (markedTowerRefinedLiteralWDividedGroup markedTowerNumericMixedEntryHierarchyGraphW
          size marks em sigma sing j depth markedTowerRefinedOrbitColdCache) consume) ∧
    MarkedTowerRefinedRuntimeCacheModels
      (markedTowerRefinedRuntimeWDividedGroup query size marks em sigma sing j depth cache).2 := by
  have tmp := marked_tower_refined_runtime_W_tmp_ENTIRE_execution query size marks em callback sigma sing j depth cache valid
  refine ⟨?_,tmp.2⟩
  intro consume
  unfold markedTowerRefinedRuntimeWDividedGroup markedTowerRefinedLiteralWDividedGroup
  apply weighted_table_lookup_observation_ext
  intro wanted
  have referenceUnique : ((markedTowerRefinedLiteralWTmp markedTowerNumericMixedEntryHierarchyGraphW
      size marks em sigma sing j depth markedTowerRefinedOrbitColdCache).map Prod.fst).Nodup := by
    unfold markedTowerRefinedLiteralWTmp
    split
    · exact List.nodup_nil
    · exact marked_tower_source_table_coalesce_ENTIRE_unique _
  rw [marked_tower_source_table_ENTIRE_map_weights_lookup _
      (marked_tower_refined_runtime_W_tmp_ENTIRE_unique query size marks em sigma sing j depth cache)
      (fun weight => weight/(Factorial j : Int)) (Int.zero_ediv _) wanted,
    marked_tower_source_table_ENTIRE_map_weights_lookup _ referenceUnique
      (fun weight => weight/(Factorial j : Int)) (Int.zero_ediv _) wanted]
  exact congrArg (fun weight => weight/(Factorial j : Int)) (tmp.1 _)

/-- The actual broad parent loops thread each M-group's complete state into
the next group. The explicit outside-domain empty extension matches the pure port. -/
noncomputable def markedTowerRefinedRuntimeWOut
    (query : MarkedTowerRefinedRuntimeWQuery) (size marks : Nat) (em : Bool)
    (depth : Nat) (cache : MarkedTowerRefinedRuntimeCache) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature × MarkedTowerRefinedRuntimeCache :=
  if marks≤size then
    if bitValue em≤marks then
      let run := markedTowerLevelStateFlatMap (fun sigma =>
        markedTowerLevelStateFlatMap (fun j =>
          markedTowerLevelStateFlatMap (fun sing =>
            markedTowerRefinedRuntimeWDividedGroup query size marks em sigma sing j depth)
            (List.range size)) (List.range (marks-bitValue em+1))) (List.range (marks-bitValue em+1)) cache
      (weightedTableCoalesce run.1,run.2)
    else ([],cache)
  else ([],cache)

/-- Actual warm M, child/option/lift memo, all source outer ranges and complete
group division have the ENTIRE original parent graph/tag census. -/
theorem marked_tower_refined_runtime_W_out_ENTIRE_execution
    (query : MarkedTowerRefinedRuntimeWQuery) (size marks : Nat) (em : Bool)
    (callback : MarkedTowerRefinedRuntimeWQueryModels size query)
    (depth : Nat) (positive : 0<depth)
    (cache : MarkedTowerRefinedRuntimeCache) (valid : MarkedTowerRefinedRuntimeCacheModels cache) :
    (∀ consume,weightedTableObservation (markedTowerRefinedRuntimeWOut query size marks em depth cache).1 consume=
      weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW size marks em depth) consume) ∧
    MarkedTowerRefinedRuntimeCacheModels (markedTowerRefinedRuntimeWOut query size marks em depth cache).2 := by
  by_cases within : marks≤size
  · by_cases marked : bitValue em≤marks
    · let run := markedTowerLevelStateFlatMap (fun sigma =>
        markedTowerLevelStateFlatMap (fun j =>
          markedTowerLevelStateFlatMap (fun sing =>
            markedTowerRefinedRuntimeWDividedGroup query size marks em sigma sing j depth)
            (List.range size)) (List.range (marks-bitValue em+1))) (List.range (marks-bitValue em+1)) cache
      have executed : ∀ consume,weightedTableObservation run.1 consume=
          weightedTableObservation
            ((List.range (marks-bitValue em+1)).flatMap (fun sigma =>
              (List.range (marks-bitValue em+1)).flatMap (fun j =>
                (List.range size).flatMap (fun sing => markedTowerRefinedLiteralWDividedGroup
                  markedTowerNumericMixedEntryHierarchyGraphW size marks em sigma sing j depth
                    markedTowerRefinedOrbitColdCache)))) consume ∧
          MarkedTowerRefinedRuntimeCacheModels run.2 := by
        intro consume
        apply marked_tower_refined_state_flatMap_ENTIRE_observation
        intro sigma _ current models
        apply marked_tower_refined_state_flatMap_ENTIRE_observation
        intro j _ current models
        apply marked_tower_refined_state_flatMap_ENTIRE_observation
        intro sing _ current models
        have group := marked_tower_refined_runtime_W_group_ENTIRE_execution query size marks em callback
          sigma sing j depth current models
        exact ⟨group.1 consume,group.2⟩
        all_goals assumption
      have counted : ∀ consume,weightedTableObservation run.1 consume=
          weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW size marks em depth) consume := by
        intro consume
        have original := marked_tower_refined_literal_W_ENTIRE_source_out_original_graph size marks em within
          depth positive markedTowerNumericMixedEntryHierarchyGraphW (fun _ _ _ _ _ _ _ => rfl)
          markedTowerRefinedOrbitColdCache marked_tower_refined_orbit_ENTIRE_cold_models consume
        rw [markedTowerRefinedLiteralWOut,ite_eq_left marked,weighted_table_coalesce_observation] at original
        exact (executed consume).1.trans original
      simp only [markedTowerRefinedRuntimeWOut,ite_eq_left within,ite_eq_left marked]
      exact ⟨fun consume => (weighted_table_coalesce_observation _ consume).trans (counted consume),
        (executed (fun _ => 0)).2⟩
    · have invalid : ¬(bitValue em≤marks ∧ marks+bitValue (!em)≤size) := fun state => marked state.1
      simp only [markedTowerRefinedRuntimeWOut,ite_eq_left within,ite_eq_right marked,
        markedTowerNumericMixedEntryHierarchyGraphW,ite_eq_right invalid]
      exact ⟨fun _ => trivial,valid⟩
  · have invalid : ¬(bitValue em≤marks ∧ marks+bitValue (!em)≤size) := by omega
    simp only [markedTowerRefinedRuntimeWOut,ite_eq_right within,
      markedTowerNumericMixedEntryHierarchyGraphW,ite_eq_right invalid]
    exact ⟨fun _ => trivial,valid⟩

/-- Genuine global W memo execution. A hit returns the literal stored table;
a miss executes warm M and every actual dynamic child call, then stores the
actual complete parent dictionary in the returned recursive runtime state. -/
noncomputable def markedTowerRefinedRuntimeWFuel : Nat → MarkedTowerRefinedRuntimeWQuery
  | 0,size,marks,em,depth,cache =>
    ((markedTowerSourceMemoFind (size,marks,em,depth) cache.w).getD [],cache)
  | fuel+1,size,marks,em,depth,cache =>
    match markedTowerSourceMemoFind (size,marks,em,depth) cache.w with
    | some table => (table,cache)
    | none =>
      let run := markedTowerRefinedRuntimeWOut (markedTowerRefinedRuntimeWFuel fuel) size marks em depth cache
      (run.1,{run.2 with w := markedTowerSourceMemoStore (size,marks,em,depth) run.1 run.2.w})

/-- Physical-size induction proves full recursive cache execution at EVERY
size, positive ancestor depth and adequate fuel. No oracle W callback remains. -/
theorem marked_tower_refined_runtime_W_fuel_ENTIRE_execution
    (fuel size marks : Nat) (em : Bool) (depth : Nat) (positive : 0<depth) (enough : size<fuel)
    (cache : MarkedTowerRefinedRuntimeCache) (valid : MarkedTowerRefinedRuntimeCacheModels cache) :
    (∀ consume,weightedTableObservation
      (markedTowerRefinedRuntimeWFuel fuel size marks em depth cache).1 consume=
      weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW size marks em depth) consume) ∧
    MarkedTowerRefinedRuntimeCacheModels (markedTowerRefinedRuntimeWFuel fuel size marks em depth cache).2 := by
  induction fuel generalizing size marks em depth cache with
  | zero => omega
  | succ fuel ih =>
    cases found : markedTowerSourceMemoFind (size,marks,em,depth) cache.w with
    | some table =>
      simp only [markedTowerRefinedRuntimeWFuel,found]
      exact ⟨marked_tower_source_memo_ENTIRE_find _ _ _ valid.w table found positive,valid⟩
    | none =>
      have callback : MarkedTowerRefinedRuntimeWQueryModels size (markedTowerRefinedRuntimeWFuel fuel) := by
        intro child smaller childMarks childEntry childDepth childPositive current models
        exact ih child childMarks childEntry childDepth childPositive (by omega) current models
      have executed := marked_tower_refined_runtime_W_out_ENTIRE_execution (markedTowerRefinedRuntimeWFuel fuel)
        size marks em callback depth positive cache valid
      have tableCorrect : MarkedTowerRefinedWRuntimeTableCorrect (size,marks,em,depth)
          (markedTowerRefinedRuntimeWOut (markedTowerRefinedRuntimeWFuel fuel) size marks em depth cache).1 :=
        fun _ => executed.1
      simp only [markedTowerRefinedRuntimeWFuel,found]
      exact ⟨executed.1,⟨executed.2.orbits,executed.2.lift,
        marked_tower_source_memo_ENTIRE_store _ _ _ _ executed.2.w tableCorrect,
        executed.2.options,executed.2.children⟩⟩

noncomputable def markedTowerRefinedRuntimeW : MarkedTowerRefinedRuntimeWQuery :=
  fun size marks em depth => markedTowerRefinedRuntimeWFuel (size+1) size marks em depth

theorem marked_tower_refined_runtime_W_ENTIRE_execution
    (size marks : Nat) (em : Bool) (depth : Nat) (positive : 0<depth)
    (cache : MarkedTowerRefinedRuntimeCache) (valid : MarkedTowerRefinedRuntimeCacheModels cache) :
    (∀ consume,weightedTableObservation (markedTowerRefinedRuntimeW size marks em depth cache).1 consume=
      weightedTableObservation (markedTowerNumericMixedEntryHierarchyGraphW size marks em depth) consume) ∧
    MarkedTowerRefinedRuntimeCacheModels (markedTowerRefinedRuntimeW size marks em depth cache).2 :=
  marked_tower_refined_runtime_W_fuel_ENTIRE_execution (size+1) size marks em depth positive (by omega) cache valid

theorem marked_tower_refined_runtime_W_ENTIRE_callback_models (parent : Nat) :
    MarkedTowerRefinedRuntimeWQueryModels parent markedTowerRefinedRuntimeW := by
  intro size _ marks em depth positive cache valid
  exact marked_tower_refined_runtime_W_ENTIRE_execution size marks em depth positive cache valid

/-- The actual recursive global memo, child-options LRU and per-slot children
LRU now jointly execute the entire independent physical child/source census. -/
theorem marked_tower_refined_runtime_children_ENTIRE_recursive_original_graph_census
    (depth : Nat) (inputs : List (Nat×Bool)) (size proper free : Nat)
    (cache : MarkedTowerRefinedRuntimeCache) (valid : MarkedTowerRefinedRuntimeCacheModels cache)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation
      (markedTowerRefinedRuntimeChildren markedTowerRefinedRuntimeW depth inputs size proper free cache).1 consume=
      ((markedTowerNumericWChildRowIteration inputs.length size proper).map (fun rows =>
        (markedTowerRefinedOrderedGraphChildrenLabelFactor rows free proper : Int)*
          markedTowerRefinedOrderedGraphChildrenSourceObservation depth rows inputs
            (markedTowerRefinedChildrenZero depth) consume)).sum ∧
    MarkedTowerRefinedRuntimeCacheModels
      (markedTowerRefinedRuntimeChildren markedTowerRefinedRuntimeW depth inputs size proper free cache).2 := by
  have executed := marked_tower_refined_runtime_children_ENTIRE_execution markedTowerRefinedRuntimeW (size+1)
    (marked_tower_refined_runtime_W_ENTIRE_callback_models _) depth inputs size proper free (by omega) cache valid
  exact ⟨(executed.1 consume).trans
    (marked_tower_refined_children_DP_ENTIRE_original_graph_source_census depth inputs size proper free consume),executed.2⟩

theorem marked_tower_refined_runtime_W_ENTIRE_hit
    (size marks : Nat) (em : Bool) (depth : Nat) (cache : MarkedTowerRefinedRuntimeCache)
    (table : FiniteWeightedTable MarkedTowerRefinedSourceSignature)
    (found : markedTowerSourceMemoFind (size,marks,em,depth) cache.w=some table) :
    markedTowerRefinedRuntimeW size marks em depth cache=(table,cache) := by
  simp only [markedTowerRefinedRuntimeW,markedTowerRefinedRuntimeWFuel,found]

theorem marked_tower_refined_runtime_W_ENTIRE_stored
    (size marks : Nat) (em : Bool) (depth : Nat) (cache : MarkedTowerRefinedRuntimeCache) :
    markedTowerSourceMemoFind (size,marks,em,depth)
      (markedTowerRefinedRuntimeW size marks em depth cache).2.w=
      some (markedTowerRefinedRuntimeW size marks em depth cache).1 := by
  cases found : markedTowerSourceMemoFind (size,marks,em,depth) cache.w with
  | some table => simp only [markedTowerRefinedRuntimeW,markedTowerRefinedRuntimeWFuel,found]
  | none => simp only [markedTowerRefinedRuntimeW,markedTowerRefinedRuntimeWFuel,found,marked_tower_source_memo_ENTIRE_stored_find]

/-- Actual physical M child words have the original marked child-slot arity. -/
theorem marked_tower_original_refined_M_ENTIRE_physical_child_arity
    {V : Type} {h r : V} (vertices : FiniteListing V) {marks children : V → Prop}
    (colors : LevelSlotColorSpec h marks children (some r))
    (graph : LevelMarkedFlatGraph V h (fun a => marks a ∨ children a) (some r)) :
    (markedTowerOriginalRefinedMOrbitKey vertices marks children graph).2.1.length=
      selectionSize vertices.elements children := by
  unfold markedTowerOriginalRefinedMOrbitKey markedTowerFlatRefinedChildWord
  rw [(List.mergeSort_perm _ _).length_eq,List.length_map]
  unfold selectionSize
  apply congrArg List.length
  apply List.filter_congr
  intro a _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨fun hit => hit.1,fun hit => ⟨hit,colors.childNonroot a hit⟩⟩

/-- Every literal warm M row derives its J-slot target-word length from the
original graph stock. Thus the actual child memo key has exactly source J. -/
theorem marked_tower_refined_runtime_M_ENTIRE_cached_child_arity
    (sing sigma j : Nat) (cache : MarkedTowerRefinedOrbitCache)
    (valid : MarkedTowerRefinedOrbitCacheModels cache) (entry : MarkedTowerRefinedMOrbitKey × Int)
    (member : entry∈(markedTowerRefinedMOrbitCached (sing+sigma+j+1) j sigma cache).1) :
    entry.1.2.1.length=j := by
  let vertices := markedTowerReturnedArithmeticOuterSlotListing sing sigma j
  let marks := markedTowerReturnedArithmeticSingletonSlots sing sigma j
  let children := markedTowerReturnedArithmeticChildSlots sing sigma j
  have colors := marked_tower_returned_ENTIRE_arithmetic_outer_colors sing sigma j
  have dims := marked_tower_returned_ENTIRE_arithmetic_outer_dimensions sing sigma j
  have counted := (marked_tower_refined_M_orbit_cached_ENTIRE_original_rows vertices colors cache valid entry.1 entry.2).mp
    (by rw [dims.1,dims.2.1,dims.2.2]; exact member)
  have positive := counted.2
  rw [counted.1] at positive
  have nonempty : ∃ graph : LevelMarkedFlatGraph _ (none : MarkedTowerReturnedArithmeticOuterSlot sing sigma j)
      (fun a => marks a ∨ children a) (some (some none)),
      markedTowerOriginalRefinedMOrbitKey vertices marks children graph=entry.1 := by
    by_cases existsGraph : ∃ graph : LevelMarkedFlatGraph _ (none : MarkedTowerReturnedArithmeticOuterSlot sing sigma j)
        (fun a => marks a ∨ children a) (some (some none)),
        markedTowerOriginalRefinedMOrbitKey vertices marks children graph=entry.1
    · exact existsGraph
    · have empty : (subtypeListing (levelMarkedFlatGraphListing vertices none (fun a => marks a ∨ children a) (some (some none)))
          (fun graph => markedTowerOriginalRefinedMOrbitKey vertices marks children graph=entry.1)).elements=[] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro graph _
        exact False.elim (existsGraph ⟨graph.val,graph.property⟩)
      rw [cardinality_from_listing _ (subtypeListing
        (levelMarkedFlatGraphListing vertices none (fun a => marks a ∨ children a) (some (some none)))
        (fun graph => markedTowerOriginalRefinedMOrbitKey vertices marks children graph=entry.1)),empty] at positive
      contradiction
  obtain ⟨graph,same⟩ := nonempty
  rw [←same]
  exact (marked_tower_original_refined_M_ENTIRE_physical_child_arity vertices colors graph).trans dims.2.2

/-- Every actually recursively computed warm tmp has exact per-key J!
division and zero remainder, including all collisions and absent keys. -/
theorem marked_tower_refined_runtime_W_ENTIRE_group_divmod
    (size marks : Nat) (em : Bool)
    (state : bitValue em≤marks ∧ marks+bitValue (!em)≤size)
    (sigma sing j depth : Nat) (positive : 0<depth) (sigmaBound : sigma≤marks-bitValue em)
    (cache : MarkedTowerRefinedRuntimeCache) (valid : MarkedTowerRefinedRuntimeCacheModels cache)
    (wanted : MarkedTowerRefinedSourceSignature) :
    (Factorial j : Int)*weightedTableLookup
      (markedTowerRefinedRuntimeWDividedGroup markedTowerRefinedRuntimeW size marks em sigma sing j depth cache).1 wanted=
      weightedTableLookup
        (markedTowerRefinedRuntimeWTmp markedTowerRefinedRuntimeW size marks em sigma sing j depth cache).1 wanted ∧
    weightedTableLookup
      (markedTowerRefinedRuntimeWTmp markedTowerRefinedRuntimeW size marks em sigma sing j depth cache).1 wanted % (Factorial j : Int)=0 := by
  have tmp := marked_tower_refined_runtime_W_tmp_ENTIRE_execution markedTowerRefinedRuntimeW size marks em
    (marked_tower_refined_runtime_W_ENTIRE_callback_models _) sigma sing j depth cache valid
  have divisible : (Factorial j : Int)∣weightedTableLookup
      (markedTowerRefinedRuntimeWTmp markedTowerRefinedRuntimeW size marks em sigma sing j depth cache).1 wanted := by
    change (Factorial j : Int)∣weightedTableObservation _ (fun signature => if signature=wanted then 1 else 0)
    rw [tmp.1]
    exact marked_tower_refined_literal_W_ENTIRE_tmp_divisible size marks em state sigma sing j depth positive
      sigmaBound markedTowerNumericMixedEntryHierarchyGraphW (fun _ _ _ _ _ _ _ => rfl)
      markedTowerRefinedOrbitColdCache marked_tower_refined_orbit_ENTIRE_cold_models wanted
  constructor
  · unfold markedTowerRefinedRuntimeWDividedGroup
    rw [marked_tower_source_table_ENTIRE_map_weights_lookup _
      (marked_tower_refined_runtime_W_tmp_ENTIRE_unique markedTowerRefinedRuntimeW size marks em sigma sing j depth cache)
      (fun weight => weight/(Factorial j : Int)) (Int.zero_ediv _) wanted]
    exact Int.mul_ediv_cancel' divisible
  · obtain ⟨multiple,same⟩ := divisible
    rw [same]
    exact Int.mul_emod_right _ _

/-- Every complete original graph/tag output fiber is evaluated by the genuine
recursive warm runtime, including absent keys and the free-entry multiplicity. -/
theorem marked_tower_refined_runtime_W_ENTIRE_original_graph_output_fiber
    (size marks : Nat) (em : Bool) (depth : Nat) (positive : 0<depth)
    (cache : MarkedTowerRefinedRuntimeCache) (valid : MarkedTowerRefinedRuntimeCacheModels cache)
    (wanted : MarkedTowerRefinedSourceSignature) :
    weightedTableLookup (markedTowerRefinedRuntimeW size marks em depth cache).1 wanted=
      if bitValue em≤marks ∧ marks+bitValue (!em)≤size then
        ((if em then 1 else size-marks : Nat) : Int)*
          (finiteCardinality ⟨subtypeListing
            (markedTowerNumericHierarchyGraphDataListing (size,marks,em) depth)
            (fun data => markedTowerNumericHierarchyGraphDataSignature (size,marks,em) depth data=wanted)⟩ : Int)
      else 0 := by
  unfold weightedTableLookup
  rw [(marked_tower_refined_runtime_W_ENTIRE_execution size marks em depth positive cache valid).1]
  unfold markedTowerNumericMixedEntryHierarchyGraphW
  split
  · rw [weighted_table_scale_observation,
      marked_tower_numeric_hierarchy_ENTIRE_fixed_entry_graph_W_observation (size,marks,em) depth,
      finite_listing_indicator_count_integer]
  · rfl

/-- Every original physical returned graph is counted using genuine recursive
warm W calls. Neither a numeric profile enumeration nor callback correctness
nor a sorted physical child schedule is a supplied hypothesis. -/
theorem marked_tower_refined_runtime_W_ENTIRE_actual_physical_graph_recurrence
    {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
    (different : fresh≠header) (unmarked : ¬marks fresh) (depth : Nat) (positive : 0<depth)
    (cache : MarkedTowerRefinedRuntimeCache) (valid : MarkedTowerRefinedRuntimeCacheModels cache)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    ((markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth).elements.map
      (fun data => consume (markedTowerRefinedOriginalHierarchySignature vertices header marks fresh depth data))).sum=
      markedTowerRefinedReturnedPrunedMObservation
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length depth
        (fun size count em level => (markedTowerRefinedRuntimeW size count em level cache).1) cache.orbits consume :=
  (marked_tower_returned_ENTIRE_original_graph_cached_M_recurrence vertices header fresh marks
    different unmarked depth (fun size count em level => (markedTowerRefinedRuntimeW size count em level cache).1)
    (fun child _ childMarks childEntry childDepth childPositive observe =>
      (marked_tower_refined_runtime_W_ENTIRE_execution child childMarks childEntry childDepth childPositive cache valid).1 observe)
    cache.orbits valid.orbits positive consume).trans
      (marked_tower_refined_returned_ENTIRE_cached_M_remaining_mark_pruning _ _ _ _ cache.orbits valid.orbits consume)

theorem marked_tower_refined_runtime_W_ENTIRE_actual_physical_graph_output_fiber
    {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
    (different : fresh≠header) (unmarked : ¬marks fresh) (depth : Nat) (positive : 0<depth)
    (cache : MarkedTowerRefinedRuntimeCache) (valid : MarkedTowerRefinedRuntimeCacheModels cache)
    (wanted : MarkedTowerRefinedSourceSignature) :
    markedTowerRefinedReturnedPrunedMObservation
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length depth
        (fun size count em level => (markedTowerRefinedRuntimeW size count em level cache).1) cache.orbits
        (fun signature => if signature=wanted then 1 else 0)=
      (finiteCardinality ⟨subtypeListing
        (markedTowerRefinedOriginalReturnedTaggedGraphListing vertices header marks fresh depth)
        (fun data => markedTowerRefinedOriginalHierarchySignature vertices header marks fresh depth data=wanted)⟩ : Int) :=
  (marked_tower_refined_runtime_W_ENTIRE_actual_physical_graph_recurrence vertices header fresh marks
    different unmarked depth positive cache valid _).symm.trans (finite_listing_indicator_count_integer _ _)

end ReducibleFlow.Formal


/-! FR571: full original root degree census through both physical source/graph maps. -/

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
universe u w

/-- Every ordinary vertex is settled at the original root; the degree key
records every free vertex's actual full outgoing degree. -/
noncomputable def markedTowerOriginalRootDegreeWord {C : Type u}
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (graph : C → C → Prop) : List Nat :=
  sortedMassList ((subtypeListing vertices (fun a => ¬(marks a ∨ a=header))).elements.map
    (fun a => levelActualNonReturnDegree vertices graph none a.val))

theorem marked_tower_refined_root_ENTIRE_zero_depth_signature
    {C : Type u} (vertices : FiniteListing C) (hard : C → Prop) (degree : C → Nat)
    (route : C → Option (Fin 0)) :
    markedTowerRefinedPhysicalParentSignature vertices hard route degree=
      ([],[],sortedMassList ((subtypeListing vertices (fun a => ¬hard a)).elements.map (fun a => degree a.val))) := by
  have empty : route=fun _ => none := by
    funext a
    cases chosen : route a with
    | none => rfl
    | some i => exact Fin.elim0 i
  rw [empty]
  simp only [markedTowerRefinedPhysicalParentSignature,finListing,List.finRange_zero,List.map_nil]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · apply sorted_mass_permutation_equal
      exact marked_tower_refined_physical_ENTIRE_selected_degree_transport vertices vertices ({ forward := id, backward := id, left_inverse := fun _ => rfl, right_inverse := fun _ => rfl } : LabelIso C C)
        (fun a => ¬hard a ∧ (none : Option (Fin 0))=none) (fun a => ¬hard a)
        (fun _ => ⟨fun hit => ⟨hit,rfl⟩,fun hit => hit.1⟩) degree degree (fun _ => rfl)

section RootSourceTags
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (outer : MarkedTowerPhysicalNativeOuter frame marks none)
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)

/-- There is exactly one depth-zero ancestor-tag assignment on each entire
independent root source stock. Neither a source subset nor graph edge is lost. -/
noncomputable def markedTowerFiniteRootWholeSourceZeroTagLabels :
    LabelIso (∀ q,MarkedTowerFiniteReturnedCellSources fuel vertices frame marks none outer children q)
      (MarkedTowerFiniteWholeSourceParentTags fuel vertices frame marks none outer children 0) where
  forward sources := ⟨sources,fun _ => none,by
    intro q a
    constructor
    · rintro ⟨r,same,_⟩
      cases same
    · intro impossible
      exact False.elim (impossible rfl)⟩
  backward data := data.fst
  left_inverse := fun _ => rfl
  right_inverse := by
    rintro ⟨sources,tag,support⟩
    apply sigma_subtype_components_ext
    · rfl
    · funext a
      change (none : Option (Fin 0))=tag a
      cases chosen : tag a with
      | none => rfl
      | some i => exact Fin.elim0 i

end RootSourceTags

section RootPhysicalDegreeSignature
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (header : C) (marks : C → Prop) (root : frame.entry frame.root=header)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks none)
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
variable (bodies : MarkedTowerFiniteRootChildrenSpec fuel vertices frame marks children)

/-- Direct full-degree key of the graph assembled from independent root
covered-source cells and independently accepted returned children. -/
noncomputable def markedTowerFiniteRootSourcesDegreeWord
    (sources : ∀ q,MarkedTowerFiniteReturnedCellSources fuel vertices frame marks none outer children q) : List Nat :=
  let parent := (markedTowerFiniteReturnedLiftContentsLabels fuel vertices frame marks none header root).backward
    ⟨outer,⟨children,bodies⟩,sources⟩
  markedTowerOriginalRootDegreeWord vertices header marks
    (markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks none
      (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks none parent.val)))

theorem marked_tower_finite_root_ENTIRE_whole_source_degree_signature
    (data : MarkedTowerFiniteWholeSourceParentTags fuel vertices frame marks none outer children 0) :
    markedTowerFiniteRefinedWholeSourceParentSignature fuel vertices frame header marks none root outer children bodies 0 data=
      ([],[],markedTowerFiniteRootSourcesDegreeWord fuel vertices frame header marks root outer children bodies data.fst) := by
  let labels : LabelIso {a : C // (none : Option C)≠some a} C := {
    forward := Subtype.val
    backward := fun a => ⟨a,by intro same; cases same⟩
    left_inverse := fun _ => rfl
    right_inverse := fun _ => rfl }
  let parent := (markedTowerFiniteReturnedLiftContentsLabels fuel vertices frame marks none header root).backward
    ⟨outer,⟨children,bodies⟩,data.fst⟩
  let graph := markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks none
    (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks none parent.val))
  let route : C → Option (Fin 0) := data.snd.val
  have transport := marked_tower_refined_physical_parent_ENTIRE_transport 0
    (subtypeListing vertices (fun a => (none : Option C)≠some a)) vertices labels
    (fun a => marks a.val ∨ a.val=header) (fun a => marks a ∨ a=header)
    (fun a => route a.val) route
    (fun a => levelActualNonReturnDegree vertices graph none a.val)
    (fun a => levelActualNonReturnDegree vertices graph none a)
    (fun _ => Iff.rfl) (fun _ => rfl) (fun _ => rfl)
  exact transport.trans (marked_tower_refined_root_ENTIRE_zero_depth_signature vertices _ _ route)

/-- The complete physical root parent dictionary counts each full original
free-degree key, using BOTH source/tag maps. No scalar projection is used. -/
theorem marked_tower_finite_root_ENTIRE_whole_source_degree_census
    (consume : List Nat → Int) :
    weightedTableObservation
      (markedTowerFiniteRefinedWholeParentDictionary fuel vertices frame header marks none outer children 0)
      (fun signature => consume signature.2.2)=
      ((markedTowerFiniteReturnedCoveredCellProductListing fuel vertices frame marks none outer children).elements.map
        (fun sources => consume
          (markedTowerFiniteRootSourcesDegreeWord fuel vertices frame header marks root outer children bodies sources))).sum := by
  rw [marked_tower_finite_refined_ENTIRE_whole_source_parent_census
    fuel vertices frame header marks none root outer children bodies 0]
  let labels := markedTowerFiniteRootWholeSourceZeroTagLabels fuel vertices frame marks outer children
  exact weighted_sum_relabel_integer
    (markedTowerFiniteRefinedWholeSourceParentTagsListing fuel vertices frame marks none outer children 0)
    (markedTowerFiniteReturnedCoveredCellProductListing fuel vertices frame marks none outer children)
    labels.symm _ _ (fun data => by
      rw [marked_tower_finite_root_ENTIRE_whole_source_degree_signature fuel vertices frame header marks root outer children bodies data]
      dsimp only [labels,LabelIso.symm,markedTowerFiniteRootWholeSourceZeroTagLabels])

end RootPhysicalDegreeSignature

section RootVaryingChildrenDegree
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (header : C) (marks : C → Prop) (root : frame.entry frame.root=header)

noncomputable def markedTowerFiniteRootDegreeLiftContentsListing :
    FiniteListing (MarkedTowerFiniteReturnedLiftContents fuel vertices frame marks none) :=
  sigmaListing (levelMarkedFlatGraphListing frame.vertices frame.root
    (fun q => markedTowerPhysicalSingletonSlots frame marks q ∨ markedTowerPhysicalChildSlots frame q) none)
    (fun outer => sigmaListing (markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks)
      (fun children => markedTowerFiniteReturnedCoveredCellProductListing fuel vertices frame marks none outer children.val))

noncomputable def markedTowerFiniteRootDegreeDictionary : FiniteWeightedTable (List Nat) :=
  weightedTableCoalesce
    ((levelMarkedFlatGraphListing frame.vertices frame.root
      (fun q => markedTowerPhysicalSingletonSlots frame marks q ∨ markedTowerPhysicalChildSlots frame q) none).elements.flatMap
      (fun outer => (markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks).elements.flatMap
        (fun children => weightedTablePushforward (fun signature : MarkedTowerRefinedSourceSignature => signature.2.2)
          (markedTowerFiniteRefinedWholeParentDictionary fuel vertices frame header marks none outer children.val 0))))

noncomputable def markedTowerFiniteRootNodeDegreeWord
    (node : {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks none //
      MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices frame header marks none node}) : List Nat :=
  markedTowerOriginalRootDegreeWord vertices header marks
    (markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks none
      (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks none node.val)))

include root in
/-- The degree dictionary varies over every actual root outer graph and every
independent accepted child family, retaining every full native parent graph. -/
theorem marked_tower_finite_root_ENTIRE_varying_children_degree_census
    (consume : List Nat → Int) :
    weightedTableObservation (markedTowerFiniteRootDegreeDictionary fuel vertices frame header marks) consume=
      ((markedTowerFiniteNativeCompatibleRecursiveNodeListing fuel vertices frame header marks none).elements.map
        (fun node => consume (markedTowerFiniteRootNodeDegreeWord fuel vertices frame header marks node))).sum := by
  let sources := markedTowerFiniteRootDegreeLiftContentsListing fuel vertices frame marks
  let weight := fun data : MarkedTowerFiniteReturnedLiftContents fuel vertices frame marks none =>
    consume (markedTowerFiniteRootSourcesDegreeWord fuel vertices frame header marks root
      data.fst data.snd.fst.val data.snd.fst.property data.snd.snd)
  have sourceCensus : weightedTableObservation
      (markedTowerFiniteRootDegreeDictionary fuel vertices frame header marks) consume=
      (sources.elements.map weight).sum := by
    have flatten {I : Type u} (indices : List I) (table : I → FiniteWeightedTable (List Nat)) (observe : List Nat → Int) :
        weightedTableObservation (indices.flatMap table) observe=
          (indices.map (fun i => weightedTableObservation (table i) observe)).sum :=
      flat_map_weight_sum_integer indices table (fun entry => entry.2*observe entry.1)
    unfold markedTowerFiniteRootDegreeDictionary
    rw [weighted_table_coalesce_observation,flatten]
    dsimp only [sources,markedTowerFiniteRootDegreeLiftContentsListing]
    rw [weighted_sigma_sum_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro outer _
    rw [flatten,weighted_sigma_sum_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro children _
    rw [weighted_table_pushforward_observation,
      marked_tower_finite_root_ENTIRE_whole_source_degree_census fuel vertices frame header marks root outer children.val children.property]
  refine sourceCensus.trans ?_
  let labels := markedTowerFiniteReturnedLiftContentsLabels fuel vertices frame marks none header root
  exact (weighted_sum_relabel_integer
    (markedTowerFiniteNativeCompatibleRecursiveNodeListing fuel vertices frame header marks none)
    sources labels (fun node => consume (markedTowerFiniteRootNodeDegreeWord fuel vertices frame header marks node)) weight
    (fun node => by
      apply congrArg consume
      change markedTowerFiniteRootNodeDegreeWord fuel vertices frame header marks node=
        markedTowerOriginalRootDegreeWord vertices header marks
          (markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks none
            (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks none
              (labels.backward (labels.forward node)).val)))
      rw [labels.left_inverse]
      rfl)).symm

end RootVaryingChildrenDegree

/-- BOTH all-shape root maps at the proved universal physical-size fuel,
without an assumed root grammar or a supplied physical profile. -/
noncomputable def markedTowerFiniteRootDegreeALLShapeOriginalGraphLabels
    {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) :
    LabelIso
      (Sigma (fun shape : MarkedTowerFiniteNativeShape vertices header marks none =>
        {node : MarkedTowerFiniteNativeRecursiveNodeContents (2*vertices.elements.length) vertices
            (markedTowerFiniteEntryShapeFrame vertices shape.val) marks none //
          MarkedTowerFiniteNativeRecursiveNodeCompatible (2*vertices.elements.length) vertices
            (markedTowerFiniteEntryShapeFrame vertices shape.val) header marks none node}))
      (MarkedTowerFiniteOriginalJointCoreGraphs C header marks) :=
  (sigmaFiberwiseLabels _ _ (fun shape : MarkedTowerFiniteNativeShape vertices header marks none =>
    (markedTowerFiniteAcceptedNativeRecursiveNodeLabels (2*vertices.elements.length) vertices
      (markedTowerFiniteEntryShapeFrame vertices shape.val) header marks none).symm)).trans
    ((markedTowerFiniteNativePopulationNodeLabels (2*vertices.elements.length) vertices header marks none).symm.trans
      (markedTowerFiniteIndependentNativeOriginalLabels vertices header marks))

theorem marked_tower_finite_root_ENTIRE_ALL_shape_degree_graph_coordinates
    {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (data : Sigma (fun shape : MarkedTowerFiniteNativeShape vertices header marks none =>
      {node : MarkedTowerFiniteNativeRecursiveNodeContents (2*vertices.elements.length) vertices
          (markedTowerFiniteEntryShapeFrame vertices shape.val) marks none //
        MarkedTowerFiniteNativeRecursiveNodeCompatible (2*vertices.elements.length) vertices
          (markedTowerFiniteEntryShapeFrame vertices shape.val) header marks none node})) :
    ((markedTowerFiniteRootDegreeALLShapeOriginalGraphLabels vertices header marks).forward data).val.val=
      markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode (2*vertices.elements.length) vertices
        (markedTowerFiniteEntryShapeFrame vertices data.fst.val) marks none
        (markedTowerFiniteNativeRecursiveNodePhysicalContents (2*vertices.elements.length) vertices
          (markedTowerFiniteEntryShapeFrame vertices data.fst.val) marks none data.snd.val)) := rfl

/-- Whole root source dictionary over all independent actual physical shapes.
Every original graph has exactly one recovered shape/whole code under the
protected inverse maps; no grammar or profile predicate supplies coverage. -/
noncomputable def markedTowerOriginalRootALLShapeDegreeDictionary
    {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) :
    FiniteWeightedTable (List Nat) :=
  weightedTableCoalesce ((markedTowerFiniteNativeShapeListing vertices header marks none).elements.flatMap
    (fun shape => markedTowerFiniteRootDegreeDictionary (2*vertices.elements.length) vertices
      (markedTowerFiniteEntryShapeFrame vertices shape.val) header marks))

/-- The ENTIRE original root graph domain has the full independently
assembled source degree dictionary, for every signed consumer and every order. -/
theorem marked_tower_original_root_ENTIRE_ALL_shape_full_degree_census
    {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (consume : List Nat → Int) :
    weightedTableObservation (markedTowerOriginalRootALLShapeDegreeDictionary vertices header marks) consume=
      ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
        (fun graph => consume (markedTowerOriginalRootDegreeWord vertices header marks graph.val.val))).sum := by
  let shapes := markedTowerFiniteNativeShapeListing vertices header marks none
  let nodes := sigmaListing shapes (fun shape => markedTowerFiniteNativeCompatibleRecursiveNodeListing
    (2*vertices.elements.length) vertices (markedTowerFiniteEntryShapeFrame vertices shape.val) header marks none)
  let labels := markedTowerFiniteRootDegreeALLShapeOriginalGraphLabels vertices header marks
  have partition : weightedTableObservation (markedTowerOriginalRootALLShapeDegreeDictionary vertices header marks) consume=
      (nodes.elements.map (fun data => consume (markedTowerFiniteRootNodeDegreeWord (2*vertices.elements.length) vertices
        (markedTowerFiniteEntryShapeFrame vertices data.fst.val) header marks data.snd))).sum := by
    unfold markedTowerOriginalRootALLShapeDegreeDictionary
    rw [weighted_table_coalesce_observation]
    have flattened := flat_map_weight_sum_integer shapes.elements
      (fun shape => markedTowerFiniteRootDegreeDictionary (2*vertices.elements.length) vertices
        (markedTowerFiniteEntryShapeFrame vertices shape.val) header marks)
      (fun entry => entry.2*consume entry.1)
    change weightedTableObservation (shapes.elements.flatMap _) consume=_
    rw [show weightedTableObservation (shapes.elements.flatMap
        (fun shape => markedTowerFiniteRootDegreeDictionary (2*vertices.elements.length) vertices
          (markedTowerFiniteEntryShapeFrame vertices shape.val) header marks)) consume=_ from flattened]
    dsimp only [nodes]
    rw [weighted_sigma_sum_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro shape _
    exact marked_tower_finite_root_ENTIRE_varying_children_degree_census (2*vertices.elements.length) vertices
      (markedTowerFiniteEntryShapeFrame vertices shape.val) header marks shape.property.1 consume
  refine partition.trans ?_
  exact weighted_sum_relabel_integer nodes (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks) labels _ _
    (fun data => by
      rw [marked_tower_finite_root_ENTIRE_ALL_shape_degree_graph_coordinates]
      rfl)

/-- Every complete original root degree-multiset fiber, absent keys included,
is counted by the whole independent physical source construction. -/
theorem marked_tower_original_root_ENTIRE_ALL_shape_full_degree_output_fiber
    {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (wanted : List Nat) :
    weightedTableLookup (markedTowerOriginalRootALLShapeDegreeDictionary vertices header marks) wanted=
      (finiteCardinality ⟨subtypeListing (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks)
        (fun graph => markedTowerOriginalRootDegreeWord vertices header marks graph.val.val=wanted)⟩ : Int) :=
  (marked_tower_original_root_ENTIRE_ALL_shape_full_degree_census vertices header marks
    (fun word => if word=wanted then 1 else 0)).trans (finite_listing_indicator_count_integer _ _)

/-- Genuine physical graph relabeling preserves the complete root degree word.
This applies to independent owner/entry allocations and numeric profile naming,
provided their already-proved graph/header/mark coordinates are retained. -/
theorem marked_tower_original_root_ENTIRE_degree_word_graph_iso
    {C : Type u} {D : Type w} {graph : C → C → Prop} {other : D → D → Prop}
    (vertices : FiniteListing C) (target : FiniteListing D) (iso : GraphIso graph other)
    (header : C) (otherHeader : D) (marks : C → Prop) (otherMarks : D → Prop)
    (headerPin : iso.forward header=otherHeader)
    (marked : ∀ a,otherMarks (iso.forward a) ↔ marks a) :
    markedTowerOriginalRootDegreeWord vertices header marks graph=
      markedTowerOriginalRootDegreeWord target otherHeader otherMarks other := by
  let labels : LabelIso C D := ⟨iso.forward,iso.backward,iso.left_inverse,iso.right_inverse⟩
  unfold markedTowerOriginalRootDegreeWord
  apply sorted_mass_permutation_equal
  apply marked_tower_refined_physical_ENTIRE_selected_degree_transport vertices target labels
  · intro a
    have rootPin : iso.forward a=otherHeader ↔ a=header := by
      rw [←headerPin]
      exact ⟨label_iso_injective labels,congrArg iso.forward⟩
    exact not_congr (or_congr (marked a) rootPin)
  · intro a
    exact level_actual_nonreturn_degree_iso vertices target iso none a

end ReducibleFlow.Formal


/-! FR572: full original root degree profile census with actual color allocations and both naming divisions. -/

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
universe u

noncomputable def markedTowerFiniteRootPhysicalDegreeWord {C : Type u}
    (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
    {header : C}
    (data : {contents : MarkedTowerFiniteNativePhysicalContents fuel vertices frame marks none //
      MarkedTowerFiniteNativePhysicalContentsAccepted fuel vertices frame header marks none contents}) : List Nat :=
  markedTowerOriginalRootDegreeWord vertices header marks
    (markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks none data.val))

/-- Every complete accepted physical parent, before output grouping, carries
its actual degree word through the graph/source inverse pair. -/
theorem marked_tower_refined_root_ENTIRE_physical_degree_census
    {C : Type u} (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
    (consume : List Nat → Int) :
    weightedTableObservation (markedTowerFiniteRootDegreeDictionary fuel vertices frame (frame.entry frame.root) marks) consume=
      ((markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel vertices frame (frame.entry frame.root) marks none).elements.map
        (fun data => consume (markedTowerFiniteRootPhysicalDegreeWord fuel vertices frame marks data))).sum := by
  rw [marked_tower_finite_root_ENTIRE_varying_children_degree_census fuel vertices frame (frame.entry frame.root) marks rfl]
  let labels := markedTowerFiniteAcceptedNativeRecursiveNodeLabels fuel vertices frame (frame.entry frame.root) marks none
  exact weighted_sum_relabel_integer
    (markedTowerFiniteNativeCompatibleRecursiveNodeListing fuel vertices frame (frame.entry frame.root) marks none)
    (markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel vertices frame (frame.entry frame.root) marks none)
    labels.symm _ _ (fun _ => rfl)

section RootPhysicalFrameDegreeTransport
variable {C D : Type u} (fuel : Nat) (vertices : FiniteListing C) (target : FiniteListing D)
variable (first : MarkedTowerPhysicalLevelFrame C) (second : MarkedTowerPhysicalLevelFrame D)
variable (labels : LabelIso C D) (coords : MarkedTowerPhysicalFrameCoordinates labels first second)
variable (marks : C → Prop) (otherMarks : D → Prop)
variable (marked : ∀ a,marks a ↔ otherMarks (labels.forward a))

/-- Both accepted physical parent maps retain EVERY final free degree under
actual graph/header/mark transport, including all nested source choices. -/
theorem marked_tower_refined_root_ENTIRE_frame_forward_degree_word
    (data : {contents : MarkedTowerFiniteNativePhysicalContents fuel vertices first marks none //
      MarkedTowerFiniteNativePhysicalContentsAccepted fuel vertices first (first.entry first.root) marks none contents}) :
    markedTowerFiniteRootPhysicalDegreeWord fuel vertices first marks data=
      markedTowerFiniteRootPhysicalDegreeWord fuel target second otherMarks
        ((markedTowerFrameFiniteAcceptedContentsLabels fuel vertices target first second labels coords marks otherMarks marked none
          (first.entry first.root)).forward data) := by
  let iso : GraphIso
      (markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices first marks none data.val))
      (markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel target second otherMarks none
        ((markedTowerFrameFiniteAcceptedContentsLabels fuel vertices target first second labels coords marks otherMarks marked none
          (first.entry first.root)).forward data).val)) :=
    ⟨labels.forward,labels.backward,labels.left_inverse,labels.right_inverse,
      marked_tower_frame_finite_ENTIRE_accepted_contents_graph fuel vertices target first second labels coords
        marks otherMarks marked none (first.entry first.root) data⟩
  apply marked_tower_original_root_ENTIRE_degree_word_graph_iso vertices target iso
  · rfl
  · exact fun a => (marked a).symm

include labels coords marked in
/-- Complete source dictionaries are invariant under the actual physical
allocation/reindexing maps, for arbitrary signed full-degree consumers. -/
theorem marked_tower_refined_root_ENTIRE_frame_degree_census
    (consume : List Nat → Int) :
    weightedTableObservation (markedTowerFiniteRootDegreeDictionary fuel vertices first (first.entry first.root) marks) consume=
      weightedTableObservation (markedTowerFiniteRootDegreeDictionary fuel target second (second.entry second.root) otherMarks) consume := by
  rw [marked_tower_refined_root_ENTIRE_physical_degree_census,
    marked_tower_refined_root_ENTIRE_physical_degree_census]
  have header : labels.forward (first.entry first.root)=second.entry second.root :=
    (coords.entry first.root).symm.trans (congrArg second.entry coords.root)
  let source := markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel vertices first (first.entry first.root) marks none
  let destination := markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel target second (second.entry second.root) otherMarks none
  let iso := markedTowerFrameFiniteAcceptedContentsLabels fuel vertices target first second labels coords marks otherMarks marked none
    (first.entry first.root)
  have compare := weighted_sum_relabel_integer source
    (markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel target second (labels.forward (first.entry first.root)) otherMarks none)
    iso (fun data => consume (markedTowerFiniteRootPhysicalDegreeWord fuel vertices first marks data))
    (fun data => consume (markedTowerOriginalRootDegreeWord target (labels.forward (first.entry first.root)) otherMarks
      (markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel target second otherMarks none data.val))))
    (fun data => by
      apply congrArg consume
      exact marked_tower_original_root_ENTIRE_degree_word_graph_iso vertices target
        ⟨labels.forward,labels.backward,labels.left_inverse,labels.right_inverse,
          marked_tower_frame_finite_ENTIRE_accepted_contents_graph fuel vertices target first second labels coords
            marks otherMarks marked none (first.entry first.root) data⟩
        _ _ _ _ rfl (fun a => (marked a).symm))
  have normalize (a b : D) (equal : a=b) :
      ((markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel target second a otherMarks none).elements.map
        (fun data => consume (markedTowerOriginalRootDegreeWord target a otherMarks
          (markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel target second otherMarks none data.val))))).sum=
      ((markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel target second b otherMarks none).elements.map
        (fun data => consume (markedTowerOriginalRootDegreeWord target b otherMarks
          (markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel target second otherMarks none data.val))))).sum := by
    cases equal
    rfl
  exact compare.trans (normalize _ _ header)

end RootPhysicalFrameDegreeTransport

section RootProfileDegreeNormalization
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)

/-- The two-color allocation bijection preserves complete output dictionaries,
not only the total number of accepted parents. -/
theorem marked_tower_refined_root_ENTIRE_allocated_degree_census
    (allocation : MarkedTowerPhysicalLabelAllocation vertices frame marks) (consume : List Nat → Int) :
    weightedTableObservation (markedTowerFiniteRootDegreeDictionary fuel vertices frame (frame.entry frame.root) marks) consume=
      weightedTableObservation (markedTowerFiniteRootDegreeDictionary fuel vertices
        (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation)
        ((markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation).entry
          (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation).root) marks) consume :=
  marked_tower_refined_root_ENTIRE_frame_degree_census fuel vertices vertices frame _
    (markedTowerPhysicalAllocationGlobalLabels vertices frame marks allocation).val
    (markedTowerPhysicalAllocationFrameCoordinates vertices frame marks allocation) marks marks
    (fun a => (marked_tower_physical_ENTIRE_allocation_global_marks vertices frame marks allocation a).symm) consume

/-- Independent actual entry-point normalization and profile naming preserve
every degree output fiber across the entire accepted root parent population. -/
theorem marked_tower_refined_root_ENTIRE_profile_named_degree_census
    (shape : MarkedTowerPhysicalProfileNamedShape vertices frame marks) (consume : List Nat → Int) :
    weightedTableObservation (markedTowerFiniteRootDegreeDictionary fuel vertices
      (markedTowerFiniteEntryShapeFrame vertices shape.fst.val)
      ((markedTowerFiniteEntryShapeFrame vertices shape.fst.val).entry
        (markedTowerFiniteEntryShapeFrame vertices shape.fst.val).root) marks) consume=
      weightedTableObservation (markedTowerFiniteRootDegreeDictionary fuel vertices frame (frame.entry frame.root) marks) consume :=
  (marked_tower_refined_root_ENTIRE_frame_degree_census fuel vertices vertices
    (markedTowerPhysicalProfileNamedShapeFrame vertices frame marks shape)
    (markedTowerFiniteEntryShapeFrame vertices shape.fst.val) (LabelIso.identity C)
    (markedTowerPhysicalProfileNamedShapeCoordinates vertices frame marks shape) marks marks (fun _ => Iff.rfl) consume).symm.trans
      (marked_tower_refined_root_ENTIRE_allocated_degree_census fuel vertices frame marks
        (markedTowerPhysicalProfileShapeToAllocation vertices frame marks shape) consume).symm

theorem marked_tower_refined_root_ENTIRE_profile_shape_degree_census
    (shape : MarkedTowerFiniteRootNativeProfileShape vertices frame marks) (consume : List Nat → Int) :
    weightedTableObservation (markedTowerFiniteRootDegreeDictionary fuel vertices
      (markedTowerFiniteEntryShapeFrame vertices shape.val.val)
      ((markedTowerFiniteEntryShapeFrame vertices shape.val.val).entry
        (markedTowerFiniteEntryShapeFrame vertices shape.val.val).root) marks) consume=
      weightedTableObservation (markedTowerFiniteRootDegreeDictionary fuel vertices frame (frame.entry frame.root) marks) consume :=
  marked_tower_refined_root_ENTIRE_profile_named_degree_census fuel vertices frame marks
    ⟨⟨shape.val.val,shape.val.property.1⟩,Classical.choice shape.property⟩ consume

end RootProfileDegreeNormalization
section RootProfileCompleteDegreeGrouping
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)

noncomputable def markedTowerFiniteRootProfileDegreeObservation (consume : List Nat → Int) : Int :=
  ((markedTowerFiniteRootNativeProfileShapeListing vertices frame marks).elements.map (fun shape =>
    weightedTableObservation (markedTowerFiniteRootDegreeDictionary fuel vertices
      (markedTowerFiniteEntryShapeFrame vertices shape.val.val)
      ((markedTowerFiniteEntryShapeFrame vertices shape.val.val).entry
        (markedTowerFiniteEntryShapeFrame vertices shape.val.val).root) marks) consume)).sum

/-- The actual two-color allocation factor and repeated-profile naming
multiplicity hold for EVERY complete signed degree consumer. -/
theorem marked_tower_refined_root_ENTIRE_profile_degree_naming_numerator
    (consume : List Nat → Int) :
    (markedTowerPhysicalProfileNamingFactor vertices frame marks : Int)*
      markedTowerFiniteRootProfileDegreeObservation fuel vertices frame marks consume=
      (markedTowerPhysicalSlotAllocationFactor vertices frame marks : Int)*
        weightedTableObservation (markedTowerFiniteRootDegreeDictionary fuel vertices frame (frame.entry frame.root) marks) consume := by
  have names : (markedTowerFiniteRootNativeProfileShapeListing vertices frame marks).elements.length*
      markedTowerPhysicalProfileNamingFactor vertices frame marks=markedTowerPhysicalSlotAllocationFactor vertices frame marks := by
    rw [bijection_listing_length (markedTowerFiniteRootNativeProfileShapeListing vertices frame marks)
      (markedTowerPhysicalProfileShapeListing vertices frame marks)
      (markedTowerFiniteRootNativeProfileShapeLabels vertices frame marks).forward
      (markedTowerFiniteRootNativeProfileShapeLabels vertices frame marks).backward
      (markedTowerFiniteRootNativeProfileShapeLabels vertices frame marks).left_inverse
      (markedTowerFiniteRootNativeProfileShapeLabels vertices frame marks).right_inverse]
    exact marked_tower_physical_ENTIRE_profile_shape_naming_product vertices frame marks
  have constant : markedTowerFiniteRootProfileDegreeObservation fuel vertices frame marks consume=
      weightedTableObservation (markedTowerFiniteRootDegreeDictionary fuel vertices frame (frame.entry frame.root) marks) consume*
        ((markedTowerFiniteRootNativeProfileShapeListing vertices frame marks).elements.length : Int) := by
    unfold markedTowerFiniteRootProfileDegreeObservation
    simp only [marked_tower_refined_root_ENTIRE_profile_shape_degree_census fuel vertices frame marks]
    rw [finite_listing_constant_integer,cardinality_from_listing]
  rw [constant]
  calc
    _=(((markedTowerFiniteRootNativeProfileShapeListing vertices frame marks).elements.length*
        markedTowerPhysicalProfileNamingFactor vertices frame marks : Nat) : Int)*
        weightedTableObservation (markedTowerFiniteRootDegreeDictionary fuel vertices frame (frame.entry frame.root) marks) consume := by
      rw [Int.natCast_mul]
      ac_rfl
    _=_ := by rw [names]

noncomputable def markedTowerFiniteRootNamedPhysicalDegreeWord
    (data : MarkedTowerFiniteNamedNativeContents frame marks fuel vertices (frame.entry frame.root) none
      (marked_tower_physical_ENTIRE_no_return_slot_colors frame marks)) : List Nat :=
  markedTowerFiniteRootPhysicalDegreeWord fuel vertices frame marks
    ((markedTowerFiniteNamedNativePhysicalProductLabels frame marks fuel vertices (frame.entry frame.root) none
      (marked_tower_physical_ENTIRE_no_return_slot_colors frame marks)).forward data).1

/-- Actual ALL-key/indexing stock, retaining each entire decoded graph and its
complete degree word, before J! division. -/
noncomputable def markedTowerFiniteRootFULLKeyDegreeObservation (consume : List Nat → Int) : Int :=
  ((levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
    (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements.map (fun key =>
      ((markedTowerFiniteNamedNativeContentsListing frame marks fuel vertices (frame.entry frame.root) none
        (marked_tower_physical_ENTIRE_no_return_slot_colors frame marks)).elements.map (fun data =>
          if markedTowerFiniteNamedNativeFullKey frame marks fuel vertices (frame.entry frame.root) none
              (marked_tower_physical_ENTIRE_no_return_slot_colors frame marks) data=key then
            consume (markedTowerFiniteRootNamedPhysicalDegreeWord fuel vertices frame marks data) else 0)).sum)).sum

/-- Each original accepted physical parent has exactly J! actual child
namings even in EVERY complete degree fiber. Literal FULL keys partition this
whole stock; no scalar census or assumed signature factor is substituted. -/
theorem marked_tower_refined_root_ENTIRE_FULL_key_degree_J_numerator
    (consume : List Nat → Int) :
    markedTowerFiniteRootFULLKeyDegreeObservation fuel vertices frame marks consume=
      (Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Int)*
        weightedTableObservation (markedTowerFiniteRootDegreeDictionary fuel vertices frame (frame.entry frame.root) marks) consume := by
  let listing := markedTowerFiniteNamedNativeContentsListing frame marks fuel vertices (frame.entry frame.root) none
    (marked_tower_physical_ENTIRE_no_return_slot_colors frame marks)
  let key := markedTowerFiniteNamedNativeFullKey frame marks fuel vertices (frame.entry frame.root) none
    (marked_tower_physical_ENTIRE_no_return_slot_colors frame marks)
  let labels := markedTowerFiniteNamedNativePhysicalProductLabels frame marks fuel vertices (frame.entry frame.root) none
    (marked_tower_physical_ENTIRE_no_return_slot_colors frame marks)
  have partition := weighted_tag_grouping_integer listing.elements
    (levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
      (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) key
    (fun data => consume (markedTowerFiniteRootNamedPhysicalDegreeWord fuel vertices frame marks data)) (fun _ => 1)
  simp only [Int.mul_one] at partition
  have grouped : markedTowerFiniteRootFULLKeyDegreeObservation fuel vertices frame marks consume=
      (listing.elements.map (fun data => consume (markedTowerFiniteRootNamedPhysicalDegreeWord fuel vertices frame marks data))).sum :=
    by
      refine Eq.trans ?_ partition.symm
      unfold markedTowerFiniteRootFULLKeyDegreeObservation
      apply congrArg List.sum
      apply List.map_congr_left
      intro targetKey _
      apply congrArg List.sum
      apply List.map_congr_left
      intro data _
      by_cases same : key data=targetKey
      · rw [ite_eq_left same,ite_eq_left same]
      · rw [ite_eq_right same,ite_eq_right same]
  rw [grouped]
  rw [weighted_sum_relabel_integer listing
    (productListing (markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel vertices frame (frame.entry frame.root) marks none)
      (markedTowerFiniteNativeChildIndexingListing frame)) labels
    (fun data => consume (markedTowerFiniteRootNamedPhysicalDegreeWord fuel vertices frame marks data))
    (fun data => consume (markedTowerFiniteRootPhysicalDegreeWord fuel vertices frame marks data.1)) (fun _ => rfl),
    weighted_product_sum_integer]
  simp only [finite_listing_constant_integer]
  rw [marked_tower_finite_native_ENTIRE_ALL_child_indexings_J_factorial,sum_map_mul_right_integer,
    ←marked_tower_refined_root_ENTIRE_physical_degree_census]
  exact Int.mul_comm _ _

/-- BOTH naming divisions now hold over the ENTIRE full-degree root source
population, every actual FULL key, and every actual child indexing. -/
theorem marked_tower_refined_root_ENTIRE_profile_degree_both_naming_numerator
    (consume : List Nat → Int) :
    ((markedTowerPhysicalProfileNamingFactor vertices frame marks*
      Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Nat) : Int)*
      markedTowerFiniteRootProfileDegreeObservation fuel vertices frame marks consume=
      (markedTowerPhysicalSlotAllocationFactor vertices frame marks : Int)*
        markedTowerFiniteRootFULLKeyDegreeObservation fuel vertices frame marks consume := by
  rw [Int.natCast_mul,marked_tower_refined_root_ENTIRE_FULL_key_degree_J_numerator]
  calc
    _=(Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Int)*
        ((markedTowerPhysicalProfileNamingFactor vertices frame marks : Int)*
          markedTowerFiniteRootProfileDegreeObservation fuel vertices frame marks consume) := by ac_rfl
    _=_ := by rw [marked_tower_refined_root_ENTIRE_profile_degree_naming_numerator]; ac_rfl

/-- Each complete signed consumer has the exact naming quotient and zero
remainder. In particular this applies separately to every output degree fiber. -/
theorem marked_tower_refined_root_ENTIRE_profile_degree_both_naming_divmod
    (consume : List Nat → Int) :
    let numerator := (markedTowerPhysicalSlotAllocationFactor vertices frame marks : Int)*
      markedTowerFiniteRootFULLKeyDegreeObservation fuel vertices frame marks consume
    let denominator := ((markedTowerPhysicalProfileNamingFactor vertices frame marks*
      Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Nat) : Int)
    numerator/denominator=markedTowerFiniteRootProfileDegreeObservation fuel vertices frame marks consume ∧
      numerator%denominator=0 := by
  dsimp only
  rw [←marked_tower_refined_root_ENTIRE_profile_degree_both_naming_numerator]
  exact ⟨Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr (Nat.ne_of_gt
    (Nat.mul_pos (marked_tower_physical_ENTIRE_profile_naming_factor_positive vertices frame marks) (factorial_positive _)))),
    Int.mul_emod_right _ _⟩

end RootProfileCompleteDegreeGrouping
section OriginalRootProfileDegreeCensus
variable {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)

/-- BOTH original profile graph/independent complete physical parent maps at
the proved whole physical-size fuel. Profiles come from actual graph recovery. -/
noncomputable def markedTowerFiniteRootProfileDegreeOriginalLabels :
    LabelIso
      (Sigma fun shape : MarkedTowerFiniteRootNativeProfileShape vertices frame marks =>
        {contents : MarkedTowerFiniteNativePhysicalContents (2*vertices.elements.length) vertices
            (markedTowerFiniteEntryShapeFrame vertices shape.val.val) marks none //
          MarkedTowerFiniteNativePhysicalContentsAccepted (2*vertices.elements.length) vertices
            (markedTowerFiniteEntryShapeFrame vertices shape.val.val) (frame.entry frame.root) marks none contents})
      {graph : MarkedTowerFiniteOriginalJointCoreGraphs C (frame.entry frame.root) marks //
        MarkedTowerFiniteOriginalRootProfileMember vertices frame marks graph} :=
  (markedTowerFiniteRootNativeProfilePopulationNodeLabels (2*vertices.elements.length) vertices frame marks).symm.trans
    (markedTowerFiniteOriginalRootProfileNativeLabels vertices frame marks).symm

theorem marked_tower_refined_root_ENTIRE_profile_original_graph_coordinates
    (data : Sigma fun shape : MarkedTowerFiniteRootNativeProfileShape vertices frame marks =>
      {contents : MarkedTowerFiniteNativePhysicalContents (2*vertices.elements.length) vertices
          (markedTowerFiniteEntryShapeFrame vertices shape.val.val) marks none //
        MarkedTowerFiniteNativePhysicalContentsAccepted (2*vertices.elements.length) vertices
          (markedTowerFiniteEntryShapeFrame vertices shape.val.val) (frame.entry frame.root) marks none contents}) :
    ((markedTowerFiniteRootProfileDegreeOriginalLabels vertices frame marks).forward data).val.val.val=
      markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode (2*vertices.elements.length) vertices
        (markedTowerFiniteEntryShapeFrame vertices data.fst.val.val) marks none data.snd.val) := rfl

/-- Entire original profile-restricted root graph degree census through both
whole graph/source maps; this retains arbitrary signed complete consumers. -/
theorem marked_tower_refined_root_ENTIRE_original_profile_degree_census
    (consume : List Nat → Int) :
    markedTowerFiniteRootProfileDegreeObservation (2*vertices.elements.length) vertices frame marks consume=
      ((markedTowerFiniteOriginalRootProfileGraphListing vertices frame marks).elements.map
        (fun graph => consume (markedTowerOriginalRootDegreeWord vertices (frame.entry frame.root) marks graph.val.val.val))).sum := by
  have atHeader (actual : MarkedTowerPhysicalLevelFrame C) (header : C) (rootPin : actual.entry actual.root=header) :
      weightedTableObservation (markedTowerFiniteRootDegreeDictionary (2*vertices.elements.length) vertices actual header marks) consume=
      ((markedTowerFiniteNativeAcceptedPhysicalContentsListing (2*vertices.elements.length) vertices actual header marks none).elements.map
        (fun data => consume (markedTowerFiniteRootPhysicalDegreeWord (2*vertices.elements.length) vertices actual marks data))).sum := by
    rw [marked_tower_finite_root_ENTIRE_varying_children_degree_census (2*vertices.elements.length) vertices actual header marks rootPin]
    let labels := markedTowerFiniteAcceptedNativeRecursiveNodeLabels (2*vertices.elements.length) vertices actual header marks none
    exact weighted_sum_relabel_integer
      (markedTowerFiniteNativeCompatibleRecursiveNodeListing (2*vertices.elements.length) vertices actual header marks none)
      (markedTowerFiniteNativeAcceptedPhysicalContentsListing (2*vertices.elements.length) vertices actual header marks none)
      labels.symm _ _ (fun _ => rfl)
  let stock := markedTowerFiniteRootNativeProfileNodeListing (2*vertices.elements.length) vertices frame marks
  have classified : markedTowerFiniteRootProfileDegreeObservation (2*vertices.elements.length) vertices frame marks consume=
      (stock.elements.map (fun data => consume (markedTowerFiniteRootPhysicalDegreeWord (2*vertices.elements.length) vertices
        (markedTowerFiniteEntryShapeFrame vertices data.fst.val.val) marks data.snd))).sum := by
    unfold markedTowerFiniteRootProfileDegreeObservation
    dsimp only [stock,markedTowerFiniteRootNativeProfileNodeListing]
    rw [weighted_sigma_sum_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro shape _
    rw [congrArg (fun header => weightedTableObservation
      (markedTowerFiniteRootDegreeDictionary (2*vertices.elements.length) vertices
        (markedTowerFiniteEntryShapeFrame vertices shape.val.val) header marks) consume) shape.val.property.1]
    exact atHeader _ _ shape.val.property.1
  refine classified.trans ?_
  exact weighted_sum_relabel_integer stock (markedTowerFiniteOriginalRootProfileGraphListing vertices frame marks)
    (markedTowerFiniteRootProfileDegreeOriginalLabels vertices frame marks) _ _ (fun data => by
      rw [marked_tower_refined_root_ENTIRE_profile_original_graph_coordinates]
      rfl)

/-- Both actual naming divisions give the ENTIRE original root graph degree
census in each physical profile class, with exact zero remainder. -/
theorem marked_tower_refined_root_ENTIRE_original_profile_degree_both_naming_divmod
    (consume : List Nat → Int) :
    let numerator := (markedTowerPhysicalSlotAllocationFactor vertices frame marks : Int)*
      markedTowerFiniteRootFULLKeyDegreeObservation (2*vertices.elements.length) vertices frame marks consume
    let denominator := ((markedTowerPhysicalProfileNamingFactor vertices frame marks*
      Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Nat) : Int)
    numerator/denominator=
      ((markedTowerFiniteOriginalRootProfileGraphListing vertices frame marks).elements.map
        (fun graph => consume (markedTowerOriginalRootDegreeWord vertices (frame.entry frame.root) marks graph.val.val.val))).sum ∧
      numerator%denominator=0 := by
  have exactDivision := marked_tower_refined_root_ENTIRE_profile_degree_both_naming_divmod
    (2*vertices.elements.length) vertices frame marks consume
  exact ⟨exactDivision.1.trans (marked_tower_refined_root_ENTIRE_original_profile_degree_census vertices frame marks consume),
    exactDivision.2⟩

/-- Every original profile-restricted output fiber, absent degree words
included, has the exact actual ALL-key/indexing multinomial/naming quotient. -/
theorem marked_tower_refined_root_ENTIRE_original_profile_degree_output_fiber
    (wanted : List Nat) :
    let consume := fun word : List Nat => if word=wanted then (1 : Int) else 0
    let numerator := (markedTowerPhysicalSlotAllocationFactor vertices frame marks : Int)*
      markedTowerFiniteRootFULLKeyDegreeObservation (2*vertices.elements.length) vertices frame marks consume
    let denominator := ((markedTowerPhysicalProfileNamingFactor vertices frame marks*
      Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Nat) : Int)
    numerator/denominator=
      (finiteCardinality ⟨subtypeListing (markedTowerFiniteOriginalRootProfileGraphListing vertices frame marks)
        (fun graph => markedTowerOriginalRootDegreeWord vertices (frame.entry frame.root) marks graph.val.val.val=wanted)⟩ : Int) ∧
      numerator%denominator=0 := by
  have counted := marked_tower_refined_root_ENTIRE_original_profile_degree_both_naming_divmod vertices frame marks
    (fun word => if word=wanted then 1 else 0)
  exact ⟨counted.1.trans (finite_listing_indicator_count_integer _ _),counted.2⟩

end OriginalRootProfileDegreeCensus
/-- EVERY original graph occurs once in the distinct realized numeric root
profile partition, with its full degree word and arbitrary signed weight. -/
theorem marked_tower_refined_root_ENTIRE_original_ALL_numeric_profile_degree_partition
    {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (consume : List Nat → Int) :
    ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
      (fun graph => consume (markedTowerOriginalRootDegreeWord vertices header marks graph.val.val))).sum=
      ((markedTowerFiniteRootNumericProfilesListing vertices header marks).elements.map (fun profile =>
        ((markedTowerFiniteOriginalRootNumericProfileGraphListing vertices header marks profile).elements.map
          (fun graph => consume (markedTowerOriginalRootDegreeWord vertices header marks graph.val.val.val))).sum)).sum := by
  let stock := markedTowerFiniteOriginalRootALLNumericProfilesGraphListing vertices header marks
  have partition := weighted_sum_relabel_integer (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks) stock
    (markedTowerFiniteOriginalRootALLNumericProfilesGraphLabels vertices header marks)
    (fun graph => consume (markedTowerOriginalRootDegreeWord vertices header marks graph.val.val))
    (fun data => consume (markedTowerOriginalRootDegreeWord vertices header marks data.snd.val.val.val)) (fun _ => rfl)
  exact partition.trans (weighted_sigma_sum_integer _ _ _)

end ReducibleFlow.Formal


/-! FR573: all numeric original-root degree classes and genuine warm R/recursive-child full-degree numerators. -/

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
universe u

noncomputable def markedTowerOriginalRootHistogramDegreeObservation {C : Type u}
    (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (profile : MarkedTowerNumericPhysicalProfile) (consume : List Nat → Int) : Int :=
  ((subtypeListing (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks)
    (fun graph => markedTowerFiniteOriginalRootNumericProfileHistogram vertices header marks graph=profile)).elements.map
    (fun graph => consume (markedTowerOriginalRootDegreeWord vertices header marks graph.val.val.val))).sum

/-- Actual original numeric-histogram classes have the complete degree
quotient, retaining BOTH naming divisions and zero remainder. -/
theorem marked_tower_refined_root_ENTIRE_numeric_histogram_degree_divmod
    {C : Type u} (vertices : FiniteListing C) (header : C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (root : frame.entry frame.root=header) (consume : List Nat → Int) :
    let numerator := (markedTowerPhysicalSlotAllocationFactor vertices frame marks : Int)*
      markedTowerFiniteRootFULLKeyDegreeObservation (2*vertices.elements.length) vertices frame marks consume
    let denominator := ((markedTowerPhysicalProfileNamingFactor vertices frame marks*
      Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Nat) : Int)
    numerator/denominator=markedTowerOriginalRootHistogramDegreeObservation vertices header marks
      (markedTowerPhysicalProfileHistogram vertices frame marks) consume ∧ numerator%denominator=0 := by
  subst header
  let labels := markedSubtypeLabels
    (LabelIso.identity (MarkedTowerFiniteOriginalJointCoreGraphs C (frame.entry frame.root) marks))
    (fun graph => markedTowerFiniteOriginalRootNumericProfileHistogram vertices (frame.entry frame.root) marks graph=
      markedTowerPhysicalProfileHistogram vertices frame marks)
    (MarkedTowerFiniteOriginalRootProfileMember vertices frame marks)
    (fun graph => marked_tower_ENTIRE_original_root_profile_member_iff_numeric_histogram vertices frame marks graph)
  have classified := weighted_sum_relabel_integer
    (subtypeListing (markedTowerFiniteOriginalJointCoreGraphListing vertices (frame.entry frame.root) marks)
      (fun graph => markedTowerFiniteOriginalRootNumericProfileHistogram vertices (frame.entry frame.root) marks graph=
        markedTowerPhysicalProfileHistogram vertices frame marks))
    (markedTowerFiniteOriginalRootProfileGraphListing vertices frame marks) labels
    (fun graph => consume (markedTowerOriginalRootDegreeWord vertices (frame.entry frame.root) marks graph.val.val.val))
    (fun graph => consume (markedTowerOriginalRootDegreeWord vertices (frame.entry frame.root) marks graph.val.val.val))
    (fun _ => rfl)
  have counted := marked_tower_refined_root_ENTIRE_original_profile_degree_both_naming_divmod vertices frame marks consume
  exact ⟨counted.1.trans classified.symm,counted.2⟩

noncomputable def markedTowerFiniteRootNumericProfileDegreeCensus {C : Type u}
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (profile : MarkedTowerFiniteRootNumericProfiles vertices header marks) (consume : List Nat → Int) : Int :=
  let frame := markedTowerFiniteRootNumericProfileReferenceFrame vertices header marks profile
  ((markedTowerPhysicalSlotAllocationFactor vertices frame marks : Int)*
    markedTowerFiniteRootFULLKeyDegreeObservation fuel vertices frame marks consume)/
    ((markedTowerPhysicalProfileNamingFactor vertices frame marks*
      Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Nat) : Int)

/-- The chosen reference frame evaluates the ACTUAL numeric profile class,
with its original header and complete graph degree word. -/
theorem marked_tower_refined_root_ENTIRE_numeric_profile_original_degree_census
    {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (profile : MarkedTowerFiniteRootNumericProfiles vertices header marks) (consume : List Nat → Int) :
    markedTowerFiniteRootNumericProfileDegreeCensus (2*vertices.elements.length) vertices header marks profile consume=
      markedTowerOriginalRootHistogramDegreeObservation vertices header marks profile.val consume := by
  have counted := (marked_tower_refined_root_ENTIRE_numeric_histogram_degree_divmod vertices header
    (markedTowerFiniteRootNumericProfileReferenceFrame vertices header marks profile) marks
    (marked_tower_finite_root_ENTIRE_numeric_profile_reference_header vertices header marks profile) consume).1
  rw [marked_tower_finite_root_ENTIRE_numeric_profile_reference_frame_histogram] at counted
  exact counted

/-- Every original root graph, at EVERY order and every complete degree
consumer, is evaluated by distinct numeric classes and BOTH naming divisions. -/
theorem marked_tower_refined_root_ENTIRE_ALL_numeric_profiles_original_degree_census
    {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (consume : List Nat → Int) :
    ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
      (fun graph => consume (markedTowerOriginalRootDegreeWord vertices header marks graph.val.val))).sum=
      ((markedTowerFiniteRootNumericProfilesListing vertices header marks).elements.map (fun profile =>
        markedTowerFiniteRootNumericProfileDegreeCensus (2*vertices.elements.length) vertices header marks profile consume)).sum := by
  rw [marked_tower_refined_root_ENTIRE_original_ALL_numeric_profile_degree_partition]
  apply congrArg List.sum
  apply List.map_congr_left
  intro profile _
  exact (marked_tower_refined_root_ENTIRE_numeric_profile_original_degree_census vertices header marks profile consume).symm

/-- Complete degree fibers of the ENTIRE original root graph population,
including absent keys, retain the actual numeric class/naming quotient. -/
theorem marked_tower_refined_root_ENTIRE_ALL_numeric_profiles_original_degree_output_fiber
    {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (wanted : List Nat) :
    ((markedTowerFiniteRootNumericProfilesListing vertices header marks).elements.map (fun profile =>
      markedTowerFiniteRootNumericProfileDegreeCensus (2*vertices.elements.length) vertices header marks profile
        (fun word => if word=wanted then 1 else 0))).sum=
      (finiteCardinality ⟨subtypeListing (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks)
        (fun graph => markedTowerOriginalRootDegreeWord vertices header marks graph.val.val=wanted)⟩ : Int) :=
  (marked_tower_refined_root_ENTIRE_ALL_numeric_profiles_original_degree_census vertices header marks _).symm.trans
    (finite_listing_indicator_count_integer _ _)

/-- At the original root every child target flag is false, and the source's
sorted R target word is a permutation of the actual whole physical slot word. -/
theorem marked_tower_refined_R_ENTIRE_physical_child_input_permutation
    {V : Type u} {h : V} (vertices : FiniteListing V) (marks children : V → Prop)
    (graph : LevelMarkedFlatGraph V h (fun a => marks a ∨ children a) none) :
    ((markedTowerOriginalRefinedROrbitKey vertices marks children graph).1.map (fun target => (target,false))).Perm
      (markedTowerFlatRefinedChildWord vertices graph.val h children none) := by
  let raw := markedTowerFlatRefinedChildWord vertices graph.val h children none
  have flags : ∀ pair∈raw,pair.2=false := by
    intro pair member
    unfold raw markedTowerFlatRefinedChildWord at member
    obtain ⟨a,_,same⟩ := List.mem_map.mp ((List.mergeSort_perm _ _).mem_iff.mp member)
    cases same
    rfl
  have restored : raw.map (fun pair => (pair.1,false))=raw := by
    calc
      _=raw.map id := by
        apply List.map_congr_left
        intro pair member
        exact Prod.ext rfl (flags pair member).symm
      _=_ := List.map_id raw
  have perm := (sorted_mass_list_permutation (raw.map Prod.fst)).map (fun target => (target,false))
  change ((sortedMassList (raw.map Prod.fst)).map (fun target => (target,false))).Perm raw
  simpa only [List.map_map,Function.comp_def,restored] using perm

/-- The literal root R row retains its entire own-free degree word before
sorting the union with the child's settled output. -/
def markedTowerRefinedRootDegreeMerge (own : List Nat) (child : MarkedTowerRefinedSourceSignature) : List Nat :=
  sortedMassList (own++child.2.2)

/-- The complete source R/ordered-child numerator, before its single whole
J! division. Both physical color pools and EVERY output word are retained. -/
noncomputable def markedTowerRefinedRChildrenNumerator
    (childW : MarkedTowerRefinedWDictionaryTable) (m J sigma size proper free : Nat)
    (cache : MarkedTowerRefinedOrbitCache) : FiniteWeightedTable (List Nat) :=
  weightedTableCoalesce (weightedTableBind (markedTowerRefinedROrbitCached m J sigma cache).1
    (fun key => weightedTablePushforward (markedTowerRefinedRootDegreeMerge key.2)
      (markedTowerRefinedChildrenDictionary childW 0 (key.1.map (fun target => (target,false))) size proper free)))

/-- Every original physical R outer graph is evaluated with its ACTUAL own
free degrees and ACTUAL child-slot target word. Only literal color exhaustion
is used to transport the complete child DP through target permutations. -/
theorem marked_tower_refined_R_children_numerator_ENTIRE_physical_consumer
    {V : Type u} {h : V} (vertices : FiniteListing V) {marks children : V → Prop}
    (colors : LevelSlotColorSpec h marks children none)
    (size proper free : Nat) (exhaust : size=free+proper) (childW : MarkedTowerRefinedWDictionaryTable)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (consume : List Nat → Int) :
    weightedTableObservation (markedTowerRefinedRChildrenNumerator childW vertices.elements.length
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) size proper free cache) consume=
      ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) none).elements.map (fun graph =>
        weightedTableObservation
          (markedTowerRefinedChildrenDictionary childW 0
            (markedTowerFlatRefinedChildWord vertices graph.val h children none) size proper free)
          (fun child => consume (sortedMassList
            (((markedTowerFlatRefinedFreeWord vertices graph.val h (fun a => marks a ∨ children a) none).map Prod.fst)++child.2.2))))).sum := by
  rw [markedTowerRefinedRChildrenNumerator,weighted_table_coalesce_observation,weighted_table_bind_observation]
  have physical := (marked_tower_refined_R_orbit_cached_ENTIRE_physical_consumer vertices colors cache valid
    (fun key => weightedTableObservation
      (weightedTablePushforward (markedTowerRefinedRootDegreeMerge key.2)
        (markedTowerRefinedChildrenDictionary childW 0 (key.1.map (fun target => (target,false))) size proper free)) consume)).1
  refine physical.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  rw [weighted_table_pushforward_observation]
  exact marked_tower_refined_children_DP_ENTIRE_input_permutation childW 0
    (marked_tower_refined_R_ENTIRE_physical_child_input_permutation vertices marks children graph) size proper free exhaust _

/-- With genuine computed child W, the complete source R numerator is the
independent physical child graph/source census at EVERY outer graph. -/
theorem marked_tower_refined_R_children_numerator_ENTIRE_original_child_graph_census
    {V : Type u} {h : V} (vertices : FiniteListing V) {marks children : V → Prop}
    (colors : LevelSlotColorSpec h marks children none)
    (size proper free : Nat) (exhaust : size=free+proper)
    (cache : MarkedTowerRefinedRuntimeCache) (valid : MarkedTowerRefinedRuntimeCacheModels cache)
    (consume : List Nat → Int) :
    weightedTableObservation (markedTowerRefinedRChildrenNumerator
      (fun sz mk em depth => (markedTowerRefinedRuntimeW sz mk em depth cache).1)
      vertices.elements.length (selectionSize vertices.elements children) (selectionSize vertices.elements marks)
      size proper free cache.orbits) consume=
      ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) none).elements.map (fun graph =>
        ((markedTowerNumericWChildRowIteration
          (markedTowerFlatRefinedChildWord vertices graph.val h children none).length size proper).map (fun rows =>
          (markedTowerRefinedOrderedGraphChildrenLabelFactor rows free proper : Int)*
            markedTowerRefinedOrderedGraphChildrenSourceObservation 0 rows
              (markedTowerFlatRefinedChildWord vertices graph.val h children none) (markedTowerRefinedChildrenZero 0)
              (fun child => consume (sortedMassList
                (((markedTowerFlatRefinedFreeWord vertices graph.val h (fun a => marks a ∨ children a) none).map Prod.fst)++child.2.2))))).sum)).sum := by
  rw [marked_tower_refined_R_children_numerator_ENTIRE_physical_consumer vertices colors size proper free exhaust
    _ cache.orbits valid.orbits consume]
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  rw [marked_tower_refined_children_DP_ENTIRE_smaller_W_congr _ markedTowerNumericMixedEntryHierarchyGraphW (size+1) 0
    (fun sz _ mk em depth positive observe =>
      (marked_tower_refined_runtime_W_ENTIRE_execution sz mk em depth positive cache valid).1 observe)
    _ size proper free (by omega)]
  exact marked_tower_refined_children_DP_ENTIRE_original_graph_source_census _ _ _ _ _ _

/-- One literal cached R row calls the genuine recursive child runtime and
keeps its entire settled-degree dictionary and every returned cache update. -/
noncomputable def markedTowerRefinedRuntimeRItem (size proper free : Nat) (factor : Int)
    (entry : MarkedTowerRefinedROrbitKey × Int) (cache : MarkedTowerRefinedRuntimeCache) :
    FiniteWeightedTable (List Nat) × MarkedTowerRefinedRuntimeCache :=
  let run := markedTowerRefinedRuntimeChildren markedTowerRefinedRuntimeW 0
    (entry.1.1.map (fun target => (target,false))) size proper free cache
  (weightedTableScale entry.2 (weightedTableScale factor
    (weightedTablePushforward (markedTowerRefinedRootDegreeMerge entry.1.2) run.1)),run.2)

theorem marked_tower_refined_runtime_R_item_ENTIRE_execution
    (size proper free : Nat) (factor : Int) (entry : MarkedTowerRefinedROrbitKey × Int)
    (cache : MarkedTowerRefinedRuntimeCache) (valid : MarkedTowerRefinedRuntimeCacheModels cache)
    (consume : List Nat → Int) :
    weightedTableObservation (markedTowerRefinedRuntimeRItem size proper free factor entry cache).1 consume=
      weightedTableObservation (weightedTableScale entry.2 (weightedTableScale factor
        (weightedTablePushforward (markedTowerRefinedRootDegreeMerge entry.1.2)
          (markedTowerRefinedChildrenDictionary markedTowerNumericMixedEntryHierarchyGraphW 0
            (entry.1.1.map (fun target => (target,false))) size proper free)))) consume ∧
    MarkedTowerRefinedRuntimeCacheModels (markedTowerRefinedRuntimeRItem size proper free factor entry cache).2 := by
  have run := marked_tower_refined_runtime_children_ENTIRE_execution markedTowerRefinedRuntimeW (size+1)
    (marked_tower_refined_runtime_W_ENTIRE_callback_models _) 0
    (entry.1.1.map (fun target => (target,false))) size proper free (by omega) cache valid
  exact ⟨by
    unfold markedTowerRefinedRuntimeRItem
    simp only [weighted_table_scale_observation,weighted_table_pushforward_observation,run.1],run.2⟩

/-- Warm R is queried before the parent label-factor skip. The complete
source numerator is stored/coalesced only after visiting every R row and its
actual memoized children call. Whole J! division is still a caller operation. -/
noncomputable def markedTowerRefinedRuntimeRChildrenNumerator
    (m J sigma size proper free : Nat) (factor : Nat) (cache : MarkedTowerRefinedRuntimeCache) :
    FiniteWeightedTable (List Nat) × MarkedTowerRefinedRuntimeCache :=
  let called := markedTowerRefinedROrbitCached m J sigma cache.orbits
  let current := {cache with orbits := called.2}
  if factor=0 then ([],current) else
    let run := markedTowerLevelStateFlatMap (markedTowerRefinedRuntimeRItem size proper free (factor : Int)) called.1 current
    (weightedTableCoalesce run.1,run.2)

/-- Genuine R/orbit and recursive W/child-options/lift/children memo execution
preserves every complete root degree output and every updated namespace. -/
theorem marked_tower_refined_runtime_R_children_numerator_ENTIRE_execution
    (m J sigma size proper free factor : Nat) (cache : MarkedTowerRefinedRuntimeCache)
    (valid : MarkedTowerRefinedRuntimeCacheModels cache) :
    (∀ consume,weightedTableObservation
      (markedTowerRefinedRuntimeRChildrenNumerator m J sigma size proper free factor cache).1 consume=
      (factor : Int)*weightedTableObservation
        (markedTowerRefinedRChildrenNumerator markedTowerNumericMixedEntryHierarchyGraphW
          m J sigma size proper free cache.orbits) consume) ∧
    MarkedTowerRefinedRuntimeCacheModels
      (markedTowerRefinedRuntimeRChildrenNumerator m J sigma size proper free factor cache).2 := by
  let called := markedTowerRefinedROrbitCached m J sigma cache.orbits
  let current : MarkedTowerRefinedRuntimeCache := {cache with orbits := called.2}
  have queried := marked_tower_refined_R_orbit_cached_ENTIRE_dictionary m J sigma cache.orbits valid.orbits
  have models : MarkedTowerRefinedRuntimeCacheModels current :=
    ⟨queried.2,valid.lift,valid.w,valid.options,valid.children⟩
  by_cases zero : factor=0
  · simp only [markedTowerRefinedRuntimeRChildrenNumerator,zero,ite_true,Int.natCast_zero,Int.zero_mul]
    exact ⟨fun _ => by trivial,models⟩
  · let visit := markedTowerRefinedRuntimeRItem size proper free (factor : Int)
    have loop : ∀ consume,weightedTableObservation
        (markedTowerLevelStateFlatMap visit called.1 current).1 consume=
        (factor : Int)*weightedTableObservation (markedTowerRefinedRChildrenNumerator
          markedTowerNumericMixedEntryHierarchyGraphW m J sigma size proper free cache.orbits) consume ∧
        MarkedTowerRefinedRuntimeCacheModels (markedTowerLevelStateFlatMap visit called.1 current).2 := by
      intro consume
      have run := marked_tower_refined_state_flatMap_ENTIRE_observation MarkedTowerRefinedRuntimeCacheModels visit
        (fun entry => weightedTableScale entry.2 (weightedTableScale (factor : Int)
          (weightedTablePushforward (markedTowerRefinedRootDegreeMerge entry.1.2)
            (markedTowerRefinedChildrenDictionary markedTowerNumericMixedEntryHierarchyGraphW 0
              (entry.1.1.map (fun target => (target,false))) size proper free))))
        consume called.1 (fun entry _ state stateValid =>
          marked_tower_refined_runtime_R_item_ENTIRE_execution size proper free (factor : Int) entry state stateValid consume)
        current models
      refine ⟨run.1.trans ?_,run.2⟩
      change weightedTableObservation (weightedTableBind called.1
        (fun key => weightedTableScale (factor : Int)
          (weightedTablePushforward (markedTowerRefinedRootDegreeMerge key.2)
            (markedTowerRefinedChildrenDictionary markedTowerNumericMixedEntryHierarchyGraphW 0
              (key.1.map (fun target => (target,false))) size proper free)))) consume=_
      rw [weighted_table_bind_observation,markedTowerRefinedRChildrenNumerator,
        weighted_table_coalesce_observation,weighted_table_bind_observation]
      simp only [weighted_table_scale_observation]
      unfold weightedTableObservation
      rw [←sum_map_mul_left_integer]
      apply congrArg List.sum
      apply List.map_congr_left
      intro entry _
      dsimp only
      ac_rfl
    simp only [markedTowerRefinedRuntimeRChildrenNumerator,ite_eq_right zero]
    exact ⟨fun consume => (weighted_table_coalesce_observation _ consume).trans (loop consume).1,
      (loop (fun _ => 0)).2⟩

/-- The actual warm R/recursive child numerator has the physical outer-graph
consumer, with ACTUAL own free degrees and ACTUAL unsorted child slots. -/
theorem marked_tower_refined_runtime_R_children_numerator_ENTIRE_physical_consumer
    {V : Type u} {h : V} (vertices : FiniteListing V) {marks children : V → Prop}
    (colors : LevelSlotColorSpec h marks children none)
    (size proper free factor : Nat) (exhaust : size=free+proper)
    (cache : MarkedTowerRefinedRuntimeCache) (valid : MarkedTowerRefinedRuntimeCacheModels cache)
    (consume : List Nat → Int) :
    weightedTableObservation (markedTowerRefinedRuntimeRChildrenNumerator vertices.elements.length
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) size proper free factor cache).1 consume=
      (factor : Int)*
      ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) none).elements.map (fun graph =>
        weightedTableObservation
          (markedTowerRefinedChildrenDictionary markedTowerNumericMixedEntryHierarchyGraphW 0
            (markedTowerFlatRefinedChildWord vertices graph.val h children none) size proper free)
          (fun child => consume (sortedMassList
            (((markedTowerFlatRefinedFreeWord vertices graph.val h (fun a => marks a ∨ children a) none).map Prod.fst)++child.2.2))))).sum := by
  rw [(marked_tower_refined_runtime_R_children_numerator_ENTIRE_execution _ _ _ _ _ _ _ cache valid).1,
    marked_tower_refined_R_children_numerator_ENTIRE_physical_consumer vertices colors size proper free exhaust
      _ cache.orbits valid.orbits consume]

/-- Every visited warm R row derives its J-slot target-word length from the
actual original graph population, including the empty-word flat boundary. -/
theorem marked_tower_refined_R_orbit_cached_ENTIRE_physical_child_arity
    {V : Type u} {h : V} (vertices : FiniteListing V) {marks children : V → Prop}
    (colors : LevelSlotColorSpec h marks children none)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (entry : MarkedTowerRefinedROrbitKey × Int)
    (member : entry∈(markedTowerRefinedROrbitCached vertices.elements.length
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache).1) :
    entry.1.1.length=selectionSize vertices.elements children := by
  have counted := (marked_tower_refined_R_orbit_cached_ENTIRE_original_rows vertices colors cache valid entry.1 entry.2).mp member
  have positive := counted.2
  rw [counted.1] at positive
  have nonempty : ∃ graph : LevelMarkedFlatGraph V h (fun a => marks a ∨ children a) none,
      markedTowerOriginalRefinedROrbitKey vertices marks children graph=entry.1 := by
    by_cases existsGraph : ∃ graph : LevelMarkedFlatGraph V h (fun a => marks a ∨ children a) none,
        markedTowerOriginalRefinedROrbitKey vertices marks children graph=entry.1
    · exact existsGraph
    · have empty : (subtypeListing (levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) none)
          (fun graph => markedTowerOriginalRefinedROrbitKey vertices marks children graph=entry.1)).elements=[] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro graph _
        exact False.elim (existsGraph ⟨graph.val,graph.property⟩)
      rw [cardinality_from_listing _ (subtypeListing
        (levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) none)
        (fun graph => markedTowerOriginalRefinedROrbitKey vertices marks children graph=entry.1)),empty] at positive
      contradiction
  obtain ⟨graph,same⟩ := nonempty
  rw [←same]
  change (sortedMassList ((markedTowerFlatRefinedChildWord vertices graph.val h children none).map Prod.fst)).length=_
  rw [(sorted_mass_list_permutation _).length_eq,List.length_map]
  unfold markedTowerFlatRefinedChildWord
  rw [(List.mergeSort_perm _ _).length_eq,List.length_map]
  unfold selectionSize
  apply congrArg List.length
  apply List.filter_congr
  intro a _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨fun hit => hit.1,fun hit => ⟨hit,colors.childNonroot a hit⟩⟩

/-- The actual cached R/recursive W numerator has the ENTIRE independent
physical outer/child graph/source census, retaining both physical color choices,
all source coverage and all complete degree outputs. No W oracle is supplied. -/
theorem marked_tower_refined_runtime_R_children_numerator_ENTIRE_original_graph_source_census
    {V : Type u} {h : V} (vertices : FiniteListing V) {marks children : V → Prop}
    (colors : LevelSlotColorSpec h marks children none)
    (size proper free factor : Nat) (exhaust : size=free+proper)
    (cache : MarkedTowerRefinedRuntimeCache) (valid : MarkedTowerRefinedRuntimeCacheModels cache)
    (consume : List Nat → Int) :
    weightedTableObservation (markedTowerRefinedRuntimeRChildrenNumerator vertices.elements.length
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) size proper free factor cache).1 consume=
      (factor : Int)*
      ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) none).elements.map (fun graph =>
        ((markedTowerNumericWChildRowIteration
          (markedTowerFlatRefinedChildWord vertices graph.val h children none).length size proper).map (fun rows =>
          (markedTowerRefinedOrderedGraphChildrenLabelFactor rows free proper : Int)*
            markedTowerRefinedOrderedGraphChildrenSourceObservation 0 rows
              (markedTowerFlatRefinedChildWord vertices graph.val h children none) (markedTowerRefinedChildrenZero 0)
              (fun child => consume (sortedMassList
                (((markedTowerFlatRefinedFreeWord vertices graph.val h (fun a => marks a ∨ children a) none).map Prod.fst)++child.2.2))))).sum)).sum ∧
    MarkedTowerRefinedRuntimeCacheModels (markedTowerRefinedRuntimeRChildrenNumerator vertices.elements.length
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) size proper free factor cache).2 := by
  refine ⟨?_,(marked_tower_refined_runtime_R_children_numerator_ENTIRE_execution _ _ _ _ _ _ _ cache valid).2⟩
  rw [marked_tower_refined_runtime_R_children_numerator_ENTIRE_physical_consumer vertices colors size proper free factor exhaust cache valid consume]
  apply congrArg (fun total : Int => (factor : Int)*total)
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  exact marked_tower_refined_children_DP_ENTIRE_original_graph_source_census _ _ _ _ _ _

end ReducibleFlow.Formal


/-! FR574: exact hierarchy-inflatable root census; ordinary-degree scope correction and whole child-W contraction. -/

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
universe u w

/-- The exact root PROGRAM key: degrees of singleton-clean hierarchy
positions. Unmarked entries of fat marked cells are excluded. -/
noncomputable def markedTowerOriginalRootInflatableDegreeWord {C : Type u}
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (graph : C → C → Prop) : List Nat :=
  sortedMassList ((subtypeListing vertices (MarkedTowerHierarchyFreePosition graph header marks)).elements.map
    (fun a => levelActualNonReturnDegree vertices graph none a.val))

theorem marked_tower_refined_root_ENTIRE_selected_zero_depth_signature
    {C : Type u} (vertices : FiniteListing C) (selected : C → Prop) (degree : C → Nat)
    (route : C → Option (Fin 0)) :
    markedTowerRefinedPhysicalParentSignature vertices (fun a => ¬selected a) route degree=
      ([],[],sortedMassList ((subtypeListing vertices selected).elements.map (fun a => degree a.val))) := by
  rw [marked_tower_refined_root_ENTIRE_zero_depth_signature]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · apply sorted_mass_permutation_equal
      exact marked_tower_refined_physical_ENTIRE_selected_degree_transport vertices vertices (LabelIso.identity C)
        (fun a => ¬¬selected a) selected
        (fun _ => ⟨fun yes no => no yes,fun yes => Classical.byContradiction yes⟩) degree degree (fun _ => rfl)

section RootPhysicalDegreeSignature
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (header : C) (marks : C → Prop) (root : frame.entry frame.root=header)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks none)
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
variable (bodies : MarkedTowerFiniteRootChildrenSpec fuel vertices frame marks children)

/-- Direct full-degree key of the graph assembled from independent root
covered-source cells and independently accepted returned children. -/
noncomputable def markedTowerFiniteRootSourcesInflatableDegreeWord
    (sources : ∀ q,MarkedTowerFiniteReturnedCellSources fuel vertices frame marks none outer children q) : List Nat :=
  let parent := (markedTowerFiniteReturnedLiftContentsLabels fuel vertices frame marks none header root).backward
    ⟨outer,⟨children,bodies⟩,sources⟩
  markedTowerOriginalRootInflatableDegreeWord vertices header marks
    (markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks none
      (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks none parent.val)))

theorem marked_tower_finite_root_ENTIRE_whole_source_inflatable_degree_signature
    (data : MarkedTowerFiniteWholeSourceParentTags fuel vertices frame marks none outer children 0) :
    markedTowerFiniteHierarchyWholeSourceParentSignature fuel vertices frame header marks none root outer children bodies 0 data=
      ([],[],markedTowerFiniteRootSourcesInflatableDegreeWord fuel vertices frame header marks root outer children bodies data.fst) := by
  let labels : LabelIso {a : C // (none : Option C)≠some a} C := {
    forward := Subtype.val
    backward := fun a => ⟨a,by intro same; cases same⟩
    left_inverse := fun _ => rfl
    right_inverse := fun _ => rfl }
  let parent := (markedTowerFiniteReturnedLiftContentsLabels fuel vertices frame marks none header root).backward
    ⟨outer,⟨children,bodies⟩,data.fst⟩
  let graph := markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks none
    (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks none parent.val))
  let route : C → Option (Fin 0) := data.snd.val
  have transport := marked_tower_refined_physical_parent_ENTIRE_transport 0
    (subtypeListing vertices (fun a => (none : Option C)≠some a)) vertices labels
    (fun a => ¬MarkedTowerHierarchyFreePosition graph header marks a.val)
    (fun a => ¬MarkedTowerHierarchyFreePosition graph header marks a)
    (fun a => route a.val) route
    (fun a => levelActualNonReturnDegree vertices graph none a.val)
    (fun a => levelActualNonReturnDegree vertices graph none a)
    (fun _ => Iff.rfl) (fun _ => rfl) (fun _ => rfl)
  exact transport.trans (marked_tower_refined_root_ENTIRE_selected_zero_depth_signature vertices _ _ route)

/-- The complete physical root parent dictionary counts each full original
inflatable-degree key, using BOTH source/tag maps. No scalar projection is used. -/
theorem marked_tower_finite_root_ENTIRE_whole_source_inflatable_degree_census
    (consume : List Nat → Int) :
    weightedTableObservation
      (markedTowerFiniteHierarchyWholeParentDictionary fuel vertices frame header marks none outer children 0)
      (fun signature => consume signature.2.2)=
      ((markedTowerFiniteReturnedCoveredCellProductListing fuel vertices frame marks none outer children).elements.map
        (fun sources => consume
          (markedTowerFiniteRootSourcesInflatableDegreeWord fuel vertices frame header marks root outer children bodies sources))).sum := by
  rw [marked_tower_finite_hierarchy_ENTIRE_whole_source_parent_census
    fuel vertices frame header marks none root outer children bodies 0]
  let labels := markedTowerFiniteRootWholeSourceZeroTagLabels fuel vertices frame marks outer children
  exact weighted_sum_relabel_integer
    (markedTowerFiniteRefinedWholeSourceParentTagsListing fuel vertices frame marks none outer children 0)
    (markedTowerFiniteReturnedCoveredCellProductListing fuel vertices frame marks none outer children)
    labels.symm _ _ (fun data => by
      rw [marked_tower_finite_root_ENTIRE_whole_source_inflatable_degree_signature fuel vertices frame header marks root outer children bodies data]
      dsimp only [labels,LabelIso.symm,markedTowerFiniteRootWholeSourceZeroTagLabels])

end RootPhysicalDegreeSignature

section RootVaryingChildrenDegree
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (header : C) (marks : C → Prop) (root : frame.entry frame.root=header)

noncomputable def markedTowerFiniteRootInflatableDegreeDictionary : FiniteWeightedTable (List Nat) :=
  weightedTableCoalesce
    ((levelMarkedFlatGraphListing frame.vertices frame.root
      (fun q => markedTowerPhysicalSingletonSlots frame marks q ∨ markedTowerPhysicalChildSlots frame q) none).elements.flatMap
      (fun outer => (markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks).elements.flatMap
        (fun children => weightedTablePushforward (fun signature : MarkedTowerRefinedSourceSignature => signature.2.2)
          (markedTowerFiniteHierarchyWholeParentDictionary fuel vertices frame header marks none outer children.val 0))))

noncomputable def markedTowerFiniteRootNodeInflatableDegreeWord
    (node : {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks none //
      MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices frame header marks none node}) : List Nat :=
  markedTowerOriginalRootInflatableDegreeWord vertices header marks
    (markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks none
      (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks none node.val)))

include root in
/-- The degree dictionary varies over every actual root outer graph and every
independent accepted child family, retaining every full native parent graph. -/
theorem marked_tower_finite_root_ENTIRE_varying_children_inflatable_degree_census
    (consume : List Nat → Int) :
    weightedTableObservation (markedTowerFiniteRootInflatableDegreeDictionary fuel vertices frame header marks) consume=
      ((markedTowerFiniteNativeCompatibleRecursiveNodeListing fuel vertices frame header marks none).elements.map
        (fun node => consume (markedTowerFiniteRootNodeInflatableDegreeWord fuel vertices frame header marks node))).sum := by
  let sources := markedTowerFiniteRootDegreeLiftContentsListing fuel vertices frame marks
  let weight := fun data : MarkedTowerFiniteReturnedLiftContents fuel vertices frame marks none =>
    consume (markedTowerFiniteRootSourcesInflatableDegreeWord fuel vertices frame header marks root
      data.fst data.snd.fst.val data.snd.fst.property data.snd.snd)
  have sourceCensus : weightedTableObservation
      (markedTowerFiniteRootInflatableDegreeDictionary fuel vertices frame header marks) consume=
      (sources.elements.map weight).sum := by
    have flatten {I : Type u} (indices : List I) (table : I → FiniteWeightedTable (List Nat)) (observe : List Nat → Int) :
        weightedTableObservation (indices.flatMap table) observe=
          (indices.map (fun i => weightedTableObservation (table i) observe)).sum :=
      flat_map_weight_sum_integer indices table (fun entry => entry.2*observe entry.1)
    unfold markedTowerFiniteRootInflatableDegreeDictionary
    rw [weighted_table_coalesce_observation,flatten]
    dsimp only [sources,markedTowerFiniteRootDegreeLiftContentsListing]
    rw [weighted_sigma_sum_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro outer _
    rw [flatten,weighted_sigma_sum_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro children _
    rw [weighted_table_pushforward_observation,
      marked_tower_finite_root_ENTIRE_whole_source_inflatable_degree_census fuel vertices frame header marks root outer children.val children.property]
  refine sourceCensus.trans ?_
  let labels := markedTowerFiniteReturnedLiftContentsLabels fuel vertices frame marks none header root
  exact (weighted_sum_relabel_integer
    (markedTowerFiniteNativeCompatibleRecursiveNodeListing fuel vertices frame header marks none)
    sources labels (fun node => consume (markedTowerFiniteRootNodeInflatableDegreeWord fuel vertices frame header marks node)) weight
    (fun node => by
      apply congrArg consume
      change markedTowerFiniteRootNodeInflatableDegreeWord fuel vertices frame header marks node=
        markedTowerOriginalRootInflatableDegreeWord vertices header marks
          (markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks none
            (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks none
              (labels.backward (labels.forward node)).val)))
      rw [labels.left_inverse]
      rfl)).symm

end RootVaryingChildrenDegree

/-- Whole root source dictionary over all independent actual physical shapes.
Every original graph has exactly one recovered shape/whole code under the
protected inverse maps; no grammar or profile predicate supplies coverage. -/
noncomputable def markedTowerOriginalRootALLShapeInflatableDegreeDictionary
    {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) :
    FiniteWeightedTable (List Nat) :=
  weightedTableCoalesce ((markedTowerFiniteNativeShapeListing vertices header marks none).elements.flatMap
    (fun shape => markedTowerFiniteRootInflatableDegreeDictionary (2*vertices.elements.length) vertices
      (markedTowerFiniteEntryShapeFrame vertices shape.val) header marks))

/-- The ENTIRE original root graph domain has the full independently
assembled source degree dictionary, for every signed consumer and every order. -/
theorem marked_tower_original_root_ENTIRE_ALL_shape_full_inflatable_degree_census
    {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (consume : List Nat → Int) :
    weightedTableObservation (markedTowerOriginalRootALLShapeInflatableDegreeDictionary vertices header marks) consume=
      ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
        (fun graph => consume (markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val))).sum := by
  let shapes := markedTowerFiniteNativeShapeListing vertices header marks none
  let nodes := sigmaListing shapes (fun shape => markedTowerFiniteNativeCompatibleRecursiveNodeListing
    (2*vertices.elements.length) vertices (markedTowerFiniteEntryShapeFrame vertices shape.val) header marks none)
  let labels := markedTowerFiniteRootDegreeALLShapeOriginalGraphLabels vertices header marks
  have partition : weightedTableObservation (markedTowerOriginalRootALLShapeInflatableDegreeDictionary vertices header marks) consume=
      (nodes.elements.map (fun data => consume (markedTowerFiniteRootNodeInflatableDegreeWord (2*vertices.elements.length) vertices
        (markedTowerFiniteEntryShapeFrame vertices data.fst.val) header marks data.snd))).sum := by
    unfold markedTowerOriginalRootALLShapeInflatableDegreeDictionary
    rw [weighted_table_coalesce_observation]
    have flattened := flat_map_weight_sum_integer shapes.elements
      (fun shape => markedTowerFiniteRootInflatableDegreeDictionary (2*vertices.elements.length) vertices
        (markedTowerFiniteEntryShapeFrame vertices shape.val) header marks)
      (fun entry => entry.2*consume entry.1)
    change weightedTableObservation (shapes.elements.flatMap _) consume=_
    rw [show weightedTableObservation (shapes.elements.flatMap
        (fun shape => markedTowerFiniteRootInflatableDegreeDictionary (2*vertices.elements.length) vertices
          (markedTowerFiniteEntryShapeFrame vertices shape.val) header marks)) consume=_ from flattened]
    dsimp only [nodes]
    rw [weighted_sigma_sum_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro shape _
    exact marked_tower_finite_root_ENTIRE_varying_children_inflatable_degree_census (2*vertices.elements.length) vertices
      (markedTowerFiniteEntryShapeFrame vertices shape.val) header marks shape.property.1 consume
  refine partition.trans ?_
  exact weighted_sum_relabel_integer nodes (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks) labels _ _
    (fun data => by
      rw [marked_tower_finite_root_ENTIRE_ALL_shape_degree_graph_coordinates]
      rfl)

/-- Every complete original root degree-multiset fiber, absent keys included,
is counted by the whole independent physical source construction. -/
theorem marked_tower_original_root_ENTIRE_ALL_shape_full_inflatable_degree_output_fiber
    {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (wanted : List Nat) :
    weightedTableLookup (markedTowerOriginalRootALLShapeInflatableDegreeDictionary vertices header marks) wanted=
      (finiteCardinality ⟨subtypeListing (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks)
        (fun graph => markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val=wanted)⟩ : Int) :=
  (marked_tower_original_root_ENTIRE_ALL_shape_full_inflatable_degree_census vertices header marks
    (fun word => if word=wanted then 1 else 0)).trans (finite_listing_indicator_count_integer _ _)

/-- A fat root child excludes the physical root singleton. Its returned W
population therefore has the actual universal root fuel, without a size premise. -/
theorem marked_tower_root_ENTIRE_actual_child_W_fuel_bound
    {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q}) :
    2*(optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))).elements.length≤2*vertices.elements.length := by
  let cell := subtypeListing vertices (fun a => frame.owner a=q.val)
  have nonroot : q.val≠frame.root := by
    intro same
    obtain ⟨a,b,ha,hb,different⟩ := q.property
    exact different ((frame.singletonRoot a (ha.trans same)).trans (frame.singletonRoot b (hb.trans same)).symm)
  have absent : frame.entry frame.root∉cell.elements.map Subtype.val := by
    intro member
    obtain ⟨a,_,same⟩ := List.mem_map.mp member
    exact nonroot (a.property.symm.trans ((congrArg frame.owner same).trans (frame.entryIn frame.root)))
  have unique : (cell.elements.map Subtype.val).Nodup :=
    nodup_map_on cell.nodup (fun _ _ _ _ same => Subtype.ext same)
  have bound := (List.nodup_cons.mpr ⟨absent,unique⟩).length_le_of_subset
    (fun a _ => vertices.complete a)
  simp only [List.length_cons,List.length_map] at bound
  have optionSize := (listing_length_independent (optionListing cell) (optionVertexListing cell)).trans
    (option_vertex_listing_length cell)
  change (optionListing cell).elements.length=1+cell.elements.length at optionSize
  change 2*(optionListing cell).elements.length≤2*vertices.elements.length
  omega

/-- Root source dictionary using independent WHOLE original child W stocks,
with the actual hierarchy selecting the inflatable positions at every child. -/
noncomputable def markedTowerOriginalRootIndependentInflatableDegreeDictionary
    {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (header : C) (marks : C → Prop) : FiniteWeightedTable (List Nat) :=
  weightedTableCoalesce
    ((levelMarkedFlatGraphListing frame.vertices frame.root
      (fun q => markedTowerPhysicalSingletonSlots frame marks q ∨ markedTowerPhysicalChildSlots frame q) none).elements.flatMap
      (fun outer => weightedTablePushforward (fun signature : MarkedTowerRefinedSourceSignature => signature.2.2)
        (markedTowerOriginalHierarchyIndependentParentDictionary vertices frame header marks none 0 outer)))

/-- The actual root fuel is sufficient for EVERY returned child. Independent
whole W substitution retains the complete selected root dictionary. -/
theorem marked_tower_root_ENTIRE_independent_W_inflatable_degree_contraction
    {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (header : C) (marks : C → Prop) (consume : List Nat → Int) :
    weightedTableObservation (markedTowerOriginalRootIndependentInflatableDegreeDictionary vertices frame header marks) consume=
      weightedTableObservation (markedTowerFiniteRootInflatableDegreeDictionary (2*vertices.elements.length)
        vertices frame header marks) consume := by
  have flatten {I : Type u} (indices : List I) (table : I → FiniteWeightedTable (List Nat)) :
      weightedTableObservation (indices.flatMap table) consume=
        (indices.map (fun i => weightedTableObservation (table i) consume)).sum :=
    flat_map_weight_sum_integer indices table (fun entry => entry.2*consume entry.1)
  unfold markedTowerOriginalRootIndependentInflatableDegreeDictionary markedTowerFiniteRootInflatableDegreeDictionary
  rw [weighted_table_coalesce_observation,weighted_table_coalesce_observation,flatten,flatten]
  apply congrArg List.sum
  apply List.map_congr_left
  intro outer _
  rw [weighted_table_pushforward_observation,
    marked_tower_hierarchy_ENTIRE_independent_parent_W_actual_population vertices frame header marks none 0
      (2*vertices.elements.length) (marked_tower_root_ENTIRE_actual_child_W_fuel_bound vertices frame) outer,flatten]
  apply congrArg List.sum
  apply List.map_congr_left
  intro children _
  exact (weighted_table_pushforward_observation _ _ consume).symm

noncomputable def markedTowerOriginalRootALLShapeIndependentInflatableDegreeDictionary
    {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) : FiniteWeightedTable (List Nat) :=
  weightedTableCoalesce ((markedTowerFiniteNativeShapeListing vertices header marks none).elements.flatMap
    (fun shape => markedTowerOriginalRootIndependentInflatableDegreeDictionary vertices
      (markedTowerFiniteEntryShapeFrame vertices shape.val) header marks))

/-- The ENTIRE original root graph population is counted by independent
whole returned-child W dictionaries with the EXACT hierarchy-inflatable degree
key. No arbitrary ordinary inflatable vertex is inserted into the PROGRAM statistic. -/
theorem marked_tower_original_root_ENTIRE_independent_W_inflatable_degree_census
    {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (consume : List Nat → Int) :
    weightedTableObservation (markedTowerOriginalRootALLShapeIndependentInflatableDegreeDictionary vertices header marks) consume=
      ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
        (fun graph => consume (markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val))).sum := by
  rw [←marked_tower_original_root_ENTIRE_ALL_shape_full_inflatable_degree_census vertices header marks consume]
  unfold markedTowerOriginalRootALLShapeIndependentInflatableDegreeDictionary markedTowerOriginalRootALLShapeInflatableDegreeDictionary
  rw [weighted_table_coalesce_observation,weighted_table_coalesce_observation]
  have flatten {I : Type u} (indices : List I) (table : I → FiniteWeightedTable (List Nat)) :
      weightedTableObservation (indices.flatMap table) consume=
        (indices.map (fun i => weightedTableObservation (table i) consume)).sum :=
    flat_map_weight_sum_integer indices table (fun entry => entry.2*consume entry.1)
  rw [flatten,flatten]
  apply congrArg List.sum
  apply List.map_congr_left
  intro shape _
  exact marked_tower_root_ENTIRE_independent_W_inflatable_degree_contraction vertices _ header marks consume

/-- Every exact PROGRAM-statistic fiber, including absent words, has the
whole original root graph cardinality under independent child-W evaluation. -/
theorem marked_tower_original_root_ENTIRE_independent_W_inflatable_degree_output_fiber
    {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (wanted : List Nat) :
    weightedTableLookup (markedTowerOriginalRootALLShapeIndependentInflatableDegreeDictionary vertices header marks) wanted=
      (finiteCardinality ⟨subtypeListing (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks)
        (fun graph => markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val=wanted)⟩ : Int) :=
  (marked_tower_original_root_ENTIRE_independent_W_inflatable_degree_census vertices header marks _).trans
    (finite_listing_indicator_count_integer _ _)

/-- The exact inflatable word survives genuine physical graph/header/mark
transport; membership is the actual whole-graph hierarchy predicate. -/
theorem marked_tower_original_root_ENTIRE_inflatable_degree_word_graph_iso
    {C : Type u} {D : Type w} {graph : C → C → Prop} {other : D → D → Prop}
    (vertices : FiniteListing C) (target : FiniteListing D) (iso : GraphIso graph other)
    (header : C) (otherHeader : D) (marks : C → Prop) (otherMarks : D → Prop)
    (headerPin : iso.forward header=otherHeader)
    (marked : ∀ a,otherMarks (iso.forward a) ↔ marks a) :
    markedTowerOriginalRootInflatableDegreeWord vertices header marks graph=
      markedTowerOriginalRootInflatableDegreeWord target otherHeader otherMarks other := by
  let labels : LabelIso C D := ⟨iso.forward,iso.backward,iso.left_inverse,iso.right_inverse⟩
  unfold markedTowerOriginalRootInflatableDegreeWord
  apply sorted_mass_permutation_equal
  apply marked_tower_refined_physical_ENTIRE_selected_degree_transport vertices target labels
  · intro a
    exact (marked_tower_hierarchy_free_ENTIRE_relabel_iff vertices target iso header otherHeader headerPin
      marks otherMarks (fun a => (marked a).symm) a).symm
  · intro a
    exact level_actual_nonreturn_degree_iso vertices target iso none a

end ReducibleFlow.Formal


/-! FR575: hierarchy-inflatable root profile census with BOTH naming divisions and ALL distinct numeric classes. -/


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
universe u

/-! Exact root PROGRAM statistic throughout: only singleton-clean hierarchy positions.
The independent graph/allocation/profile/naming maps are reused unchanged. -/

noncomputable def markedTowerFiniteRootPhysicalInflatableDegreeWord {C : Type u}
    (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
    {header : C}
    (data : {contents : MarkedTowerFiniteNativePhysicalContents fuel vertices frame marks none //
      MarkedTowerFiniteNativePhysicalContentsAccepted fuel vertices frame header marks none contents}) : List Nat :=
  markedTowerOriginalRootInflatableDegreeWord vertices header marks
    (markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks none data.val))

/-- Every complete accepted physical parent, before output grouping, carries
its actual degree word through the graph/source inverse pair. -/
theorem marked_tower_refined_root_ENTIRE_physical_inflatable_degree_census
    {C : Type u} (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
    (consume : List Nat → Int) :
    weightedTableObservation (markedTowerFiniteRootInflatableDegreeDictionary fuel vertices frame (frame.entry frame.root) marks) consume=
      ((markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel vertices frame (frame.entry frame.root) marks none).elements.map
        (fun data => consume (markedTowerFiniteRootPhysicalInflatableDegreeWord fuel vertices frame marks data))).sum := by
  rw [marked_tower_finite_root_ENTIRE_varying_children_inflatable_degree_census fuel vertices frame (frame.entry frame.root) marks rfl]
  let labels := markedTowerFiniteAcceptedNativeRecursiveNodeLabels fuel vertices frame (frame.entry frame.root) marks none
  exact weighted_sum_relabel_integer
    (markedTowerFiniteNativeCompatibleRecursiveNodeListing fuel vertices frame (frame.entry frame.root) marks none)
    (markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel vertices frame (frame.entry frame.root) marks none)
    labels.symm _ _ (fun _ => rfl)

section RootPhysicalFrameDegreeTransport
variable {C D : Type u} (fuel : Nat) (vertices : FiniteListing C) (target : FiniteListing D)
variable (first : MarkedTowerPhysicalLevelFrame C) (second : MarkedTowerPhysicalLevelFrame D)
variable (labels : LabelIso C D) (coords : MarkedTowerPhysicalFrameCoordinates labels first second)
variable (marks : C → Prop) (otherMarks : D → Prop)
variable (marked : ∀ a,marks a ↔ otherMarks (labels.forward a))

/-- Both accepted physical parent maps retain EVERY hierarchy-inflatable final degree under
actual graph/header/mark transport, including all nested source choices. -/
theorem marked_tower_refined_root_ENTIRE_frame_forward_inflatable_degree_word
    (data : {contents : MarkedTowerFiniteNativePhysicalContents fuel vertices first marks none //
      MarkedTowerFiniteNativePhysicalContentsAccepted fuel vertices first (first.entry first.root) marks none contents}) :
    markedTowerFiniteRootPhysicalInflatableDegreeWord fuel vertices first marks data=
      markedTowerFiniteRootPhysicalInflatableDegreeWord fuel target second otherMarks
        ((markedTowerFrameFiniteAcceptedContentsLabels fuel vertices target first second labels coords marks otherMarks marked none
          (first.entry first.root)).forward data) := by
  let iso : GraphIso
      (markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices first marks none data.val))
      (markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel target second otherMarks none
        ((markedTowerFrameFiniteAcceptedContentsLabels fuel vertices target first second labels coords marks otherMarks marked none
          (first.entry first.root)).forward data).val)) :=
    ⟨labels.forward,labels.backward,labels.left_inverse,labels.right_inverse,
      marked_tower_frame_finite_ENTIRE_accepted_contents_graph fuel vertices target first second labels coords
        marks otherMarks marked none (first.entry first.root) data⟩
  apply marked_tower_original_root_ENTIRE_inflatable_degree_word_graph_iso vertices target iso
  · rfl
  · exact fun a => (marked a).symm

include labels coords marked in
/-- Complete source dictionaries are invariant under the actual physical
allocation/reindexing maps, for arbitrary signed full inflatable-degree consumers. -/
theorem marked_tower_refined_root_ENTIRE_frame_inflatable_degree_census
    (consume : List Nat → Int) :
    weightedTableObservation (markedTowerFiniteRootInflatableDegreeDictionary fuel vertices first (first.entry first.root) marks) consume=
      weightedTableObservation (markedTowerFiniteRootInflatableDegreeDictionary fuel target second (second.entry second.root) otherMarks) consume := by
  rw [marked_tower_refined_root_ENTIRE_physical_inflatable_degree_census,
    marked_tower_refined_root_ENTIRE_physical_inflatable_degree_census]
  have header : labels.forward (first.entry first.root)=second.entry second.root :=
    (coords.entry first.root).symm.trans (congrArg second.entry coords.root)
  let source := markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel vertices first (first.entry first.root) marks none
  let destination := markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel target second (second.entry second.root) otherMarks none
  let iso := markedTowerFrameFiniteAcceptedContentsLabels fuel vertices target first second labels coords marks otherMarks marked none
    (first.entry first.root)
  have compare := weighted_sum_relabel_integer source
    (markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel target second (labels.forward (first.entry first.root)) otherMarks none)
    iso (fun data => consume (markedTowerFiniteRootPhysicalInflatableDegreeWord fuel vertices first marks data))
    (fun data => consume (markedTowerOriginalRootInflatableDegreeWord target (labels.forward (first.entry first.root)) otherMarks
      (markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel target second otherMarks none data.val))))
    (fun data => by
      apply congrArg consume
      exact marked_tower_original_root_ENTIRE_inflatable_degree_word_graph_iso vertices target
        ⟨labels.forward,labels.backward,labels.left_inverse,labels.right_inverse,
          marked_tower_frame_finite_ENTIRE_accepted_contents_graph fuel vertices target first second labels coords
            marks otherMarks marked none (first.entry first.root) data⟩
        _ _ _ _ rfl (fun a => (marked a).symm))
  have normalize (a b : D) (equal : a=b) :
      ((markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel target second a otherMarks none).elements.map
        (fun data => consume (markedTowerOriginalRootInflatableDegreeWord target a otherMarks
          (markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel target second otherMarks none data.val))))).sum=
      ((markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel target second b otherMarks none).elements.map
        (fun data => consume (markedTowerOriginalRootInflatableDegreeWord target b otherMarks
          (markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel target second otherMarks none data.val))))).sum := by
    cases equal
    rfl
  exact compare.trans (normalize _ _ header)

end RootPhysicalFrameDegreeTransport

section RootProfileDegreeNormalization
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)

/-- The two-color allocation bijection preserves complete output dictionaries,
not only the total number of accepted parents. -/
theorem marked_tower_refined_root_ENTIRE_allocated_inflatable_degree_census
    (allocation : MarkedTowerPhysicalLabelAllocation vertices frame marks) (consume : List Nat → Int) :
    weightedTableObservation (markedTowerFiniteRootInflatableDegreeDictionary fuel vertices frame (frame.entry frame.root) marks) consume=
      weightedTableObservation (markedTowerFiniteRootInflatableDegreeDictionary fuel vertices
        (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation)
        ((markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation).entry
          (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation).root) marks) consume :=
  marked_tower_refined_root_ENTIRE_frame_inflatable_degree_census fuel vertices vertices frame _
    (markedTowerPhysicalAllocationGlobalLabels vertices frame marks allocation).val
    (markedTowerPhysicalAllocationFrameCoordinates vertices frame marks allocation) marks marks
    (fun a => (marked_tower_physical_ENTIRE_allocation_global_marks vertices frame marks allocation a).symm) consume

/-- Independent actual entry-point normalization and profile naming preserve
every degree output fiber across the entire accepted root parent population. -/
theorem marked_tower_refined_root_ENTIRE_profile_named_inflatable_degree_census
    (shape : MarkedTowerPhysicalProfileNamedShape vertices frame marks) (consume : List Nat → Int) :
    weightedTableObservation (markedTowerFiniteRootInflatableDegreeDictionary fuel vertices
      (markedTowerFiniteEntryShapeFrame vertices shape.fst.val)
      ((markedTowerFiniteEntryShapeFrame vertices shape.fst.val).entry
        (markedTowerFiniteEntryShapeFrame vertices shape.fst.val).root) marks) consume=
      weightedTableObservation (markedTowerFiniteRootInflatableDegreeDictionary fuel vertices frame (frame.entry frame.root) marks) consume :=
  (marked_tower_refined_root_ENTIRE_frame_inflatable_degree_census fuel vertices vertices
    (markedTowerPhysicalProfileNamedShapeFrame vertices frame marks shape)
    (markedTowerFiniteEntryShapeFrame vertices shape.fst.val) (LabelIso.identity C)
    (markedTowerPhysicalProfileNamedShapeCoordinates vertices frame marks shape) marks marks (fun _ => Iff.rfl) consume).symm.trans
      (marked_tower_refined_root_ENTIRE_allocated_inflatable_degree_census fuel vertices frame marks
        (markedTowerPhysicalProfileShapeToAllocation vertices frame marks shape) consume).symm

theorem marked_tower_refined_root_ENTIRE_profile_shape_inflatable_degree_census
    (shape : MarkedTowerFiniteRootNativeProfileShape vertices frame marks) (consume : List Nat → Int) :
    weightedTableObservation (markedTowerFiniteRootInflatableDegreeDictionary fuel vertices
      (markedTowerFiniteEntryShapeFrame vertices shape.val.val)
      ((markedTowerFiniteEntryShapeFrame vertices shape.val.val).entry
        (markedTowerFiniteEntryShapeFrame vertices shape.val.val).root) marks) consume=
      weightedTableObservation (markedTowerFiniteRootInflatableDegreeDictionary fuel vertices frame (frame.entry frame.root) marks) consume :=
  marked_tower_refined_root_ENTIRE_profile_named_inflatable_degree_census fuel vertices frame marks
    ⟨⟨shape.val.val,shape.val.property.1⟩,Classical.choice shape.property⟩ consume

end RootProfileDegreeNormalization
section RootProfileCompleteDegreeGrouping
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)

noncomputable def markedTowerFiniteRootProfileInflatableDegreeObservation (consume : List Nat → Int) : Int :=
  ((markedTowerFiniteRootNativeProfileShapeListing vertices frame marks).elements.map (fun shape =>
    weightedTableObservation (markedTowerFiniteRootInflatableDegreeDictionary fuel vertices
      (markedTowerFiniteEntryShapeFrame vertices shape.val.val)
      ((markedTowerFiniteEntryShapeFrame vertices shape.val.val).entry
        (markedTowerFiniteEntryShapeFrame vertices shape.val.val).root) marks) consume)).sum

/-- The actual two-color allocation factor and repeated-profile naming
multiplicity hold for EVERY complete signed degree consumer. -/
theorem marked_tower_refined_root_ENTIRE_profile_inflatable_degree_naming_numerator
    (consume : List Nat → Int) :
    (markedTowerPhysicalProfileNamingFactor vertices frame marks : Int)*
      markedTowerFiniteRootProfileInflatableDegreeObservation fuel vertices frame marks consume=
      (markedTowerPhysicalSlotAllocationFactor vertices frame marks : Int)*
        weightedTableObservation (markedTowerFiniteRootInflatableDegreeDictionary fuel vertices frame (frame.entry frame.root) marks) consume := by
  have names : (markedTowerFiniteRootNativeProfileShapeListing vertices frame marks).elements.length*
      markedTowerPhysicalProfileNamingFactor vertices frame marks=markedTowerPhysicalSlotAllocationFactor vertices frame marks := by
    rw [bijection_listing_length (markedTowerFiniteRootNativeProfileShapeListing vertices frame marks)
      (markedTowerPhysicalProfileShapeListing vertices frame marks)
      (markedTowerFiniteRootNativeProfileShapeLabels vertices frame marks).forward
      (markedTowerFiniteRootNativeProfileShapeLabels vertices frame marks).backward
      (markedTowerFiniteRootNativeProfileShapeLabels vertices frame marks).left_inverse
      (markedTowerFiniteRootNativeProfileShapeLabels vertices frame marks).right_inverse]
    exact marked_tower_physical_ENTIRE_profile_shape_naming_product vertices frame marks
  have constant : markedTowerFiniteRootProfileInflatableDegreeObservation fuel vertices frame marks consume=
      weightedTableObservation (markedTowerFiniteRootInflatableDegreeDictionary fuel vertices frame (frame.entry frame.root) marks) consume*
        ((markedTowerFiniteRootNativeProfileShapeListing vertices frame marks).elements.length : Int) := by
    unfold markedTowerFiniteRootProfileInflatableDegreeObservation
    simp only [marked_tower_refined_root_ENTIRE_profile_shape_inflatable_degree_census fuel vertices frame marks]
    rw [finite_listing_constant_integer,cardinality_from_listing]
  rw [constant]
  calc
    _=(((markedTowerFiniteRootNativeProfileShapeListing vertices frame marks).elements.length*
        markedTowerPhysicalProfileNamingFactor vertices frame marks : Nat) : Int)*
        weightedTableObservation (markedTowerFiniteRootInflatableDegreeDictionary fuel vertices frame (frame.entry frame.root) marks) consume := by
      rw [Int.natCast_mul]
      ac_rfl
    _=_ := by rw [names]

noncomputable def markedTowerFiniteRootNamedPhysicalInflatableDegreeWord
    (data : MarkedTowerFiniteNamedNativeContents frame marks fuel vertices (frame.entry frame.root) none
      (marked_tower_physical_ENTIRE_no_return_slot_colors frame marks)) : List Nat :=
  markedTowerFiniteRootPhysicalInflatableDegreeWord fuel vertices frame marks
    ((markedTowerFiniteNamedNativePhysicalProductLabels frame marks fuel vertices (frame.entry frame.root) none
      (marked_tower_physical_ENTIRE_no_return_slot_colors frame marks)).forward data).1

/-- Actual ALL-key/indexing stock, retaining each entire decoded graph and its
complete hierarchy-inflatable degree word, before J! division. -/
noncomputable def markedTowerFiniteRootFULLKeyInflatableDegreeObservation (consume : List Nat → Int) : Int :=
  ((levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
    (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements.map (fun key =>
      ((markedTowerFiniteNamedNativeContentsListing frame marks fuel vertices (frame.entry frame.root) none
        (marked_tower_physical_ENTIRE_no_return_slot_colors frame marks)).elements.map (fun data =>
          if markedTowerFiniteNamedNativeFullKey frame marks fuel vertices (frame.entry frame.root) none
              (marked_tower_physical_ENTIRE_no_return_slot_colors frame marks) data=key then
            consume (markedTowerFiniteRootNamedPhysicalInflatableDegreeWord fuel vertices frame marks data) else 0)).sum)).sum

/-- Each original accepted physical parent has exactly J! actual child
namings even in EVERY complete hierarchy-inflatable degree fiber. Literal FULL keys partition this
whole stock; no scalar census or assumed signature factor is substituted. -/
theorem marked_tower_refined_root_ENTIRE_FULL_key_inflatable_degree_J_numerator
    (consume : List Nat → Int) :
    markedTowerFiniteRootFULLKeyInflatableDegreeObservation fuel vertices frame marks consume=
      (Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Int)*
        weightedTableObservation (markedTowerFiniteRootInflatableDegreeDictionary fuel vertices frame (frame.entry frame.root) marks) consume := by
  let listing := markedTowerFiniteNamedNativeContentsListing frame marks fuel vertices (frame.entry frame.root) none
    (marked_tower_physical_ENTIRE_no_return_slot_colors frame marks)
  let key := markedTowerFiniteNamedNativeFullKey frame marks fuel vertices (frame.entry frame.root) none
    (marked_tower_physical_ENTIRE_no_return_slot_colors frame marks)
  let labels := markedTowerFiniteNamedNativePhysicalProductLabels frame marks fuel vertices (frame.entry frame.root) none
    (marked_tower_physical_ENTIRE_no_return_slot_colors frame marks)
  have partition := weighted_tag_grouping_integer listing.elements
    (levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
      (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) key
    (fun data => consume (markedTowerFiniteRootNamedPhysicalInflatableDegreeWord fuel vertices frame marks data)) (fun _ => 1)
  simp only [Int.mul_one] at partition
  have grouped : markedTowerFiniteRootFULLKeyInflatableDegreeObservation fuel vertices frame marks consume=
      (listing.elements.map (fun data => consume (markedTowerFiniteRootNamedPhysicalInflatableDegreeWord fuel vertices frame marks data))).sum :=
    by
      refine Eq.trans ?_ partition.symm
      unfold markedTowerFiniteRootFULLKeyInflatableDegreeObservation
      apply congrArg List.sum
      apply List.map_congr_left
      intro targetKey _
      apply congrArg List.sum
      apply List.map_congr_left
      intro data _
      by_cases same : key data=targetKey
      · rw [ite_eq_left same,ite_eq_left same]
      · rw [ite_eq_right same,ite_eq_right same]
  rw [grouped]
  rw [weighted_sum_relabel_integer listing
    (productListing (markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel vertices frame (frame.entry frame.root) marks none)
      (markedTowerFiniteNativeChildIndexingListing frame)) labels
    (fun data => consume (markedTowerFiniteRootNamedPhysicalInflatableDegreeWord fuel vertices frame marks data))
    (fun data => consume (markedTowerFiniteRootPhysicalInflatableDegreeWord fuel vertices frame marks data.1)) (fun _ => rfl),
    weighted_product_sum_integer]
  simp only [finite_listing_constant_integer]
  rw [marked_tower_finite_native_ENTIRE_ALL_child_indexings_J_factorial,sum_map_mul_right_integer,
    ←marked_tower_refined_root_ENTIRE_physical_inflatable_degree_census]
  exact Int.mul_comm _ _

/-- BOTH naming divisions now hold over the ENTIRE full inflatable-degree root source
population, every actual FULL key, and every actual child indexing. -/
theorem marked_tower_refined_root_ENTIRE_profile_inflatable_degree_both_naming_numerator
    (consume : List Nat → Int) :
    ((markedTowerPhysicalProfileNamingFactor vertices frame marks*
      Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Nat) : Int)*
      markedTowerFiniteRootProfileInflatableDegreeObservation fuel vertices frame marks consume=
      (markedTowerPhysicalSlotAllocationFactor vertices frame marks : Int)*
        markedTowerFiniteRootFULLKeyInflatableDegreeObservation fuel vertices frame marks consume := by
  rw [Int.natCast_mul,marked_tower_refined_root_ENTIRE_FULL_key_inflatable_degree_J_numerator]
  calc
    _=(Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Int)*
        ((markedTowerPhysicalProfileNamingFactor vertices frame marks : Int)*
          markedTowerFiniteRootProfileInflatableDegreeObservation fuel vertices frame marks consume) := by ac_rfl
    _=_ := by rw [marked_tower_refined_root_ENTIRE_profile_inflatable_degree_naming_numerator]; ac_rfl

/-- Each complete signed consumer has the exact naming quotient and zero
remainder. In particular this applies separately to every output degree fiber. -/
theorem marked_tower_refined_root_ENTIRE_profile_inflatable_degree_both_naming_divmod
    (consume : List Nat → Int) :
    let numerator := (markedTowerPhysicalSlotAllocationFactor vertices frame marks : Int)*
      markedTowerFiniteRootFULLKeyInflatableDegreeObservation fuel vertices frame marks consume
    let denominator := ((markedTowerPhysicalProfileNamingFactor vertices frame marks*
      Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Nat) : Int)
    numerator/denominator=markedTowerFiniteRootProfileInflatableDegreeObservation fuel vertices frame marks consume ∧
      numerator%denominator=0 := by
  dsimp only
  rw [←marked_tower_refined_root_ENTIRE_profile_inflatable_degree_both_naming_numerator]
  exact ⟨Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr (Nat.ne_of_gt
    (Nat.mul_pos (marked_tower_physical_ENTIRE_profile_naming_factor_positive vertices frame marks) (factorial_positive _)))),
    Int.mul_emod_right _ _⟩

end RootProfileCompleteDegreeGrouping
section OriginalRootProfileDegreeCensus
variable {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)

/-- Entire original profile-restricted root graph degree census through both
whole graph/source maps; this retains arbitrary signed complete consumers. -/
theorem marked_tower_refined_root_ENTIRE_original_profile_inflatable_degree_census
    (consume : List Nat → Int) :
    markedTowerFiniteRootProfileInflatableDegreeObservation (2*vertices.elements.length) vertices frame marks consume=
      ((markedTowerFiniteOriginalRootProfileGraphListing vertices frame marks).elements.map
        (fun graph => consume (markedTowerOriginalRootInflatableDegreeWord vertices (frame.entry frame.root) marks graph.val.val.val))).sum := by
  have atHeader (actual : MarkedTowerPhysicalLevelFrame C) (header : C) (rootPin : actual.entry actual.root=header) :
      weightedTableObservation (markedTowerFiniteRootInflatableDegreeDictionary (2*vertices.elements.length) vertices actual header marks) consume=
      ((markedTowerFiniteNativeAcceptedPhysicalContentsListing (2*vertices.elements.length) vertices actual header marks none).elements.map
        (fun data => consume (markedTowerFiniteRootPhysicalInflatableDegreeWord (2*vertices.elements.length) vertices actual marks data))).sum := by
    rw [marked_tower_finite_root_ENTIRE_varying_children_inflatable_degree_census (2*vertices.elements.length) vertices actual header marks rootPin]
    let labels := markedTowerFiniteAcceptedNativeRecursiveNodeLabels (2*vertices.elements.length) vertices actual header marks none
    exact weighted_sum_relabel_integer
      (markedTowerFiniteNativeCompatibleRecursiveNodeListing (2*vertices.elements.length) vertices actual header marks none)
      (markedTowerFiniteNativeAcceptedPhysicalContentsListing (2*vertices.elements.length) vertices actual header marks none)
      labels.symm _ _ (fun _ => rfl)
  let stock := markedTowerFiniteRootNativeProfileNodeListing (2*vertices.elements.length) vertices frame marks
  have classified : markedTowerFiniteRootProfileInflatableDegreeObservation (2*vertices.elements.length) vertices frame marks consume=
      (stock.elements.map (fun data => consume (markedTowerFiniteRootPhysicalInflatableDegreeWord (2*vertices.elements.length) vertices
        (markedTowerFiniteEntryShapeFrame vertices data.fst.val.val) marks data.snd))).sum := by
    unfold markedTowerFiniteRootProfileInflatableDegreeObservation
    dsimp only [stock,markedTowerFiniteRootNativeProfileNodeListing]
    rw [weighted_sigma_sum_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro shape _
    rw [congrArg (fun header => weightedTableObservation
      (markedTowerFiniteRootInflatableDegreeDictionary (2*vertices.elements.length) vertices
        (markedTowerFiniteEntryShapeFrame vertices shape.val.val) header marks) consume) shape.val.property.1]
    exact atHeader _ _ shape.val.property.1
  refine classified.trans ?_
  exact weighted_sum_relabel_integer stock (markedTowerFiniteOriginalRootProfileGraphListing vertices frame marks)
    (markedTowerFiniteRootProfileDegreeOriginalLabels vertices frame marks) _ _ (fun data => by
      rw [marked_tower_refined_root_ENTIRE_profile_original_graph_coordinates]
      rfl)

/-- Both actual naming divisions give the ENTIRE original root graph degree
census in each physical profile class, with exact zero remainder. -/
theorem marked_tower_refined_root_ENTIRE_original_profile_inflatable_degree_both_naming_divmod
    (consume : List Nat → Int) :
    let numerator := (markedTowerPhysicalSlotAllocationFactor vertices frame marks : Int)*
      markedTowerFiniteRootFULLKeyInflatableDegreeObservation (2*vertices.elements.length) vertices frame marks consume
    let denominator := ((markedTowerPhysicalProfileNamingFactor vertices frame marks*
      Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Nat) : Int)
    numerator/denominator=
      ((markedTowerFiniteOriginalRootProfileGraphListing vertices frame marks).elements.map
        (fun graph => consume (markedTowerOriginalRootInflatableDegreeWord vertices (frame.entry frame.root) marks graph.val.val.val))).sum ∧
      numerator%denominator=0 := by
  have exactDivision := marked_tower_refined_root_ENTIRE_profile_inflatable_degree_both_naming_divmod
    (2*vertices.elements.length) vertices frame marks consume
  exact ⟨exactDivision.1.trans (marked_tower_refined_root_ENTIRE_original_profile_inflatable_degree_census vertices frame marks consume),
    exactDivision.2⟩

/-- Every original profile-restricted output fiber, absent degree words
included, has the exact actual ALL-key/indexing multinomial/naming quotient. -/
theorem marked_tower_refined_root_ENTIRE_original_profile_inflatable_degree_output_fiber
    (wanted : List Nat) :
    let consume := fun word : List Nat => if word=wanted then (1 : Int) else 0
    let numerator := (markedTowerPhysicalSlotAllocationFactor vertices frame marks : Int)*
      markedTowerFiniteRootFULLKeyInflatableDegreeObservation (2*vertices.elements.length) vertices frame marks consume
    let denominator := ((markedTowerPhysicalProfileNamingFactor vertices frame marks*
      Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Nat) : Int)
    numerator/denominator=
      (finiteCardinality ⟨subtypeListing (markedTowerFiniteOriginalRootProfileGraphListing vertices frame marks)
        (fun graph => markedTowerOriginalRootInflatableDegreeWord vertices (frame.entry frame.root) marks graph.val.val.val=wanted)⟩ : Int) ∧
      numerator%denominator=0 := by
  have counted := marked_tower_refined_root_ENTIRE_original_profile_inflatable_degree_both_naming_divmod vertices frame marks
    (fun word => if word=wanted then 1 else 0)
  exact ⟨counted.1.trans (finite_listing_indicator_count_integer _ _),counted.2⟩

end OriginalRootProfileDegreeCensus
/-- EVERY original graph occurs once in the distinct realized numeric root
profile partition, with its full degree word and arbitrary signed weight. -/
theorem marked_tower_refined_root_ENTIRE_original_ALL_numeric_profile_inflatable_degree_partition
    {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (consume : List Nat → Int) :
    ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
      (fun graph => consume (markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val))).sum=
      ((markedTowerFiniteRootNumericProfilesListing vertices header marks).elements.map (fun profile =>
        ((markedTowerFiniteOriginalRootNumericProfileGraphListing vertices header marks profile).elements.map
          (fun graph => consume (markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val.val))).sum)).sum := by
  let stock := markedTowerFiniteOriginalRootALLNumericProfilesGraphListing vertices header marks
  have partition := weighted_sum_relabel_integer (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks) stock
    (markedTowerFiniteOriginalRootALLNumericProfilesGraphLabels vertices header marks)
    (fun graph => consume (markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val))
    (fun data => consume (markedTowerOriginalRootInflatableDegreeWord vertices header marks data.snd.val.val.val)) (fun _ => rfl)
  exact partition.trans (weighted_sigma_sum_integer _ _ _)

noncomputable def markedTowerOriginalRootHistogramInflatableDegreeObservation {C : Type u}
    (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (profile : MarkedTowerNumericPhysicalProfile) (consume : List Nat → Int) : Int :=
  ((subtypeListing (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks)
    (fun graph => markedTowerFiniteOriginalRootNumericProfileHistogram vertices header marks graph=profile)).elements.map
    (fun graph => consume (markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val.val))).sum

/-- Actual original numeric-histogram classes have the complete hierarchy-inflatable degree
quotient, retaining BOTH naming divisions and zero remainder. -/
theorem marked_tower_refined_root_ENTIRE_numeric_histogram_inflatable_degree_divmod
    {C : Type u} (vertices : FiniteListing C) (header : C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (root : frame.entry frame.root=header) (consume : List Nat → Int) :
    let numerator := (markedTowerPhysicalSlotAllocationFactor vertices frame marks : Int)*
      markedTowerFiniteRootFULLKeyInflatableDegreeObservation (2*vertices.elements.length) vertices frame marks consume
    let denominator := ((markedTowerPhysicalProfileNamingFactor vertices frame marks*
      Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Nat) : Int)
    numerator/denominator=markedTowerOriginalRootHistogramInflatableDegreeObservation vertices header marks
      (markedTowerPhysicalProfileHistogram vertices frame marks) consume ∧ numerator%denominator=0 := by
  subst header
  let labels := markedSubtypeLabels
    (LabelIso.identity (MarkedTowerFiniteOriginalJointCoreGraphs C (frame.entry frame.root) marks))
    (fun graph => markedTowerFiniteOriginalRootNumericProfileHistogram vertices (frame.entry frame.root) marks graph=
      markedTowerPhysicalProfileHistogram vertices frame marks)
    (MarkedTowerFiniteOriginalRootProfileMember vertices frame marks)
    (fun graph => marked_tower_ENTIRE_original_root_profile_member_iff_numeric_histogram vertices frame marks graph)
  have classified := weighted_sum_relabel_integer
    (subtypeListing (markedTowerFiniteOriginalJointCoreGraphListing vertices (frame.entry frame.root) marks)
      (fun graph => markedTowerFiniteOriginalRootNumericProfileHistogram vertices (frame.entry frame.root) marks graph=
        markedTowerPhysicalProfileHistogram vertices frame marks))
    (markedTowerFiniteOriginalRootProfileGraphListing vertices frame marks) labels
    (fun graph => consume (markedTowerOriginalRootInflatableDegreeWord vertices (frame.entry frame.root) marks graph.val.val.val))
    (fun graph => consume (markedTowerOriginalRootInflatableDegreeWord vertices (frame.entry frame.root) marks graph.val.val.val))
    (fun _ => rfl)
  have counted := marked_tower_refined_root_ENTIRE_original_profile_inflatable_degree_both_naming_divmod vertices frame marks consume
  exact ⟨counted.1.trans classified.symm,counted.2⟩

noncomputable def markedTowerFiniteRootNumericProfileInflatableDegreeCensus {C : Type u}
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (profile : MarkedTowerFiniteRootNumericProfiles vertices header marks) (consume : List Nat → Int) : Int :=
  let frame := markedTowerFiniteRootNumericProfileReferenceFrame vertices header marks profile
  ((markedTowerPhysicalSlotAllocationFactor vertices frame marks : Int)*
    markedTowerFiniteRootFULLKeyInflatableDegreeObservation fuel vertices frame marks consume)/
    ((markedTowerPhysicalProfileNamingFactor vertices frame marks*
      Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) : Nat) : Int)

/-- The chosen reference frame evaluates the ACTUAL numeric profile class,
with its original header and complete graph degree word. -/
theorem marked_tower_refined_root_ENTIRE_numeric_profile_original_inflatable_degree_census
    {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (profile : MarkedTowerFiniteRootNumericProfiles vertices header marks) (consume : List Nat → Int) :
    markedTowerFiniteRootNumericProfileInflatableDegreeCensus (2*vertices.elements.length) vertices header marks profile consume=
      markedTowerOriginalRootHistogramInflatableDegreeObservation vertices header marks profile.val consume := by
  have counted := (marked_tower_refined_root_ENTIRE_numeric_histogram_inflatable_degree_divmod vertices header
    (markedTowerFiniteRootNumericProfileReferenceFrame vertices header marks profile) marks
    (marked_tower_finite_root_ENTIRE_numeric_profile_reference_header vertices header marks profile) consume).1
  rw [marked_tower_finite_root_ENTIRE_numeric_profile_reference_frame_histogram] at counted
  exact counted

/-- Every original root graph, at EVERY order and every complete hierarchy-inflatable degree
consumer, is evaluated by distinct numeric classes and BOTH naming divisions. -/
theorem marked_tower_refined_root_ENTIRE_ALL_numeric_profiles_original_inflatable_degree_census
    {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (consume : List Nat → Int) :
    ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
      (fun graph => consume (markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val))).sum=
      ((markedTowerFiniteRootNumericProfilesListing vertices header marks).elements.map (fun profile =>
        markedTowerFiniteRootNumericProfileInflatableDegreeCensus (2*vertices.elements.length) vertices header marks profile consume)).sum := by
  rw [marked_tower_refined_root_ENTIRE_original_ALL_numeric_profile_inflatable_degree_partition]
  apply congrArg List.sum
  apply List.map_congr_left
  intro profile _
  exact (marked_tower_refined_root_ENTIRE_numeric_profile_original_inflatable_degree_census vertices header marks profile consume).symm

/-- Complete degree fibers of the ENTIRE original root graph population,
including absent keys, retain the actual numeric class/naming quotient. -/
theorem marked_tower_refined_root_ENTIRE_ALL_numeric_profiles_original_inflatable_degree_output_fiber
    {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (wanted : List Nat) :
    ((markedTowerFiniteRootNumericProfilesListing vertices header marks).elements.map (fun profile =>
      markedTowerFiniteRootNumericProfileInflatableDegreeCensus (2*vertices.elements.length) vertices header marks profile
        (fun word => if word=wanted then 1 else 0))).sum=
      (finiteCardinality ⟨subtypeListing (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks)
        (fun graph => markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val=wanted)⟩ : Int) :=
  (marked_tower_refined_root_ENTIRE_ALL_numeric_profiles_original_inflatable_degree_census vertices header marks _).symm.trans
    (finite_listing_indicator_count_integer _ _)


end ReducibleFlow.Formal


/-! FR576: actual root R own/free boundary, whole physical W/source census and genuine flat-first R cache branch. -/


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Literal flat free slots before/after sorting retain every degree. -/
theorem marked_tower_actual_root_ENTIRE_flat_free_word_permutation
    {V : Type} (vertices : FiniteListing V) (graph : V → V → Prop) (header : V) (seeds : V → Prop) :
    ((markedTowerFlatRefinedFreeWord vertices graph header seeds none).map Prod.fst).Perm
      ((subtypeListing vertices (fun a => a≠header ∧ ¬seeds a)).elements.map
        (fun a => levelActualNonReturnDegree vertices graph none a.val)) := by
  let degree := fun a => levelActualNonReturnDegree vertices graph none a
  have sorted := (List.mergeSort_perm
    ((vertices.elements.filter (fun a => decide ((none : Option V)≠some a ∧ a≠header ∧ ¬seeds a))).map
      (fun a => (degree a,levelActualReturnShot graph none a))) markedTowerLevelRawChildLE).map Prod.fst
  simp only [List.map_map,Function.comp_def] at sorted
  refine sorted.trans (List.Perm.of_eq ?_)
  have values : ((subtypeListing vertices (fun a => a≠header ∧ ¬seeds a)).elements.map (fun a => degree a.val))=
      ((vertices.elements.filter (fun a => decide (a≠header ∧ ¬seeds a))).map degree) := by
    change ((uniqueList (subtypeVertices _ vertices.elements)).map (fun a => degree a.val))=_
    rw [uniqueList_eq_of_nodup (subtypeVertices_nodup _ vertices.nodup)]
    have same := congrArg (fun xs : List V => xs.map degree)
      (subtypeVertices_values (fun a => a≠header ∧ ¬seeds a) vertices.elements)
    simpa only [List.map_map,Function.comp_def] using same
  rw [values]
  apply congrArg (fun xs : List V => xs.map degree)
  apply List.filter_congr
  intro a _
  apply Bool.eq_iff_iff.mpr
  simp

section ActualRootOwnBoundary
variable {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (outer : MarkedTowerPhysicalNativeOuter frame marks none)

/-- No root vertex shoots to a nonexistent return; hence the complete hard
ancestor-tag stock has exactly one assignment, at every depth. -/
noncomputable def markedTowerActualRootUniqueThinTag (depth : Nat) :
    MarkedTowerFiniteHardParentTags frame marks none outer depth := fun q => False.elim (by
  have shot := q.property.2
  simp [levelActualReturnShot] at shot)

theorem marked_tower_actual_root_ENTIRE_thin_tag_listing (depth : Nat) :
    (markedTowerFiniteRefinedALLThinTagsListing frame marks none outer depth).elements=
      [markedTowerActualRootUniqueThinTag frame marks outer depth] := by
  exact finite_listing_unique _ _ (fun other => by
    funext q
    have shot := q.property.2
    exact False.elim (by simp [levelActualReturnShot] at shot))

theorem marked_tower_actual_root_ENTIRE_thin_hard_color
    (a : MarkedTowerRefinedThinOrdinaryPool frame none) :
    (markedTowerPhysicalSingletonSlots frame marks (frame.owner a.val) ∨ frame.owner a.val=frame.root) ↔
      marks a.val ∨ a.val=frame.entry frame.root := by
  have point := marked_tower_physical_ENTIRE_thin_cell_entry_coordinate frame
    (frame.owner a.val) a.property.1 ⟨a.val,rfl⟩
  constructor
  · rintro (single | root)
    · obtain ⟨b,marked,owned⟩ := single.2.1
      have same := marked_tower_physical_ENTIRE_thin_cell_entry_coordinate frame
        (frame.owner a.val) a.property.1 ⟨b,owned⟩
      exact Or.inl ((same.symm.trans point) ▸ marked)
    · exact Or.inr (point.symm.trans (congrArg frame.entry root))
  · rintro (marked | root)
    · by_cases same : frame.owner a.val=frame.root
      · exact Or.inr same
      · exact Or.inl ⟨same,⟨a.val,marked,rfl⟩,a.property.1⟩
    · exact Or.inr ((congrArg frame.owner root).trans (frame.entryIn frame.root))

/-- Independent owner and entry maps identify the actual free thin physical
positions with the literal R free slots. Unmarked fat entries are excluded. -/
noncomputable def markedTowerActualRootFreePhysicalLabels :
    LabelIso
      {a : MarkedTowerRefinedThinOrdinaryPool frame none // ¬(marks a.val ∨ a.val=frame.entry frame.root)}
      {q : frame.quotient // q≠frame.root ∧
        ¬(markedTowerPhysicalSingletonSlots frame marks q ∨ markedTowerPhysicalChildSlots frame q)} where
  forward a := ⟨frame.owner a.val.val,by
    have hard := marked_tower_actual_root_ENTIRE_thin_hard_color frame marks a.val
    refine ⟨fun root => a.property (hard.mp (Or.inr root)),?_⟩
    rintro (single | child)
    · exact a.property (hard.mp (Or.inl single))
    · exact a.val.property.1 child.2⟩
  backward q := ⟨⟨frame.entry q.val,by
      refine ⟨?_,by intro same; cases same⟩
      rw [frame.entryIn]
      exact fun fat => q.property.2 (Or.inr ((marked_tower_actual_M_ENTIRE_fat_child_coordinate frame q.val).mp fat))⟩,by
    intro hard
    have same := (marked_tower_actual_root_ENTIRE_thin_hard_color frame marks
      ⟨frame.entry q.val,by
        refine ⟨?_,by intro same; cases same⟩
        rw [frame.entryIn]
        exact fun fat => q.property.2 (Or.inr ((marked_tower_actual_M_ENTIRE_fat_child_coordinate frame q.val).mp fat))⟩).mpr hard
    rw [frame.entryIn] at same
    rcases same with single | root
    · exact q.property.2 (Or.inl single)
    · exact q.property.1 root⟩
  left_inverse := by
    intro a
    apply Subtype.ext
    apply Subtype.ext
    exact marked_tower_physical_ENTIRE_thin_cell_entry_coordinate frame
      (frame.owner a.val.val) a.val.property.1 ⟨a.val.val,rfl⟩
  right_inverse := by intro q; exact Subtype.ext (frame.entryIn q.val)

/-- The root own word is the literal R free-degree word, up to the final
sorting that the source performs when merging it with settled children. -/
theorem marked_tower_actual_root_ENTIRE_thin_signature_R_free_word
    (hard : MarkedTowerFiniteHardParentTags frame marks none outer 0) :
    markedTowerFiniteRefinedThinParentSignature vertices frame (frame.entry frame.root) marks none outer 0 hard=
      ([],[],sortedMassList (markedTowerOriginalRefinedROrbitKey frame.vertices
        (markedTowerPhysicalSingletonSlots frame marks) (markedTowerPhysicalChildSlots frame) outer).2) := by
  rw [markedTowerFiniteRefinedThinParentSignature,marked_tower_refined_root_ENTIRE_zero_depth_signature]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · apply sorted_mass_permutation_equal
      let source := subtypeListing (markedTowerRefinedThinOrdinaryPoolListing vertices frame none)
        (fun a => ¬(marks a.val ∨ a.val=frame.entry frame.root))
      let target := subtypeListing frame.vertices (fun q => q≠frame.root ∧
        ¬(markedTowerPhysicalSingletonSlots frame marks q ∨ markedTowerPhysicalChildSlots frame q))
      let degree := fun q => levelActualNonReturnDegree frame.vertices outer.val none q
      have transported := (label_iso_listing_permutation source target
        (markedTowerActualRootFreePhysicalLabels frame marks)).map (fun q => degree q.val)
      have literal := marked_tower_actual_root_ENTIRE_flat_free_word_permutation frame.vertices outer.val frame.root
        (fun q => markedTowerPhysicalSingletonSlots frame marks q ∨ markedTowerPhysicalChildSlots frame q)
      simpa only [source,target,degree,markedTowerActualRootFreePhysicalLabels,List.map_map,
        Function.comp_def,markedTowerOriginalRefinedROrbitKey,Option.map_none] using transported.trans literal.symm


end ActualRootOwnBoundary

section ActualRootRParentCensus
variable {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (outer : MarkedTowerPhysicalNativeOuter frame marks none)

/-- The actual physical child roster has exactly the ENTIRE literal R
schedule, retaining every repeated nonreturn degree and return color. -/
theorem marked_tower_actual_root_ENTIRE_child_schedule
    : (((finListing (subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.length).elements.map
        (markedTowerHierarchyActualOrderedChildInput frame marks (none : Option C) outer))).Perm
      (markedTowerFlatRefinedChildWord frame.vertices outer.val frame.root
        (markedTowerPhysicalChildSlots frame) (none : Option frame.quotient)) := by
  let roster := subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)
  let slots := listingLabelIso roster
  let pair := fun q : frame.quotient =>
    (levelActualNonReturnDegree frame.vertices outer.val (none : Option frame.quotient) q,
      levelActualReturnShot outer.val (none : Option frame.quotient) q)
  have coordinate (i : Fin roster.elements.length) :
      markedTowerHierarchyActualOrderedChildInput frame marks (none : Option C) outer i=pair (slots.backward i).val := by
    apply Prod.ext
    · change (markedTowerFiniteReturnedNonReturnTargetsListing frame marks (none : Option C) outer (slots.backward i).val).elements.length=_
      rw [markedTowerFiniteReturnedNonReturnTargetsListing,selection_size_listing]
      rfl
    · rfl
  have positions := (label_iso_listing_permutation (finListing roster.elements.length) roster slots.symm).map
    (fun q => pair q.val)
  have reindexed : ((finListing roster.elements.length).elements.map
      (markedTowerHierarchyActualOrderedChildInput frame marks (none : Option C) outer)).Perm
      (roster.elements.map (fun q => pair q.val)) := by
    simpa only [List.map_map,Function.comp_def,LabelIso.symm,←coordinate] using positions
  have thinWord : roster.elements.map (fun q => pair q.val)=
      ((frame.vertices.elements.filter (fun q => decide (MarkedTowerPhysicalCellFat frame q))).map pair) := by
    change ((uniqueList (subtypeVertices (MarkedTowerPhysicalCellFat frame) frame.vertices.elements)).map
      (fun q => pair q.val))=_
    rw [uniqueList_eq_of_nodup (subtypeVertices_nodup _ frame.vertices.nodup)]
    have values := congrArg (fun qs : List frame.quotient => qs.map pair)
      (subtypeVertices_values (MarkedTowerPhysicalCellFat frame) frame.vertices.elements)
    simpa only [List.map_map,Function.comp_def] using values
  have filters : frame.vertices.elements.filter (fun q => decide (MarkedTowerPhysicalCellFat frame q))=
      frame.vertices.elements.filter (fun q => decide (markedTowerPhysicalChildSlots frame q ∧ q≠frame.root)) := by
    apply List.filter_congr
    intro q _
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro fat
      have child := (marked_tower_actual_M_ENTIRE_fat_child_coordinate frame q).mp fat
      exact ⟨child,child.1⟩
    · exact fun hit => hit.1.2
  rw [thinWord,filters] at reindexed
  exact reindexed.trans (List.mergeSort_perm _ _).symm


/-- The original fat-mark guard and actual R own word are retained at the
root boundary of the independent whole-child graph/source dictionary. -/
theorem marked_tower_actual_root_ENTIRE_independent_parent_R_boundary
    (consume : List Nat → Int) :
    weightedTableObservation (markedTowerOriginalHierarchyIndependentParentDictionary vertices frame
      (frame.entry frame.root) marks none 0 outer) (fun signature => consume signature.2.2)=
    if ∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q then
      weightedTableObservation (markedTowerOriginalHierarchyALLChildrenDictionary vertices frame marks none outer 0)
        (fun child => consume (markedTowerRefinedRootDegreeMerge
          (markedTowerOriginalRefinedROrbitKey frame.vertices (markedTowerPhysicalSingletonSlots frame marks)
            (markedTowerPhysicalChildSlots frame) outer).2 child)) else 0 := by
  by_cases populated : ∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q
  · rw [markedTowerOriginalHierarchyIndependentParentDictionary,ite_eq_left populated,ite_eq_left populated,
      weighted_table_coalesce_observation,marked_tower_actual_root_ENTIRE_thin_tag_listing]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,weighted_table_pushforward_observation]
    rw [marked_tower_actual_root_ENTIRE_thin_signature_R_free_word]
    apply weighted_table_observation_congr
    intro child
    exact congrArg consume (marked_tower_refined_degree_lift_ENTIRE_sort_left _ child.2.2)
  · rw [markedTowerOriginalHierarchyIndependentParentDictionary,ite_eq_right populated,ite_eq_right populated]
    rfl

/-- Actual physical child rows, target degrees and return-false bits are
supplied to the genuine child W kernel. The original fat-mark guard is explicit. -/
noncomputable def markedTowerActualRFixedPhysicalParentDictionary
    (childW : MarkedTowerRefinedWDictionaryTable) : FiniteWeightedTable (List Nat) :=
  if ∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q then
    let roster := subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)
    weightedTablePushforward (markedTowerRefinedRootDegreeMerge
      (markedTowerOriginalRefinedROrbitKey frame.vertices (markedTowerPhysicalSingletonSlots frame marks)
        (markedTowerPhysicalChildSlots frame) outer).2)
      (markedTowerRefinedFixedRowChildrenFromW childW 0
        ((finListing roster.elements.length).elements.map (markedTowerHierarchyActualOrderedChildRow vertices frame marks))
        ((finListing roster.elements.length).elements.map (markedTowerHierarchyActualOrderedChildInput frame marks none outer))
        (markedTowerRefinedChildrenZero 0))
  else []

/-- Every physical root R own/child row computes the independent entire
parent source census, with its genuine unmarked-child-entry multiplicity.
No grammar, supplied size bound, sorted physical schedule or W oracle is assumed. -/
theorem marked_tower_actual_root_ENTIRE_fixed_physical_parent_W
    (consume : List Nat → Int) :
    weightedTableObservation (markedTowerActualRFixedPhysicalParentDictionary vertices frame marks outer
      markedTowerNumericMixedEntryHierarchyGraphW) consume=
    markedTowerActualMPhysicalChildEntryFactor vertices frame marks *
      weightedTableObservation (markedTowerOriginalHierarchyIndependentParentDictionary vertices frame
        (frame.entry frame.root) marks none 0 outer) (fun signature => consume signature.2.2) := by
  rw [marked_tower_actual_root_ENTIRE_independent_parent_R_boundary]
  by_cases populated : ∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q
  · rw [markedTowerActualRFixedPhysicalParentDictionary,ite_eq_left populated,ite_eq_left populated,
      weighted_table_pushforward_observation]
    exact marked_tower_hierarchy_ENTIRE_actual_numeric_child_row_W_bridge vertices frame marks none outer 0 populated _
  · rw [markedTowerActualRFixedPhysicalParentDictionary,ite_eq_right populated,ite_eq_right populated]
    simp only [weightedTableObservation,List.map_nil,List.sum_nil,Int.mul_zero]

/-- The root singleton supplies all child fuel bounds. The actual R own word
and physical W rows therefore count EVERY independent accepted returned child
and EVERY covered source subset, retaining the exact selected original degree key. -/
theorem marked_tower_actual_root_ENTIRE_fixed_R_W_original_source_census
    (consume : List Nat → Int) :
    weightedTableObservation (markedTowerActualRFixedPhysicalParentDictionary vertices frame marks outer
      markedTowerNumericMixedEntryHierarchyGraphW) consume=
    markedTowerActualMPhysicalChildEntryFactor vertices frame marks *
      ((markedTowerFiniteRootIndependentChildrenListing (2*vertices.elements.length) vertices frame marks).elements.map
        (fun children =>
          ((markedTowerFiniteReturnedCoveredCellProductListing (2*vertices.elements.length) vertices frame marks none outer
            children.val).elements.map (fun sources => consume
              (markedTowerFiniteRootSourcesInflatableDegreeWord (2*vertices.elements.length) vertices frame
                (frame.entry frame.root) marks rfl outer children.val children.property sources))).sum)).sum := by
  rw [marked_tower_actual_root_ENTIRE_fixed_physical_parent_W,
    marked_tower_hierarchy_ENTIRE_independent_parent_W_actual_population vertices frame
      (frame.entry frame.root) marks none 0 (2*vertices.elements.length)
      (marked_tower_root_ENTIRE_actual_child_W_fuel_bound vertices frame) outer]
  apply congrArg (fun total : Int => markedTowerActualMPhysicalChildEntryFactor vertices frame marks*total)
  apply congrArg List.sum
  apply List.map_congr_left
  intro children _
  exact marked_tower_finite_root_ENTIRE_whole_source_inflatable_degree_census (2*vertices.elements.length)
    vertices frame (frame.entry frame.root) marks rfl outer children.val children.property consume

/-- All actual root outer graphs with their own R words, full physical child
rows and original independent mark guard. -/
noncomputable def markedTowerActualRWholePhysicalDictionary
    (childW : MarkedTowerRefinedWDictionaryTable) : FiniteWeightedTable (List Nat) :=
  weightedTableCoalesce ((levelMarkedFlatGraphListing frame.vertices frame.root
    (fun q => markedTowerPhysicalSingletonSlots frame marks q ∨ markedTowerPhysicalChildSlots frame q) none).elements.flatMap
      (fun graph => markedTowerActualRFixedPhysicalParentDictionary vertices frame marks graph childW))

/-- The whole actual R/physical-child kernel has the exact selected-root
independent graph census, including ALL outer graphs and every output word. -/
theorem marked_tower_actual_root_ENTIRE_ALL_outer_R_W_census
    (consume : List Nat → Int) :
    weightedTableObservation (markedTowerActualRWholePhysicalDictionary vertices frame marks
      markedTowerNumericMixedEntryHierarchyGraphW) consume=
      markedTowerActualMPhysicalChildEntryFactor vertices frame marks *
        weightedTableObservation (markedTowerOriginalRootIndependentInflatableDegreeDictionary vertices frame
          (frame.entry frame.root) marks) consume := by
  rw [markedTowerActualRWholePhysicalDictionary,markedTowerOriginalRootIndependentInflatableDegreeDictionary,
    weighted_table_coalesce_observation,weighted_table_coalesce_observation]
  have flatten {I : Type} (indices : List I) (table : I → FiniteWeightedTable (List Nat)) :
      weightedTableObservation (indices.flatMap table) consume=
        (indices.map (fun i => weightedTableObservation (table i) consume)).sum :=
    flat_map_weight_sum_integer indices table (fun entry => entry.2*consume entry.1)
  rw [flatten,flatten,←sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  rw [weighted_table_pushforward_observation]
  exact marked_tower_actual_root_ENTIRE_fixed_physical_parent_W vertices frame marks graph consume

/-- Every full accepted physical root graph/source population is joined to
its actual R own word and genuine computed child W at the derived complete fuel.
The existing BOTH graph/native and covered-source maps are preserved. -/
theorem marked_tower_actual_root_ENTIRE_ALL_outer_R_W_accepted_graph_census
    (consume : List Nat → Int) :
    weightedTableObservation (markedTowerActualRWholePhysicalDictionary vertices frame marks
      markedTowerNumericMixedEntryHierarchyGraphW) consume=
      markedTowerActualMPhysicalChildEntryFactor vertices frame marks *
        ((markedTowerFiniteNativeAcceptedPhysicalContentsListing (2*vertices.elements.length) vertices frame
          (frame.entry frame.root) marks none).elements.map (fun data => consume
            (markedTowerFiniteRootPhysicalInflatableDegreeWord (2*vertices.elements.length) vertices frame marks data))).sum := by
  rw [marked_tower_actual_root_ENTIRE_ALL_outer_R_W_census,
    marked_tower_root_ENTIRE_independent_W_inflatable_degree_contraction vertices frame (frame.entry frame.root) marks,
    marked_tower_refined_root_ENTIRE_physical_inflatable_degree_census]

end ActualRootRParentCensus

/-- With no return every free flag is false. Python tuple order therefore
projects to the exact natural degree order used as the output dictionary key. -/
theorem marked_tower_actual_root_ENTIRE_free_degree_word_sorted
    {V : Type} (vertices : FiniteListing V) (graph : V → V → Prop) (header : V) (seeds : V → Prop) :
    sortedMassList ((markedTowerFlatRefinedFreeWord vertices graph header seeds none).map Prod.fst)=
      (markedTowerFlatRefinedFreeWord vertices graph header seeds none).map Prod.fst := by
  let word := (vertices.elements.filter (fun a => decide ((none : Option V)≠some a ∧ a≠header ∧ ¬seeds a))).map
    (fun a => levelActualNonReturnDegree vertices graph none a)
  have mapped : (sortedMassList word).map (fun d => (d,false))=
      (word.map (fun d => (d,false))).mergeSort markedTowerLevelRawChildLE := by
    apply List.map_mergeSort
    intro a _ b _
    change decide (a≤b)=decide (a<b ∨ a=b ∧ (0 : Nat)≤0)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  have literal : markedTowerFlatRefinedFreeWord vertices graph header seeds none=
      (word.map (fun d => (d,false))).mergeSort markedTowerLevelRawChildLE := by
    unfold markedTowerFlatRefinedFreeWord
    apply congrArg (fun pairs : List (Nat×Bool) => pairs.mergeSort markedTowerLevelRawChildLE)
    simp only [word,List.map_map,Function.comp_def,levelActualReturnShot]
    simp
  have projection := congrArg (fun pairs : List (Nat×Bool) => pairs.map Prod.fst) (literal.trans mapped.symm)
  simp only [List.map_map,Function.comp_def] at projection
  have projectionFinal : (markedTowerFlatRefinedFreeWord vertices graph header seeds none).map Prod.fst=sortedMassList word :=
    projection.trans (List.map_id _)
  rw [projectionFinal]
  exact sorted_mass_permutation_equal (sorted_mass_list_permutation word)

/-- In a genuine flat root graph every unmarked nonheader position is
hierarchy-inflatable. The exact selected key is the literal unsupplemented R word. -/
theorem marked_tower_actual_root_ENTIRE_flat_selected_word
    {V : Type} (vertices : FiniteListing V) (graph : V → V → Prop) (header : V) (marks : V → Prop)
    (strong : Strong graph) (flat : Acyclic (deleteVertex graph header)) :
    markedTowerOriginalRootInflatableDegreeWord vertices header marks graph=
      (markedTowerFlatRefinedFreeWord vertices graph header marks none).map Prod.fst := by
  have selected := marked_tower_refined_physical_ENTIRE_selected_degree_transport vertices vertices (LabelIso.identity V)
    (MarkedTowerHierarchyFreePosition graph header marks) (fun a => a≠header ∧ ¬marks a)
    (fun a => ⟨fun member => ⟨member.1,member.2,
      marked_tower_flat_ENTIRE_singleton_hierarchy_position vertices strong flat member.1⟩,
      fun member => ⟨member.1,member.2.1⟩⟩)
    (fun a => levelActualNonReturnDegree vertices graph none a)
    (fun a => levelActualNonReturnDegree vertices graph none a) (fun _ => rfl)
  have words := selected.trans (marked_tower_actual_root_ENTIRE_flat_free_word_permutation vertices graph header marks).symm
  exact (sorted_mass_permutation_equal words).trans
    (marked_tower_actual_root_ENTIRE_free_degree_word_sorted vertices graph header marks)

/-- Literal first branch of the source root-degree evaluator: R(n,0,p),
assert an empty child word, and accumulate the actual fm output keys. -/
noncomputable def markedTowerRefinedRootFlatDegreeBoundary (size proper : Nat)
    (cache : MarkedTowerRefinedOrbitCache) : FiniteWeightedTable (List Nat) × MarkedTowerRefinedOrbitCache :=
  let run := markedTowerRefinedROrbitCached size 0 proper cache
  (weightedTablePushforward Prod.snd run.1,run.2)

/-- The source flat-first branch counts its ENTIRE actual flat graph
population by the exact hierarchy-inflatable word, preserving genuine R cache state. -/
theorem marked_tower_refined_root_ENTIRE_flat_R_boundary_census
    {V : Type} {header : V} (vertices : FiniteListing V) {marks : V → Prop}
    (colors : LevelSlotColorSpec header marks (fun _ => False) none)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (consume : List Nat → Int) :
    weightedTableObservation (markedTowerRefinedRootFlatDegreeBoundary vertices.elements.length
      (selectionSize vertices.elements marks) cache).1 consume=
      ((levelMarkedFlatGraphListing vertices header (fun a => marks a ∨ False) none).elements.map
        (fun graph => consume (markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val))).sum ∧
    MarkedTowerRefinedOrbitCacheModels (markedTowerRefinedRootFlatDegreeBoundary vertices.elements.length
      (selectionSize vertices.elements marks) cache).2 := by
  have zero : selectionSize vertices.elements (fun _ : V => False)=0 := by simp [selectionSize]
  have run := marked_tower_refined_R_orbit_cached_ENTIRE_physical_consumer vertices colors cache valid
    (fun key => consume key.2)
  rw [zero] at run
  refine ⟨?_,run.2⟩
  rw [markedTowerRefinedRootFlatDegreeBoundary,weighted_table_pushforward_observation]
  refine run.1.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  have word := marked_tower_actual_root_ENTIRE_flat_selected_word vertices graph.val header marks
    graph.property.strong graph.property.flat
  have seeds : markedTowerFlatRefinedFreeWord vertices graph.val header (fun a => marks a ∨ False) none=
      markedTowerFlatRefinedFreeWord vertices graph.val header marks none := by
    exact congrArg (fun selected => markedTowerFlatRefinedFreeWord vertices graph.val header selected none)
      (funext fun _ => or_false _)
  exact congrArg consume ((congrArg (fun pairs : List (Nat×Bool) => pairs.map Prod.fst) seeds).trans word.symm)

/-- Every cached flat R row satisfies the literal empty-target assertion;
it follows from its actual physical graph fiber, including every warm cache. -/
theorem marked_tower_refined_root_ENTIRE_flat_R_target_assertion
    {V : Type} {header : V} (vertices : FiniteListing V) {marks : V → Prop}
    (colors : LevelSlotColorSpec header marks (fun _ => False) none)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (entry : MarkedTowerRefinedROrbitKey × Int)
    (member : entry∈(markedTowerRefinedROrbitCached vertices.elements.length 0
      (selectionSize vertices.elements marks) cache).1) : entry.1.1=[] := by
  have zero : selectionSize vertices.elements (fun _ : V => False)=0 := by simp [selectionSize]
  have arity := marked_tower_refined_R_orbit_cached_ENTIRE_physical_child_arity vertices colors cache valid entry
    (by simpa only [zero] using member)
  rw [zero] at arity
  exact List.eq_nil_of_length_eq_zero arity

end ReducibleFlow.Formal


/-! FR577: actual root sorted R allocation coefficients and ENTIRE original selected-output census over numeric profiles. -/


set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Sorting return-false Python tuple inputs is exactly natural target sorting. -/
theorem marked_tower_actual_root_R_ENTIRE_false_input_sort (word : List Nat) :
    (sortedMassList word).map (fun target => (target,false))=
      (word.map (fun target => (target,false))).mergeSort markedTowerLevelRawChildLE := by
  apply List.map_mergeSort
  intro a _ b _
  change decide (a≤b)=decide (a<b ∨ a=b ∧ (0 : Nat)≤0)
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

/-- The actual child word equals the source R row's sorted ts with each
return bit set to false, including repeated targets and the flat empty word. -/
theorem marked_tower_actual_root_R_ENTIRE_physical_input_exact
    {V : Type} {header : V} (vertices : FiniteListing V) (marks children : V → Prop)
    (graph : LevelMarkedFlatGraph V header (fun a => marks a ∨ children a) none) :
    (markedTowerOriginalRefinedROrbitKey vertices marks children graph).1.map (fun target => (target,false))=
      markedTowerFlatRefinedChildWord vertices graph.val header children none := by
  let raw := markedTowerFlatRefinedChildWord vertices graph.val header children none
  have flags : ∀ pair∈raw,pair.2=false := by
    intro pair member
    unfold raw markedTowerFlatRefinedChildWord at member
    obtain ⟨a,_,same⟩ := List.mem_map.mp ((List.mergeSort_perm _ _).mem_iff.mp member)
    cases same
    rfl
  have restored : (raw.map Prod.fst).map (fun target => (target,false))=raw := by
    calc
      _=raw.map id := by
        rw [List.map_map]
        apply List.map_congr_left
        intro pair member
        exact Prod.ext rfl (flags pair member).symm
      _=_ := List.map_id raw
  change (sortedMassList (raw.map Prod.fst)).map (fun target => (target,false))=raw
  rw [marked_tower_actual_root_R_ENTIRE_false_input_sort,restored]
  exact marked_tower_refined_word_sort_ENTIRE_idempotent _

section RootSortedAllocationRows
variable {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (outer : MarkedTowerPhysicalNativeOuter frame marks none)

/-- The physical row and its actual native input stay paired during sorting.
    Equal native inputs remain separate occurrences. -/
noncomputable def markedTowerActualRSortedPairedChildren :
    List (MarkedTowerNumericChildRow × (Nat × Bool)) :=
  markedTowerRefinedSortedPairedChildren
    ((finListing (subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.length).elements.map
      (fun i => (markedTowerHierarchyActualOrderedChildRow vertices frame marks i,
        markedTowerHierarchyActualOrderedChildInput frame marks (none : Option C) outer i)))

/-- Sorting actual row/input pairs gives exactly the literal original R word,
    including every repeated degree and return shot. -/
theorem marked_tower_actual_root_R_sorted_pairs_ENTIRE_literal_schedule :
    (markedTowerActualRSortedPairedChildren vertices frame marks outer).map Prod.snd=
      markedTowerFlatRefinedChildWord frame.vertices outer.val frame.root
        (markedTowerPhysicalChildSlots frame) none := by
  rw [markedTowerActualRSortedPairedChildren,marked_tower_refined_children_sorted_pairs_ENTIRE_inputs]
  simp only [List.map_map,Function.comp_def]
  have same := (marked_tower_source_child_sort_ENTIRE_permutation _ _).mpr
    (marked_tower_actual_root_ENTIRE_child_schedule frame marks outer)
  exact same.trans (marked_tower_refined_word_sort_ENTIRE_idempotent _)

theorem marked_tower_actual_root_R_sorted_pairs_ENTIRE_rows_permutation :
    ((markedTowerActualRSortedPairedChildren vertices frame marks outer).map Prod.fst).Perm
      ((finListing (subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.length).elements.map
        (markedTowerHierarchyActualOrderedChildRow vertices frame marks)) := by
  simpa only [List.map_map,Function.comp_def,markedTowerActualRSortedPairedChildren,
    markedTowerRefinedSortedPairedChildren] using
    (List.mergeSort_perm
      ((finListing (subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.length).elements.map
        (fun i => (markedTowerHierarchyActualOrderedChildRow vertices frame marks i,
          markedTowerHierarchyActualOrderedChildInput frame marks (none : Option C) outer i)))
      (fun a b => markedTowerLevelRawChildLE a.2 b.2)).map Prod.fst

/-- The marked/unmarked physical entry choices survive the simultaneous sort. -/
theorem marked_tower_actual_root_R_sorted_pairs_ENTIRE_entry_factor :
    (((markedTowerActualRSortedPairedChildren vertices frame marks outer).map Prod.fst).map
      (fun row => ((if row.2.2 then 1 else row.1-row.2.1 : Nat) : Int))).prod=
      markedTowerActualMPhysicalChildEntryFactor vertices frame marks := by
  have same := (marked_tower_actual_root_R_sorted_pairs_ENTIRE_rows_permutation
    vertices frame marks outer).map (fun row => ((if row.2.2 then 1 else row.1-row.2.1 : Nat) : Int))
  simpa only [List.map_map,Function.comp_def,markedTowerActualMPhysicalChildEntryFactor] using
    permutation_product_integer same

theorem marked_tower_actual_root_R_sorted_rows_ENTIRE_physical_indexing
    (indexing : MarkedTowerFiniteNativeChildIndexing frame) :
    ((markedTowerActualRSortedPairedChildren vertices frame marks outer).map Prod.fst).Perm
      (markedTowerPhysicalOrderedNumericChildRows vertices frame marks indexing) := by
  let roster := subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)
  let row := fun q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q} =>
    let cell := subtypeListing vertices (fun a => frame.owner a=q.val)
    (cell.elements.length,selectionSize cell.elements (fun a => marks a.val),decide (marks (frame.entry q.val)))
  have actual := (label_iso_listing_permutation (finListing roster.elements.length) roster
    (listingLabelIso roster).symm).map row
  have indexed := (label_iso_listing_permutation
    (finListing (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) roster
    (markedTowerPhysicalNativeFatChildIndexLabels frame indexing)).map row
  have asfun : markedTowerHierarchyActualOrderedChildRow vertices frame marks =
      (fun i => row ((listingLabelIso roster).backward i)) := by
    funext i
    rfl
  refine (marked_tower_actual_root_R_sorted_pairs_ENTIRE_rows_permutation
    vertices frame marks outer).trans ?_
  exact (show (((finListing roster.elements.length).elements.map
      (markedTowerHierarchyActualOrderedChildRow vertices frame marks))).Perm (roster.elements.map row) from by
        rw [asfun]
        simpa only [List.map_map,Function.comp_def,LabelIso.symm]
          using actual).trans (show (markedTowerPhysicalOrderedNumericChildRows vertices frame marks indexing).Perm
            (roster.elements.map row) from by
              simpa only [List.map_map,Function.comp_def,markedTowerPhysicalOrderedNumericChildRows,
                markedTowerPhysicalNativeFatChildIndexLabels] using indexed).symm

theorem marked_tower_actual_root_R_sorted_rows_ENTIRE_remaining_color_pools
    (indexing : MarkedTowerFiniteNativeChildIndexing frame) (color : Bool) :
    (((markedTowerActualRSortedPairedChildren vertices frame marks outer).map Prod.fst).map
      (fun row => if color then row.2.1 else row.1-row.2.1)).sum=
      (markedTowerPhysicalLabelPool vertices frame marks color).elements.length-
        markedTowerPhysicalOwnColorCount vertices frame marks color := by
  rw [permutation_sum_nat ((marked_tower_actual_root_R_sorted_rows_ENTIRE_physical_indexing
    vertices frame marks outer indexing).map (fun row => if color then row.2.1 else row.1-row.2.1))]
  rw [←marked_tower_physical_ENTIRE_ordered_numeric_child_color_rows]
  exact marked_tower_physical_ENTIRE_ordered_child_remaining_pool_sum vertices frame marks indexing color

theorem marked_tower_actual_root_R_sorted_rows_ENTIRE_color_multinomial
    (indexing : MarkedTowerFiniteNativeChildIndexing frame) :
    markedTowerPhysicalColorMultinomialFactor vertices frame marks=
      markedTowerActualMOwnPhysicalLabelFactor vertices frame marks *
      numericSequentialMultinomial
        ((markedTowerPhysicalLabelPool vertices frame marks false).elements.length-
          markedTowerPhysicalOwnColorCount vertices frame marks false)
        (((markedTowerActualRSortedPairedChildren vertices frame marks outer).map Prod.fst).map
          (fun row => row.1-row.2.1)) *
      numericSequentialMultinomial
        ((markedTowerPhysicalLabelPool vertices frame marks true).elements.length-
          markedTowerPhysicalOwnColorCount vertices frame marks true)
        (((markedTowerActualRSortedPairedChildren vertices frame marks outer).map Prod.fst).map
          (fun row => row.2.1)) := by
  have free := marked_tower_refined_children_ENTIRE_sequential_multinomial_permutation
    ((marked_tower_actual_root_R_sorted_rows_ENTIRE_physical_indexing vertices frame marks outer indexing).map
      (fun row => row.1-row.2.1)) _
    (by simpa only [Bool.false_eq_true,ite_false] using
      marked_tower_actual_root_R_sorted_rows_ENTIRE_remaining_color_pools vertices frame marks outer indexing false)
  have marked := marked_tower_refined_children_ENTIRE_sequential_multinomial_permutation
    ((marked_tower_actual_root_R_sorted_rows_ENTIRE_physical_indexing vertices frame marks outer indexing).map
      (fun row => row.2.1)) _
    (by simpa only [ite_true] using
      marked_tower_actual_root_R_sorted_rows_ENTIRE_remaining_color_pools vertices frame marks outer indexing true)
  rw [marked_tower_physical_ENTIRE_original_child_numeric_binomial_loop_factor vertices frame marks indexing,
    markedTowerNumericOrderedChildBinomialFactor,
    ←marked_tower_physical_ENTIRE_own_plain_color_literal_sing vertices frame marks,
    ←marked_tower_physical_ENTIRE_own_mark_color_literal_sigma vertices frame marks,←free,←marked]
  unfold markedTowerActualMOwnPhysicalLabelFactor
  ac_rfl

theorem marked_tower_actual_root_R_sorted_rows_ENTIRE_physical_entry_choices :
    ((subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.map
      (fun q => markedTowerPhysicalEntryColorChoiceCount vertices frame marks q.val)).prod=
    (((markedTowerActualRSortedPairedChildren vertices frame marks outer).map Prod.fst).map
      (fun row => if row.2.2 then row.2.1 else 1)).prod *
    (((markedTowerActualRSortedPairedChildren vertices frame marks outer).map Prod.fst).map
      (fun row => if row.2.2 then 1 else row.1-row.2.1)).prod := by
  let roster := subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)
  let weight := fun row : MarkedTowerNumericChildRow => if row.2.2 then row.2.1 else row.1-row.2.1
  have enumeration := permutation_product_nat
    ((label_iso_listing_permutation (finListing roster.elements.length) roster
      (listingLabelIso roster).symm).map
      (fun q => markedTowerPhysicalEntryColorChoiceCount vertices frame marks q.val))
  have same := permutation_product_nat
    ((marked_tower_actual_root_R_sorted_pairs_ENTIRE_rows_permutation vertices frame marks outer).map weight)
  have actual : ((finListing roster.elements.length).elements.map
      (fun i => markedTowerPhysicalEntryColorChoiceCount vertices frame marks
        ((listingLabelIso roster).backward i).val)).prod=
      ((finListing roster.elements.length).elements.map
        (fun i => weight (markedTowerHierarchyActualOrderedChildRow vertices frame marks i))).prod := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro i _
    exact marked_tower_physical_ENTIRE_entry_color_choice_state_parameters vertices frame marks _
  have sorted : (roster.elements.map
      (fun q => markedTowerPhysicalEntryColorChoiceCount vertices frame marks q.val)).prod=
      (((markedTowerActualRSortedPairedChildren vertices frame marks outer).map Prod.fst).map weight).prod := by
    calc
      _ = ((finListing roster.elements.length).elements.map
          (fun i => markedTowerPhysicalEntryColorChoiceCount vertices frame marks
            ((listingLabelIso roster).backward i).val)).prod := by
        simpa only [List.map_map,Function.comp_def,LabelIso.symm] using enumeration.symm
      _ = _ := actual.trans (by simpa only [List.map_map,Function.comp_def] using same.symm)
  rw [sorted,←product_map_mul]
  apply congrArg List.prod
  apply List.map_congr_left
  intro row _
  dsimp only [weight]
  cases row.2.2 <;> simp only [Bool.false_eq_true,ite_false,ite_true,Nat.mul_one,Nat.one_mul]

noncomputable def markedTowerActualRSortedPhysicalLabelFactor : Nat :=
  markedTowerActualMOwnPhysicalLabelFactor vertices frame marks *
    markedTowerRefinedOrderedChildLabelProduct
      ((markedTowerActualRSortedPairedChildren vertices frame marks outer).map Prod.fst)
      ((markedTowerPhysicalLabelPool vertices frame marks false).elements.length-
        markedTowerPhysicalOwnColorCount vertices frame marks false)
      ((markedTowerPhysicalLabelPool vertices frame marks true).elements.length-
        markedTowerPhysicalOwnColorCount vertices frame marks true)

/-- The literal own/ordered-child label coefficients and the mixed-entry W
    factors equal the genuine independent owner/entry allocation cardinality. -/
theorem marked_tower_actual_root_R_sorted_rows_ENTIRE_independent_allocation_factor :
    (markedTowerPhysicalSlotAllocationFactor vertices frame marks : Int)=
      (markedTowerActualRSortedPhysicalLabelFactor vertices frame marks outer : Int)*
        markedTowerActualMPhysicalChildEntryFactor vertices frame marks := by
  have color := marked_tower_actual_root_R_sorted_rows_ENTIRE_color_multinomial
    vertices frame marks outer (markedTowerPhysicalActualNativeChildIndexing frame)
  have natural : markedTowerPhysicalSlotAllocationFactor vertices frame marks=
      markedTowerActualRSortedPhysicalLabelFactor vertices frame marks outer *
        (((markedTowerActualRSortedPairedChildren vertices frame marks outer).map Prod.fst).map
          (fun row => if row.2.2 then 1 else row.1-row.2.1)).prod := by
    rw [marked_tower_physical_ENTIRE_allocation_color_multinomial_fat_entries,color,
      marked_tower_actual_root_R_sorted_rows_ENTIRE_physical_entry_choices,
      markedTowerActualRSortedPhysicalLabelFactor,
      marked_tower_refined_children_ENTIRE_ordered_label_multinomials]
    ac_rfl
  have cast := congrArg (fun n : Nat => (n : Int)) natural
  rw [Int.natCast_mul,←product_map_nat_cast,
    marked_tower_actual_root_R_sorted_pairs_ENTIRE_entry_factor] at cast
  exact cast


/-- The actual source R input is derived from the paired physical roster. -/
theorem marked_tower_actual_root_R_sorted_pairs_ENTIRE_source_targets :
    (markedTowerActualRSortedPairedChildren vertices frame marks outer).map Prod.snd=
      (markedTowerOriginalRefinedROrbitKey frame.vertices (markedTowerPhysicalSingletonSlots frame marks)
        (markedTowerPhysicalChildSlots frame) outer).1.map (fun target => (target,false)) :=
  (marked_tower_actual_root_R_sorted_pairs_ENTIRE_literal_schedule vertices frame marks outer).trans
    (marked_tower_actual_root_R_ENTIRE_physical_input_exact frame.vertices
      (markedTowerPhysicalSingletonSlots frame marks) (markedTowerPhysicalChildSlots frame) outer).symm

/-- The literal R own word and sorted target input, with each entire actual
physical row moved together with its input. The original mark guard is retained. -/
noncomputable def markedTowerActualRSortedPhysicalParentDictionary
    (childW : MarkedTowerRefinedWDictionaryTable) : FiniteWeightedTable (List Nat) :=
  if ∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q then
    let key := markedTowerOriginalRefinedROrbitKey frame.vertices
      (markedTowerPhysicalSingletonSlots frame marks) (markedTowerPhysicalChildSlots frame) outer
    weightedTablePushforward (markedTowerRefinedRootDegreeMerge key.2)
      (markedTowerRefinedFixedRowChildrenFromW childW 0
        ((markedTowerActualRSortedPairedChildren vertices frame marks outer).map Prod.fst)
        (key.1.map (fun target => (target,false))) (markedTowerRefinedChildrenZero 0))
  else []

/-- Every sorted actual R row retains all independent child choices and
complete output collisions; no externally supplied sorting premise is used. -/
theorem marked_tower_actual_root_R_sorted_parent_ENTIRE_physical_dictionary
    (childW : MarkedTowerRefinedWDictionaryTable) (consume : List Nat → Int) :
    weightedTableObservation (markedTowerActualRSortedPhysicalParentDictionary vertices frame marks outer childW) consume=
      weightedTableObservation (markedTowerActualRFixedPhysicalParentDictionary vertices frame marks outer childW) consume := by
  by_cases populated : ∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q
  · rw [markedTowerActualRSortedPhysicalParentDictionary,markedTowerActualRFixedPhysicalParentDictionary,
      ite_eq_left populated,ite_eq_left populated,weighted_table_pushforward_observation,
      weighted_table_pushforward_observation,←marked_tower_actual_root_R_sorted_pairs_ENTIRE_source_targets]
    have same := marked_tower_refined_children_fixed_rows_ENTIRE_paired_permutation childW 0
      (List.mergeSort_perm
        ((finListing (subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.length).elements.map
          (fun i => (markedTowerHierarchyActualOrderedChildRow vertices frame marks i,
            markedTowerHierarchyActualOrderedChildInput frame marks none outer i)))
        (fun a b => markedTowerLevelRawChildLE a.2 b.2)) []
      (fun child => consume (markedTowerRefinedRootDegreeMerge
        (markedTowerOriginalRefinedROrbitKey frame.vertices (markedTowerPhysicalSingletonSlots frame marks)
          (markedTowerPhysicalChildSlots frame) outer).2 child))
    simpa only [marked_tower_refined_children_direct_ENTIRE_empty,List.map_map,Function.comp_def,
      markedTowerActualRSortedPairedChildren,markedTowerRefinedSortedPairedChildren] using same
  · rw [markedTowerActualRSortedPhysicalParentDictionary,markedTowerActualRFixedPhysicalParentDictionary,
      ite_eq_right populated,ite_eq_right populated]

/-- Independent physical allocation absorbs the entire mixed-entry W
multiplicity at the root, leaving exactly the actual original parent census. -/
theorem marked_tower_actual_root_R_allocated_sorted_parent_ENTIRE_original_dictionary
    (consume : List Nat → Int) :
    (markedTowerActualRSortedPhysicalLabelFactor vertices frame marks outer : Int)*
      weightedTableObservation (markedTowerActualRSortedPhysicalParentDictionary vertices frame marks outer
        markedTowerNumericMixedEntryHierarchyGraphW) consume=
      (markedTowerPhysicalSlotAllocationFactor vertices frame marks : Int)*
        weightedTableObservation (markedTowerOriginalHierarchyIndependentParentDictionary vertices frame
          (frame.entry frame.root) marks none 0 outer) (fun signature => consume signature.2.2) := by
  rw [marked_tower_actual_root_R_sorted_parent_ENTIRE_physical_dictionary,
    marked_tower_actual_root_ENTIRE_fixed_physical_parent_W,
    ←Int.mul_assoc,←marked_tower_actual_root_R_sorted_rows_ENTIRE_independent_allocation_factor]

/-- ALL actual outer graphs, weighted by their literal own/ordered-child
color coefficients and evaluated at the exact R target words. -/
noncomputable def markedTowerActualRAllocatedSortedWholePhysicalDictionary
    (childW : MarkedTowerRefinedWDictionaryTable) : FiniteWeightedTable (List Nat) :=
  weightedTableCoalesce ((levelMarkedFlatGraphListing frame.vertices frame.root
    (fun q => markedTowerPhysicalSingletonSlots frame marks q ∨ markedTowerPhysicalChildSlots frame q) none).elements.flatMap
      (fun graph => weightedTableScale (markedTowerActualRSortedPhysicalLabelFactor vertices frame marks graph : Int)
        (markedTowerActualRSortedPhysicalParentDictionary vertices frame marks graph childW)))

/-- Whole root R/child-W coefficient census after genuine physical color and
entry allocation, over ALL outer graphs and EVERY selected-word consumer. -/
theorem marked_tower_actual_root_R_allocated_sorted_ENTIRE_ALL_outer_census
    (consume : List Nat → Int) :
    weightedTableObservation (markedTowerActualRAllocatedSortedWholePhysicalDictionary vertices frame marks
      markedTowerNumericMixedEntryHierarchyGraphW) consume=
      (markedTowerPhysicalSlotAllocationFactor vertices frame marks : Int)*
        weightedTableObservation (markedTowerFiniteRootInflatableDegreeDictionary (2*vertices.elements.length) vertices frame
          (frame.entry frame.root) marks) consume := by
  rw [←marked_tower_root_ENTIRE_independent_W_inflatable_degree_contraction vertices frame (frame.entry frame.root) marks,
    markedTowerActualRAllocatedSortedWholePhysicalDictionary,markedTowerOriginalRootIndependentInflatableDegreeDictionary,
    weighted_table_coalesce_observation,weighted_table_coalesce_observation]
  have flatten {I : Type} (indices : List I) (table : I → FiniteWeightedTable (List Nat)) :
      weightedTableObservation (indices.flatMap table) consume=
        (indices.map (fun i => weightedTableObservation (table i) consume)).sum :=
    flat_map_weight_sum_integer indices table (fun entry => entry.2*consume entry.1)
  rw [flatten,flatten,←sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  rw [weighted_table_scale_observation,weighted_table_pushforward_observation]
  exact marked_tower_actual_root_R_allocated_sorted_parent_ENTIRE_original_dictionary vertices frame marks graph consume

/-- Every original profile graph and every absent/present selected-word fiber
has the exact allocated R/child-W quotient. The only displayed division is the
proved profile naming factor; the ordered numeric-row/J! regrouping is still separate. -/
theorem marked_tower_actual_root_R_allocated_sorted_ENTIRE_original_profile_divmod
    (consume : List Nat → Int) :
    let numerator := weightedTableObservation (markedTowerActualRAllocatedSortedWholePhysicalDictionary vertices frame marks
      markedTowerNumericMixedEntryHierarchyGraphW) consume
    let denominator := (markedTowerPhysicalProfileNamingFactor vertices frame marks : Int)
    numerator/denominator=
      ((markedTowerFiniteOriginalRootProfileGraphListing vertices frame marks).elements.map
        (fun graph => consume (markedTowerOriginalRootInflatableDegreeWord vertices (frame.entry frame.root) marks graph.val.val.val))).sum ∧
      numerator%denominator=0 := by
  dsimp only
  rw [marked_tower_actual_root_R_allocated_sorted_ENTIRE_ALL_outer_census,
    ←marked_tower_refined_root_ENTIRE_profile_inflatable_degree_naming_numerator]
  refine ⟨?_,Int.mul_emod_right _ _⟩
  rw [Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr (Nat.ne_of_gt
    (marked_tower_physical_ENTIRE_profile_naming_factor_positive vertices frame marks)))]
  exact marked_tower_refined_root_ENTIRE_original_profile_inflatable_degree_census vertices frame marks consume

end RootSortedAllocationRows

/-- The actual allocation-weighted sorted R/W quotient is the original
numeric histogram class, retaining the original physical header coordinates. -/
theorem marked_tower_actual_root_R_allocated_ENTIRE_numeric_histogram_divmod
    {C : Type} (vertices : FiniteListing C) (header : C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (root : frame.entry frame.root=header) (consume : List Nat → Int) :
    let numerator := weightedTableObservation (markedTowerActualRAllocatedSortedWholePhysicalDictionary vertices frame marks
      markedTowerNumericMixedEntryHierarchyGraphW) consume
    let denominator := (markedTowerPhysicalProfileNamingFactor vertices frame marks : Int)
    numerator/denominator=markedTowerOriginalRootHistogramInflatableDegreeObservation vertices header marks
      (markedTowerPhysicalProfileHistogram vertices frame marks) consume ∧ numerator%denominator=0 := by
  subst header
  let labels := markedSubtypeLabels
    (LabelIso.identity (MarkedTowerFiniteOriginalJointCoreGraphs C (frame.entry frame.root) marks))
    (fun graph => markedTowerFiniteOriginalRootNumericProfileHistogram vertices (frame.entry frame.root) marks graph=
      markedTowerPhysicalProfileHistogram vertices frame marks)
    (MarkedTowerFiniteOriginalRootProfileMember vertices frame marks)
    (fun graph => marked_tower_ENTIRE_original_root_profile_member_iff_numeric_histogram vertices frame marks graph)
  have classified := weighted_sum_relabel_integer
    (subtypeListing (markedTowerFiniteOriginalJointCoreGraphListing vertices (frame.entry frame.root) marks)
      (fun graph => markedTowerFiniteOriginalRootNumericProfileHistogram vertices (frame.entry frame.root) marks graph=
        markedTowerPhysicalProfileHistogram vertices frame marks))
    (markedTowerFiniteOriginalRootProfileGraphListing vertices frame marks) labels
    (fun graph => consume (markedTowerOriginalRootInflatableDegreeWord vertices (frame.entry frame.root) marks graph.val.val.val))
    (fun graph => consume (markedTowerOriginalRootInflatableDegreeWord vertices (frame.entry frame.root) marks graph.val.val.val))
    (fun _ => rfl)
  have counted := marked_tower_actual_root_R_allocated_sorted_ENTIRE_original_profile_divmod vertices frame marks consume
  exact ⟨counted.1.trans classified.symm,counted.2⟩

noncomputable def markedTowerActualRAllocatedNumericProfileObservation {C : Type}
    (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (profile : MarkedTowerFiniteRootNumericProfiles vertices header marks) (consume : List Nat → Int) : Int :=
  let frame := markedTowerFiniteRootNumericProfileReferenceFrame vertices header marks profile
  weightedTableObservation (markedTowerActualRAllocatedSortedWholePhysicalDictionary vertices frame marks
    markedTowerNumericMixedEntryHierarchyGraphW) consume/(markedTowerPhysicalProfileNamingFactor vertices frame marks : Int)

/-- The chosen numeric representative retains the ENTIRE original selected
output census after actual source R/child-W evaluation and physical allocation. -/
theorem marked_tower_actual_root_R_allocated_ENTIRE_numeric_profile_original_census
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (profile : MarkedTowerFiniteRootNumericProfiles vertices header marks) (consume : List Nat → Int) :
    markedTowerActualRAllocatedNumericProfileObservation vertices header marks profile consume=
      markedTowerOriginalRootHistogramInflatableDegreeObservation vertices header marks profile.val consume := by
  have counted := (marked_tower_actual_root_R_allocated_ENTIRE_numeric_histogram_divmod vertices header
    (markedTowerFiniteRootNumericProfileReferenceFrame vertices header marks profile) marks
    (marked_tower_finite_root_ENTIRE_numeric_profile_reference_header vertices header marks profile) consume).1
  rw [marked_tower_finite_root_ENTIRE_numeric_profile_reference_frame_histogram] at counted
  exact counted

/-- ALL distinct physical-profile classes evaluate EVERY original joint-core
root graph once through the actual allocated sorted R/child-W kernel.
This is an all-order original graph census, before arithmetic row regrouping. -/
theorem marked_tower_actual_root_R_allocated_ENTIRE_ALL_numeric_profiles_original_census
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (consume : List Nat → Int) :
    ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
      (fun graph => consume (markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val))).sum=
      ((markedTowerFiniteRootNumericProfilesListing vertices header marks).elements.map (fun profile =>
        markedTowerActualRAllocatedNumericProfileObservation vertices header marks profile consume)).sum := by
  rw [marked_tower_refined_root_ENTIRE_original_ALL_numeric_profile_inflatable_degree_partition]
  apply congrArg List.sum
  apply List.map_congr_left
  intro profile _
  exact (marked_tower_actual_root_R_allocated_ENTIRE_numeric_profile_original_census vertices header marks profile consume).symm

/-- Every absent/present output key of the entire original root population
has its exact actual allocated sorted R/W coefficient and original cardinality. -/
theorem marked_tower_actual_root_R_allocated_ENTIRE_ALL_numeric_profiles_original_output_fiber
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (wanted : List Nat) :
    ((markedTowerFiniteRootNumericProfilesListing vertices header marks).elements.map (fun profile =>
      markedTowerActualRAllocatedNumericProfileObservation vertices header marks profile
        (fun word => if word=wanted then 1 else 0))).sum=
      (finiteCardinality ⟨subtypeListing (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks)
        (fun graph => markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val=wanted)⟩ : Int) :=
  (marked_tower_actual_root_R_allocated_ENTIRE_ALL_numeric_profiles_original_census vertices header marks _).symm.trans
    (finite_listing_indicator_count_integer _ _)

end ReducibleFlow.Formal


/-! FR578: entire original root selected-output arithmetic sigma/J/sing census and exact complete-group J! division. -/

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

section RootArithmeticWholeOutputRows
variable {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
variable (loop : MarkedTowerNumericRootProfileLoop
  (markedTowerNumericProperColorPool vertices header marks false).elements.length
  (markedTowerNumericProperColorPool vertices header marks true).elements.length)

/-- The source root own-label factor has no fresh-return reservation. -/
def markedTowerRootArithmeticRefinedOwnFactor {plain proper : Nat}
    (row : MarkedTowerNumericRootProfileLoop plain proper) : Nat :=
  Binomial plain row.sing * Binomial proper row.sigma

/-- Actual physical own-slot names give precisely the two own factorials
multiplying the literal source root binomial choices. -/
theorem marked_tower_root_R_ENTIRE_arithmetic_own_factor_scaled :
    let frame := markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)
    markedTowerActualMOwnPhysicalLabelFactor vertices frame marks=
      (Factorial loop.sing * Factorial loop.sigma)*markedTowerRootArithmeticRefinedOwnFactor loop := by
  dsimp only
  let frame := markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)
  have root : frame.entry frame.root=header :=
    marked_tower_numeric_root_ENTIRE_physical_entry_header vertices header marks loop
  have pools (color : Bool) : (markedTowerPhysicalLabelPool vertices frame marks color).elements.length=
      (markedTowerNumericProperColorPool vertices header marks color).elements.length := by
    unfold markedTowerPhysicalLabelPool
    rw [root]
    rfl
  have own (color : Bool) : markedTowerPhysicalOwnColorCount vertices frame marks color=
      (if color then loop.sigma else loop.sing) :=
    marked_tower_numeric_root_ENTIRE_entry_shape_own_color_populations vertices header marks loop color
  unfold markedTowerActualMOwnPhysicalLabelFactor
  rw [pools false,pools true,own false,own true]
  simp only [Bool.false_eq_true,ite_false,ite_true]
  unfold markedTowerRootArithmeticRefinedOwnFactor
  ac_rfl

/-- An independent root arithmetic row uses the actual R own word, exact
sorted ts input and the whole physical child-W convolution, with the literal
own binomials and ordered-child label coefficient. No profile division is inserted. -/
noncomputable def markedTowerRootArithmeticRefinedWholeOutputRowDictionary
    (childW : MarkedTowerRefinedWDictionaryTable) : FiniteWeightedTable (List Nat) :=
  let frame := markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)
  let free := (markedTowerPhysicalLabelPool vertices frame marks false).elements.length-
    markedTowerPhysicalOwnColorCount vertices frame marks false
  let proper := (markedTowerPhysicalLabelPool vertices frame marks true).elements.length-
    markedTowerPhysicalOwnColorCount vertices frame marks true
  weightedTableCoalesce ((levelMarkedFlatGraphListing frame.vertices frame.root
    (fun q => markedTowerPhysicalSingletonSlots frame marks q ∨ markedTowerPhysicalChildSlots frame q) none).elements.flatMap
      (fun outer => weightedTableScale
        ((markedTowerRootArithmeticRefinedOwnFactor loop * markedTowerRefinedOrderedChildLabelProduct
          ((markedTowerActualRSortedPairedChildren vertices frame marks outer).map Prod.fst) free proper : Nat) : Int)
        (markedTowerActualRSortedPhysicalParentDictionary vertices frame marks outer childW)))

theorem marked_tower_root_R_ENTIRE_arithmetic_row_dictionary_scaled
    (childW : MarkedTowerRefinedWDictionaryTable) (consume : List Nat → Int) :
    let frame := markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)
    ((Factorial loop.sing * Factorial loop.sigma : Nat) : Int)*
      weightedTableObservation (markedTowerRootArithmeticRefinedWholeOutputRowDictionary vertices header marks loop childW) consume=
      weightedTableObservation (markedTowerActualRAllocatedSortedWholePhysicalDictionary vertices frame marks childW) consume := by
  dsimp only
  simp only [markedTowerRootArithmeticRefinedWholeOutputRowDictionary,markedTowerActualRAllocatedSortedWholePhysicalDictionary,
    weighted_table_coalesce_observation,weighted_table_ENTIRE_flat_map_observation]
  rw [←sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro outer _
  rw [weighted_table_scale_observation,weighted_table_scale_observation,markedTowerActualRSortedPhysicalLabelFactor,
    marked_tower_root_R_ENTIRE_arithmetic_own_factor_scaled]
  simp only [Int.natCast_mul,Int.mul_assoc]

/-- Every full original graph profile is measured directly on its selected
hierarchy-inflatable positions, retaining all signed complete-output consumers. -/
noncomputable def markedTowerRootArithmeticRefinedWholeProfileObservation
    (profile : MarkedTowerRootArithmeticProfiles
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header)))
    (consume : List Nat → Int) : Int :=
  markedTowerOriginalRootHistogramInflatableDegreeObservation vertices header marks profile.val consume

/-- Actual R/child-W evaluation of each arithmetic ordered row is the whole
original graph profile observation times its genuine repeated-row stabilizer. -/
theorem marked_tower_root_R_ENTIRE_arithmetic_row_full_output_profile
    (consume : List Nat → Int) :
    weightedTableObservation (markedTowerRootArithmeticRefinedWholeOutputRowDictionary vertices header marks loop
      markedTowerNumericMixedEntryHierarchyGraphW) consume=
      (markedTowerReturnedArithmeticRowStabilizer loop : Int)*
        markedTowerRootArithmeticRefinedWholeProfileObservation vertices header marks
          (finiteTagImageTag (fun word : MarkedTowerNumericRootProfileLoop
            (markedTowerNumericProperColorPool vertices header marks false).elements.length
            (markedTowerNumericProperColorPool vertices header marks true).elements.length =>
              markedTowerNumericRootArithmeticProfileHistogram word (decide (marks header))) loop) consume := by
  let frame := markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)
  let own := Factorial loop.sing * Factorial loop.sigma
  have root : frame.entry frame.root=header :=
    marked_tower_numeric_root_ENTIRE_physical_entry_header vertices header marks loop
  have histogram : markedTowerPhysicalProfileHistogram vertices frame marks=
      markedTowerNumericRootArithmeticProfileHistogram loop (decide (marks header)) := by
    unfold markedTowerPhysicalProfileHistogram markedTowerPhysicalSlotProfile
    rw [root]
    exact marked_tower_numeric_root_ENTIRE_arithmetic_profile_realized vertices header marks loop
  have names := marked_tower_numeric_root_ENTIRE_physical_naming_factor_arithmetic vertices header marks loop
  change markedTowerPhysicalProfileNamingFactor vertices frame marks=own*markedTowerReturnedArithmeticRowStabilizer loop at names
  have allocated : weightedTableObservation (markedTowerActualRAllocatedSortedWholePhysicalDictionary vertices frame marks
        markedTowerNumericMixedEntryHierarchyGraphW) consume=
      (markedTowerPhysicalProfileNamingFactor vertices frame marks : Int)*
        markedTowerOriginalRootHistogramInflatableDegreeObservation vertices header marks
          (markedTowerPhysicalProfileHistogram vertices frame marks) consume := by
    have divided := marked_tower_actual_root_R_allocated_ENTIRE_numeric_histogram_divmod vertices header frame marks root consume
    dsimp only at divided
    have identity := Int.mul_ediv_add_emod
      (weightedTableObservation (markedTowerActualRAllocatedSortedWholePhysicalDictionary vertices frame marks
        markedTowerNumericMixedEntryHierarchyGraphW) consume) (markedTowerPhysicalProfileNamingFactor vertices frame marks : Int)
    rw [divided.1,divided.2,Int.add_zero] at identity
    exact identity.symm
  have scaled := marked_tower_root_R_ENTIRE_arithmetic_row_dictionary_scaled vertices header marks loop
    markedTowerNumericMixedEntryHierarchyGraphW consume
  change (own : Int)*_=weightedTableObservation (markedTowerActualRAllocatedSortedWholePhysicalDictionary vertices frame marks
    markedTowerNumericMixedEntryHierarchyGraphW) consume at scaled
  rw [allocated,names,histogram] at scaled
  have scaledFinal : (own : Int)*weightedTableObservation
      (markedTowerRootArithmeticRefinedWholeOutputRowDictionary vertices header marks loop
        markedTowerNumericMixedEntryHierarchyGraphW) consume=
      (own : Int)*((markedTowerReturnedArithmeticRowStabilizer loop : Int)*
        markedTowerOriginalRootHistogramInflatableDegreeObservation vertices header marks
          (markedTowerNumericRootArithmeticProfileHistogram loop (decide (marks header))) consume) :=
    scaled.trans (by rw [Int.natCast_mul,Int.mul_assoc])
  have nonzero : (own : Int)≠0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt
    (Nat.mul_pos (factorial_positive loop.sing) (factorial_positive loop.sigma)))
  exact Int.eq_of_mul_eq_mul_left nonzero scaledFinal

end RootArithmeticWholeOutputRows

theorem marked_tower_root_R_ENTIRE_arithmetic_profile_stabilizer_weight
    {plain marks : Nat} {rootColor : Bool}
    (profile : MarkedTowerRootArithmeticProfiles plain marks rootColor) :
    ((markedTowerRootArithmeticLoopListing plain marks).elements.map (fun loop =>
      if finiteTagImageTag (fun word : MarkedTowerNumericRootProfileLoop plain marks =>
        markedTowerNumericRootArithmeticProfileHistogram word rootColor) loop=profile then
          (markedTowerReturnedArithmeticRowStabilizer loop : Int) else 0)).sum=
      (Factorial (Classical.choose profile.property).children.length : Int) := by
  have guards (loop : MarkedTowerNumericRootProfileLoop plain marks) :
      finiteTagImageTag (fun word : MarkedTowerNumericRootProfileLoop plain marks =>
        markedTowerNumericRootArithmeticProfileHistogram word rootColor) loop=profile ↔
      markedTowerNumericRootArithmeticProfileHistogram loop rootColor=
        markedTowerNumericRootArithmeticProfileHistogram (Classical.choose profile.property) rootColor :=
    ⟨fun same => (congrArg Subtype.val same).trans (Classical.choose_spec profile.property).symm,
      fun same => Subtype.ext (same.trans (Classical.choose_spec profile.property))⟩
  have changed :
      ((markedTowerRootArithmeticLoopListing plain marks).elements.map (fun loop =>
        if finiteTagImageTag (fun word : MarkedTowerNumericRootProfileLoop plain marks =>
          markedTowerNumericRootArithmeticProfileHistogram word rootColor) loop=profile then
          (markedTowerReturnedArithmeticRowStabilizer loop : Int) else 0)).sum=
      ((markedTowerRootArithmeticLoopListing plain marks).elements.map (fun loop =>
        if markedTowerNumericRootArithmeticProfileHistogram loop rootColor=
          markedTowerNumericRootArithmeticProfileHistogram (Classical.choose profile.property) rootColor then
          (markedTowerReturnedArithmeticRowStabilizer loop : Int) else 0)).sum := by
    apply congrArg List.sum
    exact List.map_congr_left (fun loop _ => ite_cond_congr (propext (guards loop)))
  refine changed.trans ((weighted_subtype_sum_integer (markedTowerRootArithmeticLoopListing plain marks)
    (fun loop => markedTowerNumericRootArithmeticProfileHistogram loop rootColor=
      markedTowerNumericRootArithmeticProfileHistogram (Classical.choose profile.property) rootColor)
    (fun loop => (markedTowerReturnedArithmeticRowStabilizer loop : Int))).symm.trans ?_)
  change ((markedTowerRootArithmeticHistogramFiberListing (Classical.choose profile.property) rootColor).elements.map
    (fun other => (markedTowerReturnedArithmeticRowStabilizer other.val : Int))).sum=_
  rw [sum_map_nat_cast]
  apply congrArg (fun n : Nat => (n : Int))
  have weights := congrArg List.sum (List.map_congr_left
    (l := (markedTowerRootArithmeticHistogramFiberListing (Classical.choose profile.property) rootColor).elements)
    (fun other _ => marked_tower_root_ENTIRE_arithmetic_row_stabilizer_histogram
      other.val (Classical.choose profile.property) rootColor other.property))
  exact weights.trans ((sum_map_constant _ _).trans
    (marked_tower_root_ENTIRE_arithmetic_histogram_fiber_scaled_count _ _))

/-- All ordered arithmetic rows of one sigma/J/sing group are accumulated
before division. Every signed value on a complete profile keeps its full J!
multiplicity, including repeated child rows. -/
theorem marked_tower_root_R_ENTIRE_arithmetic_dimension_signed_scaled
    {plain marks : Nat} (rootColor : Bool) (sigma j sing : Nat)
    (value : MarkedTowerRootArithmeticProfiles plain marks rootColor → Int)
    (term : MarkedTowerNumericRootProfileLoop plain marks → Int)
    (rowLaw : ∀ loop,term loop=(markedTowerReturnedArithmeticRowStabilizer loop : Int)*
      value (finiteTagImageTag (fun word : MarkedTowerNumericRootProfileLoop plain marks =>
        markedTowerNumericRootArithmeticProfileHistogram word rootColor) loop)) :
    ((markedTowerRootArithmeticLoopListing plain marks).elements.map (fun loop =>
      if MarkedTowerReturnedNumericDimensionSelect sigma j sing loop then term loop else 0)).sum=
    (Factorial j : Int)*
      ((markedTowerRootArithmeticProfilesListing plain marks rootColor).elements.map (fun profile =>
        if MarkedTowerReturnedNumericDimensionSelect sigma j sing (Classical.choose profile.property) then
          value profile else 0)).sum := by
  let tag := finiteTagImageTag (fun word : MarkedTowerNumericRootProfileLoop plain marks =>
    markedTowerNumericRootArithmeticProfileHistogram word rootColor)
  let select := MarkedTowerReturnedNumericDimensionSelect (plain := plain+1) (marks := marks) sigma j sing
  have invariant (first second : MarkedTowerNumericRootProfileLoop plain marks)
      (same : markedTowerNumericRootArithmeticProfileHistogram first rootColor=
        markedTowerNumericRootArithmeticProfileHistogram second rootColor) : select first ↔ select second := by
    have data := (marked_tower_root_ENTIRE_arithmetic_histogram_iff_child_row_permutation first second rootColor).mp same
    dsimp only [select,MarkedTowerReturnedNumericDimensionSelect]
    rw [data.1,data.2.1,data.2.2.length_eq]
  have rows : ∀ loop, (if select loop then term loop else 0)=
      (if select loop then (markedTowerReturnedArithmeticRowStabilizer loop : Int) else 0)*value (tag loop) := by
    intro loop
    rw [rowLaw loop]
    dsimp only [tag]
    by_cases hit : select loop <;> simp only [hit,ite_true,ite_false,Int.zero_mul]
  have grouped := (congrArg List.sum (List.map_congr_left (fun loop _ => rows loop))).trans
    (weighted_tag_grouping_integer (markedTowerRootArithmeticLoopListing plain marks).elements
      (markedTowerRootArithmeticProfilesListing plain marks rootColor) tag
      (fun loop => if select loop then (markedTowerReturnedArithmeticRowStabilizer loop : Int) else 0) value)
  refine grouped.trans ?_
  rw [←sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro profile _
  have guards (loop : MarkedTowerNumericRootProfileLoop plain marks) (same : tag loop=profile) :
      select loop ↔ select (Classical.choose profile.property) :=
    invariant loop _ ((congrArg Subtype.val same).trans (Classical.choose_spec profile.property).symm)
  by_cases selected : select (Classical.choose profile.property)
  · rw [ite_eq_left selected]
    have weights : ∀ loop, (if tag loop=profile then
        (if select loop then (markedTowerReturnedArithmeticRowStabilizer loop : Int) else 0) else 0)=
        (if tag loop=profile then (markedTowerReturnedArithmeticRowStabilizer loop : Int) else 0) := by
      intro loop
      by_cases same : tag loop=profile
      · rw [ite_eq_left same,ite_eq_left same,ite_eq_left ((guards loop same).mpr selected)]
      · rw [ite_eq_right same,ite_eq_right same]
    have summed :
        ((markedTowerRootArithmeticLoopListing plain marks).elements.map (fun loop =>
          if tag loop=profile then
            (if select loop then (markedTowerReturnedArithmeticRowStabilizer loop : Int) else 0) else 0)).sum=
          (Factorial j : Int) := by
      calc
        _ = ((markedTowerRootArithmeticLoopListing plain marks).elements.map (fun loop =>
          if tag loop=profile then (markedTowerReturnedArithmeticRowStabilizer loop : Int) else 0)).sum :=
            congrArg List.sum (List.map_congr_left (fun loop _ => weights loop))
        _ = (Factorial (Classical.choose profile.property).children.length : Int) :=
          marked_tower_root_R_ENTIRE_arithmetic_profile_stabilizer_weight profile
        _ = _ := congrArg (fun n => (Factorial n : Int)) selected.2.1
    refine Eq.trans ?_ (congrArg (fun z : Int => z*value profile) summed)
    apply congrArg (fun z : Int => z*value profile)
    apply congrArg List.sum
    apply List.map_congr_left
    intro loop _
    by_cases same : tag loop=profile <;> simp only [same,ite_true,ite_false]
  · rw [ite_eq_right selected,Int.mul_zero]
    have weights : ∀ loop, (if tag loop=profile then
        (if select loop then (markedTowerReturnedArithmeticRowStabilizer loop : Int) else 0) else 0)=0 := by
      intro loop
      by_cases same : tag loop=profile
      · rw [ite_eq_left same,ite_eq_right (fun hit => selected ((guards loop same).mp hit))]
      · rw [ite_eq_right same]
    have summed :
        ((markedTowerRootArithmeticLoopListing plain marks).elements.map (fun loop =>
          if tag loop=profile then
            (if select loop then (markedTowerReturnedArithmeticRowStabilizer loop : Int) else 0) else 0)).sum=0 :=
      (congrArg List.sum (List.map_congr_left (fun loop _ => weights loop))).trans
        (sum_map_zero_integer _)
    refine Eq.trans ?_ ((congrArg (fun z : Int => z*value profile) summed).trans (Int.zero_mul _))
    apply congrArg (fun z : Int => z*value profile)
    apply congrArg List.sum
    apply List.map_congr_left
    intro loop _
    by_cases same : tag loop=profile <;> simp only [same,ite_true,ite_false]




section RootArithmeticWholeOutputDimensionGroups
variable {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)

/-- ALL ordered arithmetic rows of a sigma/J/sing group, accumulating every
actual complete output before the source's single group division. -/
noncomputable def markedTowerRootArithmeticRefinedWholeOutputDimensionDictionary
    (sigma j sing : Nat) (childW : MarkedTowerRefinedWDictionaryTable) : FiniteWeightedTable (List Nat) :=
  weightedTableCoalesce ((markedTowerRootArithmeticLoopListing
    (markedTowerNumericProperColorPool vertices header marks false).elements.length
    (markedTowerNumericProperColorPool vertices header marks true).elements.length).elements.flatMap (fun loop =>
      if MarkedTowerReturnedNumericDimensionSelect sigma j sing loop then
        markedTowerRootArithmeticRefinedWholeOutputRowDictionary vertices header marks loop childW else []))

/-- Every exact selected-output consumer retains the full J! multiplicity
of the ENTIRE arithmetic dimension group, including repeated child rows. -/
theorem marked_tower_root_R_ENTIRE_arithmetic_full_output_dimension_scaled
    (sigma j sing : Nat) (consume : List Nat → Int) :
    weightedTableObservation (markedTowerRootArithmeticRefinedWholeOutputDimensionDictionary vertices header marks sigma j sing
      markedTowerNumericMixedEntryHierarchyGraphW) consume=
      (Factorial j : Int)*
        ((markedTowerRootArithmeticProfilesListing
          (markedTowerNumericProperColorPool vertices header marks false).elements.length
          (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header))).elements.map
          (fun profile => if MarkedTowerReturnedNumericDimensionSelect sigma j sing (Classical.choose profile.property) then
            markedTowerRootArithmeticRefinedWholeProfileObservation vertices header marks profile consume else 0)).sum := by
  have grouped := marked_tower_root_R_ENTIRE_arithmetic_dimension_signed_scaled (decide (marks header)) sigma j sing
    (fun profile => markedTowerRootArithmeticRefinedWholeProfileObservation vertices header marks profile consume)
    (fun loop => weightedTableObservation (markedTowerRootArithmeticRefinedWholeOutputRowDictionary vertices header marks loop
      markedTowerNumericMixedEntryHierarchyGraphW) consume)
    (fun loop => marked_tower_root_R_ENTIRE_arithmetic_row_full_output_profile vertices header marks loop consume)
  refine Eq.trans ?_ grouped
  simp only [markedTowerRootArithmeticRefinedWholeOutputDimensionDictionary,weighted_table_coalesce_observation,
    weighted_table_ENTIRE_flat_map_observation]
  apply congrArg List.sum
  apply List.map_congr_left
  intro loop _
  split <;> rfl

/-- The complete signed observation of each arithmetic group has the exact
quotient and zero remainder. No individual row is floor-divided. -/
theorem marked_tower_root_R_ENTIRE_arithmetic_full_output_dimension_exact_division
    (sigma j sing : Nat) (consume : List Nat → Int) :
    let numerator := weightedTableObservation (markedTowerRootArithmeticRefinedWholeOutputDimensionDictionary
      vertices header marks sigma j sing markedTowerNumericMixedEntryHierarchyGraphW) consume
    numerator/(Factorial j : Int)=
      ((markedTowerRootArithmeticProfilesListing
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header))).elements.map
        (fun profile => if MarkedTowerReturnedNumericDimensionSelect sigma j sing (Classical.choose profile.property) then
          markedTowerRootArithmeticRefinedWholeProfileObservation vertices header marks profile consume else 0)).sum ∧
      numerator%(Factorial j : Int)=0 := by
  dsimp only
  rw [marked_tower_root_R_ENTIRE_arithmetic_full_output_dimension_scaled]
  exact ⟨Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr (Nat.ne_of_gt (factorial_positive _))),Int.mul_emod_right _ _⟩

/-- Every independent arithmetic profile is an actual original graph class.
The two existing profile maps partition the entire original selected-output census. -/
theorem marked_tower_root_R_ENTIRE_arithmetic_ALL_profiles_full_output_original_graph
    (consume : List Nat → Int) :
    ((markedTowerRootArithmeticProfilesListing
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header))).elements.map
      (fun profile => markedTowerRootArithmeticRefinedWholeProfileObservation vertices header marks profile consume)).sum=
      ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
        (fun graph => consume (markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val))).sum := by
  let labels := markedTowerOriginalRootArithmeticProfileLabels vertices header marks
  have relabelled := weighted_sum_relabel_integer
    (markedTowerFiniteRootNumericProfilesListing vertices header marks)
    (markedTowerRootArithmeticProfilesListing
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header))) labels
    (fun profile => markedTowerOriginalRootHistogramInflatableDegreeObservation vertices header marks profile.val consume)
    (fun profile => markedTowerRootArithmeticRefinedWholeProfileObservation vertices header marks profile consume) (fun _ => rfl)
  exact relabelled.symm.trans
    (marked_tower_refined_root_ENTIRE_original_ALL_numeric_profile_inflatable_degree_partition vertices header marks consume).symm

end RootArithmeticWholeOutputDimensionGroups


/-- Full arithmetic sigma/J/sing census. Every group accumulates all actual
complete outputs before its proved exact J! division. -/
noncomputable def markedTowerRootArithmeticRefinedWholeOutputGroupedObservation
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (childW : MarkedTowerRefinedWDictionaryTable) (consume : List Nat → Int) : Int :=
  let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
  let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
  ((List.range (proper+1)).map (fun sigma =>
    ((List.range (plain+proper+1)).map (fun j =>
      ((List.range (plain+1)).map (fun sing =>
        weightedTableObservation (markedTowerRootArithmeticRefinedWholeOutputDimensionDictionary
          vertices header marks sigma j sing childW) consume / (Factorial j : Int))).sum)).sum)).sum

section RootArithmeticWholeOriginalGraphCensus
variable {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)

/-- The ENTIRE original joint-core root graph stock has this independent
arithmetic sigma/J/sing census for EVERY signed complete-output consumer.
Actual sorted physical outer schedules still occur inside the row dictionary;
identifying those with the literal cached R/children numerator is a separate clause. -/
theorem marked_tower_root_R_ENTIRE_arithmetic_sigma_J_sing_full_output_original_graph
    (consume : List Nat → Int) :
    ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
      (fun graph => consume (markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val))).sum=
    markedTowerRootArithmeticRefinedWholeOutputGroupedObservation vertices header marks markedTowerNumericMixedEntryHierarchyGraphW consume := by
  refine (marked_tower_root_R_ENTIRE_arithmetic_ALL_profiles_full_output_original_graph
    vertices header marks consume).symm.trans ?_
  let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
  let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
  let profiles := (markedTowerRootArithmeticProfilesListing plain proper (decide (marks header))).elements
  let weight := fun profile : MarkedTowerRootArithmeticProfiles plain proper (decide (marks header)) =>
    markedTowerRootArithmeticRefinedWholeProfileObservation vertices header marks profile consume
  have bounds : ∀ profile ∈ profiles,
      (Classical.choose profile.property).sigma<proper+1 ∧
      (Classical.choose profile.property).children.length<plain+proper+1 ∧
      (Classical.choose profile.property).sing<plain+1 := by
    intro profile _
    have bounded := marked_tower_root_ENTIRE_arithmetic_loop_bounds (Classical.choose profile.property)
    exact ⟨by omega,by omega,by omega⟩
  have first := fr564_bounded_group_integer profiles (proper+1)
    (fun profile => (Classical.choose profile.property).sigma)
    (fun profile member => (bounds profile member).1) weight
  refine first.trans ?_
  unfold markedTowerRootArithmeticRefinedWholeOutputGroupedObservation
  apply congrArg List.sum
  apply List.map_congr_left
  intro sigma sigmaMember
  have second := fr564_bounded_group_integer profiles (plain+proper+1)
    (fun profile => (Classical.choose profile.property).children.length)
    (fun profile member => (bounds profile member).2.1)
    (fun profile => if (Classical.choose profile.property).sigma=sigma then weight profile else 0)
  refine second.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro j jMember
  have third := fr564_bounded_group_integer profiles (plain+1)
    (fun profile => (Classical.choose profile.property).sing)
    (fun profile member => (bounds profile member).2.2)
    (fun profile => if (Classical.choose profile.property).children.length=j then
      if (Classical.choose profile.property).sigma=sigma then weight profile else 0 else 0)
  refine (Eq.trans ?_ third).trans ?_
  · apply congrArg List.sum
    apply List.map_congr_left
    intro profile _
    exact ite_cond_congr rfl
  · apply congrArg List.sum
    apply List.map_congr_left
    intro sing singMember
    have guards :
        (profiles.map (fun profile => if (Classical.choose profile.property).sing=sing then
          if (Classical.choose profile.property).children.length=j then
            if (Classical.choose profile.property).sigma=sigma then weight profile else 0 else 0 else 0)).sum=
        (profiles.map (fun profile => if MarkedTowerReturnedNumericDimensionSelect sigma j sing (Classical.choose profile.property) then
          weight profile else 0)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro profile _
      by_cases hs : (Classical.choose profile.property).sing=sing <;>
        by_cases hj : (Classical.choose profile.property).children.length=j <;>
        by_cases hσ : (Classical.choose profile.property).sigma=sigma <;>
        simp only [MarkedTowerReturnedNumericDimensionSelect,hs,hj,hσ,ite_true,ite_false,and_true,and_false]
    have exactGroup := marked_tower_root_R_ENTIRE_arithmetic_full_output_dimension_exact_division
      vertices header marks sigma j sing consume
    exact guards.trans exactGroup.1.symm

/-- Every complete refined output fiber, including absent keys, has the
whole arithmetic grouped count over the actual original graph population. -/
theorem marked_tower_root_R_ENTIRE_arithmetic_sigma_J_sing_full_output_original_fiber
    (wanted : List Nat) :
    markedTowerRootArithmeticRefinedWholeOutputGroupedObservation vertices header marks
      markedTowerNumericMixedEntryHierarchyGraphW (fun signature => if signature=wanted then 1 else 0)=
    (finiteCardinality ⟨subtypeListing
      (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks)
      (fun graph => markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val=wanted)⟩ : Int) :=
  (marked_tower_root_R_ENTIRE_arithmetic_sigma_J_sing_full_output_original_graph
    vertices header marks _).symm.trans
      (finite_listing_indicator_count_integer _ _)


end RootArithmeticWholeOriginalGraphCensus

end ReducibleFlow.Formal


/-! FR579: exact original root selected-output census through signed literal ordered-row iteration and complete-group J! division. -/

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Literal root raw-row guards with an arbitrary signed complete observation. -/
noncomputable def markedTowerRootArithmeticSignedRawWeight (plain marks : Nat)
    (term : MarkedTowerNumericRootProfileLoop plain marks → Int)
    (code : Nat×Nat×List MarkedTowerNumericChildRow) : Int :=
  if valid : MarkedTowerRootArithmeticLoopCandidateValid plain marks code then
    term (markedTowerRootArithmeticLoopFromRaw ⟨code,valid⟩) else 0

noncomputable def markedTowerRootArithmeticSignedDimensionWeight (plain marks sigma j sing : Nat)
    (term : MarkedTowerNumericRootProfileLoop plain marks → Int) : Int :=
  ((markedTowerRootArithmeticLoopListing plain marks).elements.map (fun loop =>
    if MarkedTowerReturnedNumericDimensionSelect sigma j sing loop then term loop else 0)).sum

noncomputable def markedTowerRootArithmeticSignedOrderedRowWeight (plain marks sigma j sing : Nat)
    (term : MarkedTowerNumericRootProfileLoop plain marks → Int) : Int :=
  ((fixedWordCandidates (markedTowerReturnedArithmeticChildCandidates plain marks) j).map (fun rows =>
    markedTowerRootArithmeticSignedRawWeight plain marks term (sing,sigma,rows))).sum

/-- Reuse the exact original natural-weight literal row enumeration twice,
for the positive and negative parts. Every signed observation consequently keeps
all candidate guards, repeated rows and whole outputs through literal iteration. -/
theorem marked_tower_root_R_ENTIRE_signed_dimension_literal_ordered_rows
    (plain marks sigma j sing : Nat) (term : MarkedTowerNumericRootProfileLoop plain marks → Int)
    (sigmaBound : sigma<marks+1) (arityBound : j<plain+marks+1) (singBound : sing<plain+1) :
    markedTowerRootArithmeticSignedDimensionWeight plain marks sigma j sing term=
      markedTowerRootArithmeticSignedOrderedRowWeight plain marks sigma j sing term := by
  let positive := fun loop => (term loop).toNat
  let negative := fun loop => (-term loop).toNat
  have first := fr503_root_dimension_literal_rows plain marks sigma j sing positive sigmaBound arityBound singBound
  have second := fr503_root_dimension_literal_rows plain marks sigma j sing negative sigmaBound arityBound singBound
  have signedSum {A : Type} (rows : List A) (value : A → Int) (pos neg : A → Nat)
      (same : ∀ a,value a=(pos a : Int)-(neg a : Int)) :
      (rows.map value).sum=((rows.map pos).sum : Int)-((rows.map neg).sum : Int) := by
    calc
      _=(rows.map (fun a => (pos a : Int)+ -(neg a : Int))).sum :=
        congrArg List.sum (List.map_congr_left (fun a _ => (same a).trans Int.sub_eq_add_neg))
      _=(rows.map (fun a => (pos a : Int))).sum-(rows.map (fun a => (neg a : Int))).sum := by
        rw [sum_map_add_integer,sum_map_neg_integer]
        rfl
      _=_ := by rw [sum_map_nat_cast,sum_map_nat_cast]
  have dimension : markedTowerRootArithmeticSignedDimensionWeight plain marks sigma j sing term=
      (((markedTowerRootArithmeticLoopListing plain marks).elements.map (fun loop =>
        if MarkedTowerReturnedNumericDimensionSelect sigma j sing loop then positive loop else 0)).sum : Int)-
      (((markedTowerRootArithmeticLoopListing plain marks).elements.map (fun loop =>
        if MarkedTowerReturnedNumericDimensionSelect sigma j sing loop then negative loop else 0)).sum : Int) := by
    apply signedSum
    intro loop
    by_cases selected : MarkedTowerReturnedNumericDimensionSelect sigma j sing loop
    · simp only [ite_eq_left selected]
      exact (Int.toNat_sub_toNat_neg (term loop)).symm
    · simp only [ite_eq_right selected,Int.natCast_zero,Int.sub_zero]
  have raw : markedTowerRootArithmeticSignedOrderedRowWeight plain marks sigma j sing term=
      (((fixedWordCandidates (markedTowerReturnedArithmeticChildCandidates plain marks) j).map (fun rows =>
        fr503_root_raw_weight plain marks positive (sing,sigma,rows))).sum : Int)-
      (((fixedWordCandidates (markedTowerReturnedArithmeticChildCandidates plain marks) j).map (fun rows =>
        fr503_root_raw_weight plain marks negative (sing,sigma,rows))).sum : Int) := by
    apply signedSum
    intro rows
    unfold markedTowerRootArithmeticSignedRawWeight
    unfold fr503_root_raw_weight
    by_cases valid : MarkedTowerRootArithmeticLoopCandidateValid plain marks (sing,sigma,rows)
    · rw [dite_eq_left valid,dite_eq_left valid,dite_eq_left valid]
      exact (Int.toNat_sub_toNat_neg _).symm
    · simp only [dite_eq_right valid,Int.natCast_zero,Int.sub_zero]
  rw [first,second] at dimension
  exact dimension.trans raw.symm



section RootArithmeticLiteralWholeOutputCensus
variable {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)

/-- The full root output numerator is the literal bounded child-row
iteration with precisely the original physical-color conservation guards. -/
theorem marked_tower_root_R_ENTIRE_arithmetic_dimension_full_output_literal_rows
    (sigma j sing : Nat) (childW : MarkedTowerRefinedWDictionaryTable)
    (sigmaBound : sigma<(markedTowerNumericProperColorPool vertices header marks true).elements.length+1)
    (arityBound : j<(markedTowerNumericProperColorPool vertices header marks false).elements.length+
      (markedTowerNumericProperColorPool vertices header marks true).elements.length+1)
    (singBound : sing<(markedTowerNumericProperColorPool vertices header marks false).elements.length+1)
    (consume : List Nat → Int) :
    weightedTableObservation (markedTowerRootArithmeticRefinedWholeOutputDimensionDictionary
      vertices header marks sigma j sing childW) consume=
      markedTowerRootArithmeticSignedOrderedRowWeight
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length sigma j sing
        (fun loop => weightedTableObservation (markedTowerRootArithmeticRefinedWholeOutputRowDictionary
          vertices header marks loop childW) consume) := by
  refine Eq.trans ?_ (marked_tower_root_R_ENTIRE_signed_dimension_literal_ordered_rows
    _ _ sigma j sing _ sigmaBound arityBound singBound)
  simp only [markedTowerRootArithmeticRefinedWholeOutputDimensionDictionary,weighted_table_coalesce_observation,
    weighted_table_ENTIRE_flat_map_observation,markedTowerRootArithmeticSignedDimensionWeight]
  apply congrArg List.sum
  apply List.map_congr_left
  intro loop _
  split <;> rfl

/-- Complete literal bounded row and sigma/J/sing iteration, with every
full output accumulated before its one exact group J! division. -/
noncomputable def markedTowerRootArithmeticRefinedLiteralRowsGroupedObservation
    (childW : MarkedTowerRefinedWDictionaryTable) (consume : List Nat → Int) : Int :=
  let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
  let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
  ((List.range (proper+1)).map (fun sigma =>
    ((List.range (plain+proper+1)).map (fun j =>
      ((List.range (plain+1)).map (fun sing =>
        markedTowerRootArithmeticSignedOrderedRowWeight plain proper sigma j sing
          (fun loop => weightedTableObservation (markedTowerRootArithmeticRefinedWholeOutputRowDictionary
            vertices header marks loop childW) consume)/(Factorial j : Int))).sum)).sum)).sum

/-- EVERY original root graph and complete selected-word observation equals
the literal independent ordered-row census. The actual R/paired physical
schedules still occur inside each accepted raw row. -/
theorem marked_tower_root_R_ENTIRE_literal_arithmetic_rows_full_output_original_graph
    (consume : List Nat → Int) :
    ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
      (fun graph => consume (markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val))).sum=
      markedTowerRootArithmeticRefinedLiteralRowsGroupedObservation vertices header marks
        markedTowerNumericMixedEntryHierarchyGraphW consume := by
  refine (marked_tower_root_R_ENTIRE_arithmetic_sigma_J_sing_full_output_original_graph
    vertices header marks consume).trans ?_
  dsimp only [markedTowerRootArithmeticRefinedWholeOutputGroupedObservation,
    markedTowerRootArithmeticRefinedLiteralRowsGroupedObservation]
  apply congrArg List.sum
  apply List.map_congr_left
  intro sigma sigmaMember
  apply congrArg List.sum
  apply List.map_congr_left
  intro j jMember
  apply congrArg List.sum
  apply List.map_congr_left
  intro sing singMember
  exact congrArg (fun z : Int => z/(Factorial j : Int))
    (marked_tower_root_R_ENTIRE_arithmetic_dimension_full_output_literal_rows vertices header marks sigma j sing
      markedTowerNumericMixedEntryHierarchyGraphW (List.mem_range.mp sigmaMember)
      (List.mem_range.mp jMember) (List.mem_range.mp singMember) consume)

/-- The complete literal numerator, quotient and remainder are exact for
EVERY sigma/J/sing group and EVERY signed complete-output consumer. -/
theorem marked_tower_root_R_ENTIRE_literal_arithmetic_rows_full_output_group_division
    (sigma j sing : Nat)
    (sigmaBound : sigma<(markedTowerNumericProperColorPool vertices header marks true).elements.length+1)
    (arityBound : j<(markedTowerNumericProperColorPool vertices header marks false).elements.length+
      (markedTowerNumericProperColorPool vertices header marks true).elements.length+1)
    (singBound : sing<(markedTowerNumericProperColorPool vertices header marks false).elements.length+1)
    (consume : List Nat → Int) :
    let numerator := markedTowerRootArithmeticSignedOrderedRowWeight
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length sigma j sing
      (fun loop => weightedTableObservation (markedTowerRootArithmeticRefinedWholeOutputRowDictionary
        vertices header marks loop markedTowerNumericMixedEntryHierarchyGraphW) consume)
    let census := ((markedTowerRootArithmeticProfilesListing
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header))).elements.map
      (fun profile => if MarkedTowerReturnedNumericDimensionSelect sigma j sing (Classical.choose profile.property) then
        markedTowerRootArithmeticRefinedWholeProfileObservation vertices header marks profile consume else 0)).sum
    numerator=(Factorial j : Int)*census ∧ numerator/(Factorial j : Int)=census ∧ numerator%(Factorial j : Int)=0 := by
  dsimp only
  rw [←marked_tower_root_R_ENTIRE_arithmetic_dimension_full_output_literal_rows vertices header marks sigma j sing
    markedTowerNumericMixedEntryHierarchyGraphW sigmaBound arityBound singBound consume]
  exact ⟨marked_tower_root_R_ENTIRE_arithmetic_full_output_dimension_scaled vertices header marks sigma j sing consume,
    marked_tower_root_R_ENTIRE_arithmetic_full_output_dimension_exact_division vertices header marks sigma j sing consume⟩

/-- Every absent/present hierarchy-inflatable output word of the entire
original root domain has the exact literal bounded-row/group coefficient. -/
theorem marked_tower_root_R_ENTIRE_literal_arithmetic_rows_original_output_fiber
    (wanted : List Nat) :
    markedTowerRootArithmeticRefinedLiteralRowsGroupedObservation vertices header marks markedTowerNumericMixedEntryHierarchyGraphW
      (fun word => if word=wanted then 1 else 0)=
      (finiteCardinality ⟨subtypeListing (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks)
        (fun graph => markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val=wanted)⟩ : Int) :=
  (marked_tower_root_R_ENTIRE_literal_arithmetic_rows_full_output_original_graph vertices header marks _).symm.trans
    (finite_listing_indicator_count_integer _ _)

end RootArithmeticLiteralWholeOutputCensus

end ReducibleFlow.Formal


/-! FR580: independent numeric root R outer/row stock, exact dynamic guard and ENTIRE original selected-output graph census. -/

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The row and actual degree/return input are indexed together. -/
noncomputable def markedTowerActualRIndexedPairedChildren
    {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop)
    (outer : MarkedTowerPhysicalNativeOuter frame marks (none : Option frame.quotient))
    (indexing : MarkedTowerFiniteNativeChildIndexing frame) :
    List (MarkedTowerNumericChildRow × (Nat × Bool)) :=
  (finListing (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements.map
    (fun i =>
      let q := (indexing.forward i).val
      let cell := subtypeListing vertices (fun a => frame.owner a=q)
      ((cell.elements.length,selectionSize cell.elements (fun a => marks a.val),decide (marks (frame.entry q))),
        (levelActualNonReturnDegree frame.vertices outer.val (none : Option frame.quotient) q,
          levelActualReturnShot outer.val (none : Option frame.quotient) q)))

theorem marked_tower_actual_root_R_ENTIRE_indexed_pairs_permutation
    {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop)
    (outer : MarkedTowerPhysicalNativeOuter frame marks (none : Option frame.quotient))
    (indexing : MarkedTowerFiniteNativeChildIndexing frame) :
    (markedTowerActualRSortedPairedChildren vertices frame marks outer).Perm
      (markedTowerActualRIndexedPairedChildren vertices frame marks outer indexing) := by
  let roster := subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)
  let pair := fun q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q} =>
    let cell := subtypeListing vertices (fun a => frame.owner a=q.val)
    ((cell.elements.length,selectionSize cell.elements (fun a => marks a.val),decide (marks (frame.entry q.val))),
      (levelActualNonReturnDegree frame.vertices outer.val (none : Option frame.quotient) q.val,
        levelActualReturnShot outer.val (none : Option frame.quotient) q.val))
  have actual := (label_iso_listing_permutation (finListing roster.elements.length) roster
    (listingLabelIso roster).symm).map pair
  have indexed := (label_iso_listing_permutation
    (finListing (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) roster
    (markedTowerPhysicalNativeFatChildIndexLabels frame indexing)).map pair
  apply (List.mergeSort_perm _ _).trans
  apply List.Perm.trans (l₂ := roster.elements.map pair)
  · simpa only [List.map_map,Function.comp_def,LabelIso.symm,markedTowerHierarchyActualOrderedChildRow,
      markedTowerHierarchyActualOrderedChildInput,markedTowerFiniteReturnedNonReturnTargetsListing,
      selection_size_listing,levelActualNonReturnDegree,roster,pair,Option.map_none] using actual
  · exact (show (markedTowerActualRIndexedPairedChildren vertices frame marks outer indexing).Perm
        (roster.elements.map pair) from by
      simpa only [List.map_map,Function.comp_def,markedTowerActualRIndexedPairedChildren,
        markedTowerPhysicalNativeFatChildIndexLabels,pair] using indexed).symm


section ActualRootProductionSupport
variable {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (outer : MarkedTowerPhysicalNativeOuter frame marks none)

/-- Literal dynamic child-row support is exactly physical fat-cell mark
population, including the previously unguarded zero-mark profile boundary. -/
theorem marked_tower_actual_root_R_sorted_rows_ENTIRE_production_support_iff :
    let rows := (markedTowerActualRSortedPairedChildren vertices frame marks outer).map Prod.fst
    let free := (markedTowerPhysicalLabelPool vertices frame marks false).elements.length-
      markedTowerPhysicalOwnColorCount vertices frame marks false
    let proper := (markedTowerPhysicalLabelPool vertices frame marks true).elements.length-
      markedTowerPhysicalOwnColorCount vertices frame marks true
    rows∈markedTowerNumericWChildRowIteration
      (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) (free+proper) proper ↔
      ∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q := by
  dsimp only
  let rows := (markedTowerActualRSortedPairedChildren vertices frame marks outer).map Prod.fst
  let indexing := markedTowerPhysicalActualNativeChildIndexing frame
  have same := marked_tower_actual_root_R_sorted_rows_ENTIRE_physical_indexing
    vertices frame marks outer indexing
  have bounded : ∀ row∈rows,2≤row.1 ∧ row.2.1≤row.1 := by
    intro row member
    obtain ⟨i,_,eq⟩ := List.mem_map.mp (same.mem_iff.mp member)
    subst row
    let q := (indexing.forward i).val
    let cell := subtypeListing vertices (fun a => frame.owner a=q)
    obtain ⟨a,b,ha,hb,different⟩ := (indexing.forward i).property.2
    have unique : ([⟨a,ha⟩,⟨b,hb⟩] : List (SelfcoreTowerCell frame.owner q)).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,by simp⟩
      intro member
      exact different (congrArg Subtype.val (List.mem_singleton.mp member))
    have lower := unique.length_le_of_subset (fun z _ => cell.complete z)
    exact ⟨by simpa only [List.length_cons,List.length_nil] using lower,
      selection_size_bound cell.elements (fun a => marks a.val)⟩
  have length : rows.length=selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame) := by
    exact same.length_eq.trans (by simp only [markedTowerPhysicalOrderedNumericChildRows,List.length_map,fin_listing_length])
  have free := marked_tower_actual_root_R_sorted_rows_ENTIRE_remaining_color_pools
    vertices frame marks outer indexing false
  have proper := marked_tower_actual_root_R_sorted_rows_ENTIRE_remaining_color_pools
    vertices frame marks outer indexing true
  simp only [Bool.false_eq_true,ite_false,ite_true] at free proper
  have total : (rows.map (fun row => row.1)).sum=
      (markedTowerPhysicalLabelPool vertices frame marks false).elements.length-
        markedTowerPhysicalOwnColorCount vertices frame marks false+
      ((markedTowerPhysicalLabelPool vertices frame marks true).elements.length-
        markedTowerPhysicalOwnColorCount vertices frame marks true) := by
    have split : rows.map (fun row => row.1)=rows.map (fun row => (row.1-row.2.1)+row.2.1) := by
      apply List.map_congr_left
      intro row member
      have le := (bounded row member).2
      omega
    rw [split,sum_map_add_weights,free,proper]
  rw [marked_tower_numeric_W_ENTIRE_dynamic_child_rows_membership]
  constructor
  · intro supported q fat
    let roster := subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)
    let i := (listingLabelIso roster).forward ⟨q,fat⟩
    have member : markedTowerHierarchyActualOrderedChildRow vertices frame marks i∈rows :=
      (marked_tower_actual_root_R_sorted_pairs_ENTIRE_rows_permutation vertices frame marks outer).mem_iff.mpr
        (List.mem_map.mpr ⟨i,(finListing roster.elements.length).complete i,rfl⟩)
    have positive := (supported.2.2.2 _ member).2.1
    have recover := (listingLabelIso roster).left_inverse ⟨q,fat⟩
    change 0<selectionSize (subtypeListing vertices
      (fun a => frame.owner a=((listingLabelIso roster).backward i).val)).elements (fun a => marks a.val) at positive
    rw [recover] at positive
    obtain ⟨a,marked⟩ := (selection_size_positive_iff_exists
      (subtypeListing vertices (fun a => frame.owner a=q)) (fun a => marks a.val)).mp positive
    exact ⟨a.val,marked,a.property⟩
  · intro populated
    refine ⟨length,total,proper,?_⟩
    intro row member
    have guard := marked_tower_original_ENTIRE_actual_child_integer_loop_guards
      vertices frame marks indexing populated row (same.mem_iff.mp member)
    exact ⟨(bounded row member).1,by omega,(bounded row member).2⟩


end ActualRootProductionSupport


/-- The literal R quotient stock depends only on sing/sigma/J and reserves
no fresh return vertex. -/
abbrev MarkedTowerRootArithmeticOuterSlot (sing sigma j : Nat) :=
  Option (Sum (Fin sing) (Sum (Fin sigma) (Fin j)))

noncomputable def markedTowerRootArithmeticOuterSlotListing (sing sigma j : Nat) :
    FiniteListing (MarkedTowerRootArithmeticOuterSlot sing sigma j) :=
  optionListing (sumListing (finListing sing) (sumListing (finListing sigma) (finListing j)))

abbrev markedTowerRootArithmeticSingletonSlots (sing sigma j : Nat) :
    MarkedTowerRootArithmeticOuterSlot sing sigma j → Prop
  | some (.inr (.inl _)) => True
  | _ => False

abbrev markedTowerRootArithmeticChildSlots (sing sigma j : Nat) :
    MarkedTowerRootArithmeticOuterSlot sing sigma j → Prop
  | some (.inr (.inr _)) => True
  | _ => False

abbrev MarkedTowerRootArithmeticOuterGraph (sing sigma j : Nat) :=
  LevelMarkedFlatGraph (MarkedTowerRootArithmeticOuterSlot sing sigma j) none
    (fun q => markedTowerRootArithmeticSingletonSlots sing sigma j q ∨
      markedTowerRootArithmeticChildSlots sing sigma j q) none

noncomputable def markedTowerRootArithmeticOuterGraphListing (sing sigma j : Nat) :
    FiniteListing (MarkedTowerRootArithmeticOuterGraph sing sigma j) :=
  levelMarkedFlatGraphListing (markedTowerRootArithmeticOuterSlotListing sing sigma j) none
    (fun q => markedTowerRootArithmeticSingletonSlots sing sigma j q ∨ markedTowerRootArithmeticChildSlots sing sigma j q) none

section LiteralArithmeticRootR
variable {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
variable (loop : MarkedTowerNumericRootProfileLoop
  (markedTowerNumericProperColorPool vertices header marks false).elements.length
  (markedTowerNumericProperColorPool vertices header marks true).elements.length)

theorem marked_tower_root_R_ENTIRE_arithmetic_slot_colors
    (q : MarkedTowerNumericRootProfileSlot loop) :
    let frame := markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)
    let names := markedTowerNumericRootEntrySlotLabels vertices header marks loop
    (markedTowerPhysicalSingletonSlots frame marks (names.forward q) ↔
      markedTowerRootArithmeticSingletonSlots loop.sing loop.sigma loop.children.length q) ∧
    (markedTowerPhysicalChildSlots frame (names.forward q) ↔
      markedTowerRootArithmeticChildSlots loop.sing loop.sigma loop.children.length q) := by
  dsimp only
  let frame := markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)
  let names := markedTowerNumericRootEntrySlotLabels vertices header marks loop
  have fat := marked_tower_numeric_root_ENTIRE_entry_shape_fat_slots vertices header marks loop q
  have child := marked_tower_numeric_root_ENTIRE_entry_shape_child_slots vertices header marks loop q
  dsimp only at fat child
  have color := (marked_tower_numeric_root_ENTIRE_physical_entry_coordinates vertices header marks loop q).2
  have single : markedTowerPhysicalSingletonSlots frame marks (names.forward q) ↔
      names.forward q≠frame.root ∧ marks (frame.entry (names.forward q)) ∧
        ¬MarkedTowerPhysicalCellFat frame (names.forward q) := by
    constructor
    · rintro ⟨proper,⟨a,marked,owned⟩,thin⟩
      have point := marked_tower_physical_ENTIRE_thin_cell_entry_coordinate frame _ thin ⟨a,owned⟩
      exact ⟨proper,point ▸ marked,thin⟩
    · rintro ⟨proper,marked,thin⟩
      exact ⟨proper,⟨_,marked,frame.entryIn _⟩,thin⟩
  have root : names.forward q≠frame.root ↔ q≠none :=
    not_congr ⟨label_iso_injective names,congrArg names.forward⟩
  have marked : marks (frame.entry (names.forward q)) ↔
      markedTowerNumericRootProfileEntryColor loop (decide (marks header)) q=true := by
    change marks (markedTowerNumericRootPhysicalEntry vertices header marks loop q) ↔ _
    rw [←color,decide_eq_true_eq]
  rw [single,root,marked]
  constructor
  · rw [fat]
    cases q with
    | none => simp [markedTowerRootArithmeticSingletonSlots]
    | some q =>
      cases q with
      | inl i => simp [markedTowerNumericRootProfileEntryColor,markedTowerNumericRootProfileSlotToReturned,
          markedTowerNumericReturnedProfileEntryColor,markedTowerRootArithmeticSingletonSlots]
      | inr q =>
        cases q <;> simp [markedTowerNumericRootProfileEntryColor,markedTowerNumericRootProfileSlotToReturned,
          markedTowerNumericReturnedProfileEntryColor,markedTowerRootArithmeticSingletonSlots]
  · exact child.trans (by
      cases q with
      | none => simp [markedTowerRootArithmeticChildSlots]
      | some q => cases q with
        | inl i => simp [markedTowerRootArithmeticChildSlots]
        | inr q => cases q <;> simp [markedTowerRootArithmeticChildSlots])

/-- BOTH independent root outer-graph maps preserve the actual header and
all singleton/child seeds, on one common stock independent of child row values. -/
noncomputable def markedTowerRootArithmeticOuterGraphLabels :
    let frame := markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)
    LabelIso (MarkedTowerRootArithmeticOuterGraph loop.sing loop.sigma loop.children.length)
      (MarkedTowerPhysicalNativeOuter frame marks none) := by
  let frame := markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)
  let names := markedTowerNumericRootEntrySlotLabels vertices header marks loop
  exact levelMarkedFlatGraphRelabelLabels (markedTowerNumericRootProfileSlotListing loop) frame.vertices
    names none frame.root _ _ none none rfl
    (fun q => or_congr (marked_tower_root_R_ENTIRE_arithmetic_slot_colors vertices header marks loop q).1
      (marked_tower_root_R_ENTIRE_arithmetic_slot_colors vertices header marks loop q).2) rfl

/-- Literal R own/child keys survive the whole outer-graph inverse maps. -/
theorem marked_tower_root_R_ENTIRE_arithmetic_outer_R_key
    (graph : MarkedTowerRootArithmeticOuterGraph loop.sing loop.sigma loop.children.length) :
    let frame := markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)
    markedTowerOriginalRefinedROrbitKey frame.vertices (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) ((markedTowerRootArithmeticOuterGraphLabels vertices header marks loop).forward graph)=
    markedTowerOriginalRefinedROrbitKey (markedTowerNumericRootProfileSlotListing loop)
      (markedTowerRootArithmeticSingletonSlots loop.sing loop.sigma loop.children.length)
      (markedTowerRootArithmeticChildSlots loop.sing loop.sigma loop.children.length) graph := by
  dsimp only
  let frame := markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)
  let names := markedTowerNumericRootEntrySlotLabels vertices header marks loop
  have full := marked_tower_original_refined_key_ENTIRE_relabel (markedTowerNumericRootProfileSlotListing loop) frame.vertices
    names none frame.root (markedTowerRootArithmeticSingletonSlots loop.sing loop.sigma loop.children.length)
    (markedTowerRootArithmeticChildSlots loop.sing loop.sigma loop.children.length)
    (markedTowerPhysicalSingletonSlots frame marks) (markedTowerPhysicalChildSlots frame) none none rfl
    (fun q => (marked_tower_root_R_ENTIRE_arithmetic_slot_colors vertices header marks loop q).1)
    (fun q => (marked_tower_root_R_ENTIRE_arithmetic_slot_colors vertices header marks loop q).2) rfl graph
  have projected := congrArg markedTowerRefinedROrbitKey full
  rw [marked_tower_original_refined_R_ENTIRE_physical_coordinate,
    marked_tower_original_refined_R_ENTIRE_physical_coordinate] at projected
  exact projected

/-- Independent numeric rows retain their own literal edge-derived inputs. -/
noncomputable def markedTowerRootArithmeticPairedChildren
    {plain count : Nat} (arithmetic : MarkedTowerNumericRootProfileLoop plain count)
    (graph : MarkedTowerRootArithmeticOuterGraph arithmetic.sing arithmetic.sigma arithmetic.children.length) :
    List (MarkedTowerNumericChildRow × (Nat × Bool)) :=
  (finListing arithmetic.children.length).elements.map (fun i =>
    let q : MarkedTowerNumericRootProfileSlot arithmetic := some (.inr (.inr i))
    (markedTowerNumericReturnedProfileRow arithmetic i,
      (levelActualNonReturnDegree (markedTowerNumericRootProfileSlotListing arithmetic) graph.val none q,
        levelActualReturnShot graph.val none q)))

theorem marked_tower_root_R_ENTIRE_arithmetic_outer_child_input
    (graph : MarkedTowerRootArithmeticOuterGraph loop.sing loop.sigma loop.children.length)
    (i : Fin loop.children.length) :
    let frame := markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)
    let names := markedTowerNumericRootEntrySlotLabels vertices header marks loop
    let physical := (markedTowerRootArithmeticOuterGraphLabels vertices header marks loop).forward graph
    let q : MarkedTowerNumericRootProfileSlot loop := some (.inr (.inr i))
    (levelActualNonReturnDegree frame.vertices physical.val none (names.forward q),
      levelActualReturnShot physical.val none (names.forward q))=
    (levelActualNonReturnDegree (markedTowerNumericRootProfileSlotListing loop) graph.val none q,
      levelActualReturnShot graph.val none q) := by
  dsimp only
  let frame := markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)
  let names := markedTowerNumericRootEntrySlotLabels vertices header marks loop
  let q : MarkedTowerNumericRootProfileSlot loop := some (.inr (.inr i))
  have degree := level_actual_nonreturn_degree_iso (markedTowerNumericRootProfileSlotListing loop)
    frame.vertices (transportedRelationIso names graph.val) none q
  have shot := level_actual_return_shot_iso (transportedRelationIso names graph.val) none q
  exact Prod.ext degree shot

/-- Actual physical child names and the independent ordinal row stock have
both maps; EVERY entire row stays with its own physical degree/return input. -/
theorem marked_tower_root_R_ENTIRE_arithmetic_indexed_pairs
    (graph : MarkedTowerRootArithmeticOuterGraph loop.sing loop.sigma loop.children.length) :
    let frame := markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)
    let physical := (markedTowerRootArithmeticOuterGraphLabels vertices header marks loop).forward graph
    (markedTowerActualRIndexedPairedChildren vertices frame marks physical
      (markedTowerNumericRootChildIndexing vertices header marks loop)).Perm
      (markedTowerRootArithmeticPairedChildren loop graph) := by
  dsimp only
  let frame := markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)
  let physical := (markedTowerRootArithmeticOuterGraphLabels vertices header marks loop).forward graph
  let indexing := markedTowerNumericRootChildIndexing vertices header marks loop
  have count : selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)=loop.children.length :=
    marked_tower_numeric_root_ENTIRE_realized_child_count vertices header marks loop
  let read := fun i : Fin loop.children.length =>
    let q : MarkedTowerNumericRootProfileSlot loop := some (.inr (.inr i))
    (markedTowerNumericReturnedProfileRow loop i,
      (levelActualNonReturnDegree (markedTowerNumericRootProfileSlotListing loop) graph.val none q,
        levelActualReturnShot graph.val none q))
  have reindex := (label_iso_listing_permutation
    (finListing (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))
    (finListing loop.children.length) (finLabelIso count)).map read
  apply List.Perm.trans (l₂ := (finListing (selectionSize frame.vertices.elements
    (markedTowerPhysicalChildSlots frame))).elements.map (fun i => read ((finLabelIso count).forward i)))
  · apply List.Perm.of_eq
    apply List.map_congr_left
    intro i _
    let j := (finLabelIso count).forward i
    have row := marked_tower_numeric_root_ENTIRE_entry_shape_child_row_coordinates vertices header marks loop j
    have input := marked_tower_root_R_ENTIRE_arithmetic_outer_child_input vertices header marks loop graph j
    exact Prod.ext row input
  · simpa only [List.map_map,Function.comp_def,markedTowerRootArithmeticPairedChildren,read] using reindex

end LiteralArithmeticRootR


/-- Actual child-only indexings retain the complete R own word and every
physical row/input pair. The independent fat-mark guard remains explicit. -/
theorem marked_tower_actual_root_R_ENTIRE_sorted_parent_indexed_dictionary
    {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
    (outer : MarkedTowerPhysicalNativeOuter frame marks none) (indexing : MarkedTowerFiniteNativeChildIndexing frame)
    (childW : MarkedTowerRefinedWDictionaryTable) (consume : List Nat → Int) :
    weightedTableObservation (markedTowerActualRSortedPhysicalParentDictionary vertices frame marks outer childW) consume=
      if ∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q then
        weightedTableObservation (markedTowerRefinedFixedRowChildrenFromW childW 0
          ((markedTowerActualRIndexedPairedChildren vertices frame marks outer indexing).map Prod.fst)
          ((markedTowerActualRIndexedPairedChildren vertices frame marks outer indexing).map Prod.snd)
          (markedTowerRefinedChildrenZero 0))
          (fun child => consume (markedTowerRefinedRootDegreeMerge
            (markedTowerOriginalRefinedROrbitKey frame.vertices (markedTowerPhysicalSingletonSlots frame marks)
              (markedTowerPhysicalChildSlots frame) outer).2 child)) else 0 := by
  by_cases populated : ∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q
  · rw [markedTowerActualRSortedPhysicalParentDictionary,ite_eq_left populated,ite_eq_left populated,
      weighted_table_pushforward_observation,←marked_tower_actual_root_R_sorted_pairs_ENTIRE_source_targets]
    simpa only [marked_tower_refined_children_direct_ENTIRE_empty] using
      marked_tower_refined_children_fixed_rows_ENTIRE_paired_permutation childW 0
        (marked_tower_actual_root_R_ENTIRE_indexed_pairs_permutation vertices frame marks outer indexing) []
        (fun child => consume (markedTowerRefinedRootDegreeMerge
          (markedTowerOriginalRefinedROrbitKey frame.vertices (markedTowerPhysicalSingletonSlots frame marks)
            (markedTowerPhysicalChildSlots frame) outer).2 child))
  · rw [markedTowerActualRSortedPhysicalParentDictionary,ite_eq_right populated,ite_eq_right populated]
    rfl

noncomputable def markedTowerRootArithmeticOuterInputs (sing sigma j : Nat)
    (graph : MarkedTowerRootArithmeticOuterGraph sing sigma j) : List (Nat × Bool) :=
  (finListing j).elements.map (fun i =>
    let q : MarkedTowerRootArithmeticOuterSlot sing sigma j := some (.inr (.inr i))
    (levelActualNonReturnDegree (markedTowerRootArithmeticOuterSlotListing sing sigma j) graph.val none q,
      levelActualReturnShot graph.val none q))

/-- Whole fixed-row source kernel on the independent root R outer stock.
Neither a physical cell nor a canonical extraction predicate occurs in the stock. -/
noncomputable def markedTowerRootArithmeticFixedRowParentDictionary
    (sing sigma j : Nat) (rows : List MarkedTowerNumericChildRow)
    (graph : MarkedTowerRootArithmeticOuterGraph sing sigma j) (childW : MarkedTowerRefinedWDictionaryTable) :
    FiniteWeightedTable (List Nat) :=
  weightedTablePushforward (markedTowerRefinedRootDegreeMerge
    (markedTowerOriginalRefinedROrbitKey (markedTowerRootArithmeticOuterSlotListing sing sigma j)
      (markedTowerRootArithmeticSingletonSlots sing sigma j) (markedTowerRootArithmeticChildSlots sing sigma j) graph).2)
    (markedTowerRefinedFixedRowChildrenFromW childW 0 rows (markedTowerRootArithmeticOuterInputs sing sigma j graph)
      (markedTowerRefinedChildrenZero 0))

theorem marked_tower_root_R_ENTIRE_arithmetic_pair_rows
    {plain count : Nat} (arithmetic : MarkedTowerNumericRootProfileLoop plain count)
    (graph : MarkedTowerRootArithmeticOuterGraph arithmetic.sing arithmetic.sigma arithmetic.children.length) :
    (markedTowerRootArithmeticPairedChildren arithmetic graph).map Prod.fst=arithmetic.children := by
  simp only [markedTowerRootArithmeticPairedChildren,List.map_map,Function.comp_def]
  apply List.ext_getElem
  · simp only [List.length_map,fin_listing_length]
  · intro k first second
    simp only [finListing,List.getElem_map,List.getElem_finRange,Fin.val_cast,markedTowerNumericReturnedProfileRow]

section LiteralRootRRowCensus
variable {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
variable (loop : MarkedTowerNumericRootProfileLoop
  (markedTowerNumericProperColorPool vertices header marks false).elements.length
  (markedTowerNumericProperColorPool vertices header marks true).elements.length)

theorem marked_tower_root_R_ENTIRE_arithmetic_remaining_pools (color : Bool) :
    let frame := markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)
    (loop.children.map (fun row => if color then row.2.1 else row.1-row.2.1)).sum=
      (markedTowerPhysicalLabelPool vertices frame marks color).elements.length-
        markedTowerPhysicalOwnColorCount vertices frame marks color := by
  dsimp only
  let frame := markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)
  let indexing := markedTowerNumericRootChildIndexing vertices header marks loop
  have pools := marked_tower_physical_ENTIRE_ordered_child_remaining_pool_sum vertices frame marks indexing color
  rw [marked_tower_physical_ENTIRE_ordered_numeric_child_color_rows,
    marked_tower_numeric_root_ENTIRE_original_ordered_child_rows] at pools
  exact pools

/-- The exact production iterator guard on the independently indexed rows
is derived from the original physical mark condition, including zero-mark rows. -/
theorem marked_tower_root_R_ENTIRE_arithmetic_physical_guard_iff_dynamic
    (outer : MarkedTowerPhysicalNativeOuter
      (markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)) marks none) :
    let frame := markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)
    let free := (loop.children.map (fun row => row.1-row.2.1)).sum
    let proper := (loop.children.map (fun row => row.2.1)).sum
    (∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q) ↔
      loop.children∈markedTowerNumericWChildRowIteration loop.children.length (free+proper) proper := by
  dsimp only
  let frame := markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)
  have perm := marked_tower_actual_root_R_sorted_rows_ENTIRE_physical_indexing vertices frame marks outer
    (markedTowerNumericRootChildIndexing vertices header marks loop)
  rw [marked_tower_numeric_root_ENTIRE_original_ordered_child_rows] at perm
  have support := marked_tower_actual_root_R_sorted_rows_ENTIRE_production_support_iff vertices frame marks outer
  dsimp only at support
  have order := marked_tower_refined_children_ENTIRE_dynamic_rows_permutation perm
    (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))
    ((markedTowerPhysicalLabelPool vertices frame marks false).elements.length-
      markedTowerPhysicalOwnColorCount vertices frame marks false+
      ((markedTowerPhysicalLabelPool vertices frame marks true).elements.length-
        markedTowerPhysicalOwnColorCount vertices frame marks true))
    ((markedTowerPhysicalLabelPool vertices frame marks true).elements.length-
      markedTowerPhysicalOwnColorCount vertices frame marks true)
  rw [←marked_tower_root_R_ENTIRE_arithmetic_remaining_pools vertices header marks loop false,
    ←marked_tower_root_R_ENTIRE_arithmetic_remaining_pools vertices header marks loop true,
    marked_tower_numeric_root_ENTIRE_realized_child_count] at order support
  simpa only [Bool.false_eq_true,ite_false,ite_true] using support.symm.trans order

/-- Both independent root graph/row maps remove all physical quotient names
and simultaneous sorting. Exact dynamic support is the actual physical core guard. -/
theorem marked_tower_root_R_ENTIRE_arithmetic_sorted_parent_literal_rows
    (graph : MarkedTowerRootArithmeticOuterGraph loop.sing loop.sigma loop.children.length)
    (childW : MarkedTowerRefinedWDictionaryTable) (consume : List Nat → Int) :
    let frame := markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)
    let physical := (markedTowerRootArithmeticOuterGraphLabels vertices header marks loop).forward graph
    let free := (loop.children.map (fun row => row.1-row.2.1)).sum
    let proper := (loop.children.map (fun row => row.2.1)).sum
    weightedTableObservation (markedTowerActualRSortedPhysicalParentDictionary vertices frame marks physical childW) consume=
      if loop.children∈markedTowerNumericWChildRowIteration loop.children.length (free+proper) proper then
        weightedTableObservation (markedTowerRootArithmeticFixedRowParentDictionary
          loop.sing loop.sigma loop.children.length loop.children graph childW) consume else 0 := by
  dsimp only
  let frame := markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)
  let physical := (markedTowerRootArithmeticOuterGraphLabels vertices header marks loop).forward graph
  let indexing := markedTowerNumericRootChildIndexing vertices header marks loop
  have guard := marked_tower_root_R_ENTIRE_arithmetic_physical_guard_iff_dynamic vertices header marks loop physical
  dsimp only at guard
  rw [marked_tower_actual_root_R_ENTIRE_sorted_parent_indexed_dictionary vertices frame marks physical indexing,
    marked_tower_root_R_ENTIRE_arithmetic_outer_R_key vertices header marks loop]
  by_cases populated : ∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q
  · rw [ite_eq_left populated,ite_eq_left (guard.mp populated),markedTowerRootArithmeticFixedRowParentDictionary,
      weighted_table_pushforward_observation]
    have joined := marked_tower_refined_children_fixed_rows_ENTIRE_paired_permutation childW 0
      (marked_tower_root_R_ENTIRE_arithmetic_indexed_pairs vertices header marks loop graph) []
      (fun child => consume (markedTowerRefinedRootDegreeMerge
        (markedTowerOriginalRefinedROrbitKey (markedTowerNumericRootProfileSlotListing loop)
          (markedTowerRootArithmeticSingletonSlots loop.sing loop.sigma loop.children.length)
          (markedTowerRootArithmeticChildSlots loop.sing loop.sigma loop.children.length) graph).2 child))
    rw [marked_tower_refined_children_direct_ENTIRE_empty,marked_tower_root_R_ENTIRE_arithmetic_pair_rows] at joined
    simpa only [markedTowerRootArithmeticPairedChildren,List.map_map,Function.comp_def,
      markedTowerRootArithmeticOuterInputs,markedTowerNumericRootProfileSlotListing,markedTowerRootArithmeticOuterSlotListing] using joined
  · rw [ite_eq_right populated,ite_eq_right (fun supported => populated (guard.mpr supported))]

end LiteralRootRRowCensus


/-- An independent integer row word uses one common R graph stock depending
only on sing/sigma/J, the literal own binomials and whole child-W source kernel. -/
noncomputable def markedTowerRootArithmeticIndependentRowObservation
    (plain proper sigma sing : Nat) (rows : List MarkedTowerNumericChildRow)
    (childW : MarkedTowerRefinedWDictionaryTable) (consume : List Nat → Int) : Int :=
  let free := (rows.map (fun row => row.1-row.2.1)).sum
  let marked := (rows.map (fun row => row.2.1)).sum
  if rows∈markedTowerNumericWChildRowIteration rows.length (free+marked) marked then
    ((Binomial plain sing * Binomial proper sigma * markedTowerRefinedOrderedChildLabelProduct rows free marked : Nat) : Int)*
      ((markedTowerRootArithmeticOuterGraphListing sing sigma rows.length).elements.map (fun graph =>
        weightedTableObservation (markedTowerRootArithmeticFixedRowParentDictionary
          sing sigma rows.length rows graph childW) consume)).sum else 0

section RootIndependentRowOuterCensus
variable {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
variable (loop : MarkedTowerNumericRootProfileLoop
  (markedTowerNumericProperColorPool vertices header marks false).elements.length
  (markedTowerNumericProperColorPool vertices header marks true).elements.length)

/-- The ENTIRE actual arithmetic row has an independent literal R outer
stock. BOTH graph/row maps retain all source subsets, complete outputs and
repeated occurrences; physical cells and simultaneous sorting have disappeared. -/
theorem marked_tower_root_R_ENTIRE_arithmetic_row_literal_outer_census
    (childW : MarkedTowerRefinedWDictionaryTable) (consume : List Nat → Int) :
    weightedTableObservation (markedTowerRootArithmeticRefinedWholeOutputRowDictionary vertices header marks loop childW) consume=
      markedTowerRootArithmeticIndependentRowObservation
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length loop.sigma loop.sing loop.children childW consume := by
  let frame := markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)
  let indexing := markedTowerNumericRootChildIndexing vertices header marks loop
  let free := (loop.children.map (fun row => row.1-row.2.1)).sum
  let proper := (loop.children.map (fun row => row.2.1)).sum
  let supported := loop.children∈markedTowerNumericWChildRowIteration loop.children.length (free+proper) proper
  let coefficient := ((markedTowerRootArithmeticRefinedOwnFactor loop *
    markedTowerRefinedOrderedChildLabelProduct loop.children free proper : Nat) : Int)
  let physicalWeight := fun (outer : MarkedTowerPhysicalNativeOuter frame marks none) =>
    ((markedTowerRootArithmeticRefinedOwnFactor loop *
      markedTowerRefinedOrderedChildLabelProduct
        ((markedTowerActualRSortedPairedChildren vertices frame marks outer).map Prod.fst)
        ((markedTowerPhysicalLabelPool vertices frame marks false).elements.length-
          markedTowerPhysicalOwnColorCount vertices frame marks false)
        ((markedTowerPhysicalLabelPool vertices frame marks true).elements.length-
          markedTowerPhysicalOwnColorCount vertices frame marks true) : Nat) : Int)*
      weightedTableObservation (markedTowerActualRSortedPhysicalParentDictionary vertices frame marks outer childW) consume
  let canonicalWeight := fun (graph : MarkedTowerRootArithmeticOuterGraph loop.sing loop.sigma loop.children.length) =>
    if supported then coefficient*weightedTableObservation (markedTowerRootArithmeticFixedRowParentDictionary
      loop.sing loop.sigma loop.children.length loop.children graph childW) consume else 0
  have poolFree : free=(markedTowerPhysicalLabelPool vertices frame marks false).elements.length-
      markedTowerPhysicalOwnColorCount vertices frame marks false :=
    marked_tower_root_R_ENTIRE_arithmetic_remaining_pools vertices header marks loop false
  have poolProper : proper=(markedTowerPhysicalLabelPool vertices frame marks true).elements.length-
      markedTowerPhysicalOwnColorCount vertices frame marks true :=
    marked_tower_root_R_ENTIRE_arithmetic_remaining_pools vertices header marks loop true
  have transported (graph : MarkedTowerRootArithmeticOuterGraph loop.sing loop.sigma loop.children.length) :
      physicalWeight ((markedTowerRootArithmeticOuterGraphLabels vertices header marks loop).forward graph)=canonicalWeight graph := by
    let physical := (markedTowerRootArithmeticOuterGraphLabels vertices header marks loop).forward graph
    have perm := marked_tower_actual_root_R_sorted_rows_ENTIRE_physical_indexing vertices frame marks physical indexing
    rw [marked_tower_numeric_root_ENTIRE_original_ordered_child_rows] at perm
    have plainSum := (permutation_sum_nat (perm.map (fun row => row.1-row.2.1))).trans poolFree
    have markSum := (permutation_sum_nat (perm.map (fun row => row.2.1))).trans poolProper
    have factors := marked_tower_refined_children_ENTIRE_ordered_label_permutation perm _ _ plainSum markSum
    dsimp only [physicalWeight,canonicalWeight]
    rw [factors,←poolFree,←poolProper,
      marked_tower_root_R_ENTIRE_arithmetic_sorted_parent_literal_rows vertices header marks loop graph childW consume]
    by_cases hit : supported
    · rw [ite_eq_left hit,ite_eq_left hit]
    · rw [ite_eq_right hit,ite_eq_right hit,Int.mul_zero]
  have collapsed : weightedTableObservation (markedTowerRootArithmeticRefinedWholeOutputRowDictionary
      vertices header marks loop childW) consume=
      ((levelMarkedFlatGraphListing frame.vertices frame.root
        (fun q => markedTowerPhysicalSingletonSlots frame marks q ∨ markedTowerPhysicalChildSlots frame q) none).elements.map
        physicalWeight).sum := by
    simp only [markedTowerRootArithmeticRefinedWholeOutputRowDictionary,weighted_table_coalesce_observation,
      weighted_table_ENTIRE_flat_map_observation,weighted_table_scale_observation]
    rfl
  have relabelled := weighted_sum_relabel_integer
    (markedTowerRootArithmeticOuterGraphListing loop.sing loop.sigma loop.children.length)
    (levelMarkedFlatGraphListing frame.vertices frame.root
      (fun q => markedTowerPhysicalSingletonSlots frame marks q ∨ markedTowerPhysicalChildSlots frame q) none)
    (markedTowerRootArithmeticOuterGraphLabels vertices header marks loop) canonicalWeight physicalWeight
    (fun graph => (transported graph).symm)
  refine collapsed.trans (relabelled.symm.trans ?_)
  unfold markedTowerRootArithmeticIndependentRowObservation
  by_cases hit : supported
  · dsimp only [supported,free,proper] at hit
    simp only [canonicalWeight,supported,free,proper,ite_eq_left hit]
    rw [sum_map_mul_left_integer]
    rfl
  · dsimp only [supported,free,proper] at hit
    simp only [canonicalWeight,supported,free,proper,ite_eq_right hit]
    exact sum_map_zero_integer _

end RootIndependentRowOuterCensus


noncomputable def markedTowerRootArithmeticIndependentRawObservation
    (plain proper : Nat) (childW : MarkedTowerRefinedWDictionaryTable) (consume : List Nat → Int)
    (code : Nat×Nat×List MarkedTowerNumericChildRow) : Int :=
  if MarkedTowerRootArithmeticLoopCandidateValid plain proper code then
    markedTowerRootArithmeticIndependentRowObservation plain proper code.2.1 code.1 code.2.2 childW consume else 0

noncomputable def markedTowerRootArithmeticIndependentOrderedRowObservation
    (plain proper sigma j sing : Nat) (childW : MarkedTowerRefinedWDictionaryTable) (consume : List Nat → Int) : Int :=
  ((fixedWordCandidates (markedTowerReturnedArithmeticChildCandidates plain proper) j).map (fun rows =>
    markedTowerRootArithmeticIndependentRawObservation plain proper childW consume (sing,sigma,rows))).sum

/-- An entirely numeric root observation, with independent row words and a
common R outer stock. Physical label frames and extraction predicates are absent. -/
noncomputable def markedTowerRootArithmeticIndependentGroupedObservation
    (plain proper : Nat) (childW : MarkedTowerRefinedWDictionaryTable) (consume : List Nat → Int) : Int :=
  ((List.range (proper+1)).map (fun sigma =>
    ((List.range (plain+proper+1)).map (fun j =>
      ((List.range (plain+1)).map (fun sing =>
        markedTowerRootArithmeticIndependentOrderedRowObservation plain proper sigma j sing childW consume /
          (Factorial j : Int))).sum)).sum)).sum

section RootIndependentWholeOriginalCensus
variable {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)

/-- Both raw-row descriptions retain every original color and entry guard. -/
theorem marked_tower_root_R_ENTIRE_literal_raw_independent_outer_observation
    (childW : MarkedTowerRefinedWDictionaryTable) (consume : List Nat → Int)
    (code : Nat×Nat×List MarkedTowerNumericChildRow) :
    markedTowerRootArithmeticSignedRawWeight
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length
      (fun loop => weightedTableObservation
        (markedTowerRootArithmeticRefinedWholeOutputRowDictionary vertices header marks loop childW) consume) code=
    markedTowerRootArithmeticIndependentRawObservation
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length childW consume code := by
  unfold markedTowerRootArithmeticSignedRawWeight markedTowerRootArithmeticIndependentRawObservation
  split
  · exact marked_tower_root_R_ENTIRE_arithmetic_row_literal_outer_census vertices header marks _ childW consume
  · rfl

theorem marked_tower_root_R_ENTIRE_literal_ordered_independent_outer_observation
    (sigma j sing : Nat) (childW : MarkedTowerRefinedWDictionaryTable) (consume : List Nat → Int) :
    markedTowerRootArithmeticSignedOrderedRowWeight
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length sigma j sing
      (fun loop => weightedTableObservation
        (markedTowerRootArithmeticRefinedWholeOutputRowDictionary vertices header marks loop childW) consume)=
    markedTowerRootArithmeticIndependentOrderedRowObservation
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length sigma j sing childW consume := by
  unfold markedTowerRootArithmeticSignedOrderedRowWeight markedTowerRootArithmeticIndependentOrderedRowObservation
  apply congrArg List.sum
  apply List.map_congr_left
  intro rows _
  exact marked_tower_root_R_ENTIRE_literal_raw_independent_outer_observation vertices header marks childW consume _

/-- EVERY original root graph is counted once by the fully independent
numeric row/R outer stock, at every order and every selected-output consumer. -/
theorem marked_tower_root_R_ENTIRE_independent_rows_outer_original_graph_census
    (consume : List Nat → Int) :
    ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
      (fun graph => consume (markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val))).sum=
    markedTowerRootArithmeticIndependentGroupedObservation
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length markedTowerNumericMixedEntryHierarchyGraphW consume := by
  refine (marked_tower_root_R_ENTIRE_literal_arithmetic_rows_full_output_original_graph vertices header marks consume).trans ?_
  unfold markedTowerRootArithmeticRefinedLiteralRowsGroupedObservation markedTowerRootArithmeticIndependentGroupedObservation
  apply congrArg List.sum
  apply List.map_congr_left
  intro sigma _
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  apply congrArg List.sum
  apply List.map_congr_left
  intro sing _
  exact congrArg (fun z : Int => z/(Factorial j : Int))
    (marked_tower_root_R_ENTIRE_literal_ordered_independent_outer_observation vertices header marks sigma j sing
      markedTowerNumericMixedEntryHierarchyGraphW consume)

/-- Exact full-group J! numerator/quotient/remainder on the independent
numeric stock, retaining every original graph and complete output class. -/
theorem marked_tower_root_R_ENTIRE_independent_rows_outer_original_group_division
    (sigma j sing : Nat)
    (sigmaBound : sigma<(markedTowerNumericProperColorPool vertices header marks true).elements.length+1)
    (arityBound : j<(markedTowerNumericProperColorPool vertices header marks false).elements.length+
      (markedTowerNumericProperColorPool vertices header marks true).elements.length+1)
    (singBound : sing<(markedTowerNumericProperColorPool vertices header marks false).elements.length+1)
    (consume : List Nat → Int) :
    let numerator := markedTowerRootArithmeticIndependentOrderedRowObservation
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length sigma j sing
      markedTowerNumericMixedEntryHierarchyGraphW consume
    let census := ((markedTowerRootArithmeticProfilesListing
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header))).elements.map
      (fun profile => if MarkedTowerReturnedNumericDimensionSelect sigma j sing (Classical.choose profile.property) then
        markedTowerRootArithmeticRefinedWholeProfileObservation vertices header marks profile consume else 0)).sum
    numerator=(Factorial j : Int)*census ∧ numerator/(Factorial j : Int)=census ∧ numerator%(Factorial j : Int)=0 := by
  have divided := marked_tower_root_R_ENTIRE_literal_arithmetic_rows_full_output_group_division vertices header marks
    sigma j sing sigmaBound arityBound singBound consume
  dsimp only at divided
  rw [marked_tower_root_R_ENTIRE_literal_ordered_independent_outer_observation] at divided
  exact divided

/-- Every absent/present hierarchy-inflatable output key has its ENTIRE
original graph cardinality under independent numeric R/ordered-child evaluation. -/
theorem marked_tower_root_R_ENTIRE_independent_rows_outer_original_output_fiber
    (wanted : List Nat) :
    markedTowerRootArithmeticIndependentGroupedObservation
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length markedTowerNumericMixedEntryHierarchyGraphW
      (fun word => if word=wanted then 1 else 0)=
    (finiteCardinality ⟨subtypeListing (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks)
      (fun graph => markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val=wanted)⟩ : Int) :=
  (marked_tower_root_R_ENTIRE_independent_rows_outer_original_graph_census vertices header marks _).symm.trans
    (finite_listing_indicator_count_integer _ _)

end RootIndependentWholeOriginalCensus

end ReducibleFlow.Formal


/-! FR581: complete cached R/whole-child root original graph census, runtime cache updates and exact group J! division. -/

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem marked_tower_root_R_ENTIRE_arithmetic_outer_slot_word (sing sigma j : Nat) :
    (markedTowerRootArithmeticOuterSlotListing sing sigma j).elements=
      [none] ++
      (finListing sing).elements.map (fun i => some (.inl i)) ++
      (finListing sigma).elements.map (fun i => some (.inr (.inl i))) ++
      (finListing j).elements.map (fun i => some (.inr (.inr i))) := by
  have optionWord {A : Type} (listing : FiniteListing A) :
      (optionListing listing).elements=none::listing.elements.map some := by
    change uniqueList (none::listing.elements.map some)=_
    apply uniqueList_eq_of_nodup
    apply List.nodup_cons.mpr
    refine ⟨by simp,?_⟩
    exact nodup_map_on listing.nodup (fun _ _ _ _ same => Option.some.inj same)
  simp only [markedTowerRootArithmeticOuterSlotListing,optionWord,sumListing,
    List.map_append,List.map_map,Function.comp_def,List.cons_append,List.nil_append,List.append_assoc]

/-- Exact dimensions and color populations of the same independent root R stock. -/
theorem marked_tower_root_R_ENTIRE_arithmetic_outer_dimensions (sing sigma j : Nat) :
    (markedTowerRootArithmeticOuterSlotListing sing sigma j).elements.length=sing+sigma+j+1 ∧
    selectionSize (markedTowerRootArithmeticOuterSlotListing sing sigma j).elements
      (markedTowerRootArithmeticSingletonSlots sing sigma j)=sigma ∧
    selectionSize (markedTowerRootArithmeticOuterSlotListing sing sigma j).elements
      (markedTowerRootArithmeticChildSlots sing sigma j)=j := by
  constructor
  · rw [marked_tower_root_R_ENTIRE_arithmetic_outer_slot_word]
    simp only [List.length_append,List.length_cons,List.length_nil,List.length_map,fin_listing_length]
    omega
  · simp only [selectionSize]
    rw [marked_tower_root_R_ENTIRE_arithmetic_outer_slot_word]
    have keep {A : Type} (xs : List A) : xs.filter (fun _ => true)=xs :=
      List.filter_eq_self.mpr (fun _ _ => rfl)
    have drop {A : Type} (xs : List A) : xs.filter (fun _ => false)=[] :=
      List.filter_eq_nil_iff.mpr (fun _ _ => Bool.false_ne_true)
    simp only [List.filter_append,List.filter_map,List.filter_cons,Function.comp_def,
      markedTowerRootArithmeticSingletonSlots,markedTowerRootArithmeticChildSlots,
      decide_true,decide_false,ite_false,Bool.false_eq_true,keep,drop,List.filter_nil,
      List.map_nil,List.length_map,List.length_nil,List.length_append,fin_listing_length,
      Nat.zero_add,Nat.add_zero]
    trivial

theorem marked_tower_root_R_ENTIRE_arithmetic_outer_colors (sing sigma j : Nat) :
    LevelSlotColorSpec (none : MarkedTowerRootArithmeticOuterSlot sing sigma j)
      (markedTowerRootArithmeticSingletonSlots sing sigma j)
      (markedTowerRootArithmeticChildSlots sing sigma j) none := by
  refine ⟨?_,?_,?_,?_⟩
  · intro q hit; cases q <;> simp_all [markedTowerRootArithmeticSingletonSlots]
  · intro q hit; cases q <;> simp_all [markedTowerRootArithmeticChildSlots]
  · intro q hit
    cases q with
    | none => cases hit
    | some q =>
      cases q with
      | inl i => cases hit
      | inr q => cases q <;> simp_all [markedTowerRootArithmeticSingletonSlots,markedTowerRootArithmeticChildSlots]
  · intro r same; cases same

/-- The unsorted actual Fin-J inputs are exactly the literal full R child word
up to its proved sort. Repeated degree/return inputs remain separate positions. -/
theorem marked_tower_root_R_ENTIRE_arithmetic_outer_child_schedule
    (sing sigma j : Nat) (graph : MarkedTowerRootArithmeticOuterGraph sing sigma j) :
    (markedTowerRootArithmeticOuterInputs sing sigma j graph).Perm
      (markedTowerFlatRefinedChildWord (markedTowerRootArithmeticOuterSlotListing sing sigma j)
        graph.val none (markedTowerRootArithmeticChildSlots sing sigma j) none) := by
  change (markedTowerRootArithmeticOuterInputs sing sigma j graph).Perm
    (markedTowerFlatRefinedChildWord (markedTowerRootArithmeticOuterSlotListing sing sigma j)
      graph.val none (markedTowerRootArithmeticChildSlots sing sigma j) none)
  unfold markedTowerFlatRefinedChildWord
  refine List.Perm.trans ?_ (List.mergeSort_perm _ _).symm
  apply List.Perm.of_eq
  unfold markedTowerRootArithmeticOuterInputs
  rw [marked_tower_root_R_ENTIRE_arithmetic_outer_slot_word]
  have keep {A : Type} (xs : List A) : xs.filter (fun _ => true)=xs :=
    List.filter_eq_self.mpr (fun _ _ => rfl)
  have drop {A : Type} (xs : List A) : xs.filter (fun _ => false)=[] :=
    List.filter_eq_nil_iff.mpr (fun _ _ => Bool.false_ne_true)
  simp only [List.filter_append,List.filter_map,List.filter_cons,Function.comp_def,
    markedTowerRootArithmeticChildSlots]
  simp only [false_and,true_and,decide_false,
    ite_false,Bool.false_eq_true,drop,List.filter_nil,List.map_nil,List.nil_append,
    List.map_map,Function.comp_def]
  rw [List.filter_eq_self.mpr (fun _ _ => decide_eq_true (by intro same; cases same))]



/-- The genuine cached R numerator is the complete independent numeric
ordered-row/root-outer census, with every own/free word and child output retained. -/
theorem marked_tower_refined_R_children_numerator_ENTIRE_literal_arithmetic_rows
    (sing sigma j size proper free : Nat) (exhaust : size=free+proper)
    (childW : MarkedTowerRefinedWDictionaryTable)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (consume : List Nat → Int) :
    weightedTableObservation (markedTowerRefinedRChildrenNumerator childW
      (sing+sigma+j+1) j sigma size proper free cache) consume=
    ((markedTowerNumericWChildRowIteration j size proper).map (fun rows =>
      (markedTowerRefinedOrderedChildLabelProduct rows free proper : Int)*
        ((markedTowerRootArithmeticOuterGraphListing sing sigma j).elements.map (fun graph =>
          weightedTableObservation (markedTowerRootArithmeticFixedRowParentDictionary
            sing sigma j rows graph childW) consume)).sum)).sum := by
  let vertices := markedTowerRootArithmeticOuterSlotListing sing sigma j
  let marks := markedTowerRootArithmeticSingletonSlots sing sigma j
  let children := markedTowerRootArithmeticChildSlots sing sigma j
  have native := marked_tower_refined_R_children_numerator_ENTIRE_physical_consumer vertices
    (marked_tower_root_R_ENTIRE_arithmetic_outer_colors sing sigma j) size proper free exhaust childW cache valid consume
  have dims := marked_tower_root_R_ENTIRE_arithmetic_outer_dimensions sing sigma j
  rw [dims.1,dims.2.1,dims.2.2] at native
  refine native.trans ?_
  have each (graph : MarkedTowerRootArithmeticOuterGraph sing sigma j) :
      weightedTableObservation (markedTowerRefinedChildrenDictionary childW 0
        (markedTowerFlatRefinedChildWord vertices graph.val none children none) size proper free)
        (fun child => consume (markedTowerRefinedRootDegreeMerge
          (markedTowerOriginalRefinedROrbitKey vertices marks children graph).2 child))=
      ((markedTowerNumericWChildRowIteration j size proper).map (fun rows =>
        (markedTowerRefinedOrderedChildLabelProduct rows free proper : Int)*
          weightedTableObservation (markedTowerRootArithmeticFixedRowParentDictionary
            sing sigma j rows graph childW) consume)).sum := by
    let inputs := markedTowerRootArithmeticOuterInputs sing sigma j graph
    have arity : inputs.length=j := by
      simp only [inputs,markedTowerRootArithmeticOuterInputs,List.length_map,fin_listing_length]
    have sorted := marked_tower_root_R_ENTIRE_arithmetic_outer_child_schedule sing sigma j graph
    refine (marked_tower_refined_children_DP_ENTIRE_input_permutation childW 0 sorted
      size proper free exhaust _).symm.trans ?_
    rw [marked_tower_refined_children_DP_ENTIRE_ordered_row_census,arity]
    simp only [markedTowerRootArithmeticFixedRowParentDictionary,weighted_table_pushforward_observation]
    rfl
  have expanded := congrArg List.sum (List.map_congr_left
    (l := (markedTowerRootArithmeticOuterGraphListing sing sigma j).elements) (fun graph _ => each graph))
  refine expanded.trans ?_
  rw [sum_map_exchange_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro rows _
  exact sum_map_mul_left_integer _ _ _

/-- Root production row observation on the common R graph stock. Both
remaining color pools and the literal unreserved own binomials are retained. -/
noncomputable def markedTowerRootProductionRowObservation
    (plain proper sigma sing : Nat) (childW : MarkedTowerRefinedWDictionaryTable)
    (rows : List MarkedTowerNumericChildRow) (consume : List Nat → Int) : Int :=
  ((Binomial plain sing*Binomial proper sigma : Nat) : Int)*
    (markedTowerRefinedOrderedChildLabelProduct rows (plain-sing) (proper-sigma) : Int)*
      ((markedTowerRootArithmeticOuterGraphListing sing sigma rows.length).elements.map (fun graph =>
        weightedTableObservation (markedTowerRootArithmeticFixedRowParentDictionary
          sing sigma rows.length rows graph childW) consume)).sum

/-- The whole dynamic row sum is precisely the cached R/children numerator,
including independent physical color choices and every complete selected output. -/
theorem marked_tower_refined_R_ENTIRE_dynamic_literal_row_sum
    (plain proper sigma sing j : Nat) (childW : MarkedTowerRefinedWDictionaryTable)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (consume : List Nat → Int) :
    ((markedTowerNumericWChildRowIteration j ((plain-sing)+(proper-sigma)) (proper-sigma)).map
      (fun rows => markedTowerRootProductionRowObservation plain proper sigma sing childW rows consume)).sum=
    ((Binomial plain sing*Binomial proper sigma : Nat) : Int)*
      weightedTableObservation (markedTowerRefinedRChildrenNumerator childW
        (sing+sigma+j+1) j sigma ((plain-sing)+(proper-sigma)) (proper-sigma) (plain-sing) cache) consume := by
  rw [marked_tower_refined_R_children_numerator_ENTIRE_literal_arithmetic_rows sing sigma j _ _ _ rfl childW cache valid consume,
    ←sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro rows member
  have length := ((marked_tower_numeric_W_ENTIRE_dynamic_child_rows_membership j _ _ rows).mp member).1
  unfold markedTowerRootProductionRowObservation
  rw [length,Int.mul_assoc]

/-- Genuine R, recursive W, child-option, lift and child-DP execution has the
same independent dynamic-row census and preserves every updated cache namespace. -/
theorem marked_tower_refined_runtime_R_ENTIRE_independent_dynamic_row_execution
    (plain proper sigma sing j : Nat) (cache : MarkedTowerRefinedRuntimeCache)
    (valid : MarkedTowerRefinedRuntimeCacheModels cache) (consume : List Nat → Int) :
    weightedTableObservation (markedTowerRefinedRuntimeRChildrenNumerator (sing+sigma+j+1) j sigma
      ((plain-sing)+(proper-sigma)) (proper-sigma) (plain-sing)
      (Binomial plain sing*Binomial proper sigma) cache).1 consume=
      ((markedTowerNumericWChildRowIteration j ((plain-sing)+(proper-sigma)) (proper-sigma)).map
        (fun rows => markedTowerRootProductionRowObservation plain proper sigma sing
          markedTowerNumericMixedEntryHierarchyGraphW rows consume)).sum ∧
    MarkedTowerRefinedRuntimeCacheModels (markedTowerRefinedRuntimeRChildrenNumerator (sing+sigma+j+1) j sigma
      ((plain-sing)+(proper-sigma)) (proper-sigma) (plain-sing)
      (Binomial plain sing*Binomial proper sigma) cache).2 := by
  have run := marked_tower_refined_runtime_R_children_numerator_ENTIRE_execution (sing+sigma+j+1) j sigma
    ((plain-sing)+(proper-sigma)) (proper-sigma) (plain-sing) (Binomial plain sing*Binomial proper sigma) cache valid
  exact ⟨(run.1 consume).trans (marked_tower_refined_R_ENTIRE_dynamic_literal_row_sum
    plain proper sigma sing j markedTowerNumericMixedEntryHierarchyGraphW cache.orbits valid.orbits consume).symm,run.2⟩


/-- One impossible marked/unmarked child entry has zero weight in the
ENTIRE fixed-row root dictionary, for every complete output consumer. -/
theorem marked_tower_root_R_ENTIRE_fixed_row_invalid_entry_zero
    (sing sigma j : Nat) (rows : List MarkedTowerNumericChildRow)
    (bad : ∃ row∈rows,¬(bitValue row.2.2≤row.2.1 ∧ row.2.1+bitValue (!row.2.2)≤row.1))
    (graph : MarkedTowerRootArithmeticOuterGraph sing sigma j) (consume : List Nat → Int) :
    weightedTableObservation (markedTowerRootArithmeticFixedRowParentDictionary
      sing sigma j rows graph markedTowerNumericMixedEntryHierarchyGraphW) consume=0 := by
  obtain ⟨row,member,invalid⟩ := bad
  have zero : ∀ observe,weightedTableObservation
      (markedTowerNumericMixedEntryHierarchyGraphW row.1 row.2.1 row.2.2 1) observe=0 := by
    intro observe
    rw [markedTowerNumericMixedEntryHierarchyGraphW,ite_eq_right invalid]
    rfl
  rw [markedTowerRootArithmeticFixedRowParentDictionary,weighted_table_pushforward_observation]
  exact marked_tower_refined_fixed_rows_ENTIRE_zero_child markedTowerNumericMixedEntryHierarchyGraphW 0 rows
    ⟨row,member,zero⟩ _ _ _

/-- Every guarded root raw word is exactly its literal production row
observation. Original conservation/entry guards and positive-fat support are retained. -/
theorem marked_tower_root_R_ENTIRE_guarded_raw_independent_row_observation
    (plain proper sigma sing : Nat) (childW : MarkedTowerRefinedWDictionaryTable)
    (rows : List MarkedTowerNumericChildRow) (consume : List Nat → Int) :
    markedTowerRootArithmeticIndependentRawObservation plain proper childW consume (sing,sigma,rows)=
      if MarkedTowerRootAcceptedOrderedRows plain proper sigma sing rows then
        markedTowerRootProductionRowObservation plain proper sigma sing childW rows consume else 0 := by
  by_cases valid : MarkedTowerRootArithmeticLoopCandidateValid plain proper (sing,sigma,rows)
  · have freeEq : (rows.map (fun row => row.1-row.2.1)).sum=plain-sing := by
      have total := valid.1
      dsimp only at total
      omega
    have markEq : (rows.map (fun row => row.2.1)).sum=proper-sigma := by
      have total := valid.2.1
      dsimp only at total
      omega
    let loop := markedTowerRootArithmeticLoopFromRaw ⟨(sing,sigma,rows),valid⟩
    have supported := marked_tower_returned_ENTIRE_guarded_rows_dynamic_support loop
    change (rows∈markedTowerNumericWChildRowIteration rows.length
      ((rows.map (fun row => row.1-row.2.1)).sum+(rows.map (fun row => row.2.1)).sum)
      (rows.map (fun row => row.2.1)).sum) ↔ ∀ row∈rows,0<row.2.1 at supported
    rw [markedTowerRootArithmeticIndependentRawObservation,ite_eq_left valid]
    by_cases positive : ∀ row∈rows,0<row.2.1
    · rw [ite_eq_left (show MarkedTowerRootAcceptedOrderedRows plain proper sigma sing rows from ⟨valid,positive⟩),
        markedTowerRootArithmeticIndependentRowObservation,ite_eq_left (supported.mpr positive),freeEq,markEq]
      simp only [markedTowerRootProductionRowObservation,Int.natCast_mul,Int.mul_assoc]
    · rw [ite_eq_right (fun accepted => positive accepted.2),markedTowerRootArithmeticIndependentRowObservation,
        ite_eq_right (fun hit => positive (supported.mp hit))]
  · rw [markedTowerRootArithmeticIndependentRawObservation,ite_eq_right valid,
      ite_eq_right (fun accepted => valid accepted.1)]

/-- A dynamically enumerated word rejected by the original root entry
conditions has zero entire output weight. Its conservation equations and
positive marks are derived from the source dynamic iteration itself. -/
theorem marked_tower_root_R_ENTIRE_dynamic_rejected_literal_row_zero
    (plain proper sigma sing j : Nat) (sigmaBound : sigma≤proper) (singBound : sing≤plain)
    (rows : List MarkedTowerNumericChildRow)
    (member : rows∈markedTowerNumericWChildRowIteration j (plain+proper-sigma-sing) (proper-sigma))
    (rejected : ¬MarkedTowerRootAcceptedOrderedRows plain proper sigma sing rows)
    (consume : List Nat → Int) :
    markedTowerRootProductionRowObservation plain proper sigma sing markedTowerNumericMixedEntryHierarchyGraphW rows consume=0 := by
  have bad : ∃ row∈rows,¬(bitValue row.2.2≤row.2.1 ∧ row.2.1+bitValue (!row.2.2)≤row.1) := by
    apply Classical.byContradiction
    intro noBad
    apply rejected
    apply marked_tower_native_root_ENTIRE_dynamic_rows_derive_acceptance plain proper sigma sing j sigmaBound singBound rows member
    intro row included
    exact Classical.byContradiction (fun invalid => noBad ⟨row,included,invalid⟩)
  have empty (graph : MarkedTowerRootArithmeticOuterGraph sing sigma rows.length) :=
    marked_tower_root_R_ENTIRE_fixed_row_invalid_entry_zero sing sigma rows.length rows bad graph consume
  simp only [markedTowerRootProductionRowObservation,empty,sum_map_zero_integer,Int.mul_zero]

/-- The ENTIRE bounded independent root row group is the genuine cached
R/children numerator, retaining every complete output and both color populations. -/
theorem marked_tower_root_R_ENTIRE_guarded_group_cached_R_numerator
    (plain proper sigma sing j : Nat) (sigmaBound : sigma≤proper) (singBound : sing≤plain)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache) (consume : List Nat → Int) :
    markedTowerRootArithmeticIndependentOrderedRowObservation plain proper sigma j sing
      markedTowerNumericMixedEntryHierarchyGraphW consume=
    ((Binomial plain sing*Binomial proper sigma : Nat) : Int)*
      weightedTableObservation (markedTowerRefinedRChildrenNumerator markedTowerNumericMixedEntryHierarchyGraphW
        (sing+sigma+j+1) j sigma ((plain-sing)+(proper-sigma)) (proper-sigma) (plain-sing) cache) consume := by
  let accepted := MarkedTowerRootAcceptedOrderedRows plain proper sigma sing
  let weight := fun rows => markedTowerRootProductionRowObservation plain proper sigma sing
    markedTowerNumericMixedEntryHierarchyGraphW rows consume
  let bounded := fixedWordCandidates (markedTowerReturnedArithmeticChildCandidates plain proper) j
  let dynamic := markedTowerNumericWChildRowIteration j ((plain-sing)+(proper-sigma)) (proper-sigma)
  have size : plain+proper-sigma-sing=(plain-sing)+(proper-sigma) := by omega
  have raw : markedTowerRootArithmeticIndependentOrderedRowObservation plain proper sigma j sing
      markedTowerNumericMixedEntryHierarchyGraphW consume=
      (bounded.map (fun rows => if accepted rows then weight rows else 0)).sum := by
    unfold markedTowerRootArithmeticIndependentOrderedRowObservation
    apply congrArg List.sum
    apply List.map_congr_left
    intro rows _
    exact marked_tower_root_R_ENTIRE_guarded_raw_independent_row_observation plain proper sigma sing _ rows consume
  have perm := marked_tower_native_root_ENTIRE_dynamic_row_stock_permutation plain proper sigma sing j
  rw [size] at perm
  have sums := permutation_sum_integer (perm.map weight)
  rw [filtered_weighted_sum_integer,filtered_weighted_sum_integer] at sums
  have unguarded : (dynamic.map (fun rows => if accepted rows then weight rows else 0)).sum=(dynamic.map weight).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro rows member
    by_cases good : accepted rows
    · exact ite_eq_left good
    · rw [ite_eq_right good]
      exact (marked_tower_root_R_ENTIRE_dynamic_rejected_literal_row_zero plain proper sigma sing j sigmaBound singBound
        rows (by simpa only [size] using member) good consume).symm
  exact raw.trans (sums.trans (unguarded.trans
    (marked_tower_refined_R_ENTIRE_dynamic_literal_row_sum plain proper sigma sing j
      markedTowerNumericMixedEntryHierarchyGraphW cache valid consume)))

/-- Genuine complete root execution equals the independent original row
numerator and preserves every cache namespace, at every warm/cold input state. -/
theorem marked_tower_root_R_ENTIRE_guarded_group_runtime_R_numerator
    (plain proper sigma sing j : Nat) (sigmaBound : sigma≤proper) (singBound : sing≤plain)
    (cache : MarkedTowerRefinedRuntimeCache) (valid : MarkedTowerRefinedRuntimeCacheModels cache)
    (consume : List Nat → Int) :
    weightedTableObservation (markedTowerRefinedRuntimeRChildrenNumerator (sing+sigma+j+1) j sigma
      ((plain-sing)+(proper-sigma)) (proper-sigma) (plain-sing) (Binomial plain sing*Binomial proper sigma) cache).1 consume=
      markedTowerRootArithmeticIndependentOrderedRowObservation plain proper sigma j sing
        markedTowerNumericMixedEntryHierarchyGraphW consume ∧
    MarkedTowerRefinedRuntimeCacheModels (markedTowerRefinedRuntimeRChildrenNumerator (sing+sigma+j+1) j sigma
      ((plain-sing)+(proper-sigma)) (proper-sigma) (plain-sing) (Binomial plain sing*Binomial proper sigma) cache).2 := by
  have run := marked_tower_refined_runtime_R_children_numerator_ENTIRE_execution (sing+sigma+j+1) j sigma
    ((plain-sing)+(proper-sigma)) (proper-sigma) (plain-sing) (Binomial plain sing*Binomial proper sigma) cache valid
  exact ⟨(run.1 consume).trans (marked_tower_root_R_ENTIRE_guarded_group_cached_R_numerator plain proper sigma sing j
    sigmaBound singBound cache.orbits valid.orbits consume).symm,run.2⟩


/-- The exact original root graph/profile census is retained by the genuine
runtime R/recursive-W group, including complete numerator, quotient, remainder
and every updated cache namespace. -/
theorem marked_tower_root_R_ENTIRE_runtime_original_group_exact_division
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (sigma j sing : Nat)
    (sigmaBound : sigma<(markedTowerNumericProperColorPool vertices header marks true).elements.length+1)
    (arityBound : j<(markedTowerNumericProperColorPool vertices header marks false).elements.length+
      (markedTowerNumericProperColorPool vertices header marks true).elements.length+1)
    (singBound : sing<(markedTowerNumericProperColorPool vertices header marks false).elements.length+1)
    (cache : MarkedTowerRefinedRuntimeCache) (valid : MarkedTowerRefinedRuntimeCacheModels cache)
    (consume : List Nat → Int) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRefinedRuntimeRChildrenNumerator (sing+sigma+j+1) j sigma
      ((plain-sing)+(proper-sigma)) (proper-sigma) (plain-sing) (Binomial plain sing*Binomial proper sigma) cache
    let numerator := weightedTableObservation run.1 consume
    let census := ((markedTowerRootArithmeticProfilesListing plain proper (decide (marks header))).elements.map
      (fun profile => if MarkedTowerReturnedNumericDimensionSelect sigma j sing (Classical.choose profile.property) then
        markedTowerRootArithmeticRefinedWholeProfileObservation vertices header marks profile consume else 0)).sum
    numerator=(Factorial j : Int)*census ∧ numerator/(Factorial j : Int)=census ∧ numerator%(Factorial j : Int)=0 ∧
      MarkedTowerRefinedRuntimeCacheModels run.2 := by
  have execution := marked_tower_root_R_ENTIRE_guarded_group_runtime_R_numerator
    (markedTowerNumericProperColorPool vertices header marks false).elements.length
    (markedTowerNumericProperColorPool vertices header marks true).elements.length sigma sing j
    (by omega) (by omega) cache valid consume
  have counted := marked_tower_root_R_ENTIRE_independent_rows_outer_original_group_division
    vertices header marks sigma j sing sigmaBound arityBound singBound consume
  dsimp only at counted ⊢
  simp only [execution.1]
  exact ⟨counted.1,counted.2.1,counted.2.2,execution.2⟩

/-- The numeric root recurrence through actual cached R/children values.
The broad derived arithmetic ranges are retained; the literal public driver's
positive-J/mark/size guards and threaded cache order remain a separate clause. -/
noncomputable def markedTowerRootCachedRGroupedObservation
    (plain proper : Nat) (cache : MarkedTowerRefinedOrbitCache) (consume : List Nat → Int) : Int :=
  ((List.range (proper+1)).map (fun sigma =>
    ((List.range (plain+proper+1)).map (fun j =>
      ((List.range (plain+1)).map (fun sing =>
        (((Binomial plain sing*Binomial proper sigma : Nat) : Int)*
          weightedTableObservation (markedTowerRefinedRChildrenNumerator markedTowerNumericMixedEntryHierarchyGraphW
            (sing+sigma+j+1) j sigma ((plain-sing)+(proper-sigma)) (proper-sigma) (plain-sing) cache) consume) /
              (Factorial j : Int))).sum)).sum)).sum

/-- EVERY original root graph and signed exact hierarchy-inflatable word is
counted by cached R and the complete child-W recurrence at EVERY order.
No physical graph, native alphabet, grammar or W oracle is assumed. -/
theorem marked_tower_root_R_ENTIRE_cached_R_children_original_graph_census
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (consume : List Nat → Int) :
    ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
      (fun graph => consume (markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val))).sum=
    markedTowerRootCachedRGroupedObservation
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length cache consume := by
  refine (marked_tower_root_R_ENTIRE_independent_rows_outer_original_graph_census vertices header marks consume).trans ?_
  unfold markedTowerRootArithmeticIndependentGroupedObservation markedTowerRootCachedRGroupedObservation
  apply congrArg List.sum
  apply List.map_congr_left
  intro sigma sigmaMember
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  apply congrArg List.sum
  apply List.map_congr_left
  intro sing singMember
  have sig := List.mem_range.mp sigmaMember
  have free := List.mem_range.mp singMember
  exact congrArg (fun z : Int => z/(Factorial j : Int))
    (marked_tower_root_R_ENTIRE_guarded_group_cached_R_numerator _ _ sigma sing j (by omega) (by omega) cache valid consume)

/-- Every present and absent exact output key of the ENTIRE original root
population has the genuine cached R/whole-child recurrence cardinality. -/
theorem marked_tower_root_R_ENTIRE_cached_R_children_original_output_fiber
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache) (wanted : List Nat) :
    markedTowerRootCachedRGroupedObservation
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length cache
      (fun word => if word=wanted then 1 else 0)=
    (finiteCardinality ⟨subtypeListing (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks)
      (fun graph => markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val=wanted)⟩ : Int) :=
  (marked_tower_root_R_ENTIRE_cached_R_children_original_graph_census vertices header marks cache valid _).symm.trans
    (finite_listing_indicator_count_integer _ _)

end ReducibleFlow.Formal


/-! FR582: ENTIRE original root graph flat-first source driver, literal guards, threaded cache and exact per-key division. -/

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

theorem marked_tower_refined_R_ENTIRE_impossible_child_pools_zero
    (sing sigma j size proper free : Nat) (exhaust : size=free+proper)
    (impossible : (j=0 ∧ (size≠0 ∨ proper≠0)) ∨ proper<j ∨ size<2*j)
    (childW : MarkedTowerRefinedWDictionaryTable)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (consume : List Nat → Int) :
    weightedTableObservation (markedTowerRefinedRChildrenNumerator childW
      (sing+sigma+j+1) j sigma size proper free cache) consume=0 := by
  rw [marked_tower_refined_R_children_numerator_ENTIRE_literal_arithmetic_rows
    sing sigma j size proper free exhaust childW cache valid consume]
  have empty : markedTowerNumericWChildRowIteration j size proper=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro rows member
    have supported := (marked_tower_numeric_W_ENTIRE_dynamic_child_rows_membership j size proper rows).mp member
    rcases impossible with ⟨zero,missing⟩ | large | large
    · have nil : rows=[] := List.length_eq_zero_iff.mp (supported.1.trans zero)
      subst rows
      simp only [List.map_nil,List.sum_nil] at supported
      rcases missing with missing | missing <;> omega
    · have bound := marked_tower_numeric_W_ENTIRE_dynamic_arity_mark_bound j size proper rows member
      omega
    · have bound := marked_tower_numeric_W_ENTIRE_dynamic_minimum_size_bound j size proper rows member
      omega
  rw [empty]
  rfl



/-- One actual cached complete root group, divided once after ALL R rows
and whole child outputs have been accumulated. -/
noncomputable def markedTowerRootCachedRGroupObservation
    (plain proper sigma j sing : Nat) (cache : MarkedTowerRefinedOrbitCache) (consume : List Nat → Int) : Int :=
  (((Binomial plain sing*Binomial proper sigma : Nat) : Int)*
    weightedTableObservation (markedTowerRefinedRChildrenNumerator markedTowerNumericMixedEntryHierarchyGraphW
      (sing+sigma+j+1) j sigma ((plain-sing)+(proper-sigma)) (proper-sigma) (plain-sing) cache) consume)/(Factorial j : Int)

theorem marked_tower_root_R_ENTIRE_group_impossible_child_pools_zero
    (plain proper sigma j sing : Nat)
    (impossible : (j=0 ∧ ((plain-sing)+(proper-sigma)≠0 ∨ proper-sigma≠0)) ∨
      proper-sigma<j ∨ (plain-sing)+(proper-sigma)<2*j)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache) (consume : List Nat → Int) :
    markedTowerRootCachedRGroupObservation plain proper sigma j sing cache consume=0 := by
  rw [markedTowerRootCachedRGroupObservation,
    marked_tower_refined_R_ENTIRE_impossible_child_pools_zero sing sigma j _ _ _ rfl impossible
      markedTowerNumericMixedEntryHierarchyGraphW cache valid consume]
  simp only [Int.mul_zero,Int.zero_ediv]

theorem marked_tower_root_R_ENTIRE_group_oversize_own_zero
    (plain proper sigma j sing : Nat) (large : plain<sing)
    (cache : MarkedTowerRefinedOrbitCache) (consume : List Nat → Int) :
    markedTowerRootCachedRGroupObservation plain proper sigma j sing cache consume=0 := by
  simp only [markedTowerRootCachedRGroupObservation,binomial_above plain sing large,Nat.zero_mul,
    Int.natCast_zero,Int.zero_mul,Int.zero_ediv]

/-- The actual public singleton bound n=1+plain+proper and the actual
J≤proper outer bound, retaining J=0 pending its separate flat-first evaluation. -/
noncomputable def markedTowerRootSourceBoundedRObservation
    (plain proper : Nat) (cache : MarkedTowerRefinedOrbitCache) (consume : List Nat → Int) : Int :=
  ((List.range (proper+1)).map (fun sigma =>
    ((List.range (proper+1)).map (fun j =>
      ((List.range (plain+proper+1)).map (fun sing =>
        markedTowerRootCachedRGroupObservation plain proper sigma j sing cache consume)).sum)).sum)).sum

/-- Every omitted excess J is impossible for the actual child mark stock;
every added excess own singleton has zero source label coefficient. -/
theorem marked_tower_root_R_ENTIRE_cached_group_actual_source_bounds
    (plain proper : Nat) (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (consume : List Nat → Int) :
    markedTowerRootCachedRGroupedObservation plain proper cache consume=
      markedTowerRootSourceBoundedRObservation plain proper cache consume := by
  change ((List.range (proper+1)).map (fun sigma =>
    ((List.range (plain+proper+1)).map (fun j =>
      ((List.range (plain+1)).map (fun sing =>
        markedTowerRootCachedRGroupObservation plain proper sigma j sing cache consume)).sum)).sum)).sum=_
  unfold markedTowerRootSourceBoundedRObservation
  apply congrArg List.sum
  apply List.map_congr_left
  intro sigma _
  have first := marked_tower_refined_ENTIRE_range_zero_tail (proper+1) (plain+proper+1) (by omega)
    (fun j => ((List.range (plain+1)).map (fun sing =>
      markedTowerRootCachedRGroupObservation plain proper sigma j sing cache consume)).sum)
    (fun j large => by
      have each : ∀ sing,markedTowerRootCachedRGroupObservation plain proper sigma j sing cache consume=0 := by
        intro sing
        exact marked_tower_root_R_ENTIRE_group_impossible_child_pools_zero plain proper sigma j sing
          (Or.inr (Or.inl (by omega))) cache valid consume
      simp only [each,sum_map_zero_integer])
  refine first.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  exact (marked_tower_refined_ENTIRE_range_zero_tail (plain+1) (plain+proper+1) (by omega)
    (fun sing => markedTowerRootCachedRGroupObservation plain proper sigma j sing cache consume)
    (fun sing large => marked_tower_root_R_ENTIRE_group_oversize_own_zero plain proper sigma j sing (by omega) cache consume)).symm


/-- The actual zero-slot DP retains its one empty full signature, once. -/
theorem marked_tower_root_R_ENTIRE_empty_child_DP_observation
    (childW : MarkedTowerRefinedWDictionaryTable) (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedChildrenDictionary childW 0 [] 0 0 0) consume=
      consume (markedTowerRefinedChildrenZero 0) := by
  rw [markedTowerRefinedChildrenDictionary,markedTowerRefinedChildrenDP,
    marked_tower_refined_children_final_ENTIRE_consumer]
  simp [weightedTableObservation]

/-- An actually empty child predicate has an empty literal slot word. -/
theorem marked_tower_root_R_ENTIRE_child_word_empty
    {V : Type} (vertices : FiniteListing V) (graph : V → V → Prop) (header : V) (children : V → Prop)
    (ret : Option V) (empty : ∀ a,¬children a) :
    markedTowerFlatRefinedChildWord vertices graph header children ret=[] := by
  unfold markedTowerFlatRefinedChildWord
  have selected : vertices.elements.filter (fun a => decide (children a ∧ a≠header))=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro a _ accepted
    exact empty a (of_decide_eq_true accepted).1
  rw [selected]
  simp

/-- The unique exhausted J=0 group is exactly the source's flat-first
R(n,0,p) fm accumulation, rather than a hypothetical zero-child graph grammar. -/
theorem marked_tower_root_R_ENTIRE_exhausted_zero_group_flat_boundary
    (plain proper : Nat) (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (consume : List Nat → Int) :
    markedTowerRootCachedRGroupObservation plain proper proper 0 plain cache consume=
      weightedTableObservation (markedTowerRefinedRootFlatDegreeBoundary (plain+proper+1) proper cache).1 consume := by
  let vertices := markedTowerRootArithmeticOuterSlotListing plain proper 0
  let marks := markedTowerRootArithmeticSingletonSlots plain proper 0
  let children := markedTowerRootArithmeticChildSlots plain proper 0
  have dims := marked_tower_root_R_ENTIRE_arithmetic_outer_dimensions plain proper 0
  simp only [Nat.add_zero] at dims
  have native := marked_tower_refined_R_children_numerator_ENTIRE_physical_consumer vertices
    (marked_tower_root_R_ENTIRE_arithmetic_outer_colors plain proper 0) 0 0 0 rfl
    markedTowerNumericMixedEntryHierarchyGraphW cache valid consume
  have flat := (marked_tower_refined_R_orbit_cached_ENTIRE_physical_consumer vertices
    (marked_tower_root_R_ENTIRE_arithmetic_outer_colors plain proper 0) cache valid (fun key => consume key.2)).1
  rw [dims.1,dims.2.1,dims.2.2] at native flat
  rw [markedTowerRootCachedRGroupObservation,binomial_diagonal,binomial_diagonal,Nat.one_mul]
  simp only [Nat.sub_self,Nat.add_zero,Factorial,Int.natCast_one,Int.one_mul,Int.ediv_one]
  rw [markedTowerRefinedRootFlatDegreeBoundary,weighted_table_pushforward_observation]
  refine native.trans (Eq.trans ?_ flat.symm)
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  have noChild : ∀ a : MarkedTowerRootArithmeticOuterSlot plain proper 0,¬children a := by
    intro a
    cases a with
    | none => simp [children,markedTowerRootArithmeticChildSlots]
    | some a =>
      cases a with
      | inl i => simp [children,markedTowerRootArithmeticChildSlots]
      | inr a =>
        cases a with
        | inl i => simp [children,markedTowerRootArithmeticChildSlots]
        | inr i => exact Fin.elim0 i
  have word : markedTowerFlatRefinedChildWord vertices graph.val none children none=[] :=
    marked_tower_root_R_ENTIRE_child_word_empty vertices graph.val none children none noChild
  rw [word,marked_tower_root_R_ENTIRE_empty_child_DP_observation]
  simp only [markedTowerRefinedChildrenZero,List.append_nil]
  change consume (sortedMassList ((markedTowerFlatRefinedFreeWord vertices graph.val none
    (fun a => marks a ∨ children a) none).map Prod.fst))=
    consume ((markedTowerFlatRefinedFreeWord vertices graph.val none (fun a => marks a ∨ children a) none).map Prod.fst)
  exact congrArg consume (marked_tower_actual_root_ENTIRE_free_degree_word_sorted vertices graph.val none _)

/-- No other J=0 group contributes: leftover marks/size reject its actual
empty child stock, while oversize own allocations have zero label coefficient. -/
theorem marked_tower_root_R_ENTIRE_zero_group_flat_indicator
    (plain proper sigma sing : Nat) (sigmaBound : sigma≤proper)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache) (consume : List Nat → Int) :
    markedTowerRootCachedRGroupObservation plain proper sigma 0 sing cache consume=
      if sigma=proper ∧ sing=plain then
        weightedTableObservation (markedTowerRefinedRootFlatDegreeBoundary (plain+proper+1) proper cache).1 consume else 0 := by
  by_cases full : sigma=proper ∧ sing=plain
  · obtain ⟨sigmaEq,singEq⟩ := full
    rw [sigmaEq,singEq,ite_eq_left ⟨rfl,rfl⟩]
    exact marked_tower_root_R_ENTIRE_exhausted_zero_group_flat_boundary plain proper cache valid consume
  · rw [ite_eq_right full]
    by_cases large : plain<sing
    · exact marked_tower_root_R_ENTIRE_group_oversize_own_zero plain proper sigma 0 sing large cache consume
    · exact marked_tower_root_R_ENTIRE_group_impossible_child_pools_zero plain proper sigma 0 sing
        (Or.inl ⟨rfl,by omega⟩) cache valid consume


/-- ALL zero-child groups collapse to the single source flat-first call. -/
theorem marked_tower_root_R_ENTIRE_all_zero_groups_flat_boundary
    (plain proper : Nat) (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (consume : List Nat → Int) :
    ((List.range (proper+1)).map (fun sigma =>
      ((List.range (plain+proper+1)).map (fun sing =>
        markedTowerRootCachedRGroupObservation plain proper sigma 0 sing cache consume)).sum)).sum=
      weightedTableObservation (markedTowerRefinedRootFlatDegreeBoundary (plain+proper+1) proper cache).1 consume := by
  let flat := weightedTableObservation (markedTowerRefinedRootFlatDegreeBoundary (plain+proper+1) proper cache).1 consume
  have each (sigma : Nat) (member : sigma∈List.range (proper+1)) :
      ((List.range (plain+proper+1)).map (fun sing =>
        markedTowerRootCachedRGroupObservation plain proper sigma 0 sing cache consume)).sum=
        if sigma=proper then flat else 0 := by
    have bounded : sigma≤proper := by have h := List.mem_range.mp member; omega
    by_cases full : sigma=proper
    · rw [ite_eq_left full]
      have terms : ((List.range (plain+proper+1)).map (fun sing =>
          markedTowerRootCachedRGroupObservation plain proper sigma 0 sing cache consume))=
          (List.range (plain+proper+1)).map (fun sing => if sing=plain then flat else 0) := by
        apply List.map_congr_left
        intro sing _
        rw [marked_tower_root_R_ENTIRE_zero_group_flat_indicator plain proper sigma sing bounded cache valid consume]
        simp only [full,eq_self,true_and]
        rfl
      rw [terms]
      exact sum_map_single_integer List.nodup_range plain (List.mem_range.mpr (by omega)) flat
    · rw [ite_eq_right full]
      have terms : ((List.range (plain+proper+1)).map (fun sing =>
          markedTowerRootCachedRGroupObservation plain proper sigma 0 sing cache consume))=
          (List.range (plain+proper+1)).map (fun _ => (0 : Int)) := by
        apply List.map_congr_left
        intro sing _
        rw [marked_tower_root_R_ENTIRE_zero_group_flat_indicator plain proper sigma sing bounded cache valid consume,
          ite_eq_right (fun hit => full hit.1)]
      exact (congrArg List.sum terms).trans (sum_map_zero_integer _)
  have outer := congrArg List.sum (List.map_congr_left (fun sigma member => each sigma member))
  exact outer.trans (sum_map_single_integer List.nodup_range proper (List.mem_range.mpr (by omega)) flat)

noncomputable def markedTowerRootPositiveRObservation
    (plain proper : Nat) (cache : MarkedTowerRefinedOrbitCache) (consume : List Nat → Int) : Int :=
  ((List.range (proper+1)).map (fun sigma =>
    ((List.range proper).map (fun previous =>
      ((List.range (plain+proper+1)).map (fun sing =>
        markedTowerRootCachedRGroupObservation plain proper sigma (previous+1) sing cache consume)).sum)).sum)).sum

/-- The original J=0 contribution is evaluated once before all J=1,...,p
source groups. No extra graph or tag population is introduced by the split. -/
theorem marked_tower_root_R_ENTIRE_source_bounds_flat_first_split
    (plain proper : Nat) (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (consume : List Nat → Int) :
    markedTowerRootSourceBoundedRObservation plain proper cache consume=
      weightedTableObservation (markedTowerRefinedRootFlatDegreeBoundary (plain+proper+1) proper cache).1 consume+
        markedTowerRootPositiveRObservation plain proper cache consume := by
  unfold markedTowerRootSourceBoundedRObservation markedTowerRootPositiveRObservation
  have split (sigma : Nat) :
      ((List.range (proper+1)).map (fun j => ((List.range (plain+proper+1)).map (fun sing =>
        markedTowerRootCachedRGroupObservation plain proper sigma j sing cache consume)).sum)).sum=
      ((List.range (plain+proper+1)).map (fun sing =>
        markedTowerRootCachedRGroupObservation plain proper sigma 0 sing cache consume)).sum+
      ((List.range proper).map (fun previous => ((List.range (plain+proper+1)).map (fun sing =>
        markedTowerRootCachedRGroupObservation plain proper sigma (previous+1) sing cache consume)).sum)).sum := by
    rw [List.range_succ_eq_map (n := proper)]
    simp only [List.map_cons,List.sum_cons,List.map_map,Function.comp_def,Nat.succ_eq_add_one]
  rw [congrArg List.sum (List.map_congr_left (fun sigma _ => split sigma)),sum_map_add_integer,
    marked_tower_root_R_ENTIRE_all_zero_groups_flat_boundary plain proper cache valid consume]

/-- The literal source rejects missing marked children first, then insufficient
physical child mass. The own label factor remains inside the cached R group. -/
noncomputable def markedTowerRootSourceGuardedGroupObservation
    (plain proper sigma j sing : Nat) (cache : MarkedTowerRefinedOrbitCache) (consume : List Nat → Int) : Int :=
  if proper-sigma<j then 0 else
    if plain+proper-sigma-sing<2*j then 0 else
      markedTowerRootCachedRGroupObservation plain proper sigma j sing cache consume

/-- All source early rejections have zero actual graph/source support;
excess own vertices also have zero factor, even when subtraction is truncated. -/
theorem marked_tower_root_R_ENTIRE_group_source_guards
    (plain proper sigma j sing : Nat) (sigmaBound : sigma≤proper)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache) (consume : List Nat → Int) :
    markedTowerRootCachedRGroupObservation plain proper sigma j sing cache consume=
      markedTowerRootSourceGuardedGroupObservation plain proper sigma j sing cache consume := by
  unfold markedTowerRootSourceGuardedGroupObservation
  by_cases marks : proper-sigma<j
  · rw [ite_eq_left marks]
    exact marked_tower_root_R_ENTIRE_group_impossible_child_pools_zero plain proper sigma j sing
      (Or.inr (Or.inl marks)) cache valid consume
  · rw [ite_eq_right marks]
    by_cases size : plain+proper-sigma-sing<2*j
    · rw [ite_eq_left size]
      by_cases own : plain<sing
      · exact marked_tower_root_R_ENTIRE_group_oversize_own_zero plain proper sigma j sing own cache consume
      · exact marked_tower_root_R_ENTIRE_group_impossible_child_pools_zero plain proper sigma j sing
          (Or.inr (Or.inr (by omega))) cache valid consume
    · rw [ite_eq_right size]

/-- Exact positive-J source sigma/J/sing order and bounds, with both original
early guards and the whole-group J! division after complete output accumulation. -/
noncomputable def markedTowerRootSourceGuardedPositiveObservation
    (plain proper : Nat) (cache : MarkedTowerRefinedOrbitCache) (consume : List Nat → Int) : Int :=
  ((List.range (proper+1)).map (fun sigma =>
    ((List.range proper).map (fun previous =>
      ((List.range (plain+proper+1)).map (fun sing =>
        markedTowerRootSourceGuardedGroupObservation plain proper sigma (previous+1) sing cache consume)).sum)).sum)).sum

theorem marked_tower_root_R_ENTIRE_positive_source_guarded_schedule
    (plain proper : Nat) (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (consume : List Nat → Int) :
    markedTowerRootPositiveRObservation plain proper cache consume=
      markedTowerRootSourceGuardedPositiveObservation plain proper cache consume := by
  unfold markedTowerRootPositiveRObservation markedTowerRootSourceGuardedPositiveObservation
  apply congrArg List.sum
  apply List.map_congr_left
  intro sigma member
  have bound : sigma≤proper := by have h := List.mem_range.mp member; omega
  apply congrArg List.sum
  apply List.map_congr_left
  intro previous _
  apply congrArg List.sum
  apply List.map_congr_left
  intro sing _
  exact marked_tower_root_R_ENTIRE_group_source_guards plain proper sigma (previous+1) sing bound cache valid consume

/-- The ENTIRE original root graph census has the exact flat-first and
positive-J source schedule, with actual mark/size/factor guard behavior at EVERY
selected output. The threaded runtime driver is a separate implementation join. -/
theorem marked_tower_root_R_ENTIRE_flat_first_guarded_source_original_graph_census
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache) (consume : List Nat → Int) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
      (fun graph => consume (markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val))).sum=
      weightedTableObservation (markedTowerRefinedRootFlatDegreeBoundary (plain+proper+1) proper cache).1 consume+
        markedTowerRootSourceGuardedPositiveObservation plain proper cache consume := by
  rw [marked_tower_root_R_ENTIRE_cached_R_children_original_graph_census vertices header marks cache valid consume,
    marked_tower_root_R_ENTIRE_cached_group_actual_source_bounds,
    marked_tower_root_R_ENTIRE_source_bounds_flat_first_split,
    marked_tower_root_R_ENTIRE_positive_source_guarded_schedule]
  all_goals assumption

/-- Every absent/present exact hierarchy-inflatable key has its entire
original graph cardinality under the literal guarded flat-first source schedule. -/
theorem marked_tower_root_R_ENTIRE_flat_first_guarded_source_original_output_fiber
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache) (wanted : List Nat) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let consume := fun word : List Nat => if word=wanted then (1 : Int) else 0
    weightedTableObservation (markedTowerRefinedRootFlatDegreeBoundary (plain+proper+1) proper cache).1 consume+
      markedTowerRootSourceGuardedPositiveObservation plain proper cache consume=
    (finiteCardinality ⟨subtypeListing (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks)
      (fun graph => markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val=wanted)⟩ : Int) :=
  (marked_tower_root_R_ENTIRE_flat_first_guarded_source_original_graph_census vertices header marks cache valid _).symm.trans
    (finite_listing_indicator_count_integer _ _)


/-- Literal nonflat source group: mark and mass rejections precede the R
query. On accepted groups the R helper queries R BEFORE the label-factor skip. -/
noncomputable def markedTowerRootSourceRuntimeGroupNumerator
    (plain proper sigma j sing : Nat) (cache : MarkedTowerRefinedRuntimeCache) :
    FiniteWeightedTable (List Nat) × MarkedTowerRefinedRuntimeCache :=
  if proper-sigma<j then ([],cache) else
    if plain+proper-sigma-sing<2*j then ([],cache) else
      markedTowerRefinedRuntimeRChildrenNumerator (1+sigma+sing+j) j sigma
        (plain+proper-sigma-sing) (proper-sigma) (plain-sing) (Binomial plain sing*Binomial proper sigma) cache

/-- The actual guarded group keeps every cache update and every complete
selected-output quotient, including oversized own words and source early skips. -/
theorem marked_tower_root_R_ENTIRE_source_guarded_runtime_group_observation
    (plain proper sigma j sing : Nat) (sigmaBound : sigma≤proper)
    (cache : MarkedTowerRefinedRuntimeCache) (valid : MarkedTowerRefinedRuntimeCacheModels cache) (consume : List Nat → Int) :
    let run := markedTowerRootSourceRuntimeGroupNumerator plain proper sigma j sing cache
    weightedTableObservation run.1 consume/(Factorial j : Int)=
      markedTowerRootSourceGuardedGroupObservation plain proper sigma j sing cache.orbits consume ∧
      MarkedTowerRefinedRuntimeCacheModels run.2 := by
  dsimp only
  unfold markedTowerRootSourceRuntimeGroupNumerator markedTowerRootSourceGuardedGroupObservation
  by_cases marks : proper-sigma<j
  · rw [ite_eq_left marks,ite_eq_left marks]
    exact ⟨by simp [weightedTableObservation],valid⟩
  · rw [ite_eq_right marks,ite_eq_right marks]
    by_cases size : plain+proper-sigma-sing<2*j
    · rw [ite_eq_left size,ite_eq_left size]
      exact ⟨by simp [weightedTableObservation],valid⟩
    · rw [ite_eq_right size,ite_eq_right size]
      have run := marked_tower_refined_runtime_R_children_numerator_ENTIRE_execution (1+sigma+sing+j) j sigma
        (plain+proper-sigma-sing) (proper-sigma) (plain-sing) (Binomial plain sing*Binomial proper sigma) cache valid
      by_cases own : plain<sing
      · have factor : Binomial plain sing*Binomial proper sigma=0 := by rw [binomial_above plain sing own,Nat.zero_mul]
        refine ⟨?_,run.2⟩
        rw [run.1 consume,factor,marked_tower_root_R_ENTIRE_group_oversize_own_zero plain proper sigma j sing own]
        simp only [Int.natCast_zero,Int.zero_mul,Int.zero_ediv]
      · have pools : plain+proper-sigma-sing=(plain-sing)+(proper-sigma) := by omega
        have order : 1+sigma+sing+j=sing+sigma+j+1 := by omega
        refine ⟨?_,run.2⟩
        rw [run.1 consume,pools,order]
        rfl

/-- The source performs its one flat R call first, updating only the actual
R orbit namespace before the positive-J stateful loop. -/
noncomputable def markedTowerRootSourceRuntimeFlat
    (plain proper : Nat) (cache : MarkedTowerRefinedRuntimeCache) :
    FiniteWeightedTable (List Nat) × MarkedTowerRefinedRuntimeCache :=
  let run := markedTowerRefinedRootFlatDegreeBoundary (plain+proper+1) proper cache.orbits
  (run.1,{cache with orbits:=run.2})

theorem marked_tower_root_R_ENTIRE_source_runtime_flat_cache
    (plain proper : Nat) (cache : MarkedTowerRefinedRuntimeCache) (valid : MarkedTowerRefinedRuntimeCacheModels cache)
    (consume : List Nat → Int) :
    weightedTableObservation (markedTowerRootSourceRuntimeFlat plain proper cache).1 consume=
      weightedTableObservation (markedTowerRefinedRootFlatDegreeBoundary (plain+proper+1) proper cache.orbits).1 consume ∧
    MarkedTowerRefinedRuntimeCacheModels (markedTowerRootSourceRuntimeFlat plain proper cache).2 := by
  have queried := marked_tower_refined_R_orbit_cached_ENTIRE_dictionary (plain+proper+1) 0 proper cache.orbits valid.orbits
  exact ⟨rfl,⟨queried.2,valid.lift,valid.w,valid.options,valid.children⟩⟩

/-- Every source group has a complete J!-divisible numerator, including
all early rejections and label-factor-zero groups beyond the free pool. -/
theorem marked_tower_root_R_ENTIRE_source_runtime_group_divisible
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (sigma j sing : Nat)
    (sigmaBound : sigma≤(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (arityBound : j≤(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (cache : MarkedTowerRefinedRuntimeCache) (valid : MarkedTowerRefinedRuntimeCacheModels cache)
    (consume : List Nat → Int) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    (Factorial j : Int)∣weightedTableObservation
      (markedTowerRootSourceRuntimeGroupNumerator plain proper sigma j sing cache).1 consume := by
  dsimp only
  let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
  let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
  change (Factorial j : Int)∣weightedTableObservation
    (markedTowerRootSourceRuntimeGroupNumerator plain proper sigma j sing cache).1 consume
  unfold markedTowerRootSourceRuntimeGroupNumerator
  split
  · exact ⟨0,by simp [weightedTableObservation]⟩
  · split
    · exact ⟨0,by simp [weightedTableObservation]⟩
    · by_cases own : plain<sing
      · have run := marked_tower_refined_runtime_R_children_numerator_ENTIRE_execution (1+sigma+sing+j) j sigma
          (plain+proper-sigma-sing) (proper-sigma) (plain-sing) (Binomial plain sing*Binomial proper sigma) cache valid
        have factor : Binomial plain sing*Binomial proper sigma=0 := by rw [binomial_above plain sing own,Nat.zero_mul]
        rw [run.1 consume,factor,Int.natCast_zero,Int.zero_mul]
        exact ⟨0,by simp⟩
      · have pools : plain+proper-sigma-sing=(plain-sing)+(proper-sigma) := by
          change sigma≤proper at sigmaBound; omega
        have order : 1+sigma+sing+j=sing+sigma+j+1 := by omega
        rw [pools,order]
        have counted := marked_tower_root_R_ENTIRE_runtime_original_group_exact_division vertices header marks
          sigma j sing (by omega) (by change j≤proper at arityBound; change j<plain+proper+1; omega)
          (by change sing<plain+1; omega) cache valid consume
        exact ⟨_,counted.1⟩

/-- Actual coalesced source tmp followed by per-key J! division. Cache
updates are those of the executed numerator, including zero-factor R queries. -/
noncomputable def markedTowerRootSourceRuntimeDividedGroup
    (plain proper sigma j sing : Nat) (cache : MarkedTowerRefinedRuntimeCache) :
    FiniteWeightedTable (List Nat) × MarkedTowerRefinedRuntimeCache :=
  let run := markedTowerRootSourceRuntimeGroupNumerator plain proper sigma j sing cache
  ((weightedTableCoalesce run.1).map (fun entry => (entry.1,entry.2/(Factorial j : Int))),run.2)

/-- Per-key source division is exact on every complete output, and its
arbitrary signed observation is the proved original guarded group value. -/
theorem marked_tower_root_R_ENTIRE_source_runtime_divided_group
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (sigma j sing : Nat)
    (sigmaBound : sigma≤(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (arityBound : j≤(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (cache : MarkedTowerRefinedRuntimeCache) (valid : MarkedTowerRefinedRuntimeCacheModels cache)
    (consume : List Nat → Int) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRootSourceRuntimeDividedGroup plain proper sigma j sing cache
    weightedTableObservation run.1 consume=
      markedTowerRootSourceGuardedGroupObservation plain proper sigma j sing cache.orbits consume ∧
      MarkedTowerRefinedRuntimeCacheModels run.2 := by
  dsimp only
  have run := marked_tower_root_R_ENTIRE_source_guarded_runtime_group_observation
    (markedTowerNumericProperColorPool vertices header marks false).elements.length
    (markedTowerNumericProperColorPool vertices header marks true).elements.length sigma j sing sigmaBound cache valid consume
  refine ⟨?_,run.2⟩
  unfold markedTowerRootSourceRuntimeDividedGroup
  rw [marked_tower_refined_ENTIRE_exact_quotient_observation _
    (marked_tower_source_table_coalesce_ENTIRE_unique _) _
    (Int.natCast_ne_zero.mpr (Nat.ne_of_gt (factorial_positive _)))
    (fun key => by
      unfold weightedTableLookup
      rw [weighted_table_coalesce_observation]
      exact marked_tower_root_R_ENTIRE_source_runtime_group_divisible vertices header marks sigma j sing
        sigmaBound arityBound cache valid _) consume,weighted_table_coalesce_observation]
  exact run.1

/-- Cache contents cannot alter the mathematical value of a complete
root group; both warm/cold dictionaries have the same whole physical census. -/
theorem marked_tower_root_R_ENTIRE_source_guarded_group_cache_independent
    (plain proper sigma j sing : Nat)
    (cache reference : MarkedTowerRefinedOrbitCache)
    (valid : MarkedTowerRefinedOrbitCacheModels cache) (referenceValid : MarkedTowerRefinedOrbitCacheModels reference)
    (consume : List Nat → Int) :
    markedTowerRootSourceGuardedGroupObservation plain proper sigma j sing cache consume=
      markedTowerRootSourceGuardedGroupObservation plain proper sigma j sing reference consume := by
  unfold markedTowerRootSourceGuardedGroupObservation
  split
  · rfl
  · split
    · rfl
    · unfold markedTowerRootCachedRGroupObservation
      rw [marked_tower_refined_R_children_numerator_ENTIRE_literal_arithmetic_rows sing sigma j _ _ _ rfl
        markedTowerNumericMixedEntryHierarchyGraphW cache valid consume,
        marked_tower_refined_R_children_numerator_ENTIRE_literal_arithmetic_rows sing sigma j _ _ _ rfl
        markedTowerNumericMixedEntryHierarchyGraphW reference referenceValid consume]

/-- Literal public sigma/J/sing order: sigma=0..p, J=1..p, sing=0..n-1.
Mark-rejected groups are silent before any R/cache query. -/
def markedTowerRootSourceGroups (plain proper : Nat) : List (Nat×Nat×Nat) :=
  (List.range (proper+1)).flatMap (fun sigma =>
    (List.range proper).flatMap (fun previous =>
      (List.range (plain+proper+1)).map (fun sing => (sigma,previous+1,sing))))

theorem marked_tower_root_R_ENTIRE_source_group_bounds
    (plain proper : Nat) (row : Nat×Nat×Nat) (member : row∈markedTowerRootSourceGroups plain proper) :
    row.1≤proper ∧ 0<row.2.1 ∧ row.2.1≤proper ∧ row.2.2<plain+proper+1 := by
  rcases List.mem_flatMap.mp member with ⟨sigma,sigmaMember,member⟩
  rcases List.mem_flatMap.mp member with ⟨previous,previousMember,member⟩
  rcases List.mem_map.mp member with ⟨sing,singMember,rfl⟩
  have sb := List.mem_range.mp sigmaMember
  have jb := List.mem_range.mp previousMember
  have ub := List.mem_range.mp singMember
  dsimp only
  omega

/-- The actual ordered cache-carrying nonflat loop. Both whole-child and
R dictionaries are queried by the executed group; no precomputed output oracle. -/
noncomputable def markedTowerRootSourceRuntimePositive
    (plain proper : Nat) (cache : MarkedTowerRefinedRuntimeCache) :
    FiniteWeightedTable (List Nat) × MarkedTowerRefinedRuntimeCache :=
  markedTowerLevelStateFlatMap (fun row : Nat×Nat×Nat =>
    markedTowerRootSourceRuntimeDividedGroup plain proper row.1 row.2.1 row.2.2)
    (markedTowerRootSourceGroups plain proper) cache

/-- All groups execute in source order on the preceding complete cache.
Every output observation equals the literal guarded mathematical schedule,
independently of warm-cache row order and all output collisions. -/
theorem marked_tower_root_R_ENTIRE_source_runtime_positive_execution
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (cache reference : MarkedTowerRefinedRuntimeCache)
    (valid : MarkedTowerRefinedRuntimeCacheModels cache) (referenceValid : MarkedTowerRefinedRuntimeCacheModels reference)
    (consume : List Nat → Int) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRootSourceRuntimePositive plain proper cache
    weightedTableObservation run.1 consume=
      markedTowerRootSourceGuardedPositiveObservation plain proper reference.orbits consume ∧
      MarkedTowerRefinedRuntimeCacheModels run.2 := by
  dsimp only
  let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
  let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
  let groups := markedTowerRootSourceGroups plain proper
  let visit := fun row : Nat×Nat×Nat =>
    markedTowerRootSourceRuntimeDividedGroup plain proper row.1 row.2.1 row.2.2
  have correct : ∀ row∈groups,∀ state,MarkedTowerRefinedRuntimeCacheModels state →
      weightedTableObservation (visit row state).1 consume=
        weightedTableObservation (visit row reference).1 consume ∧
        MarkedTowerRefinedRuntimeCacheModels (visit row state).2 := by
    intro row member state stateValid
    have bounds := marked_tower_root_R_ENTIRE_source_group_bounds plain proper row member
    have first := marked_tower_root_R_ENTIRE_source_runtime_divided_group vertices header marks row.1 row.2.1 row.2.2
      bounds.1 bounds.2.2.1 state stateValid consume
    have second := marked_tower_root_R_ENTIRE_source_runtime_divided_group vertices header marks row.1 row.2.1 row.2.2
      bounds.1 bounds.2.2.1 reference referenceValid consume
    have same := marked_tower_root_R_ENTIRE_source_guarded_group_cache_independent plain proper row.1 row.2.1 row.2.2
      state.orbits reference.orbits stateValid.orbits referenceValid.orbits consume
    exact ⟨first.1.trans (same.trans second.1.symm),first.2⟩
  have run := marked_tower_refined_state_flatMap_ENTIRE_observation MarkedTowerRefinedRuntimeCacheModels visit
    (fun row => (visit row reference).1) consume groups correct cache valid
  refine ⟨run.1.trans ?_,run.2⟩
  rw [weighted_table_ENTIRE_flat_map_observation]
  calc
    _=(groups.map (fun row => markedTowerRootSourceGuardedGroupObservation plain proper
        row.1 row.2.1 row.2.2 reference.orbits consume)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro row member
      have bounds := marked_tower_root_R_ENTIRE_source_group_bounds plain proper row member
      exact (marked_tower_root_R_ENTIRE_source_runtime_divided_group vertices header marks row.1 row.2.1 row.2.2
        bounds.1 bounds.2.2.1 reference referenceValid consume).1
    _=markedTowerRootSourceGuardedPositiveObservation plain proper reference.orbits consume := by
      simp only [groups,markedTowerRootSourceGroups,flat_map_weight_sum_integer,
        List.map_map,Function.comp_def,markedTowerRootSourceGuardedPositiveObservation]

/-- The source's complete miss computation: flat R first, then literal
positive-J loops on its updated cache, then coalesce/remove zero result keys. -/
noncomputable def markedTowerRootSourceRuntimeMiss
    (plain proper : Nat) (cache : MarkedTowerRefinedRuntimeCache) :
    FiniteWeightedTable (List Nat) × MarkedTowerRefinedRuntimeCache :=
  let flat := markedTowerRootSourceRuntimeFlat plain proper cache
  let nonflat := markedTowerRootSourceRuntimePositive plain proper flat.2
  (weightedTableCompact (flat.1++nonflat.1),nonflat.2)

/-- The ENTIRE original physical root graph census is the executed flat-first
runtime driver, with literal ranges/guards, exact complete per-key J! division,
recursive W/children and EVERY updated cache namespace. -/
theorem marked_tower_root_R_ENTIRE_source_runtime_miss_original_graph_census
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (cache : MarkedTowerRefinedRuntimeCache) (valid : MarkedTowerRefinedRuntimeCacheModels cache)
    (consume : List Nat → Int) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerRootSourceRuntimeMiss plain proper cache
    weightedTableObservation run.1 consume=
      ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
        (fun graph => consume (markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val))).sum ∧
      MarkedTowerRefinedRuntimeCacheModels run.2 := by
  dsimp only
  let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
  let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
  have flat := marked_tower_root_R_ENTIRE_source_runtime_flat_cache plain proper cache valid consume
  have nonflat := marked_tower_root_R_ENTIRE_source_runtime_positive_execution vertices header marks
    (markedTowerRootSourceRuntimeFlat plain proper cache).2 cache flat.2 valid consume
  refine ⟨?_,nonflat.2⟩
  unfold markedTowerRootSourceRuntimeMiss
  rw [weighted_table_compact_observation,weighted_table_observation_append,flat.1,nonflat.1]
  exact (marked_tower_root_R_ENTIRE_flat_first_guarded_source_original_graph_census vertices header marks cache.orbits
    valid.orbits consume).symm

/-- Every absent/present original hierarchy-inflatable output fiber is counted
by the same actual threaded runtime driver, at every physical order. -/
theorem marked_tower_root_R_ENTIRE_source_runtime_miss_original_output_fiber
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (cache : MarkedTowerRefinedRuntimeCache) (valid : MarkedTowerRefinedRuntimeCacheModels cache)
    (wanted : List Nat) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    weightedTableLookup (markedTowerRootSourceRuntimeMiss plain proper cache).1 wanted=
      (finiteCardinality ⟨subtypeListing (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks)
        (fun graph => markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val=wanted)⟩ : Int) :=
  (marked_tower_root_R_ENTIRE_source_runtime_miss_original_graph_census vertices header marks cache valid _).1.trans
    (finite_listing_indicator_count_integer _ _)

/-- The source assertion succeeds for EVERY complete per-key tmp coefficient,
including absent outputs: actual quotient times J! recovers tmp and remainder=0. -/
theorem marked_tower_root_R_ENTIRE_source_runtime_group_divmod
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (sigma j sing : Nat)
    (sigmaBound : sigma≤(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (arityBound : j≤(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (cache : MarkedTowerRefinedRuntimeCache) (valid : MarkedTowerRefinedRuntimeCacheModels cache)
    (wanted : List Nat) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let numerator := weightedTableLookup (markedTowerRootSourceRuntimeGroupNumerator plain proper sigma j sing cache).1 wanted
    (Factorial j : Int)*weightedTableLookup
      (markedTowerRootSourceRuntimeDividedGroup plain proper sigma j sing cache).1 wanted=numerator ∧
      numerator%(Factorial j : Int)=0 := by
  dsimp only
  have divisible := marked_tower_root_R_ENTIRE_source_runtime_group_divisible vertices header marks sigma j sing
    sigmaBound arityBound cache valid (fun word => if word=wanted then 1 else 0)
  change (Factorial j : Int)∣weightedTableLookup _ wanted at divisible
  constructor
  · unfold markedTowerRootSourceRuntimeDividedGroup
    rw [marked_tower_source_table_ENTIRE_map_weights_lookup _
      (marked_tower_source_table_coalesce_ENTIRE_unique _) (fun weight => weight/(Factorial j : Int)) (Int.zero_ediv _) wanted]
    unfold weightedTableLookup
    rw [weighted_table_coalesce_observation]
    exact Int.mul_ediv_cancel' divisible
  · obtain ⟨multiple,same⟩ := divisible
    rw [same]
    exact Int.mul_emod_right _ _

end ReducibleFlow.Formal


/-! FR583: original selected-output graph census through public signed validation, cache routes, stores and cold absent-file execution. -/

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Exact public graph/table contract, retaining signed disk keys and values.
Physical labels, original joint-core acceptance and the actual selected statistic
are quantified independently of any recursive grammar. -/
def MarkedTowerRefinedPublicDegreeTableCorrect (key : Int×Int)
    (table : FiniteWeightedTable (List Int)) : Prop :=
  (table.map Prod.fst).Nodup ∧ ∀ (C : Type) (vertices : FiniteListing C) (header : C) (marks : C → Prop),
    key.1=(vertices.elements.length : Int) →
    key.2=((markedTowerNumericProperColorPool vertices header marks true).elements.length+1 : Int) →
    ∀ consume,weightedTableObservation table consume=
      ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
        (fun graph => consume ((markedTowerOriginalRootInflatableDegreeWord vertices header marks graph.val.val).map Int.ofNat))).sum

/-- Typed disjoint keys of the actual shared TT dictionary. Unrecognized
foreign entries retain their independent key and payload types. -/
inductive MarkedTowerRefinedDegreeTTEntry (K V : Type) where
  | wd : MarkedTowerWCacheKey → FiniteWeightedTable MarkedTowerRefinedSourceSignature → MarkedTowerRefinedDegreeTTEntry K V
  | closed : (Int×Int) → FiniteWeightedTable (List Int) → MarkedTowerRefinedDegreeTTEntry K V
  | disk : MarkedTowerDegreeDisk → MarkedTowerRefinedDegreeTTEntry K V
  | foreign : K → V → MarkedTowerRefinedDegreeTTEntry K V

def markedTowerRefinedDegreeWSelect {K V : Type} : MarkedTowerRefinedDegreeTTEntry K V →
    Option (MarkedTowerWCacheKey×FiniteWeightedTable MarkedTowerRefinedSourceSignature)
  | .wd key table => some (key,table) | _ => none

def markedTowerRefinedDegreeClosedSelect {K V : Type} : MarkedTowerRefinedDegreeTTEntry K V →
    Option ((Int×Int)×FiniteWeightedTable (List Int))
  | .closed key table => some (key,table) | _ => none

def markedTowerRefinedDegreeDiskSelect {K V : Type} : MarkedTowerRefinedDegreeTTEntry K V →
    Option (Unit×MarkedTowerDegreeDisk)
  | .disk disk => some ((),disk) | _ => none

def markedTowerRefinedDegreeNonWSelect {K V : Type} : MarkedTowerRefinedDegreeTTEntry K V →
    Option (MarkedTowerRefinedDegreeTTEntry K V)
  | .wd _ _ => none | entry => some entry

/-- Orbits and the three helper LRUs stay independent; Wd, degclosed,
degdisk and every foreign key coexist in the same TT dictionary. -/
structure MarkedTowerRefinedDegreeContext (K V : Type) where
  orbits : MarkedTowerRefinedOrbitCache
  lift : MarkedTowerRefinedLiftCache
  options : List (MarkedTowerRefinedChildOptionsCacheKey×FiniteWeightedTable MarkedTowerRefinedSourceSignature)
  children : List (MarkedTowerRefinedChildrenCacheKey×FiniteWeightedTable MarkedTowerRefinedSourceSignature)
  tt : List (MarkedTowerRefinedDegreeTTEntry K V)

def markedTowerRefinedDegreeRuntimeView {K V : Type} (cache : MarkedTowerRefinedDegreeContext K V) :
    MarkedTowerRefinedRuntimeCache :=
  ⟨cache.orbits,cache.lift,markedTowerNamespaceView markedTowerRefinedDegreeWSelect cache.tt,cache.options,cache.children⟩

/-- Install the complete helper namespace while retaining ALL non-W entries.
This is the namespace-separated implementation; literal helper TT-operation
simulation is a separate representation obligation. -/
def markedTowerRefinedDegreeInstallRuntime {K V : Type}
    (cache : MarkedTowerRefinedDegreeContext K V) (runtime : MarkedTowerRefinedRuntimeCache) :
    MarkedTowerRefinedDegreeContext K V :=
  ⟨runtime.orbits,runtime.lift,runtime.options,runtime.children,
    runtime.w.map (fun entry => .wd entry.1 entry.2) ++
      markedTowerNamespaceView markedTowerRefinedDegreeNonWSelect cache.tt⟩

/-- Installing the actual executed helper state preserves it completely and
retains every non-W dictionary row, in its original order. -/
theorem marked_tower_refined_public_degree_ENTIRE_runtime_namespace_install
    {K V : Type} (cache : MarkedTowerRefinedDegreeContext K V) (runtime : MarkedTowerRefinedRuntimeCache) :
    markedTowerRefinedDegreeRuntimeView (markedTowerRefinedDegreeInstallRuntime cache runtime)=runtime ∧
    markedTowerNamespaceView markedTowerRefinedDegreeNonWSelect
      (markedTowerRefinedDegreeInstallRuntime cache runtime).tt=
      markedTowerNamespaceView markedTowerRefinedDegreeNonWSelect cache.tt := by
  have append {E A : Type} (select : E → Option A) (xs ys : List E) :
      markedTowerNamespaceView select (xs++ys)=
        markedTowerNamespaceView select xs++markedTowerNamespaceView select ys := by
    induction xs with
    | nil => rfl
    | cons entry rest ih =>
      simp only [List.cons_append,markedTowerNamespaceView]
      cases select entry <;> simp_all
  have nonW : markedTowerNamespaceView markedTowerRefinedDegreeWSelect
      (markedTowerNamespaceView markedTowerRefinedDegreeNonWSelect cache.tt)=[] ∧
      markedTowerNamespaceView markedTowerRefinedDegreeNonWSelect
        (markedTowerNamespaceView markedTowerRefinedDegreeNonWSelect cache.tt)=
        markedTowerNamespaceView markedTowerRefinedDegreeNonWSelect cache.tt := by
    induction cache.tt with
    | nil => exact ⟨rfl,rfl⟩
    | cons entry rest ih => cases entry <;> simp_all [markedTowerNamespaceView,
        markedTowerRefinedDegreeNonWSelect,markedTowerRefinedDegreeWSelect]
  have rows : markedTowerNamespaceView markedTowerRefinedDegreeWSelect
      (runtime.w.map (fun entry => MarkedTowerRefinedDegreeTTEntry.wd (K:=K) (V:=V) entry.1 entry.2))=runtime.w ∧
      markedTowerNamespaceView markedTowerRefinedDegreeNonWSelect
        (runtime.w.map (fun entry => MarkedTowerRefinedDegreeTTEntry.wd (K:=K) (V:=V) entry.1 entry.2))=[] := by
    induction runtime.w with
    | nil => exact ⟨rfl,rfl⟩
    | cons entry rest ih => simp_all [List.map_cons,markedTowerNamespaceView,
        markedTowerRefinedDegreeWSelect,markedTowerRefinedDegreeNonWSelect]
  constructor
  · cases runtime
    simp_all [markedTowerRefinedDegreeRuntimeView,markedTowerRefinedDegreeInstallRuntime]
  · simp only [markedTowerRefinedDegreeInstallRuntime,append,rows.2,List.nil_append,nonW.2]

end ReducibleFlow.Formal

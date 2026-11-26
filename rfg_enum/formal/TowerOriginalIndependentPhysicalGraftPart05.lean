module
public import SelfcoreWholeOriginalTerminalListingRecovery
public import NumericMultinomialWeights
public import LevelReturnShooterCoordinates
public import LevelNamedReturnCoordinateTables
public import FiniteWeightedObservationExt
public import LevelReducedReturnNativeTables
public import TowerOriginalIndependentPhysicalGraftPart04
import all TowerOriginalIndependentPhysicalGraftPart04

@[expose] public section

/-! FR465: ENTIRE original graph and all-fuel native census over ALL distinct
numeric physical profiles, with both naming divisions and reference independence.
Returned-node routed recurrence and SOURCE/cache/PROGRAM remain open. -/

set_option autoImplicit false

namespace ReducibleFlow.Formal
open Classical

section RootOrderedSignatures
variable {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
variable (loop : MarkedTowerNumericRootProfileLoop
  (markedTowerNumericProperColorPool vertices header marks false).elements.length
  (markedTowerNumericProperColorPool vertices header marks true).elements.length)


/-- The entire physical root convolution retains every signature, color and
    lift under the independent ordered numeric signature maps. -/
theorem marked_tower_original_root_ENTIRE_W_convolution_ordered_numeric_signatures
    (depth : Nat) (hist : Fin depth → Nat)
    (key : MarkedTowerFiniteNativeFullKey (markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericRootEntryShape vertices header marks loop)))
    (table : ∀ _size _marks : Nat,Bool → (d : Nat) → (Fin d → Nat) → Int) :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericRootEntryShape vertices header marks loop)
    markedTowerPhysicalMixedEntryWSignatureConvolution vertices frame marks
      (markedTowerNumericRootChildIndexing vertices header marks loop) key depth hist table=
      markedTowerOrderedNumericWSignatureConvolution loop depth hist
        (key.2.val-levelChildDegreeWordShots key.1)
        (markedTowerNumericRootOrderedSourceInputs vertices header marks loop key) table := by
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericRootEntryShape vertices header marks loop)
  let slots := markedTowerNumericRootFatChildLabels vertices header marks loop
  let labels := markedTowerNumericRootOrderedFullSignatureLabels vertices header marks loop depth
  unfold markedTowerPhysicalMixedEntryWSignatureConvolution markedTowerOrderedNumericWSignatureConvolution
  apply weighted_sum_relabel_integer
    (markedTowerFiniteIndependentALLChildFullSignaturesListing vertices frame depth)
    (markedTowerOrderedNumericChildFullSignaturesListing loop depth) labels
  intro signatures
  have products :
      ((subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.map (fun q =>
        let cell := subtypeListing vertices (fun a => frame.owner a=q.val)
        ((if decide (marks (frame.entry q.val)) then selectionSize cell.elements (fun a => marks a.val) else 1 : Nat) : Int)*
          table cell.elements.length (selectionSize cell.elements (fun a => marks a.val))
            (decide (marks (frame.entry q.val))) (depth+1) (fun j => (signatures q j).val))).prod=
      ((finListing loop.children.length).elements.map (fun i =>
        let row := markedTowerNumericReturnedProfileRow loop i
        ((if row.2.2 then row.2.1 else 1 : Nat) : Int)*
          table row.1 row.2.1 row.2.2 (depth+1) (fun j => (labels.forward signatures i j).val))).prod := by
    apply Eq.symm
    apply weighted_product_relabel_integer (finListing loop.children.length)
      (subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)) slots
    intro i
    exact (congrArg (fun row : MarkedTowerNumericChildRow =>
      ((if row.2.2 then row.2.1 else 1 : Nat) : Int)*
        table row.1 row.2.1 row.2.2 (depth+1)
          (fun j => (signatures (slots.forward i) j).val))
      (marked_tower_numeric_root_ENTIRE_fat_child_row_coordinates vertices header marks loop i)).symm
  rw [products,
    marked_tower_numeric_root_ENTIRE_ordered_signature_hard_residual vertices header marks loop,
    marked_tower_numeric_root_ENTIRE_ordered_signature_lift_product vertices header marks loop]


theorem marked_tower_numeric_root_ENTIRE_realized_vertex_count :
    let frame := markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)
    frame.vertices.elements.length=markedTowerOrderedNumericParentSize loop := by
  let frame := markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)
  let labels := markedTowerNumericRootEntrySlotLabels vertices header marks loop
  have count := bijection_listing_length (markedTowerNumericRootProfileSlotListing loop) frame.vertices
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  change frame.vertices.elements.length=_
  rw [←count]
  unfold markedTowerNumericRootProfileSlotListing
  rw [fr505_option_length]
  simp only [sumListing,List.length_append,List.length_map,fin_listing_length,markedTowerOrderedNumericParentSize]
  omega

theorem marked_tower_numeric_root_ENTIRE_realized_marked_singleton_count :
    let frame := markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)
    selectionSize frame.vertices.elements (markedTowerPhysicalSingletonSlots frame marks)=loop.sigma := by
  let frame := markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)
  exact (marked_tower_physical_ENTIRE_own_mark_color_literal_sigma vertices frame marks).symm.trans
    (marked_tower_numeric_root_ENTIRE_entry_shape_own_color_populations vertices header marks loop true)

end RootOrderedSignatures

/-- Literal R degree words transported only by the proved dimensions. -/
def markedTowerRootDegreeEqualDimensionsLabels (first second children otherChildren : Nat)
    (size : first=second) (arity : children=otherChildren) :
    LabelIso (Fin children → Fin (first-1+1)) (Fin otherChildren → Fin (second-1+1)) := by
  cases size
  cases arity
  exact ⟨id,id,fun _ => rfl,fun _ => rfl⟩

theorem marked_tower_root_ENTIRE_equal_dimensions_degree_coordinates (first second children otherChildren : Nat)
    (size : first=second) (arity : children=otherChildren)
    (degrees : Fin children → Fin (first-1+1)) (i : Fin otherChildren) :
    ((markedTowerRootDegreeEqualDimensionsLabels first second children otherChildren size arity).forward degrees i).val=
      (degrees ((finLabelIso arity).backward i)).val := by
  cases size
  cases arity
  rfl

theorem marked_tower_root_ENTIRE_sparse_R_equal_dimensions_weighted
    (first second children otherChildren mu otherMu : Nat)
    (size : first=second) (arity : children=otherChildren) (marked : mu=otherMu)
    (weight : (Fin children → Fin (first-1+1)) → Nat)
    (otherWeight : (Fin otherChildren → Fin (second-1+1)) → Nat)
    (same : ∀ degrees,weight degrees=otherWeight
      ((markedTowerRootDegreeEqualDimensionsLabels first second children otherChildren size arity).forward degrees)) :
    ((levelRootNativeSparseTable first children mu).map (fun entry => entry.2*weight entry.1)).sum=
      ((levelRootNativeSparseTable second otherChildren otherMu).map (fun entry => entry.2*otherWeight entry.1)).sum := by
  cases size
  cases arity
  cases marked
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry _
  exact congrArg (fun value => entry.2*value) (same entry.1)

/-- The root's numeric coefficient uses the actual sparse R table, all ordered
    signatures and the exact independent fat-mark restriction. -/
noncomputable def markedTowerOrderedNumericRootWRCoefficient {plain proper : Nat}
    (loop : MarkedTowerNumericRootProfileLoop plain proper)
    (table : ∀ _size _marks : Nat,Bool → (d : Nat) → (Fin d → Nat) → Int) : Nat :=
  ((levelRootNativeSparseTable (markedTowerOrderedNumericParentSize loop) loop.children.length loop.sigma).map
    (fun entry => entry.2 * (if (∀ row∈loop.children,0<row.2.1) then
      markedTowerOrderedNumericWSignatureConvolution loop 0 (fun i => Fin.elim0 i) 0
        (fun i => ((entry.1 i).val,false)) table else 0).toNat)).sum

section RootNumericR
variable {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
variable (loop : MarkedTowerNumericRootProfileLoop
  (markedTowerNumericProperColorPool vertices header marks false).elements.length
  (markedTowerNumericProperColorPool vertices header marks true).elements.length)

noncomputable def markedTowerNumericRootOrderedDegreeLabels :
    let frame := markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)
    LabelIso
      (Fin (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) → Fin (frame.vertices.elements.length-1+1))
      (Fin loop.children.length → Fin (markedTowerOrderedNumericParentSize loop-1+1)) :=
  markedTowerRootDegreeEqualDimensionsLabels _ _ _ _
    (marked_tower_numeric_root_ENTIRE_realized_vertex_count vertices header marks loop)
    (marked_tower_numeric_root_ENTIRE_realized_child_count vertices header marks loop)

theorem marked_tower_numeric_root_ENTIRE_ordered_source_input_degree_coordinates
    (degrees :
      let frame := markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)
      Fin (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) → Fin (frame.vertices.elements.length-1+1)) :
    markedTowerNumericRootOrderedSourceInputs vertices header marks loop (markedTowerRootDegreeFULLKey degrees)=
      fun i => (((markedTowerNumericRootOrderedDegreeLabels vertices header marks loop).forward degrees i).val,false) := by
  let frame := markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)
  let indexing := markedTowerNumericRootChildIndexing vertices header marks loop
  have count := marked_tower_numeric_root_ENTIRE_realized_child_count vertices header marks loop
  funext i
  have index : (markedTowerPhysicalNativeFatChildIndexLabels frame indexing).backward
      ((markedTowerNumericRootFatChildLabels vertices header marks loop).forward i)=
        (finLabelIso count).backward i := by
    change (finLabelIso count).backward
      ((markedTowerNumericRootChildSlotLabels vertices header marks loop).backward
        ((markedTowerNumericRootChildSlotLabels vertices header marks loop).forward i))=_
    rw [LabelIso.left_inverse]
  change ((degrees ((markedTowerPhysicalNativeFatChildIndexLabels frame indexing).backward
    ((markedTowerNumericRootFatChildLabels vertices header marks loop).forward i))).val,false)=_
  rw [index]
  exact congrArg (fun n : Nat => (n,false))
    (marked_tower_root_ENTIRE_equal_dimensions_degree_coordinates _ _ _ _
      (marked_tower_numeric_root_ENTIRE_realized_vertex_count vertices header marks loop) count degrees i).symm

/-- Every literal R degree key and its complete physical W convolution are
    transported to pure numeric rows; no physical allocation survives here. -/
theorem marked_tower_original_root_ENTIRE_physical_R_W_coefficient_ordered_numeric
    (table : ∀ _size _marks : Nat,Bool → (d : Nat) → (Fin d → Nat) → Int) :
    let frame := markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)
    markedTowerPhysicalRootWRCoefficient vertices frame marks
      (markedTowerNumericRootChildIndexing vertices header marks loop) table=
      markedTowerOrderedNumericRootWRCoefficient loop table := by
  let frame := markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericRootEntryShape vertices header marks loop)
  unfold markedTowerPhysicalRootWRCoefficient markedTowerOrderedNumericRootWRCoefficient
  dsimp only
  refine marked_tower_root_ENTIRE_sparse_R_equal_dimensions_weighted
    frame.vertices.elements.length (markedTowerOrderedNumericParentSize loop)
    (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) loop.children.length
    (selectionSize frame.vertices.elements (markedTowerPhysicalSingletonSlots frame marks)) loop.sigma
    (marked_tower_numeric_root_ENTIRE_realized_vertex_count vertices header marks loop)
    (marked_tower_numeric_root_ENTIRE_realized_child_count vertices header marks loop)
    (marked_tower_numeric_root_ENTIRE_realized_marked_singleton_count vertices header marks loop)
    (fun degrees => (if (∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q) then
      markedTowerPhysicalMixedEntryWSignatureConvolution vertices frame marks
        (markedTowerNumericRootChildIndexing vertices header marks loop) (markedTowerRootDegreeFULLKey degrees)
        0 (fun i => Fin.elim0 i) table else 0).toNat)
    (fun degrees => (if (∀ row∈loop.children,0<row.2.1) then
      markedTowerOrderedNumericWSignatureConvolution loop 0 (fun i => Fin.elim0 i) 0
        (fun i => ((degrees i).val,false)) table else 0).toNat) ?_
  intro degrees
  rw [marked_tower_original_root_ENTIRE_W_convolution_ordered_numeric_signatures vertices header marks loop,
    marked_tower_numeric_root_ENTIRE_ordered_source_input_degree_coordinates vertices header marks loop degrees]
  have guard := marked_tower_numeric_root_ENTIRE_fat_mark_guard_iff_child_positive vertices header marks loop
  dsimp only at guard
  rw [guard]
  simp only [markedTowerRootDegreeFULLKey,Nat.zero_sub]
  rfl


/-- A root term with only numeric rows, sparse R and W signature observations. -/
noncomputable def markedTowerOrderedNumericRootWTerm {plain proper : Nat}
    (loop : MarkedTowerNumericRootProfileLoop plain proper)
    (table : ∀ _size _marks : Nat,Bool → (d : Nat) → (Fin d → Nat) → Int) : Nat :=
  markedTowerNumericRootOrderedAllocationFactor loop * markedTowerOrderedNumericRootWRCoefficient loop table

theorem marked_tower_original_root_ENTIRE_physical_W_term_ordered_numeric
    (table : ∀ _size _marks : Nat,Bool → (d : Nat) → (Fin d → Nat) → Int) :
    markedTowerRootArithmeticWRTerm vertices header marks loop table=
      markedTowerOrderedNumericRootWTerm loop table := by
  unfold markedTowerRootArithmeticWRTerm markedTowerOrderedNumericRootWTerm
  dsimp only
  rw [marked_tower_original_root_ENTIRE_physical_R_W_coefficient_ordered_numeric vertices header marks loop]

end RootNumericR

noncomputable def markedTowerOrderedNumericRootWRowAccumulator (plain proper : Nat)
    (table : ∀ _size _marks : Nat,Bool → (d : Nat) → (Fin d → Nat) → Int)
    (sigma j sing : Nat) : Nat :=
  ((fixedWordCandidates (markedTowerReturnedArithmeticChildCandidates plain proper) j).map (fun rows =>
    if valid : MarkedTowerRootArithmeticLoopCandidateValid plain proper (sing,sigma,rows) then
      markedTowerOrderedNumericRootWTerm
        (markedTowerRootArithmeticLoopFromRaw ⟨(sing,sigma,rows),valid⟩) table else 0)).sum

/-- All literal sigma/J/sing groups, with no physical shape or code parameters. -/
noncomputable def markedTowerOrderedNumericRootWCensus (plain proper : Nat)
    (table : ∀ _size _marks : Nat,Bool → (d : Nat) → (Fin d → Nat) → Int) : Nat :=
  ((List.range (proper+1)).map (fun sigma =>
    ((List.range (proper+1)).map (fun j =>
      ((List.range (plain+1)).map (fun sing =>
        markedTowerOrderedNumericRootWRowAccumulator plain proper table sigma j sing / Factorial j)).sum)).sum)).sum

section WholeRootNumericCensus
variable {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)

theorem marked_tower_original_root_ENTIRE_physical_W_row_accumulator_ordered_numeric
    (table : ∀ _size _marks : Nat,Bool → (d : Nat) → (Fin d → Nat) → Int) (sigma j sing : Nat) :
    markedTowerRootArithmeticWOrderedRowNumerator vertices header marks table sigma j sing=
      markedTowerOrderedNumericRootWRowAccumulator
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length table sigma j sing := by
  unfold markedTowerRootArithmeticWOrderedRowNumerator markedTowerOrderedNumericRootWRowAccumulator
  dsimp only
  simp only [marked_tower_original_root_ENTIRE_physical_W_term_ordered_numeric vertices header marks]

theorem marked_tower_original_root_ENTIRE_physical_W_census_ordered_numeric
    (table : ∀ _size _marks : Nat,Bool → (d : Nat) → (Fin d → Nat) → Int) :
    markedTowerRootArithmeticMarkedJGroupedWRCensus vertices header marks table=
      markedTowerOrderedNumericRootWCensus
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length table := by
  unfold markedTowerRootArithmeticMarkedJGroupedWRCensus markedTowerOrderedNumericRootWCensus
  dsimp only
  simp only [marked_tower_original_root_ENTIRE_physical_W_row_accumulator_ordered_numeric vertices header marks]

/-- ENTIRE original root graphs equal the pure ordered numeric W/R census;
    all original physical stocks and pins are discharged by the inverse maps. -/
theorem marked_tower_original_root_ENTIRE_ordered_numeric_W_R_census :
    (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.length=
      markedTowerOrderedNumericRootWCensus
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length
        (fun size proper em d h => (markedTowerNumericWSizeEvaluator size proper em d h : Int)) := by
  rw [marked_tower_original_root_ENTIRE_marked_J_literal_row_W_census,
    marked_tower_original_root_ENTIRE_physical_W_census_ordered_numeric]

/-- The complete pure numeric accumulator has exact final J! division. -/
theorem marked_tower_original_root_ENTIRE_ordered_numeric_W_R_group_divmod (sigma j sing : Nat)
    (sigmaBound : sigma<(markedTowerNumericProperColorPool vertices header marks true).elements.length+1)
    (arityBound : j<(markedTowerNumericProperColorPool vertices header marks false).elements.length+
      (markedTowerNumericProperColorPool vertices header marks true).elements.length+1)
    (singBound : sing<(markedTowerNumericProperColorPool vertices header marks false).elements.length+1) :
    let acc := markedTowerOrderedNumericRootWRowAccumulator
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length
      (fun size proper em d h => (markedTowerNumericWSizeEvaluator size proper em d h : Int)) sigma j sing
    acc % Factorial j=0 ∧ acc / Factorial j=
      markedTowerRootArithmeticDimensionGraphCensus vertices header marks sigma j sing := by
  rw [←marked_tower_original_root_ENTIRE_physical_W_row_accumulator_ordered_numeric vertices header marks]
  exact marked_tower_original_root_ENTIRE_literal_row_W_group_divmod vertices header marks sigma j sing
    sigmaBound arityBound singBound

/-- Every shared-cache W read also computes the pure numeric entire-root census.
    The actual parent execution/threading remains a separate interface. -/
theorem marked_tower_original_root_ENTIRE_ordered_numeric_shared_W_R_census
    (cache : MarkedTowerWCache) (models : MarkedTowerWCacheModels cache) :
    (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.length=
      markedTowerOrderedNumericRootWCensus
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length
        (fun size proper em d h => standaloneCfgDictionaryRead (markedTowerWCachedSource size proper em d cache).1 h) := by
  rw [marked_tower_original_root_ENTIRE_marked_J_literal_row_shared_W_census vertices header marks cache models,
    marked_tower_original_root_ENTIRE_physical_W_census_ordered_numeric]

end WholeRootNumericCensus
end ReducibleFlow.Formal


/-! FR506: complete root key-first dynamic child and shared parent execution. -/

namespace ReducibleFlow.Formal
open Classical

public theorem fr506_nat_scale_toNat (n : Nat) (z : Int) : ((n : Int)*z).toNat=n*z.toNat := by
  cases z with
  | ofNat k =>
    change ((n : Int)*(k : Int)).toNat=n*k
    rw [←Int.natCast_mul,Int.toNat_natCast]
  | negSucc k =>
    change ((n : Int)*(-(k+1 : Nat) : Int)).toNat=n*0
    rw [Int.mul_neg,←Int.natCast_mul,Int.toNat_neg_natCast,Nat.mul_zero]

public theorem fr506_root_hard {plain proper : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain proper)
    (signatures : MarkedTowerOrderedNumericChildFullSignatures loop 0) :
    markedTowerOrderedNumericSignatureHardResidual loop 0 (fun i => Fin.elim0 i) 0 signatures=1 := by
  simp [markedTowerOrderedNumericSignatureHardResidual,numericColorPopulationCoefficient,finListing,Factorial]

/-- Depth-zero roster recursion retains all actual W signatures and sequential
    remaining-label choices; the empty ancestor histogram has no hard factor. -/
theorem marked_tower_native_root_ENTIRE_fixed_roster_W_convolution {plain proper : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain proper) (free marks : Nat)
    (inputs : Fin loop.children.length → Nat×Bool) :
    weightedTableLookup (markedTowerNativeFixedRowChildEntries 0 loop.children
      ((finListing loop.children.length).elements.map inputs) free marks) (fun i => Fin.elim0 i)=
      markedTowerNumericWRemainingPoolChildConvolution markedTowerNumericWSizeEvaluator
        loop free marks 0 (fun i => Fin.elim0 i) 0 inputs := by
  rw [marked_tower_numeric_W_ENTIRE_sparse_child_convolution_exact]
  unfold weightedTableLookup
  rw [marked_tower_native_ENTIRE_actual_roster_recursion_original_prefix]
  unfold weightedTableObservation markedTowerNumericWChildPrefixEntries markedTowerNumericWSparseChildConvolution
  simp only [List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro signatures _
  have same : markedTowerNumericWChildPrefix loop 0 signatures=(fun i => Fin.elim0 i) := by
    funext i
    exact Fin.elim0 i
  simp only [same,ite_true,Int.mul_one,fr506_root_hard,Int.natCast_one,Int.one_mul]

/-- The depth-zero recursive observation equals the pure W convolution after
    the two literal sequential color multinomials. -/
theorem marked_tower_native_root_ENTIRE_fixed_roster_allocation_W {plain proper : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain proper) (free marks : Nat)
    (inputs : Fin loop.children.length → Nat×Bool) :
    weightedTableLookup (markedTowerNativeFixedRowChildEntries 0 loop.children
      ((finListing loop.children.length).elements.map inputs) free marks) (fun i => Fin.elim0 i)=
      ((numericSequentialMultinomial free (loop.children.map (fun row => row.1-row.2.1))*
        numericSequentialMultinomial marks (loop.children.map (fun row => row.2.1)) : Nat) : Int)*
        markedTowerOrderedNumericWSignatureConvolution loop 0 (fun i => Fin.elim0 i) 0 inputs
          (fun size proper em d h => (markedTowerNumericWSizeEvaluator size proper em d h : Int)) := by
  rw [marked_tower_native_root_ENTIRE_fixed_roster_W_convolution]
  have tables : markedTowerNumericWSizeEvaluator=markedTowerNumericEntryDesignatedWCensus := by
    funext size marks em depth hist
    exact marked_tower_numeric_W_ENTIRE_physical_size_evaluator_exact size marks em depth hist
  rw [tables,marked_tower_numeric_W_ENTIRE_remaining_pool_FULL_signature_convolution]
  apply congrArg (fun value : Int => _*value)
  unfold markedTowerOrderedNumericWSignatureConvolution markedTowerOrderedNumericMixedEntrySignatureHistogramConvolution
  simp only [←marked_tower_numeric_returned_ENTIRE_mixed_entry_designated_W_census]

/-- Numeric R keys are emitted as the literal ordinal degree lists used by the
    root's child call. No physical frame or child code occurs in this table. -/
noncomputable def markedTowerNativeRootDegreeTable (sigma sing j : Nat) : List (List Nat×Nat) :=
  (levelRootNativeSparseTable (sing+sigma+j+1) j sigma).map (fun entry =>
    ((finListing j).elements.map (fun i => (entry.1 i).val),entry.2))

noncomputable def markedTowerNativeRootFixedRowCoefficient (sigma sing : Nat)
    (rows : List MarkedTowerNumericChildRow) (free proper : Nat) : Nat :=
  ((markedTowerNativeRootDegreeTable sigma sing rows.length).map (fun entry =>
    entry.2*(weightedTableLookup (markedTowerNativeFixedRowChildEntries 0 rows
      (entry.1.map (fun t => (t,false))) free proper) (fun i => Fin.elim0 i)).toNat)).sum

/-- Each complete original ordered root term is computed by sparse R keys and
    the actual fixed-roster child recursion on the remaining two color pools. -/
theorem marked_tower_native_root_ENTIRE_ordered_term_actual_roster {plain proper : Nat}
    (loop : MarkedTowerNumericRootProfileLoop plain proper) :
    markedTowerOrderedNumericRootWTerm loop
      (fun size proper em d h => (markedTowerNumericWSizeEvaluator size proper em d h : Int))=
      if (∀ row∈loop.children,0<row.2.1) then
        (Binomial plain loop.sing*Binomial proper loop.sigma)*
          markedTowerNativeRootFixedRowCoefficient loop.sigma loop.sing loop.children
            (plain-loop.sing) (proper-loop.sigma) else 0 := by
  unfold markedTowerOrderedNumericRootWTerm markedTowerOrderedNumericRootWRCoefficient
    markedTowerNativeRootFixedRowCoefficient markedTowerNativeRootDegreeTable
  simp only [List.map_map,Function.comp_def,markedTowerOrderedNumericParentSize]
  by_cases positive : ∀ row∈loop.children,0<row.2.1
  · simp only [ite_eq_left positive]
    rw [←sum_map_mul_left_nat,←sum_map_mul_left_nat]
    apply congrArg List.sum
    apply List.map_congr_left
    intro entry _
    rw [marked_tower_native_root_ENTIRE_fixed_roster_allocation_W,fr506_nat_scale_toNat]
    unfold markedTowerNumericRootOrderedAllocationFactor
    ac_rfl
  · simp only [ite_eq_right positive,Int.toNat_zero,Nat.mul_zero,sum_map_zero_weights]


def MarkedTowerRootAcceptedOrderedRows (plain proper sigma sing : Nat)
    (rows : List MarkedTowerNumericChildRow) : Prop :=
  MarkedTowerRootArithmeticLoopCandidateValid plain proper (sing,sigma,rows) ∧
    ∀ row∈rows,0<row.2.1

public theorem fr506_word_supported {A : Type} (alphabet : List A) (word : List A)
    (supported : ∀ a∈word,a∈alphabet) : word∈fixedWordCandidates alphabet word.length := by
  induction word with
  | nil => exact List.mem_singleton.mpr rfl
  | cons a word ih =>
    exact List.mem_flatMap.mpr ⟨a,supported a List.mem_cons_self,
      List.mem_map.mpr ⟨word,ih (fun b member => supported b (List.mem_cons_of_mem a member)),rfl⟩⟩

public theorem fr506_alphabet_nodup (plain marks : Nat) :
    (markedTowerReturnedArithmeticChildCandidates plain marks).Nodup := by
  apply flatMap_nodup_on (List.nodup_range)
  · intro size
    apply flatMap_nodup_on (List.nodup_range)
    · intro marked
      exact nodup_map_on boolListing.nodup
        (fun a _ b _ same => congrArg (fun row : MarkedTowerNumericChildRow => row.2.2) same)
    · intro a _ b _ different x hx y hy same
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hy
      exact different (congrArg (fun row : MarkedTowerNumericChildRow => row.2.1) same)
  · intro a _ b _ different x hx y hy same
    obtain ⟨xmark,_,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨ymark,_,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hy
    exact different (congrArg (fun row : MarkedTowerNumericChildRow => row.1) same)

public theorem fr506_row_split (rows : List MarkedTowerNumericChildRow)
    (bounded : ∀ row∈rows,row.2.1≤row.1) :
    (rows.map (fun row => row.1-row.2.1)).sum+(rows.map (fun row => row.2.1)).sum=
      (rows.map (fun row => row.1)).sum := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    have first := bounded row List.mem_cons_self
    have tail := ih (fun r member => bounded r (List.mem_cons_of_mem row member))
    simp only [List.map_cons,List.sum_cons]
    omega

/-- Both independently enumerated root row stocks contain precisely the same
    accepted complete words, once each, with all physical colors retained. -/
theorem marked_tower_native_root_ENTIRE_dynamic_row_stock_permutation
    (plain proper sigma sing j : Nat) :
    ((fixedWordCandidates (markedTowerReturnedArithmeticChildCandidates plain proper) j).filter
      (fun rows => decide (MarkedTowerRootAcceptedOrderedRows plain proper sigma sing rows))).Perm
    ((markedTowerNumericWChildRowIteration j (plain+proper-sigma-sing) (proper-sigma)).filter
      (fun rows => decide (MarkedTowerRootAcceptedOrderedRows plain proper sigma sing rows))) := by
  apply (List.perm_ext_iff_of_nodup
    ((fixed_word_candidates_nodup (fr506_alphabet_nodup _ _) j).sublist List.filter_sublist)
    ((marked_tower_numeric_W_ENTIRE_dynamic_child_rows_nodup j _ _).sublist List.filter_sublist)).mpr
  intro rows
  simp only [List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨global,accepted⟩
    refine ⟨?_,accepted⟩
    apply (marked_tower_numeric_W_ENTIRE_dynamic_child_rows_membership j _ _ rows).mpr
    have split := fr506_row_split rows (fun row member => by have guard := accepted.1.2.2 row member; omega)
    refine ⟨fixed_word_candidates_length global,by have a := accepted.1.1; have b := accepted.1.2.1; dsimp at a b; omega,
      by have b := accepted.1.2.1; dsimp at b; omega,?_⟩
    intro row member
    have guard := accepted.1.2.2 row member
    exact ⟨guard.1,accepted.2 row member,by omega⟩
  · rintro ⟨dynamic,accepted⟩
    refine ⟨?_,accepted⟩
    have iteration := (marked_tower_numeric_W_ENTIRE_dynamic_child_rows_membership j _ _ rows).mp dynamic
    let loop := markedTowerRootArithmeticLoopFromRaw ⟨(sing,sigma,rows),accepted.1⟩
    have bounds := marked_tower_root_ENTIRE_arithmetic_loop_bounds loop
    have supported := fr506_word_supported (markedTowerReturnedArithmeticChildCandidates plain proper) rows (by
      intro row member
      have bounded := bounds.2.2.2 row member
      apply List.mem_flatMap.mpr
      refine ⟨row.1,List.mem_range.mpr (by omega),List.mem_flatMap.mpr ⟨row.2.1,List.mem_range.mpr (by omega),?_⟩⟩
      exact List.mem_map.mpr ⟨row.2.2,boolListing.complete _,rfl⟩)
    rw [iteration.1] at supported
    exact supported

public theorem fr506_options_invalid (row : MarkedTowerNumericChildRow) (free proper depth : Nat)
    (input : Nat×Bool)
    (invalid : ¬(bitValue row.2.2≤row.2.1 ∧ row.2.1+bitValue (!row.2.2)≤row.1)) :
    markedTowerNativeChildOptions row free proper depth input=[] := by
  unfold markedTowerNativeChildOptions
  rw [marked_tower_numeric_W_ENTIRE_sparse_invalid_state_empty _ _ _ _ invalid]
  dsimp only
  simp only [List.flatMap_nil,ite_self]

public theorem fr506_fixed_row_invalid (depth : Nat) (rows : List MarkedTowerNumericChildRow)
    (inputs : List (Nat×Bool)) (free proper : Nat)
    (invalid : ∃ row∈rows,¬(bitValue row.2.2≤row.2.1 ∧ row.2.1+bitValue (!row.2.2)≤row.1)) :
    markedTowerNativeFixedRowChildEntries depth rows inputs free proper=[] := by
  induction rows generalizing inputs free proper with
  | nil => obtain ⟨row,member,_⟩ := invalid; cases member
  | cons first rows ih =>
    obtain ⟨row,member,bad⟩ := invalid
    rcases List.mem_cons.mp member with same | tail
    · subst row
      rw [markedTowerNativeFixedRowChildEntries,fr506_options_invalid _ _ _ _ _ bad]
      rfl
    · unfold markedTowerNativeFixedRowChildEntries
      have branches : (fun inherited => markedTowerHistogramShift depth inherited
          (markedTowerNativeFixedRowChildEntries depth rows inputs.tail
            (free-(first.1-first.2.1)) (proper-first.2.1)))=(fun _ => []) := by
        funext inherited
        rw [ih _ _ _ ⟨row,tail,bad⟩]
        rfl
      rw [branches]
      unfold weightedTableBind weightedTableScale
      simp

/-- Every dynamic row with genuine child entry states derives the original
    root allocation equations, rather than assuming the root grammar. -/
theorem marked_tower_native_root_ENTIRE_dynamic_rows_derive_acceptance
    (plain proper sigma sing j : Nat) (sigmaBound : sigma≤proper) (singBound : sing≤plain)
    (rows : List MarkedTowerNumericChildRow)
    (member : rows∈markedTowerNumericWChildRowIteration j (plain+proper-sigma-sing) (proper-sigma))
    (states : ∀ row∈rows,bitValue row.2.2≤row.2.1 ∧ row.2.1+bitValue (!row.2.2)≤row.1) :
    MarkedTowerRootAcceptedOrderedRows plain proper sigma sing rows := by
  obtain ⟨arity,sizes,marked,guards⟩ :=
    (marked_tower_numeric_W_ENTIRE_dynamic_child_rows_membership _ _ _ rows).mp member
  have split := fr506_row_split rows (fun row member => (guards row member).2.2)
  refine ⟨⟨by dsimp; omega,by dsimp; omega,?_⟩,?_⟩
  · intro row member
    exact ⟨(guards row member).1,(states row member).1,(states row member).2⟩
  · intro row member
    exact (guards row member).2.1

public theorem fr506_sum_filter_zero {A : Type} (rows : List A) (guard : A → Prop)
    [DecidablePred guard] (weight : A → Nat) (zero : ∀ a∈rows,¬guard a → weight a=0) :
    ((rows.filter (fun a => decide (guard a))).map weight).sum=(rows.map weight).sum := by
  induction rows with
  | nil => rfl
  | cons a tail ih =>
    have remaining := ih (fun b included => zero b (List.mem_cons_of_mem a included))
    by_cases hit : guard a
    · simp [hit,remaining]
    · have first := zero a List.mem_cons_self hit
      simp [hit,first,remaining]

noncomputable def markedTowerNativeRootAcceptedRowTerm (plain proper sigma sing : Nat)
    (rows : List MarkedTowerNumericChildRow) : Nat :=
  if MarkedTowerRootAcceptedOrderedRows plain proper sigma sing rows then
    (Binomial plain sing*Binomial proper sigma)*
      markedTowerNativeRootFixedRowCoefficient sigma sing rows (plain-sing) (proper-sigma) else 0

/-- The complete original arithmetic row accumulator uses the actual dynamic
    remaining-size and remaining-mark iteration, with no supplied acceptance. -/
theorem marked_tower_native_root_ENTIRE_row_accumulator_dynamic_rosters
    (plain proper sigma sing j : Nat) (sigmaBound : sigma≤proper) (singBound : sing≤plain) :
    markedTowerOrderedNumericRootWRowAccumulator plain proper
      (fun size proper em d h => (markedTowerNumericWSizeEvaluator size proper em d h : Int)) sigma j sing=
      ((markedTowerNumericWChildRowIteration j (plain+proper-sigma-sing) (proper-sigma)).map
        (fun rows => (Binomial plain sing*Binomial proper sigma)*
          markedTowerNativeRootFixedRowCoefficient sigma sing rows (plain-sing) (proper-sigma))).sum := by
  let weight := markedTowerNativeRootAcceptedRowTerm plain proper sigma sing
  let guard := MarkedTowerRootAcceptedOrderedRows plain proper sigma sing
  have first : markedTowerOrderedNumericRootWRowAccumulator plain proper
      (fun size proper em d h => (markedTowerNumericWSizeEvaluator size proper em d h : Int)) sigma j sing=
      ((fixedWordCandidates (markedTowerReturnedArithmeticChildCandidates plain proper) j).map weight).sum := by
    unfold markedTowerOrderedNumericRootWRowAccumulator
    apply congrArg List.sum
    apply List.map_congr_left
    intro rows _
    by_cases valid : MarkedTowerRootArithmeticLoopCandidateValid plain proper (sing,sigma,rows)
    · rw [dite_eq_left valid,marked_tower_native_root_ENTIRE_ordered_term_actual_roster]
      by_cases positive : ∀ row∈rows,0<row.2.1
      · simp [weight,markedTowerNativeRootAcceptedRowTerm,MarkedTowerRootAcceptedOrderedRows,valid,
          markedTowerRootArithmeticLoopFromRaw]
      · simp [weight,markedTowerNativeRootAcceptedRowTerm,MarkedTowerRootAcceptedOrderedRows,valid,
          markedTowerRootArithmeticLoopFromRaw]
    · simp [valid,weight,markedTowerNativeRootAcceptedRowTerm,MarkedTowerRootAcceptedOrderedRows]
  have zero : ∀ rows,¬guard rows → weight rows=0 := by
    intro rows rejected
    exact ite_eq_right rejected
  rw [first,←fr506_sum_filter_zero _ guard weight (fun rows _ => zero rows)]
  rw [permutation_sum_nat ((marked_tower_native_root_ENTIRE_dynamic_row_stock_permutation plain proper sigma sing j).map weight)]
  rw [fr506_sum_filter_zero _ guard weight (fun rows _ => zero rows)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro rows member
  by_cases accepted : guard rows
  · exact ite_eq_left accepted
  · have invalid : ∃ row∈rows,¬(bitValue row.2.2≤row.2.1 ∧ row.2.1+bitValue (!row.2.2)≤row.1) := by
      apply Classical.byContradiction
      intro none
      apply accepted
      apply marked_tower_native_root_ENTIRE_dynamic_rows_derive_acceptance plain proper sigma sing j sigmaBound singBound rows member
      intro row included
      apply Classical.byContradiction
      intro bad
      exact none ⟨row,included,bad⟩
    rw [show weight rows=0 from ite_eq_right accepted]
    unfold markedTowerNativeRootFixedRowCoefficient
    have empty : ∀ entry : List Nat×Nat,markedTowerNativeFixedRowChildEntries 0 rows
        (entry.1.map (fun t => (t,false))) (plain-sing) (proper-sigma)=[] := by
      intro entry
      exact fr506_fixed_row_invalid _ _ _ _ _ invalid
    simp only [empty,weightedTableLookup,weightedTableObservation,List.map_nil,List.sum_nil,
      Int.toNat_zero,Nat.mul_zero,sum_map_zero_weights]

public theorem fr506_indexed_inputs (inputs : List (Nat×Bool)) (n : Nat) (arity : inputs.length=n) :
    (finListing n).elements.map (fun i => inputs.getD i.val (0,false))=inputs := by
  apply List.ext_getElem
  · simp only [List.length_map,fin_listing_length,arity]
  · intro i first second
    simp only [finListing,List.getElem_map,List.getElem_finRange,Fin.val_cast,
      List.getD_eq_getElem?_getD,List.getElem?_eq_getElem second,Option.getD_some]

public theorem fr506_dynamic_roster_nonnegative
    (plain proper sigma sing j : Nat) (sigmaBound : sigma≤proper) (singBound : sing≤plain)
    (rows : List MarkedTowerNumericChildRow)
    (member : rows∈markedTowerNumericWChildRowIteration j (plain+proper-sigma-sing) (proper-sigma))
    (inputs : List (Nat×Bool)) (arity : inputs.length=j) :
    0≤weightedTableLookup (markedTowerNativeFixedRowChildEntries 0 rows inputs
      (plain-sing) (proper-sigma)) (fun i => Fin.elim0 i) := by
  have count := ((marked_tower_numeric_W_ENTIRE_dynamic_child_rows_membership _ _ _ rows).mp member).1
  by_cases states : ∀ row∈rows,bitValue row.2.2≤row.2.1 ∧ row.2.1+bitValue (!row.2.2)≤row.1
  · have accepted := marked_tower_native_root_ENTIRE_dynamic_rows_derive_acceptance
      plain proper sigma sing j sigmaBound singBound rows member states
    let loop := markedTowerRootArithmeticLoopFromRaw ⟨(sing,sigma,rows),accepted.1⟩
    have indexed := fr506_indexed_inputs inputs rows.length (arity.trans count.symm)
    rw [←indexed]
    change 0≤weightedTableLookup (markedTowerNativeFixedRowChildEntries 0 loop.children
      ((finListing loop.children.length).elements.map (fun i => inputs.getD i.val (0,false)))
      (plain-sing) (proper-sigma)) (fun i => Fin.elim0 i)
    rw [marked_tower_native_root_ENTIRE_fixed_roster_W_convolution]
    exact marked_tower_numeric_W_ENTIRE_remaining_pool_convolution_nonnegative _ _ _ _ _ _ _ _
  · have invalid : ∃ row∈rows,¬(bitValue row.2.2≤row.2.1 ∧ row.2.1+bitValue (!row.2.2)≤row.1) := by
      apply Classical.byContradiction
      intro none
      exact states (fun row included => Classical.byContradiction (fun bad => none ⟨row,included,bad⟩))
    rw [fr506_fixed_row_invalid _ _ _ _ _ invalid]
    exact Int.le_refl 0

public theorem fr506_sum_nonnegative {A : Type} (xs : List A) (f : A → Int)
    (positive : ∀ a∈xs,0≤f a) : 0≤(xs.map f).sum := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Int.add_nonneg (positive a List.mem_cons_self)
      (ih (fun b member => positive b (List.mem_cons_of_mem a member)))

public theorem fr506_sum_toNat {A : Type} (xs : List A) (f : A → Int)
    (positive : ∀ a∈xs,0≤f a) :
    ((xs.map f).sum).toNat=(xs.map (fun a => (f a).toNat)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have tail := fun b member => positive b (List.mem_cons_of_mem a member)
    simp only [List.map_cons,List.sum_cons]
    rw [Int.toNat_add (positive a List.mem_cons_self) (fr506_sum_nonnegative xs f tail),ih tail]

public theorem fr506_R_key_length (sigma sing j : Nat) (entry : List Nat×Nat)
    (member : entry∈markedTowerNativeRootDegreeTable sigma sing j) : entry.1.length=j := by
  obtain ⟨key,_,rfl⟩ := List.mem_map.mp member
  simp only [List.length_map,fin_listing_length]

/-- The literal root key-first integer accumulator: genuine R items multiply
    the complete child res dictionary at empty histogram and actual remaining
    total/marked/free populations. One division follows the entire group. -/
noncomputable def markedTowerNativeRootKeyFirstAccumulator
    (plain proper sigma sing j : Nat) : Int :=
  ((Binomial plain sing*Binomial proper sigma : Nat) : Int)*
    ((markedTowerNativeRootDegreeTable sigma sing j).map (fun entry =>
      (entry.2 : Int)*standaloneCfgDictionaryRead
        (markedTowerNativeChildrenDictionary 0 (entry.1.map (fun t => (t,false)))
          (plain+proper-sigma-sing) (proper-sigma) (plain-sing)) (fun i => Fin.elim0 i))).sum

/-- Signed accumulation, row/key loop exchange and all literal remaining-pool
    child calls compute the entire original root arithmetic group. -/
theorem marked_tower_native_root_ENTIRE_key_first_actual_children_accumulator
    (plain proper sigma sing j : Nat) (sigmaBound : sigma≤proper) (singBound : sing≤plain) :
    (markedTowerNativeRootKeyFirstAccumulator plain proper sigma sing j).toNat=
      markedTowerOrderedNumericRootWRowAccumulator plain proper
        (fun size proper em d h => (markedTowerNumericWSizeEvaluator size proper em d h : Int)) sigma j sing := by
  rw [marked_tower_native_root_ENTIRE_row_accumulator_dynamic_rosters plain proper sigma sing j sigmaBound singBound]
  unfold markedTowerNativeRootKeyFirstAccumulator
  simp only [marked_tower_native_ENTIRE_children_dictionary_dynamic_rows]
  have lengths : ∀ entry∈markedTowerNativeRootDegreeTable sigma sing j,
      (entry.1.map (fun t => (t,false))).length=j := by
    intro entry included
    simp only [List.length_map,fr506_R_key_length sigma sing j entry included]
  have dictionaryRows : ∀ entry∈markedTowerNativeRootDegreeTable sigma sing j,
      ((markedTowerNumericWChildRowIteration (entry.1.map (fun t => (t,false))).length
          (plain+proper-sigma-sing) (proper-sigma)).map (fun rows =>
        weightedTableLookup (markedTowerNativeFixedRowChildEntries 0 rows (entry.1.map (fun t => (t,false)))
          (plain-sing) (proper-sigma)) (fun i => Fin.elim0 i))).sum=
      ((markedTowerNumericWChildRowIteration j (plain+proper-sigma-sing) (proper-sigma)).map (fun rows =>
        weightedTableLookup (markedTowerNativeFixedRowChildEntries 0 rows (entry.1.map (fun t => (t,false)))
          (plain-sing) (proper-sigma)) (fun i => Fin.elim0 i))).sum := by
    intro entry included
    rw [lengths entry included]
  rw [show ((markedTowerNativeRootDegreeTable sigma sing j).map (fun entry =>
      (entry.2 : Int)*((markedTowerNumericWChildRowIteration (entry.1.map (fun t => (t,false))).length
          (plain+proper-sigma-sing) (proper-sigma)).map (fun rows =>
        weightedTableLookup (markedTowerNativeFixedRowChildEntries 0 rows (entry.1.map (fun t => (t,false)))
          (plain-sing) (proper-sigma)) (fun i => Fin.elim0 i))).sum))=
    ((markedTowerNativeRootDegreeTable sigma sing j).map (fun entry =>
      (entry.2 : Int)*((markedTowerNumericWChildRowIteration j
          (plain+proper-sigma-sing) (proper-sigma)).map (fun rows =>
        weightedTableLookup (markedTowerNativeFixedRowChildEntries 0 rows (entry.1.map (fun t => (t,false)))
          (plain-sing) (proper-sigma)) (fun i => Fin.elim0 i))).sum)) from
      List.map_congr_left (fun entry included => congrArg (fun z : Int => (entry.2 : Int)*z) (dictionaryRows entry included))]
  rw [fr506_nat_scale_toNat,sum_map_mul_left_nat]
  apply congrArg (fun value => (Binomial plain sing*Binomial proper sigma)*value)
  simp only [←sum_map_mul_left_integer]
  rw [sum_map_exchange_integer,fr506_sum_toNat]
  · apply congrArg List.sum
    apply List.map_congr_left
    intro rows member
    rw [fr506_sum_toNat]
    · unfold markedTowerNativeRootFixedRowCoefficient
      have arity := ((marked_tower_numeric_W_ENTIRE_dynamic_child_rows_membership _ _ _ rows).mp member).1
      rw [arity]
      simp only [fr506_nat_scale_toNat]
    · intro entry included
      exact Int.mul_nonneg (Int.natCast_nonneg _)
        (fr506_dynamic_roster_nonnegative plain proper sigma sing j sigmaBound singBound rows member _ (lengths entry included))
  · intro rows member
    exact fr506_sum_nonnegative _ _ (fun entry included => Int.mul_nonneg (Int.natCast_nonneg _)
      (fr506_dynamic_roster_nonnegative plain proper sigma sing j sigmaBound singBound rows member _ (lengths entry included)))

/-- Every signed root group is nonnegative before the source divides it. -/
theorem marked_tower_native_root_ENTIRE_key_first_accumulator_nonnegative
    (plain proper sigma sing j : Nat) (sigmaBound : sigma≤proper) (singBound : sing≤plain) :
    0≤markedTowerNativeRootKeyFirstAccumulator plain proper sigma sing j := by
  unfold markedTowerNativeRootKeyFirstAccumulator
  apply Int.mul_nonneg (Int.natCast_nonneg _)
  apply fr506_sum_nonnegative
  intro entry included
  apply Int.mul_nonneg (Int.natCast_nonneg _)
  rw [marked_tower_native_ENTIRE_children_dictionary_dynamic_rows]
  have length : (entry.1.map (fun t => (t,false))).length=j := by
    simp only [List.length_map,fr506_R_key_length sigma sing j entry included]
  rw [length]
  exact fr506_sum_nonnegative _ _ (fun rows member =>
    fr506_dynamic_roster_nonnegative plain proper sigma sing j sigmaBound singBound rows member _ length)

/-- Actual _tt_children early rejections force the whole signed root group
    to vanish, for every R key and every otherwise independent row choice. -/
theorem marked_tower_native_root_ENTIRE_key_first_early_rejection
    (plain proper sigma sing j : Nat)
    (rejected : (j=0 ∧ (plain+proper-sigma-sing≠0 ∨ proper-sigma≠0)) ∨
      proper-sigma<j ∨ plain+proper-sigma-sing<2*j) :
    markedTowerNativeRootKeyFirstAccumulator plain proper sigma sing j=0 := by
  unfold markedTowerNativeRootKeyFirstAccumulator
  have zero : ∀ entry∈markedTowerNativeRootDegreeTable sigma sing j,
      standaloneCfgDictionaryRead
        (markedTowerNativeChildrenDictionary 0 (entry.1.map (fun t => (t,false)))
          (plain+proper-sigma-sing) (proper-sigma) (plain-sing)) (fun i => Fin.elim0 i)=0 := by
    intro entry included
    rw [marked_tower_native_ENTIRE_children_dictionary_dynamic_rows]
    have length : (entry.1.map (fun t => (t,false))).length=j := by
      simp only [List.length_map,fr506_R_key_length sigma sing j entry included]
    rw [length,marked_tower_numeric_W_ENTIRE_dynamic_child_rows_early_rejection j _ _ rejected]
    rfl
  have terms := List.map_congr_left (fun entry included =>
    congrArg (fun z : Int => (entry.2 : Int)*z) (zero entry included))
  rw [terms]
  simp only [Int.mul_zero,sum_map_zero_integer]

/-- The complete root evaluator sums each genuine signed R/child accumulator
    after its single whole-group J! division. -/
noncomputable def markedTowerNativeRootKeyFirstCensus (plain proper : Nat) : Nat :=
  ((List.range (proper+1)).map (fun sigma =>
    ((List.range (proper+1)).map (fun j =>
      ((List.range (plain+1)).map (fun sing =>
        (markedTowerNativeRootKeyFirstAccumulator plain proper sigma sing j).toNat / Factorial j)).sum)).sum)).sum

theorem marked_tower_native_root_ENTIRE_numeric_census_key_first (plain proper : Nat) :
    markedTowerOrderedNumericRootWCensus plain proper
      (fun size proper em d h => (markedTowerNumericWSizeEvaluator size proper em d h : Int))=
      markedTowerNativeRootKeyFirstCensus plain proper := by
  unfold markedTowerOrderedNumericRootWCensus markedTowerNativeRootKeyFirstCensus
  apply congrArg List.sum
  apply List.map_congr_left
  intro sigma sigmaMember
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  apply congrArg List.sum
  apply List.map_congr_left
  intro sing singMember
  have sigmaBound := List.mem_range.mp sigmaMember
  have singBound := List.mem_range.mp singMember
  rw [marked_tower_native_root_ENTIRE_key_first_actual_children_accumulator plain proper sigma sing j (by omega) (by omega)]

section OriginalRootKeyFirst
variable {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)

/-- ALL original root graphs are counted by the genuine key-first child
    recursion, on actual independently recovered physical label populations. -/
theorem marked_tower_original_root_ENTIRE_key_first_actual_children_census :
    (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.length=
      markedTowerNativeRootKeyFirstCensus
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length := by
  rw [marked_tower_original_root_ENTIRE_ordered_numeric_W_R_census,
    marked_tower_native_root_ENTIRE_numeric_census_key_first]

/-- The literal signed key-first source accumulator is a genuine whole-group
    factorial multiple; its quotient is the entire original dimension census. -/
theorem marked_tower_original_root_ENTIRE_key_first_actual_children_group_divmod (sigma j sing : Nat)
    (sigmaBound : sigma<(markedTowerNumericProperColorPool vertices header marks true).elements.length+1)
    (arityBound : j<(markedTowerNumericProperColorPool vertices header marks false).elements.length+
      (markedTowerNumericProperColorPool vertices header marks true).elements.length+1)
    (singBound : sing<(markedTowerNumericProperColorPool vertices header marks false).elements.length+1) :
    let acc := markedTowerNativeRootKeyFirstAccumulator
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length sigma sing j
    acc % (Factorial j : Int)=0 ∧ acc / (Factorial j : Int)=
      (markedTowerRootArithmeticDimensionGraphCensus vertices header marks sigma j sing : Int) := by
  have positive := marked_tower_native_root_ENTIRE_key_first_accumulator_nonnegative
    (markedTowerNumericProperColorPool vertices header marks false).elements.length
    (markedTowerNumericProperColorPool vertices header marks true).elements.length sigma sing j (by omega) (by omega)
  have natural := marked_tower_native_root_ENTIRE_key_first_actual_children_accumulator
    (markedTowerNumericProperColorPool vertices header marks false).elements.length
    (markedTowerNumericProperColorPool vertices header marks true).elements.length sigma sing j (by omega) (by omega)
  have exactGroup := marked_tower_original_root_ENTIRE_ordered_numeric_W_R_group_divmod
    vertices header marks sigma j sing sigmaBound arityBound singBound
  dsimp only
  rw [←Int.toNat_of_nonneg positive,natural]
  constructor
  · rw [←Int.natCast_emod,exactGroup.1]
    rfl
  · rw [←Int.natCast_ediv,exactGroup.2]

end OriginalRootKeyFirst
public theorem fr506_reference_options (row : MarkedTowerNumericChildRow)
    (free proper depth : Nat) (input : Nat×Bool) :
    markedTowerNativeChildOptionsWith markedTowerNativeWReference row free proper depth input=
      markedTowerNativeChildOptions row free proper depth input := by
  simp only [markedTowerNativeChildOptionsWith,markedTowerNativeWReference,
    markedTowerNativeChildOptions,List.flatMap_map]

public theorem fr506_reference_children (depth : Nat) (inputs : List (Nat×Bool))
    (size proper free : Nat) (acc : Fin depth → Nat) (wacc : Int) :
    markedTowerNativeChildrenRecWith markedTowerNativeWReference depth inputs size proper free acc wacc=
      markedTowerNativeChildrenRec depth inputs size proper free acc wacc := by
  induction inputs generalizing size proper free acc wacc with
  | nil => rfl
  | cons input inputs ih =>
    simp only [markedTowerNativeChildrenRecWith,markedTowerNativeChildrenRec,fr506_reference_options,ih]

public theorem fr506_reference_read (size marks : Nat) (em : Bool)
    (depth : Nat) (hist : Fin depth → Nat) :
    standaloneCfgDictionaryRead (markedTowerNativeWReference size marks em depth) hist=
      (markedTowerNumericWSizeEvaluator size marks em depth hist : Int) := by
  have castRead : ∀ table : List ((Fin depth → Nat)×Nat),
      standaloneCfgDictionaryRead (table.map (fun entry => (entry.1,(entry.2 : Int)))) hist=
        (markedTowerNumericWSparseRead table hist : Int) := by
    intro table
    induction table with
    | nil => rfl
    | cons entry rest ih =>
      simp only [List.map_cons,standaloneCfgDictionaryRead,markedTowerNumericWSparseRead]
      by_cases same : entry.1=hist
      · rw [ite_eq_left same,ite_eq_left same]
      · rw [ite_eq_right same,ite_eq_right same,ih]
  exact (castRead _).trans (congrArg (fun n : Nat => (n : Int))
    (marked_tower_numeric_W_ENTIRE_sparse_getter_exact size marks em depth hist))

/-- Actual recursive W production, rather than a supplied child table, gives
    the same complete root child res dictionary observation. -/
theorem marked_tower_native_root_ENTIRE_children_recursive_production_read
    (parent remaining proper free : Nat) (small : remaining<parent) (degrees : List Nat) :
    standaloneCfgDictionaryRead (markedTowerNativeChildrenDictionaryWith markedTowerNativeWProduction 0
      (degrees.map (fun t => (t,false))) remaining proper free) (fun i => Fin.elim0 i)=
      standaloneCfgDictionaryRead (markedTowerNativeChildrenDictionary 0
        (degrees.map (fun t => (t,false))) remaining proper free) (fun i => Fin.elim0 i) := by
  have same : ∀ child,child<parent → ∀ marks em depth,0<depth → ∀ observe,
      weightedTableObservation (markedTowerNativeWProduction child marks em depth) observe=
        weightedTableObservation (markedTowerNativeWReference child marks em depth) observe := by
    intro child _ marks em depth positive observe
    apply weighted_table_lookup_observation_ext
    intro hist
    have productionUnique : ((markedTowerNativeWProduction child marks em depth).map Prod.fst).Nodup :=
      marked_tower_native_ENTIRE_recursive_production_unique child child marks em depth
    rw [←standalone_cfg_dictionary_read_whole_lookup _ productionUnique,
      marked_tower_native_ENTIRE_recursive_production_physical_size_exact child marks em depth positive hist]
    have unique : ((markedTowerNativeWReference child marks em depth).map Prod.fst).Nodup := by
      simpa only [markedTowerNativeWReference,List.map_map,Function.comp_def] using
        marked_tower_numeric_W_ENTIRE_sparse_keys_unique child marks em depth
    rw [←standalone_cfg_dictionary_read_whole_lookup _ unique]
    rw [fr506_reference_read]
  have observation := marked_tower_native_ENTIRE_children_dictionary_With_smaller_congr
    markedTowerNativeWProduction markedTowerNativeWReference parent 0 same
    (degrees.map (fun t => (t,false))) remaining proper free small
    (fun h => if h=(fun i => Fin.elim0 i) then (1 : Int) else 0)
  simp only [markedTowerNativeChildrenDictionaryWith,fr506_reference_children] at observation
  change weightedTableObservation
      (markedTowerNativeChildrenDictionaryWith markedTowerNativeWProduction 0
        (degrees.map (fun t => (t,false))) remaining proper free) _=
      weightedTableObservation (markedTowerNativeChildrenDictionary 0
        (degrees.map (fun t => (t,false))) remaining proper free) _ at observation
  have productionUnique : ((markedTowerNativeChildrenDictionaryWith markedTowerNativeWProduction 0
      (degrees.map (fun t => (t,false))) remaining proper free).map Prod.fst).Nodup :=
    marked_tower_ENTIRE_literal_histogram_accumulation_unique _
  have referenceUnique : ((markedTowerNativeChildrenDictionary 0
      (degrees.map (fun t => (t,false))) remaining proper free).map Prod.fst).Nodup :=
    marked_tower_ENTIRE_literal_histogram_accumulation_unique _
  rw [standalone_cfg_dictionary_read_whole_lookup _ productionUnique,
    standalone_cfg_dictionary_read_whole_lookup _ referenceUnique]
  exact observation

/-- Root R items are traversed in source order, threading the shared W cache
    through every actual child call, including branches with zero contribution. -/
noncomputable def markedTowerWCachedRootRTraversal (parent remaining proper free : Nat) :
    List (List Nat×Nat) → MarkedTowerWCache → Int×MarkedTowerWCache
  | [],cache => (0,cache)
  | entry::entries,cache =>
    let children := markedTowerWCachedChildrenDictionary (markedTowerWCachedFuel parent) 0
      (entry.1.map (fun t => (t,false))) remaining proper free cache
    let tail := markedTowerWCachedRootRTraversal parent remaining proper free entries children.2
    ((entry.2 : Int)*standaloneCfgDictionaryRead children.1 (fun i => Fin.elim0 i)+tail.1,tail.2)

/-- Every literal key sees the preceding key's updated cache. The whole R
    accumulation equals the original complete child dictionaries, preserving
    all modeled entries and cache growth. -/
theorem marked_tower_native_root_ENTIRE_R_traversal_shared_execution
    (parent remaining proper free : Nat) (small : remaining<parent) (entries : List (List Nat×Nat))
    (cache : MarkedTowerWCache) (models : MarkedTowerWCacheModels cache) :
    let run := markedTowerWCachedRootRTraversal parent remaining proper free entries cache
    run.1=((entries.map (fun entry => (entry.2 : Int)*standaloneCfgDictionaryRead
      (markedTowerNativeChildrenDictionary 0 (entry.1.map (fun t => (t,false))) remaining proper free)
        (fun i => Fin.elim0 i))).sum) ∧
      MarkedTowerWCacheModels run.2 ∧ cache ⊆ run.2 := by
  induction entries generalizing cache with
  | nil => exact ⟨rfl,models,fun _ member => member⟩
  | cons entry entries ih =>
    have children := marked_tower_native_ENTIRE_root_children_shared_W_execution
      parent remaining proper free small entry.1 cache models
    let childRun := markedTowerWCachedChildrenDictionary (markedTowerWCachedFuel parent) 0
      (entry.1.map (fun t => (t,false))) remaining proper free cache
    have tail := ih childRun.2 children.2.1
    refine ⟨?_,tail.2.1,fun key member => tail.2.2 (children.2.2 member)⟩
    change (entry.2 : Int)*standaloneCfgDictionaryRead childRun.1 (fun i => Fin.elim0 i)+_=_
    rw [tail.1,children.1,marked_tower_native_root_ENTIRE_children_recursive_production_read
      parent remaining proper free small entry.1]
    rfl

def MarkedTowerNativeRootEarlyRejected (plain proper sigma sing j : Nat) : Prop :=
  (j=0 ∧ (plain+proper-sigma-sing≠0 ∨ proper-sigma≠0)) ∨
    proper-sigma<j ∨ plain+proper-sigma-sing<2*j

noncomputable def markedTowerWCachedRootGroup (plain proper sigma sing j : Nat)
    (cache : MarkedTowerWCache) : Int×MarkedTowerWCache :=
  if MarkedTowerNativeRootEarlyRejected plain proper sigma sing j then (0,cache) else
  let run := markedTowerWCachedRootRTraversal (plain+proper+1) (plain+proper-sigma-sing)
    (proper-sigma) (plain-sing) (markedTowerNativeRootDegreeTable sigma sing j) cache
  (((Binomial plain sing*Binomial proper sigma : Nat) : Int)*run.1,run.2)

/-- Parent group execution shares W across ALL R items and uses the actual
    remaining label populations; query correctness alone is not assumed. -/
theorem marked_tower_native_root_ENTIRE_group_shared_execution
    (plain proper sigma sing j : Nat) (cache : MarkedTowerWCache) (models : MarkedTowerWCacheModels cache) :
    let run := markedTowerWCachedRootGroup plain proper sigma sing j cache
    run.1=markedTowerNativeRootKeyFirstAccumulator plain proper sigma sing j ∧
      MarkedTowerWCacheModels run.2 ∧ cache ⊆ run.2 := by
  unfold markedTowerWCachedRootGroup
  by_cases rejected : MarkedTowerNativeRootEarlyRejected plain proper sigma sing j
  · rw [ite_eq_left rejected]
    exact ⟨(marked_tower_native_root_ENTIRE_key_first_early_rejection plain proper sigma sing j rejected).symm,
      models,fun _ member => member⟩
  · rw [ite_eq_right rejected]
    have traversal := marked_tower_native_root_ENTIRE_R_traversal_shared_execution
      (plain+proper+1) (plain+proper-sigma-sing) (proper-sigma) (plain-sing) (by omega)
      (markedTowerNativeRootDegreeTable sigma sing j) cache models
    exact ⟨congrArg (fun z : Int => ((Binomial plain sing*Binomial proper sigma : Nat) : Int)*z) traversal.1,
      traversal.2⟩

/-- Literal sigma/J/sing order of all root production groups. -/
def markedTowerNativeRootGroups (plain proper : Nat) : List (Nat×Nat×Nat) :=
  (List.range (proper+1)).flatMap (fun sigma =>
    (List.range (proper+1)).flatMap (fun j =>
      (List.range (plain+1)).map (fun sing => (sigma,j,sing))))

/-- Whole root group execution retains the cache from every preceding group
    and performs the source integer division only after the full R traversal. -/
noncomputable def markedTowerWCachedRootGroups (plain proper : Nat) :
    List (Nat×Nat×Nat) → MarkedTowerWCache → Nat×MarkedTowerWCache
  | [],cache => (0,cache)
  | group::groups,cache =>
    let run := markedTowerWCachedRootGroup plain proper group.1 group.2.2 group.2.1 cache
    let tail := markedTowerWCachedRootGroups plain proper groups run.2
    ((run.1/(Factorial group.2.1 : Int)).toNat+tail.1,tail.2)

public theorem fr506_cached_groups_spec (plain proper : Nat) (groups : List (Nat×Nat×Nat))
    (cache : MarkedTowerWCache) (models : MarkedTowerWCacheModels cache) :
    let run := markedTowerWCachedRootGroups plain proper groups cache
    run.1=(groups.map (fun group =>
      (markedTowerNativeRootKeyFirstAccumulator plain proper group.1 group.2.2 group.2.1 /
        (Factorial group.2.1 : Int)).toNat)).sum ∧
      MarkedTowerWCacheModels run.2 ∧ cache ⊆ run.2 := by
  induction groups generalizing cache with
  | nil => exact ⟨rfl,models,fun _ member => member⟩
  | cons group groups ih =>
    have head := marked_tower_native_root_ENTIRE_group_shared_execution
      plain proper group.1 group.2.2 group.2.1 cache models
    let headRun := markedTowerWCachedRootGroup plain proper group.1 group.2.2 group.2.1 cache
    have tail := ih headRun.2 head.2.1
    refine ⟨?_,tail.2.1,fun key member => tail.2.2 (head.2.2 member)⟩
    change (headRun.1/(Factorial group.2.1 : Int)).toNat+_=_
    rw [head.1,tail.1]
    rfl

noncomputable def markedTowerWCachedRootCensus (plain proper : Nat)
    (cache : MarkedTowerWCache) : Nat×MarkedTowerWCache :=
  markedTowerWCachedRootGroups plain proper (markedTowerNativeRootGroups plain proper) cache

/-- Whole parent execution threads a single cache through every child/R/group
    boundary, and its integer divisions give the entire original root census. -/
theorem marked_tower_native_root_ENTIRE_census_shared_execution
    (plain proper : Nat) (cache : MarkedTowerWCache) (models : MarkedTowerWCacheModels cache) :
    let run := markedTowerWCachedRootCensus plain proper cache
    run.1=markedTowerNativeRootKeyFirstCensus plain proper ∧
      MarkedTowerWCacheModels run.2 ∧ cache ⊆ run.2 := by
  have allGroups := fr506_cached_groups_spec plain proper (markedTowerNativeRootGroups plain proper) cache models
  refine ⟨allGroups.1.trans ?_,allGroups.2⟩
  unfold markedTowerNativeRootGroups markedTowerNativeRootKeyFirstCensus
  simp only [flat_map_weight_sum,List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro sigma sigmaMember
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  apply congrArg List.sum
  apply List.map_congr_left
  intro sing singMember
  have sigmaBound := List.mem_range.mp sigmaMember
  have singBound := List.mem_range.mp singMember
  have positive := marked_tower_native_root_ENTIRE_key_first_accumulator_nonnegative
    plain proper sigma sing j (by omega) (by omega)
  rw [←Int.toNat_of_nonneg positive,←Int.natCast_ediv,Int.toNat_natCast]
  simp only [Int.toNat_natCast]

/-- ENTIRE actual original root graph stock equals whole parent shared-cache
    execution, for any modeled cold or warm cache and all physical populations.
    Flat-root and heterogeneous cache/shortcut interfaces remain separate. -/
theorem marked_tower_original_root_ENTIRE_graph_census_shared_parent_execution
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (cache : MarkedTowerWCache) (models : MarkedTowerWCacheModels cache) :
    let run := markedTowerWCachedRootCensus
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length cache
    run.1=(markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.length ∧
      MarkedTowerWCacheModels run.2 ∧ cache ⊆ run.2 := by
  have executed := marked_tower_native_root_ENTIRE_census_shared_execution
    (markedTowerNumericProperColorPool vertices header marks false).elements.length
    (markedTowerNumericProperColorPool vertices header marks true).elements.length cache models
  exact ⟨executed.1.trans (marked_tower_original_root_ENTIRE_key_first_actual_children_census vertices header marks).symm,
    executed.2⟩

/-! FR507: the separate actual flat/nonflat original root populations and
    flat-first shared W execution. Whole PROGRAM joins remain separate. -/
universe u

/-- The separate flat-root stock retains the entire original graph domain. -/
abbrev MarkedTowerOriginalFlatRootGraphs (C : Type u) (header : C) (marks : C → Prop) :=
  {graph : MarkedTowerFiniteOriginalJointCoreGraphs C header marks //
    Acyclic (deleteVertex graph.val.val header)}

noncomputable def markedTowerOriginalFlatRootGraphListing {C : Type u}
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) :
    FiniteListing (MarkedTowerOriginalFlatRootGraphs C header marks) :=
  subtypeListing (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks) _

/-- Flatness discharges the original hierarchy condition; the header's mark
    is already valid by the original rooted-graph condition. -/
noncomputable def markedTowerOriginalFlatRootLabels {C : Type u}
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) :
    LabelIso (MarkedTowerOriginalFlatRootGraphs C header marks)
      (LevelMarkedFlatGraph C header (fun a => a≠header ∧ marks a) none) where
  forward graph := ⟨graph.val.val.val,{
    seedNonroot := fun _ member => member.1
    properReturn := fun _ impossible => by cases impossible
    strong := graph.val.val.property.1
    flat := graph.property
    loopless := graph.val.val.property.2.1
    marked := fun a member => graph.val.property.1 a member.2
    physical := fun _ impossible => by cases impossible}⟩
  backward graph := ⟨⟨⟨graph.val,graph.property.strong,graph.property.loopless,
      flat_root_reducible vertices.elements vertices.complete (graph.property.strong header) graph.property.flat⟩,
    ⟨fun a marked => by
        by_cases same : a=header
        · subst a
          exact flat_root_reducible vertices.elements vertices.complete
            (graph.property.strong header) graph.property.flat
        · exact graph.property.marked a ⟨same,marked⟩,
      fun T b descent outside _ => ⟨b,
        selfcore_flat_hierarchy_ALL_proper_regions_singleton trivial
          (by simpa only [inside_true_eq] using graph.property.flat) descent outside⟩⟩⟩,
    graph.property.flat⟩
  left_inverse graph := Subtype.ext (Subtype.ext (Subtype.ext rfl))
  right_inverse graph := Subtype.ext rfl

theorem marked_tower_original_flat_root_ENTIRE_graphs_level_count {C : Type u}
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) :
    (markedTowerOriginalFlatRootGraphListing vertices header marks).elements.length=
      (levelMarkedFlatGraphListing vertices header (fun a => a≠header ∧ marks a) none).elements.length :=
  let labels := markedTowerOriginalFlatRootLabels vertices header marks
  bijection_listing_length _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

theorem marked_tower_original_root_ENTIRE_proper_color_total {C : Type u}
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) :
    (markedTowerNumericProperColorPool vertices header marks false).elements.length+
      (markedTowerNumericProperColorPool vertices header marks true).elements.length+1=
      vertices.elements.length := by
  have partition := selection_size_test_partition vertices.elements (fun a => a≠header) marks
  have point := selection_size_test_partition vertices.elements (fun _ => True) (fun a => a=header)
  rw [markedTowerNumericProperColorPool,markedTowerNumericProperColorPool,
    selection_size_listing,selection_size_listing]
  have first : (fun a : C => a≠header ∧ decide (marks a)=false)=
      (fun a => ¬marks a ∧ a≠header) := by funext a; apply propext; simp [and_comm]
  have second : (fun a : C => a≠header ∧ decide (marks a)=true)=
      (fun a => marks a ∧ a≠header) := by funext a; apply propext; simp [and_comm]
  rw [first,second,←partition]
  have singleton := selection_size_at_point vertices header (fun _ => True)
  simp only [and_true] at singleton
  have allTrue : selectionSize vertices.elements (fun _ => True)=vertices.elements.length := by
    unfold selectionSize
    simp only [decide_true]
    rw [List.filter_eq_self.mpr (fun _ _ => rfl)]
  rw [←allTrue]
  exact (show
    selectionSize vertices.elements (fun a => a≠header)+1=selectionSize vertices.elements (fun _ => True) by
      simpa only [and_true, singleton, bit_value_decide, ite_true] using point.symm)

noncomputable def markedTowerNativeFlatRootCount (plain proper : Nat) : Nat :=
  ((levelRootNativeSparseTable (plain+proper+1) 0 proper).map Prod.snd).sum

/-- The actual flat population is counted by the literal zero-child R table,
    with independently counted physical colors and no core premise supplied. -/
theorem marked_tower_original_flat_root_ENTIRE_sparse_R_count {C : Type u}
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) :
    (markedTowerOriginalFlatRootGraphListing vertices header marks).elements.length=
      markedTowerNativeFlatRootCount
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length := by
  have colors : LevelSlotColorSpec header (fun a => a≠header ∧ marks a) (fun _ => False) none :=
    ⟨fun _ member => member.1,fun _ impossible => False.elim impossible,
      fun _ _ impossible => impossible,fun _ impossible => by cases impossible⟩
  have empty : selectionSize vertices.elements (fun _ : C => False)=0 := by simp [selectionSize]
  let indexing : LabelIso (Fin (selectionSize vertices.elements (fun _ : C => False))) {a : C // False} := {
    forward := fun i => False.elim (by have bound := i.isLt; omega)
    backward := fun a => False.elim a.property
    left_inverse := fun i => False.elim (by have bound := i.isLt; omega)
    right_inverse := fun a => False.elim a.property}
  have count := level_root_named_input_sparse_total_count vertices colors indexing
  rw [cardinality_from_listing _ (levelMarkedFlatGraphListing vertices header
    (fun a => (a≠header ∧ marks a) ∨ False) none)] at count
  have marked : (markedTowerNumericProperColorPool vertices header marks true).elements.length=
      selectionSize vertices.elements (fun a => a≠header ∧ marks a) := by
    rw [markedTowerNumericProperColorPool,selection_size_listing]
    simp only [decide_eq_true_eq]
  rw [marked_tower_original_flat_root_ENTIRE_graphs_level_count]
  unfold markedTowerNativeFlatRootCount
  rw [marked_tower_original_root_ENTIRE_proper_color_total,marked,empty] at *
  have seeds : (fun a : C => (a≠header ∧ marks a) ∨ False)=(fun a => a≠header ∧ marks a) := by
    funext a; exact or_false _
  rw [seeds] at count
  exact count

public theorem fr507_R_empty_keys (sigma sing : Nat) (entry : List Nat×Nat)
    (included : entry∈markedTowerNativeRootDegreeTable sigma sing 0) : entry.1=[] := by
  obtain ⟨key,_,rfl⟩ := List.mem_map.mp included
  simp [finListing]

/-- The source empty-child base case has unit weight at the sole empty
    histogram; free labels have already been consumed by the flat level. -/
theorem marked_tower_native_root_ENTIRE_empty_children_read :
    standaloneCfgDictionaryRead (markedTowerNativeChildrenDictionary 0 [] 0 0 0)
      (fun i => Fin.elim0 i)=1 := by
  rw [markedTowerNativeChildrenDictionary,marked_tower_ENTIRE_literal_histogram_accumulation_read]
  have empty : (fun _ : Fin 0 => (0 : Nat))=(fun i => Fin.elim0 i) := by funext i; exact Fin.elim0 i
  simp [markedTowerNativeChildrenRec,weightedTableLookup,weightedTableObservation,empty]

/-- The only surviving J=0 group is the actual flat root contribution. -/
theorem marked_tower_native_root_ENTIRE_zero_child_full_level (plain proper : Nat) :
    markedTowerNativeRootKeyFirstAccumulator plain proper proper plain 0=
      (markedTowerNativeFlatRootCount plain proper : Int) := by
  unfold markedTowerNativeRootKeyFirstAccumulator
  rw [binomial_diagonal,binomial_diagonal]
  simp only [Nat.one_mul,Int.natCast_one,Int.one_mul]
  have zero : plain+proper-proper-plain=0 := by omega
  rw [zero,Nat.sub_self,Nat.sub_self]
  have keys : ((markedTowerNativeRootDegreeTable proper plain 0).map (fun entry =>
      (entry.2 : Int)*standaloneCfgDictionaryRead
        (markedTowerNativeChildrenDictionary 0 (entry.1.map (fun t => (t,false))) 0 0 0)
          (fun i => Fin.elim0 i)))=
      (markedTowerNativeRootDegreeTable proper plain 0).map (fun entry => (entry.2 : Int)) := by
    apply List.map_congr_left
    intro entry included
    rw [fr507_R_empty_keys proper plain entry included,List.map_nil,
      marked_tower_native_root_ENTIRE_empty_children_read,Int.mul_one]
  rw [keys]
  unfold markedTowerNativeRootDegreeTable markedTowerNativeFlatRootCount
  simp only [List.map_map,Function.comp_def,Nat.add_zero]
  exact sum_map_nat_cast _ _

theorem marked_tower_native_root_ENTIRE_zero_child_other_groups
    (plain proper sigma sing : Nat) (sigmaBound : sigma≤proper) (singBound : sing≤plain)
    (other : sigma≠proper ∨ sing≠plain) :
    markedTowerNativeRootKeyFirstAccumulator plain proper sigma sing 0=0 := by
  apply marked_tower_native_root_ENTIRE_key_first_early_rejection
  exact Or.inl ⟨rfl,by omega⟩

public theorem fr507_range_head (n : Nat) (weight : Nat → Nat) :
    ((List.range (n+1)).map weight).sum=
      weight 0+((List.range n).map (fun j => weight (j+1))).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih]
    rw [List.range_succ,List.map_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    omega

theorem marked_tower_native_root_ENTIRE_zero_child_group_quotient
    (plain proper sigma sing : Nat) (sigmaBound : sigma≤proper) (singBound : sing≤plain) :
    (markedTowerNativeRootKeyFirstAccumulator plain proper sigma sing 0).toNat/Factorial 0=
      if sigma=proper ∧ sing=plain then markedTowerNativeFlatRootCount plain proper else 0 := by
  by_cases same : sigma=proper ∧ sing=plain
  · rcases same with ⟨rfl,rfl⟩
    rw [marked_tower_native_root_ENTIRE_zero_child_full_level]
    simp [Factorial]
  · have different : sigma≠proper ∨ sing≠plain := by
      by_cases first : sigma=proper
      · exact Or.inr (fun second => same ⟨first,second⟩)
      · exact Or.inl first
    rw [marked_tower_native_root_ENTIRE_zero_child_other_groups plain proper sigma sing
      sigmaBound singBound different,ite_eq_right same]
    rfl

theorem marked_tower_native_root_ENTIRE_zero_child_all_groups (plain proper : Nat) :
    ((List.range (proper+1)).map (fun sigma =>
      ((List.range (plain+1)).map (fun sing =>
        (markedTowerNativeRootKeyFirstAccumulator plain proper sigma sing 0).toNat/Factorial 0)).sum)).sum=
      markedTowerNativeFlatRootCount plain proper := by
  have sigmaTerms : ∀ sigma∈List.range (proper+1),
      ((List.range (plain+1)).map (fun sing =>
        (markedTowerNativeRootKeyFirstAccumulator plain proper sigma sing 0).toNat/Factorial 0)).sum=
      if sigma=proper then markedTowerNativeFlatRootCount plain proper else 0 := by
    intro sigma sigmaMember
    have terms : ((List.range (plain+1)).map (fun sing =>
        (markedTowerNativeRootKeyFirstAccumulator plain proper sigma sing 0).toNat/Factorial 0))=
        (List.range (plain+1)).map (fun sing =>
          if sigma=proper ∧ sing=plain then markedTowerNativeFlatRootCount plain proper else 0) := by
      apply List.map_congr_left
      intro sing singMember
      exact marked_tower_native_root_ENTIRE_zero_child_group_quotient plain proper sigma sing
        (by have bound := List.mem_range.mp sigmaMember; omega)
        (by have bound := List.mem_range.mp singMember; omega)
    rw [terms]
    by_cases same : sigma=proper
    · simp only [same,true_and,ite_true]
      exact sum_map_single_weight List.nodup_range plain (List.mem_range.mpr (by omega)) _
    · simp only [same,false_and,ite_false,sum_map_zero_weights]
  rw [List.map_congr_left sigmaTerms]
  exact sum_map_single_weight List.nodup_range proper (List.mem_range.mpr (by omega)) _

/-- The nonflat root branch uses J=1,...,proper in the literal sigma/J/sing
    order; the independent flat R contribution is evaluated separately. -/
noncomputable def markedTowerNativeNonflatRootCount (plain proper : Nat) : Nat :=
  ((List.range (proper+1)).map (fun sigma =>
    ((List.range proper).map (fun j =>
      ((List.range (plain+1)).map (fun sing =>
        (markedTowerNativeRootKeyFirstAccumulator plain proper sigma sing (j+1)).toNat/Factorial (j+1))).sum)).sum)).sum

/-- The entire root census splits into its genuine flat term and exactly
    the positive-child groups; no finite-prefix or grammar condition occurs. -/
theorem marked_tower_native_root_ENTIRE_flat_nonflat_split (plain proper : Nat) :
    markedTowerNativeRootKeyFirstCensus plain proper=
      markedTowerNativeFlatRootCount plain proper+markedTowerNativeNonflatRootCount plain proper := by
  unfold markedTowerNativeRootKeyFirstCensus markedTowerNativeNonflatRootCount
  have split : ∀ sigma,
      ((List.range (proper+1)).map (fun j =>
        ((List.range (plain+1)).map (fun sing =>
          (markedTowerNativeRootKeyFirstAccumulator plain proper sigma sing j).toNat/Factorial j)).sum)).sum=
      ((List.range (plain+1)).map (fun sing =>
        (markedTowerNativeRootKeyFirstAccumulator plain proper sigma sing 0).toNat/Factorial 0)).sum+
      ((List.range proper).map (fun j =>
        ((List.range (plain+1)).map (fun sing =>
          (markedTowerNativeRootKeyFirstAccumulator plain proper sigma sing (j+1)).toNat/Factorial (j+1))).sum)).sum :=
    fun sigma => fr507_range_head proper _
  simp only [split,sum_map_add_weights]
  rw [marked_tower_native_root_ENTIRE_zero_child_all_groups]

abbrev MarkedTowerOriginalNonflatRootGraphs (C : Type u) (header : C) (marks : C → Prop) :=
  {graph : MarkedTowerFiniteOriginalJointCoreGraphs C header marks //
    ¬ Acyclic (deleteVertex graph.val.val header)}

noncomputable def markedTowerOriginalNonflatRootGraphListing {C : Type u}
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) :
    FiniteListing (MarkedTowerOriginalNonflatRootGraphs C header marks) :=
  subtypeListing (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks) _

theorem marked_tower_original_root_ENTIRE_flat_nonflat_population_split {C : Type u}
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) :
    (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.length=
      (markedTowerOriginalFlatRootGraphListing vertices header marks).elements.length+
      (markedTowerOriginalNonflatRootGraphListing vertices header marks).elements.length := by
  unfold markedTowerOriginalFlatRootGraphListing markedTowerOriginalNonflatRootGraphListing
  rw [selection_size_listing,selection_size_listing]
  let listing := markedTowerFiniteOriginalJointCoreGraphListing vertices header marks
  have split := selection_size_test_partition listing.elements (fun _ => True)
    (fun graph => Acyclic (deleteVertex graph.val.val header))
  have whole : selectionSize listing.elements (fun _ => True)=listing.elements.length := by
    unfold selectionSize
    simp only [decide_true]
    rw [List.filter_eq_self.mpr (fun _ _ => rfl)]
  simp only [whole,and_true] at split
  exact split.trans (Nat.add_comm _ _)

/-- Both root branches count their actual disjoint original graph stocks. -/
theorem marked_tower_original_nonflat_root_ENTIRE_positive_child_count {C : Type}
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) :
    (markedTowerOriginalNonflatRootGraphListing vertices header marks).elements.length=
      markedTowerNativeNonflatRootCount
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length := by
  have whole := marked_tower_original_root_ENTIRE_key_first_actual_children_census vertices header marks
  rw [marked_tower_native_root_ENTIRE_flat_nonflat_split,
    marked_tower_original_root_ENTIRE_flat_nonflat_population_split,
    marked_tower_original_flat_root_ENTIRE_sparse_R_count] at whole
  exact Nat.add_left_cancel whole

/-- Only the positive-J groups belong to the nonflat branch. -/
def markedTowerNativeNonflatRootGroups (plain proper : Nat) : List (Nat×Nat×Nat) :=
  (List.range (proper+1)).flatMap (fun sigma =>
    (List.range proper).flatMap (fun j =>
      (List.range (plain+1)).map (fun sing => (sigma,j+1,sing))))

/-- Any literal subsequence of root groups threads the same W cache through
    all R and child calls; no cold-cache reset is inserted between groups. -/
theorem marked_tower_native_root_ENTIRE_selected_groups_shared_execution
    (plain proper : Nat) (groups : List (Nat×Nat×Nat))
    (cache : MarkedTowerWCache) (models : MarkedTowerWCacheModels cache) :
    let run := markedTowerWCachedRootGroups plain proper groups cache
    run.1=(groups.map (fun group =>
      (markedTowerNativeRootKeyFirstAccumulator plain proper group.1 group.2.2 group.2.1 /
        (Factorial group.2.1 : Int)).toNat)).sum ∧
      MarkedTowerWCacheModels run.2 ∧ cache ⊆ run.2 := by
  induction groups generalizing cache with
  | nil => exact ⟨rfl,models,fun _ member => member⟩
  | cons group groups ih =>
    have head := marked_tower_native_root_ENTIRE_group_shared_execution
      plain proper group.1 group.2.2 group.2.1 cache models
    let headRun := markedTowerWCachedRootGroup plain proper group.1 group.2.2 group.2.1 cache
    have tail := ih headRun.2 head.2.1
    refine ⟨?_,tail.2.1,fun key member => tail.2.2 (head.2.2 member)⟩
    change (headRun.1/(Factorial group.2.1 : Int)).toNat+_=_
    rw [head.1,tail.1]
    rfl

noncomputable def markedTowerWCachedNonflatRootCensus (plain proper : Nat)
    (cache : MarkedTowerWCache) : Nat×MarkedTowerWCache :=
  markedTowerWCachedRootGroups plain proper (markedTowerNativeNonflatRootGroups plain proper) cache

theorem marked_tower_native_nonflat_root_ENTIRE_shared_execution
    (plain proper : Nat) (cache : MarkedTowerWCache) (models : MarkedTowerWCacheModels cache) :
    let run := markedTowerWCachedNonflatRootCensus plain proper cache
    run.1=markedTowerNativeNonflatRootCount plain proper ∧
      MarkedTowerWCacheModels run.2 ∧ cache ⊆ run.2 := by
  have allGroups := marked_tower_native_root_ENTIRE_selected_groups_shared_execution
    plain proper (markedTowerNativeNonflatRootGroups plain proper) cache models
  refine ⟨allGroups.1.trans ?_,allGroups.2⟩
  unfold markedTowerNativeNonflatRootGroups markedTowerNativeNonflatRootCount
  simp only [flat_map_weight_sum,List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro sigma sigmaMember
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  apply congrArg List.sum
  apply List.map_congr_left
  intro sing singMember
  have sigmaBound := List.mem_range.mp sigmaMember
  have singBound := List.mem_range.mp singMember
  have positive := marked_tower_native_root_ENTIRE_key_first_accumulator_nonnegative
    plain proper sigma sing (j+1) (by omega) (by omega)
  rw [←Int.toNat_of_nonneg positive,←Int.natCast_ediv,Int.toNat_natCast]
  simp only [Int.toNat_natCast]

/-- Whole root execution in the manuscript's flat-first form. R's zero-child
    term is independent of W, and all positive-child groups share one cache. -/
noncomputable def markedTowerWCachedSplitRootCensus (plain proper : Nat)
    (cache : MarkedTowerWCache) : Nat×MarkedTowerWCache :=
  let nonflat := markedTowerWCachedNonflatRootCensus plain proper cache
  (markedTowerNativeFlatRootCount plain proper+nonflat.1,nonflat.2)

theorem marked_tower_native_root_ENTIRE_flat_first_shared_execution
    (plain proper : Nat) (cache : MarkedTowerWCache) (models : MarkedTowerWCacheModels cache) :
    let run := markedTowerWCachedSplitRootCensus plain proper cache
    run.1=markedTowerNativeRootKeyFirstCensus plain proper ∧
      MarkedTowerWCacheModels run.2 ∧ cache ⊆ run.2 := by
  have nonflat := marked_tower_native_nonflat_root_ENTIRE_shared_execution plain proper cache models
  refine ⟨?_,nonflat.2⟩
  change markedTowerNativeFlatRootCount plain proper+_= _
  rw [nonflat.1,marked_tower_native_root_ENTIRE_flat_nonflat_split]

/-- The actual nonflat original graph stock is the whole positive-child
    shared-cache execution, for independently counted physical color pools. -/
theorem marked_tower_original_nonflat_root_ENTIRE_graph_census_shared_execution
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (cache : MarkedTowerWCache) (models : MarkedTowerWCacheModels cache) :
    let run := markedTowerWCachedNonflatRootCensus
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length cache
    run.1=(markedTowerOriginalNonflatRootGraphListing vertices header marks).elements.length ∧
      MarkedTowerWCacheModels run.2 ∧ cache ⊆ run.2 := by
  have executed := marked_tower_native_nonflat_root_ENTIRE_shared_execution
    (markedTowerNumericProperColorPool vertices header marks false).elements.length
    (markedTowerNumericProperColorPool vertices header marks true).elements.length cache models
  exact ⟨executed.1.trans
    (marked_tower_original_nonflat_root_ENTIRE_positive_child_count vertices header marks).symm,executed.2⟩

/-- Both disjoint original root populations join the flat-first shared
    execution, without assuming a tower grammar or replacing the graph domain. -/
theorem marked_tower_original_root_ENTIRE_flat_first_graph_census_shared_execution
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (cache : MarkedTowerWCache) (models : MarkedTowerWCacheModels cache) :
    let run := markedTowerWCachedSplitRootCensus
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length cache
    run.1=(markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.length ∧
      MarkedTowerWCacheModels run.2 ∧ cache ⊆ run.2 := by
  have executed := marked_tower_native_root_ENTIRE_flat_first_shared_execution
    (markedTowerNumericProperColorPool vertices header marks false).elements.length
    (markedTowerNumericProperColorPool vertices header marks true).elements.length cache models
  exact ⟨executed.1.trans
    (marked_tower_original_root_ENTIRE_key_first_actual_children_census vertices header marks).symm,executed.2⟩



-- FR508: actual original one-mark root/selfcore and complete public execution.

/-- The general original joint core with one fixed proper mark is precisely
    the protected original two-root selfcore family. Both maps keep the graph. -/
noncomputable def markedTowerOriginalSelfcoreLabels {C : Type}
    (vertices : FiniteListing C) (header second : C) :
    LabelIso (MarkedTowerFiniteOriginalJointCoreGraphs C header (fun a => a=second))
      (SelfcoreOriginalWholeGraphs vertices header second) where
  forward graph := ⟨graph.val,graph.property.1 second rfl,
    (selfcore_original_WHOLE_shape_iff_literal_regions vertices header second graph.val).mpr
      (fun T b descent outside avoiding => graph.property.2 T b descent outside
        (fun a member same => avoiding (same ▸ member)))⟩
  backward graph := ⟨graph.val,
    (fun a same => same.symm ▸ graph.property.1),
    (fun T b descent outside clean =>
      (selfcore_original_WHOLE_shape_iff_literal_regions vertices header second graph.val).mp
        graph.property.2 T b descent outside (fun member => clean second member rfl))⟩
  left_inverse graph := Subtype.ext rfl
  right_inverse graph := Subtype.ext rfl

theorem marked_tower_original_selfcore_ENTIRE_both_graph_coordinates {C : Type}
    (vertices : FiniteListing C) (header second : C)
    (graph : MarkedTowerFiniteOriginalJointCoreGraphs C header (fun a => a=second))
    (selfcore : SelfcoreOriginalWholeGraphs vertices header second) :
    ((markedTowerOriginalSelfcoreLabels vertices header second).forward graph).val=graph.val ∧
      ((markedTowerOriginalSelfcoreLabels vertices header second).backward selfcore).val=selfcore.val :=
  ⟨rfl,rfl⟩

theorem marked_tower_original_selfcore_ENTIRE_graph_count {C : Type}
    (vertices : FiniteListing C) (header second : C) :
    (markedTowerFiniteOriginalJointCoreGraphListing vertices header (fun a => a=second)).elements.length=
      (selfcoreOriginalWholeGraphListing vertices header second).elements.length :=
  let labels := markedTowerOriginalSelfcoreLabels vertices header second
  bijection_listing_length _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

/-- The native parameters come from the two independent physical pools. -/
theorem marked_tower_original_selfcore_ENTIRE_proper_color_sizes {C : Type}
    (vertices : FiniteListing C) {header second : C} (different : second≠header) :
    (markedTowerNumericProperColorPool vertices header (fun a => a=second) true).elements.length=1 ∧
      (markedTowerNumericProperColorPool vertices header (fun a => a=second) false).elements.length=
        vertices.elements.length-2 := by
  have marked : (markedTowerNumericProperColorPool vertices header (fun a => a=second) true).elements.length=1 := by
    rw [markedTowerNumericProperColorPool,selection_size_listing]
    have test : (fun a : C => a≠header ∧ decide (a=second)=true)=
        (fun a => a=second ∧ a≠header) := by
      funext a; apply propext; simp only [decide_eq_true_eq]; exact and_comm
    rw [test,selection_size_at_point,bit_value_decide,ite_eq_left different]
  have total := marked_tower_original_root_ENTIRE_proper_color_total vertices header (fun a => a=second)
  rw [marked] at total
  exact ⟨marked,by omega⟩

theorem marked_tower_original_selfcore_ENTIRE_numeric_root_count {C : Type}
    (vertices : FiniteListing C) {header second : C} (different : second≠header) :
    (selfcoreOriginalWholeGraphListing vertices header second).elements.length=
      markedTowerNativeRootKeyFirstCensus (vertices.elements.length-2) 1 := by
  have count := marked_tower_original_root_ENTIRE_key_first_actual_children_census
    vertices header (fun a => a=second)
  have colors := marked_tower_original_selfcore_ENTIRE_proper_color_sizes vertices different
  rw [colors.1,colors.2,marked_tower_original_selfcore_ENTIRE_graph_count] at count
  exact count

/-- The whole general-root arithmetic census specializes to the actual
    labeled selfcore number at every physical order, not a finite prefix. -/
theorem marked_tower_native_selfcore_ENTIRE_root_count (n : Nat) (domain : 2≤n) :
    markedTowerNativeRootKeyFirstCensus (n-2) 1=OeisLabeledSelfcoreNumber n := by
  let header : Fin n := ⟨0,by omega⟩
  let second : Fin n := ⟨1,by omega⟩
  have different : second≠header := by
    intro same
    have values := congrArg Fin.val same
    dsimp [header,second] at values
    omega
  have count := marked_tower_original_selfcore_ENTIRE_numeric_root_count (finListing n) different
  rw [fin_listing_length] at count
  have literal := selfcore_original_WHOLE_literal_family_count (finListing n) header second
  rw [cardinality_from_listing _ (selfcoreOriginalWholeGraphListing (finListing n) header second)] at literal
  rw [OeisLabeledSelfcoreNumber,dite_eq_left domain]
  exact count.symm.trans literal

/-- The original general-root graph population, the actual selfcore source
    query and both cache models are joined on the same returned value. -/
theorem marked_tower_original_selfcore_ENTIRE_root_and_actual_source_execution
    {C Other : Type} (vertices : FiniteListing C) {header second : C} (different : second≠header)
    (cache : MarkedTowerWCache) (models : MarkedTowerWCacheModels cache)
    (state : StandaloneValidHeaderSelfcoreMidQueryState Other)
    (valid : StandaloneValidHeaderSelfcoreMidQueryModels state)
    (zero : StandaloneValidHeaderSelfcoreIsZeroCacheModels state.alphabet) :
    let root := markedTowerWCachedSplitRootCensus (vertices.elements.length-2) 1 cache
    ∃ value updated,selfcoreSourceActualWholeQuery vertices.elements.length state=some (value,updated) ∧
      value=(root.1 : Int) ∧
      value=((markedTowerFiniteOriginalJointCoreGraphListing vertices header (fun a => a=second)).elements.length : Int) ∧
      StandaloneValidHeaderSelfcoreMidQueryModels updated ∧
      StandaloneValidHeaderSelfcoreIsZeroCacheModels updated.alphabet ∧
      MarkedTowerWCacheModels root.2 ∧ cache ⊆ root.2 := by
  obtain ⟨value,updated,run,counted,updatedModels,boundary⟩ :=
    selfcore_original_WHOLE_ALL_orders_actual_SOURCE_execution_count_cache vertices different state valid zero
  rw [cardinality_from_listing _ (selfcoreOriginalWholeGraphListing vertices header second)] at counted
  have root := marked_tower_native_root_ENTIRE_flat_first_shared_execution
    (vertices.elements.length-2) 1 cache models
  have same := marked_tower_original_selfcore_ENTIRE_numeric_root_count vertices different
  refine ⟨value,updated,run,?_,?_,updatedModels,boundary,root.2⟩
  · rw [root.1,←same]
    exact counted
  · rw [marked_tower_original_selfcore_ENTIRE_graph_count]
    exact counted

/-- The full flat-first root execution agrees with the protected actual
    public selfcore native query; its W cache is retained across the call. -/
theorem marked_tower_native_selfcore_ENTIRE_public_native_execution
    (n : Nat) (domain : 2≤n) (cache : MarkedTowerWCache) (models : MarkedTowerWCacheModels cache) :
    let root := markedTowerWCachedSplitRootCensus (n-2) 1 cache
    (root.1 : Int)=OeisLabeledSelfcoreNative n ∧
      MarkedTowerWCacheModels root.2 ∧ cache ⊆ root.2 := by
  have root := marked_tower_native_root_ENTIRE_flat_first_shared_execution (n-2) 1 cache models
  refine ⟨?_,root.2⟩
  rw [root.1,marked_tower_native_selfcore_ENTIRE_root_count n domain,
    selfcore_source_actual_ALL_orders_native_export n domain]

/-- Arbitrary requests share the W cache across every entire root execution. -/
noncomputable def markedTowerWCachedSelfcoreRequests :
    List Nat → MarkedTowerWCache → List Nat×MarkedTowerWCache
  | [],cache => ([],cache)
  | n::orders,cache =>
    let head := markedTowerWCachedSplitRootCensus (n-2) 1 cache
    let tail := markedTowerWCachedSelfcoreRequests orders head.2
    (head.1::tail.1,tail.2)

theorem marked_tower_native_selfcore_ENTIRE_root_requests_shared_execution
    (orders : List Nat) (domain : ∀ n,n∈orders → 2≤n)
    (cache : MarkedTowerWCache) (models : MarkedTowerWCacheModels cache) :
    let root := markedTowerWCachedSelfcoreRequests orders cache
    root.1=orders.map OeisLabeledSelfcoreNumber ∧
      MarkedTowerWCacheModels root.2 ∧ cache ⊆ root.2 := by
  induction orders generalizing cache with
  | nil => exact ⟨rfl,models,fun _ member => member⟩
  | cons n orders ih =>
    have head := marked_tower_native_root_ENTIRE_flat_first_shared_execution (n-2) 1 cache models
    have count := marked_tower_native_selfcore_ENTIRE_root_count n (domain n (by simp))
    let headRun := markedTowerWCachedSplitRootCensus (n-2) 1 cache
    have tail := ih (fun n member => domain n (List.mem_cons_of_mem _ member)) headRun.2 head.2.1
    refine ⟨?_,tail.2.1,fun key member => tail.2.2 (head.2.2 member)⟩
    change headRun.1::_=_
    rw [head.1,count,tail.1]
    rfl

/-- The literal source context/packed/alphabet caches and the recursive W
    cache survive the SAME arbitrary sequence of physical root counts. -/
theorem marked_tower_native_selfcore_ENTIRE_actual_source_and_root_requests
    {Other : Type} (orders : List Nat) (domain : ∀ n,n∈orders → 2≤n)
    (cache : MarkedTowerWCache) (models : MarkedTowerWCacheModels cache)
    (state : StandaloneValidHeaderSelfcoreMidQueryState Other)
    (valid : StandaloneValidHeaderSelfcoreMidQueryModels state)
    (zero : StandaloneValidHeaderSelfcoreIsZeroCacheModels state.alphabet) :
    let root := markedTowerWCachedSelfcoreRequests orders cache
    ∃ values updated,selfcoreSourceActualCountRequests orders state=some (values,updated) ∧
      values=root.1.map (fun n : Nat => (n : Int)) ∧
      StandaloneValidHeaderSelfcoreMidQueryModels updated ∧
      StandaloneValidHeaderSelfcoreIsZeroCacheModels updated.alphabet ∧
      MarkedTowerWCacheModels root.2 ∧ cache ⊆ root.2 := by
  obtain ⟨values,updated,run,counted,updatedModels,boundary⟩ :=
    selfcore_source_actual_ALL_count_requests_models orders domain state valid zero
  have root := marked_tower_native_selfcore_ENTIRE_root_requests_shared_execution orders domain cache models
  refine ⟨values,updated,run,?_,updatedModels,boundary,root.2⟩
  rw [root.1,List.map_map]
  exact counted

/-- The inclusive public interval retains the W cache from the preceding
    order. Below the literal offset, the cache and result are unchanged. -/
noncomputable def markedTowerWCachedSelfcoreIntegerSequence (nmax : Int)
    (cache : MarkedTowerWCache) : List Nat×MarkedTowerWCache :=
  if nmax<2 then ([],cache)
  else markedTowerWCachedSelfcoreRequests (List.range' 2 (nmax.toNat-1)) cache

theorem marked_tower_native_selfcore_ENTIRE_inclusive_root_execution
    (nmax : Int) (cache : MarkedTowerWCache) (models : MarkedTowerWCacheModels cache) :
    let root := markedTowerWCachedSelfcoreIntegerSequence nmax cache
    root.1=(List.range' 2 (nmax.toNat-1)).map OeisLabeledSelfcoreNumber ∧
      MarkedTowerWCacheModels root.2 ∧ cache ⊆ root.2 := by
  unfold markedTowerWCachedSelfcoreIntegerSequence
  by_cases small : nmax<2
  · rw [ite_eq_left small]
    have empty : nmax.toNat-1=0 := by omega
    rw [empty,List.range'_zero,List.map_nil]
    exact ⟨rfl,models,fun _ member => member⟩
  · rw [ite_eq_right small]
    apply marked_tower_native_selfcore_ENTIRE_root_requests_shared_execution _ ?_ cache models
    intro n included
    exact ((selfcore_source_actual_integer_ENTIRE_inclusive_range nmax n).mp included).1

/-- The ACTUAL literal selfcore selector returns exactly the whole
    flat-first root execution at every inclusive order, preserving its actual
    context/packed/alphabet caches and the independent recursive W cache. -/
theorem marked_tower_native_selfcore_ENTIRE_actual_public_selector_root_execution
    {Other : Type} (nmax : Int) (cache : MarkedTowerWCache) (models : MarkedTowerWCacheModels cache)
    (state : StandaloneValidHeaderSelfcoreMidQueryState Other)
    (valid : StandaloneValidHeaderSelfcoreMidQueryModels state)
    (zero : StandaloneValidHeaderSelfcoreIsZeroCacheModels state.alphabet) :
    let root := markedTowerWCachedSelfcoreIntegerSequence nmax cache
    ∃ values updated,selfcoreSourceActualSelectorSlice "labeled_reducible_selfcores" nmax state=
      some (.ok (values,updated)) ∧
      values=root.1.map (fun n : Nat => (n : Int)) ∧
      StandaloneValidHeaderSelfcoreMidQueryModels updated ∧
      StandaloneValidHeaderSelfcoreIsZeroCacheModels updated.alphabet ∧
      MarkedTowerWCacheModels root.2 ∧ cache ⊆ root.2 := by
  obtain ⟨values,updated,run,counted,updatedModels,boundary⟩ :=
    selfcore_source_actual_ENTIRE_literal_selector_count_models nmax state valid zero
  have root := marked_tower_native_selfcore_ENTIRE_inclusive_root_execution nmax cache models
  refine ⟨values,updated,run,?_,updatedModels,boundary,root.2⟩
  rw [root.1,List.map_map]
  exact counted

/-- This is the existing exported native table, observed through every
    original-root call and one shared recursive W-cache history. -/
theorem marked_tower_native_selfcore_ENTIRE_public_native_table_root_execution
    (nmax : Int) (cache : MarkedTowerWCache) (models : MarkedTowerWCacheModels cache) :
    let root := markedTowerWCachedSelfcoreIntegerSequence nmax cache
    OeisLabeledSelfcoreNativeTable nmax=root.1.map (fun n : Nat => (n : Int)) ∧
      MarkedTowerWCacheModels root.2 ∧ cache ⊆ root.2 := by
  have root := marked_tower_native_selfcore_ENTIRE_inclusive_root_execution nmax cache models
  refine ⟨?_,root.2⟩
  rw [selfcore_source_actual_ENTIRE_native_table,root.1,List.map_map]
  rfl

theorem marked_tower_native_selfcore_ENTIRE_actual_signed_count_root_execution
    {Other : Type} (n : Int) (domain : 2≤n)
    (cache : MarkedTowerWCache) (models : MarkedTowerWCacheModels cache)
    (state : StandaloneValidHeaderSelfcoreMidQueryState Other)
    (valid : StandaloneValidHeaderSelfcoreMidQueryModels state)
    (zero : StandaloneValidHeaderSelfcoreIsZeroCacheModels state.alphabet) :
    let root := markedTowerWCachedSplitRootCensus (n.toNat-2) 1 cache
    ∃ value updated,selfcoreSourceActualSignedCountQuery n state=some (.ok (value,updated)) ∧
      value=(root.1 : Int) ∧
      StandaloneValidHeaderSelfcoreMidQueryModels updated ∧
      StandaloneValidHeaderSelfcoreIsZeroCacheModels updated.alphabet ∧
      MarkedTowerWCacheModels root.2 ∧ cache ⊆ root.2 := by
  obtain ⟨value,updated,run,counted,updatedModels,boundary⟩ :=
    selfcore_source_actual_signed_count_valid n domain state valid zero
  have root := marked_tower_native_root_ENTIRE_flat_first_shared_execution (n.toNat-2) 1 cache models
  refine ⟨value,updated,run,?_,updatedModels,boundary,root.2⟩
  rw [root.1,marked_tower_native_selfcore_ENTIRE_root_count n.toNat (by omega)]
  exact counted

/-- The selfcore branch of the ACTUAL complete six-output selector observes
    the entire root execution and retains its other two cache components. -/
theorem marked_tower_native_selfcore_ENTIRE_complete_selector_root_execution
    {Other : Type} (nmax : Int) (cache : MarkedTowerWCache) (models : MarkedTowerWCacheModels cache)
    (state : ValidHeaderCompleteSelectorState Other)
    (valid : ValidHeaderCompleteSelectorModels state) :
    let root := markedTowerWCachedSelfcoreIntegerSequence nmax cache
    ∃ values updated,validHeaderCompleteSelector "labeled_reducible_selfcores" nmax state=
      some (.ok (values,updated)) ∧
      values=root.1.map (fun n : Nat => (n : Int)) ∧
      ValidHeaderCompleteSelectorModels updated ∧
      updated.elections=state.elections ∧ updated.strong=state.strong ∧
      MarkedTowerWCacheModels root.2 ∧ cache ⊆ root.2 := by
  obtain ⟨values,updated,run,counted,updatedModels,boundary⟩ :=
    selfcore_source_actual_integer_ENTIRE_sequence_count_models nmax state.selfcore valid.2.2.1 valid.2.2.2
  have root := marked_tower_native_selfcore_ENTIRE_inclusive_root_execution nmax cache models
  refine ⟨values,{state with selfcore := updated},?_,?_,
    ⟨valid.1,valid.2.1,updatedModels,boundary⟩,rfl,rfl,root.2⟩
  · change ((selfcoreSourceActualIntegerSequence nmax state.selfcore).map
      (fun result => (result.1,{state with selfcore := result.2}))).map Except.ok=_
    rw [run]; rfl
  · rw [root.1,List.map_map]
    exact counted

theorem marked_tower_native_selfcore_ENTIRE_complete_native_table_root_execution
    (nmax : Int) (cache : MarkedTowerWCache) (models : MarkedTowerWCacheModels cache) :
    let root := markedTowerWCachedSelfcoreIntegerSequence nmax cache
    validHeaderCompleteSelectorNativeTable .selfcore nmax=root.1.map (fun n : Nat => (n : Int)) ∧
      MarkedTowerWCacheModels root.2 ∧ cache ⊆ root.2 := by
  have root := marked_tower_native_selfcore_ENTIRE_inclusive_root_execution nmax cache models
  refine ⟨?_,root.2⟩
  rw [valid_header_complete_selector_ALL_six_native_tables,root.1,List.map_map]
  simp only [validHeaderCompleteSelectorOffset,validHeaderCompleteSelectorNumber]
  congr 2


-- FR509: literal heterogeneous W dictionary and whole graph/public execution.

/-- The heterogeneous `_tt_state` dictionary: scalar foreign keys (including
    `tabs`) and dependent `("W",size,marks,em,depth)` entries are distinct. -/
abbrev MarkedTowerSharedCache (Other : Type) :=
  List (Sum (String×Other) MarkedTowerWCacheEntry)

noncomputable def markedTowerSharedWView {Other : Type} :
    MarkedTowerSharedCache Other → MarkedTowerWCache
  | [] => []
  | .inl _::rest => markedTowerSharedWView rest
  | .inr entry::rest => entry::markedTowerSharedWView rest

def markedTowerSharedForeignView {Other : Type} :
    MarkedTowerSharedCache Other → List (String×Other)
  | [] => []
  | .inl entry::rest => entry::markedTowerSharedForeignView rest
  | .inr _::rest => markedTowerSharedForeignView rest

noncomputable def markedTowerSharedFindW {Other : Type} (key : MarkedTowerWCacheKey) :
    MarkedTowerSharedCache Other → Option (FiniteWeightedTable (Fin key.2.2.2 → Nat))
  | [] => none
  | .inl _::rest => markedTowerSharedFindW key rest
  | .inr entry::rest => if same : entry.1=key then some (same ▸ entry.2)
      else markedTowerSharedFindW key rest

def markedTowerSharedFindForeign {Other : Type} (key : String) :
    MarkedTowerSharedCache Other → Option Other
  | [] => none
  | .inl entry::rest => if key==entry.1 then some entry.2 else markedTowerSharedFindForeign key rest
  | .inr _::rest => markedTowerSharedFindForeign key rest

theorem marked_tower_shared_ENTIRE_W_lookup_view {Other : Type}
    (key : MarkedTowerWCacheKey) (cache : MarkedTowerSharedCache Other) :
    markedTowerSharedFindW key cache=markedTowerWCacheFind key (markedTowerSharedWView cache) := by
  induction cache with
  | nil => rfl
  | cons entry rest ih =>
    cases entry with
    | inl entry => exact ih
    | inr entry =>
      simp only [markedTowerSharedFindW,markedTowerSharedWView,markedTowerWCacheFind]
      split <;> simp_all

theorem marked_tower_shared_ENTIRE_foreign_lookup_view {Other : Type}
    (key : String) (cache : MarkedTowerSharedCache Other) :
    markedTowerSharedFindForeign key cache=(markedTowerSharedForeignView cache).lookup key := by
  induction cache with
  | nil => rfl
  | cons entry rest ih =>
    cases entry with
    | inl entry =>
      rcases entry with ⟨tag,value⟩
      simp only [markedTowerSharedFindForeign,markedTowerSharedForeignView,List.lookup_cons,ih]
      cases key==tag <;> rfl
    | inr entry => exact ih

/-- Dictionary assignment replaces only the identical W tuple key. -/
noncomputable def markedTowerSharedStoreW {Other : Type} (key : MarkedTowerWCacheKey)
    (table : FiniteWeightedTable (Fin key.2.2.2 → Nat)) (cache : MarkedTowerSharedCache Other) :
    MarkedTowerSharedCache Other :=
  .inr ⟨key,table⟩::cache.filter (fun entry => match entry with
    | .inl _ => true
    | .inr value => decide (value.1≠key))

public theorem fr509_filtered_views {Other : Type} (key : MarkedTowerWCacheKey)
    (cache : MarkedTowerSharedCache Other) :
    let filtered := cache.filter (fun entry => match entry with
      | .inl _ => true
      | .inr value => decide (value.1≠key))
    markedTowerSharedWView filtered=(markedTowerSharedWView cache).filter (fun entry => decide (entry.1≠key)) ∧
      markedTowerSharedForeignView filtered=markedTowerSharedForeignView cache := by
  induction cache with
  | nil => exact ⟨rfl,rfl⟩
  | cons entry rest ih =>
    cases entry with
    | inl entry =>
      simpa only [List.filter_cons,ite_true,markedTowerSharedWView,markedTowerSharedForeignView]
        using (And.intro ih.1 (congrArg (List.cons entry) ih.2))
    | inr entry =>
      by_cases same : entry.1=key
      · simp only [same,ne_eq,not_true_eq_false,decide_false,List.filter_cons_of_neg,
          Bool.false_eq_true,not_false_eq_true,markedTowerSharedWView,markedTowerSharedForeignView]
        exact ih
      · simp only [same,ne_eq,not_false_eq_true,decide_true,List.filter_cons_of_pos,
          markedTowerSharedWView,markedTowerSharedForeignView]
        exact ⟨congrArg (List.cons entry) ih.1,ih.2⟩

theorem marked_tower_shared_ENTIRE_assignment_both_views {Other : Type}
    (key : MarkedTowerWCacheKey) (table : FiniteWeightedTable (Fin key.2.2.2 → Nat))
    (cache : MarkedTowerSharedCache Other) :
    markedTowerSharedWView (markedTowerSharedStoreW key table cache)=
        markedTowerWCacheStore key table (markedTowerSharedWView cache) ∧
      markedTowerSharedForeignView (markedTowerSharedStoreW key table cache)=
        markedTowerSharedForeignView cache := by
  have filtered := fr509_filtered_views key cache
  unfold markedTowerSharedStoreW markedTowerWCacheStore
  simp only [markedTowerSharedWView,markedTowerSharedForeignView]
  exact ⟨congrArg (List.cons (⟨key,table⟩ : MarkedTowerWCacheEntry)) filtered.1,filtered.2⟩

noncomputable def markedTowerSharedAssemble {Other : Type} (cache : MarkedTowerWCache)
    (foreign : List (String×Other)) : MarkedTowerSharedCache Other :=
  cache.map Sum.inr ++ foreign.map Sum.inl

public theorem fr509_views_append {Other : Type} (first second : MarkedTowerSharedCache Other) :
    markedTowerSharedWView (first++second)=markedTowerSharedWView first++markedTowerSharedWView second ∧
      markedTowerSharedForeignView (first++second)=markedTowerSharedForeignView first++markedTowerSharedForeignView second := by
  induction first with
  | nil => exact ⟨rfl,rfl⟩
  | cons entry rest ih =>
    cases entry with
    | inl entry => exact ⟨ih.1,congrArg (List.cons entry) ih.2⟩
    | inr entry => exact ⟨congrArg (List.cons entry) ih.1,ih.2⟩

theorem marked_tower_shared_ENTIRE_assembled_both_views {Other : Type}
    (cache : MarkedTowerWCache) (foreign : List (String×Other)) :
    markedTowerSharedWView (markedTowerSharedAssemble cache foreign)=cache ∧
      markedTowerSharedForeignView (markedTowerSharedAssemble cache foreign)=foreign := by
  have left : markedTowerSharedWView (cache.map (Sum.inr (α:=String×Other)))=cache ∧
      markedTowerSharedForeignView (cache.map (Sum.inr (α:=String×Other)))=[] := by
    induction cache with
    | nil => exact ⟨rfl,rfl⟩
    | cons entry rest ih => exact ⟨congrArg (List.cons entry) ih.1,ih.2⟩
  have right : markedTowerSharedWView (foreign.map (Sum.inl (β:=MarkedTowerWCacheEntry)))=[] ∧
      markedTowerSharedForeignView (foreign.map (Sum.inl (β:=MarkedTowerWCacheEntry)))=foreign := by
    induction foreign with
    | nil => exact ⟨rfl,rfl⟩
    | cons entry rest ih => exact ⟨ih.1,congrArg (List.cons entry) ih.2⟩
  have joined := fr509_views_append (cache.map (Sum.inr (α:=String×Other))) (foreign.map Sum.inl)
  simpa only [markedTowerSharedAssemble,left.1,left.2,right.1,right.2,List.append_nil,List.nil_append] using joined

/-- Reordering representations preserves EVERY actual dictionary lookup,
    including the opaque `tabs` payload. It need not preserve list interleaving. -/
theorem marked_tower_shared_ENTIRE_roundtrip_ALL_key_observations {Other : Type}
    (cache : MarkedTowerSharedCache Other) :
    let assembled := markedTowerSharedAssemble (markedTowerSharedWView cache) (markedTowerSharedForeignView cache)
    (∀ key,markedTowerSharedFindW key assembled=markedTowerSharedFindW key cache) ∧
      (∀ key,markedTowerSharedFindForeign key assembled=markedTowerSharedFindForeign key cache) := by
  have views := marked_tower_shared_ENTIRE_assembled_both_views
    (markedTowerSharedWView cache) (markedTowerSharedForeignView cache)
  constructor
  · intro key; rw [marked_tower_shared_ENTIRE_W_lookup_view,views.1,marked_tower_shared_ENTIRE_W_lookup_view]
  · intro key; rw [marked_tower_shared_ENTIRE_foreign_lookup_view,views.2,marked_tower_shared_ENTIRE_foreign_lookup_view]

noncomputable def markedTowerSharedRunW {Other Value : Type}
    (program : MarkedTowerWCache → Value×MarkedTowerWCache) (cache : MarkedTowerSharedCache Other) :
    Value×MarkedTowerSharedCache Other :=
  let result := program (markedTowerSharedWView cache)
  (result.1,markedTowerSharedAssemble result.2 (markedTowerSharedForeignView cache))

theorem marked_tower_shared_ENTIRE_run_both_views {Other Value : Type}
    (program : MarkedTowerWCache → Value×MarkedTowerWCache) (cache : MarkedTowerSharedCache Other) :
    let result := markedTowerSharedRunW program cache
    result.1=(program (markedTowerSharedWView cache)).1 ∧
      markedTowerSharedWView result.2=(program (markedTowerSharedWView cache)).2 ∧
      markedTowerSharedForeignView result.2=markedTowerSharedForeignView cache :=
  ⟨rfl,marked_tower_shared_ENTIRE_assembled_both_views _ _⟩

def MarkedTowerSharedCacheModels {Other : Type} (cache : MarkedTowerSharedCache Other) : Prop :=
  MarkedTowerWCacheModels (markedTowerSharedWView cache)

/-- Whole root execution on the heterogeneous source dictionary; every
    child call uses the same W slice and foreign entries survive unchanged. -/
noncomputable def markedTowerSharedRootCensus {Other : Type} (plain proper : Nat)
    (cache : MarkedTowerSharedCache Other) : Nat×MarkedTowerSharedCache Other :=
  markedTowerSharedRunW (markedTowerWCachedSplitRootCensus plain proper) cache

theorem marked_tower_original_root_ENTIRE_heterogeneous_dictionary_graph_count
    {C Other : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (cache : MarkedTowerSharedCache Other) (models : MarkedTowerSharedCacheModels cache) :
    let run := markedTowerSharedRootCensus
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length cache
    run.1=(markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.length ∧
      MarkedTowerSharedCacheModels run.2 ∧
      markedTowerSharedWView cache ⊆ markedTowerSharedWView run.2 ∧
      markedTowerSharedForeignView run.2=markedTowerSharedForeignView cache ∧
      (∀ key,markedTowerSharedFindForeign key run.2=markedTowerSharedFindForeign key cache) := by
  dsimp only [markedTowerSharedRootCensus]
  have root := marked_tower_original_root_ENTIRE_flat_first_graph_census_shared_execution vertices header marks
    (markedTowerSharedWView cache) models
  have views := marked_tower_shared_ENTIRE_run_both_views
    (markedTowerWCachedSplitRootCensus
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length) cache
  refine ⟨views.1.trans root.1,?_,?_,views.2.2,?_⟩
  · change MarkedTowerWCacheModels (markedTowerSharedWView _)
    rw [views.2.1]; exact root.2.1
  · rw [views.2.1]; exact root.2.2
  · intro key
    rw [marked_tower_shared_ENTIRE_foreign_lookup_view,views.2.2,marked_tower_shared_ENTIRE_foreign_lookup_view]

/-- The literal heterogeneous W-key branch: a hit preserves the dictionary;
    a miss finishes the ordered child/tmp/out schedule before parent assignment. -/
noncomputable def markedTowerSharedWSource {Other : Type}
    (size marks : Nat) (em : Bool) (depth : Nat) (cache : MarkedTowerSharedCache Other) :
    FiniteWeightedTable (Fin depth → Nat)×MarkedTowerSharedCache Other :=
  match markedTowerSharedFindW (size,marks,em,depth) cache with
  | some table => (table,cache)
  | none =>
    let fresh := markedTowerSharedRunW
      (markedTowerWCachedOut (markedTowerWCachedFuel size) size marks em depth) cache
    (fresh.1,markedTowerSharedStoreW (size,marks,em,depth) fresh.1 fresh.2)

/-- The complete literal hit/miss branch has the SAME entire W slice as the
    ordered shared-cache interpreter, and preserves every foreign observation. -/
theorem marked_tower_shared_ENTIRE_W_source_both_views {Other : Type}
    (size marks : Nat) (em : Bool) (depth : Nat) (cache : MarkedTowerSharedCache Other) :
    let run := markedTowerSharedWSource size marks em depth cache
    let projected := markedTowerWCachedSource size marks em depth (markedTowerSharedWView cache)
    run.1=projected.1 ∧ markedTowerSharedWView run.2=projected.2 ∧
      markedTowerSharedForeignView run.2=markedTowerSharedForeignView cache := by
  cases found : markedTowerSharedFindW (size,marks,em,depth) cache with
  | some table =>
    have projectedFound : markedTowerWCacheFind (size,marks,em,depth) (markedTowerSharedWView cache)=some table :=
      (marked_tower_shared_ENTIRE_W_lookup_view _ cache).symm.trans found
    have hit := marked_tower_native_ENTIRE_cached_fuel_hit (size+1) size marks em depth
      (markedTowerSharedWView cache) table projectedFound
    change markedTowerWCachedSource size marks em depth (markedTowerSharedWView cache)=(table,markedTowerSharedWView cache) at hit
    simp [markedTowerSharedWSource,found,hit]
  | none =>
    have projectedAbsent : markedTowerWCacheFind (size,marks,em,depth) (markedTowerSharedWView cache)=none :=
      (marked_tower_shared_ENTIRE_W_lookup_view _ cache).symm.trans found
    have miss := marked_tower_native_ENTIRE_cached_source_miss size marks em depth
      (markedTowerSharedWView cache) projectedAbsent
    have views := marked_tower_shared_ENTIRE_run_both_views
      (markedTowerWCachedOut (markedTowerWCachedFuel size) size marks em depth) cache
    have assigned := marked_tower_shared_ENTIRE_assignment_both_views (size,marks,em,depth)
      (markedTowerSharedRunW (markedTowerWCachedOut (markedTowerWCachedFuel size) size marks em depth) cache).1
      (markedTowerSharedRunW (markedTowerWCachedOut (markedTowerWCachedFuel size) size marks em depth) cache).2
    simp only [markedTowerSharedWSource,found,miss]
    refine ⟨views.1,?_,assigned.2.trans views.2.2⟩
    rw [assigned.1,views.1,views.2.1]

theorem marked_tower_shared_ENTIRE_W_source_hit_is_unchanged {Other : Type}
    (size marks : Nat) (em : Bool) (depth : Nat) (cache : MarkedTowerSharedCache Other)
    (table : FiniteWeightedTable (Fin depth → Nat))
    (found : markedTowerSharedFindW (size,marks,em,depth) cache=some table) :
    markedTowerSharedWSource size marks em depth cache=(table,cache) := by
  simp only [markedTowerSharedWSource,found]

theorem marked_tower_shared_ENTIRE_W_source_parent_present {Other : Type}
    (size marks : Nat) (em : Bool) (depth : Nat) (cache : MarkedTowerSharedCache Other) :
    let run := markedTowerSharedWSource size marks em depth cache
    markedTowerSharedFindW (size,marks,em,depth) run.2=some run.1 := by
  have views := marked_tower_shared_ENTIRE_W_source_both_views size marks em depth cache
  dsimp only
  rw [marked_tower_shared_ENTIRE_W_lookup_view,views.2.1,
    marked_tower_native_ENTIRE_shared_cache_parent_present,views.1]

theorem marked_tower_shared_ENTIRE_W_source_repeat_is_unchanged {Other : Type}
    (size marks : Nat) (em : Bool) (depth : Nat) (cache : MarkedTowerSharedCache Other) :
    let first := markedTowerSharedWSource size marks em depth cache
    markedTowerSharedWSource size marks em depth first.2=(first.1,first.2) :=
  marked_tower_shared_ENTIRE_W_source_hit_is_unchanged size marks em depth _ _
    (marked_tower_shared_ENTIRE_W_source_parent_present size marks em depth cache)

theorem marked_tower_shared_ENTIRE_W_source_execution {Other : Type}
    (size marks : Nat) (em : Bool) (depth : Nat) (cache : MarkedTowerSharedCache Other)
    (models : MarkedTowerSharedCacheModels cache) :
    let run := markedTowerSharedWSource size marks em depth cache
    run.1=markedTowerNativeWProduction size marks em depth ∧
      MarkedTowerSharedCacheModels run.2 ∧ markedTowerSharedWView cache ⊆ markedTowerSharedWView run.2 ∧
      markedTowerSharedForeignView run.2=markedTowerSharedForeignView cache ∧
      (∀ key,markedTowerSharedFindForeign key run.2=markedTowerSharedFindForeign key cache) := by
  have projected := marked_tower_native_ENTIRE_shared_cache_execution size marks em depth
    (markedTowerSharedWView cache) models
  have views := marked_tower_shared_ENTIRE_W_source_both_views size marks em depth cache
  refine ⟨views.1.trans projected.1,?_,?_,views.2.2,?_⟩
  · unfold MarkedTowerSharedCacheModels; rw [views.2.1]; exact projected.2.1
  · rw [views.2.1]; exact projected.2.2
  · intro key
    rw [marked_tower_shared_ENTIRE_foreign_lookup_view,views.2.2,marked_tower_shared_ENTIRE_foreign_lookup_view]

/-- Arbitrary dependent W histories execute the literal heterogeneous branch
    against the dictionary returned by the previous call. -/
noncomputable def markedTowerSharedWRequests {Other : Type} :
    List MarkedTowerWCacheKey → MarkedTowerSharedCache Other →
      List MarkedTowerWCacheEntry×MarkedTowerSharedCache Other
  | [],cache => ([],cache)
  | key::rest,cache =>
    let first := markedTowerSharedWSource key.1 key.2.1 key.2.2.1 key.2.2.2 cache
    let later := markedTowerSharedWRequests rest first.2
    (⟨key,first.1⟩::later.1,later.2)

theorem marked_tower_shared_ENTIRE_W_histories_both_views {Other : Type}
    (keys : List MarkedTowerWCacheKey) (cache : MarkedTowerSharedCache Other) :
    let run := markedTowerSharedWRequests keys cache
    let projected := markedTowerWCachedRequests keys (markedTowerSharedWView cache)
    run.1=projected.1 ∧ markedTowerSharedWView run.2=projected.2 ∧
      markedTowerSharedForeignView run.2=markedTowerSharedForeignView cache := by
  induction keys generalizing cache with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons key rest ih =>
    have first := marked_tower_shared_ENTIRE_W_source_both_views key.1 key.2.1 key.2.2.1 key.2.2.2 cache
    have later := ih (markedTowerSharedWSource key.1 key.2.1 key.2.2.1 key.2.2.2 cache).2
    dsimp only [markedTowerSharedWRequests,markedTowerWCachedRequests]
    refine ⟨?_,?_,later.2.2.trans first.2.2⟩
    · rw [later.1,first.1,first.2.1]
    · rw [later.2.1,first.2.1]

theorem marked_tower_shared_ENTIRE_W_ALL_request_histories {Other : Type}
    (keys : List MarkedTowerWCacheKey) (cache : MarkedTowerSharedCache Other)
    (models : MarkedTowerSharedCacheModels cache) :
    let run := markedTowerSharedWRequests keys cache
    run.1=keys.map (fun key => (⟨key,markedTowerNativeWProduction key.1 key.2.1 key.2.2.1 key.2.2.2⟩ : MarkedTowerWCacheEntry)) ∧
      MarkedTowerSharedCacheModels run.2 ∧ markedTowerSharedWView cache ⊆ markedTowerSharedWView run.2 ∧
      markedTowerSharedForeignView run.2=markedTowerSharedForeignView cache ∧
      (∀ key,markedTowerSharedFindForeign key run.2=markedTowerSharedFindForeign key cache) ∧
      (∀ key∈keys,markedTowerSharedFindW key run.2=
        some (markedTowerNativeWProduction key.1 key.2.1 key.2.2.1 key.2.2.2)) := by
  have projected := marked_tower_native_ENTIRE_shared_cache_ALL_request_histories keys (markedTowerSharedWView cache) models
  have views := marked_tower_shared_ENTIRE_W_histories_both_views keys cache
  refine ⟨views.1.trans projected.1,?_,?_,views.2.2,?_,?_⟩
  · unfold MarkedTowerSharedCacheModels; rw [views.2.1]; exact projected.2.1
  · rw [views.2.1]; exact projected.2.2.1
  · intro key
    rw [marked_tower_shared_ENTIRE_foreign_lookup_view,views.2.2,marked_tower_shared_ENTIRE_foreign_lookup_view]
  · intro key member
    rw [marked_tower_shared_ENTIRE_W_lookup_view,views.2.1]
    exact projected.2.2.2 key member

noncomputable def markedTowerSharedSelfcoreIntegerSequence {Other : Type} (nmax : Int)
    (cache : MarkedTowerSharedCache Other) : List Nat×MarkedTowerSharedCache Other :=
  markedTowerSharedRunW (markedTowerWCachedSelfcoreIntegerSequence nmax) cache

/-- Join the whole original-root census and its heterogeneous dictionary to
    the ACTUAL complete selfcore selector. The selector's other state components
    remain explicit; this states value correspondence, not cache identity. -/
theorem marked_tower_shared_selfcore_ENTIRE_complete_selector_execution
    {Other Payload : Type} (nmax : Int) (cache : MarkedTowerSharedCache Payload)
    (models : MarkedTowerSharedCacheModels cache)
    (state : ValidHeaderCompleteSelectorState Other) (valid : ValidHeaderCompleteSelectorModels state) :
    let root := markedTowerSharedSelfcoreIntegerSequence nmax cache
    ∃ values updated,validHeaderCompleteSelector "labeled_reducible_selfcores" nmax state=
      some (.ok (values,updated)) ∧ values=root.1.map (fun n : Nat => (n : Int)) ∧
      ValidHeaderCompleteSelectorModels updated ∧ updated.elections=state.elections ∧ updated.strong=state.strong ∧
      MarkedTowerSharedCacheModels root.2 ∧ markedTowerSharedWView cache ⊆ markedTowerSharedWView root.2 ∧
      markedTowerSharedForeignView root.2=markedTowerSharedForeignView cache ∧
      (∀ key,markedTowerSharedFindForeign key root.2=markedTowerSharedFindForeign key cache) := by
  obtain ⟨values,updated,run,counted,updatedModels,elections,strong,cacheModels,growth⟩ :=
    marked_tower_native_selfcore_ENTIRE_complete_selector_root_execution nmax (markedTowerSharedWView cache) models state valid
  have views := marked_tower_shared_ENTIRE_run_both_views (markedTowerWCachedSelfcoreIntegerSequence nmax) cache
  dsimp only [markedTowerSharedSelfcoreIntegerSequence]
  refine ⟨values,updated,run,?_,updatedModels,elections,strong,?_,?_,views.2.2,?_⟩
  · rw [views.1]; exact counted
  · unfold MarkedTowerSharedCacheModels; rw [views.2.1]; exact cacheModels
  · rw [views.2.1]; exact growth
  · intro key
    rw [marked_tower_shared_ENTIRE_foreign_lookup_view,views.2.2,marked_tower_shared_ENTIRE_foreign_lookup_view]


/-! Literal sorted-descriptor census for the complete original level graph family. -/

section LevelDescriptorReindex
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}

def markedTowerLevelIndexedReindex (labels : LabelIso (Fin c) (Fin c))
    (indexed : LevelCompleteIndexedPartition V h marks children ret c) :
    LevelCompleteIndexedPartition V h marks children ret c :=
  ⟨{ partition := indexed.val.partition
     roots := fun i => indexed.val.roots (labels.forward i)
     rootFixed := fun i => indexed.val.rootFixed (labels.forward i)
     distinct := fun i j same => label_iso_injective labels (indexed.val.distinct _ _ same)
     complete := fun r fixed => by
       obtain ⟨i, same⟩ := indexed.val.complete r fixed
       exact ⟨labels.backward i, by rw [labels.right_inverse]; exact same⟩ },
    (fun i => indexed.property.1 (labels.forward i)), indexed.property.2⟩

theorem marked_tower_level_indexed_reindex_roundtrip (labels : LabelIso (Fin c) (Fin c))
    (indexed : LevelCompleteIndexedPartition V h marks children ret c) :
    markedTowerLevelIndexedReindex labels.symm (markedTowerLevelIndexedReindex labels indexed) = indexed := by
  apply Subtype.ext
  apply level_indexed_partial_partition_ext
  · rfl
  · funext i
    exact congrArg indexed.val.roots (labels.right_inverse i)

theorem marked_tower_level_indexed_reindex_ALL_physical_slots
    (colors : LevelSlotColorSpec h marks children ret) (labels : LabelIso (Fin c) (Fin c))
    (indexed : LevelCompleteIndexedPartition V h marks children ret c) (i : Fin c) :
    ((levelCompleteIndexedAllocationLabels colors).forward (markedTowerLevelIndexedReindex labels indexed)).val i =
      ((levelCompleteIndexedAllocationLabels colors).forward indexed).val (labels.forward i) := rfl

variable (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
  (selected : LevelMarkedFlatGraph V h (fun v => marks v ∨ children v) ret → Prop)

def markedTowerLevelCompleteDecorationReindex (labels : LabelIso (Fin c) (Fin c))
    (data : LevelMarkedCompleteIndexedDecorations listing h marks children ret c selected) :
    LevelMarkedCompleteIndexedDecorations listing h marks children ret c selected :=
  ⟨markedTowerLevelIndexedReindex labels data.fst, data.snd⟩

def markedTowerLevelCompleteDecorationReindexLabels (labels : LabelIso (Fin c) (Fin c)) :
    LabelIso (LevelMarkedCompleteIndexedDecorations listing h marks children ret c selected)
      (LevelMarkedCompleteIndexedDecorations listing h marks children ret c selected) where
  forward := markedTowerLevelCompleteDecorationReindex listing selected labels
  backward := markedTowerLevelCompleteDecorationReindex listing selected labels.symm
  left_inverse data := by
    apply Sigma.ext
    · exact marked_tower_level_indexed_reindex_roundtrip labels data.fst
    · rfl
  right_inverse data := by
    apply Sigma.ext
    · exact marked_tower_level_indexed_reindex_roundtrip labels.symm data.fst
    · rfl

noncomputable def markedTowerLevelCompleteAllocationDecorationLabels :
    LabelIso (LevelMarkedCompleteIndexedDecorations listing h marks children ret c selected)
      (LevelMarkedAllocationDecorations listing h marks children ret c selected colors) :=
  (dependentSigmaReindexLabels (levelCompleteIndexedAllocationLabels colors).symm
    (LevelMarkedCompleteIndexedDecorationFiber listing h marks children ret c selected)).symm

noncomputable def markedTowerLevelAllocationDecorationReindexLabels (labels : LabelIso (Fin c) (Fin c)) :
    LabelIso (LevelMarkedAllocationDecorations listing h marks children ret c selected colors)
      (LevelMarkedAllocationDecorations listing h marks children ret c selected colors) :=
  (markedTowerLevelCompleteAllocationDecorationLabels listing colors selected).symm.trans
    ((markedTowerLevelCompleteDecorationReindexLabels listing selected labels).trans
      (markedTowerLevelCompleteAllocationDecorationLabels listing colors selected))

theorem marked_tower_level_allocation_reindex_ALL_physical_slots
    (labels : LabelIso (Fin c) (Fin c))
    (data : LevelMarkedAllocationDecorations listing h marks children ret c selected colors) (i : Fin c) :
    ((markedTowerLevelAllocationDecorationReindexLabels listing colors selected labels).forward data).fst.val i =
      data.fst.val (labels.forward i) := by
  change ((levelCompleteIndexedAllocationLabels colors).forward
    (markedTowerLevelIndexedReindex labels ((levelCompleteIndexedAllocationLabels colors).backward data.fst))).val i = _
  rw [marked_tower_level_indexed_reindex_ALL_physical_slots, (levelCompleteIndexedAllocationLabels colors).right_inverse]

/-- Physical slot reindexing changes no partition, assembly, returned child,
    source subset, or selected decoded graph. -/
theorem marked_tower_level_complete_reindex_ENTIRE_original_payload
    (labels : LabelIso (Fin c) (Fin c))
    (data : LevelMarkedCompleteIndexedDecorations listing h marks children ret c selected) :
    ((markedTowerLevelCompleteDecorationReindexLabels listing selected labels).forward data).fst.val.partition =
      data.fst.val.partition ∧
    HEq ((markedTowerLevelCompleteDecorationReindexLabels listing selected labels).forward data).snd data.snd :=
  ⟨rfl, HEq.rfl⟩

def markedTowerLevelSignatureWordReindex {k : Nat} (labels : LabelIso (Fin c) (Fin c))
    (word : LevelSlotSignatureWord k c) : LevelSlotSignatureWord k c :=
  ⟨fun i => word.val (labels.forward i), fun i => word.property (labels.forward i)⟩

abbrev MarkedTowerLevelWordDecorations (word : LevelSlotSignatureWord (listing.elements.length - 1) c) :=
  Sigma (fun allocation : LevelSignatureAllocationStratum listing h marks children ret c (fun i => (word.val i).val) =>
    LevelMarkedAllocationDecorationFiber listing h marks children ret c selected colors allocation.val)

def markedTowerLevelWordDecorationFlattenLabels
    (word : LevelSlotSignatureWord (listing.elements.length - 1) c) :
    LabelIso (MarkedTowerLevelWordDecorations listing colors selected word)
      {data : LevelMarkedAllocationDecorations listing h marks children ret c selected colors //
        ∀ i, LevelSlotSignatureSpec listing marks children (LevelOrdinaryFiller h marks children ret)
          (word.val i).val (data.fst.val i)} where
  forward data := ⟨⟨data.fst.val, data.snd⟩, data.fst.property⟩
  backward data := ⟨⟨data.val.fst, data.property⟩, data.val.snd⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

noncomputable def markedTowerLevelWordDecorationReindexLabels
    (labels : LabelIso (Fin c) (Fin c)) (word : LevelSlotSignatureWord (listing.elements.length - 1) c) :
    LabelIso (MarkedTowerLevelWordDecorations listing colors selected word)
      (MarkedTowerLevelWordDecorations listing colors selected (markedTowerLevelSignatureWordReindex labels word)) := by
  let whole := markedTowerLevelAllocationDecorationReindexLabels listing colors selected labels
  let P := fun data : LevelMarkedAllocationDecorations listing h marks children ret c selected colors =>
    ∀ i, LevelSlotSignatureSpec listing marks children (LevelOrdinaryFiller h marks children ret)
      (word.val i).val (data.fst.val i)
  let Q := fun data : LevelMarkedAllocationDecorations listing h marks children ret c selected colors =>
    ∀ i, LevelSlotSignatureSpec listing marks children (LevelOrdinaryFiller h marks children ret)
      (word.val (labels.forward i)).val (data.fst.val i)
  have compatible : ∀ data, P data ↔ Q (whole.forward data) := by
    intro data
    constructor
    · intro spec i
      rw [marked_tower_level_allocation_reindex_ALL_physical_slots]
      exact spec (labels.forward i)
    · intro spec i
      have observed := spec (labels.backward i)
      rw [marked_tower_level_allocation_reindex_ALL_physical_slots, labels.right_inverse] at observed
      exact observed
  exact (markedTowerLevelWordDecorationFlattenLabels listing colors selected word).trans
    ((restrictedLabelIso whole P Q compatible).trans
      (markedTowerLevelWordDecorationFlattenLabels listing colors selected (markedTowerLevelSignatureWordReindex labels word)).symm)

theorem marked_tower_level_word_reindex_ENTIRE_selected_count
    (labels : LabelIso (Fin c) (Fin c)) (word : LevelSlotSignatureWord (listing.elements.length - 1) c) :
    finiteCardinality ⟨levelMarkedSignatureWordDecorationsListing listing h marks children ret c selected colors word⟩ =
      finiteCardinality ⟨levelMarkedSignatureWordDecorationsListing listing h marks children ret c selected colors
        (markedTowerLevelSignatureWordReindex labels word)⟩ := by
  let iso := markedTowerLevelWordDecorationReindexLabels listing colors selected labels word
  exact cardinality_bijection _ _ iso.forward iso.backward iso.left_inverse iso.right_inverse

/-- The literal recursive coefficient, including the physical label factor,
    attached to one ordered descriptor word. -/
noncomputable def markedTowerLevelNativeDescriptorWeight (_colors : LevelSlotColorSpec h marks children ret) {childBudget : Nat}
    (target : LevelFiniteRefinedKey (listing.elements.length - 1) childBudget)
    (word : LevelSlotSignatureWord (listing.elements.length - 1) c) : Nat :=
  levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
    (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome (levelSlotSignatureWordList word) *
  levelSlotRecursiveCoefficientConvolution (fun i => (word.val i).val)
    (levelSlotRecursiveFreeCount (listing.elements.length - 1) (fun i => (word.val i).val))
    (levelSlotRecursiveResidualReturn ret.isSome (fun i => (word.val i).val)) target
    (fun i key => levelRefinedNativeCoefficient ((word.val i).val.size - 1)
      (levelSlotRecursiveMarkBudget (word.val i).val) (levelSlotRecursiveChildBudget (word.val i).val)
      (word.val i).val.absorbed key)

theorem marked_tower_level_ENTIRE_native_descriptor_physical_count {childBudget : Nat}
    (target : LevelFiniteRefinedKey (listing.elements.length - 1) childBudget)
    (word : LevelSlotSignatureWord (listing.elements.length - 1) c) :
    markedTowerLevelNativeDescriptorWeight listing colors target word =
      finiteCardinality ⟨levelMarkedSignatureWordDecorationsListing listing h marks children ret c
        (levelMarkedRefinedGraphSelection listing h marks children ret
          (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target)) colors word⟩ := by
  let signatures := fun i => (word.val i).val
  have coefficients :
      (fun i key => levelRefinedNativeCoefficient ((word.val i).val.size - 1)
        (levelSlotRecursiveMarkBudget (word.val i).val) (levelSlotRecursiveChildBudget (word.val i).val)
        (word.val i).val.absorbed key) = levelSlotCanonicalRecursiveCoefficients signatures := by
    funext i key
    exact level_refined_native_coefficient_correct _ _ _ _ key
  have grouped := cardinality_sigma
    (levelSignatureAllocationStratumListing listing colors c signatures)
    (fun allocation => ⟨levelMarkedAllocationDecorationFiberListing listing h marks children ret c
      (levelMarkedRefinedGraphSelection listing h marks children ret
        (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target)) colors allocation.val⟩)
    ⟨levelMarkedSignatureWordDecorationsListing listing h marks children ret c
      (levelMarkedRefinedGraphSelection listing h marks children ret
        (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target)) colors word⟩
  rw [level_refined_signature_recursive_factor listing colors signatures,
    level_recursive_signature_arithmetic_weight listing colors signatures,
    level_recursive_signature_assembly_dp_convolution listing colors signatures target,
    level_recursive_weighted_allocation_independent_convolution listing colors signatures target] at grouped
  unfold markedTowerLevelNativeDescriptorWeight
  rw [coefficients]
  exact grouped.symm

/-- No exchangeability premise: both physical maps prove permutation invariance
    for the ACTUAL native recursive coefficient at every parent size/key. -/
theorem marked_tower_level_native_descriptor_ENTIRE_permutation
    (labels : LabelIso (Fin c) (Fin c)) {childBudget : Nat}
    (target : LevelFiniteRefinedKey (listing.elements.length - 1) childBudget)
    (word : LevelSlotSignatureWord (listing.elements.length - 1) c) :
    markedTowerLevelNativeDescriptorWeight listing colors target word =
      markedTowerLevelNativeDescriptorWeight listing colors target (markedTowerLevelSignatureWordReindex labels word) := by
  rw [marked_tower_level_ENTIRE_native_descriptor_physical_count listing colors target word,
    marked_tower_level_ENTIRE_native_descriptor_physical_count listing colors target]
  exact marked_tower_level_word_reindex_ENTIRE_selected_count listing colors _ labels word

end LevelDescriptorReindex
section SortedLevelDescriptors

def markedTowerLevelDescriptorColor : LevelSlotRootColor → Nat
  | .mark => 0
  | .child => 1
  | .filler => 2

/-- The literal Python descriptor is (size, marks, children, entry color,
    absorbed return), with m<c<f and the return flag last. -/
def MarkedTowerLevelDescriptorLE (a b : LevelSlotSignature) : Prop :=
  a.size < b.size ∨ a.size = b.size ∧
    (a.markCount < b.markCount ∨ a.markCount = b.markCount ∧
      (a.childCount < b.childCount ∨ a.childCount = b.childCount ∧
        (markedTowerLevelDescriptorColor a.rootColor < markedTowerLevelDescriptorColor b.rootColor ∨
          markedTowerLevelDescriptorColor a.rootColor = markedTowerLevelDescriptorColor b.rootColor ∧
            bitValue a.absorbed ≤ bitValue b.absorbed)))

theorem marked_tower_level_descriptor_order_total (a b : LevelSlotSignature) :
    MarkedTowerLevelDescriptorLE a b ∨ MarkedTowerLevelDescriptorLE b a := by
  unfold MarkedTowerLevelDescriptorLE
  omega

theorem marked_tower_level_descriptor_order_trans (a b d : LevelSlotSignature)
    (first : MarkedTowerLevelDescriptorLE a b) (second : MarkedTowerLevelDescriptorLE b d) :
    MarkedTowerLevelDescriptorLE a d := by
  unfold MarkedTowerLevelDescriptorLE at *
  omega

theorem marked_tower_level_descriptor_order_antisymm (a b : LevelSlotSignature)
    (first : MarkedTowerLevelDescriptorLE a b) (second : MarkedTowerLevelDescriptorLE b a) : a = b := by
  have size : a.size = b.size := by unfold MarkedTowerLevelDescriptorLE at *; omega
  have marks : a.markCount = b.markCount := by unfold MarkedTowerLevelDescriptorLE at *; omega
  have children : a.childCount = b.childCount := by unfold MarkedTowerLevelDescriptorLE at *; omega
  have color : markedTowerLevelDescriptorColor a.rootColor = markedTowerLevelDescriptorColor b.rootColor := by
    unfold MarkedTowerLevelDescriptorLE at *; omega
  have flag : bitValue a.absorbed = bitValue b.absorbed := by unfold MarkedTowerLevelDescriptorLE at *; omega
  apply level_slot_signature_ext size marks children
  · cases flags : a.absorbed <;> cases other : b.absorbed <;> simp_all [bitValue]
  · cases colors : a.rootColor <;> cases other : b.rootColor <;> simp_all [markedTowerLevelDescriptorColor]

noncomputable def markedTowerLevelSortedDescriptors {k c : Nat} (word : LevelSlotSignatureWord k c) :
    List (LevelBoundedSlotSignature k) :=
  (List.ofFn word.val).mergeSort (fun a b => decide (MarkedTowerLevelDescriptorLE a.val b.val))

theorem marked_tower_level_sorted_descriptors_ENTIRE_permutation {k c : Nat} (word : LevelSlotSignatureWord k c) :
    (markedTowerLevelSortedDescriptors word).Perm (List.ofFn word.val) := List.mergeSort_perm _ _

theorem marked_tower_level_sorted_descriptors_ENTIRE_order {k c : Nat} (word : LevelSlotSignatureWord k c) :
    (markedTowerLevelSortedDescriptors word).Pairwise (fun a b => MarkedTowerLevelDescriptorLE a.val b.val) := by
  have ordered := List.pairwise_mergeSort
    (le := fun a b : LevelBoundedSlotSignature k => decide (MarkedTowerLevelDescriptorLE a.val b.val))
    (by intro a b d; simp only [decide_eq_true_eq]; exact marked_tower_level_descriptor_order_trans a.val b.val d.val)
    (by intro a b; simp only [Bool.or_eq_true,decide_eq_true_eq]; exact marked_tower_level_descriptor_order_total a.val b.val)
    (List.ofFn word.val)
  simpa only [markedTowerLevelSortedDescriptors,decide_eq_true_eq] using ordered

theorem marked_tower_level_sorted_descriptors_eq_iff {k c : Nat} (first second : LevelSlotSignatureWord k c) :
    markedTowerLevelSortedDescriptors first = markedTowerLevelSortedDescriptors second ↔
      (List.ofFn first.val).Perm (List.ofFn second.val) := by
  constructor
  · intro same
    exact (marked_tower_level_sorted_descriptors_ENTIRE_permutation first).symm.trans
      (same ▸ marked_tower_level_sorted_descriptors_ENTIRE_permutation second)
  · intro perm
    exact List.Perm.eq_of_pairwise
      (fun a b _ _ ab ba => Subtype.ext (marked_tower_level_descriptor_order_antisymm a.val b.val ab ba))
      (marked_tower_level_sorted_descriptors_ENTIRE_order first) (marked_tower_level_sorted_descriptors_ENTIRE_order second)
      ((marked_tower_level_sorted_descriptors_ENTIRE_permutation first).trans
        (perm.trans (marked_tower_level_sorted_descriptors_ENTIRE_permutation second).symm))

theorem marked_tower_level_sorted_descriptors_reindex {k c : Nat} (labels : LabelIso (Fin c) (Fin c))
    (word : LevelSlotSignatureWord k c) :
    markedTowerLevelSortedDescriptors (markedTowerLevelSignatureWordReindex labels word) =
      markedTowerLevelSortedDescriptors word := by
  apply (marked_tower_level_sorted_descriptors_eq_iff _ _).mpr
  have perm := (relabeling_word_permutation (finListing c) labels).map word.val
  simpa only [List.map_map,finListing,List.finRange,List.map_ofFn,Function.comp_def,markedTowerLevelSignatureWordReindex] using perm

theorem marked_tower_level_descriptor_tag_fiber_size {k c : Nat} (word : LevelSlotSignatureWord k c)
    (signature : LevelBoundedSlotSignature k) :
    (tagFiberListing (finListing c) word.val signature).elements.length =
      (List.ofFn word.val).count signature := by
  rw [← native_tag_fiber_semantic_length]
  have counted := List.countP_map (p := fun s => decide (s = signature)) (f := word.val)
    (l := (finListing c).elements)
  have predicates : (fun s : LevelBoundedSlotSignature k => s == signature) = (fun s => decide (s = signature)) := by
    funext s
    exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq,decide_eq_true_eq])
  simpa only [List.count_eq_countP,predicates,List.countP_eq_length_filter,finListing,List.finRange,List.map_ofFn,Function.comp_def] using counted.symm

noncomputable def markedTowerLevelSameSortedLabels {k c : Nat} (first second : LevelSlotSignatureWord k c)
    (same : markedTowerLevelSortedDescriptors first = markedTowerLevelSortedDescriptors second) :
    ColoredLabelIso first.val second.val :=
  equalColorSizeLabels (finListing c) (finListing c) first.val second.val (fun signature => by
    rw [marked_tower_level_descriptor_tag_fiber_size,marked_tower_level_descriptor_tag_fiber_size]
    exact ((marked_tower_level_sorted_descriptors_eq_iff first second).mp same).count_eq signature)

noncomputable def markedTowerLevelSortedWord {k c : Nat} (word : LevelSlotSignatureWord k c) : LevelSlotSignatureWord k c := by
  let xs := markedTowerLevelSortedDescriptors word
  have length : xs.length = c := (marked_tower_level_sorted_descriptors_ENTIRE_permutation word).length_eq.trans List.length_ofFn
  refine ⟨fun i => xs[i.val]'(by rw [length]; exact i.isLt), ?_⟩
  intro i
  have member : xs[i.val]'(by rw [length]; exact i.isLt) ∈ List.ofFn word.val :=
    (marked_tower_level_sorted_descriptors_ENTIRE_permutation word).mem_iff.mp (List.getElem_mem _)
  obtain ⟨j,same⟩ := List.mem_ofFn.mp member
  dsimp only
  rw [← same]
  exact word.property j

theorem marked_tower_level_sorted_word_ENTIRE_list {k c : Nat} (word : LevelSlotSignatureWord k c) :
    List.ofFn (markedTowerLevelSortedWord word).val = markedTowerLevelSortedDescriptors word := by
  apply List.ext_getElem
  · rw [List.length_ofFn]
    exact ((marked_tower_level_sorted_descriptors_ENTIRE_permutation word).length_eq.trans List.length_ofFn).symm
  · intro i first second
    simp only [List.getElem_ofFn,markedTowerLevelSortedWord]

theorem marked_tower_level_sorted_word_ENTIRE_tag {k c : Nat} (word : LevelSlotSignatureWord k c) :
    markedTowerLevelSortedDescriptors (markedTowerLevelSortedWord word) = markedTowerLevelSortedDescriptors word := by
  apply (marked_tower_level_sorted_descriptors_eq_iff _ _).mpr
  rw [marked_tower_level_sorted_word_ENTIRE_list]
  exact marked_tower_level_sorted_descriptors_ENTIRE_permutation word

abbrev MarkedTowerLevelSortedWord (k c : Nat) :=
  {word : LevelSlotSignatureWord k c //
    (List.ofFn word.val).Pairwise (fun a b => MarkedTowerLevelDescriptorLE a.val b.val)}

noncomputable def markedTowerLevelSortedWordsListing (k c : Nat) : FiniteListing (MarkedTowerLevelSortedWord k c) :=
  subtypeListing (levelSlotSignatureWordListing k c) _

noncomputable def markedTowerLevelDescriptorClassSortedLabels (k c : Nat) :
    LabelIso (FiniteTagImage (markedTowerLevelSortedDescriptors (k := k) (c := c))) (MarkedTowerLevelSortedWord k c) where
  forward descriptor :=
    ⟨markedTowerLevelSortedWord (finiteTagImageRepresentative markedTowerLevelSortedDescriptors descriptor), by
      rw [marked_tower_level_sorted_word_ENTIRE_list]
      exact marked_tower_level_sorted_descriptors_ENTIRE_order _⟩
  backward word := finiteTagImageTag markedTowerLevelSortedDescriptors word.val
  left_inverse descriptor := by
    apply Subtype.ext
    exact (marked_tower_level_sorted_word_ENTIRE_tag _).trans (finite_tag_image_representative_tag _ descriptor)
  right_inverse word := by
    apply Subtype.ext
    have equalLists : List.ofFn
        (markedTowerLevelSortedWord (finiteTagImageRepresentative markedTowerLevelSortedDescriptors
          (finiteTagImageTag markedTowerLevelSortedDescriptors word.val))).val = List.ofFn word.val.val := by
      rw [marked_tower_level_sorted_word_ENTIRE_list,
        finite_tag_image_representative_tag markedTowerLevelSortedDescriptors
          (finiteTagImageTag markedTowerLevelSortedDescriptors word.val)]
      change markedTowerLevelSortedDescriptors word.val = List.ofFn word.val.val
      exact List.Perm.eq_of_pairwise
        (fun a b _ _ ab ba => Subtype.ext (marked_tower_level_descriptor_order_antisymm a.val b.val ab ba))
        (marked_tower_level_sorted_descriptors_ENTIRE_order word.val) word.property
        (marked_tower_level_sorted_descriptors_ENTIRE_permutation word.val)
    apply Subtype.ext
    funext i
    have observed := congrArg (fun xs : List (LevelBoundedSlotSignature k) => xs[i.val]?) equalLists
    simpa [i.isLt] using observed

abbrev MarkedTowerLevelDescriptorOrderings {k c : Nat} (word : LevelSlotSignatureWord k c) :=
  {candidate : LevelSlotSignatureWord k c // markedTowerLevelSortedDescriptors candidate = markedTowerLevelSortedDescriptors word}

noncomputable def markedTowerLevelDescriptorOrderingsListing {k c : Nat} (word : LevelSlotSignatureWord k c) :
    FiniteListing (MarkedTowerLevelDescriptorOrderings word) := subtypeListing (levelSlotSignatureWordListing k c) _

noncomputable def markedTowerLevelDescriptorOrderingBase {k c : Nat} (word : LevelSlotSignatureWord k c)
    (candidate : MarkedTowerLevelDescriptorOrderings word) : ColoredLabelIso word.val candidate.val.val :=
  markedTowerLevelSameSortedLabels word candidate.val candidate.property.symm

noncomputable def markedTowerLevelDescriptorNamingListing {k c : Nat} (word : LevelSlotSignatureWord k c)
    (candidate : MarkedTowerLevelDescriptorOrderings word) : FiniteListing (ColoredLabelIso word.val candidate.val.val) :=
  coloredLabelIsoListing (finListing c) word.val candidate.val.val (markedTowerLevelDescriptorOrderingBase word candidate)

/-- Independent index permutations split into a distinct descriptor ordering
    and a labeling within repeated descriptors. Both maps are literal. -/
def markedTowerLevelDescriptorPermutationSplit {k c : Nat} (word : LevelSlotSignatureWord k c) :
    LabelIso (LabelIso (Fin c) (Fin c))
      (Sigma (fun candidate : MarkedTowerLevelDescriptorOrderings word => ColoredLabelIso word.val candidate.val.val)) where
  forward labels := ⟨⟨markedTowerLevelSignatureWordReindex labels.symm word,
      marked_tower_level_sorted_descriptors_reindex labels.symm word⟩,
    ⟨labels,fun i => congrArg word.val (labels.left_inverse i)⟩⟩
  backward data := data.snd.val
  left_inverse _ := rfl
  right_inverse data := by
    apply sigma_subtype_components_ext (fun (candidate : MarkedTowerLevelDescriptorOrderings word) (labels : LabelIso (Fin c) (Fin c)) => ∀ i, candidate.val.val (labels.forward i) = word.val i)
    · apply Subtype.ext
      apply Subtype.ext
      funext i
      exact colored_label_inverse_tag word.val data.fst.val.val data.snd i
    · rfl

/-- Zero multiplicities contribute 0!=1. Thus the complete bounded alphabet
    gives exactly the product over the source Counter's nonzero buckets. -/
noncomputable def markedTowerLevelDescriptorMultiplicityFactor {k c : Nat} (word : LevelSlotSignatureWord k c) : Nat :=
  ((levelBoundedSlotSignatureListing k).elements.map (fun signature =>
    Factorial ((List.ofFn word.val).count signature))).prod

/-- Literal Counter support: one bucket for each descriptor that occurs. -/
noncomputable def markedTowerLevelDescriptorCounterFactor {k c : Nat} (word : LevelSlotSignatureWord k c) : Nat :=
  ((uniqueList (List.ofFn word.val)).map (fun signature =>
    Factorial ((List.ofFn word.val).count signature))).prod

theorem marked_tower_level_descriptor_ENTIRE_Counter_factor {k c : Nat} (word : LevelSlotSignatureWord k c) :
    markedTowerLevelDescriptorMultiplicityFactor word = markedTowerLevelDescriptorCounterFactor word := by
  let rows := List.ofFn word.val
  let weight := fun signature => Factorial (rows.count signature)
  have filtered (alphabet : List (LevelBoundedSlotSignature k)) :
      (alphabet.map weight).prod = ((alphabet.filter (fun a => decide (a ∈ rows))).map weight).prod := by
    induction alphabet with
    | nil => rfl
    | cons a alphabet ih =>
      by_cases member : a ∈ rows
      · simp only [List.map_cons,List.prod_cons,List.filter_cons,member,decide_true,ite_true,ih]
      · have zero : rows.count a = 0 := List.count_eq_zero.mpr member
        have one : weight a = 1 := by rw [show weight a = Factorial (rows.count a) from rfl,zero]; rfl
        simp only [List.map_cons,List.prod_cons,List.filter_cons,member,decide_false,Bool.false_eq_true,ite_false,one,Nat.one_mul,ih]
  let alphabet := levelBoundedSlotSignatureListing k
  have perm : (alphabet.elements.filter (fun a => decide (a ∈ rows))).Perm (uniqueList rows) := by
    apply (List.perm_ext_iff_of_nodup (alphabet.nodup.filter _) (uniqueList_nodup rows)).mpr
    intro a
    simp only [List.mem_filter,decide_eq_true_eq,mem_uniqueList]
    exact ⟨And.right,fun member => ⟨alphabet.complete a,member⟩⟩
  exact (filtered alphabet.elements).trans (permutation_product_nat (perm.map weight))

theorem marked_tower_level_descriptor_ENTIRE_repeat_factor {k c : Nat} (word : LevelSlotSignatureWord k c) :
    (coloredPermutationListing (finListing c) word.val).elements.length =
      markedTowerLevelDescriptorMultiplicityFactor word := by
  have counted := colored_permutation_factorial_product (finListing c) (levelBoundedSlotSignatureListing k) word.val
  simpa only [marked_tower_level_descriptor_tag_fiber_size,markedTowerLevelDescriptorMultiplicityFactor] using counted

theorem marked_tower_level_descriptor_repeat_factor_positive {k c : Nat} (word : LevelSlotSignatureWord k c) :
    0 < markedTowerLevelDescriptorMultiplicityFactor word := by
  rw [← marked_tower_level_descriptor_ENTIRE_repeat_factor word]
  exact finite_listing_positive _ ⟨LabelIso.identity _,fun _ => rfl⟩

theorem marked_tower_level_descriptor_ENTIRE_ordering_naming_count {k c : Nat} (word : LevelSlotSignatureWord k c) :
    (markedTowerLevelDescriptorOrderingsListing word).elements.length * markedTowerLevelDescriptorMultiplicityFactor word = Factorial c := by
  let stock := sigmaListing (markedTowerLevelDescriptorOrderingsListing word) (markedTowerLevelDescriptorNamingListing word)
  let iso := markedTowerLevelDescriptorPermutationSplit word
  have split := bijection_listing_length (labelIsoListing (finListing c)) stock iso.forward iso.backward iso.left_inverse iso.right_inverse
  have counted := cardinality_sigma (markedTowerLevelDescriptorOrderingsListing word)
    (fun candidate => ⟨markedTowerLevelDescriptorNamingListing word candidate⟩) ⟨stock⟩
  have each (candidate : MarkedTowerLevelDescriptorOrderings word) :
      finiteCardinality ⟨markedTowerLevelDescriptorNamingListing word candidate⟩ = markedTowerLevelDescriptorMultiplicityFactor word := by
    rw [cardinality_from_listing]
    have fiber := colored_label_factorial_product (finListing c) (levelBoundedSlotSignatureListing k)
      word.val candidate.val.val (markedTowerLevelDescriptorOrderingBase word candidate)
    simpa only [marked_tower_level_descriptor_tag_fiber_size,markedTowerLevelDescriptorMultiplicityFactor] using fiber
  simp only [each] at counted
  rw [sum_map_constant,cardinality_from_listing] at counted
  have total := label_iso_listing_factorial (finListing c)
  simp only [finListing,List.length_finRange] at total
  exact counted.symm.trans (split.symm.trans total)

theorem marked_tower_level_descriptor_ENTIRE_distinct_orderings {k c : Nat} (word : LevelSlotSignatureWord k c) :
    (markedTowerLevelDescriptorOrderingsListing word).elements.length = Factorial c / markedTowerLevelDescriptorMultiplicityFactor word := by
  rw [← marked_tower_level_descriptor_ENTIRE_ordering_naming_count word,
    Nat.mul_div_cancel _ (marked_tower_level_descriptor_repeat_factor_positive word)]

end SortedLevelDescriptors

section SortedNativeLevelCount
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
variable (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
  {childBudget : Nat} (target : LevelFiniteRefinedKey (listing.elements.length - 1) childBudget)

theorem marked_tower_level_native_descriptor_ENTIRE_sorted_class
    (first second : LevelSlotSignatureWord (listing.elements.length - 1) c)
    (same : markedTowerLevelSortedDescriptors first = markedTowerLevelSortedDescriptors second) :
    markedTowerLevelNativeDescriptorWeight listing colors target first = markedTowerLevelNativeDescriptorWeight listing colors target second := by
  let base := markedTowerLevelSameSortedLabels first second same
  have recovered : markedTowerLevelSignatureWordReindex base.val second = first := by
    apply Subtype.ext
    funext i
    exact base.property i
  have invariant := marked_tower_level_native_descriptor_ENTIRE_permutation listing colors base.val target second
  rw [recovered] at invariant
  exact invariant.symm

noncomputable def markedTowerLevelSortedDescriptorListing (k c : Nat) :=
  finiteTagImageListing (levelSlotSignatureWordListing k c) (markedTowerLevelSortedDescriptors (k := k) (c := c))

noncomputable def markedTowerLevelSortedDescriptorRepresentative {k c : Nat}
    (descriptor : FiniteTagImage (markedTowerLevelSortedDescriptors (k := k) (c := c))) :=
  finiteTagImageRepresentative markedTowerLevelSortedDescriptors descriptor

theorem marked_tower_level_sorted_descriptor_ENTIRE_fiber_count {k c : Nat}
    (descriptor : FiniteTagImage (markedTowerLevelSortedDescriptors (k := k) (c := c))) :
    (tagFiberListing (levelSlotSignatureWordListing k c)
      (finiteTagImageTag markedTowerLevelSortedDescriptors) descriptor).elements.length =
      Factorial c / markedTowerLevelDescriptorMultiplicityFactor (markedTowerLevelSortedDescriptorRepresentative descriptor) := by
  let representative := markedTowerLevelSortedDescriptorRepresentative descriptor
  have repTag : markedTowerLevelSortedDescriptors representative = descriptor.val :=
    finite_tag_image_representative_tag _ descriptor
  let iso : LabelIso (TagFiber (finiteTagImageTag markedTowerLevelSortedDescriptors) descriptor)
      (MarkedTowerLevelDescriptorOrderings representative) := {
    forward := fun value => ⟨value.val,(congrArg Subtype.val value.property).trans repTag.symm⟩
    backward := fun value => ⟨value.val,Subtype.ext (value.property.trans repTag)⟩
    left_inverse := fun _ => rfl
    right_inverse := fun _ => rfl }
  exact (bijection_listing_length _ (markedTowerLevelDescriptorOrderingsListing representative)
    iso.forward iso.backward iso.left_inverse iso.right_inverse).trans
      (marked_tower_level_descriptor_ENTIRE_distinct_orderings representative)

noncomputable def markedTowerLevelSortedNativeNumerator : Nat :=
  ((markedTowerLevelSortedDescriptorListing (listing.elements.length - 1) c).elements.map (fun descriptor =>
    let word := markedTowerLevelSortedDescriptorRepresentative descriptor
    (Factorial c / markedTowerLevelDescriptorMultiplicityFactor word) *
      markedTowerLevelNativeDescriptorWeight listing colors target word)).sum

theorem marked_tower_level_native_ENTIRE_sorted_descriptor_numerator :
    markedTowerLevelSortedNativeNumerator (c := c) listing colors target =
      ((levelSlotSignatureWordListing (listing.elements.length - 1) c).elements.map
        (markedTowerLevelNativeDescriptorWeight listing colors target)).sum := by
  have grouped := finite_tag_image_weighted_sum
    (levelSlotSignatureWordListing (listing.elements.length - 1) c) markedTowerLevelSortedDescriptors
    (markedTowerLevelNativeDescriptorWeight listing colors target)
    (marked_tower_level_native_descriptor_ENTIRE_sorted_class listing colors target)
  simp only [marked_tower_level_sorted_descriptor_ENTIRE_fiber_count] at grouped
  exact grouped.symm

theorem marked_tower_level_native_ENTIRE_sorted_descriptor_original_count :
    markedTowerLevelSortedNativeNumerator (c := c) listing colors target =
      finiteCardinality ⟨levelMarkedGraphConeStratumListing listing h (fun v => marks v ∨ children v) ret c
        (levelMarkedRefinedGraphSelection listing h marks children ret
          (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target))⟩ * Factorial c := by
  rw [marked_tower_level_native_ENTIRE_sorted_descriptor_numerator]
  have original := level_marked_graph_signature_sum_scaled listing h marks children ret c
    (levelMarkedRefinedGraphSelection listing h marks children ret
      (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target)) colors
  have each (word : LevelSlotSignatureWord (listing.elements.length - 1) c) :=
    (marked_tower_level_ENTIRE_native_descriptor_physical_count listing colors target word).trans
      (cardinality_sigma
        (levelSignatureAllocationStratumListing listing colors c (fun i => (word.val i).val))
        (fun allocation => ⟨levelMarkedAllocationDecorationFiberListing listing h marks children ret c
          (levelMarkedRefinedGraphSelection listing h marks children ret
            (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target)) colors allocation.val⟩)
        ⟨levelMarkedSignatureWordDecorationsListing listing h marks children ret c
          (levelMarkedRefinedGraphSelection listing h marks children ret
            (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target)) colors word⟩)
  exact (congrArg List.sum (List.map_congr_left (fun word _ => each word))).trans original.symm

/-- At every size and complete key, the sorted-descriptor numerator has exact
    c! division and counts the ENTIRE original cone stratum. -/
theorem marked_tower_level_native_ENTIRE_sorted_descriptor_divmod :
    markedTowerLevelSortedNativeNumerator (c := c) listing colors target / Factorial c =
      finiteCardinality ⟨levelMarkedGraphConeStratumListing listing h (fun v => marks v ∨ children v) ret c
        (levelMarkedRefinedGraphSelection listing h marks children ret
          (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target))⟩ ∧
    markedTowerLevelSortedNativeNumerator (c := c) listing colors target % Factorial c = 0 := by
  rw [marked_tower_level_native_ENTIRE_sorted_descriptor_original_count listing colors target]
  exact ⟨Nat.mul_div_cancel _ (factorial_positive c),Nat.mul_mod_left _ _⟩

/-- This sum visits literal nondecreasing descriptor words, with the exact
    source permutation factor, before the single aggregate c! division. -/
noncomputable def markedTowerLevelLiteralSortedNumerator : Nat :=
  ((markedTowerLevelSortedWordsListing (listing.elements.length - 1) c).elements.map (fun sorted =>
    (Factorial c / markedTowerLevelDescriptorCounterFactor sorted.val) *
      markedTowerLevelNativeDescriptorWeight listing colors target sorted.val)).sum

theorem marked_tower_level_descriptor_repeat_factor_ENTIRE_sorted_class {k d : Nat}
    (first second : LevelSlotSignatureWord k d)
    (same : markedTowerLevelSortedDescriptors first = markedTowerLevelSortedDescriptors second) :
    markedTowerLevelDescriptorMultiplicityFactor first = markedTowerLevelDescriptorMultiplicityFactor second := by
  unfold markedTowerLevelDescriptorMultiplicityFactor
  exact congrArg List.prod (List.map_congr_left (fun signature _ => congrArg Factorial
    (((marked_tower_level_sorted_descriptors_eq_iff first second).mp same).count_eq signature)))

theorem marked_tower_level_native_ENTIRE_literal_sorted_descriptor_numerator :
    markedTowerLevelLiteralSortedNumerator (c := c) listing colors target = markedTowerLevelSortedNativeNumerator (c := c) listing colors target := by
  symm
  apply weighted_sum_relabel _ _ (markedTowerLevelDescriptorClassSortedLabels (listing.elements.length - 1) c)
  intro descriptor
  simp only [← marked_tower_level_descriptor_ENTIRE_Counter_factor]
  change (Factorial c / markedTowerLevelDescriptorMultiplicityFactor (markedTowerLevelSortedDescriptorRepresentative descriptor)) *
      markedTowerLevelNativeDescriptorWeight listing colors target (markedTowerLevelSortedDescriptorRepresentative descriptor) =
    (Factorial c / markedTowerLevelDescriptorMultiplicityFactor (markedTowerLevelSortedWord (markedTowerLevelSortedDescriptorRepresentative descriptor))) *
      markedTowerLevelNativeDescriptorWeight listing colors target (markedTowerLevelSortedWord (markedTowerLevelSortedDescriptorRepresentative descriptor))
  have same := (marked_tower_level_sorted_word_ENTIRE_tag (markedTowerLevelSortedDescriptorRepresentative descriptor)).symm
  rw [marked_tower_level_descriptor_repeat_factor_ENTIRE_sorted_class _ _ same,
    marked_tower_level_native_descriptor_ENTIRE_sorted_class listing colors target _ _ same]

/-- Literal sorted descriptor words, actual native recursive weights, repeated
    descriptor multiplicities and exact aggregate division count every original
    selected graph in this cone stratum, at every size and complete key. -/
theorem marked_tower_level_native_ENTIRE_literal_sorted_descriptor_graph_divmod :
    markedTowerLevelLiteralSortedNumerator (c := c) listing colors target / Factorial c =
      finiteCardinality ⟨levelMarkedGraphConeStratumListing listing h (fun v => marks v ∨ children v) ret c
        (levelMarkedRefinedGraphSelection listing h marks children ret
          (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target))⟩ ∧
    markedTowerLevelLiteralSortedNumerator (c := c) listing colors target % Factorial c = 0 := by
  rw [marked_tower_level_native_ENTIRE_literal_sorted_descriptor_numerator]
  exact marked_tower_level_native_ENTIRE_sorted_descriptor_divmod listing colors target

noncomputable def markedTowerLevelLiteralSortedCompleteCoefficient : Nat :=
  ((finListing (listing.elements.length - 1 + 1)).elements.map (fun c =>
    markedTowerLevelLiteralSortedNumerator (c := c.val) listing colors target / Factorial c.val)).sum

/-- ALL cone strata and literal sorted descriptor words give the complete
    original level coefficient, preserving the full graph selector. -/
theorem marked_tower_level_native_ENTIRE_literal_sorted_complete_graph_count :
    markedTowerLevelLiteralSortedCompleteCoefficient listing colors target =
      finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) ret)
        (levelMarkedRefinedGraphSelection listing h marks children ret
          (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target))⟩ := by
  rw [level_marked_graph_complete_cone_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c _
  exact (marked_tower_level_native_ENTIRE_literal_sorted_descriptor_graph_divmod (c := c.val) listing colors target).1

end SortedNativeLevelCount



/-- The literal sorted-word recurrence has the protected genuine native value
    at every full parent key; its child queries are the actual native smaller
    coefficients, rather than abstract symmetric weights. -/
theorem marked_tower_level_native_ENTIRE_literal_sorted_complete_coefficient
    {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (target : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children)) :
    markedTowerLevelLiteralSortedCompleteCoefficient listing colors target =
      levelRefinedNativeCoefficient (listing.elements.length - 1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome target :=
  (marked_tower_level_native_ENTIRE_literal_sorted_complete_graph_count listing colors target).trans
    (level_marked_input_native_coefficient_count listing colors target)

/-! Literal nested descriptor DFS and the entire original level graph census. -/

/-- The source's three binomials and actual entry-color population. -/
def markedTowerLevelLiteralLabelFactor (mu chi phi : Nat) (signature : LevelSlotSignature) : Nat :=
  Binomial mu signature.markCount * Binomial chi signature.childCount *
    Binomial phi (levelSlotSignatureFiller signature) *
      levelSlotRootChoiceCount signature.rootColor signature.markCount signature.childCount
        (levelSlotSignatureFiller signature)

def markedTowerLevelRemainingReturn (present absorbed : Bool) : Bool := present && !absorbed

theorem marked_tower_level_remaining_return_ENTIRE_bit (present absorbed : Bool)
    (bounded : bitValue absorbed ≤ bitValue present) :
    bitValue (markedTowerLevelRemainingReturn present absorbed) = bitValue present - bitValue absorbed := by
  cases present <;> cases absorbed <;> simp_all [markedTowerLevelRemainingReturn,bitValue]

theorem marked_tower_level_literal_label_factor_ENTIRE_master
    (mu chi phi : Nat) (present : Bool) (signature : LevelSlotSignature)
    (valid : signature.markCount + signature.childCount + bitValue signature.absorbed ≤ signature.size)
    (returns : bitValue signature.absorbed ≤ bitValue present) :
    levelSlotMasterLabelFactor mu chi phi signature.size signature.markCount signature.childCount
      signature.absorbed present signature.rootColor = markedTowerLevelLiteralLabelFactor mu chi phi signature := by
  have returnGuard : (!signature.absorbed || present) = true := by
    cases a : signature.absorbed <;> cases present <;> simp_all [bitValue]
  rw [levelSlotMasterLabelFactor,ite_eq_left valid,levelSlotLabelFactor,ite_eq_left returnGuard]
  rfl

theorem marked_tower_level_master_label_nonzero_ENTIRE_pools
    (mu chi phi : Nat) (present : Bool) (signature : LevelSlotSignature)
    (nonzero : levelSlotMasterLabelFactor mu chi phi signature.size signature.markCount signature.childCount
      signature.absorbed present signature.rootColor ≠ 0) :
    signature.markCount + signature.childCount + bitValue signature.absorbed ≤ signature.size ∧
    bitValue signature.absorbed ≤ bitValue present ∧
    signature.markCount ≤ mu ∧ signature.childCount ≤ chi ∧ levelSlotSignatureFiller signature ≤ phi := by
  have valid : signature.markCount + signature.childCount + bitValue signature.absorbed ≤ signature.size := by
    by_cases valid : signature.markCount + signature.childCount + bitValue signature.absorbed ≤ signature.size
    · exact valid
    · exact False.elim (nonzero (by rw [levelSlotMasterLabelFactor,ite_eq_right valid]))
  have returnGuard : (!signature.absorbed || present) = true := by
    by_cases returnGuard : (!signature.absorbed || present) = true
    · exact returnGuard
    · exact False.elim (nonzero (by rw [levelSlotMasterLabelFactor,ite_eq_left valid,levelSlotLabelFactor,ite_eq_right returnGuard]))
  have returns : bitValue signature.absorbed ≤ bitValue present := by
    cases a : signature.absorbed <;> cases present <;> simp_all [bitValue]
  have factor := (marked_tower_level_literal_label_factor_ENTIRE_master mu chi phi present signature valid returns) ▸ nonzero
  have m : signature.markCount ≤ mu := by
    by_cases bounded : signature.markCount ≤ mu
    · exact bounded
    · have zero := binomial_above mu signature.markCount (by omega)
      exact False.elim (factor (by simp only [markedTowerLevelLiteralLabelFactor,zero,Nat.zero_mul]))
  have c : signature.childCount ≤ chi := by
    by_cases bounded : signature.childCount ≤ chi
    · exact bounded
    · have zero := binomial_above chi signature.childCount (by omega)
      exact False.elim (factor (by simp only [markedTowerLevelLiteralLabelFactor,zero,Nat.mul_zero,Nat.zero_mul]))
  have f : levelSlotSignatureFiller signature ≤ phi := by
    by_cases bounded : levelSlotSignatureFiller signature ≤ phi
    · exact bounded
    · have zero := binomial_above phi (levelSlotSignatureFiller signature) (by omega)
      exact False.elim (factor (by simp only [markedTowerLevelLiteralLabelFactor,zero,Nat.mul_zero,Nat.zero_mul]))
  exact ⟨valid,returns,m,c,f⟩

theorem marked_tower_level_signature_guard_ENTIRE_cons
    (mu chi : Nat) (present : Bool) (signature : LevelSlotSignature) (rest : List LevelSlotSignature) :
    levelSlotSignatureBudgetGuard mu chi present (signature::rest) = true ↔
      signature.markCount ≤ mu ∧ signature.childCount ≤ chi ∧
      bitValue signature.absorbed ≤ bitValue present ∧
      levelSlotSignatureBudgetGuard (mu-signature.markCount) (chi-signature.childCount)
        (markedTowerLevelRemainingReturn present signature.absorbed) rest = true := by
  simp only [levelSlotSignatureBudgetGuard,level_ordered_slot_budget_guard_iff,List.map_cons,List.sum_cons]
  cases present <;> cases a : signature.absorbed <;>
    simp_all [markedTowerLevelRemainingReturn,bitValue] <;> omega

theorem marked_tower_level_sequential_factor_ENTIRE_no_return
    (mu chi phi : Nat) (first second : Bool) (rows : List LevelSlotSignature)
    (absent : ∀ signature ∈ rows,signature.absorbed = false) :
    levelSequentialSlotLabelFactor mu chi phi first rows = levelSequentialSlotLabelFactor mu chi phi second rows := by
  induction rows generalizing mu chi phi with
  | nil => rfl
  | cons signature rest ih =>
    have head := absent signature List.mem_cons_self
    simp only [levelSequentialSlotLabelFactor]
    have master : levelSlotMasterLabelFactor mu chi phi signature.size signature.markCount signature.childCount
        signature.absorbed first signature.rootColor =
      levelSlotMasterLabelFactor mu chi phi signature.size signature.markCount signature.childCount
        signature.absorbed second signature.rootColor := by
      simp only [levelSlotMasterLabelFactor,head,levelSlotLabelFactor,Bool.not_false,Bool.true_or,ite_true]
    rw [master,ih _ _ _ (fun a member => absent a (List.mem_cons_of_mem signature member))]

/-- Source consumption of the return flag agrees with the protected fixed-word
    label product whenever the original global return budget is respected. -/
theorem marked_tower_level_sequential_factor_ENTIRE_return_consumption
    (mu chi phi : Nat) (present : Bool) (signature : LevelSlotSignature) (rest : List LevelSlotSignature)
    (guard : levelSlotSignatureBudgetGuard mu chi present (signature::rest) = true) :
    levelSequentialSlotLabelFactor (mu-signature.markCount) (chi-signature.childCount)
      (phi-levelSlotSignatureFiller signature) present rest =
    levelSequentialSlotLabelFactor (mu-signature.markCount) (chi-signature.childCount)
      (phi-levelSlotSignatureFiller signature) (markedTowerLevelRemainingReturn present signature.absorbed) rest := by
  by_cases absorbed : signature.absorbed = true
  · have budget := (level_ordered_slot_budget_guard_iff mu chi present
      ((signature::rest).map LevelSlotSignature.markCount) ((signature::rest).map LevelSlotSignature.childCount)
      ((signature::rest).map LevelSlotSignature.absorbed)).mp guard
    have zero : ((rest.map LevelSlotSignature.absorbed).map bitValue).sum = 0 := by
      simp only [List.map_cons,List.sum_cons,absorbed,bitValue] at budget
      cases present <;> simp_all <;> omega
    apply marked_tower_level_sequential_factor_ENTIRE_no_return
    intro row member
    have included : bitValue row.absorbed ∈ (rest.map LevelSlotSignature.absorbed).map bitValue :=
      List.mem_map.mpr ⟨row.absorbed,List.mem_map.mpr ⟨row,member,rfl⟩,rfl⟩
    have bounded : ∀ (numbers : List Nat) (a : Nat),a ∈ numbers → a ≤ numbers.sum := by
      intro numbers
      induction numbers with
      | nil => intro a member; cases member
      | cons n numbers ih =>
        intro a member
        rcases List.mem_cons.mp member with same | member
        · subst a; simp only [List.sum_cons]; omega
        · have smaller := ih a member
          simp only [List.sum_cons]; omega
    have bound := bounded _ _ included
    rw [zero] at bound
    cases h : row.absorbed <;> simp_all [bitValue]
  · have absent : signature.absorbed = false := by cases h : signature.absorbed <;> simp_all
    simp only [markedTowerLevelRemainingReturn,absent,Bool.not_false,Bool.and_true]


def MarkedTowerLevelOrderedFrom {k : Nat} : Option (LevelBoundedSlotSignature k) → List (LevelBoundedSlotSignature k) → Prop
  | _, [] => True
  | previous, signature::rest =>
      (match previous with | none => True | some old => MarkedTowerLevelDescriptorLE old.val signature.val) ∧
      MarkedTowerLevelOrderedFrom (some signature) rest

def MarkedTowerLevelSourceStep {k : Nat} (size mu chi phi : Nat) (present : Bool)
    (previous : Option (LevelBoundedSlotSignature k)) (signature : LevelBoundedSlotSignature k) : Prop :=
  0 < signature.val.size ∧ signature.val.size ≤ size ∧
  signature.val.markCount + signature.val.childCount + bitValue signature.val.absorbed ≤ signature.val.size ∧
  signature.val.markCount ≤ mu ∧ signature.val.childCount ≤ chi ∧
  bitValue signature.val.absorbed ≤ bitValue present ∧ levelSlotSignatureFiller signature.val ≤ phi ∧
  (match previous with | none => True | some old => MarkedTowerLevelDescriptorLE old.val signature.val) ∧
  markedTowerLevelLiteralLabelFactor mu chi phi signature.val ≠ 0

noncomputable def markedTowerLevelSourceStepListing (k size mu chi phi : Nat) (present : Bool)
    (previous : Option (LevelBoundedSlotSignature k)) : FiniteListing
      {signature : LevelBoundedSlotSignature k // MarkedTowerLevelSourceStep size mu chi phi present previous signature} :=
  subtypeListing (levelBoundedSlotSignatureExecutableListing k) _

/-- Finite-coordinate descriptor DFS, with actual remaining populations,
    previous descriptor, terminal coverage and zero-label-factor pruning. The
    literal nested-range traversal is connected below. Child dictionaries and
    assembly execution remain separate joins. -/
noncomputable def markedTowerLevelDescriptorDFS (k : Nat) :
    Nat → Nat → Nat → Nat → Nat → Bool → Option (LevelBoundedSlotSignature k) → List (List (LevelBoundedSlotSignature k))
  | 0,size,mu,chi,phi,present,_ => if mu = 0 ∧ chi = 0 ∧ size-bitValue present = phi then [[]] else []
  | left+1,size,mu,chi,phi,present,previous =>
      ((markedTowerLevelSourceStepListing k size mu chi phi present previous).elements).flatMap (fun signature =>
        (markedTowerLevelDescriptorDFS k left (size-signature.val.val.size)
          (mu-signature.val.val.markCount) (chi-signature.val.val.childCount)
          (phi-levelSlotSignatureFiller signature.val.val)
          (markedTowerLevelRemainingReturn present signature.val.val.absorbed) (some signature.val)).map
            (fun rest => signature.val::rest))

def MarkedTowerLevelSourceAccepted {k : Nat} (mu chi phi : Nat) (present : Bool)
    (previous : Option (LevelBoundedSlotSignature k)) (rows : List (LevelBoundedSlotSignature k)) : Prop :=
  (∀ signature ∈ rows,0 < signature.val.size ∧
    signature.val.markCount + signature.val.childCount + bitValue signature.val.absorbed ≤ signature.val.size) ∧
  MarkedTowerLevelOrderedFrom previous rows ∧
  levelSlotSignatureBudgetGuard mu chi present (rows.map Subtype.val) = true ∧
  levelSequentialSlotLabelFactor mu chi phi present (rows.map Subtype.val) ≠ 0

theorem marked_tower_level_source_step_ENTIRE_remaining_populations {k : Nat}
    (size mu chi phi : Nat) (present : Bool) (previous : Option (LevelBoundedSlotSignature k))
    (signature : LevelBoundedSlotSignature k)
    (populations : size = mu+chi+phi+bitValue present)
    (step : MarkedTowerLevelSourceStep size mu chi phi present previous signature) :
    size-signature.val.size = (mu-signature.val.markCount)+(chi-signature.val.childCount)+
      (phi-levelSlotSignatureFiller signature.val)+bitValue (markedTowerLevelRemainingReturn present signature.val.absorbed) := by
  have returns := step.2.2.2.2.2.1
  have bits := marked_tower_level_remaining_return_ENTIRE_bit present signature.val.absorbed returns
  have valid := step.2.2.1
  have marked := step.2.2.2.1
  have child := step.2.2.2.2.1
  have filler := step.2.2.2.2.2.2.1
  have slotSum : signature.val.size = signature.val.markCount + signature.val.childCount +
      bitValue signature.val.absorbed + levelSlotSignatureFiller signature.val := by
    unfold levelSlotSignatureFiller
    omega
  rw [bits]
  omega

theorem marked_tower_level_source_accepted_ENTIRE_cons {k : Nat}
    (size mu chi phi : Nat) (present : Bool) (previous : Option (LevelBoundedSlotSignature k))
    (signature : LevelBoundedSlotSignature k) (rest : List (LevelBoundedSlotSignature k))
    (populations : size = mu+chi+phi+bitValue present) :
    MarkedTowerLevelSourceAccepted mu chi phi present previous (signature::rest) ↔
      MarkedTowerLevelSourceStep size mu chi phi present previous signature ∧
      MarkedTowerLevelSourceAccepted (mu-signature.val.markCount) (chi-signature.val.childCount)
        (phi-levelSlotSignatureFiller signature.val)
        (markedTowerLevelRemainingReturn present signature.val.absorbed) (some signature) rest := by
  constructor
  · rintro ⟨supported,ordered,guard,nonzero⟩
    have head := supported signature List.mem_cons_self
    have budget := (marked_tower_level_signature_guard_ENTIRE_cons mu chi present signature.val (rest.map Subtype.val)).mp guard
    change levelSlotMasterLabelFactor mu chi phi signature.val.size signature.val.markCount signature.val.childCount
      signature.val.absorbed present signature.val.rootColor *
      levelSequentialSlotLabelFactor (mu-signature.val.markCount) (chi-signature.val.childCount)
        (phi-levelSlotSignatureFiller signature.val) present (rest.map Subtype.val) ≠ 0 at nonzero
    have master : levelSlotMasterLabelFactor mu chi phi signature.val.size signature.val.markCount signature.val.childCount
        signature.val.absorbed present signature.val.rootColor ≠ 0 := fun zero => nonzero (by rw [zero,Nat.zero_mul])
    have tail : levelSequentialSlotLabelFactor (mu-signature.val.markCount) (chi-signature.val.childCount)
        (phi-levelSlotSignatureFiller signature.val) present (rest.map Subtype.val) ≠ 0 := fun zero => nonzero (by rw [zero,Nat.mul_zero])
    have pools := marked_tower_level_master_label_nonzero_ENTIRE_pools mu chi phi present signature.val master
    have fits : signature.val.size ≤ size := by
      have valid := pools.1
      have marked := pools.2.2.1
      have child := pools.2.2.2.1
      have filler := pools.2.2.2.2
      have returns := pools.2.1
      unfold levelSlotSignatureFiller at filler
      omega
    have literal := (marked_tower_level_literal_label_factor_ENTIRE_master mu chi phi present signature.val head.2 budget.2.2.1) ▸ master
    refine ⟨⟨head.1,fits,head.2,budget.1,budget.2.1,budget.2.2.1,pools.2.2.2.2,ordered.1,literal⟩,
      (fun row member => supported row (List.mem_cons_of_mem signature member)),ordered.2,budget.2.2.2,?_⟩
    rw [← marked_tower_level_sequential_factor_ENTIRE_return_consumption mu chi phi present signature.val (rest.map Subtype.val) guard]
    exact tail
  · rintro ⟨step,supported,ordered,guard,nonzero⟩
    have wholeGuard := (marked_tower_level_signature_guard_ENTIRE_cons mu chi present signature.val (rest.map Subtype.val)).mpr
      ⟨step.2.2.2.1,step.2.2.2.2.1,step.2.2.2.2.2.1,guard⟩
    refine ⟨?_,⟨step.2.2.2.2.2.2.2.1,ordered⟩,wholeGuard,?_⟩
    · intro row member
      rcases List.mem_cons.mp member with same | member
      · subst row; exact ⟨step.1,step.2.2.1⟩
      · exact supported row member
    · change levelSlotMasterLabelFactor mu chi phi signature.val.size signature.val.markCount signature.val.childCount
        signature.val.absorbed present signature.val.rootColor *
        levelSequentialSlotLabelFactor (mu-signature.val.markCount) (chi-signature.val.childCount)
          (phi-levelSlotSignatureFiller signature.val) present (rest.map Subtype.val) ≠ 0
      rw [marked_tower_level_literal_label_factor_ENTIRE_master mu chi phi present signature.val step.2.2.1 step.2.2.2.2.2.1,
        marked_tower_level_sequential_factor_ENTIRE_return_consumption mu chi phi present signature.val (rest.map Subtype.val) wholeGuard]
      exact Nat.mul_ne_zero step.2.2.2.2.2.2.2.2 nonzero

/-- At EVERY prefix and remaining population, the actual descriptor DFS visits
    precisely the accepted nonzero complete words. -/
theorem marked_tower_level_descriptor_DFS_ENTIRE_membership {k : Nat}
    (left size mu chi phi : Nat) (present : Bool) (previous : Option (LevelBoundedSlotSignature k))
    (rows : List (LevelBoundedSlotSignature k)) (populations : size = mu+chi+phi+bitValue present) :
    rows ∈ markedTowerLevelDescriptorDFS k left size mu chi phi present previous ↔
      rows.length = left ∧ MarkedTowerLevelSourceAccepted mu chi phi present previous rows := by
  induction left generalizing size mu chi phi present previous rows with
  | zero =>
    cases rows with
    | nil => simp [markedTowerLevelDescriptorDFS,MarkedTowerLevelSourceAccepted,MarkedTowerLevelOrderedFrom,
        levelSlotSignatureBudgetGuard,levelOrderedSlotBudgetGuard,levelSequentialSlotLabelFactor,populations]
             <;> omega
    | cons row rest => simp [markedTowerLevelDescriptorDFS,MarkedTowerLevelSourceAccepted]
  | succ left ih =>
    constructor
    · intro member
      obtain ⟨signature,_,rowMember⟩ := List.mem_flatMap.mp member
      obtain ⟨rest,tailMember,same⟩ := List.mem_map.mp rowMember
      subst rows
      have next := marked_tower_level_source_step_ENTIRE_remaining_populations size mu chi phi present previous signature.val populations signature.property
      have tail := (ih _ _ _ _ _ _ rest next).mp tailMember
      refine ⟨by simpa only [List.length_cons] using congrArg Nat.succ tail.1,?_⟩
      exact (marked_tower_level_source_accepted_ENTIRE_cons size mu chi phi present previous signature.val rest populations).mpr ⟨signature.property,tail.2⟩
    · rintro ⟨length,accepted⟩
      cases rows with
      | nil => simp only [List.length_nil] at length; omega
      | cons signature rest =>
        have peeled := (marked_tower_level_source_accepted_ENTIRE_cons size mu chi phi present previous signature rest populations).mp accepted
        let head : {row : LevelBoundedSlotSignature k // MarkedTowerLevelSourceStep size mu chi phi present previous row} := ⟨signature,peeled.1⟩
        apply List.mem_flatMap.mpr
        refine ⟨head,(markedTowerLevelSourceStepListing k size mu chi phi present previous).complete head,List.mem_map.mpr ⟨rest,?_,rfl⟩⟩
        apply (ih _ _ _ _ _ _ rest (marked_tower_level_source_step_ENTIRE_remaining_populations size mu chi phi present previous signature populations peeled.1)).mpr
        exact ⟨by simp only [List.length_cons] at length; omega,peeled.2⟩

theorem marked_tower_level_descriptor_DFS_ENTIRE_nodup (k left size mu chi phi : Nat) (present : Bool)
    (previous : Option (LevelBoundedSlotSignature k)) :
    (markedTowerLevelDescriptorDFS k left size mu chi phi present previous).Nodup := by
  induction left generalizing size mu chi phi present previous with
  | zero => unfold markedTowerLevelDescriptorDFS; split <;> simp
  | succ left ih =>
    unfold markedTowerLevelDescriptorDFS
    apply flatMap_nodup_on (markedTowerLevelSourceStepListing k size mu chi phi present previous).nodup
    · intro signature
      exact nodup_map_on (ih _ _ _ _ _ _) (fun _ _ _ _ same => (List.cons.inj same).2)
    · intro first _ second _ different a memberA b memberB same
      obtain ⟨tailA,_,rfl⟩ := List.mem_map.mp memberA
      obtain ⟨tailB,_,rfl⟩ := List.mem_map.mp memberB
      exact different (Subtype.ext (List.cons.inj same).1)



theorem marked_tower_level_ordered_from_ENTIRE_pairwise {k : Nat}
    (previous : Option (LevelBoundedSlotSignature k)) (rows : List (LevelBoundedSlotSignature k)) :
    MarkedTowerLevelOrderedFrom previous rows ↔
      rows.Pairwise (fun a b => MarkedTowerLevelDescriptorLE a.val b.val) ∧
      (match previous with | none => True | some old => ∀ row ∈ rows,MarkedTowerLevelDescriptorLE old.val row.val) := by
  induction rows generalizing previous with
  | nil => cases previous <;> simp [MarkedTowerLevelOrderedFrom]
  | cons head rest ih =>
    change ((match previous with | none => True | some old => MarkedTowerLevelDescriptorLE old.val head.val) ∧
      MarkedTowerLevelOrderedFrom (some head) rest) ↔ _
    rw [ih, List.pairwise_cons]
    cases previous with
    | none => simp only [true_and, and_comm]
    | some old =>
      simp only [List.forall_mem_cons]
      constructor
      · rintro ⟨first,tail,following⟩
        exact ⟨⟨following,tail⟩,first,fun row member =>
          marked_tower_level_descriptor_order_trans old.val head.val row.val first (following row member)⟩
      · rintro ⟨⟨following,tail⟩,first,_⟩
        exact ⟨first,tail,following⟩

def markedTowerLevelRowsWord {k c : Nat} (rows : List (LevelBoundedSlotSignature k))
    (length : rows.length = c)
    (supported : ∀ row ∈ rows,0 < row.val.size ∧
      row.val.markCount + row.val.childCount + bitValue row.val.absorbed ≤ row.val.size) : LevelSlotSignatureWord k c :=
  ⟨fun i => rows[i.val]'(by rw [length]; exact i.isLt),fun i => supported _ (List.getElem_mem _)⟩

theorem marked_tower_level_rows_word_ENTIRE_list {k c : Nat}
    (rows : List (LevelBoundedSlotSignature k)) (length : rows.length = c)
    (supported : ∀ row ∈ rows,0 < row.val.size ∧
      row.val.markCount + row.val.childCount + bitValue row.val.absorbed ≤ row.val.size) :
    List.ofFn (markedTowerLevelRowsWord rows length supported).val = rows := by
  apply List.ext_getElem
  · rw [List.length_ofFn,length]
  · intro i first second
    simp only [List.getElem_ofFn,markedTowerLevelRowsWord]

theorem marked_tower_level_word_ENTIRE_raw_list {k c : Nat} (word : LevelSlotSignatureWord k c) :
    levelSlotSignatureWordList word = (List.ofFn word.val).map Subtype.val := by
  rw [List.map_ofFn]
  rfl

abbrev MarkedTowerLevelNonzeroSortedWord (k c mu chi phi : Nat) (present : Bool) :=
  {word : MarkedTowerLevelSortedWord k c //
    levelCompleteSlotLabelFactor mu chi phi present (levelSlotSignatureWordList word.val) ≠ 0}

noncomputable def markedTowerLevelDFSVisitedWord {k : Nat} (c size mu chi phi : Nat) (present : Bool)
    (populations : size = mu+chi+phi+bitValue present)
    (rows : {rows : List (LevelBoundedSlotSignature k) // rows ∈ markedTowerLevelDescriptorDFS k c size mu chi phi present none}) :
    MarkedTowerLevelNonzeroSortedWord k c mu chi phi present := by
  have accepted := (marked_tower_level_descriptor_DFS_ENTIRE_membership c size mu chi phi present none rows.val populations).mp rows.property
  let word := markedTowerLevelRowsWord rows.val accepted.1 accepted.2.1
  have actual : List.ofFn word.val = rows.val := marked_tower_level_rows_word_ENTIRE_list _ _ _
  refine ⟨⟨word,?_⟩,?_⟩
  · rw [actual]
    exact ((marked_tower_level_ordered_from_ENTIRE_pairwise none rows.val).mp accepted.2.2.1).1
  · change levelCompleteSlotLabelFactor mu chi phi present (levelSlotSignatureWordList word) ≠ 0
    rw [marked_tower_level_word_ENTIRE_raw_list,actual,levelCompleteSlotLabelFactor,ite_eq_left accepted.2.2.2.1]
    exact accepted.2.2.2.2

theorem marked_tower_level_DFS_visited_word_ENTIRE_list {k : Nat}
    (c size mu chi phi : Nat) (present : Bool) (populations : size = mu+chi+phi+bitValue present)
    (rows : {rows : List (LevelBoundedSlotSignature k) // rows ∈ markedTowerLevelDescriptorDFS k c size mu chi phi present none}) :
    List.ofFn (markedTowerLevelDFSVisitedWord c size mu chi phi present populations rows).val.val.val = rows.val := by
  have accepted := (marked_tower_level_descriptor_DFS_ENTIRE_membership c size mu chi phi present none rows.val populations).mp rows.property
  exact marked_tower_level_rows_word_ENTIRE_list rows.val accepted.1 accepted.2.1

theorem marked_tower_level_nonzero_sorted_word_ENTIRE_DFS_member {k : Nat}
    (c size mu chi phi : Nat) (present : Bool) (populations : size = mu+chi+phi+bitValue present)
    (word : MarkedTowerLevelNonzeroSortedWord k c mu chi phi present) :
    List.ofFn word.val.val.val ∈ markedTowerLevelDescriptorDFS k c size mu chi phi present none := by
  apply (marked_tower_level_descriptor_DFS_ENTIRE_membership c size mu chi phi present none _ populations).mpr
  refine ⟨List.length_ofFn,?_,?_,?_,?_⟩
  · intro row member
    obtain ⟨i,same⟩ := List.mem_ofFn.mp member
    rw [← same]
    exact word.val.val.property i
  · exact (marked_tower_level_ordered_from_ENTIRE_pairwise none _).mpr ⟨word.val.property,True.intro⟩
  · have nonzero := word.property
    rw [marked_tower_level_word_ENTIRE_raw_list,levelCompleteSlotLabelFactor] at nonzero
    split at nonzero
    · assumption
    · exact False.elim (nonzero rfl)
  · have nonzero := word.property
    rw [marked_tower_level_word_ENTIRE_raw_list,levelCompleteSlotLabelFactor] at nonzero
    split at nonzero
    · exact nonzero
    · exact False.elim (nonzero rfl)

/-- This listing's elements are obtained from the DFS itself. Both directions
    retain every literal descriptor, rather than replacing traversal by a census. -/
noncomputable def markedTowerLevelDFSSortedWordsListing (k c size mu chi phi : Nat) (present : Bool)
    (populations : size = mu+chi+phi+bitValue present) :
    FiniteListing (MarkedTowerLevelNonzeroSortedWord k c mu chi phi present) where
  elements := (markedTowerLevelDescriptorDFS k c size mu chi phi present none).attach.map
    (markedTowerLevelDFSVisitedWord c size mu chi phi present populations)
  nodup := by
    have attached : (markedTowerLevelDescriptorDFS k c size mu chi phi present none).attach.Nodup := by
      apply List.Pairwise.of_map (S := fun a b => a ≠ b) Subtype.val
        (fun _ _ different same => different (congrArg Subtype.val same))
      change ((markedTowerLevelDescriptorDFS k c size mu chi phi present none).attach.map (fun x => id x.val)).Nodup
      rw [List.attach_map_val,List.map_id]
      exact marked_tower_level_descriptor_DFS_ENTIRE_nodup _ _ _ _ _ _ _ _
    apply nodup_map_on attached
    intro a _ b _ same
    apply Subtype.ext
    have lists := congrArg (fun word : MarkedTowerLevelNonzeroSortedWord k c mu chi phi present => List.ofFn word.val.val.val) same
    simpa only [marked_tower_level_DFS_visited_word_ENTIRE_list] using lists
  complete word := by
    let rows : {rows : List (LevelBoundedSlotSignature k) // rows ∈ markedTowerLevelDescriptorDFS k c size mu chi phi present none} :=
      ⟨List.ofFn word.val.val.val,marked_tower_level_nonzero_sorted_word_ENTIRE_DFS_member c size mu chi phi present populations word⟩
    refine List.mem_map.mpr ⟨rows,List.mem_attach _ rows,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext i
    have lists : List.ofFn (markedTowerLevelDFSVisitedWord c size mu chi phi present populations rows).val.val.val =
        List.ofFn word.val.val.val :=
      marked_tower_level_DFS_visited_word_ENTIRE_list c size mu chi phi present populations rows
    have same := congrArg (fun xs => xs[i.val]?) lists
    simpa only [List.getElem?_ofFn,dite_eq_left i.isLt,Option.some.injEq] using same

def markedTowerLevelSourceWordLabelProduct {k : Nat} :
    Nat → Nat → Nat → Bool → List (LevelBoundedSlotSignature k) → Nat
  | _,_,_,_,[] => 1
  | mu,chi,phi,present,signature::rest => markedTowerLevelLiteralLabelFactor mu chi phi signature.val *
      markedTowerLevelSourceWordLabelProduct (mu-signature.val.markCount) (chi-signature.val.childCount)
        (phi-levelSlotSignatureFiller signature.val) (markedTowerLevelRemainingReturn present signature.val.absorbed) rest

theorem marked_tower_level_source_word_label_product_ENTIRE_sequential {k : Nat}
    (mu chi phi : Nat) (present : Bool) (rows : List (LevelBoundedSlotSignature k))
    (supported : ∀ row ∈ rows,row.val.markCount + row.val.childCount + bitValue row.val.absorbed ≤ row.val.size)
    (guard : levelSlotSignatureBudgetGuard mu chi present (rows.map Subtype.val) = true) :
    markedTowerLevelSourceWordLabelProduct mu chi phi present rows =
      levelSequentialSlotLabelFactor mu chi phi present (rows.map Subtype.val) := by
  induction rows generalizing mu chi phi present with
  | nil => rfl
  | cons signature rest ih =>
    have budget := (marked_tower_level_signature_guard_ENTIRE_cons mu chi present signature.val (rest.map Subtype.val)).mp guard
    change markedTowerLevelLiteralLabelFactor mu chi phi signature.val * _ =
      levelSlotMasterLabelFactor mu chi phi signature.val.size signature.val.markCount signature.val.childCount
        signature.val.absorbed present signature.val.rootColor * _
    rw [marked_tower_level_literal_label_factor_ENTIRE_master mu chi phi present signature.val
      (supported signature List.mem_cons_self) budget.2.2.1,
      ih _ _ _ _ (fun row member => supported row (List.mem_cons_of_mem signature member)) budget.2.2.2,
      marked_tower_level_sequential_factor_ENTIRE_return_consumption mu chi phi present signature.val (rest.map Subtype.val) guard]



section DescriptorDFSOriginalCount
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
include colors

theorem marked_tower_level_DFS_ENTIRE_initial_populations :
    listing.elements.length - 1 = selectionSize listing.elements marks + selectionSize listing.elements children +
      selectionSize listing.elements (LevelOrdinaryFiller h marks children ret) + bitValue ret.isSome := by
  have budget := level_marked_input_label_budget listing colors
  omega

noncomputable def markedTowerLevelOriginalDFSSortedListing (c : Nat) :
    FiniteListing (MarkedTowerLevelNonzeroSortedWord (listing.elements.length - 1) c
      (selectionSize listing.elements marks) (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome) :=
  markedTowerLevelDFSSortedWordsListing (listing.elements.length - 1) c (listing.elements.length - 1)
    (selectionSize listing.elements marks) (selectionSize listing.elements children)
    (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome
    (marked_tower_level_DFS_ENTIRE_initial_populations listing colors)

variable (target : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children))

/-- The descriptor traversal's actual visited words, with the source Counter
    factor and genuine smaller native child coefficients. -/
noncomputable def markedTowerLevelDFSNumerator (c : Nat) : Nat :=
  ((markedTowerLevelOriginalDFSSortedListing listing colors c).elements.map (fun word =>
    (Factorial c / markedTowerLevelDescriptorCounterFactor word.val.val) *
      markedTowerLevelNativeDescriptorWeight listing colors target word.val.val)).sum

theorem marked_tower_level_DFS_ENTIRE_literal_sorted_numerator (c : Nat) :
    markedTowerLevelDFSNumerator listing colors target c =
      markedTowerLevelLiteralSortedNumerator (c := c) listing colors target := by
  let accepted := fun word : MarkedTowerLevelSortedWord (listing.elements.length - 1) c =>
    levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome (levelSlotSignatureWordList word.val) ≠ 0
  let weight := fun word : MarkedTowerLevelSortedWord (listing.elements.length - 1) c =>
    (Factorial c / markedTowerLevelDescriptorCounterFactor word.val) *
      markedTowerLevelNativeDescriptorWeight listing colors target word.val
  have restricted := weighted_sum_relabel (markedTowerLevelOriginalDFSSortedListing listing colors c)
    (subtypeListing (markedTowerLevelSortedWordsListing (listing.elements.length - 1) c) accepted)
    { forward := id,backward := id,left_inverse := fun _ => rfl,right_inverse := fun _ => rfl }
    (fun word => weight word.val) (fun word => weight word.val) (fun _ => rfl)
  change ((markedTowerLevelOriginalDFSSortedListing listing colors c).elements.map (fun word => weight word.val)).sum = _
  rw [restricted,weighted_subtype_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro word _
  by_cases nonzero : accepted word
  · exact ite_eq_left nonzero
  · rw [ite_eq_right nonzero]
    have zero : levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
        (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome (levelSlotSignatureWordList word.val) = 0 := by
      by_cases zero : levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
          (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome (levelSlotSignatureWordList word.val) = 0
      · exact zero
      · exact False.elim (nonzero zero)
    simp only [markedTowerLevelNativeDescriptorWeight,zero,Nat.zero_mul,Nat.mul_zero]

/-- Complete DFS prefix pruning, terminal coverage, literal Counter factor and
    aggregate c! division count EVERY original selected graph in this stratum. -/
theorem marked_tower_level_DFS_ENTIRE_original_graph_divmod (c : Nat) :
    markedTowerLevelDFSNumerator listing colors target c / Factorial c =
      finiteCardinality ⟨levelMarkedGraphConeStratumListing listing h (fun v => marks v ∨ children v) ret c
        (levelMarkedRefinedGraphSelection listing h marks children ret
          (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target))⟩ ∧
    markedTowerLevelDFSNumerator listing colors target c % Factorial c = 0 := by
  rw [marked_tower_level_DFS_ENTIRE_literal_sorted_numerator]
  exact marked_tower_level_native_ENTIRE_literal_sorted_descriptor_graph_divmod listing colors target

noncomputable def markedTowerLevelDFSCompleteCoefficient : Nat :=
  ((finListing (listing.elements.length - 1 + 1)).elements.map (fun c =>
    markedTowerLevelDFSNumerator listing colors target c.val / Factorial c.val)).sum

theorem marked_tower_level_DFS_ENTIRE_original_graph_count :
    markedTowerLevelDFSCompleteCoefficient listing colors target =
      finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) ret)
        (levelMarkedRefinedGraphSelection listing h marks children ret
          (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target))⟩ := by
  have each : markedTowerLevelDFSCompleteCoefficient listing colors target =
      markedTowerLevelLiteralSortedCompleteCoefficient listing colors target := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro c _
    rw [marked_tower_level_DFS_ENTIRE_literal_sorted_numerator]
  exact each.trans (marked_tower_level_native_ENTIRE_literal_sorted_complete_graph_count listing colors target)

theorem marked_tower_level_DFS_ENTIRE_original_native_coefficient :
    markedTowerLevelDFSCompleteCoefficient listing colors target =
      levelRefinedNativeCoefficient (listing.elements.length - 1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome target :=
  (marked_tower_level_DFS_ENTIRE_original_graph_count listing colors target).trans
    (level_marked_input_native_coefficient_count listing colors target)

end DescriptorDFSOriginalCount



/-- The literal m,c,f loop, after the entry-population skip. -/
noncomputable def markedTowerLevelLiteralEntryTypes (s m ch : Nat) (absorbed : Bool) : List LevelSlotSignature :=
  (levelSlotRootColorListing.elements.filter (fun color =>
    decide (0 < levelSlotRootChoiceCount color m ch (s-m-ch-bitValue absorbed)))).map
      (fun color => ⟨s,m,ch,absorbed,color⟩)

def markedTowerLevelLiteralReturnTypes (present : Bool) : List Bool :=
  if present then [false,true] else [false]

noncomputable def markedTowerLevelLiteralAbsorbedTypes (s m ch : Nat) (present : Bool) : List LevelSlotSignature :=
  ((markedTowerLevelLiteralReturnTypes present).filter (fun absorbed => decide (m+ch+bitValue absorbed ≤ s))).flatMap
    (markedTowerLevelLiteralEntryTypes s m ch)

noncomputable def markedTowerLevelLiteralChildTypes (s m chi : Nat) (present : Bool) : List LevelSlotSignature :=
  (List.range (min (s-m) chi + 1)).flatMap (fun ch => markedTowerLevelLiteralAbsorbedTypes s m ch present)

noncomputable def markedTowerLevelLiteralMarkTypes (s mu chi : Nat) (present : Bool) : List LevelSlotSignature :=
  (List.range (min s mu + 1)).flatMap (fun m => markedTowerLevelLiteralChildTypes s m chi present)

/-- Exactly the source's nested s,mark,child,return,entry loops. -/
noncomputable def markedTowerLevelLiteralSlotTypes (size mu chi : Nat) (present : Bool) : List LevelSlotSignature :=
  (List.range size).flatMap (fun sn => markedTowerLevelLiteralMarkTypes (sn+1) mu chi present)

theorem marked_tower_level_literal_return_types_ENTIRE_membership (present absorbed : Bool) :
    absorbed ∈ markedTowerLevelLiteralReturnTypes present ↔ bitValue absorbed ≤ bitValue present := by
  cases present <;> cases absorbed <;> simp [markedTowerLevelLiteralReturnTypes,bitValue]

theorem marked_tower_level_literal_entry_types_ENTIRE_membership (s m ch : Nat) (absorbed : Bool)
    (signature : LevelSlotSignature) :
    signature ∈ markedTowerLevelLiteralEntryTypes s m ch absorbed ↔
      signature.size = s ∧ signature.markCount = m ∧ signature.childCount = ch ∧ signature.absorbed = absorbed ∧
      0 < levelSlotRootChoiceCount signature.rootColor m ch (s-m-ch-bitValue absorbed) := by
  constructor
  · intro rowMember
    obtain ⟨color,colorMember,same⟩ := List.mem_map.mp rowMember
    subst signature
    exact ⟨rfl,rfl,rfl,rfl,of_decide_eq_true (List.mem_filter.mp colorMember).2⟩
  · rintro ⟨sizes,marks,children,returns,entry⟩
    apply List.mem_map.mpr
    refine ⟨signature.rootColor,List.mem_filter.mpr ⟨levelSlotRootColorListing.complete _,by simpa using entry⟩,?_⟩
    exact level_slot_signature_ext sizes.symm marks.symm children.symm returns.symm rfl

theorem marked_tower_level_literal_absorbed_types_ENTIRE_membership (s m ch : Nat) (present : Bool)
    (signature : LevelSlotSignature) :
    signature ∈ markedTowerLevelLiteralAbsorbedTypes s m ch present ↔
      signature.size = s ∧ signature.markCount = m ∧ signature.childCount = ch ∧
      m+ch+bitValue signature.absorbed ≤ s ∧ bitValue signature.absorbed ≤ bitValue present ∧
      0 < levelSlotRootChoiceCount signature.rootColor m ch (s-m-ch-bitValue signature.absorbed) := by
  simp only [markedTowerLevelLiteralAbsorbedTypes,List.mem_flatMap,List.mem_filter,
    marked_tower_level_literal_entry_types_ENTIRE_membership,
    marked_tower_level_literal_return_types_ENTIRE_membership,decide_eq_true_eq]
  constructor
  · rintro ⟨absorbed,⟨returns,valid⟩,sizes,marks,children,same,entry⟩
    subst absorbed
    exact ⟨sizes,marks,children,valid,returns,entry⟩
  · rintro ⟨sizes,marks,children,valid,returns,entry⟩
    exact ⟨signature.absorbed,⟨returns,valid⟩,sizes,marks,children,rfl,entry⟩

theorem marked_tower_level_literal_child_types_ENTIRE_membership (s m chi : Nat) (present : Bool)
    (signature : LevelSlotSignature) :
    signature ∈ markedTowerLevelLiteralChildTypes s m chi present ↔
      signature.size = s ∧ signature.markCount = m ∧ signature.childCount ≤ chi ∧
      m+signature.childCount+bitValue signature.absorbed ≤ s ∧ bitValue signature.absorbed ≤ bitValue present ∧
      0 < levelSlotRootChoiceCount signature.rootColor m signature.childCount (s-m-signature.childCount-bitValue signature.absorbed) := by
  simp only [markedTowerLevelLiteralChildTypes,List.mem_flatMap,List.mem_range,
    marked_tower_level_literal_absorbed_types_ENTIRE_membership]
  constructor
  · rintro ⟨ch,bound,sizes,marks,children,valid,returns,entry⟩
    subst ch
    exact ⟨sizes,marks,by omega,valid,returns,entry⟩
  · rintro ⟨sizes,marks,children,valid,returns,entry⟩
    exact ⟨signature.childCount,by omega,sizes,marks,rfl,valid,returns,entry⟩

theorem marked_tower_level_literal_mark_types_ENTIRE_membership (s mu chi : Nat) (present : Bool)
    (signature : LevelSlotSignature) :
    signature ∈ markedTowerLevelLiteralMarkTypes s mu chi present ↔
      signature.size = s ∧ signature.markCount ≤ mu ∧ signature.childCount ≤ chi ∧
      signature.markCount+signature.childCount+bitValue signature.absorbed ≤ s ∧ bitValue signature.absorbed ≤ bitValue present ∧
      0 < levelSlotRootChoiceCount signature.rootColor signature.markCount signature.childCount
        (s-signature.markCount-signature.childCount-bitValue signature.absorbed) := by
  simp only [markedTowerLevelLiteralMarkTypes,List.mem_flatMap,List.mem_range,
    marked_tower_level_literal_child_types_ENTIRE_membership]
  constructor
  · rintro ⟨m,bound,sizes,marks,children,valid,returns,entry⟩
    subst m
    exact ⟨sizes,by omega,children,valid,returns,entry⟩
  · rintro ⟨sizes,marks,children,valid,returns,entry⟩
    exact ⟨signature.markCount,by omega,sizes,rfl,children,valid,returns,entry⟩

theorem marked_tower_level_literal_slot_types_ENTIRE_membership (size mu chi : Nat) (present : Bool)
    (signature : LevelSlotSignature) :
    signature ∈ markedTowerLevelLiteralSlotTypes size mu chi present ↔
      0 < signature.size ∧ signature.size ≤ size ∧ signature.markCount ≤ mu ∧ signature.childCount ≤ chi ∧
      signature.markCount+signature.childCount+bitValue signature.absorbed ≤ signature.size ∧
      bitValue signature.absorbed ≤ bitValue present ∧
      0 < levelSlotRootChoiceCount signature.rootColor signature.markCount signature.childCount (levelSlotSignatureFiller signature) := by
  simp only [markedTowerLevelLiteralSlotTypes,List.mem_flatMap,List.mem_range,
    marked_tower_level_literal_mark_types_ENTIRE_membership]
  constructor
  · rintro ⟨sn,bound,sizes,marks,children,valid,returns,entry⟩
    refine ⟨by omega,by omega,marks,children,by omega,returns,?_⟩
    simpa only [levelSlotSignatureFiller,sizes] using entry
  · rintro ⟨positive,bound,marks,children,valid,returns,entry⟩
    have sizes : signature.size = (signature.size-1)+1 := by omega
    refine ⟨signature.size-1,by omega,sizes,marks,children,by omega,returns,?_⟩
    simpa only [← sizes,levelSlotSignatureFiller] using entry



theorem marked_tower_level_literal_entry_types_ENTIRE_nodup (s m ch : Nat) (absorbed : Bool) :
    (markedTowerLevelLiteralEntryTypes s m ch absorbed).Nodup := by
  apply nodup_map_on (levelSlotRootColorListing.nodup.filter _)
  intro a _ b _ same
  exact congrArg LevelSlotSignature.rootColor same

theorem marked_tower_level_literal_return_types_ENTIRE_nodup (present : Bool) :
    (markedTowerLevelLiteralReturnTypes present).Nodup := by
  cases present <;> simp [markedTowerLevelLiteralReturnTypes]

theorem marked_tower_level_literal_absorbed_types_ENTIRE_nodup (s m ch : Nat) (present : Bool) :
    (markedTowerLevelLiteralAbsorbedTypes s m ch present).Nodup := by
  apply flatMap_nodup_on ((marked_tower_level_literal_return_types_ENTIRE_nodup present).filter _)
  · intro absorbed; exact marked_tower_level_literal_entry_types_ENTIRE_nodup s m ch absorbed
  · intro a _ b _ different x mx y my same
    have first := (marked_tower_level_literal_entry_types_ENTIRE_membership s m ch a x).mp mx
    have second := (marked_tower_level_literal_entry_types_ENTIRE_membership s m ch b y).mp my
    exact different (first.2.2.2.1.symm.trans ((congrArg LevelSlotSignature.absorbed same).trans second.2.2.2.1))

theorem marked_tower_level_literal_child_types_ENTIRE_nodup (s m chi : Nat) (present : Bool) :
    (markedTowerLevelLiteralChildTypes s m chi present).Nodup := by
  apply flatMap_nodup_on List.nodup_range
  · intro ch; exact marked_tower_level_literal_absorbed_types_ENTIRE_nodup s m ch present
  · intro a _ b _ different x mx y my same
    have first := (marked_tower_level_literal_absorbed_types_ENTIRE_membership s m a present x).mp mx
    have second := (marked_tower_level_literal_absorbed_types_ENTIRE_membership s m b present y).mp my
    exact different (first.2.2.1.symm.trans ((congrArg LevelSlotSignature.childCount same).trans second.2.2.1))

theorem marked_tower_level_literal_mark_types_ENTIRE_nodup (s mu chi : Nat) (present : Bool) :
    (markedTowerLevelLiteralMarkTypes s mu chi present).Nodup := by
  apply flatMap_nodup_on List.nodup_range
  · intro m; exact marked_tower_level_literal_child_types_ENTIRE_nodup s m chi present
  · intro a _ b _ different x mx y my same
    have first := (marked_tower_level_literal_child_types_ENTIRE_membership s a chi present x).mp mx
    have second := (marked_tower_level_literal_child_types_ENTIRE_membership s b chi present y).mp my
    exact different (first.2.1.symm.trans ((congrArg LevelSlotSignature.markCount same).trans second.2.1))

theorem marked_tower_level_literal_slot_types_ENTIRE_nodup (size mu chi : Nat) (present : Bool) :
    (markedTowerLevelLiteralSlotTypes size mu chi present).Nodup := by
  apply flatMap_nodup_on List.nodup_range
  · intro sn; exact marked_tower_level_literal_mark_types_ENTIRE_nodup (sn+1) mu chi present
  · intro a _ b _ different x mx y my same
    have first := (marked_tower_level_literal_mark_types_ENTIRE_membership (a+1) mu chi present x).mp mx
    have second := (marked_tower_level_literal_mark_types_ENTIRE_membership (b+1) mu chi present y).mp my
    apply different
    have sizes := first.1.symm.trans ((congrArg LevelSlotSignature.size same).trans second.1)
    omega

/-- The source's post-yield order/filler/zero-label skips. -/
noncomputable def markedTowerLevelLiteralSourceSteps (size mu chi phi : Nat) (present : Bool)
    (previous : Option LevelSlotSignature) : List LevelSlotSignature :=
  (markedTowerLevelLiteralSlotTypes size mu chi present).filter (fun signature => decide
    (levelSlotSignatureFiller signature ≤ phi ∧
      (match previous with | none => True | some old => MarkedTowerLevelDescriptorLE old signature) ∧
      markedTowerLevelLiteralLabelFactor mu chi phi signature ≠ 0))

theorem marked_tower_level_literal_source_steps_ENTIRE_membership {k : Nat}
    (size mu chi phi : Nat) (present : Bool) (previous : Option (LevelBoundedSlotSignature k))
    (signature : LevelBoundedSlotSignature k) :
    signature.val ∈ markedTowerLevelLiteralSourceSteps size mu chi phi present (previous.map Subtype.val) ↔
      MarkedTowerLevelSourceStep size mu chi phi present previous signature := by
  have previousSame : (match previous.map Subtype.val with | none => True | some old => MarkedTowerLevelDescriptorLE old signature.val) =
      (match previous with | none => True | some old => MarkedTowerLevelDescriptorLE old.val signature.val) := by cases previous <;> rfl
  simp only [markedTowerLevelLiteralSourceSteps,List.mem_filter,
    marked_tower_level_literal_slot_types_ENTIRE_membership,decide_eq_true_eq,previousSame]
  constructor
  · rintro ⟨⟨positive,fits,marks,children,valid,returns,_⟩,filler,ordered,nonzero⟩
    exact ⟨positive,fits,valid,marks,children,returns,filler,ordered,nonzero⟩
  · rintro ⟨positive,fits,valid,marks,children,returns,filler,ordered,nonzero⟩
    refine ⟨⟨positive,fits,marks,children,valid,returns,?_⟩,filler,ordered,nonzero⟩
    have entry : levelSlotRootChoiceCount signature.val.rootColor signature.val.markCount signature.val.childCount
        (levelSlotSignatureFiller signature.val) ≠ 0 := by
      intro zero
      exact nonzero (by simp only [markedTowerLevelLiteralLabelFactor,zero,Nat.mul_zero])
    omega

/-- At every actual remaining size, the literal nested iterator and the
    complete finite step stock have exactly the same multiplicities. -/
theorem marked_tower_level_literal_source_steps_ENTIRE_permutation {k : Nat}
    (size mu chi phi : Nat) (present : Bool) (previous : Option (LevelBoundedSlotSignature k))
    (bounded : size ≤ k) :
    (markedTowerLevelLiteralSourceSteps size mu chi phi present (previous.map Subtype.val)).Perm
      ((markedTowerLevelSourceStepListing k size mu chi phi present previous).elements.map (fun step => step.val.val)) := by
  have first : (markedTowerLevelLiteralSourceSteps size mu chi phi present (previous.map Subtype.val)).Nodup :=
    (marked_tower_level_literal_slot_types_ENTIRE_nodup size mu chi present).filter _
  have second : ((markedTowerLevelSourceStepListing k size mu chi phi present previous).elements.map (fun step => step.val.val)).Nodup :=
    nodup_map_on (markedTowerLevelSourceStepListing k size mu chi phi present previous).nodup
      (fun _ _ _ _ same => Subtype.ext (Subtype.ext same))
  apply (List.perm_ext_iff_of_nodup first second).mpr
  intro signature
  constructor
  · intro member
    have base := (marked_tower_level_literal_slot_types_ENTIRE_membership size mu chi present signature).mp (List.mem_filter.mp member).1
    have sizes : signature.size ≤ k := by omega
    have marks : signature.markCount ≤ k := by have valid := base.2.2.2.2.1; omega
    have children : signature.childCount ≤ k := by have valid := base.2.2.2.2.1; omega
    let row : LevelBoundedSlotSignature k := ⟨signature,sizes,marks,children⟩
    have step := (marked_tower_level_literal_source_steps_ENTIRE_membership size mu chi phi present previous row).mp member
    let item : {row : LevelBoundedSlotSignature k // MarkedTowerLevelSourceStep size mu chi phi present previous row} := ⟨row,step⟩
    exact List.mem_map.mpr ⟨item,(markedTowerLevelSourceStepListing k size mu chi phi present previous).complete item,rfl⟩
  · intro member
    obtain ⟨step,_,same⟩ := List.mem_map.mp member
    rw [← same]
    exact (marked_tower_level_literal_source_steps_ENTIRE_membership size mu chi phi present previous step.val).mpr step.property



noncomputable def markedTowerLevelLiteralDescriptorDFS :
    Nat → Nat → Nat → Nat → Nat → Bool → Option LevelSlotSignature → List (List LevelSlotSignature)
  | 0,size,mu,chi,phi,present,_ => if mu = 0 ∧ chi = 0 ∧ size-bitValue present = phi then [[]] else []
  | left+1,size,mu,chi,phi,present,previous =>
      (markedTowerLevelLiteralSourceSteps size mu chi phi present previous).flatMap (fun signature =>
        (markedTowerLevelLiteralDescriptorDFS left (size-signature.size) (mu-signature.markCount)
          (chi-signature.childCount) (phi-levelSlotSignatureFiller signature)
          (markedTowerLevelRemainingReturn present signature.absorbed) (some signature)).map (fun rest => signature::rest))

theorem marked_tower_level_descriptor_flatMap_ENTIRE_permutation {A B : Type}
    (xs : List A) (first second : A → List B)
    (each : ∀ a ∈ xs,(first a).Perm (second a)) : (xs.flatMap first).Perm (xs.flatMap second) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons a xs ih =>
    exact (each a List.mem_cons_self).append (ih (fun b member => each b (List.mem_cons_of_mem a member)))

/-- The actual nested-range source DFS and the proved complete word stock have
    identical multiplicities at EVERY remaining state and previous descriptor. -/
theorem marked_tower_level_literal_DFS_ENTIRE_permutation {k : Nat}
    (left size mu chi phi : Nat) (present : Bool) (previous : Option (LevelBoundedSlotSignature k))
    (bounded : size ≤ k) (populations : size = mu+chi+phi+bitValue present) :
    (markedTowerLevelLiteralDescriptorDFS left size mu chi phi present (previous.map Subtype.val)).Perm
      ((markedTowerLevelDescriptorDFS k left size mu chi phi present previous).map (List.map Subtype.val)) := by
  induction left generalizing size mu chi phi present previous with
  | zero =>
    unfold markedTowerLevelLiteralDescriptorDFS markedTowerLevelDescriptorDFS
    split <;> simp
  | succ left ih =>
    let visit := fun signature : LevelSlotSignature =>
      (markedTowerLevelLiteralDescriptorDFS left (size-signature.size) (mu-signature.markCount)
        (chi-signature.childCount) (phi-levelSlotSignatureFiller signature)
        (markedTowerLevelRemainingReturn present signature.absorbed) (some signature)).map (fun rest => signature::rest)
    have steps := (marked_tower_level_literal_source_steps_ENTIRE_permutation size mu chi phi present previous bounded).flatMap_right visit
    rw [List.flatMap_map] at steps
    change ((markedTowerLevelLiteralSourceSteps size mu chi phi present (previous.map Subtype.val)).flatMap visit).Perm _
    refine steps.trans ?_
    rw [markedTowerLevelDescriptorDFS,List.map_flatMap]
    apply marked_tower_level_descriptor_flatMap_ENTIRE_permutation
    intro signature _
    have next := marked_tower_level_source_step_ENTIRE_remaining_populations size mu chi phi present previous signature.val populations signature.property
    have recursive := (ih _ _ _ _ _ (some signature.val) (by omega) next).map (fun rest => signature.val.val::rest)
    simpa only [visit,Option.map_some,List.map_map,List.map_cons,Function.comp_def] using recursive



def markedTowerLevelLiteralWordArray (c : Nat) (rows : List LevelSlotSignature) : Fin c → LevelSlotSignature :=
  fun i => (rows[i.val]?).getD ⟨0,0,0,false,.mark⟩

theorem marked_tower_level_literal_word_array_ENTIRE_word {k c : Nat} (word : LevelSlotSignatureWord k c) :
    markedTowerLevelLiteralWordArray c (levelSlotSignatureWordList word) = fun i => (word.val i).val := by
  funext i
  simp only [markedTowerLevelLiteralWordArray,levelSlotSignatureWordList,List.getElem?_ofFn,
    dite_eq_left i.isLt,Option.getD_some]

noncomputable def markedTowerLevelLiteralCounterFactor (rows : List LevelSlotSignature) : Nat :=
  ((uniqueList rows).map (fun signature => Factorial (rows.count signature))).prod

theorem marked_tower_level_literal_descriptor_ENTIRE_count {k : Nat}
    (rows : List (LevelBoundedSlotSignature k)) (signature : LevelBoundedSlotSignature k) :
    (rows.map Subtype.val).count signature.val = rows.count signature := by
  induction rows with
  | nil => rfl
  | cons head rest ih =>
    have same : (head.val == signature.val) = (head == signature) :=
      Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact ⟨Subtype.ext,congrArg Subtype.val⟩)
    simp only [List.map_cons,List.count_cons,ih,same]

theorem marked_tower_level_literal_Counter_factor_ENTIRE_word {k c : Nat} (word : LevelSlotSignatureWord k c) :
    markedTowerLevelLiteralCounterFactor (levelSlotSignatureWordList word) = markedTowerLevelDescriptorCounterFactor word := by
  unfold markedTowerLevelLiteralCounterFactor markedTowerLevelDescriptorCounterFactor
  rw [marked_tower_level_word_ENTIRE_raw_list,
    ← selfcore_ordered_uniqueList_map Subtype.val (fun same => Subtype.ext same),List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro signature _
  change Factorial ((List.ofFn word.val).map Subtype.val |>.count signature.val) = Factorial ((List.ofFn word.val).count signature)
  rw [marked_tower_level_literal_descriptor_ENTIRE_count]

def markedTowerLevelLiteralWordLabelProduct : Nat → Nat → Nat → Bool → List LevelSlotSignature → Nat
  | _,_,_,_,[] => 1
  | mu,chi,phi,present,signature::rest => markedTowerLevelLiteralLabelFactor mu chi phi signature *
      markedTowerLevelLiteralWordLabelProduct (mu-signature.markCount) (chi-signature.childCount)
        (phi-levelSlotSignatureFiller signature) (markedTowerLevelRemainingReturn present signature.absorbed) rest

theorem marked_tower_level_literal_label_product_ENTIRE_bounded {k : Nat}
    (mu chi phi : Nat) (present : Bool) (rows : List (LevelBoundedSlotSignature k)) :
    markedTowerLevelLiteralWordLabelProduct mu chi phi present (rows.map Subtype.val) =
      markedTowerLevelSourceWordLabelProduct mu chi phi present rows := by
  induction rows generalizing mu chi phi present with
  | nil => rfl
  | cons signature rest ih =>
    change markedTowerLevelLiteralLabelFactor mu chi phi signature.val * _ =
      markedTowerLevelLiteralLabelFactor mu chi phi signature.val * _
    rw [ih]

section LiteralDFSOriginalCount
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (target : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children))

/-- Actual sequential label multiplication with consumed return, together with
    the genuine native smaller-child convolution. Mapped sparse child tables,
    assembly execution and cache threading remain separate joins. -/
noncomputable def markedTowerLevelLiteralDFSWordWeight (c : Nat) (rows : List LevelSlotSignature) : Nat :=
  let signatures := markedTowerLevelLiteralWordArray c rows
  markedTowerLevelLiteralWordLabelProduct (selectionSize listing.elements marks) (selectionSize listing.elements children)
    (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome rows *
  levelSlotRecursiveCoefficientConvolution signatures
    (levelSlotRecursiveFreeCount (listing.elements.length - 1) signatures)
    (levelSlotRecursiveResidualReturn ret.isSome signatures) target
    (fun i key => levelRefinedNativeCoefficient ((signatures i).size - 1)
      (levelSlotRecursiveMarkBudget (signatures i)) (levelSlotRecursiveChildBudget (signatures i)) (signatures i).absorbed key)

include colors in
theorem marked_tower_level_literal_DFS_word_weight_ENTIRE_native {c : Nat}
    (word : LevelSlotSignatureWord (listing.elements.length - 1) c)
    (guard : levelSlotSignatureBudgetGuard (selectionSize listing.elements marks) (selectionSize listing.elements children)
      ret.isSome (levelSlotSignatureWordList word) = true) :
    markedTowerLevelLiteralDFSWordWeight (h := h) (marks := marks) (ret := ret) listing target c (levelSlotSignatureWordList word) =
      markedTowerLevelNativeDescriptorWeight listing colors target word := by
  unfold markedTowerLevelLiteralDFSWordWeight
  rw [marked_tower_level_literal_word_array_ENTIRE_word]
  have product : markedTowerLevelLiteralWordLabelProduct (selectionSize listing.elements marks) (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome (levelSlotSignatureWordList word) =
      levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
        (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome (levelSlotSignatureWordList word) := by
    rw [marked_tower_level_word_ENTIRE_raw_list,marked_tower_level_literal_label_product_ENTIRE_bounded]
    rw [marked_tower_level_source_word_label_product_ENTIRE_sequential]
    · rw [levelCompleteSlotLabelFactor,ite_eq_left (by simpa only [marked_tower_level_word_ENTIRE_raw_list] using guard)]
    · intro signature member
      obtain ⟨i,same⟩ := List.mem_ofFn.mp member
      rw [← same]
      exact (word.property i).2
    · simpa only [marked_tower_level_word_ENTIRE_raw_list] using guard
  rw [product]
  rfl

noncomputable def markedTowerLevelLiteralDFSNumerator (c : Nat) : Nat :=
  ((markedTowerLevelLiteralDescriptorDFS c (listing.elements.length - 1)
    (selectionSize listing.elements marks) (selectionSize listing.elements children)
    (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome none).map (fun rows =>
      (Factorial c / markedTowerLevelLiteralCounterFactor rows) * markedTowerLevelLiteralDFSWordWeight (h := h) (marks := marks) (ret := ret) listing target c rows)).sum

include colors in
theorem marked_tower_level_literal_DFS_ENTIRE_numerator (c : Nat) :
    markedTowerLevelLiteralDFSNumerator (h := h) (marks := marks) (ret := ret) listing target c = markedTowerLevelDFSNumerator listing colors target c := by
  let xs := markedTowerLevelDescriptorDFS (listing.elements.length - 1) c (listing.elements.length - 1)
    (selectionSize listing.elements marks) (selectionSize listing.elements children)
    (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome none
  let contribution := fun rows : List LevelSlotSignature =>
    (Factorial c / markedTowerLevelLiteralCounterFactor rows) * markedTowerLevelLiteralDFSWordWeight (h := h) (marks := marks) (ret := ret) listing target c rows
  have permutation := marked_tower_level_literal_DFS_ENTIRE_permutation c (listing.elements.length - 1)
    (selectionSize listing.elements marks) (selectionSize listing.elements children)
    (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome
    (none : Option (LevelBoundedSlotSignature (listing.elements.length - 1))) (Nat.le_refl _)
    (marked_tower_level_DFS_ENTIRE_initial_populations listing colors)
  have sums := permutation_sum_nat (permutation.map contribution)
  rw [List.map_map] at sums
  change markedTowerLevelLiteralDFSNumerator (h := h) (marks := marks) (ret := ret) listing target c =
    (xs.map (fun rows => contribution (rows.map Subtype.val))).sum at sums
  refine sums.trans ?_
  have attached : (xs.attach.map (fun row => contribution (row.val.map Subtype.val))).sum =
      (xs.map (fun row => contribution (row.map Subtype.val))).sum := by
    exact congrArg List.sum (List.attach_map_val (l := xs) (f := fun row => contribution (row.map Subtype.val)))
  rw [← attached]
  change _ = ((xs.attach.map (markedTowerLevelDFSVisitedWord c (listing.elements.length - 1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome
      (marked_tower_level_DFS_ENTIRE_initial_populations listing colors))).map (fun word =>
    (Factorial c / markedTowerLevelDescriptorCounterFactor word.val.val) * markedTowerLevelNativeDescriptorWeight listing colors target word.val.val)).sum
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro rows _
  let word := markedTowerLevelDFSVisitedWord c (listing.elements.length - 1)
    (selectionSize listing.elements marks) (selectionSize listing.elements children)
    (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome
    (marked_tower_level_DFS_ENTIRE_initial_populations listing colors) rows
  have actual : levelSlotSignatureWordList word.val.val = rows.val.map Subtype.val := by
    rw [marked_tower_level_word_ENTIRE_raw_list,marked_tower_level_DFS_visited_word_ENTIRE_list]
  have guard : levelSlotSignatureBudgetGuard (selectionSize listing.elements marks) (selectionSize listing.elements children)
      ret.isSome (levelSlotSignatureWordList word.val.val) = true := by
    rw [actual]
    exact ((marked_tower_level_descriptor_DFS_ENTIRE_membership c (listing.elements.length - 1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome none rows.val
      (marked_tower_level_DFS_ENTIRE_initial_populations listing colors)).mp rows.property).2.2.2.1
  change contribution (rows.val.map Subtype.val) =
    (Factorial c / markedTowerLevelDescriptorCounterFactor word.val.val) * markedTowerLevelNativeDescriptorWeight listing colors target word.val.val
  dsimp only [contribution]
  rw [← actual,marked_tower_level_literal_Counter_factor_ENTIRE_word,
    marked_tower_level_literal_DFS_word_weight_ENTIRE_native listing colors target word.val.val guard]

include colors in
/-- Literal nested ranges, remaining-state DFS, zero LF pruning, actual wacc
    products and Counter multiplicities give exact original-graph divmod. -/
theorem marked_tower_level_literal_DFS_ENTIRE_original_graph_divmod (c : Nat) :
    markedTowerLevelLiteralDFSNumerator (h := h) (marks := marks) (ret := ret) listing target c / Factorial c =
      finiteCardinality ⟨levelMarkedGraphConeStratumListing listing h (fun v => marks v ∨ children v) ret c
        (levelMarkedRefinedGraphSelection listing h marks children ret
          (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target))⟩ ∧
    markedTowerLevelLiteralDFSNumerator (h := h) (marks := marks) (ret := ret) listing target c % Factorial c = 0 := by
  rw [marked_tower_level_literal_DFS_ENTIRE_numerator listing colors target c]
  exact marked_tower_level_DFS_ENTIRE_original_graph_divmod listing colors target c

noncomputable def markedTowerLevelLiteralDFSCompleteCoefficient : Nat :=
  ((finListing (listing.elements.length - 1 + 1)).elements.map (fun c =>
    markedTowerLevelLiteralDFSNumerator (h := h) (marks := marks) (ret := ret) listing target c.val / Factorial c.val)).sum

include colors in
theorem marked_tower_level_literal_DFS_ENTIRE_original_graph_count :
    markedTowerLevelLiteralDFSCompleteCoefficient (h := h) (marks := marks) (ret := ret) listing target =
      finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) ret)
        (levelMarkedRefinedGraphSelection listing h marks children ret
          (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target))⟩ := by
  have same : markedTowerLevelLiteralDFSCompleteCoefficient (h := h) (marks := marks) (ret := ret) listing target = markedTowerLevelDFSCompleteCoefficient listing colors target := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro c _
    rw [marked_tower_level_literal_DFS_ENTIRE_numerator listing colors target]
  exact same.trans (marked_tower_level_DFS_ENTIRE_original_graph_count listing colors target)

include colors in
theorem marked_tower_level_literal_DFS_ENTIRE_original_native_coefficient :
    markedTowerLevelLiteralDFSCompleteCoefficient (h := h) (marks := marks) (ret := ret) listing target =
      levelRefinedNativeCoefficient (listing.elements.length - 1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome target :=
  (marked_tower_level_literal_DFS_ENTIRE_original_graph_count listing colors target).trans
    (level_marked_input_native_coefficient_count listing colors target)

end LiteralDFSOriginalCount


/-! Literal mapped-child tables and EVERY-prefix empty-child pruning,
joined to the ENTIRE original level graph census. -/

/-- The literal child-key word in ascending Python tuple order. -/
def markedTowerLevelLiteralChildWord {bound chi : Nat} (key : LevelFiniteRefinedKey bound chi) :
    List (Nat × Bool) :=
  (((levelBoundedDegreeShotListing bound).elements.flatMap (fun tag =>
    List.replicate (key.2.1 tag).val (tag.1.val, tag.2))).mergeSort
      (fun a b => decide (a.1 < b.1 ∨ a.1 = b.1 ∧ bitValue a.2 ≤ bitValue b.2)))

/-- The forced/nonforced bit iterator in the actual mapped-slot routine. -/
def markedTowerLevelMappedOwnBits (entry : Nat × Bool) : List Bool :=
  if entry.1 - bitValue entry.2 = 0 then [true] else [false,true]

theorem marked_tower_level_mapped_own_bits_ENTIRE_membership (entry : Nat × Bool) (bit : Bool) :
    bit ∈ markedTowerLevelMappedOwnBits entry ↔ entry.1 - bitValue entry.2 = 0 → bit = true := by
  by_cases zero : entry.1 - bitValue entry.2 = 0
  · simp [markedTowerLevelMappedOwnBits,zero]
  · cases bit <;> simp [markedTowerLevelMappedOwnBits,zero]

theorem marked_tower_level_mapped_own_bits_ENTIRE_true (entry : Nat × Bool) :
    true ∈ markedTowerLevelMappedOwnBits entry :=
  (marked_tower_level_mapped_own_bits_ENTIRE_membership entry true).mpr (fun _ => rfl)

abbrev MarkedTowerLevelMappedSlotKey := List (Nat × Bool) × Nat

/-- Literal mapped key for independently supplied child query dimensions. -/
def markedTowerLevelMappedInputKey (rootChild : Bool) {bound chi : Nat}
    (key : LevelFiniteRefinedKey bound chi) (bit : Bool) : MarkedTowerLevelMappedSlotKey :=
  if rootChild then
    (markedTowerLevelLiteralChildWord key ++
      [(key.1.1.val - bitValue key.1.2 + bitValue bit, key.1.2)],key.2.2.val)
  else
    (markedTowerLevelLiteralChildWord key,key.2.2.val + bitValue key.1.2)

/-- A child entry retains its return flag in the new child key. Other
    entries join qbar, exactly once; no full return-degree is incremented. -/
def markedTowerLevelMappedSlotKey (signature : LevelSlotSignature)
    (key : LevelSlotRecursiveKey signature) (bit : Bool) : MarkedTowerLevelMappedSlotKey :=
  markedTowerLevelMappedInputKey (levelSlotRootChildFlag signature.rootColor) key bit

/-- Direct nested `sub.items()` / own-bit traversal, before dictionary
    coalescing. The child query uses all original smaller-size coefficients. -/
def markedTowerLevelMappedSlotRaw (signature : LevelSlotSignature) :
    FiniteWeightedTable MarkedTowerLevelMappedSlotKey :=
  (levelRefinedNativeReducedReturnSparseTable (signature.size - 1)
    (levelSlotRecursiveMarkBudget signature) (levelSlotRecursiveChildBudget signature) signature.absorbed).flatMap
      (fun entry => (markedTowerLevelMappedOwnBits (levelFiniteRefinedEntry entry.1)).map
        (fun bit => (markedTowerLevelMappedSlotKey signature entry.1 bit, (entry.2 : Int))))

def markedTowerLevelMappedSlot (signature : LevelSlotSignature) :
    FiniteWeightedTable MarkedTowerLevelMappedSlotKey :=
  weightedTableCoalesce (markedTowerLevelMappedSlotRaw signature)

theorem marked_tower_level_mapped_slot_ENTIRE_observation (signature : LevelSlotSignature)
    (observe : MarkedTowerLevelMappedSlotKey → Int) :
    weightedTableObservation (markedTowerLevelMappedSlot signature) observe =
      ((levelRefinedNativeReducedReturnSparseTable (signature.size - 1)
        (levelSlotRecursiveMarkBudget signature) (levelSlotRecursiveChildBudget signature) signature.absorbed).map
        (fun entry => (entry.2 : Int) * ((markedTowerLevelMappedOwnBits (levelFiniteRefinedEntry entry.1)).map
          (fun bit => observe (markedTowerLevelMappedSlotKey signature entry.1 bit))).sum)).sum := by
  rw [markedTowerLevelMappedSlot,weighted_table_coalesce_observation]
  unfold weightedTableObservation markedTowerLevelMappedSlotRaw
  rw [flat_map_weight_sum_integer]
  simp only [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry _
  exact sum_map_mul_left_integer _ _ _

theorem marked_tower_level_mapped_slot_ENTIRE_lookup (signature : LevelSlotSignature)
    (wanted : MarkedTowerLevelMappedSlotKey) :
    weightedTableLookup (markedTowerLevelMappedSlot signature) wanted =
      ((levelRefinedNativeReducedReturnSparseTable (signature.size - 1)
        (levelSlotRecursiveMarkBudget signature) (levelSlotRecursiveChildBudget signature) signature.absorbed).map
        (fun entry => (entry.2 : Int) * ((markedTowerLevelMappedOwnBits (levelFiniteRefinedEntry entry.1)).map
          (fun bit => if markedTowerLevelMappedSlotKey signature entry.1 bit = wanted then 1 else 0)).sum)).sum :=
  marked_tower_level_mapped_slot_ENTIRE_observation signature _

 theorem marked_tower_weighted_table_insert_ENTIRE_nonempty {K : Type u} [DecidableEq K]
    (entry : K × Int) (table : FiniteWeightedTable K) : weightedTableInsert entry table ≠ [] := by
  cases table with
  | nil => simp [weightedTableInsert]
  | cons first rest =>
    simp only [weightedTableInsert]
    split <;> simp

 theorem marked_tower_weighted_table_coalesce_ENTIRE_empty {K : Type u} [DecidableEq K]
    (table : FiniteWeightedTable K) : weightedTableCoalesce table = [] ↔ table = [] := by
  cases table with
  | nil => simp [weightedTableCoalesce]
  | cons first rest =>
    simp only [weightedTableCoalesce]
    exact iff_of_false (marked_tower_weighted_table_insert_ENTIRE_nonempty _ _) (by simp)

 theorem marked_tower_level_mapped_slot_ENTIRE_empty (signature : LevelSlotSignature) :
    markedTowerLevelMappedSlot signature = [] ↔
      levelRefinedNativeReducedReturnSparseTable (signature.size - 1)
        (levelSlotRecursiveMarkBudget signature) (levelSlotRecursiveChildBudget signature) signature.absorbed = [] := by
  rw [markedTowerLevelMappedSlot,marked_tower_weighted_table_coalesce_ENTIRE_empty]
  constructor
  · intro empty
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro entry member
    have row : (markedTowerLevelMappedSlotKey signature entry.1 true,(entry.2 : Int)) ∈
        markedTowerLevelMappedSlotRaw signature := by
      apply List.mem_flatMap.mpr
      exact ⟨entry,member,List.mem_map.mpr ⟨true,marked_tower_level_mapped_own_bits_ENTIRE_true _,rfl⟩⟩
    rw [empty] at row
    exact List.not_mem_nil row
  · intro empty
    simp [markedTowerLevelMappedSlotRaw,empty]

theorem marked_tower_level_sum_ENTIRE_zero {A : Type u} (xs : List A) (weight : A → Nat) :
    (xs.map weight).sum = 0 ↔ ∀ a ∈ xs, weight a = 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, Nat.add_eq_zero_iff]

/-- An empty actual mapped table annihilates EVERY genuine child key. -/
theorem marked_tower_level_mapped_slot_ENTIRE_empty_native_zero (signature : LevelSlotSignature)
    (empty : markedTowerLevelMappedSlot signature = []) (key : LevelSlotRecursiveKey signature) :
    levelRefinedNativeCoefficient (signature.size - 1) (levelSlotRecursiveMarkBudget signature)
      (levelSlotRecursiveChildBudget signature) signature.absorbed key = 0 := by
  have childEmpty := (marked_tower_level_mapped_slot_ENTIRE_empty signature).mp empty
  have total : levelRefinedNativeTotal (signature.size - 1) (levelSlotRecursiveMarkBudget signature)
      (levelSlotRecursiveChildBudget signature) signature.absorbed = 0 := by
    rw [← level_numeric_reduced_return_totals_equal,← level_refined_native_reduced_return_sparse_weight,childEmpty]
    rfl
  by_cases guard : levelSlotRecursiveMarkBudget signature + levelSlotRecursiveChildBudget signature + bitValue signature.absorbed ≤ signature.size - 1
  · rw [level_refined_native_total_valid _ _ _ _ guard] at total
    exact (marked_tower_level_sum_ENTIRE_zero _ _).mp total key
      ((levelFiniteRefinedKeyExecutableListing _ _).complete key)
  · exact level_refined_native_coefficient_invalid _ _ _ _ key guard


/-- Empty mapped children annihilate the genuine ALL-key convolution. -/
theorem marked_tower_level_mapped_slot_ENTIRE_empty_convolution {c bound chi : Nat}
    (signatures : Fin c → LevelSlotSignature) (freeCount : Nat) (present : Bool)
    (target : LevelFiniteRefinedKey bound chi) (i : Fin c)
    (empty : markedTowerLevelMappedSlot (signatures i) = []) :
    levelSlotRecursiveCoefficientConvolution signatures freeCount present target
      (fun j key => levelRefinedNativeCoefficient ((signatures j).size - 1)
        (levelSlotRecursiveMarkBudget (signatures j)) (levelSlotRecursiveChildBudget (signatures j))
        (signatures j).absorbed key) = 0 := by
  have product : ∀ word : ∀ j,LevelSlotRecursiveKey (signatures j),
      levelSlotRecursiveCoefficientProduct signatures
        (fun j key => levelRefinedNativeCoefficient ((signatures j).size - 1)
          (levelSlotRecursiveMarkBudget (signatures j)) (levelSlotRecursiveChildBudget (signatures j))
          (signatures j).absorbed key) word = 0 := by
    intro word
    apply list_product_zero_member
    exact List.mem_map.mpr ⟨i,(finListing c).complete i,
      marked_tower_level_mapped_slot_ENTIRE_empty_native_zero (signatures i) empty (word i)⟩
  unfold levelSlotRecursiveCoefficientConvolution
  simp only [product,Nat.zero_mul,sum_map_zero_weights,Nat.mul_zero]

/-- The source's empty-child test is applied at the step that appends a slot. -/
noncomputable def markedTowerLevelMappedPrunedDFS :
    Nat → Nat → Nat → Nat → Nat → Bool → Option LevelSlotSignature → List (List LevelSlotSignature)
  | 0,size,mu,chi,phi,present,_ => if mu = 0 ∧ chi = 0 ∧ size-bitValue present = phi then [[]] else []
  | left+1,size,mu,chi,phi,present,previous =>
      (markedTowerLevelLiteralSourceSteps size mu chi phi present previous).flatMap (fun signature =>
        if markedTowerLevelMappedSlot signature = [] then [] else
        (markedTowerLevelMappedPrunedDFS left (size-signature.size) (mu-signature.markCount)
          (chi-signature.childCount) (phi-levelSlotSignatureFiller signature)
          (markedTowerLevelRemainingReturn present signature.absorbed) (some signature)).map (fun rest => signature::rest))

def markedTowerLevelMappedWordGuard (rows : List LevelSlotSignature) : Bool :=
  rows.all (fun signature => decide (markedTowerLevelMappedSlot signature ≠ []))

/-- At EVERY prefix, production pruning retains exactly the complete words
    whose genuine mapped-child tables are all nonempty, with multiplicities. -/
theorem marked_tower_level_mapped_pruned_DFS_ENTIRE_filter
    (left size mu chi phi : Nat) (present : Bool) (previous : Option LevelSlotSignature) :
    markedTowerLevelMappedPrunedDFS left size mu chi phi present previous =
      (markedTowerLevelLiteralDescriptorDFS left size mu chi phi present previous).filter markedTowerLevelMappedWordGuard := by
  induction left generalizing size mu chi phi present previous with
  | zero =>
    simp only [markedTowerLevelMappedPrunedDFS,markedTowerLevelLiteralDescriptorDFS]
    split <;> simp [markedTowerLevelMappedWordGuard]
  | succ left ih =>
    rw [markedTowerLevelMappedPrunedDFS,markedTowerLevelLiteralDescriptorDFS,List.filter_flatMap]
    apply congrArg (fun f => (markedTowerLevelLiteralSourceSteps size mu chi phi present previous).flatMap f)
    funext signature
    by_cases empty : markedTowerLevelMappedSlot signature = []
    · simp [empty,List.filter_map,markedTowerLevelMappedWordGuard]
    · rw [ite_eq_right empty,ih,List.filter_map]
      have guard : (markedTowerLevelMappedWordGuard ∘ fun rest => signature::rest) =
          markedTowerLevelMappedWordGuard := by
        funext rest
        simp [markedTowerLevelMappedWordGuard,empty]
      rw [guard]

theorem marked_tower_level_literal_DFS_ENTIRE_length
    (left size mu chi phi : Nat) (present : Bool) (previous : Option LevelSlotSignature)
    (rows : List LevelSlotSignature)
    (visited : rows ∈ markedTowerLevelLiteralDescriptorDFS left size mu chi phi present previous) :
    rows.length = left := by
  induction left generalizing size mu chi phi present previous rows with
  | zero =>
    unfold markedTowerLevelLiteralDescriptorDFS at visited
    split at visited
    · simpa using visited
    · simp at visited
  | succ left ih =>
    obtain ⟨signature,_,row⟩ := List.mem_flatMap.mp visited
    obtain ⟨rest,member,rfl⟩ := List.mem_map.mp row
    simp only [List.length_cons,ih _ _ _ _ _ _ rest member]

theorem marked_tower_level_mapped_word_guard_ENTIRE_membership (rows : List LevelSlotSignature) :
    markedTowerLevelMappedWordGuard rows = true ↔ ∀ signature ∈ rows,markedTowerLevelMappedSlot signature ≠ [] := by
  simp [markedTowerLevelMappedWordGuard,List.all_eq_true]

section MappedPrunedOriginalCount
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (target : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children))

/-- Every discarded COMPLETE word has zero genuine graph multiplicity. -/
theorem marked_tower_level_mapped_pruned_word_ENTIRE_zero {c : Nat} (rows : List LevelSlotSignature)
    (length : rows.length = c) (rejected : markedTowerLevelMappedWordGuard rows ≠ true) :
    markedTowerLevelLiteralDFSWordWeight (h := h) (marks := marks) (ret := ret) listing target c rows = 0 := by
  have failure : ¬ ∀ signature ∈ rows,markedTowerLevelMappedSlot signature ≠ [] :=
    fun good => rejected ((marked_tower_level_mapped_word_guard_ENTIRE_membership rows).mpr good)
  obtain ⟨signature,empty⟩ := not_forall.mp failure
  obtain ⟨member,empty⟩ := not_imp.mp empty
  have empty : markedTowerLevelMappedSlot signature = [] := Classical.not_not.mp empty
  obtain ⟨i,bounded,same⟩ := List.mem_iff_getElem.mp member
  let slot : Fin c := ⟨i,by omega⟩
  have coordinate : markedTowerLevelLiteralWordArray c rows slot = signature := by
    simp only [markedTowerLevelLiteralWordArray,slot,List.getElem?_eq_getElem bounded,Option.getD_some,same]
  dsimp only [markedTowerLevelLiteralDFSWordWeight]
  have dead := marked_tower_level_mapped_slot_ENTIRE_empty_convolution
    (markedTowerLevelLiteralWordArray c rows)
    (levelSlotRecursiveFreeCount (listing.elements.length - 1) (markedTowerLevelLiteralWordArray c rows))
    (levelSlotRecursiveResidualReturn ret.isSome (markedTowerLevelLiteralWordArray c rows)) target slot
    (by rw [coordinate];exact empty)
  rw [dead,Nat.mul_zero]

noncomputable def markedTowerLevelMappedPrunedDFSNumerator (c : Nat) : Nat :=
  ((markedTowerLevelMappedPrunedDFS c (listing.elements.length - 1)
    (selectionSize listing.elements marks) (selectionSize listing.elements children)
    (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome none).map (fun rows =>
      (Factorial c / markedTowerLevelLiteralCounterFactor rows) *
        markedTowerLevelLiteralDFSWordWeight (h := h) (marks := marks) (ret := ret) listing target c rows)).sum

theorem marked_tower_level_mapped_pruned_DFS_ENTIRE_numerator (c : Nat) :
    markedTowerLevelMappedPrunedDFSNumerator (h := h) (marks := marks) (ret := ret) listing target c =
      markedTowerLevelLiteralDFSNumerator (h := h) (marks := marks) (ret := ret) listing target c := by
  unfold markedTowerLevelMappedPrunedDFSNumerator markedTowerLevelLiteralDFSNumerator
  rw [marked_tower_level_mapped_pruned_DFS_ENTIRE_filter]
  let xs := markedTowerLevelLiteralDescriptorDFS c (listing.elements.length - 1)
    (selectionSize listing.elements marks) (selectionSize listing.elements children)
    (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome none
  let weight := fun rows => (Factorial c / markedTowerLevelLiteralCounterFactor rows) *
    markedTowerLevelLiteralDFSWordWeight (h := h) (marks := marks) (ret := ret) listing target c rows
  have zero : ∀ rows ∈ xs,markedTowerLevelMappedWordGuard rows ≠ true → weight rows = 0 := by
    intro rows member rejected
    have length := marked_tower_level_literal_DFS_ENTIRE_length _ _ _ _ _ _ _ rows member
    simp only [weight,marked_tower_level_mapped_pruned_word_ENTIRE_zero listing target rows length rejected,Nat.mul_zero]
  change ((xs.filter markedTowerLevelMappedWordGuard).map weight).sum = (xs.map weight).sum
  have guard : markedTowerLevelMappedWordGuard = fun rows => decide (markedTowerLevelMappedWordGuard rows = true) := by
    funext rows
    cases markedTowerLevelMappedWordGuard rows <;> rfl
  rw [guard,filtered_weighted_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro rows member
  by_cases keep : markedTowerLevelMappedWordGuard rows = true
  · simp [keep]
  · simp [keep,zero rows member keep]

include colors in
/-- Actual empty-child pruning preserves the ENTIRE original stratum count
    and the exact factorial remainder, for every size and every FULL key. -/
theorem marked_tower_level_mapped_pruned_DFS_ENTIRE_original_graph_divmod (c : Nat) :
    markedTowerLevelMappedPrunedDFSNumerator (h := h) (marks := marks) (ret := ret) listing target c / Factorial c =
      finiteCardinality ⟨levelMarkedGraphConeStratumListing listing h (fun v => marks v ∨ children v) ret c
        (levelMarkedRefinedGraphSelection listing h marks children ret
          (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target))⟩ ∧
    markedTowerLevelMappedPrunedDFSNumerator (h := h) (marks := marks) (ret := ret) listing target c % Factorial c = 0 := by
  rw [marked_tower_level_mapped_pruned_DFS_ENTIRE_numerator listing target c]
  exact marked_tower_level_literal_DFS_ENTIRE_original_graph_divmod listing colors target c

noncomputable def markedTowerLevelMappedPrunedDFSCompleteCoefficient : Nat :=
  ((finListing (listing.elements.length - 1 + 1)).elements.map (fun c =>
    markedTowerLevelMappedPrunedDFSNumerator (h := h) (marks := marks) (ret := ret) listing target c.val / Factorial c.val)).sum

include colors in
theorem marked_tower_level_mapped_pruned_DFS_ENTIRE_original_graph_count :
    markedTowerLevelMappedPrunedDFSCompleteCoefficient (h := h) (marks := marks) (ret := ret) listing target =
      finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) ret)
        (levelMarkedRefinedGraphSelection listing h marks children ret
          (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target))⟩ := by
  have same : markedTowerLevelMappedPrunedDFSCompleteCoefficient (h := h) (marks := marks) (ret := ret) listing target =
      markedTowerLevelLiteralDFSCompleteCoefficient (h := h) (marks := marks) (ret := ret) listing target := by
    unfold markedTowerLevelMappedPrunedDFSCompleteCoefficient markedTowerLevelLiteralDFSCompleteCoefficient
    simp only [marked_tower_level_mapped_pruned_DFS_ENTIRE_numerator listing target]
  exact same.trans (marked_tower_level_literal_DFS_ENTIRE_original_graph_count listing colors target)

include colors in
theorem marked_tower_level_mapped_pruned_DFS_ENTIRE_original_native_coefficient :
    markedTowerLevelMappedPrunedDFSCompleteCoefficient (h := h) (marks := marks) (ret := ret) listing target =
      levelRefinedNativeCoefficient (listing.elements.length - 1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome target :=
  (marked_tower_level_mapped_pruned_DFS_ENTIRE_original_graph_count listing colors target).trans
    (level_marked_input_native_coefficient_count listing colors target)

end MappedPrunedOriginalCount

/-- Literal child `sub.items()` and own-bit loops on arbitrary physical query
    dimensions, before cartesian slot products and parent assembly. -/
def markedTowerLevelMappedInputSlot (size mu chi : Nat) (present rootChild : Bool) :
    FiniteWeightedTable MarkedTowerLevelMappedSlotKey :=
  weightedTableCoalesce ((levelRefinedNativeReducedReturnSparseTable size mu chi present).flatMap
    (fun entry => (markedTowerLevelMappedOwnBits (levelFiniteRefinedEntry entry.1)).map
      (fun bit => (markedTowerLevelMappedInputKey rootChild entry.1 bit,(entry.2 : Int)))))

theorem marked_tower_level_mapped_slot_ENTIRE_input (signature : LevelSlotSignature) :
    markedTowerLevelMappedSlot signature =
      markedTowerLevelMappedInputSlot (signature.size-1) (levelSlotRecursiveMarkBudget signature)
        (levelSlotRecursiveChildBudget signature) signature.absorbed (levelSlotRootChildFlag signature.rootColor) := rfl

/-- Sparse reduced child tables represent EVERY original graph, with its
    actual reduced root, histogram and remaining-shooter key. -/
theorem marked_tower_level_reduced_sparse_ENTIRE_original_graph_observation
    {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (observe : LevelFiniteRefinedKey (listing.elements.length-1) (selectionSize listing.elements children) → Int) :
    ((levelRefinedNativeReducedReturnSparseTable (listing.elements.length-1) (selectionSize listing.elements marks)
      (selectionSize listing.elements children) ret.isSome).map (fun entry => (entry.2 : Int)*observe entry.1)).sum =
      ((levelMarkedFlatGraphListing listing h (fun a => marks a ∨ children a) ret).elements.map
        (fun graph => observe (levelActualReducedReturnInputKey listing h children ret graph))).sum := by
  let graphs := levelMarkedFlatGraphListing listing h (fun a => marks a ∨ children a) ret
  let keys := levelFiniteRefinedKeyExecutableListing (listing.elements.length-1) (selectionSize listing.elements children)
  let fibers := levelReducedReturnInputFiberListing listing h (fun a => marks a ∨ children a) children ret
  let labels := levelReducedReturnInputCompleteLabels listing h (fun a => marks a ∨ children a) children ret
  have grouped := weighted_sum_relabel_integer graphs (sigmaListing keys fibers) labels
    (fun graph => observe (levelActualReducedReturnInputKey listing h children ret graph))
    (fun pair => observe pair.1) (fun _ => rfl)
  have exactFibers : ((sigmaListing keys fibers).elements.map (fun pair => observe pair.1)).sum =
      (keys.elements.map (fun key => (levelRefinedNativeReducedReturnCoefficient
        (listing.elements.length-1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome key : Int)*observe key)).sum := by
    rw [weighted_sigma_sum_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro key _
    change (((fibers key).elements.map (fun _ => observe key)).sum) = _
    rw [finite_listing_constant_integer]
    change observe key * (finiteCardinality ⟨fibers key⟩ : Int) = _
    rw [level_reduced_return_input_fiber_native_count listing colors indexing,Int.mul_comm]
  have complete : ((levelRefinedNativeReducedReturnTable (listing.elements.length-1) (selectionSize listing.elements marks)
      (selectionSize listing.elements children) ret.isSome).map (fun entry => (entry.2 : Int)*observe entry.1)).sum =
      (graphs.elements.map (fun graph => observe (levelActualReducedReturnInputKey listing h children ret graph))).sum := by
    rw [levelRefinedNativeReducedReturnTable,List.map_map]
    change (keys.elements.map (fun key => (levelRefinedNativeReducedReturnCoefficient
        (listing.elements.length-1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome key : Int)*observe key)).sum = _
    exact exactFibers.symm.trans grouped.symm
  refine Eq.trans ?_ complete
  rw [levelRefinedNativeReducedReturnSparseTable,filtered_weighted_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry _
  by_cases nonzero : entry.2 ≠ 0
  · simp [nonzero]
  · have zero : entry.2 = 0 := Classical.not_not.mp nonzero
    simp [zero]

/-- The actual mapped-slot update, including the distinct child/root return
    treatment, is the projection of the ENTIRE original graph/own-bit stock. -/
theorem marked_tower_level_mapped_input_slot_ENTIRE_original_graph_observation
    {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (rootChild : Bool) (observe : MarkedTowerLevelMappedSlotKey → Int) :
    weightedTableObservation (markedTowerLevelMappedInputSlot (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome rootChild) observe =
      ((levelMarkedFlatGraphListing listing h (fun a => marks a ∨ children a) ret).elements.map (fun graph =>
        let key := levelActualReducedReturnInputKey listing h children ret graph
        ((markedTowerLevelMappedOwnBits (levelFiniteRefinedEntry key)).map
          (fun bit => observe (markedTowerLevelMappedInputKey rootChild key bit))).sum)).sum := by
  rw [markedTowerLevelMappedInputSlot,weighted_table_coalesce_observation]
  unfold weightedTableObservation
  rw [flat_map_weight_sum_integer]
  have loops : ((levelRefinedNativeReducedReturnSparseTable (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome).map
      (fun entry => (((markedTowerLevelMappedOwnBits (levelFiniteRefinedEntry entry.1)).map
        (fun bit => (markedTowerLevelMappedInputKey rootChild entry.1 bit,(entry.2 : Int)))).map
        (fun row => row.2*observe row.1)).sum)).sum =
      ((levelRefinedNativeReducedReturnSparseTable (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome).map
      (fun entry => (entry.2 : Int)*((markedTowerLevelMappedOwnBits (levelFiniteRefinedEntry entry.1)).map
        (fun bit => observe (markedTowerLevelMappedInputKey rootChild entry.1 bit))).sum)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro entry _
    rw [List.map_map]
    exact sum_map_mul_left_integer _ _ _
  exact loops.trans (marked_tower_level_reduced_sparse_ENTIRE_original_graph_observation listing colors indexing
    (fun key => ((markedTowerLevelMappedOwnBits (levelFiniteRefinedEntry key)).map
      (fun bit => observe (markedTowerLevelMappedInputKey rootChild key bit))).sum))

end ReducibleFlow.Formal

/-! Literal mapped-slot cartesian execution and its entire physical returned-child population. -/

namespace ReducibleFlow.Formal
open Classical
universe u

/-- Literal `sorted(tgs+tga), qa+qa2` update of the level slot product. -/
def markedTowerLevelMappedProductKey (first second : MarkedTowerLevelMappedSlotKey) :
    MarkedTowerLevelMappedSlotKey :=
  ((first.1 ++ second.1).mergeSort (fun a b =>
    decide (a.1 < b.1 ∨ a.1 = b.1 ∧ bitValue a.2 ≤ bitValue b.2)), first.2 + second.2)

/-- One full cartesian dictionary step, with the source's coefficient product. -/
def markedTowerLevelMappedProductStep (stock slot : FiniteWeightedTable MarkedTowerLevelMappedSlotKey) :
    FiniteWeightedTable MarkedTowerLevelMappedSlotKey :=
  weightedTableCoalesce (weightedTableBind stock (fun first =>
    slot.map (fun second => (markedTowerLevelMappedProductKey first second.1,second.2))))

def markedTowerLevelMappedProductRun (stock : FiniteWeightedTable MarkedTowerLevelMappedSlotKey)
    (slots : List (FiniteWeightedTable MarkedTowerLevelMappedSlotKey)) :
    FiniteWeightedTable MarkedTowerLevelMappedSlotKey :=
  slots.foldl markedTowerLevelMappedProductStep stock

def markedTowerLevelMappedProductWord {c : Nat} (seedKey : MarkedTowerLevelMappedSlotKey)
    (word : Fin c → MarkedTowerLevelMappedSlotKey) : MarkedTowerLevelMappedSlotKey :=
  (List.ofFn word).foldl markedTowerLevelMappedProductKey seedKey

theorem marked_tower_level_mapped_product_step_ENTIRE_observation
    (stock slot : FiniteWeightedTable MarkedTowerLevelMappedSlotKey)
    (observe : MarkedTowerLevelMappedSlotKey → Int) :
    weightedTableObservation (markedTowerLevelMappedProductStep stock slot) observe =
      weightedTableObservation stock (fun first => weightedTableObservation slot
        (fun second => observe (markedTowerLevelMappedProductKey first second))) := by
  rw [markedTowerLevelMappedProductStep,weighted_table_coalesce_observation,weighted_table_bind_observation]
  unfold weightedTableObservation
  simp only [List.map_map,Function.comp_def]

/-- The finite independent choice stock includes empty fibers. -/
def markedTowerLevelMappedProductHeadLabels (c : Nat) (B : Fin (c+1) → Type u) :
    LabelIso (∀ i,B i) (B 0 × (∀ i : Fin c,B i.succ)) where
  forward f := (f 0,fun i => f i.succ)
  backward pair := Fin.cases pair.1 pair.2
  left_inverse f := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inverse pair := by
    apply Prod.ext
    · rfl
    · funext i; rfl

theorem marked_tower_level_mapped_product_ENTIRE_head_sum (c : Nat) (B : Fin (c+1) → Type u)
    (fibers : ∀ i,FiniteListing (B i)) (weight : (∀ i,B i) → Int) :
    ((generalPiListing (finListing (c+1)) fibers).elements.map weight).sum =
      ((fibers 0).elements.map (fun first =>
        ((generalPiListing (finListing c) (fun i => fibers i.succ)).elements.map
          (fun rest => weight (Fin.cases first rest))).sum)).sum := by
  let iso := (markedTowerLevelMappedProductHeadLabels c B).symm
  have reindex := weighted_sum_relabel_integer
    (productListing (fibers 0) (generalPiListing (finListing c) (fun i => fibers i.succ)))
    (generalPiListing (finListing (c+1)) fibers) iso
    (fun pair => weight (Fin.cases pair.1 pair.2)) weight (fun _ => rfl)
  exact reindex.symm.trans (weighted_product_sum_integer _ _ _)

/-- Replacing each literal slot dictionary by its complete physical choice
    population preserves EVERY observation of the complete cartesian product. -/
theorem marked_tower_level_mapped_product_run_ENTIRE_choice_observation
    (c : Nat) (B : Fin c → Type u) (choices : ∀ i,FiniteListing (B i))
    (project : ∀ i,B i → MarkedTowerLevelMappedSlotKey)
    (tables : Fin c → FiniteWeightedTable MarkedTowerLevelMappedSlotKey)
    (complete : ∀ i observe, weightedTableObservation (tables i) observe =
      ((choices i).elements.map (fun a => observe (project i a))).sum)
    (stock : FiniteWeightedTable MarkedTowerLevelMappedSlotKey)
    (observe : MarkedTowerLevelMappedSlotKey → Int) :
    weightedTableObservation (markedTowerLevelMappedProductRun stock (List.ofFn tables)) observe =
      weightedTableObservation stock (fun seedKey =>
        ((generalPiListing (finListing c) choices).elements.map (fun word =>
          observe (markedTowerLevelMappedProductWord seedKey (fun i => project i (word i))))).sum) := by
  induction c generalizing stock with
  | zero =>
    have one : finiteCardinality ⟨generalPiListing (finListing 0) choices⟩ = 1 := by
      rw [cardinality_pi_general (finListing 0) (fun i => ⟨choices i⟩)]
      rfl
    change weightedTableObservation stock observe = _
    apply weighted_table_observation_congr
    intro seedKey
    simp only [markedTowerLevelMappedProductWord,List.ofFn_zero,List.foldl_nil]
    rw [finite_listing_constant_integer,one]
    simp
  | succ c ih =>
    rw [List.ofFn_succ]
    change weightedTableObservation (markedTowerLevelMappedProductRun
      (markedTowerLevelMappedProductStep stock (tables 0)) (List.ofFn (fun i => tables i.succ))) observe = _
    rw [ih (fun i => B i.succ) (fun i => choices i.succ) (fun i => project i.succ)
      (fun i => tables i.succ) (fun i => complete i.succ) (markedTowerLevelMappedProductStep stock (tables 0))]
    rw [marked_tower_level_mapped_product_step_ENTIRE_observation]
    apply weighted_table_observation_congr
    intro seedKey
    rw [complete 0,marked_tower_level_mapped_product_ENTIRE_head_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro first _
    apply congrArg List.sum
    apply List.map_congr_left
    intro rest _
    congr 1
    simp only [markedTowerLevelMappedProductWord,List.ofFn_succ,List.foldl_cons,Fin.cases_zero,Fin.cases_succ]

def markedTowerLevelMappedProduct {c : Nat}
    (tables : Fin c → FiniteWeightedTable MarkedTowerLevelMappedSlotKey) :
    FiniteWeightedTable MarkedTowerLevelMappedSlotKey :=
  markedTowerLevelMappedProductRun [(([],0),1)] (List.ofFn tables)

theorem marked_tower_level_mapped_product_ENTIRE_choice_observation
    {c : Nat} (B : Fin c → Type u) (choices : ∀ i,FiniteListing (B i))
    (project : ∀ i,B i → MarkedTowerLevelMappedSlotKey)
    (tables : Fin c → FiniteWeightedTable MarkedTowerLevelMappedSlotKey)
    (complete : ∀ i observe, weightedTableObservation (tables i) observe =
      ((choices i).elements.map (fun a => observe (project i a))).sum)
    (observe : MarkedTowerLevelMappedSlotKey → Int) :
    weightedTableObservation (markedTowerLevelMappedProduct tables) observe =
      ((generalPiListing (finListing c) choices).elements.map (fun word =>
        observe (markedTowerLevelMappedProductWord ([],0) (fun i => project i (word i))))).sum := by
  exact (marked_tower_level_mapped_product_run_ENTIRE_choice_observation c B choices project tables complete
    [(([],0),1)] observe).trans (by simp [weightedTableObservation])

theorem marked_tower_level_mapped_own_bits_ENTIRE_choice_sum (entry : Nat × Bool)
    (observe : Bool → Int) :
    ((subtypeListing boolListing (fun bit => entry.1-bitValue entry.2=0 → bit=true)).elements.map
      (fun bit => observe bit.val)).sum = ((markedTowerLevelMappedOwnBits entry).map observe).sum := by
  rw [weighted_subtype_sum_integer]
  by_cases zero : entry.1-bitValue entry.2=0 <;>
    simp [boolListing,markedTowerLevelMappedOwnBits,zero]

/-- Independently chosen original returned graph and its permitted own bit.
    The graph supplies the reduced key; no desired output grammar is assumed. -/
abbrev MarkedTowerLevelPhysicalMappedChoice {V : Type u} (listing : FiniteListing V)
    (h : V) (marks children : V → Prop) (ret : Option V) :=
  Sigma (fun graph : LevelMarkedFlatGraph V h (fun a => marks a ∨ children a) ret =>
    {bit : Bool // (levelFiniteRefinedEntry (levelActualReducedReturnInputKey listing h children ret graph)).1 -
      bitValue (levelFiniteRefinedEntry (levelActualReducedReturnInputKey listing h children ret graph)).2=0 → bit=true})

noncomputable def markedTowerLevelPhysicalMappedChoiceListing {V : Type u} (listing : FiniteListing V)
    (h : V) (marks children : V → Prop) (ret : Option V) :
    FiniteListing (MarkedTowerLevelPhysicalMappedChoice listing h marks children ret) :=
  sigmaListing (levelMarkedFlatGraphListing listing h (fun a => marks a ∨ children a) ret)
    (fun graph => subtypeListing boolListing (fun bit =>
      (levelFiniteRefinedEntry (levelActualReducedReturnInputKey listing h children ret graph)).1 -
      bitValue (levelFiniteRefinedEntry (levelActualReducedReturnInputKey listing h children ret graph)).2=0 → bit=true))

noncomputable def markedTowerLevelPhysicalMappedProjection {V : Type u} (listing : FiniteListing V)
    (h : V) (marks children : V → Prop) (ret : Option V) (rootChild : Bool)
    (choice : MarkedTowerLevelPhysicalMappedChoice listing h marks children ret) : MarkedTowerLevelMappedSlotKey :=
  markedTowerLevelMappedInputKey rootChild (levelActualReducedReturnInputKey listing h children ret choice.1) choice.2.val

theorem marked_tower_level_mapped_input_slot_ENTIRE_physical_choice_observation
    {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (rootChild : Bool) (observe : MarkedTowerLevelMappedSlotKey → Int) :
    weightedTableObservation (markedTowerLevelMappedInputSlot (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome rootChild) observe =
      ((markedTowerLevelPhysicalMappedChoiceListing listing h marks children ret).elements.map
        (fun choice => observe (markedTowerLevelPhysicalMappedProjection listing h marks children ret rootChild choice))).sum := by
  rw [marked_tower_level_mapped_input_slot_ENTIRE_original_graph_observation listing colors
    (levelListedChildIndexLabels listing children)]
  rw [markedTowerLevelPhysicalMappedChoiceListing,weighted_sigma_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  exact (marked_tower_level_mapped_own_bits_ENTIRE_choice_sum
    (levelFiniteRefinedEntry (levelActualReducedReturnInputKey listing h children ret graph))
    (fun bit => observe (markedTowerLevelMappedInputKey rootChild
      (levelActualReducedReturnInputKey listing h children ret graph) bit))).symm

/-- All physical children are independent BEFORE parent compatibility is
    tested. This is exactly the literal cartesian `slotprod` dictionary. -/
theorem marked_tower_level_mapped_product_ENTIRE_original_physical_observation
    {c : Nat} (V : Fin c → Type u) (listing : ∀ i,FiniteListing (V i))
    (h : ∀ i,V i) (marks children : ∀ i,V i → Prop) (ret : ∀ i,Option (V i))
    (colors : ∀ i,LevelSlotColorSpec (h i) (marks i) (children i) (ret i))
    (rootChild : Fin c → Bool) (observe : MarkedTowerLevelMappedSlotKey → Int) :
    weightedTableObservation (markedTowerLevelMappedProduct (fun i =>
      markedTowerLevelMappedInputSlot ((listing i).elements.length-1)
        (selectionSize (listing i).elements (marks i)) (selectionSize (listing i).elements (children i))
        (ret i).isSome (rootChild i))) observe =
      ((generalPiListing (finListing c) (fun i =>
        markedTowerLevelPhysicalMappedChoiceListing (listing i) (h i) (marks i) (children i) (ret i))).elements.map
          (fun word => observe (markedTowerLevelMappedProductWord ([],0) (fun i =>
            markedTowerLevelPhysicalMappedProjection (listing i) (h i) (marks i) (children i) (ret i)
              (rootChild i) (word i))))).sum := by
  exact marked_tower_level_mapped_product_ENTIRE_choice_observation _ _ _ _
    (fun i => marked_tower_level_mapped_input_slot_ENTIRE_physical_choice_observation (listing i) (colors i) (rootChild i)) observe

/-- EVERY output coefficient counts its entire physical graph/own-bit fiber,
    including coinciding sorted child words and all their multiplicities. -/
theorem marked_tower_level_mapped_product_ENTIRE_original_physical_coefficient
    {c : Nat} (V : Fin c → Type u) (listing : ∀ i,FiniteListing (V i))
    (h : ∀ i,V i) (marks children : ∀ i,V i → Prop) (ret : ∀ i,Option (V i))
    (colors : ∀ i,LevelSlotColorSpec (h i) (marks i) (children i) (ret i))
    (rootChild : Fin c → Bool) (wanted : MarkedTowerLevelMappedSlotKey) :
    weightedTableLookup (markedTowerLevelMappedProduct (fun i =>
      markedTowerLevelMappedInputSlot ((listing i).elements.length-1)
        (selectionSize (listing i).elements (marks i)) (selectionSize (listing i).elements (children i))
        (ret i).isSome (rootChild i))) wanted =
      (finiteCardinality ⟨subtypeListing (generalPiListing (finListing c) (fun i =>
        markedTowerLevelPhysicalMappedChoiceListing (listing i) (h i) (marks i) (children i) (ret i)))
        (fun word => markedTowerLevelMappedProductWord ([],0) (fun i =>
          markedTowerLevelPhysicalMappedProjection (listing i) (h i) (marks i) (children i) (ret i)
            (rootChild i) (word i))=wanted)⟩ : Int) := by
  have counted := finite_listing_ones_integer (subtypeListing (generalPiListing (finListing c) (fun i =>
        markedTowerLevelPhysicalMappedChoiceListing (listing i) (h i) (marks i) (children i) (ret i)))
        (fun word => markedTowerLevelMappedProductWord ([],0) (fun i =>
          markedTowerLevelPhysicalMappedProjection (listing i) (h i) (marks i) (children i) (ret i)
            (rootChild i) (word i))=wanted))
  have filtered := weighted_subtype_sum_integer (generalPiListing (finListing c) (fun i =>
        markedTowerLevelPhysicalMappedChoiceListing (listing i) (h i) (marks i) (children i) (ret i)))
        (fun word => markedTowerLevelMappedProductWord ([],0) (fun i =>
          markedTowerLevelPhysicalMappedProjection (listing i) (h i) (marks i) (children i) (ret i)
            (rootChild i) (word i))=wanted) (fun _ => (1 : Int))
  exact (marked_tower_level_mapped_product_ENTIRE_original_physical_observation V listing h marks children ret colors
    rootChild (fun key => if key=wanted then 1 else 0)).trans (filtered.symm.trans counted)

section AllocatedMappedProduct
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
variable (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)

/-- The actual returned children on independently allocated physical parent
    cells, with their own original graphs and graph-derived own-bit choices. -/
abbrev MarkedTowerLevelAllocatedMappedChoice (allocation : LevelColoredSlotArray h marks children ret c)
    (i : Fin c) :=
  MarkedTowerLevelPhysicalMappedChoice (levelPartialFiberListing listing (levelRecursiveAllocationIndexed colors allocation).val.partition (levelRecursiveAllocationRoot colors allocation i))
    (levelPartialFiberRoot (levelRecursiveAllocationIndexed colors allocation).val.partition (levelRecursiveAllocationRoot colors allocation i))
    (fun vertex => marks vertex.val ∧ vertex ≠ (levelPartialFiberRoot (levelRecursiveAllocationIndexed colors allocation).val.partition (levelRecursiveAllocationRoot colors allocation i)))
    (fun vertex => children vertex.val ∧ vertex ≠ (levelPartialFiberRoot (levelRecursiveAllocationIndexed colors allocation).val.partition (levelRecursiveAllocationRoot colors allocation i)))
    (levelPartialContentReturn (levelRecursiveAllocationIndexed colors allocation).val.partition ret (levelRecursiveAllocationRoot colors allocation i))

noncomputable def markedTowerLevelAllocatedMappedChoiceListing
    (allocation : LevelColoredSlotArray h marks children ret c) (i : Fin c) :
    FiniteListing (MarkedTowerLevelAllocatedMappedChoice listing colors allocation i) :=
  markedTowerLevelPhysicalMappedChoiceListing (levelPartialFiberListing listing (levelRecursiveAllocationIndexed colors allocation).val.partition (levelRecursiveAllocationRoot colors allocation i))
    (levelPartialFiberRoot (levelRecursiveAllocationIndexed colors allocation).val.partition (levelRecursiveAllocationRoot colors allocation i))
    (fun vertex => marks vertex.val ∧ vertex ≠ (levelPartialFiberRoot (levelRecursiveAllocationIndexed colors allocation).val.partition (levelRecursiveAllocationRoot colors allocation i)))
    (fun vertex => children vertex.val ∧ vertex ≠ (levelPartialFiberRoot (levelRecursiveAllocationIndexed colors allocation).val.partition (levelRecursiveAllocationRoot colors allocation i)))
    (levelPartialContentReturn (levelRecursiveAllocationIndexed colors allocation).val.partition ret (levelRecursiveAllocationRoot colors allocation i))

noncomputable def markedTowerLevelAllocatedMappedProjection
    (allocation : LevelColoredSlotArray h marks children ret c) (i : Fin c)
    (choice : MarkedTowerLevelAllocatedMappedChoice listing colors allocation i) : MarkedTowerLevelMappedSlotKey :=
  markedTowerLevelPhysicalMappedProjection (levelPartialFiberListing listing (levelRecursiveAllocationIndexed colors allocation).val.partition (levelRecursiveAllocationRoot colors allocation i))
    (levelPartialFiberRoot (levelRecursiveAllocationIndexed colors allocation).val.partition (levelRecursiveAllocationRoot colors allocation i))
    (fun vertex => marks vertex.val ∧ vertex ≠ (levelPartialFiberRoot (levelRecursiveAllocationIndexed colors allocation).val.partition (levelRecursiveAllocationRoot colors allocation i)))
    (fun vertex => children vertex.val ∧ vertex ≠ (levelPartialFiberRoot (levelRecursiveAllocationIndexed colors allocation).val.partition (levelRecursiveAllocationRoot colors allocation i)))
    (levelPartialContentReturn (levelRecursiveAllocationIndexed colors allocation).val.partition ret (levelRecursiveAllocationRoot colors allocation i))
    (decide (children (levelRecursiveAllocationRoot colors allocation i).val)) choice

/-- Each numeric child query has the EXACT physical cell size, root-removed
    color budgets, actual parent return, and actual entry child-color flag. -/
theorem marked_tower_level_mapped_slot_ENTIRE_allocated_choice_observation
    (signatures : Fin c → LevelSlotSignature)
    (allocation : LevelSignatureAllocationStratum listing h marks children ret c signatures)
    (i : Fin c) (observe : MarkedTowerLevelMappedSlotKey → Int) :
    weightedTableObservation (markedTowerLevelMappedSlot (signatures i)) observe =
      ((markedTowerLevelAllocatedMappedChoiceListing listing colors allocation.val i).elements.map
        (fun choice => observe (markedTowerLevelAllocatedMappedProjection listing colors allocation.val i choice))).sum := by
  have physical := marked_tower_level_mapped_input_slot_ENTIRE_physical_choice_observation
    (levelPartialFiberListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition (levelRecursiveAllocationRoot colors allocation.val i))
    (level_recursive_allocation_input_colors colors allocation.val i)
    (decide (children (levelRecursiveAllocationRoot colors allocation.val i).val)) observe
  have coordinates :
      ((levelPartialFiberListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition (levelRecursiveAllocationRoot colors allocation.val i)).elements.length-1,
        selectionSize (levelPartialFiberListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition (levelRecursiveAllocationRoot colors allocation.val i)).elements
          (fun vertex => marks vertex.val ∧ vertex ≠ (levelPartialFiberRoot (levelRecursiveAllocationIndexed colors allocation.val).val.partition (levelRecursiveAllocationRoot colors allocation.val i))),
        selectionSize (levelPartialFiberListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition (levelRecursiveAllocationRoot colors allocation.val i)).elements
          (fun vertex => children vertex.val ∧ vertex ≠ (levelPartialFiberRoot (levelRecursiveAllocationIndexed colors allocation.val).val.partition (levelRecursiveAllocationRoot colors allocation.val i))),
        (levelPartialContentReturn (levelRecursiveAllocationIndexed colors allocation.val).val.partition ret (levelRecursiveAllocationRoot colors allocation.val i)).isSome,
        decide (children (levelRecursiveAllocationRoot colors allocation.val i).val)) =
      ((signatures i).size-1,levelSlotRecursiveMarkBudget (signatures i),
        levelSlotRecursiveChildBudget (signatures i),(signatures i).absorbed,
        levelSlotRootChildFlag (signatures i).rootColor) :=
    Prod.ext (congrArg (fun size => size-1) (level_recursive_signature_fiber_size listing colors signatures allocation i))
      (Prod.ext (level_recursive_signature_actual_mark_budget listing colors signatures allocation i)
        (Prod.ext (level_recursive_signature_actual_child_budget listing colors signatures allocation i)
          (Prod.ext (level_recursive_signature_return_flag listing colors signatures allocation i)
            (level_recursive_signature_child_flag listing colors signatures allocation i))))
  have query := congrArg (fun coordinates : Nat × Nat × Nat × Bool × Bool =>
    markedTowerLevelMappedInputSlot coordinates.1 coordinates.2.1 coordinates.2.2.1
      coordinates.2.2.2.1 coordinates.2.2.2.2) coordinates
  rw [query] at physical
  exact physical

/-- The ENTIRE literal cartesian mapped-slot product equals the actual
    independent physical child/own-bit population on EACH original allocation. -/
theorem marked_tower_level_mapped_product_ENTIRE_allocated_choice_observation
    (signatures : Fin c → LevelSlotSignature)
    (allocation : LevelSignatureAllocationStratum listing h marks children ret c signatures)
    (observe : MarkedTowerLevelMappedSlotKey → Int) :
    weightedTableObservation (markedTowerLevelMappedProduct (fun i => markedTowerLevelMappedSlot (signatures i))) observe =
      ((generalPiListing (finListing c) (fun i =>
        markedTowerLevelAllocatedMappedChoiceListing listing colors allocation.val i)).elements.map
          (fun word => observe (markedTowerLevelMappedProductWord ([],0) (fun i =>
            markedTowerLevelAllocatedMappedProjection listing colors allocation.val i (word i))))).sum := by
  exact marked_tower_level_mapped_product_ENTIRE_choice_observation _ _ _ _
    (marked_tower_level_mapped_slot_ENTIRE_allocated_choice_observation listing colors signatures allocation) observe

/-- All-order coefficient counts retain the literal sorted words and qbar,
    every physical return/entry/color pin and all coinciding-key multiplicities. -/
theorem marked_tower_level_mapped_product_ENTIRE_allocated_choice_coefficient
    (signatures : Fin c → LevelSlotSignature)
    (allocation : LevelSignatureAllocationStratum listing h marks children ret c signatures)
    (wanted : MarkedTowerLevelMappedSlotKey) :
    weightedTableLookup (markedTowerLevelMappedProduct (fun i => markedTowerLevelMappedSlot (signatures i))) wanted =
      (finiteCardinality ⟨subtypeListing (generalPiListing (finListing c) (fun i =>
        markedTowerLevelAllocatedMappedChoiceListing listing colors allocation.val i))
        (fun word => markedTowerLevelMappedProductWord ([],0) (fun i =>
          markedTowerLevelAllocatedMappedProjection listing colors allocation.val i (word i))=wanted)⟩ : Int) := by
  have filtered := weighted_subtype_sum_integer (generalPiListing (finListing c) (fun i =>
      markedTowerLevelAllocatedMappedChoiceListing listing colors allocation.val i))
      (fun word => markedTowerLevelMappedProductWord ([],0) (fun i =>
        markedTowerLevelAllocatedMappedProjection listing colors allocation.val i (word i))=wanted) (fun _ => (1 : Int))
  exact (marked_tower_level_mapped_product_ENTIRE_allocated_choice_observation listing colors signatures allocation
    (fun key => if key=wanted then 1 else 0)).trans (filtered.symm.trans (finite_listing_ones_integer _))

end AllocatedMappedProduct

/-- Sorting the literal expanded child word preserves EVERY native histogram
    coordinate, including degrees outside the child's finite support. -/
theorem marked_tower_level_literal_child_word_ENTIRE_histogram {bound chi : Nat}
    (key : LevelFiniteRefinedKey bound chi) (tag : Nat × Bool) :
    (markedTowerLevelLiteralChildWord key).count tag = levelFiniteRefinedHistogram key tag := by
  unfold markedTowerLevelLiteralChildWord
  rw [(List.mergeSort_perm _ _).count_eq tag,List.count_flatMap]
  by_cases inside : tag.1 ≤ bound
  · let chosen : LevelBoundedDegreeShot bound := (⟨tag.1,by omega⟩,tag.2)
    have rows : ∀ a : LevelBoundedDegreeShot bound,
        (List.replicate (key.2.1 a).val (a.1.val,a.2)).count tag =
          if a=chosen then (key.2.1 chosen).val else 0 := by
      intro a
      by_cases same : a=chosen
      · subst a
        simp [chosen]
      · have different : (a.1.val,a.2)≠tag := by
          intro equal
          apply same
          apply Prod.ext
          · exact Fin.ext (congrArg (fun pair : Nat × Bool => pair.1) equal)
          · exact congrArg (fun pair : Nat × Bool => pair.2) equal
        simp [List.count_replicate,different,same]
    simp only [Function.comp_def,rows]
    rw [sum_map_single_weight (levelBoundedDegreeShotListing bound).nodup chosen
      ((levelBoundedDegreeShotListing bound).complete chosen)]
    exact (level_finite_refined_histogram_at key chosen).symm
  · have rows : ∀ a : LevelBoundedDegreeShot bound,
        (List.replicate (key.2.1 a).val (a.1.val,a.2)).count tag=0 := by
      intro a
      have different : (a.1.val,a.2)≠tag := by
        intro equal
        have degree := congrArg Prod.fst equal
        have capped := a.1.isLt
        omega
      simp [List.count_replicate,different]
    simp only [Function.comp_def,rows,sum_map_zero_weights]
    exact (level_finite_refined_histogram_outside key tag (by omega)).symm

theorem marked_tower_level_mapped_input_key_ENTIRE_histogram {bound chi : Nat}
    (rootChild : Bool) (key : LevelFiniteRefinedKey bound chi) (bit : Bool) (tag : Nat × Bool) :
    (markedTowerLevelMappedInputKey rootChild key bit).1.count tag =
      levelFiniteRefinedHistogram key tag + bitValue (decide
        (rootChild=true ∧ levelRecursiveArithmeticRootKey (levelFiniteRefinedEntry key) bit=tag)) := by
  cases rootChild with
  | false => simp [markedTowerLevelMappedInputKey,marked_tower_level_literal_child_word_ENTIRE_histogram,bitValue]
  | true =>
    change ((markedTowerLevelLiteralChildWord key ++
      [levelRecursiveArithmeticRootKey (levelFiniteRefinedEntry key) bit]).count tag) = _
    rw [List.count_append,marked_tower_level_literal_child_word_ENTIRE_histogram]
    by_cases same : levelRecursiveArithmeticRootKey (levelFiniteRefinedEntry key) bit=tag <;>
      simp [same,bitValue]

theorem marked_tower_level_mapped_input_key_ENTIRE_qbar {bound chi : Nat}
    (rootChild : Bool) (key : LevelFiniteRefinedKey bound chi) (bit : Bool) :
    (markedTowerLevelMappedInputKey rootChild key bit).2 =
      levelFiniteRefinedReturn key + if rootChild then 0 else bitValue (levelFiniteRefinedEntry key).2 := by
  cases rootChild <;> simp [markedTowerLevelMappedInputKey,levelFiniteRefinedReturn,levelFiniteRefinedEntry]

/-- Successive sorting retains ALL literal child multiplicities. -/
theorem marked_tower_level_mapped_product_word_ENTIRE_histogram {c : Nat}
    (seedKey : MarkedTowerLevelMappedSlotKey) (word : Fin c → MarkedTowerLevelMappedSlotKey) (tag : Nat × Bool) :
    (markedTowerLevelMappedProductWord seedKey word).1.count tag =
      seedKey.1.count tag + (List.ofFn (fun i => (word i).1.count tag)).sum := by
  induction c generalizing seedKey with
  | zero => simp [markedTowerLevelMappedProductWord]
  | succ c ih =>
    change ((List.ofFn word).foldl markedTowerLevelMappedProductKey seedKey).1.count tag = _
    rw [List.ofFn_succ,List.foldl_cons]
    change (markedTowerLevelMappedProductWord (markedTowerLevelMappedProductKey seedKey (word 0))
      (fun i => word i.succ)).1.count tag = _
    rw [ih]
    change (((seedKey.1 ++ (word 0).1).mergeSort _).count tag) + _ = _
    rw [(List.mergeSort_perm _ _).count_eq tag,List.count_append,List.ofFn_succ,List.sum_cons]
    omega

/-- The literal qbar additions include every chosen child exactly once. -/
theorem marked_tower_level_mapped_product_word_ENTIRE_qbar {c : Nat}
    (seedKey : MarkedTowerLevelMappedSlotKey) (word : Fin c → MarkedTowerLevelMappedSlotKey) :
    (markedTowerLevelMappedProductWord seedKey word).2 =
      seedKey.2 + (List.ofFn (fun i => (word i).2)).sum := by
  induction c generalizing seedKey with
  | zero => simp [markedTowerLevelMappedProductWord]
  | succ c ih =>
    change ((List.ofFn word).foldl markedTowerLevelMappedProductKey seedKey).2 = _
    rw [List.ofFn_succ,List.foldl_cons]
    change (markedTowerLevelMappedProductWord (markedTowerLevelMappedProductKey seedKey (word 0))
      (fun i => word i.succ)).2 = _
    rw [ih]
    change seedKey.2 + (word 0).2 + _ = _
    rw [List.ofFn_succ,List.sum_cons]
    omega

/-- The ENTIRE sorted cartesian child word is precisely the native arithmetic
    histogram; the child-entry return flag is retained in its added root tag. -/
theorem marked_tower_level_mapped_product_word_ENTIRE_native_histogram
    {c : Nat} (dimensions childBudgets : Fin c → Nat) (rootChild own : Fin c → Bool)
    (keys : ∀ i,LevelFiniteRefinedKey (dimensions i) (childBudgets i)) (tag : Nat × Bool) :
    (markedTowerLevelMappedProductWord ([],0) (fun i =>
      markedTowerLevelMappedInputKey (rootChild i) (keys i) (own i))).1.count tag =
      levelRecursiveArithmeticChildren (finListing c).elements rootChild
        (fun i => levelFiniteRefinedEntry (keys i)) (fun i => levelFiniteRefinedHistogram (keys i)) own tag := by
  rw [marked_tower_level_mapped_product_word_ENTIRE_histogram]
  simp only [List.count_nil,Nat.zero_add,marked_tower_level_mapped_input_key_ENTIRE_histogram,
    levelRecursiveArithmeticChildren,finListing,List.finRange,List.map_ofFn,Function.comp_def]

theorem marked_tower_level_mapped_product_word_ENTIRE_native_qbar
    {c : Nat} (dimensions childBudgets : Fin c → Nat) (rootChild own : Fin c → Bool)
    (keys : ∀ i,LevelFiniteRefinedKey (dimensions i) (childBudgets i)) :
    (markedTowerLevelMappedProductWord ([],0) (fun i =>
      markedTowerLevelMappedInputKey (rootChild i) (keys i) (own i))).2 =
      ((finListing c).elements.map (fun i => levelFiniteRefinedReturn (keys i) +
        if rootChild i then 0 else bitValue (levelFiniteRefinedEntry (keys i)).2)).sum := by
  rw [marked_tower_level_mapped_product_word_ENTIRE_qbar]
  simp only [Nat.zero_add,marked_tower_level_mapped_input_key_ENTIRE_qbar,
    finListing,List.finRange,List.map_ofFn,Function.comp_def]

/-- qbar plus every retained child return bit, before adding the parent root. -/
def markedTowerLevelMappedReturnMass (key : MarkedTowerLevelMappedSlotKey) : Nat :=
  key.2 + (key.1.map (fun tag => bitValue tag.2)).sum

theorem marked_tower_level_literal_child_word_ENTIRE_return_shots {bound chi : Nat}
    (key : LevelFiniteRefinedKey bound chi) :
    ((markedTowerLevelLiteralChildWord key).map (fun tag => bitValue tag.2)).sum =
      levelFiniteRefinedChildReturnShots key := by
  unfold markedTowerLevelLiteralChildWord
  rw [permutation_sum_nat ((List.mergeSort_perm _ _).map (fun tag : Nat × Bool => bitValue tag.2)),flat_map_weight_sum_nat]
  simp only [List.map_replicate,List.sum_replicate_nat,levelFiniteRefinedChildReturnShots]

theorem marked_tower_level_mapped_input_key_ENTIRE_return_mass {bound chi : Nat}
    (rootChild : Bool) (key : LevelFiniteRefinedKey bound chi) (bit : Bool) :
    markedTowerLevelMappedReturnMass (markedTowerLevelMappedInputKey rootChild key bit) =
      levelFiniteRefinedReturn key + levelFiniteRefinedTrackedReturnShots key := by
  cases rootChild <;>
    simp only [markedTowerLevelMappedReturnMass,markedTowerLevelMappedInputKey,Bool.false_eq_true,ite_false,ite_true,
      List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      marked_tower_level_literal_child_word_ENTIRE_return_shots,levelFiniteRefinedReturn,
      levelFiniteRefinedTrackedReturnShots] <;> omega

theorem marked_tower_level_mapped_product_key_ENTIRE_return_mass (first second : MarkedTowerLevelMappedSlotKey) :
    markedTowerLevelMappedReturnMass (markedTowerLevelMappedProductKey first second) =
      markedTowerLevelMappedReturnMass first + markedTowerLevelMappedReturnMass second := by
  unfold markedTowerLevelMappedReturnMass markedTowerLevelMappedProductKey
  rw [permutation_sum_nat ((List.mergeSort_perm _ _).map (fun tag : Nat × Bool => bitValue tag.2)),List.map_append,List.sum_append]
  omega

theorem marked_tower_level_mapped_product_word_ENTIRE_return_mass {c : Nat}
    (seedKey : MarkedTowerLevelMappedSlotKey) (word : Fin c → MarkedTowerLevelMappedSlotKey) :
    markedTowerLevelMappedReturnMass (markedTowerLevelMappedProductWord seedKey word) =
      markedTowerLevelMappedReturnMass seedKey + (List.ofFn (fun i => markedTowerLevelMappedReturnMass (word i))).sum := by
  induction c generalizing seedKey with
  | zero => simp [markedTowerLevelMappedProductWord]
  | succ c ih =>
    change markedTowerLevelMappedReturnMass ((List.ofFn word).foldl markedTowerLevelMappedProductKey seedKey) = _
    rw [List.ofFn_succ,List.foldl_cons]
    change markedTowerLevelMappedReturnMass (markedTowerLevelMappedProductWord
      (markedTowerLevelMappedProductKey seedKey (word 0)) (fun i => word i.succ)) = _
    rw [ih,marked_tower_level_mapped_product_key_ENTIRE_return_mass,List.ofFn_succ,List.sum_cons]
    omega

/-- The full-return wrapper recovers the ACTUAL original child's whole return
    in-degree. qbar is not silently treated as full Q. -/
theorem marked_tower_level_mapped_physical_choice_ENTIRE_full_return
    {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (rootChild : Bool) (choice : MarkedTowerLevelPhysicalMappedChoice listing h marks children ret) :
    markedTowerLevelMappedReturnMass (markedTowerLevelPhysicalMappedProjection listing h marks children ret rootChild choice) =
      levelActualReturnInDegree listing choice.1.val ret := by
  rw [markedTowerLevelPhysicalMappedProjection,marked_tower_level_mapped_input_key_ENTIRE_return_mass]
  have supported := level_actual_finite_refined_full_return_support listing h (fun selected => colors.childNonroot h selected rfl)
    (levelListedChildIndexLabels listing children) choice.1
  change levelFiniteRefinedReturn (levelFiniteRefinedReducedReturnKey
      (levelActualFiniteRefinedKey listing h children ret choice.1.val choice.1.property.loopless)) +
      levelFiniteRefinedTrackedReturnShots (levelFiniteRefinedReducedReturnKey
        (levelActualFiniteRefinedKey listing h children ret choice.1.val choice.1.property.loopless)) = _
  rw [level_finite_refined_reduce_tracked_shots]
  exact Nat.sub_add_cancel supported

/-- At EVERY physical slot population the source's `qa+rin+rd+sum(g)`
    wrapper equals the genuine native arithmetic full-Q parent return map. -/
theorem marked_tower_level_mapped_product_ENTIRE_original_parent_full_return
    {c : Nat} (V : Fin c → Type u) (listing : ∀ i,FiniteListing (V i))
    (h : ∀ i,V i) (marks children : ∀ i,V i → Prop) (ret : ∀ i,Option (V i))
    (colors : ∀ i,LevelSlotColorSpec (h i) (marks i) (children i) (ret i))
    (rootChild : Fin c → Bool)
    (word : ∀ i,MarkedTowerLevelPhysicalMappedChoice (listing i) (h i) (marks i) (children i) (ret i))
    (assemblyKey : Nat × Nat × Bool) :
    let combined := markedTowerLevelMappedProductWord ([],0) (fun i =>
      markedTowerLevelPhysicalMappedProjection (listing i) (h i) (marks i) (children i) (ret i) (rootChild i) (word i))
    combined.2 + assemblyKey.2.1 + bitValue assemblyKey.2.2 + (combined.1.map (fun tag => bitValue tag.2)).sum =
      levelRecursiveArithmeticReturn (finListing c).elements assemblyKey
        (fun i => levelActualReturnInDegree (listing i) (word i).1.val (ret i)) := by
  dsimp only
  have mass := marked_tower_level_mapped_product_word_ENTIRE_return_mass ([],0) (fun i =>
    markedTowerLevelPhysicalMappedProjection (listing i) (h i) (marks i) (children i) (ret i) (rootChild i) (word i))
  have each : ∀ i, markedTowerLevelMappedReturnMass
      (markedTowerLevelPhysicalMappedProjection (listing i) (h i) (marks i) (children i) (ret i) (rootChild i) (word i)) =
      levelActualReturnInDegree (listing i) (word i).1.val (ret i) :=
    fun i => marked_tower_level_mapped_physical_choice_ENTIRE_full_return (listing i) (colors i) (rootChild i) (word i)
  have zero : markedTowerLevelMappedReturnMass ([],0)=0 := rfl
  simp only [each,zero,Nat.zero_add] at mass
  unfold markedTowerLevelMappedReturnMass at mass
  unfold levelRecursiveArithmeticReturn
  simp only [finListing,List.finRange,List.map_ofFn,Function.comp_def]
  omega

/-- Every native histogram coordinate is derived from the actual returned
    child graphs and entry pins, without a supplied histogram/alphabet premise. -/
theorem marked_tower_level_mapped_product_ENTIRE_original_parent_histogram
    {c : Nat} (V : Fin c → Type u) (listing : ∀ i,FiniteListing (V i))
    (h : ∀ i,V i) (marks children : ∀ i,V i → Prop) (ret : ∀ i,Option (V i))
    (rootChild : Fin c → Bool)
    (word : ∀ i,MarkedTowerLevelPhysicalMappedChoice (listing i) (h i) (marks i) (children i) (ret i))
    (tag : Nat × Bool) :
    (markedTowerLevelMappedProductWord ([],0) (fun i =>
      markedTowerLevelPhysicalMappedProjection (listing i) (h i) (marks i) (children i) (ret i) (rootChild i) (word i))).1.count tag =
      ((finListing c).elements.map (fun i => levelActualChildKeyHistogram (listing i) (word i).1.val (ret i) (children i) tag +
        bitValue (decide (rootChild i=true ∧ levelRecursiveArithmeticRootKey
          (bipartiteOutDegree (listing i) (word i).1.val (h i),levelActualReturnShot (word i).1.val (ret i) (h i))
          (word i).2.val=tag)))).sum := by
  change (markedTowerLevelMappedProductWord ([],0) (fun i =>
      markedTowerLevelMappedInputKey (rootChild i)
        (levelActualReducedReturnInputKey (listing i) (h i) (children i) (ret i) (word i).1) (word i).2.val)).1.count tag = _
  rw [marked_tower_level_mapped_product_word_ENTIRE_native_histogram]
  unfold levelRecursiveArithmeticChildren
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  have histogram : levelFiniteRefinedHistogram
      (levelActualReducedReturnInputKey (listing i) (h i) (children i) (ret i) (word i).1) tag =
      levelActualChildKeyHistogram (listing i) (word i).1.val (ret i) (children i) tag :=
    level_actual_finite_refined_histogram (listing i) (h i) (children i) (ret i) (word i).1.val (word i).1.property.loopless tag
  have entry : levelFiniteRefinedEntry
      (levelActualReducedReturnInputKey (listing i) (h i) (children i) (ret i) (word i).1) =
      (bipartiteOutDegree (listing i) (word i).1.val (h i),levelActualReturnShot (word i).1.val (ret i) (h i)) :=
    level_actual_finite_refined_entry (listing i) (h i) (children i) (ret i) (word i).1.val (word i).1.property.loopless
  dsimp only
  rw [histogram]
  exact congrArg (fun content : Nat × Bool =>
    levelActualChildKeyHistogram (listing i) (word i).1.val (ret i) (children i) tag +
      bitValue (decide (rootChild i=true ∧ levelRecursiveArithmeticRootKey content (word i).2.val=tag))) entry


/-- Little-endian packing of the source's actual cone-mask bits. -/
def markedTowerLevelLiteralPackedMask : List Bool → Nat
  | [] => 0
  | bit::rest => bitValue bit ||| (markedTowerLevelLiteralPackedMask rest <<< 1)

theorem marked_tower_level_packed_mask_ENTIRE_bit_value (bit : Bool) (j : Nat) :
    (bitValue bit).testBit j = (decide (j=0) && bit) := by
  cases bit <;> cases j <;> simp [bitValue, Nat.testBit_succ, Nat.testBit_zero]

theorem marked_tower_level_packed_mask_ENTIRE_bits (bits : List Bool) (j : Nat) :
    (markedTowerLevelLiteralPackedMask bits).testBit j = (bits[j]?).getD false := by
  induction bits generalizing j with
  | nil => simp [markedTowerLevelLiteralPackedMask]
  | cons bit rest ih =>
    cases j with
    | zero => cases bit <;> simp [markedTowerLevelLiteralPackedMask, bitValue]
    | succ j =>
      simp [markedTowerLevelLiteralPackedMask, marked_tower_level_packed_mask_ENTIRE_bit_value, ih]

/-- This is exactly `mask | (bit << i)` when the next slot is appended. -/
theorem marked_tower_level_packed_mask_ENTIRE_append (bits : List Bool) (bit : Bool) :
    markedTowerLevelLiteralPackedMask (bits++[bit]) =
      markedTowerLevelLiteralPackedMask bits ||| (bitValue bit <<< bits.length) := by
  induction bits with
  | nil => simp [markedTowerLevelLiteralPackedMask, Nat.shiftLeft_eq]
  | cons head rest ih =>
    simp only [List.cons_append, markedTowerLevelLiteralPackedMask, ih, Nat.shiftLeft_or_distrib,
      Nat.or_assoc, List.length_cons]
    congr 2
    simp only [Nat.shiftLeft_eq, Nat.pow_succ, Nat.mul_assoc]

theorem marked_tower_level_packed_mask_ENTIRE_finite_bits {c : Nat} (bits : Fin c → Bool) (i : Fin c) :
    (markedTowerLevelLiteralPackedMask (List.ofFn bits)).testBit i.val = bits i := by
  rw [marked_tower_level_packed_mask_ENTIRE_bits]
  simp only [List.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]

theorem marked_tower_level_packed_mask_ENTIRE_outside {c : Nat} (bits : Fin c → Bool) (j : Nat) (outside : c ≤ j) :
    (markedTowerLevelLiteralPackedMask (List.ofFn bits)).testBit j = false := by
  rw [marked_tower_level_packed_mask_ENTIRE_bits]
  simp only [List.getElem?_ofFn, dite_eq_right (Nat.not_lt.mpr outside), Option.getD_none]

/-- The literal integer `exm & exreq == exreq` is the entire forced-exit
    predicate, including the zero-cone case and all high packed bits. -/
theorem marked_tower_level_packed_mask_ENTIRE_forced_filter {c : Nat} (up forced : Fin c → Bool) :
    (markedTowerLevelLiteralPackedMask (List.ofFn up) &&&
      markedTowerLevelLiteralPackedMask (List.ofFn forced) = markedTowerLevelLiteralPackedMask (List.ofFn forced)) ↔
      levelForcedExitMaskCheck (finListing c) forced up = true := by
  rw [level_forced_exit_mask_check]
  constructor
  · intro same i required
    have atPoint := congrArg (fun n : Nat => n.testBit i.val) same
    simp only [Nat.testBit_and, marked_tower_level_packed_mask_ENTIRE_finite_bits, required, Bool.and_true] at atPoint
    exact atPoint
  · intro accepted
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    by_cases inside : j<c
    · have maskUp := marked_tower_level_packed_mask_ENTIRE_finite_bits up ⟨j,inside⟩
      have maskForced := marked_tower_level_packed_mask_ENTIRE_finite_bits forced ⟨j,inside⟩
      rw [maskUp,maskForced]
      cases selected : forced ⟨j,inside⟩ with
      | false => simp
      | true => rw [accepted ⟨j,inside⟩ selected]; rfl
    · rw [marked_tower_level_packed_mask_ENTIRE_outside forced j (Nat.le_of_not_gt inside), Bool.and_false]

def markedTowerLevelLiteralAssemblyQuery (c freeCount allowedMask forcedMask : Nat)
    (returnPresent : Bool) (key : Nat × Nat × Bool) : Int :=
  ((computablePiListing (finListing c) (fun _ => boolListing) (fun _ => false)).elements.map (fun up =>
    if markedTowerLevelLiteralPackedMask (List.ofFn up) &&& forcedMask = forcedMask then
      layerPlainProductionGeneratedOrbitQuery (finListing c) (fun i => allowedMask.testBit i.val) up
        (freeCount-bitValue returnPresent) returnPresent key else 0)).sum

theorem marked_tower_level_literal_assembly_ENTIRE_forced_DP {c : Nat}
    (allowed forced : Fin c → Bool) (freeCount : Nat) (returnPresent : Bool) (key : Nat × Nat × Bool) :
    markedTowerLevelLiteralAssemblyQuery c freeCount
      (markedTowerLevelLiteralPackedMask (List.ofFn allowed))
      (markedTowerLevelLiteralPackedMask (List.ofFn forced)) returnPresent key =
      levelForcedExitAssemblyPlainOrbitQuery (finListing c) allowed forced
        (freeCount-bitValue returnPresent) returnPresent key := by
  unfold markedTowerLevelLiteralAssemblyQuery levelForcedExitAssemblyPlainOrbitQuery
  apply congrArg List.sum
  apply List.map_congr_left
  intro up _
  have read : (fun i : Fin c => (markedTowerLevelLiteralPackedMask (List.ofFn allowed)).testBit i.val)=allowed :=
    funext (marked_tower_level_packed_mask_ENTIRE_finite_bits allowed)
  rw [read]
  by_cases accepted : levelForcedExitMaskCheck (finListing c) forced up = true
  · rw [ite_eq_left accepted, ite_eq_left ((marked_tower_level_packed_mask_ENTIRE_forced_filter up forced).mpr accepted)]
  · rw [ite_eq_right accepted, ite_eq_right (fun hit => accepted ((marked_tower_level_packed_mask_ENTIRE_forced_filter up forced).mp hit))]

def markedTowerLevelLiteralMaskPair (rows : List LevelSlotSignature) : Nat × Nat :=
  (markedTowerLevelLiteralPackedMask (rows.map (fun signature =>
    levelSlotRootMarkFlag signature.rootColor || levelSlotRootChildFlag signature.rootColor)),
   markedTowerLevelLiteralPackedMask (rows.map (fun signature => signature.absorbed)))

theorem marked_tower_level_literal_masks_ENTIRE_source_append (rows : List LevelSlotSignature)
    (signature : LevelSlotSignature) :
    markedTowerLevelLiteralMaskPair (rows++[signature]) =
      ((markedTowerLevelLiteralMaskPair rows).1 |||
        (bitValue (levelSlotRootMarkFlag signature.rootColor || levelSlotRootChildFlag signature.rootColor) <<< rows.length),
       (markedTowerLevelLiteralMaskPair rows).2 ||| (bitValue signature.absorbed <<< rows.length)) := by
  simp only [markedTowerLevelLiteralMaskPair, List.map_append, List.map_cons, List.map_nil,
    marked_tower_level_packed_mask_ENTIRE_append, List.length_map]

theorem marked_tower_level_literal_assembly_ENTIRE_numeric_coefficient {c freeCount : Nat}
    (signatures : Fin c → LevelSlotSignature) (ret : Option (Fin freeCount)) (key : Nat × Nat × Bool) :
    markedTowerLevelLiteralAssemblyQuery c freeCount
      (markedTowerLevelLiteralMaskPair (List.ofFn signatures)).1
      (markedTowerLevelLiteralMaskPair (List.ofFn signatures)).2 ret.isSome key =
      (levelSlotRecursiveAssemblyCoefficient signatures freeCount ret.isSome key : Int) := by
  simp only [markedTowerLevelLiteralMaskPair, List.map_ofFn, Function.comp_def]
  rw [marked_tower_level_literal_assembly_ENTIRE_forced_DP]
  have counted := level_forced_exit_assembly_plain_orbit_query (finListing c) (finListing freeCount)
    (fun i => levelSlotRootMarkFlag (signatures i).rootColor || levelSlotRootChildFlag (signatures i).rootColor)
    (fun i => (signatures i).absorbed) ret key
  rw [fin_listing_length] at counted
  exact counted.trans (congrArg (fun n : Nat => (n : Int))
    (level_slot_recursive_assembly_coefficient signatures ret key)).symm

theorem marked_tower_level_literal_assembly_ENTIRE_no_return_zero {c freeCount : Nat}
    (signatures : Fin c → LevelSlotSignature) (key : Nat × Nat × Bool)
    (absent : key.2.1 ≠ 0 ∨ key.2.2 ≠ false) :
    markedTowerLevelLiteralAssemblyQuery c freeCount
      (markedTowerLevelLiteralMaskPair (List.ofFn signatures)).1
      (markedTowerLevelLiteralMaskPair (List.ofFn signatures)).2 false key = 0 := by
  rw [show false = (none : Option (Fin freeCount)).isSome from rfl,
    marked_tower_level_literal_assembly_ENTIRE_numeric_coefficient,
    level_slot_recursive_assembly_coefficient]
  have zero : levelForcedExitAssemblyPlainCoefficient (finListing c) (finListing freeCount)
      (fun i => levelSlotRootMarkFlag (signatures i).rootColor || levelSlotRootChildFlag (signatures i).rootColor)
      (fun i => (signatures i).absorbed) none key = 0 := by
    unfold levelForcedExitAssemblyPlainCoefficient
    apply Eq.trans _ (sum_map_zero_weights (levelForcedExitAssemblyListing (finListing c) (finListing freeCount)
      (fun i => levelSlotRootMarkFlag (signatures i).rootColor || levelSlotRootChildFlag (signatures i).rootColor)
      none (fun i => (signatures i).absorbed)).elements)
    apply congrArg List.sum
    apply List.map_congr_left
    intro assembly _
    apply ite_eq_right
    intro same
    have rin := congrArg (fun k : Nat × Nat × Bool => k.2.1) same
    have rd := congrArg (fun k : Nat × Nat × Bool => k.2.2) same
    exact absent.elim (fun nonzero => nonzero rin.symm) (fun nonzero => nonzero rd.symm)
  rw [zero]; rfl

section ActualPackedAssembly
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (signatures : Fin c → LevelSlotSignature)
    (allocation : LevelSignatureAllocationStratum listing h marks children ret c signatures)

/-- Each packed source bit is derived from the actual physical entry and
    actual returned child, independently of any desired grammar. -/
theorem marked_tower_level_literal_masks_ENTIRE_original_pins (i : Fin c) :
    ((markedTowerLevelLiteralMaskPair (List.ofFn signatures)).1.testBit i.val =
      decide (marks (levelRecursiveAllocationRoot colors allocation.val i).val ∨
        children (levelRecursiveAllocationRoot colors allocation.val i).val)) ∧
    ((markedTowerLevelLiteralMaskPair (List.ofFn signatures)).2.testBit i.val =
      (levelPartialContentReturn (levelRecursiveAllocationIndexed colors allocation.val).val.partition
        ret (levelRecursiveAllocationRoot colors allocation.val i)).isSome) := by
  simp only [markedTowerLevelLiteralMaskPair, List.map_ofFn, Function.comp_def,
    marked_tower_level_packed_mask_ENTIRE_finite_bits]
  exact ⟨(level_recursive_signature_exit_flag listing colors signatures allocation i).symm,
    (level_recursive_signature_return_flag listing colors signatures allocation i).symm⟩

/-- The literal packed-mask/filter/DP execution is the ENTIRE independent
    physical assembly coefficient on EACH original signature allocation. -/
theorem marked_tower_level_literal_assembly_ENTIRE_original_coefficient (key : Nat × Nat × Bool) :
    markedTowerLevelLiteralAssemblyQuery c (levelRecursiveAllocationFreeCount listing colors allocation.val)
      (markedTowerLevelLiteralMaskPair (List.ofFn signatures)).1
      (markedTowerLevelLiteralMaskPair (List.ofFn signatures)).2
      (levelRecursiveAllocationAssemblyReturn listing colors allocation.val).isSome key =
      (levelPartialRecursiveAssemblyPlainCoefficient listing
        (levelRecursiveAllocationIndexed colors allocation.val).val.partition
        (fun vertex => marks vertex ∨ children vertex) ret key : Int) := by
  rw [marked_tower_level_literal_assembly_ENTIRE_numeric_coefficient,
    level_recursive_signature_assembly_plain_coefficient listing colors signatures allocation]

theorem marked_tower_level_literal_assembly_ENTIRE_original_nonnegative (key : Nat × Nat × Bool) :
    0 ≤ markedTowerLevelLiteralAssemblyQuery c (levelRecursiveAllocationFreeCount listing colors allocation.val)
      (markedTowerLevelLiteralMaskPair (List.ofFn signatures)).1
      (markedTowerLevelLiteralMaskPair (List.ofFn signatures)).2
      (levelRecursiveAllocationAssemblyReturn listing colors allocation.val).isSome key := by
  rw [marked_tower_level_literal_assembly_ENTIRE_original_coefficient listing colors signatures allocation]
  omega

end ActualPackedAssembly

def markedTowerLevelLiteralAssemblyGuard (returnPresent : Bool) (key : Nat × Nat × Bool) : Bool :=
  returnPresent || decide (key.2.1=0 ∧ key.2.2=false)

def markedTowerLevelLiteralAssemblyTable {c : Nat} (signatures : Fin c → LevelSlotSignature)
    (freeCount : Nat) (returnPresent : Bool) : FiniteWeightedTable (Nat × Nat × Bool) :=
  weightedTableCompact ((levelAssemblyFinitePlainKeyListing c freeCount).elements.map (fun key =>
    let value := levelAssemblyFinitePlainKeyValue key
    (value, if markedTowerLevelLiteralAssemblyGuard returnPresent value then
      markedTowerLevelLiteralAssemblyQuery c freeCount
        (markedTowerLevelLiteralMaskPair (List.ofFn signatures)).1
        (markedTowerLevelLiteralMaskPair (List.ofFn signatures)).2 returnPresent value else 0)))

/-- The source's absent-return guard removes only zero coefficients. -/
theorem marked_tower_level_literal_assembly_ENTIRE_guarded_coefficient {c freeCount : Nat}
    (signatures : Fin c → LevelSlotSignature) (ret : Option (Fin freeCount)) (key : Nat × Nat × Bool) :
    (if markedTowerLevelLiteralAssemblyGuard ret.isSome key then
      markedTowerLevelLiteralAssemblyQuery c freeCount
        (markedTowerLevelLiteralMaskPair (List.ofFn signatures)).1
        (markedTowerLevelLiteralMaskPair (List.ofFn signatures)).2 ret.isSome key else 0) =
      (levelSlotRecursiveAssemblyCoefficient signatures freeCount ret.isSome key : Int) := by
  by_cases accepted : markedTowerLevelLiteralAssemblyGuard ret.isSome key = true
  · rw [ite_eq_left accepted,marked_tower_level_literal_assembly_ENTIRE_numeric_coefficient]
  · rw [ite_eq_right accepted]
    have zeroReturn : ret.isSome=false := by
      cases shape : ret.isSome <;> simp_all [markedTowerLevelLiteralAssemblyGuard]
    have absent : key.2.1 ≠ 0 ∨ key.2.2 ≠ false := by
      by_cases rin : key.2.1=0
      · by_cases rd : key.2.2=false
        · exact False.elim (accepted (by simp [markedTowerLevelLiteralAssemblyGuard,rin,rd]))
        · exact Or.inr rd
      · exact Or.inl rin
    have zero := marked_tower_level_literal_assembly_ENTIRE_no_return_zero (freeCount := freeCount) signatures key absent
    rw [←zeroReturn,marked_tower_level_literal_assembly_ENTIRE_numeric_coefficient signatures ret key] at zero
    exact zero.symm

/-- All finite plain keys, packed required-exit filtering, the absent-return
    guard and dictionary coalescing preserve EVERY signed observation. -/
theorem marked_tower_level_literal_assembly_ENTIRE_table_observation {c freeCount : Nat}
    (signatures : Fin c → LevelSlotSignature) (ret : Option (Fin freeCount))
    (observe : (Nat × Nat × Bool) → Int) :
    weightedTableObservation (markedTowerLevelLiteralAssemblyTable signatures freeCount ret.isSome) observe =
      ((levelAssemblyFinitePlainKeyListing c freeCount).elements.map (fun key =>
        (levelSlotRecursiveAssemblyCoefficient signatures freeCount ret.isSome (levelAssemblyFinitePlainKeyValue key) : Int) *
          observe (levelAssemblyFinitePlainKeyValue key))).sum := by
  rw [markedTowerLevelLiteralAssemblyTable,weighted_table_compact_observation]
  simp only [weightedTableObservation,List.map_map,Function.comp_def]
  exact congrArg List.sum (List.map_congr_left (fun key _ =>
    congrArg (fun coefficient => coefficient * observe (levelAssemblyFinitePlainKeyValue key))
      (marked_tower_level_literal_assembly_ENTIRE_guarded_coefficient signatures ret (levelAssemblyFinitePlainKeyValue key))))

theorem marked_tower_level_assembly_ENTIRE_integer_finite_key_fiber {c freeCount : Nat}
    (signatures : Fin c → LevelSlotSignature) (ret : Option (Fin freeCount))
    (key : LevelAssemblyFinitePlainKey c freeCount) :
    ((levelForcedExitAssemblyListing (finListing c) (finListing freeCount)
      (fun i => (levelSlotRootMarkFlag (signatures i).rootColor || levelSlotRootChildFlag (signatures i).rootColor)=true)
      ret (fun i => (signatures i).absorbed=true)).elements.map (fun assembly =>
        if levelAssemblyFinitePlainKeyOfData assembly.val.val ret=key then
          (levelPlainTerminalWeight (finListing freeCount) assembly.val.val ret : Int) else 0)).sum =
      (levelSlotRecursiveAssemblyCoefficient signatures freeCount ret.isSome (levelAssemblyFinitePlainKeyValue key) : Int) := by
  rw [level_slot_recursive_assembly_coefficient,level_forced_exit_assembly_plain_coefficient_cast]
  apply congrArg List.sum
  apply List.map_congr_left
  intro assembly _
  unfold levelPlainDataWeight
  have same := level_assembly_finite_plain_key_eq_iff assembly.val.val ret key
  by_cases selected : levelAssemblyFinitePlainKeyOfData assembly.val.val ret=key
  · rw [ite_eq_left selected,ite_eq_left (same.mp selected)]
  · rw [ite_eq_right selected,ite_eq_right (fun hit => selected (same.mpr hit))]

theorem marked_tower_level_assembly_ENTIRE_projected_integer_grouping
    {X Y Z : Type} (population : List X) (tags : FiniteListing Y)
    (tag : X → Y) (weight : X → Int) (project : X → Z) (tagValue : Y → Z)
    (coefficient : Y → Int) (observe : Z → Int)
    (coordinates : ∀ x, tagValue (tag x)=project x)
    (fibers : ∀ key, (population.map (fun x => if tag x=key then weight x else 0)).sum=coefficient key) :
    (tags.elements.map (fun key => coefficient key * observe (tagValue key))).sum =
      (population.map (fun x => weight x * observe (project x))).sum := by
  have grouped := weighted_tag_grouping_integer population tags tag weight (fun key => observe (tagValue key))
  have original : (population.map (fun x => weight x * observe (tagValue (tag x)))).sum =
      (population.map (fun x => weight x * observe (project x))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    rw [coordinates]
  apply Eq.trans _ (grouped.symm.trans original)
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  rw [fibers]

theorem marked_tower_level_literal_assembly_ENTIRE_numeric_population_observation {c freeCount : Nat}
    (signatures : Fin c → LevelSlotSignature) (ret : Option (Fin freeCount))
    (observe : (Nat × Nat × Bool) → Int) :
    weightedTableObservation (markedTowerLevelLiteralAssemblyTable signatures freeCount ret.isSome) observe =
      ((levelForcedExitAssemblyListing (finListing c) (finListing freeCount)
        (fun i => levelSlotRootMarkFlag (signatures i).rootColor || levelSlotRootChildFlag (signatures i).rootColor)
        ret (fun i => (signatures i).absorbed)).elements.map (fun assembly =>
          (levelPlainTerminalWeight (finListing freeCount) assembly.val.val ret : Int) *
            observe (levelAssemblyPlainKey (finListing c) (finListing freeCount) assembly.val.val ret))).sum := by
  rw [marked_tower_level_literal_assembly_ENTIRE_table_observation]
  apply marked_tower_level_assembly_ENTIRE_projected_integer_grouping
    (tag := fun assembly => levelAssemblyFinitePlainKeyOfData assembly.val.val ret)
  · intro assembly
    exact level_assembly_finite_plain_key_value_of_data assembly.val.val ret
  · intro key
    apply Eq.trans _ (marked_tower_level_assembly_ENTIRE_integer_finite_key_fiber signatures ret key)
    apply congrArg List.sum
    apply List.map_congr_left
    intro assembly _
    by_cases selected : levelAssemblyFinitePlainKeyOfData assembly.val.val ret=key
    · simp only [selected,if_pos]
    · simp only [selected,if_neg]


section PhysicalAssemblyPopulation
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (signatures : Fin c → LevelSlotSignature)
    (allocation : LevelSignatureAllocationStratum listing h marks children ret c signatures)

noncomputable def markedTowerLevelOriginalAssemblyKey
    (assembly : LevelPartialRecursiveAssembly (levelRecursiveAllocationIndexed colors allocation.val).val.partition
      (fun vertex => marks vertex ∨ children vertex) ret) : Nat × Nat × Bool :=
  levelAssemblyPlainKey
    (levelPartialRootListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition)
    (levelPartialFreeListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition)
    assembly.val (levelPartialAssemblyReturn (levelRecursiveAllocationIndexed colors allocation.val).val.partition ret)

noncomputable def markedTowerLevelOriginalAssemblyWeight
    (assembly : LevelPartialRecursiveAssembly (levelRecursiveAllocationIndexed colors allocation.val).val.partition
      (fun vertex => marks vertex ∨ children vertex) ret) : Nat :=
  2 ^ selectionSize
    (levelPartialFreeListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition).elements (fun free =>
      levelNonReturnDegree
        (levelPartialRootListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition)
        (levelPartialFreeListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition)
        assembly.val (levelPartialAssemblyReturn (levelRecursiveAllocationIndexed colors allocation.val).val.partition ret) free ≠ 0)

/-- The assembly engine, packed masks, no-return guard and finite support are
    joined to EVERY actual physical assembly, retaining its exact escape weight. -/
theorem marked_tower_level_literal_assembly_ENTIRE_original_population_observation
    (observe : (Nat × Nat × Bool) → Int) :
    weightedTableObservation (markedTowerLevelLiteralAssemblyTable signatures
      (levelRecursiveAllocationFreeCount listing colors allocation.val)
      (levelRecursiveAllocationAssemblyReturn listing colors allocation.val).isSome) observe =
      ((levelPartialRecursiveAssemblyListing listing
        (levelRecursiveAllocationIndexed colors allocation.val).val.partition
        (fun vertex => marks vertex ∨ children vertex) ret).elements.map (fun assembly =>
          (markedTowerLevelOriginalAssemblyWeight listing colors signatures allocation assembly : Int) *
            observe (markedTowerLevelOriginalAssemblyKey listing colors signatures allocation assembly))).sum := by
  rw [marked_tower_level_literal_assembly_ENTIRE_numeric_population_observation]
  symm
  apply weighted_sum_relabel_integer _ _ (levelRecursiveSignatureAssemblyLabels listing colors signatures allocation)
  intro assembly
  rw [level_recursive_signature_assembly_plain_key listing colors signatures allocation,
    level_recursive_signature_assembly_terminal_weight listing colors signatures allocation]
  rfl

end PhysicalAssemblyPopulation

abbrev MarkedTowerLevelLiteralParentKey := Nat × Bool × List (Nat × Bool) × Nat

/-- Literal `_ff_levelG` parent update in reduced coordinates. -/
def markedTowerLevelLiteralParentKey (returnPresent : Bool) (assembly : Nat × Nat × Bool)
    (children : MarkedTowerLevelMappedSlotKey) : MarkedTowerLevelLiteralParentKey :=
  (assembly.1,if returnPresent then assembly.2.2 else false,children.1,
    children.2 + if returnPresent then assembly.2.1 else 0)

def markedTowerLevelLiteralAssemblyProduct {c : Nat} (signatures : Fin c → LevelSlotSignature)
    (freeCount : Nat) (returnPresent : Bool) : FiniteWeightedTable MarkedTowerLevelLiteralParentKey :=
  let slotprod := markedTowerLevelMappedProduct (fun i => markedTowerLevelMappedSlot (signatures i))
  weightedTableCompact (weightedTableBind (markedTowerLevelLiteralAssemblyTable signatures freeCount returnPresent)
    (fun key => weightedTablePushforward (markedTowerLevelLiteralParentKey returnPresent key) slotprod))

theorem marked_tower_level_literal_assembly_product_ENTIRE_loop_observation {c : Nat}
    (signatures : Fin c → LevelSlotSignature) (freeCount : Nat) (returnPresent : Bool)
    (observe : MarkedTowerLevelLiteralParentKey → Int) :
    weightedTableObservation (markedTowerLevelLiteralAssemblyProduct signatures freeCount returnPresent) observe =
      weightedTableObservation (markedTowerLevelLiteralAssemblyTable signatures freeCount returnPresent) (fun key =>
        weightedTableObservation (markedTowerLevelMappedProduct (fun i => markedTowerLevelMappedSlot (signatures i)))
          (fun children => observe (markedTowerLevelLiteralParentKey returnPresent key children))) := by
  rw [markedTowerLevelLiteralAssemblyProduct,weighted_table_compact_observation,weighted_table_bind_observation]
  apply weighted_table_observation_congr
  intro key
  exact weighted_table_pushforward_observation _ _ _

section OriginalAssemblyProduct
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (signatures : Fin c → LevelSlotSignature)
    (allocation : LevelSignatureAllocationStratum listing h marks children ret c signatures)

/-- A complete source assembly/slot-product execution equals the ENTIRE
    independent original physical assembly/returned-child/own-bit population.
    All original entry/return/color pins and all colliding-key weights remain. -/
theorem marked_tower_level_literal_assembly_product_ENTIRE_original_population
    (observe : MarkedTowerLevelLiteralParentKey → Int) :
    weightedTableObservation (markedTowerLevelLiteralAssemblyProduct signatures
      (levelSlotRecursiveFreeCount (listing.elements.length-1) signatures)
      (levelSlotRecursiveResidualReturn ret.isSome signatures)) observe =
      ((levelPartialRecursiveAssemblyListing listing
        (levelRecursiveAllocationIndexed colors allocation.val).val.partition
        (fun vertex => marks vertex ∨ children vertex) ret).elements.map (fun assembly =>
          (markedTowerLevelOriginalAssemblyWeight listing colors signatures allocation assembly : Int) *
            ((generalPiListing (finListing c) (fun i =>
              markedTowerLevelAllocatedMappedChoiceListing listing colors allocation.val i)).elements.map (fun word =>
                observe (markedTowerLevelLiteralParentKey
                  (levelRecursiveAllocationAssemblyReturn listing colors allocation.val).isSome
                  (markedTowerLevelOriginalAssemblyKey listing colors signatures allocation assembly)
                  (markedTowerLevelMappedProductWord ([],0) (fun i =>
                    markedTowerLevelAllocatedMappedProjection listing colors allocation.val i (word i)))))).sum)).sum := by
  rw [←level_recursive_signature_free_count listing colors signatures allocation,
    ←level_recursive_signature_residual_return_flag listing colors signatures allocation,
    marked_tower_level_literal_assembly_product_ENTIRE_loop_observation,
    marked_tower_level_literal_assembly_ENTIRE_original_population_observation listing colors signatures allocation]
  apply congrArg List.sum
  apply List.map_congr_left
  intro assembly _
  apply congrArg (fun value : Int => (markedTowerLevelOriginalAssemblyWeight listing colors signatures allocation assembly : Int) * value)
  exact marked_tower_level_mapped_product_ENTIRE_allocated_choice_observation listing colors signatures allocation _

end OriginalAssemblyProduct

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical
universe u

/-- FULL-key grouping retains every original graph and every zero fiber. -/
theorem marked_tower_level_full_keys_ENTIRE_original_graph_observation
    {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (observe : LevelFiniteRefinedKey (listing.elements.length-1) (selectionSize listing.elements children) → Int) :
    ((levelFiniteRefinedKeyListing (listing.elements.length-1) (selectionSize listing.elements children)).elements.map
      (fun key => (levelRefinedNativeCoefficient (listing.elements.length-1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome key : Int) * observe key)).sum =
      ((levelMarkedFlatGraphListing listing h (fun a => marks a ∨ children a) ret).elements.map
        (fun graph => observe (levelActualFiniteRefinedKey listing h children ret graph.val graph.property.loopless))).sum := by
  let graphs := levelMarkedFlatGraphListing listing h (fun a => marks a ∨ children a) ret
  let keys := levelFiniteRefinedKeyListing (listing.elements.length-1) (selectionSize listing.elements children)
  let fibers := levelMarkedFiniteKeyFiberListing listing h (fun a => marks a ∨ children a) children ret
  have grouped := weighted_sum_relabel_integer graphs (sigmaListing keys fibers)
    (levelMarkedFiniteKeyLabels listing h (fun a => marks a ∨ children a) children ret)
    (fun graph => observe (levelActualFiniteRefinedKey listing h children ret graph.val graph.property.loopless))
    (fun pair => observe pair.1) (fun _ => rfl)
  rw [weighted_sigma_sum_integer] at grouped
  apply Eq.trans _ grouped.symm
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  change _ = ((fibers key).elements.map (fun _ => observe key)).sum
  rw [finite_listing_constant_integer]
  change _ = observe key * (finiteCardinality ⟨fibers key⟩ : Int)
  rw [level_marked_finite_key_native_coefficient_count listing colors,Int.mul_comm]

/-- The literal reduced dictionary is transported through the ENTIRE full-key
    stock, not through an assumed supported grammar. -/
theorem marked_tower_level_mapped_input_slot_ENTIRE_full_key_observation
    {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (rootChild : Bool) (observe : MarkedTowerLevelMappedSlotKey → Int) :
    weightedTableObservation (markedTowerLevelMappedInputSlot (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome rootChild) observe =
      ((levelFiniteRefinedKeyListing (listing.elements.length-1) (selectionSize listing.elements children)).elements.map
        (fun key => (levelRefinedNativeCoefficient (listing.elements.length-1) (selectionSize listing.elements marks)
          (selectionSize listing.elements children) ret.isSome key : Int) *
          ((markedTowerLevelMappedOwnBits (levelFiniteRefinedEntry key)).map
            (fun bit => observe (markedTowerLevelMappedInputKey rootChild (levelFiniteRefinedReducedReturnKey key) bit))).sum)).sum := by
  rw [marked_tower_level_mapped_input_slot_ENTIRE_original_graph_observation listing colors
    (levelListedChildIndexLabels listing children)]
  exact (marked_tower_level_full_keys_ENTIRE_original_graph_observation listing colors
    (fun key => ((markedTowerLevelMappedOwnBits (levelFiniteRefinedEntry key)).map
      (fun bit => observe (markedTowerLevelMappedInputKey rootChild (levelFiniteRefinedReducedReturnKey key) bit))).sum)).symm

/-- Nonzero original full-key coefficients derive their return-shot support. -/
theorem marked_tower_level_full_key_ENTIRE_nonzero_support
    {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (key : LevelFiniteRefinedKey (listing.elements.length-1) (selectionSize listing.elements children))
    (nonzero : levelRefinedNativeCoefficient (listing.elements.length-1) (selectionSize listing.elements marks)
      (selectionSize listing.elements children) ret.isSome key ≠ 0) :
    LevelFiniteRefinedFullReturnSupport key := by
  have count := level_marked_finite_key_native_coefficient_count listing colors key
  have nonempty : (levelMarkedFiniteKeyFiberListing listing h (fun a => marks a ∨ children a) children ret key).elements ≠ [] := by
    intro empty
    apply nonzero
    rw [←count]
    rw [cardinality_from_listing _ (levelMarkedFiniteKeyFiberListing listing h (fun a => marks a ∨ children a) children ret key)]
    rw [empty]
    rfl
  obtain ⟨graph,_⟩ := List.exists_mem_of_ne_nil _ nonempty
  rw [←graph.property]
  exact level_actual_finite_refined_full_return_support listing h
    (fun selected => colors.childNonroot h selected rfl) (levelListedChildIndexLabels listing children) graph.val


/-- Numeric full-key view of one literal slot, with all own-bit fibers. -/
noncomputable def markedTowerLevelFullInputObservation (size mu chi : Nat) (present rootChild : Bool)
    (observe : MarkedTowerLevelMappedSlotKey → Int) : Int :=
  ((levelFiniteRefinedKeyListing size chi).elements.map (fun key =>
    (levelRefinedNativeCoefficient size mu chi present key : Int) *
      ((markedTowerLevelMappedOwnBits (levelFiniteRefinedEntry key)).map
        (fun bit => observe (markedTowerLevelMappedInputKey rootChild (levelFiniteRefinedReducedReturnKey key) bit))).sum)).sum

section AllocatedFullKeyProduct
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (signatures : Fin c → LevelSlotSignature)
    (allocation : LevelSignatureAllocationStratum listing h marks children ret c signatures)

include listing colors allocation in
theorem marked_tower_level_mapped_slot_ENTIRE_full_key_observation (i : Fin c)
    (observe : MarkedTowerLevelMappedSlotKey → Int) :
    weightedTableObservation (markedTowerLevelMappedSlot (signatures i)) observe =
      markedTowerLevelFullInputObservation ((signatures i).size-1) (levelSlotRecursiveMarkBudget (signatures i))
        (levelSlotRecursiveChildBudget (signatures i)) (signatures i).absorbed
        (levelSlotRootChildFlag (signatures i).rootColor) observe := by
  have physical := marked_tower_level_mapped_input_slot_ENTIRE_full_key_observation
    (levelPartialFiberListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition (levelRecursiveAllocationRoot colors allocation.val i))
    (level_recursive_allocation_input_colors colors allocation.val i)
    (decide (children (levelRecursiveAllocationRoot colors allocation.val i).val)) observe
  change weightedTableObservation (markedTowerLevelMappedInputSlot _ _ _ _ _) observe =
    markedTowerLevelFullInputObservation _ _ _ _ _ observe at physical
  have coordinates :
      ((levelPartialFiberListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition (levelRecursiveAllocationRoot colors allocation.val i)).elements.length-1,
        selectionSize (levelPartialFiberListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition (levelRecursiveAllocationRoot colors allocation.val i)).elements
          (fun vertex => marks vertex.val ∧ vertex ≠ (levelPartialFiberRoot (levelRecursiveAllocationIndexed colors allocation.val).val.partition (levelRecursiveAllocationRoot colors allocation.val i))),
        selectionSize (levelPartialFiberListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition (levelRecursiveAllocationRoot colors allocation.val i)).elements
          (fun vertex => children vertex.val ∧ vertex ≠ (levelPartialFiberRoot (levelRecursiveAllocationIndexed colors allocation.val).val.partition (levelRecursiveAllocationRoot colors allocation.val i))),
        (levelPartialContentReturn (levelRecursiveAllocationIndexed colors allocation.val).val.partition ret (levelRecursiveAllocationRoot colors allocation.val i)).isSome,
        decide (children (levelRecursiveAllocationRoot colors allocation.val i).val)) =
      ((signatures i).size-1,levelSlotRecursiveMarkBudget (signatures i),
        levelSlotRecursiveChildBudget (signatures i),(signatures i).absorbed,
        levelSlotRootChildFlag (signatures i).rootColor) :=
    Prod.ext (congrArg (fun size => size-1) (level_recursive_signature_fiber_size listing colors signatures allocation i))
      (Prod.ext (level_recursive_signature_actual_mark_budget listing colors signatures allocation i)
        (Prod.ext (level_recursive_signature_actual_child_budget listing colors signatures allocation i)
          (Prod.ext (level_recursive_signature_return_flag listing colors signatures allocation i)
            (level_recursive_signature_child_flag listing colors signatures allocation i))))
  have query := congrArg (fun coordinates : Nat × Nat × Nat × Bool × Bool =>
    weightedTableObservation (markedTowerLevelMappedInputSlot coordinates.1 coordinates.2.1 coordinates.2.2.1
      coordinates.2.2.2.1 coordinates.2.2.2.2) observe =
      markedTowerLevelFullInputObservation coordinates.1 coordinates.2.1 coordinates.2.2.1
        coordinates.2.2.2.1 coordinates.2.2.2.2 observe) coordinates
  exact Eq.mp query physical

end AllocatedFullKeyProduct

theorem marked_tower_level_mapped_product_run_ENTIRE_weighted_choice_observation
    (c : Nat) (B : Fin c → Type u) (choices : ∀ i,FiniteListing (B i))
    (weight : ∀ i,B i → Nat) (project : ∀ i,B i → MarkedTowerLevelMappedSlotKey)
    (tables : Fin c → FiniteWeightedTable MarkedTowerLevelMappedSlotKey)
    (complete : ∀ i observe, weightedTableObservation (tables i) observe =
      ((choices i).elements.map (fun a => (weight i a : Int)*observe (project i a))).sum)
    (stock : FiniteWeightedTable MarkedTowerLevelMappedSlotKey)
    (observe : MarkedTowerLevelMappedSlotKey → Int) :
    weightedTableObservation (markedTowerLevelMappedProductRun stock (List.ofFn tables)) observe =
      weightedTableObservation stock (fun seedKey =>
        ((generalPiListing (finListing c) choices).elements.map (fun word =>
          ((List.ofFn (fun i => weight i (word i))).prod : Int) *
            observe (markedTowerLevelMappedProductWord seedKey (fun i => project i (word i))))).sum) := by
  induction c generalizing stock with
  | zero =>
    have one : finiteCardinality ⟨generalPiListing (finListing 0) choices⟩ = 1 := by
      rw [cardinality_pi_general (finListing 0) (fun i => ⟨choices i⟩)]
      rfl
    change weightedTableObservation stock observe = _
    apply weighted_table_observation_congr
    intro seedKey
    simp only [markedTowerLevelMappedProductWord,List.ofFn_zero,List.prod_nil,Int.natCast_one,Int.one_mul,List.foldl_nil]
    rw [finite_listing_constant_integer,one]
    simp
  | succ c ih =>
    rw [List.ofFn_succ]
    change weightedTableObservation (markedTowerLevelMappedProductRun
      (markedTowerLevelMappedProductStep stock (tables 0)) (List.ofFn (fun i => tables i.succ))) observe = _
    rw [ih (fun i => B i.succ) (fun i => choices i.succ) (fun i => weight i.succ)
      (fun i => project i.succ) (fun i => tables i.succ) (fun i => complete i.succ)]
    rw [marked_tower_level_mapped_product_step_ENTIRE_observation]
    apply weighted_table_observation_congr
    intro seedKey
    rw [complete 0,marked_tower_level_mapped_product_ENTIRE_head_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro first _
    rw [←sum_map_mul_left_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro rest _
    simp only [List.ofFn_succ,List.prod_cons,Int.natCast_mul,Int.mul_assoc,
      markedTowerLevelMappedProductWord,List.foldl_cons,Fin.cases_zero,Fin.cases_succ]


abbrev MarkedTowerLevelFullOwnKey (signature : LevelSlotSignature) :=
  Sigma (fun key : LevelSlotRecursiveKey signature =>
    {bit : Bool // (levelFiniteRefinedEntry key).1-bitValue (levelFiniteRefinedEntry key).2=0 → bit=true})

noncomputable def markedTowerLevelFullOwnKeyListing (signature : LevelSlotSignature) :
    FiniteListing (MarkedTowerLevelFullOwnKey signature) :=
  sigmaListing (levelFiniteRefinedKeyListing (signature.size-1) (levelSlotRecursiveChildBudget signature))
    (fun key => subtypeListing boolListing (fun bit =>
      (levelFiniteRefinedEntry key).1-bitValue (levelFiniteRefinedEntry key).2=0 → bit=true))

def markedTowerLevelFullOwnKeyProjection (signature : LevelSlotSignature)
    (choice : MarkedTowerLevelFullOwnKey signature) : MarkedTowerLevelMappedSlotKey :=
  markedTowerLevelMappedSlotKey signature (levelFiniteRefinedReducedReturnKey choice.1) choice.2.val

def markedTowerLevelFullOwnKeyWeight (signature : LevelSlotSignature)
    (choice : MarkedTowerLevelFullOwnKey signature) : Nat :=
  levelRefinedNativeCoefficient (signature.size-1) (levelSlotRecursiveMarkBudget signature)
    (levelSlotRecursiveChildBudget signature) signature.absorbed choice.1

section FullKeyCartesian
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (signatures : Fin c → LevelSlotSignature)
    (allocation : LevelSignatureAllocationStratum listing h marks children ret c signatures)

include listing colors allocation in
theorem marked_tower_level_mapped_slot_ENTIRE_weighted_full_choice (i : Fin c)
    (observe : MarkedTowerLevelMappedSlotKey → Int) :
    weightedTableObservation (markedTowerLevelMappedSlot (signatures i)) observe =
      ((markedTowerLevelFullOwnKeyListing (signatures i)).elements.map (fun choice =>
        (markedTowerLevelFullOwnKeyWeight (signatures i) choice : Int) *
          observe (markedTowerLevelFullOwnKeyProjection (signatures i) choice))).sum := by
  rw [marked_tower_level_mapped_slot_ENTIRE_full_key_observation listing colors signatures allocation,
    markedTowerLevelFullOwnKeyListing,weighted_sigma_sum_integer]
  unfold markedTowerLevelFullInputObservation
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  dsimp only [markedTowerLevelFullOwnKeyWeight,markedTowerLevelFullOwnKeyProjection,markedTowerLevelMappedSlotKey]
  rw [sum_map_mul_left_integer]
  exact congrArg (fun value : Int => (levelRefinedNativeCoefficient ((signatures i).size-1)
    (levelSlotRecursiveMarkBudget (signatures i)) (levelSlotRecursiveChildBudget (signatures i))
    (signatures i).absorbed key : Int)*value)
      (marked_tower_level_mapped_own_bits_ENTIRE_choice_sum (levelFiniteRefinedEntry key) _).symm

include listing colors allocation in
theorem marked_tower_level_mapped_product_ENTIRE_weighted_full_choice
    (observe : MarkedTowerLevelMappedSlotKey → Int) :
    weightedTableObservation (markedTowerLevelMappedProduct (fun i => markedTowerLevelMappedSlot (signatures i))) observe =
      ((generalPiListing (finListing c) (fun i => markedTowerLevelFullOwnKeyListing (signatures i))).elements.map
        (fun word => ((List.ofFn (fun i => markedTowerLevelFullOwnKeyWeight (signatures i) (word i))).prod : Int) *
          observe (markedTowerLevelMappedProductWord ([],0) (fun i =>
            markedTowerLevelFullOwnKeyProjection (signatures i) (word i))))).sum := by
  exact (marked_tower_level_mapped_product_run_ENTIRE_weighted_choice_observation c _ _ _ _ _
    (marked_tower_level_mapped_slot_ENTIRE_weighted_full_choice listing colors signatures allocation)
    [(([],0),1)] observe).trans (by simp [weightedTableObservation])

end FullKeyCartesian

noncomputable def markedTowerLevelFullWordOwnListing {c : Nat} (signatures : Fin c → LevelSlotSignature)
    (word : ∀ i,LevelSlotRecursiveKey (signatures i)) :=
  generalPiListing (finListing c) (fun i => subtypeListing boolListing (fun bit =>
    (levelFiniteRefinedEntry (word i)).1-bitValue (levelFiniteRefinedEntry (word i)).2=0 → bit=true))

/-- Splitting complete key/own-bit words preserves coefficients even on empty
    or unsupported fibers. -/
theorem marked_tower_level_full_choice_ENTIRE_key_word_grouping {c : Nat}
    (signatures : Fin c → LevelSlotSignature)
    (observe : (∀ i,MarkedTowerLevelFullOwnKey (signatures i)) → Int) :
    ((generalPiListing (finListing c) (fun i => markedTowerLevelFullOwnKeyListing (signatures i))).elements.map
      (fun choices => ((List.ofFn (fun i => markedTowerLevelFullOwnKeyWeight (signatures i) (choices i))).prod : Int) *
        observe choices)).sum =
      ((levelSlotRecursiveKeyWordListing signatures).elements.map (fun word =>
        (levelSlotRecursiveCoefficientProduct signatures
          (fun i key => levelRefinedNativeCoefficient ((signatures i).size-1) (levelSlotRecursiveMarkBudget (signatures i))
            (levelSlotRecursiveChildBudget (signatures i)) (signatures i).absorbed key) word : Int) *
          ((markedTowerLevelFullWordOwnListing signatures word).elements.map
            (fun own => observe (fun i => ⟨word i,own i⟩))).sum)).sum := by
  let keys := fun i => levelFiniteRefinedKeyListing ((signatures i).size-1) (levelSlotRecursiveChildBudget (signatures i))
  let fibers := fun i (key : LevelSlotRecursiveKey (signatures i)) => subtypeListing boolListing (fun bit =>
    (levelFiniteRefinedEntry key).1-bitValue (levelFiniteRefinedEntry key).2=0 → bit=true)
  let target := sigmaListing (levelSlotRecursiveKeyWordListing signatures)
    (fun word => markedTowerLevelFullWordOwnListing signatures word)
  have split := weighted_sum_relabel_integer
    (generalPiListing (finListing c) (fun i => markedTowerLevelFullOwnKeyListing (signatures i))) target
    (dependentPiSigmaSplitLabels (fun i => LevelSlotRecursiveKey (signatures i)) (fun i key =>
      {bit : Bool // (levelFiniteRefinedEntry key).1-bitValue (levelFiniteRefinedEntry key).2=0 → bit=true}))
    (fun choices => ((List.ofFn (fun i => markedTowerLevelFullOwnKeyWeight (signatures i) (choices i))).prod : Int) * observe choices)
    (fun pair => (levelSlotRecursiveCoefficientProduct signatures
      (fun i key => levelRefinedNativeCoefficient ((signatures i).size-1) (levelSlotRecursiveMarkBudget (signatures i))
        (levelSlotRecursiveChildBudget (signatures i)) (signatures i).absorbed key) pair.1 : Int) *
      observe (fun i => ⟨pair.1 i,pair.2 i⟩)) (by
        intro choices
        simp only [levelSlotRecursiveCoefficientProduct,finListing,List.finRange,List.map_ofFn,Function.comp_def]
        rfl)
  rw [weighted_sigma_sum_integer] at split
  apply split.trans
  apply congrArg List.sum
  apply List.map_congr_left
  intro word _
  dsimp only
  exact sum_map_mul_left_integer _ _ _

section GroupedFullProduct
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (signatures : Fin c → LevelSlotSignature)
    (allocation : LevelSignatureAllocationStratum listing h marks children ret c signatures)
include listing colors allocation in
/-- Complete literal cartesian dictionary = ALL full-key coefficient products
    and ALL independently forced own bits, with reduced coordinates explicit. -/
theorem marked_tower_level_mapped_product_ENTIRE_full_key_word_observation
    (observe : MarkedTowerLevelMappedSlotKey → Int) :
    weightedTableObservation (markedTowerLevelMappedProduct (fun i => markedTowerLevelMappedSlot (signatures i))) observe =
      ((levelSlotRecursiveKeyWordListing signatures).elements.map (fun word =>
        (levelSlotRecursiveCoefficientProduct signatures
          (fun i key => levelRefinedNativeCoefficient ((signatures i).size-1) (levelSlotRecursiveMarkBudget (signatures i))
            (levelSlotRecursiveChildBudget (signatures i)) (signatures i).absorbed key) word : Int) *
          ((markedTowerLevelFullWordOwnListing signatures word).elements.map (fun own =>
            observe (markedTowerLevelMappedProductWord ([],0) (fun i => markedTowerLevelMappedSlotKey (signatures i)
              (levelFiniteRefinedReducedReturnKey (word i)) (own i).val)))).sum)).sum := by
  rw [marked_tower_level_mapped_product_ENTIRE_weighted_full_choice listing colors signatures allocation]
  exact marked_tower_level_full_choice_ENTIRE_key_word_grouping signatures _
end GroupedFullProduct

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical
universe u

/-- Support is derived for every nonzero native FULL coefficient, including
    all invalid numeric-budget zero cases. -/
theorem marked_tower_level_native_full_key_ENTIRE_nonzero_support (size mu chi : Nat) (present : Bool)
    (key : LevelFiniteRefinedKey size chi) (nonzero : levelRefinedNativeCoefficient size mu chi present key ≠ 0) :
    LevelFiniteRefinedFullReturnSupport key := by
  by_cases guard : mu+chi+bitValue present ≤ size
  · have all := fun key => marked_tower_level_full_key_ENTIRE_nonzero_support
      (levelNumericInputListing size mu chi present) (levelNumericInputColorSpec size mu chi present) key
    rw [level_numeric_input_parent_size size mu chi present guard,level_numeric_input_mark_count,
      level_numeric_input_child_count,level_numeric_input_return_flag] at all
    exact all key nonzero
  · exact False.elim (nonzero (level_refined_native_coefficient_invalid size mu chi present key guard))

/-- Literal full-return wrapper, with the source's nonreturn child word. -/
def markedTowerLevelLiteralParentFullReturn (key : MarkedTowerLevelLiteralParentKey) : Nat :=
  key.2.2.2 + bitValue key.2.1 + (key.2.2.1.map (fun tag => bitValue tag.2)).sum

def markedTowerLevelLiteralParentFullTargetCheck {bound chi : Nat}
    (target : LevelFiniteRefinedKey bound chi) (key : MarkedTowerLevelLiteralParentKey) : Bool :=
  decide ((key.1,key.2.1)=levelFiniteRefinedEntry target) &&
    (levelBoundedDegreeShotListing bound).elements.all (fun tag =>
      decide (key.2.2.1.count (tag.1.val,tag.2)=levelFiniteRefinedHistogram target (tag.1.val,tag.2))) &&
    decide (markedTowerLevelLiteralParentFullReturn key=levelFiniteRefinedReturn target)

theorem marked_tower_level_reduced_full_key_ENTIRE_return_mass {bound chi : Nat}
    (key : LevelFiniteRefinedKey bound chi) (supported : LevelFiniteRefinedFullReturnSupport key)
    (rootChild bit : Bool) :
    markedTowerLevelMappedReturnMass (markedTowerLevelMappedInputKey rootChild (levelFiniteRefinedReducedReturnKey key) bit) =
      levelFiniteRefinedReturn key := by
  rw [marked_tower_level_mapped_input_key_ENTIRE_return_mass,level_finite_refined_reduce_tracked_shots]
  exact Nat.sub_add_cancel supported

/-- Full Q is reconstructed after the entire literal product, not identified
    with reduced qbar. Every root and child return shot is retained. -/
theorem marked_tower_level_literal_parent_ENTIRE_full_return {c : Nat}
    (dimensions budgets : Fin c → Nat) (rootChild own : Fin c → Bool)
    (keys : ∀ i,LevelFiniteRefinedKey (dimensions i) (budgets i))
    (supported : ∀ i,LevelFiniteRefinedFullReturnSupport (keys i))
    (assembly : Nat × Nat × Bool) (present : Bool)
    (guard : markedTowerLevelLiteralAssemblyGuard present assembly=true) :
    markedTowerLevelLiteralParentFullReturn (markedTowerLevelLiteralParentKey present assembly
      (markedTowerLevelMappedProductWord ([],0) (fun i =>
        markedTowerLevelMappedInputKey (rootChild i) (levelFiniteRefinedReducedReturnKey (keys i)) (own i)))) =
      levelRecursiveArithmeticReturn (finListing c).elements assembly (fun i => levelFiniteRefinedReturn (keys i)) := by
  have mass := marked_tower_level_mapped_product_word_ENTIRE_return_mass ([],0) (fun i =>
    markedTowerLevelMappedInputKey (rootChild i) (levelFiniteRefinedReducedReturnKey (keys i)) (own i))
  have each := fun i => marked_tower_level_reduced_full_key_ENTIRE_return_mass (keys i) (supported i) (rootChild i) (own i)
  simp only [each] at mass
  have zero : markedTowerLevelMappedReturnMass ([],0)=0 := rfl
  rw [zero,Nat.zero_add] at mass
  unfold markedTowerLevelMappedReturnMass at mass
  have pins : present=false → assembly.2.1=0 ∧ assembly.2.2=false := by
    intro absent
    simpa [markedTowerLevelLiteralAssemblyGuard,absent] using guard
  unfold markedTowerLevelLiteralParentFullReturn markedTowerLevelLiteralParentKey levelRecursiveArithmeticReturn
  simp only [finListing,List.finRange,List.map_ofFn,Function.comp_def]
  cases present
  · obtain ⟨rin,rd⟩ := pins rfl
    have bitzero : bitValue false=0 := rfl
    simp only [Bool.false_eq_true,ite_false,rin,rd,bitzero]
    omega
  · simp only [ite_true]
    omega

/-- Every finite target coordinate agrees with the recursive arithmetic
    selection check on the actual source parent update. -/
theorem marked_tower_level_literal_parent_ENTIRE_target_check {c bound chi : Nat}
    (signatures : Fin c → LevelSlotSignature) (keys : ∀ i,LevelSlotRecursiveKey (signatures i))
    (own : Fin c → Bool) (supported : ∀ i,LevelFiniteRefinedFullReturnSupport (keys i))
    (assembly : Nat × Nat × Bool) (present : Bool)
    (guard : markedTowerLevelLiteralAssemblyGuard present assembly=true)
    (target : LevelFiniteRefinedKey bound chi) :
    markedTowerLevelLiteralParentFullTargetCheck target (markedTowerLevelLiteralParentKey present assembly
      (markedTowerLevelMappedProductWord ([],0) (fun i => markedTowerLevelMappedSlotKey (signatures i)
        (levelFiniteRefinedReducedReturnKey (keys i)) (own i)))) =
      levelRecursiveFiniteSelectionCheck (finListing c).elements assembly
        (fun i => levelSlotRootChildFlag (signatures i).rootColor) (fun i => (signatures i).size-1)
        (fun i => levelSlotRecursiveChildBudget (signatures i)) keys own target := by
  have entry : (assembly.1,if present then assembly.2.2 else false)=levelRecursiveArithmeticEntry assembly := by
    cases present
    · have pins : assembly.2.1=0 ∧ assembly.2.2=false := by
        simpa [markedTowerLevelLiteralAssemblyGuard] using guard
      simp [levelRecursiveArithmeticEntry,pins.2]
    · rfl
  have histogram : ∀ tag, (markedTowerLevelMappedProductWord ([],0) (fun i => markedTowerLevelMappedSlotKey (signatures i)
      (levelFiniteRefinedReducedReturnKey (keys i)) (own i))).1.count tag =
      levelRecursiveArithmeticChildren (finListing c).elements (fun i => levelSlotRootChildFlag (signatures i).rootColor)
        (fun i => levelFiniteRefinedEntry (keys i)) (fun i => levelFiniteRefinedHistogram (keys i)) own tag := by
    intro tag
    exact marked_tower_level_mapped_product_word_ENTIRE_native_histogram _ _ _ _ _ tag
  have returned := marked_tower_level_literal_parent_ENTIRE_full_return _ _
    (fun i => levelSlotRootChildFlag (signatures i).rootColor) own keys supported assembly present guard
  change markedTowerLevelLiteralParentFullReturn (markedTowerLevelLiteralParentKey present assembly
    (markedTowerLevelMappedProductWord ([],0) (fun i => markedTowerLevelMappedSlotKey (signatures i)
      (levelFiniteRefinedReducedReturnKey (keys i)) (own i)))) = _ at returned
  unfold markedTowerLevelLiteralParentFullTargetCheck levelRecursiveFiniteSelectionCheck
  rw [returned]
  simp only [markedTowerLevelLiteralParentKey,entry,histogram]


/-- Independently forced per-slot bits and the complete finite own-bit loop
    have BOTH maps after the parent selection test. -/
def markedTowerLevelFullOwnSelectedLabels {c bound chi : Nat}
    (signatures : Fin c → LevelSlotSignature) (word : ∀ i,LevelSlotRecursiveKey (signatures i))
    (assembly : Nat × Nat × Bool) (target : LevelFiniteRefinedKey bound chi) :
    LabelIso
      {own : ∀ i,{bit : Bool // (levelFiniteRefinedEntry (word i)).1-bitValue (levelFiniteRefinedEntry (word i)).2=0 → bit=true} //
        levelRecursiveFiniteSelectionCheck (finListing c).elements assembly
          (fun i => levelSlotRootChildFlag (signatures i).rootColor) (fun i => (signatures i).size-1)
          (fun i => levelSlotRecursiveChildBudget (signatures i)) word (fun i => (own i).val) target=true}
      (LevelRecursiveFiniteSelectedOwn (finListing c).elements assembly
        (fun i => levelSlotRootChildFlag (signatures i).rootColor) (fun i => (signatures i).size-1)
        (fun i => levelSlotRecursiveChildBudget (signatures i)) word target) where
  forward own := ⟨fun i => (own.val i).val, by
    apply Bool.and_eq_true_iff.mpr
    exact ⟨(level_recursive_finite_own_rule_check (finListing c) _ _).mpr
      (fun i => (own.val i).property),own.property⟩⟩
  backward own := ⟨fun i => ⟨own.val i, by
    have rule := (Bool.and_eq_true_iff.mp own.property).1
    exact (level_recursive_finite_own_rule_check (finListing c) _ _).mp rule i⟩,
      (Bool.and_eq_true_iff.mp own.property).2⟩
  left_inverse own := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    rfl
  right_inverse own := Subtype.ext rfl

/-- The source's permitted own-bit choices count precisely the complete
    recursive own-bit coefficient for every full-key word. -/
theorem marked_tower_level_full_own_word_ENTIRE_selection_count {c bound chi : Nat}
    (signatures : Fin c → LevelSlotSignature) (word : ∀ i,LevelSlotRecursiveKey (signatures i))
    (assembly : Nat × Nat × Bool) (target : LevelFiniteRefinedKey bound chi) :
    ((markedTowerLevelFullWordOwnListing signatures word).elements.map (fun own =>
      if levelRecursiveFiniteSelectionCheck (finListing c).elements assembly
        (fun i => levelSlotRootChildFlag (signatures i).rootColor) (fun i => (signatures i).size-1)
        (fun i => levelSlotRecursiveChildBudget (signatures i)) word (fun i => (own i).val) target then (1:Int) else 0)).sum =
      (levelSlotRecursiveOwnCount signatures assembly word target : Int) := by
  let selected := subtypeListing (markedTowerLevelFullWordOwnListing signatures word) (fun own =>
    levelRecursiveFiniteSelectionCheck (finListing c).elements assembly
      (fun i => levelSlotRootChildFlag (signatures i).rootColor) (fun i => (signatures i).size-1)
      (fun i => levelSlotRecursiveChildBudget (signatures i)) word (fun i => (own i).val) target=true)
  let whole := levelRecursiveFiniteOwnListing (finListing c) assembly
    (fun i => levelSlotRootChildFlag (signatures i).rootColor) (fun i => (signatures i).size-1)
    (fun i => levelSlotRecursiveChildBudget (signatures i)) word target
  have filtered := weighted_subtype_sum_integer (markedTowerLevelFullWordOwnListing signatures word)
    (fun own => levelRecursiveFiniteSelectionCheck (finListing c).elements assembly
      (fun i => levelSlotRootChildFlag (signatures i).rootColor) (fun i => (signatures i).size-1)
      (fun i => levelSlotRecursiveChildBudget (signatures i)) word (fun i => (own i).val) target=true) (fun _ => (1:Int))
  change ((markedTowerLevelFullWordOwnListing signatures word).elements.map (fun own =>
    if levelRecursiveFiniteSelectionCheck (finListing c).elements assembly
      (fun i => levelSlotRootChildFlag (signatures i).rootColor) (fun i => (signatures i).size-1)
      (fun i => levelSlotRecursiveChildBudget (signatures i)) word (fun i => (own i).val) target then (1:Int) else 0)).sum = _
  have ones : (selected.elements.map (fun _ => (1:Int))).sum=(finiteCardinality ⟨selected⟩ : Int) := finite_listing_ones_integer selected
  have fibers := cardinality_bijection ⟨selected⟩ ⟨whole⟩
    (markedTowerLevelFullOwnSelectedLabels signatures word assembly target).forward
    (markedTowerLevelFullOwnSelectedLabels signatures word assembly target).backward
    (markedTowerLevelFullOwnSelectedLabels signatures word assembly target).left_inverse
    (markedTowerLevelFullOwnSelectedLabels signatures word assembly target).right_inverse
  have count : finiteCardinality ⟨whole⟩=levelSlotRecursiveOwnCount signatures assembly word target :=
    (cardinality_from_listing ⟨whole⟩ whole).trans (level_recursive_finite_own_listing_length (finListing c) assembly _ _ _ word target)
  exact filtered.symm.trans (ones.trans (congrArg (fun n : Nat => (n:Int)) (fibers.trans count)))

/-- The actual source parent predicate, all original shot coordinates, and
    complete forced own-bit population give the genuine convolution own factor. -/
theorem marked_tower_level_literal_parent_ENTIRE_own_count {c bound chi : Nat}
    (signatures : Fin c → LevelSlotSignature) (word : ∀ i,LevelSlotRecursiveKey (signatures i))
    (supported : ∀ i,LevelFiniteRefinedFullReturnSupport (word i))
    (assembly : Nat × Nat × Bool) (present : Bool)
    (guard : markedTowerLevelLiteralAssemblyGuard present assembly=true)
    (target : LevelFiniteRefinedKey bound chi) :
    ((markedTowerLevelFullWordOwnListing signatures word).elements.map (fun own =>
      if markedTowerLevelLiteralParentFullTargetCheck target (markedTowerLevelLiteralParentKey present assembly
        (markedTowerLevelMappedProductWord ([],0) (fun i => markedTowerLevelMappedSlotKey (signatures i)
          (levelFiniteRefinedReducedReturnKey (word i)) (own i).val))) then (1:Int) else 0)).sum =
      (levelSlotRecursiveOwnCount signatures assembly word target : Int) := by
  simp only [marked_tower_level_literal_parent_ENTIRE_target_check signatures word _ supported assembly present guard target]
  exact marked_tower_level_full_own_word_ENTIRE_selection_count signatures word assembly target

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical
universe u

section LiteralConvolution
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (signatures : Fin c → LevelSlotSignature)
    (allocation : LevelSignatureAllocationStratum listing h marks children ret c signatures)

include listing colors allocation in
/-- END-TO-END packed assembly/filter, absent-return guard, complete literal
    cartesian dictionaries and parent full-return observation equal the ENTIRE
    native ALL-key convolution. No support or desired grammar is assumed. -/
theorem marked_tower_level_literal_assembly_product_ENTIRE_full_target_convolution
    {bound chi : Nat} (target : LevelFiniteRefinedKey bound chi) :
    weightedTableObservation (markedTowerLevelLiteralAssemblyProduct signatures
      (levelSlotRecursiveFreeCount (listing.elements.length-1) signatures)
      (levelSlotRecursiveResidualReturn ret.isSome signatures))
        (fun key => if markedTowerLevelLiteralParentFullTargetCheck target key then 1 else 0) =
      (levelSlotRecursiveCoefficientConvolution signatures
        (levelSlotRecursiveFreeCount (listing.elements.length-1) signatures)
        (levelSlotRecursiveResidualReturn ret.isSome signatures) target
        (fun i key => levelRefinedNativeCoefficient ((signatures i).size-1)
          (levelSlotRecursiveMarkBudget (signatures i)) (levelSlotRecursiveChildBudget (signatures i))
          (signatures i).absorbed key) : Int) := by
  rw [←level_recursive_signature_free_count listing colors signatures allocation,
    ←level_recursive_signature_residual_return_flag listing colors signatures allocation,
    marked_tower_level_literal_assembly_product_ENTIRE_loop_observation,
    marked_tower_level_literal_assembly_ENTIRE_table_observation]
  unfold levelSlotRecursiveCoefficientConvolution
  rw [←sum_map_nat_cast]
  apply congrArg List.sum
  apply List.map_congr_left
  intro assembly _
  rw [Int.natCast_mul]
  by_cases zero : levelSlotRecursiveAssemblyCoefficient signatures
      (levelRecursiveAllocationFreeCount listing colors allocation.val)
      (levelRecursiveAllocationAssemblyReturn listing colors allocation.val).isSome
      (levelAssemblyFinitePlainKeyValue assembly)=0
  · simp only [zero,Int.natCast_zero,Int.zero_mul]
  · have guard : markedTowerLevelLiteralAssemblyGuard
        (levelRecursiveAllocationAssemblyReturn listing colors allocation.val).isSome
        (levelAssemblyFinitePlainKeyValue assembly)=true := by
      apply Classical.byContradiction
      intro rejected
      have gate := marked_tower_level_literal_assembly_ENTIRE_guarded_coefficient signatures
        (levelRecursiveAllocationAssemblyReturn listing colors allocation.val) (levelAssemblyFinitePlainKeyValue assembly)
      rw [ite_eq_right rejected] at gate
      exact zero (Int.ofNat_inj.mp gate.symm)
    apply congrArg (fun value : Int => (levelSlotRecursiveAssemblyCoefficient signatures
      (levelRecursiveAllocationFreeCount listing colors allocation.val)
      (levelRecursiveAllocationAssemblyReturn listing colors allocation.val).isSome
      (levelAssemblyFinitePlainKeyValue assembly) : Int)*value)
    rw [marked_tower_level_mapped_product_ENTIRE_full_key_word_observation listing colors signatures allocation,
      ←sum_map_nat_cast]
    apply congrArg List.sum
    apply List.map_congr_left
    intro word _
    rw [Int.natCast_mul]
    by_cases empty : levelSlotRecursiveCoefficientProduct signatures
        (fun i key => levelRefinedNativeCoefficient ((signatures i).size-1)
          (levelSlotRecursiveMarkBudget (signatures i)) (levelSlotRecursiveChildBudget (signatures i))
          (signatures i).absorbed key) word=0
    · simp only [empty,Int.natCast_zero,Int.zero_mul]
    · have supported : ∀ i,LevelFiniteRefinedFullReturnSupport (word i) := by
        intro i
        apply marked_tower_level_native_full_key_ENTIRE_nonzero_support
        exact nat_product_nonzero_at_member (finListing c).elements _ empty i ((finListing c).complete i)
      rw [marked_tower_level_literal_parent_ENTIRE_own_count signatures word supported
        (levelAssemblyFinitePlainKeyValue assembly)
        (levelRecursiveAllocationAssemblyReturn listing colors allocation.val).isSome guard target]

end LiteralConvolution
end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical
universe u

theorem marked_tower_level_literal_label_product_ENTIRE_complete_factor {k c : Nat}
    (mu chi phi : Nat) (present : Bool) (word : LevelSlotSignatureWord k c)
    (guard : levelSlotSignatureBudgetGuard mu chi present (levelSlotSignatureWordList word)=true) :
    markedTowerLevelLiteralWordLabelProduct mu chi phi present (levelSlotSignatureWordList word) =
      levelCompleteSlotLabelFactor mu chi phi present (levelSlotSignatureWordList word) := by
  rw [marked_tower_level_word_ENTIRE_raw_list,marked_tower_level_literal_label_product_ENTIRE_bounded]
  rw [marked_tower_level_source_word_label_product_ENTIRE_sequential]
  · rw [levelCompleteSlotLabelFactor,ite_eq_left (by simpa only [marked_tower_level_word_ENTIRE_raw_list] using guard)]
  · intro signature member
    obtain ⟨i,same⟩ := List.mem_ofFn.mp member
    rw [←same]
    exact (word.property i).2
  · simpa only [marked_tower_level_word_ENTIRE_raw_list] using guard

section LiteralSourceDFS
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (target : LevelFiniteRefinedKey (listing.elements.length-1) (selectionSize listing.elements children))

/-- The complete literal packed assembly and mapped child dictionaries,
    observed at the FULL parent key, with the source's sequential labels. -/
noncomputable def markedTowerLevelLiteralSourceDFSWordWeight (c : Nat) (rows : List LevelSlotSignature) : Nat :=
  let signatures := markedTowerLevelLiteralWordArray c rows
  markedTowerLevelLiteralWordLabelProduct (selectionSize listing.elements marks) (selectionSize listing.elements children)
    (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome rows *
  (weightedTableObservation (markedTowerLevelLiteralAssemblyProduct signatures
    (levelSlotRecursiveFreeCount (listing.elements.length-1) signatures)
    (levelSlotRecursiveResidualReturn ret.isSome signatures))
      (fun key => if markedTowerLevelLiteralParentFullTargetCheck target key then 1 else 0)).toNat

include colors in
/-- No allocation is supplied: a nonzero actual label factor derives a
    physical allocation; empty allocation strata contribute zero on both sides. -/
theorem marked_tower_level_literal_source_DFS_word_ENTIRE_native {c : Nat}
    (word : LevelSlotSignatureWord (listing.elements.length-1) c)
    (guard : levelSlotSignatureBudgetGuard (selectionSize listing.elements marks) (selectionSize listing.elements children)
      ret.isSome (levelSlotSignatureWordList word)=true) :
    markedTowerLevelLiteralSourceDFSWordWeight (h := h) (marks := marks) (ret := ret) listing target c
        (levelSlotSignatureWordList word) =
      markedTowerLevelLiteralDFSWordWeight (h := h) (marks := marks) (ret := ret) listing target c
        (levelSlotSignatureWordList word) := by
  unfold markedTowerLevelLiteralSourceDFSWordWeight markedTowerLevelLiteralDFSWordWeight
  dsimp only
  by_cases zero : levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome (levelSlotSignatureWordList word)=0
  · rw [marked_tower_level_literal_label_product_ENTIRE_complete_factor _ _ _ _ word guard,zero]
    simp only [Nat.zero_mul]
  · let signatures := fun i => (word.val i).val
    have nonempty : (levelSignatureAllocationStratumListing listing colors c signatures).elements ≠ [] := by
      intro empty
      have counted := level_signature_allocation_stratum_count listing colors c signatures
      have sized := cardinality_from_listing ⟨levelSignatureAllocationStratumListing listing colors c signatures⟩
        (levelSignatureAllocationStratumListing listing colors c signatures)
      rw [empty] at sized
      exact zero (counted.symm.trans sized)
    obtain ⟨allocation,member⟩ := List.exists_mem_of_ne_nil _ nonempty
    rw [marked_tower_level_literal_word_array_ENTIRE_word,
      marked_tower_level_literal_assembly_product_ENTIRE_full_target_convolution listing colors signatures allocation target]
    rfl

include colors in
/-- Every actual visited source word has the exact literal assembly/product
    weight. Bounds, budget, support and the physical allocation are derived
    from the real remaining-state DFS, never supplied as a grammar. -/
theorem marked_tower_level_literal_source_DFS_visited_ENTIRE_native {c : Nat} (rows : List LevelSlotSignature)
    (member : rows ∈ markedTowerLevelLiteralDescriptorDFS c (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome none) :
    markedTowerLevelLiteralSourceDFSWordWeight (h := h) (marks := marks) (ret := ret) listing target c rows =
      markedTowerLevelLiteralDFSWordWeight (h := h) (marks := marks) (ret := ret) listing target c rows := by
  have permutation := marked_tower_level_literal_DFS_ENTIRE_permutation c (listing.elements.length-1)
    (selectionSize listing.elements marks) (selectionSize listing.elements children)
    (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome
    (none : Option (LevelBoundedSlotSignature (listing.elements.length-1))) (Nat.le_refl _)
    (marked_tower_level_DFS_ENTIRE_initial_populations listing colors)
  obtain ⟨bounded,visited,same⟩ := List.mem_map.mp (permutation.mem_iff.mp member)
  let word := markedTowerLevelDFSVisitedWord c (listing.elements.length-1)
    (selectionSize listing.elements marks) (selectionSize listing.elements children)
    (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome
    (marked_tower_level_DFS_ENTIRE_initial_populations listing colors) ⟨bounded,visited⟩
  have actual : levelSlotSignatureWordList word.val.val=rows := by
    rw [marked_tower_level_word_ENTIRE_raw_list,marked_tower_level_DFS_visited_word_ENTIRE_list,same]
  rw [←actual]
  apply marked_tower_level_literal_source_DFS_word_ENTIRE_native listing colors target word.val.val
  rw [marked_tower_level_word_ENTIRE_raw_list,marked_tower_level_DFS_visited_word_ENTIRE_list]
  exact ((marked_tower_level_descriptor_DFS_ENTIRE_membership c (listing.elements.length-1)
    (selectionSize listing.elements marks) (selectionSize listing.elements children)
    (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome none bounded
    (marked_tower_level_DFS_ENTIRE_initial_populations listing colors)).mp visited).2.2.2.1

noncomputable def markedTowerLevelLiteralSourceDFSNumerator (c : Nat) : Nat :=
  ((markedTowerLevelMappedPrunedDFS c (listing.elements.length-1)
    (selectionSize listing.elements marks) (selectionSize listing.elements children)
    (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome none).map (fun rows =>
      (Factorial c / markedTowerLevelLiteralCounterFactor rows) *
        markedTowerLevelLiteralSourceDFSWordWeight (h := h) (marks := marks) (ret := ret) listing target c rows)).sum

include colors in
theorem marked_tower_level_literal_source_DFS_ENTIRE_numerator (c : Nat) :
    markedTowerLevelLiteralSourceDFSNumerator (h := h) (marks := marks) (ret := ret) listing target c =
      markedTowerLevelMappedPrunedDFSNumerator (h := h) (marks := marks) (ret := ret) listing target c := by
  unfold markedTowerLevelLiteralSourceDFSNumerator markedTowerLevelMappedPrunedDFSNumerator
  apply congrArg List.sum
  apply List.map_congr_left
  intro rows member
  rw [marked_tower_level_mapped_pruned_DFS_ENTIRE_filter] at member
  rw [marked_tower_level_literal_source_DFS_visited_ENTIRE_native listing colors target rows (List.mem_filter.mp member).1]

include colors in
/-- ENTIRE packed assembly/mapped child/actual pruned DFS execution, sequential
    physical labels and repeated-descriptor factors count the original cone
    stratum after exact J! division, with zero remainder. -/
theorem marked_tower_level_literal_source_DFS_ENTIRE_original_graph_divmod (c : Nat) :
    markedTowerLevelLiteralSourceDFSNumerator (h := h) (marks := marks) (ret := ret) listing target c / Factorial c =
      finiteCardinality ⟨levelMarkedGraphConeStratumListing listing h (fun v => marks v ∨ children v) ret c
        (levelMarkedRefinedGraphSelection listing h marks children ret
          (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target))⟩ ∧
    markedTowerLevelLiteralSourceDFSNumerator (h := h) (marks := marks) (ret := ret) listing target c % Factorial c=0 := by
  rw [marked_tower_level_literal_source_DFS_ENTIRE_numerator listing colors target c]
  exact marked_tower_level_mapped_pruned_DFS_ENTIRE_original_graph_divmod listing colors target c

noncomputable def markedTowerLevelLiteralSourceDFSCompleteCoefficient : Nat :=
  ((finListing (listing.elements.length-1+1)).elements.map (fun c =>
    markedTowerLevelLiteralSourceDFSNumerator (h := h) (marks := marks) (ret := ret) listing target c.val / Factorial c.val)).sum

include colors in
/-- All FULL keys and all orders: the complete literal level source, before
    cache threading, counts the ENTIRE original marked graph population. -/
theorem marked_tower_level_literal_source_DFS_ENTIRE_original_graph_count :
    markedTowerLevelLiteralSourceDFSCompleteCoefficient (h := h) (marks := marks) (ret := ret) listing target =
      finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) ret)
        (levelMarkedRefinedGraphSelection listing h marks children ret
          (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target))⟩ := by
  have same : markedTowerLevelLiteralSourceDFSCompleteCoefficient (h := h) (marks := marks) (ret := ret) listing target =
      markedTowerLevelMappedPrunedDFSCompleteCoefficient (h := h) (marks := marks) (ret := ret) listing target := by
    unfold markedTowerLevelLiteralSourceDFSCompleteCoefficient markedTowerLevelMappedPrunedDFSCompleteCoefficient
    simp only [marked_tower_level_literal_source_DFS_ENTIRE_numerator listing colors target]
  exact same.trans (marked_tower_level_mapped_pruned_DFS_ENTIRE_original_graph_count listing colors target)

include colors in
theorem marked_tower_level_literal_source_DFS_ENTIRE_original_native_coefficient :
    markedTowerLevelLiteralSourceDFSCompleteCoefficient (h := h) (marks := marks) (ret := ret) listing target =
      levelRefinedNativeCoefficient (listing.elements.length-1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome target :=
  (marked_tower_level_literal_source_DFS_ENTIRE_original_graph_count listing colors target).trans
    (level_marked_input_native_coefficient_count listing colors target)

end LiteralSourceDFS
end ReducibleFlow.Formal

/-! FR516: Prefix-ordered stateful level execution joins the ENTIRE original
    census under explicit smaller-child/assembly query contracts. Cold recursive
    memo calls and raw dictionary support are still separate obligations. -/

namespace ReducibleFlow.Formal
open Classical
universe u v w

/-- Ordered state threading: the next sibling sees the preceding entire
    subtree's cache, including queries on chosenes that yield no leaf. -/
def markedTowerLevelStateFlatMap {A : Type u} {B : Type v} {Cache : Type w}
    (visit : A → Cache → List B × Cache) : List A → Cache → List B × Cache
  | [],cache => ([],cache)
  | a::rest,cache =>
      let first := visit a cache
      let later := markedTowerLevelStateFlatMap visit rest first.2
      (first.1 ++ later.1,later.2)

theorem marked_tower_level_state_flatMap_ENTIRE_execution
    {A : Type u} {B : Type v} {Cache : Type w}
    (models : Cache → Prop) (visit : A → Cache → List B × Cache)
    (emit : A → List B) (xs : List A)
    (correct : ∀ a ∈ xs,∀ cache,models cache →
      (visit a cache).1=emit a ∧ models (visit a cache).2)
    (cache : Cache) (valid : models cache) :
    (markedTowerLevelStateFlatMap visit xs cache).1=xs.flatMap emit ∧
      models (markedTowerLevelStateFlatMap visit xs cache).2 := by
  induction xs generalizing cache with
  | nil => exact ⟨rfl,valid⟩
  | cons a rest ih =>
    have first := correct a List.mem_cons_self cache valid
    have later := ih (fun b member => correct b (List.mem_cons_of_mem a member)) _ first.2
    exact ⟨by change (visit a cache).1 ++ _ = _; rw [first.1,later.1]; rfl,later.2⟩

abbrev MarkedTowerLevelExecutedLeaf :=
  List LevelSlotSignature × FiniteWeightedTable MarkedTowerLevelLiteralParentKey

/-- Payload assembled from the tables actually returned by child and assembly
    queries, with the literal sorted cartesian product and parent update. -/
def markedTowerLevelExecutedLeafTable
    (slots : List (FiniteWeightedTable MarkedTowerLevelMappedSlotKey))
    (assembly : FiniteWeightedTable (Nat × Nat × Bool)) (present : Bool) :
    FiniteWeightedTable MarkedTowerLevelLiteralParentKey :=
  weightedTableCompact (weightedTableBind assembly (fun key =>
    weightedTablePushforward (markedTowerLevelLiteralParentKey present key)
      (markedTowerLevelMappedProductRun [(([],0),1)] slots)))

/-- The real chosen order: query a child, prune if empty, recurse, then visit
    the next sibling; query assembly only at a budget-accepted leaf. -/
noncomputable def markedTowerLevelCachedDFS {Cache : Type w}
    (slotQuery : LevelSlotSignature → Cache → FiniteWeightedTable MarkedTowerLevelMappedSlotKey × Cache)
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → Cache →
      FiniteWeightedTable (Nat × Nat × Bool) × Cache) :
    Nat → Nat → Nat → Nat → Nat → Bool → Option LevelSlotSignature →
      List LevelSlotSignature → List (FiniteWeightedTable MarkedTowerLevelMappedSlotKey) →
      Cache → List MarkedTowerLevelExecutedLeaf × Cache
  | 0,size,mu,chi,phi,present,_,rows,slots,cache =>
      if mu=0 ∧ chi=0 ∧ size-bitValue present=phi then
        let queried := assemblyQuery rows size present cache
        ([(rows,markedTowerLevelExecutedLeafTable slots queried.1 present)],queried.2)
      else ([],cache)
  | left+1,size,mu,chi,phi,present,previous,rows,slots,cache =>
      markedTowerLevelStateFlatMap (fun signature current =>
        let queried := slotQuery signature current
        if queried.1=[] then ([],queried.2) else
          markedTowerLevelCachedDFS slotQuery assemblyQuery left (size-signature.size)
            (mu-signature.markCount) (chi-signature.childCount) (phi-levelSlotSignatureFiller signature)
            (markedTowerLevelRemainingReturn present signature.absorbed) (some signature)
            (rows++[signature]) (slots++[queried.1]) queried.2)
        (markedTowerLevelLiteralSourceSteps size mu chi phi present previous) cache

def markedTowerLevelCompletePrefixLeaf (size : Nat) (present : Bool)
    (rows : List LevelSlotSignature) : MarkedTowerLevelExecutedLeaf :=
  (rows,markedTowerLevelExecutedLeafTable (rows.map markedTowerLevelMappedSlot)
    (markedTowerLevelLiteralAssemblyTable (markedTowerLevelLiteralWordArray rows.length rows)
      (size-(rows.map LevelSlotSignature.size).sum)
      (decide (bitValue present-(rows.map (fun sig => bitValue sig.absorbed)).sum=1)))
    (decide (bitValue present-(rows.map (fun sig => bitValue sig.absorbed)).sum=1)))

theorem marked_tower_level_bool_ENTIRE_value_eq (first second : Bool)
    (same : bitValue first=bitValue second) : first=second := by
  cases first <;> cases second <;> simp_all [bitValue]

theorem marked_tower_level_bool_ENTIRE_recover (present : Bool) :
    decide (bitValue present=1)=present := by cases present <;> rfl

theorem marked_tower_level_literal_array_ENTIRE_list (rows : List LevelSlotSignature) :
    List.ofFn (markedTowerLevelLiteralWordArray rows.length rows)=rows := by
  have same : markedTowerLevelLiteralWordArray rows.length rows=
      fun i : Fin rows.length => rows[i.val] := by
    funext i
    simp only [markedTowerLevelLiteralWordArray,List.getElem?_eq_getElem i.isLt,Option.getD_some]
  rw [same,List.ofFn_getElem]

/-- Child correctness is required only on genuinely smaller queries. This
    contract does not assert that cold recursive calls have been discharged. -/
theorem marked_tower_level_cached_DFS_ENTIRE_execution {Cache : Type w}
    (bound : Nat) (originalReturn : Bool) (models : Cache → Prop)
    (slotQuery : LevelSlotSignature → Cache → FiniteWeightedTable MarkedTowerLevelMappedSlotKey × Cache)
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → Cache →
      FiniteWeightedTable (Nat × Nat × Bool) × Cache)
    (slotCorrect : ∀ signature,0<signature.size → signature.size-1<bound →
      ∀ cache,models cache → (slotQuery signature cache).1=markedTowerLevelMappedSlot signature ∧
        models (slotQuery signature cache).2)
    (assemblyCorrect : ∀ rows size present cache,models cache →
      (assemblyQuery rows size present cache).1=
        markedTowerLevelLiteralAssemblyTable (markedTowerLevelLiteralWordArray rows.length rows) size present ∧
      models (assemblyQuery rows size present cache).2)
    (left size mu chi phi : Nat) (present : Bool) (previous : Option LevelSlotSignature)
    (chosen : List LevelSlotSignature) (slots : List (FiniteWeightedTable MarkedTowerLevelMappedSlotKey))
    (cache : Cache) (valid : models cache)
    (sizeInvariant : size=bound-(chosen.map LevelSlotSignature.size).sum)
    (returnInvariant : bitValue present=bitValue originalReturn-(chosen.map (fun sig => bitValue sig.absorbed)).sum)
    (slotInvariant : slots=chosen.map markedTowerLevelMappedSlot) :
    (markedTowerLevelCachedDFS slotQuery assemblyQuery left size mu chi phi present previous chosen slots cache).1=
      (markedTowerLevelMappedPrunedDFS left size mu chi phi present previous).map
        (fun rest => markedTowerLevelCompletePrefixLeaf bound originalReturn (chosen++rest)) ∧
    models (markedTowerLevelCachedDFS slotQuery assemblyQuery left size mu chi phi present previous chosen slots cache).2 := by
  induction left generalizing size mu chi phi present previous chosen slots cache with
  | zero =>
    unfold markedTowerLevelCachedDFS markedTowerLevelMappedPrunedDFS
    split
    · have queried := assemblyCorrect chosen size present cache valid
      have returnSame : decide (bitValue originalReturn-(chosen.map (fun sig => bitValue sig.absorbed)).sum=1)=present := by
        rw [←returnInvariant,marked_tower_level_bool_ENTIRE_recover]
      refine ⟨?_,queried.2⟩
      simp only [List.map_cons,List.map_nil]
      rw [List.append_nil]
      unfold markedTowerLevelCompletePrefixLeaf
      rw [queried.1,slotInvariant,←sizeInvariant,returnSame]
    · exact ⟨rfl,valid⟩
  | succ left ih =>
    let steps := markedTowerLevelLiteralSourceSteps size mu chi phi present previous
    let visit := fun signature current =>
      let queried := slotQuery signature current
      if queried.1=[] then ([],queried.2) else
        markedTowerLevelCachedDFS slotQuery assemblyQuery left (size-signature.size)
          (mu-signature.markCount) (chi-signature.childCount) (phi-levelSlotSignatureFiller signature)
          (markedTowerLevelRemainingReturn present signature.absorbed) (some signature)
          (chosen++[signature]) (slots++[queried.1]) queried.2
    let emit := fun signature =>
      if markedTowerLevelMappedSlot signature=[] then [] else
        (markedTowerLevelMappedPrunedDFS left (size-signature.size) (mu-signature.markCount)
          (chi-signature.childCount) (phi-levelSlotSignatureFiller signature)
          (markedTowerLevelRemainingReturn present signature.absorbed) (some signature)).map
          (fun rest => markedTowerLevelCompletePrefixLeaf bound originalReturn (chosen++signature::rest))
    have visits : ∀ signature ∈ steps,∀ current,models current →
        (visit signature current).1=emit signature ∧ models (visit signature current).2 := by
      intro signature member current correct
      have step := (marked_tower_level_literal_slot_types_ENTIRE_membership size mu chi present signature).mp
        (List.mem_filter.mp member).1
      have smaller : signature.size-1<bound := by have := Nat.sub_le bound (chosen.map LevelSlotSignature.size).sum; omega
      have query := slotCorrect signature step.1 smaller current correct
      dsimp only [visit,emit]
      rw [query.1]
      by_cases empty : markedTowerLevelMappedSlot signature=[]
      · simp only [empty,ite_true]; exact ⟨trivial,query.2⟩
      · simp only [ite_eq_right empty]
        have nextSize : size-signature.size=bound-((chosen++[signature]).map LevelSlotSignature.size).sum := by
          simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
          omega
        have nextReturn : bitValue (markedTowerLevelRemainingReturn present signature.absorbed)=
            bitValue originalReturn-((chosen++[signature]).map (fun sig => bitValue sig.absorbed)).sum := by
          rw [marked_tower_level_remaining_return_ENTIRE_bit present signature.absorbed step.2.2.2.2.2.1]
          simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
          omega
        have nextSlots : slots++[markedTowerLevelMappedSlot signature]=
            (chosen++[signature]).map markedTowerLevelMappedSlot := by simp [slotInvariant]
        have child := ih (size-signature.size) (mu-signature.markCount) (chi-signature.childCount)
          (phi-levelSlotSignatureFiller signature) (markedTowerLevelRemainingReturn present signature.absorbed)
          (some signature) (chosen++[signature]) (slots++[markedTowerLevelMappedSlot signature])
          (slotQuery signature current).2 query.2 nextSize nextReturn nextSlots
        simpa only [List.append_assoc,List.singleton_append] using child
    have all := marked_tower_level_state_flatMap_ENTIRE_execution models visit emit steps visits cache valid
    refine ⟨all.1.trans ?_,all.2⟩
    rw [markedTowerLevelMappedPrunedDFS,List.map_flatMap]
    apply congrArg (fun f => steps.flatMap f)
    funext signature
    dsimp only [emit]
    split <;> simp [List.map_map,Function.comp_def]

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical
universe u w

theorem marked_tower_level_literal_DFS_ENTIRE_positive
    (left size mu chi phi : Nat) (present : Bool) (previous : Option LevelSlotSignature)
    (rows : List LevelSlotSignature)
    (visited : rows ∈ markedTowerLevelLiteralDescriptorDFS left size mu chi phi present previous) :
    ∀ signature ∈ rows,0<signature.size := by
  induction left generalizing size mu chi phi present previous rows with
  | zero =>
    unfold markedTowerLevelLiteralDescriptorDFS at visited
    split at visited
    · have same : rows=[] := by simpa using visited
      simp [same]
    · simp at visited
  | succ left ih =>
    obtain ⟨signature,member,found⟩ := List.mem_flatMap.mp visited
    obtain ⟨rest,restVisited,rfl⟩ := List.mem_map.mp found
    have positive := (marked_tower_level_literal_slot_types_ENTIRE_membership size mu chi present signature).mp
      (List.mem_filter.mp member).1
    intro item occurs
    rcases List.mem_cons.mp occurs with same | occurs
    · simpa only [same] using positive.1
    · exact ih _ _ _ _ _ _ rest restVisited item occurs

/-- The accepted leaf's remaining size/return and carried dictionaries are
    precisely the complete source word's numeric assembly/product parameters. -/
theorem marked_tower_level_complete_prefix_leaf_ENTIRE_word
    (size : Nat) (present : Bool) (rows : List LevelSlotSignature)
    (positive : ∀ signature ∈ rows,0<signature.size) :
    markedTowerLevelCompletePrefixLeaf size present rows =
      (rows,markedTowerLevelLiteralAssemblyProduct (markedTowerLevelLiteralWordArray rows.length rows)
        (levelSlotRecursiveFreeCount size (markedTowerLevelLiteralWordArray rows.length rows))
        (levelSlotRecursiveResidualReturn present (markedTowerLevelLiteralWordArray rows.length rows))) := by
  let signatures := markedTowerLevelLiteralWordArray rows.length rows
  have listed : List.ofFn signatures=rows := marked_tower_level_literal_array_ENTIRE_list rows
  have each : ∀ i,0<(signatures i).size := by
    intro i
    exact positive _ (listed ▸ List.mem_ofFn.mpr ⟨i,rfl⟩)
  have sized := level_slot_signature_size_sum signatures each
  have free : levelSlotRecursiveFreeCount size signatures=size-(rows.map LevelSlotSignature.size).sum := by
    unfold levelSlotRecursiveFreeCount
    rw [Nat.sub_sub,←sized]
    have mapped : (finListing rows.length).elements.map (fun i => (signatures i).size)=
        rows.map LevelSlotSignature.size := by
      simpa only [finListing,List.finRange,List.map_ofFn,Function.comp_def] using
        congrArg (List.map LevelSlotSignature.size) listed
    rw [mapped]
  have returned : levelSlotRecursiveResidualReturn present signatures=
      decide (bitValue present-(rows.map (fun sig => bitValue sig.absorbed)).sum=1) := by
    unfold levelSlotRecursiveResidualReturn levelSlotRecursiveAbsorbedCount
    have mapped : (finListing rows.length).elements.map (fun i => bitValue (signatures i).absorbed)=
        rows.map (fun sig => bitValue sig.absorbed) := by
      simpa only [finListing,List.finRange,List.map_ofFn,Function.comp_def] using
        congrArg (List.map (fun sig => bitValue sig.absorbed)) listed
    rw [mapped]
  have tables : List.ofFn (fun i => markedTowerLevelMappedSlot (signatures i))=
      rows.map markedTowerLevelMappedSlot := by
    simpa only [List.map_ofFn,Function.comp_def] using congrArg (List.map markedTowerLevelMappedSlot) listed
  unfold markedTowerLevelCompletePrefixLeaf markedTowerLevelLiteralAssemblyProduct
  change (rows,_)=(rows,weightedTableCompact (weightedTableBind
    (markedTowerLevelLiteralAssemblyTable signatures (levelSlotRecursiveFreeCount size signatures)
      (levelSlotRecursiveResidualReturn present signatures)) (fun key =>
      weightedTablePushforward (markedTowerLevelLiteralParentKey (levelSlotRecursiveResidualReturn present signatures) key)
        (markedTowerLevelMappedProductRun [(([],0),1)] (List.ofFn (fun i => markedTowerLevelMappedSlot (signatures i)))))))
  rw [free,returned,tables]
  rfl

section CachedOriginalCensus
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (target : LevelFiniteRefinedKey (listing.elements.length-1) (selectionSize listing.elements children))

noncomputable def markedTowerLevelExecutedLeafContribution (c : Nat)
    (leaf : MarkedTowerLevelExecutedLeaf) : Nat :=
  (Factorial c / markedTowerLevelLiteralCounterFactor leaf.1) *
    (markedTowerLevelLiteralWordLabelProduct (selectionSize listing.elements marks)
      (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome leaf.1 *
      (weightedTableObservation leaf.2
        (fun key => if markedTowerLevelLiteralParentFullTargetCheck target key then 1 else 0)).toNat)

theorem marked_tower_level_executed_leaf_ENTIRE_contribution (c : Nat) (rows : List LevelSlotSignature)
    (visited : rows ∈ markedTowerLevelMappedPrunedDFS c (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome none) :
    markedTowerLevelExecutedLeafContribution (h := h) (marks := marks) (ret := ret) listing target c
      (markedTowerLevelCompletePrefixLeaf (listing.elements.length-1) ret.isSome rows) =
      (Factorial c / markedTowerLevelLiteralCounterFactor rows) *
        markedTowerLevelLiteralSourceDFSWordWeight (h := h) (marks := marks) (ret := ret) listing target c rows := by
  rw [marked_tower_level_mapped_pruned_DFS_ENTIRE_filter] at visited
  have literal := (List.mem_filter.mp visited).1
  have positive := marked_tower_level_literal_DFS_ENTIRE_positive _ _ _ _ _ _ _ rows literal
  have length := marked_tower_level_literal_DFS_ENTIRE_length _ _ _ _ _ _ _ rows literal
  subst c
  rw [marked_tower_level_complete_prefix_leaf_ENTIRE_word _ _ rows positive]
  rfl

variable {Cache : Type w} (models : Cache → Prop)
    (slotQuery : LevelSlotSignature → Cache → FiniteWeightedTable MarkedTowerLevelMappedSlotKey × Cache)
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → Cache →
      FiniteWeightedTable (Nat × Nat × Bool) × Cache)
    (slotCorrect : ∀ signature,0<signature.size → signature.size-1<listing.elements.length-1 →
      ∀ cache,models cache → (slotQuery signature cache).1=markedTowerLevelMappedSlot signature ∧
        models (slotQuery signature cache).2)
    (assemblyCorrect : ∀ rows size present cache,models cache →
      (assemblyQuery rows size present cache).1=
        markedTowerLevelLiteralAssemblyTable (markedTowerLevelLiteralWordArray rows.length rows) size present ∧
      models (assemblyQuery rows size present cache).2)

include slotCorrect assemblyCorrect in
theorem marked_tower_level_cached_root_DFS_ENTIRE_execution (c : Nat) (cache : Cache) (valid : models cache) :
    let run := markedTowerLevelCachedDFS slotQuery assemblyQuery c (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome none [] [] cache
    run.1=(markedTowerLevelMappedPrunedDFS c (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome none).map
      (markedTowerLevelCompletePrefixLeaf (listing.elements.length-1) ret.isSome) ∧ models run.2 := by
  have executed := marked_tower_level_cached_DFS_ENTIRE_execution (listing.elements.length-1) ret.isSome
    models slotQuery assemblyQuery slotCorrect assemblyCorrect c (listing.elements.length-1)
    (selectionSize listing.elements marks) (selectionSize listing.elements children)
    (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome none [] [] cache valid
    (by simp) (by simp) rfl
  simpa only [List.nil_append] using executed

noncomputable def markedTowerLevelCachedStratumNumerator (c : Nat) (cache : Cache) : Nat × Cache :=
  let run := markedTowerLevelCachedDFS slotQuery assemblyQuery c (listing.elements.length-1)
    (selectionSize listing.elements marks) (selectionSize listing.elements children)
    (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome none [] [] cache
  ((run.1.map (markedTowerLevelExecutedLeafContribution (h := h) (marks := marks) (ret := ret) listing target c)).sum,run.2)

include slotCorrect assemblyCorrect in
theorem marked_tower_level_cached_stratum_ENTIRE_source_numerator (c : Nat) (cache : Cache) (valid : models cache) :
    (markedTowerLevelCachedStratumNumerator (h := h) (marks := marks) (ret := ret) listing target slotQuery assemblyQuery c cache).1=
      markedTowerLevelLiteralSourceDFSNumerator (h := h) (marks := marks) (ret := ret) listing target c ∧
    models (markedTowerLevelCachedStratumNumerator (h := h) (marks := marks) (ret := ret) listing target slotQuery assemblyQuery c cache).2 := by
  have executed := marked_tower_level_cached_root_DFS_ENTIRE_execution (h := h) (marks := marks) (children := children) (ret := ret) listing models slotQuery assemblyQuery
    slotCorrect assemblyCorrect c cache valid
  refine ⟨?_,executed.2⟩
  unfold markedTowerLevelCachedStratumNumerator
  dsimp only
  rw [executed.1,List.map_map]
  unfold markedTowerLevelLiteralSourceDFSNumerator
  apply congrArg List.sum
  apply List.map_congr_left
  intro rows member
  exact marked_tower_level_executed_leaf_ENTIRE_contribution listing target c rows member

include colors slotCorrect assemblyCorrect in
/-- Exact graph divmod for actual prefix-ordered cache threading, conditional
    only on the stated smaller-child/assembly query contracts. -/
theorem marked_tower_level_cached_stratum_ENTIRE_original_graph_divmod (c : Nat) (cache : Cache) (valid : models cache) :
    let run := markedTowerLevelCachedStratumNumerator (h := h) (marks := marks) (ret := ret)
      listing target slotQuery assemblyQuery c cache
    run.1 / Factorial c = finiteCardinality ⟨levelMarkedGraphConeStratumListing listing h
      (fun v => marks v ∨ children v) ret c (levelMarkedRefinedGraphSelection listing h marks children ret
        (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target))⟩ ∧
      run.1 % Factorial c=0 ∧ models run.2 := by
  have executed := marked_tower_level_cached_stratum_ENTIRE_source_numerator (h := h) (marks := marks) (children := children) (ret := ret) listing target models slotQuery assemblyQuery
    slotCorrect assemblyCorrect c cache valid
  have counted := marked_tower_level_literal_source_DFS_ENTIRE_original_graph_divmod listing colors target c
  exact ⟨executed.1 ▸ counted.1,executed.1 ▸ counted.2,executed.2⟩

noncomputable def markedTowerLevelCachedCompleteCoefficient (cache : Cache) : Nat × Cache :=
  let run := markedTowerLevelStateFlatMap (fun c : Fin (listing.elements.length-1+1) => fun current =>
    let stratum := markedTowerLevelCachedStratumNumerator (h := h) (marks := marks) (ret := ret)
      listing target slotQuery assemblyQuery c.val current
    ([stratum.1 / Factorial c.val],stratum.2)) (finListing (listing.elements.length-1+1)).elements cache
  (run.1.sum,run.2)

include slotCorrect assemblyCorrect in
theorem marked_tower_level_cached_complete_ENTIRE_source_coefficient (cache : Cache) (valid : models cache) :
    (markedTowerLevelCachedCompleteCoefficient (h := h) (marks := marks) (ret := ret) listing target slotQuery assemblyQuery cache).1=
      markedTowerLevelLiteralSourceDFSCompleteCoefficient (h := h) (marks := marks) (ret := ret) listing target ∧
    models (markedTowerLevelCachedCompleteCoefficient (h := h) (marks := marks) (ret := ret)
      listing target slotQuery assemblyQuery cache).2 := by
  let visit := fun c : Fin (listing.elements.length-1+1) => fun current =>
    let stratum := markedTowerLevelCachedStratumNumerator (h := h) (marks := marks) (ret := ret)
      listing target slotQuery assemblyQuery c.val current
    ([stratum.1 / Factorial c.val],stratum.2)
  let emit := fun c : Fin (listing.elements.length-1+1) =>
    [markedTowerLevelLiteralSourceDFSNumerator (h := h) (marks := marks) (ret := ret) listing target c.val / Factorial c.val]
  have correct : ∀ c ∈ (finListing (listing.elements.length-1+1)).elements,∀ current,models current →
      (visit c current).1=emit c ∧ models (visit c current).2 := by
    intro c _ current valid
    have run := marked_tower_level_cached_stratum_ENTIRE_source_numerator (h := h) (marks := marks) (children := children) (ret := ret) listing target models slotQuery assemblyQuery
      slotCorrect assemblyCorrect c.val current valid
    exact ⟨congrArg (fun value => [value / Factorial c.val]) run.1,run.2⟩
  have executed := marked_tower_level_state_flatMap_ENTIRE_execution models visit emit _ correct cache valid
  refine ⟨?_,executed.2⟩
  change (markedTowerLevelStateFlatMap visit _ cache).1.sum=_
  rw [executed.1]
  change ((finListing (listing.elements.length-1+1)).elements.flatMap (fun c =>
    [markedTowerLevelLiteralSourceDFSNumerator (h := h) (marks := marks) (ret := ret) listing target c.val / Factorial c.val])).sum = _
  rw [←List.map_eq_flatMap]
  rfl

include colors slotCorrect assemblyCorrect in
theorem marked_tower_level_cached_complete_ENTIRE_original_graph_count (cache : Cache) (valid : models cache) :
    let run := markedTowerLevelCachedCompleteCoefficient (h := h) (marks := marks) (ret := ret)
      listing target slotQuery assemblyQuery cache
    run.1=finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) ret)
      (levelMarkedRefinedGraphSelection listing h marks children ret
        (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target))⟩ ∧ models run.2 := by
  have executed := marked_tower_level_cached_complete_ENTIRE_source_coefficient (h := h) (marks := marks) (children := children) (ret := ret) listing target models slotQuery assemblyQuery
    slotCorrect assemblyCorrect cache valid
  exact ⟨executed.1.trans (marked_tower_level_literal_source_DFS_ENTIRE_original_graph_count listing colors target),executed.2⟩

include colors slotCorrect assemblyCorrect in
theorem marked_tower_level_cached_complete_ENTIRE_original_native_coefficient (cache : Cache) (valid : models cache) :
    let run := markedTowerLevelCachedCompleteCoefficient (h := h) (marks := marks) (ret := ret)
      listing target slotQuery assemblyQuery cache
    run.1=levelRefinedNativeCoefficient (listing.elements.length-1) (selectionSize listing.elements marks)
      (selectionSize listing.elements children) ret.isSome target ∧ models run.2 := by
  have executed := marked_tower_level_cached_complete_ENTIRE_source_coefficient (h := h) (marks := marks) (children := children) (ret := ret) listing target models slotQuery assemblyQuery
    slotCorrect assemblyCorrect cache valid
  exact ⟨executed.1.trans (marked_tower_level_literal_source_DFS_ENTIRE_original_native_coefficient listing colors target),executed.2⟩

end CachedOriginalCensus
end ReducibleFlow.Formal


/-! FR517: Unbounded reduced dictionary getters and semantic query execution
    join the whole original census. Actual cold recursive memo contracts remain
    open; reference dictionaries below are representation specifications. -/

namespace ReducibleFlow.Formal
open Classical
universe u

/-- Literal unbounded reduced key. This is a representation of the native
    finite stock, not a replacement evaluator for the recursive source. -/
def markedTowerLevelReducedDictionaryKey {bound chi : Nat}
    (key : LevelFiniteRefinedKey bound chi) : MarkedTowerLevelLiteralParentKey :=
  (key.1.1.val,key.1.2,markedTowerLevelLiteralChildWord key,key.2.2.val)

theorem marked_tower_level_reduced_dictionary_key_ENTIRE_injective {bound chi : Nat}
    (first second : LevelFiniteRefinedKey bound chi)
    (same : markedTowerLevelReducedDictionaryKey first=markedTowerLevelReducedDictionaryKey second) :
    first=second := by
  apply level_finite_refined_key_lift_injective
  · exact congrArg (fun key : MarkedTowerLevelLiteralParentKey => (key.1,key.2.1)) same
  · intro tag
    rw [←marked_tower_level_literal_child_word_ENTIRE_histogram,
      ←marked_tower_level_literal_child_word_ENTIRE_histogram]
    exact congrArg (fun key : MarkedTowerLevelLiteralParentKey => key.2.2.1.count tag) same
  · exact congrArg (fun key : MarkedTowerLevelLiteralParentKey => key.2.2.2) same

def markedTowerLevelReducedDictionary (size mu chi : Nat) (present : Bool) :
    FiniteWeightedTable MarkedTowerLevelLiteralParentKey :=
  (levelRefinedNativeReducedReturnSparseTable size mu chi present).map
    (fun entry => (markedTowerLevelReducedDictionaryKey entry.1,(entry.2 : Int)))

theorem marked_tower_level_reduced_dictionary_ENTIRE_observation
    (size mu chi : Nat) (present : Bool) (observe : MarkedTowerLevelLiteralParentKey → Int) :
    weightedTableObservation (markedTowerLevelReducedDictionary size mu chi present) observe =
      ((levelRefinedNativeReducedReturnSparseTable size mu chi present).map
        (fun entry => (entry.2 : Int)*observe (markedTowerLevelReducedDictionaryKey entry.1))).sum := by
  simp only [markedTowerLevelReducedDictionary,weightedTableObservation,List.map_map,Function.comp_def]

theorem marked_tower_level_reduced_dictionary_ENTIRE_positive
    (size mu chi : Nat) (present : Bool) :
    ∀ entry ∈ markedTowerLevelReducedDictionary size mu chi present,0<entry.2 := by
  intro entry member
  obtain ⟨source,visited,rfl⟩ := List.mem_map.mp member
  have nonzero := ((level_refined_native_reduced_return_sparse_entry size mu chi present source.1 source.2).mp visited).2
  dsimp only
  omega

theorem marked_tower_level_reduced_dictionary_ENTIRE_outside
    (size mu chi : Nat) (present : Bool) (wanted : MarkedTowerLevelLiteralParentKey)
    (outside : ∀ key : LevelFiniteRefinedKey size chi,markedTowerLevelReducedDictionaryKey key≠wanted) :
    weightedTableLookup (markedTowerLevelReducedDictionary size mu chi present) wanted=0 := by
  rw [weightedTableLookup,marked_tower_level_reduced_dictionary_ENTIRE_observation]
  simp only [outside,ite_false,Int.mul_zero,sum_map_zero_integer]

section OriginalRawDictionary
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)

noncomputable def markedTowerLevelActualReducedDictionaryKey
    (graph : LevelMarkedFlatGraph V h (fun v => marks v ∨ children v) ret) :
    MarkedTowerLevelLiteralParentKey :=
  markedTowerLevelReducedDictionaryKey (levelActualReducedReturnInputKey listing h children ret graph)

include colors in
theorem marked_tower_level_reduced_dictionary_ENTIRE_original_graph_observation
    (observe : MarkedTowerLevelLiteralParentKey → Int) :
    weightedTableObservation (markedTowerLevelReducedDictionary (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome) observe =
      ((levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) ret).elements.map
        (fun graph => observe (markedTowerLevelActualReducedDictionaryKey (marks := marks) listing graph))).sum := by
  rw [marked_tower_level_reduced_dictionary_ENTIRE_observation]
  exact marked_tower_level_reduced_sparse_ENTIRE_original_graph_observation listing colors
    (levelListedChildIndexLabels listing children) (fun key => observe (markedTowerLevelReducedDictionaryKey key))

include colors in
theorem marked_tower_level_reduced_dictionary_ENTIRE_original_graph_lookup
    (wanted : MarkedTowerLevelLiteralParentKey) :
    weightedTableLookup (markedTowerLevelReducedDictionary (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome) wanted =
      (finiteCardinality ⟨subtypeListing
        (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) ret)
        (fun graph => markedTowerLevelActualReducedDictionaryKey (marks := marks) listing graph=wanted)⟩ : Int) := by
  have filtered := weighted_subtype_sum_integer
    (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) ret)
    (fun graph => markedTowerLevelActualReducedDictionaryKey (marks := marks) listing graph=wanted) (fun _ => (1 : Int))
  exact (marked_tower_level_reduced_dictionary_ENTIRE_original_graph_observation listing colors
    (fun key => if key=wanted then 1 else 0)).trans (filtered.symm.trans (finite_listing_ones_integer _))

include colors in
theorem marked_tower_level_actual_reduced_dictionary_ENTIRE_getters
    (graph : LevelMarkedFlatGraph V h (fun v => marks v ∨ children v) ret) :
    let key := markedTowerLevelActualReducedDictionaryKey (marks := marks) listing graph
    (key.1,key.2.1)=(bipartiteOutDegree listing graph.val h,levelActualReturnShot graph.val ret h) ∧
    (∀ tag,key.2.2.1.count tag=levelActualChildKeyHistogram listing graph.val ret children tag) ∧
    key.2.2.2=levelActualReducedReturnInDegree listing h children graph.val ret := by
  refine ⟨?_,?_,?_⟩
  · exact level_actual_finite_refined_entry listing h children ret graph.val graph.property.loopless
  · intro tag
    rw [markedTowerLevelActualReducedDictionaryKey,markedTowerLevelReducedDictionaryKey,
      marked_tower_level_literal_child_word_ENTIRE_histogram]
    exact level_actual_finite_refined_histogram listing h children ret graph.val graph.property.loopless tag
  · exact level_actual_finite_refined_reduced_return_getter listing h
      (fun selected => colors.childNonroot h selected rfl) (levelListedChildIndexLabels listing children) graph

include colors in
theorem marked_tower_level_reduced_dictionary_ENTIRE_original_finite_getter
    (key : LevelFiniteRefinedKey (listing.elements.length-1) (selectionSize listing.elements children)) :
    weightedTableLookup (markedTowerLevelReducedDictionary (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome)
      (markedTowerLevelReducedDictionaryKey key) =
      (levelRefinedNativeReducedReturnCoefficient (listing.elements.length-1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome key : Int) := by
  rw [marked_tower_level_reduced_dictionary_ENTIRE_original_graph_lookup listing colors]
  have predicate : (fun graph : LevelMarkedFlatGraph V h (fun v => marks v ∨ children v) ret =>
      markedTowerLevelActualReducedDictionaryKey (marks := marks) listing graph=markedTowerLevelReducedDictionaryKey key)=
      (fun graph => levelActualReducedReturnInputKey listing h children ret graph=key) := by
    funext graph
    apply propext
    exact ⟨marked_tower_level_reduced_dictionary_key_ENTIRE_injective _ _,congrArg markedTowerLevelReducedDictionaryKey⟩
  rw [predicate]
  exact congrArg (fun n : Nat => (n : Int)) (level_reduced_return_input_fiber_native_count listing colors
    (levelListedChildIndexLabels listing children) key)

include colors in
theorem marked_tower_level_reduced_dictionary_ENTIRE_nonzero_support
    (wanted : MarkedTowerLevelLiteralParentKey)
    (nonzero : weightedTableLookup (markedTowerLevelReducedDictionary (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome) wanted≠0) :
    ∃ graph : LevelMarkedFlatGraph V h (fun v => marks v ∨ children v) ret,
      markedTowerLevelActualReducedDictionaryKey (marks := marks) listing graph=wanted := by
  have counted := marked_tower_level_reduced_dictionary_ENTIRE_original_graph_lookup listing colors wanted
  apply Classical.byContradiction
  intro absent
  have zero := cardinality_empty
    ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) ret)
      (fun graph => markedTowerLevelActualReducedDictionaryKey (marks := marks) listing graph=wanted)⟩
    (fun graph => absent ⟨graph.val,graph.property⟩)
  exact nonzero (counted.trans (congrArg (fun n : Nat => (n : Int)) zero))

end OriginalRawDictionary

/-- Literal `_ff_mapped_slot` key update on unbounded Python coordinates. -/
def markedTowerLevelRawMappedKey (rootChild : Bool) (key : MarkedTowerLevelLiteralParentKey)
    (bit : Bool) : MarkedTowerLevelMappedSlotKey :=
  if rootChild then
    (key.2.2.1++[(key.1-bitValue key.2.1+bitValue bit,key.2.1)],key.2.2.2)
  else (key.2.2.1,key.2.2.2+bitValue key.2.1)

def markedTowerLevelRawMappedRun (rootChild : Bool)
    (sub : FiniteWeightedTable MarkedTowerLevelLiteralParentKey) :
    FiniteWeightedTable MarkedTowerLevelMappedSlotKey :=
  weightedTableCoalesce (weightedTableBind sub (fun key =>
    (markedTowerLevelMappedOwnBits (key.1,key.2.1)).map
      (fun bit => (markedTowerLevelRawMappedKey rootChild key bit,1))))

theorem marked_tower_level_raw_mapped_key_ENTIRE_finite {bound chi : Nat}
    (rootChild bit : Bool) (key : LevelFiniteRefinedKey bound chi) :
    markedTowerLevelRawMappedKey rootChild (markedTowerLevelReducedDictionaryKey key) bit=
      markedTowerLevelMappedInputKey rootChild key bit := rfl

theorem marked_tower_level_raw_mapped_ENTIRE_observation
    (rootChild : Bool) (sub : FiniteWeightedTable MarkedTowerLevelLiteralParentKey)
    (observe : MarkedTowerLevelMappedSlotKey → Int) :
    weightedTableObservation (markedTowerLevelRawMappedRun rootChild sub) observe=
      weightedTableObservation sub (fun key =>
        ((markedTowerLevelMappedOwnBits (key.1,key.2.1)).map
          (fun bit => observe (markedTowerLevelRawMappedKey rootChild key bit))).sum) := by
  rw [markedTowerLevelRawMappedRun,weighted_table_coalesce_observation,weighted_table_bind_observation]
  simp only [weightedTableObservation,List.map_map,Function.comp_def,Int.one_mul]

theorem marked_tower_level_raw_mapped_ENTIRE_native_observation (signature : LevelSlotSignature)
    (observe : MarkedTowerLevelMappedSlotKey → Int) :
    weightedTableObservation (markedTowerLevelRawMappedRun (levelSlotRootChildFlag signature.rootColor)
      (markedTowerLevelReducedDictionary (signature.size-1) (levelSlotRecursiveMarkBudget signature)
        (levelSlotRecursiveChildBudget signature) signature.absorbed)) observe=
      weightedTableObservation (markedTowerLevelMappedSlot signature) observe := by
  rw [marked_tower_level_raw_mapped_ENTIRE_observation,marked_tower_level_reduced_dictionary_ENTIRE_observation,
    marked_tower_level_mapped_slot_ENTIRE_observation]
  rfl

/-- All raw keys, not a finite test set: arbitrary dictionary iteration order
    and colliding updates preserve the entire mapped-slot observation. -/
theorem marked_tower_level_raw_mapped_ENTIRE_dictionary_transport (signature : LevelSlotSignature)
    (sub : FiniteWeightedTable MarkedTowerLevelLiteralParentKey)
    (modeled : ∀ key,weightedTableLookup sub key=
      weightedTableLookup (markedTowerLevelReducedDictionary (signature.size-1) (levelSlotRecursiveMarkBudget signature)
        (levelSlotRecursiveChildBudget signature) signature.absorbed) key)
    (observe : MarkedTowerLevelMappedSlotKey → Int) :
    weightedTableObservation (markedTowerLevelRawMappedRun (levelSlotRootChildFlag signature.rootColor) sub) observe=
      weightedTableObservation (markedTowerLevelMappedSlot signature) observe := by
  rw [marked_tower_level_raw_mapped_ENTIRE_observation,
    weighted_table_lookup_observation_ext sub _ modeled]
  rw [←marked_tower_level_raw_mapped_ENTIRE_observation]
  exact marked_tower_level_raw_mapped_ENTIRE_native_observation signature observe

theorem marked_tower_level_reduced_dictionary_ENTIRE_unique
    (size mu chi : Nat) (present : Bool) :
    ((markedTowerLevelReducedDictionary size mu chi present).map Prod.fst).Nodup := by
  have maps : ∀ rows : List (LevelFiniteRefinedKey size chi × Nat),
      (rows.map Prod.fst).Nodup →
      ((rows.map (fun entry => (markedTowerLevelReducedDictionaryKey entry.1,(entry.2 : Int)))).map Prod.fst).Nodup := by
    intro rows unique
    induction rows with
    | nil => exact List.nodup_nil
    | cons first rest ih =>
      obtain ⟨fresh,remaining⟩ := List.nodup_cons.mp unique
      apply List.nodup_cons.mpr
      refine ⟨?_,ih remaining⟩
      intro member
      obtain ⟨mapped,inside,same⟩ := List.mem_map.mp member
      obtain ⟨source,visited,rfl⟩ := List.mem_map.mp inside
      have keys := marked_tower_level_reduced_dictionary_key_ENTIRE_injective source.1 first.1 same
      exact fresh (List.mem_map.mpr ⟨source,visited,keys⟩)
  exact maps _ (level_refined_native_reduced_return_sparse_key_nodup size mu chi present)

theorem marked_tower_weighted_table_ENTIRE_nonnegative_mass {K : Type u}
    (table : FiniteWeightedTable K) (nonnegative : ∀ entry ∈ table,0≤entry.2) :
    0≤weightedTableObservation table (fun _ => 1) := by
  induction table with
  | nil => exact Int.le_refl 0
  | cons first rest ih =>
    change 0≤first.2*1+weightedTableObservation rest (fun _ => 1)
    rw [Int.mul_one]
    exact Int.add_nonneg (nonnegative first List.mem_cons_self)
      (ih (fun entry member => nonnegative entry (List.mem_cons_of_mem first member)))

theorem marked_tower_weighted_table_ENTIRE_positive_empty {K : Type u}
    (table : FiniteWeightedTable K) (positive : ∀ entry ∈ table,0<entry.2) :
    weightedTableObservation table (fun _ => 1)=0 ↔ table=[] := by
  cases table with
  | nil => simp [weightedTableObservation]
  | cons first rest =>
    have head := positive first List.mem_cons_self
    have tail := marked_tower_weighted_table_ENTIRE_nonnegative_mass rest
      (fun entry member => Int.le_of_lt (positive entry (List.mem_cons_of_mem first member)))
    change first.2*1+weightedTableObservation rest (fun _ => 1)=0 ↔ first::rest=[]
    rw [Int.mul_one]
    constructor
    · intro zero
      omega
    · intro empty
      cases empty

theorem marked_tower_level_raw_dictionary_ENTIRE_empty_transport
    (size mu chi : Nat) (present : Bool) (sub : FiniteWeightedTable MarkedTowerLevelLiteralParentKey)
    (positive : ∀ entry ∈ sub,0<entry.2)
    (modeled : ∀ key,weightedTableLookup sub key=
      weightedTableLookup (markedTowerLevelReducedDictionary size mu chi present) key) :
    sub=[] ↔ markedTowerLevelReducedDictionary size mu chi present=[] := by
  rw [←marked_tower_weighted_table_ENTIRE_positive_empty sub positive,
    ←marked_tower_weighted_table_ENTIRE_positive_empty _
      (marked_tower_level_reduced_dictionary_ENTIRE_positive size mu chi present),
    weighted_table_lookup_observation_ext sub _ modeled]

theorem marked_tower_level_raw_mapped_ENTIRE_empty (rootChild : Bool)
    (sub : FiniteWeightedTable MarkedTowerLevelLiteralParentKey) :
    markedTowerLevelRawMappedRun rootChild sub=[] ↔ sub=[] := by
  rw [markedTowerLevelRawMappedRun,marked_tower_weighted_table_coalesce_ENTIRE_empty]
  constructor
  · intro empty
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro entry member
    have visited : (markedTowerLevelRawMappedKey rootChild entry.1 true,entry.2*1) ∈
        weightedTableBind sub (fun key => (markedTowerLevelMappedOwnBits (key.1,key.2.1)).map
          (fun bit => (markedTowerLevelRawMappedKey rootChild key bit,1))) := by
      apply List.mem_flatMap.mpr
      refine ⟨entry,member,?_⟩
      apply List.mem_map.mpr
      refine ⟨(markedTowerLevelRawMappedKey rootChild entry.1 true,1),?_,rfl⟩
      exact List.mem_map.mpr ⟨true,marked_tower_level_mapped_own_bits_ENTIRE_true _,rfl⟩
    rw [empty] at visited
    exact List.not_mem_nil visited
  · intro empty
    subst sub
    rfl

/-- The source's structural `if not mapped` guard is preserved by an arbitrary
    positive raw dictionary with the complete original reduced coefficients. -/
theorem marked_tower_level_raw_mapped_ENTIRE_native_empty (signature : LevelSlotSignature)
    (sub : FiniteWeightedTable MarkedTowerLevelLiteralParentKey)
    (positive : ∀ entry ∈ sub,0<entry.2)
    (modeled : ∀ key,weightedTableLookup sub key=
      weightedTableLookup (markedTowerLevelReducedDictionary (signature.size-1) (levelSlotRecursiveMarkBudget signature)
        (levelSlotRecursiveChildBudget signature) signature.absorbed) key) :
    markedTowerLevelRawMappedRun (levelSlotRootChildFlag signature.rootColor) sub=[] ↔
      markedTowerLevelMappedSlot signature=[] := by
  rw [marked_tower_level_raw_mapped_ENTIRE_empty,
    marked_tower_level_raw_dictionary_ENTIRE_empty_transport _ _ _ _ sub positive modeled,
    marked_tower_level_mapped_slot_ENTIRE_empty]
  simp only [markedTowerLevelReducedDictionary,List.map_eq_nil_iff]

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical
universe u v w

/-- Positional correspondence of the actual carried child dictionaries. -/
inductive MarkedTowerLevelSlotTablesModel :
    List (FiniteWeightedTable MarkedTowerLevelMappedSlotKey) →
    List (FiniteWeightedTable MarkedTowerLevelMappedSlotKey) → Prop
  | nil : MarkedTowerLevelSlotTablesModel [] []
  | cons {first second rest remainder}
      (head : ∀ observe,weightedTableObservation first observe=weightedTableObservation second observe)
      (tail : MarkedTowerLevelSlotTablesModel rest remainder) :
      MarkedTowerLevelSlotTablesModel (first::rest) (second::remainder)

theorem marked_tower_level_slot_tables_model_ENTIRE_append
    {first second later remainder : List (FiniteWeightedTable MarkedTowerLevelMappedSlotKey)}
    (same : MarkedTowerLevelSlotTablesModel first second)
    (tail : MarkedTowerLevelSlotTablesModel later remainder) :
    MarkedTowerLevelSlotTablesModel (first++later) (second++remainder) := by
  induction same with
  | nil => exact tail
  | cons head _ ih => exact .cons head ih

theorem marked_tower_level_mapped_product_run_ENTIRE_dictionary_transport
    (slots reference : List (FiniteWeightedTable MarkedTowerLevelMappedSlotKey))
    (same : MarkedTowerLevelSlotTablesModel slots reference)
    (stock original : FiniteWeightedTable MarkedTowerLevelMappedSlotKey)
    (stockSame : ∀ observe,weightedTableObservation stock observe=weightedTableObservation original observe) :
    ∀ observe,weightedTableObservation (markedTowerLevelMappedProductRun stock slots) observe=
      weightedTableObservation (markedTowerLevelMappedProductRun original reference) observe := by
  induction same generalizing stock original with
  | nil => exact stockSame
  | @cons first second rest remainder head tail ih =>
    apply ih (markedTowerLevelMappedProductStep stock first) (markedTowerLevelMappedProductStep original second)
    intro observe
    rw [marked_tower_level_mapped_product_step_ENTIRE_observation,
      marked_tower_level_mapped_product_step_ENTIRE_observation]
    simp only [head]
    exact stockSame _

theorem marked_tower_level_executed_leaf_table_ENTIRE_dictionary_transport
    (slots reference : List (FiniteWeightedTable MarkedTowerLevelMappedSlotKey))
    (same : MarkedTowerLevelSlotTablesModel slots reference)
    (assembly original : FiniteWeightedTable (Nat × Nat × Bool))
    (assemblySame : ∀ observe,weightedTableObservation assembly observe=weightedTableObservation original observe)
    (present : Bool) (observe : MarkedTowerLevelLiteralParentKey → Int) :
    weightedTableObservation (markedTowerLevelExecutedLeafTable slots assembly present) observe=
      weightedTableObservation (markedTowerLevelExecutedLeafTable reference original present) observe := by
  have products := marked_tower_level_mapped_product_run_ENTIRE_dictionary_transport slots reference same
    [(([],0),1)] [(([],0),1)] (fun _ => rfl)
  unfold markedTowerLevelExecutedLeafTable
  rw [weighted_table_compact_observation,weighted_table_compact_observation,
    weighted_table_bind_observation,weighted_table_bind_observation]
  simp only [weighted_table_pushforward_observation,products]
  exact assemblySame _

theorem marked_tower_level_state_flatMap_ENTIRE_measured_execution
    {A : Type u} {B : Type v} {Cache : Type w}
    (models : Cache → Prop) (visit : A → Cache → List B × Cache)
    (measure : B → Nat) (emit : A → List Nat) (xs : List A)
    (correct : ∀ a ∈ xs,∀ cache,models cache →
      (visit a cache).1.map measure=emit a ∧ models (visit a cache).2)
    (cache : Cache) (valid : models cache) :
    (markedTowerLevelStateFlatMap visit xs cache).1.map measure=xs.flatMap emit ∧
      models (markedTowerLevelStateFlatMap visit xs cache).2 := by
  induction xs generalizing cache with
  | nil => exact ⟨rfl,valid⟩
  | cons a rest ih =>
    have first := correct a List.mem_cons_self cache valid
    have later := ih (fun b member => correct b (List.mem_cons_of_mem a member)) _ first.2
    refine ⟨?_,later.2⟩
    change ((visit a cache).1++_).map measure=_
    rw [List.map_append,first.1,later.1]
    rfl

/-- Semantic dictionary callbacks preserve every observable leaf weight through
    the actual source DFS. Iteration order is unrestricted; structural emptiness
    is required separately because it controls which cache queries execute. -/
theorem marked_tower_level_cached_DFS_ENTIRE_dictionary_execution {Cache : Type w}
    (bound : Nat) (originalReturn : Bool) (models : Cache → Prop)
    (slotQuery : LevelSlotSignature → Cache → FiniteWeightedTable MarkedTowerLevelMappedSlotKey × Cache)
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → Cache →
      FiniteWeightedTable (Nat × Nat × Bool) × Cache)
    (slotCorrect : ∀ signature,0<signature.size → signature.size-1<bound →
      ∀ cache,models cache →
        (∀ observe,weightedTableObservation (slotQuery signature cache).1 observe=
          weightedTableObservation (markedTowerLevelMappedSlot signature) observe) ∧
        ((slotQuery signature cache).1=[] ↔ markedTowerLevelMappedSlot signature=[]) ∧
        models (slotQuery signature cache).2)
    (assemblyCorrect : ∀ rows size present cache,models cache →
      (∀ observe,weightedTableObservation (assemblyQuery rows size present cache).1 observe=
        weightedTableObservation (markedTowerLevelLiteralAssemblyTable
          (markedTowerLevelLiteralWordArray rows.length rows) size present) observe) ∧
      models (assemblyQuery rows size present cache).2)
    (measure : MarkedTowerLevelExecutedLeaf → Nat)
    (respects : ∀ rows first second,
      (∀ observe,weightedTableObservation first observe=weightedTableObservation second observe) →
      measure (rows,first)=measure (rows,second))
    (left size mu chi phi : Nat) (present : Bool) (previous : Option LevelSlotSignature)
    (chosen : List LevelSlotSignature) (slots : List (FiniteWeightedTable MarkedTowerLevelMappedSlotKey))
    (cache : Cache) (valid : models cache)
    (sizeInvariant : size=bound-(chosen.map LevelSlotSignature.size).sum)
    (returnInvariant : bitValue present=bitValue originalReturn-(chosen.map (fun sig => bitValue sig.absorbed)).sum)
    (slotInvariant : MarkedTowerLevelSlotTablesModel slots
      (chosen.map markedTowerLevelMappedSlot)) :
    (markedTowerLevelCachedDFS slotQuery assemblyQuery left size mu chi phi present previous chosen slots cache).1.map measure=
      (markedTowerLevelMappedPrunedDFS left size mu chi phi present previous).map
        (fun rest => measure (markedTowerLevelCompletePrefixLeaf bound originalReturn (chosen++rest))) ∧
    models (markedTowerLevelCachedDFS slotQuery assemblyQuery left size mu chi phi present previous chosen slots cache).2 := by
  induction left generalizing size mu chi phi present previous chosen slots cache with
  | zero =>
    unfold markedTowerLevelCachedDFS markedTowerLevelMappedPrunedDFS
    split
    · have queried := assemblyCorrect chosen size present cache valid
      have returnSame : decide (bitValue originalReturn-(chosen.map (fun sig => bitValue sig.absorbed)).sum=1)=present := by
        rw [←returnInvariant,marked_tower_level_bool_ENTIRE_recover]
      refine ⟨?_,queried.2⟩
      simp only [List.map_cons,List.map_nil,List.append_nil]
      apply congrArg (fun n : Nat => [n])
      unfold markedTowerLevelCompletePrefixLeaf
      rw [←sizeInvariant,returnSame]
      exact respects chosen _ _ (marked_tower_level_executed_leaf_table_ENTIRE_dictionary_transport
        slots (chosen.map markedTowerLevelMappedSlot) slotInvariant _ _ queried.1 present)
    · exact ⟨rfl,valid⟩
  | succ left ih =>
    let steps := markedTowerLevelLiteralSourceSteps size mu chi phi present previous
    let visit := fun signature current =>
      let queried := slotQuery signature current
      if queried.1=[] then ([],queried.2) else
        markedTowerLevelCachedDFS slotQuery assemblyQuery left (size-signature.size)
          (mu-signature.markCount) (chi-signature.childCount) (phi-levelSlotSignatureFiller signature)
          (markedTowerLevelRemainingReturn present signature.absorbed) (some signature)
          (chosen++[signature]) (slots++[queried.1]) queried.2
    let emit := fun signature =>
      if markedTowerLevelMappedSlot signature=[] then [] else
        (markedTowerLevelMappedPrunedDFS left (size-signature.size) (mu-signature.markCount)
          (chi-signature.childCount) (phi-levelSlotSignatureFiller signature)
          (markedTowerLevelRemainingReturn present signature.absorbed) (some signature)).map
          (fun rest => measure (markedTowerLevelCompletePrefixLeaf bound originalReturn (chosen++signature::rest)))
    have visits : ∀ signature ∈ steps,∀ current,models current →
        (visit signature current).1.map measure=emit signature ∧ models (visit signature current).2 := by
      intro signature member current correct
      have step := (marked_tower_level_literal_slot_types_ENTIRE_membership size mu chi present signature).mp
        (List.mem_filter.mp member).1
      have smaller : signature.size-1<bound := by have := Nat.sub_le bound (chosen.map LevelSlotSignature.size).sum; omega
      have query := slotCorrect signature step.1 smaller current correct
      dsimp only [visit,emit]
      by_cases empty : markedTowerLevelMappedSlot signature=[]
      · rw [ite_eq_left empty,ite_eq_left (query.2.1.mpr empty)]
        exact ⟨rfl,query.2.2⟩
      · rw [ite_eq_right empty,ite_eq_right (fun e => empty (query.2.1.mp e))]
        have nextSize : size-signature.size=bound-((chosen++[signature]).map LevelSlotSignature.size).sum := by
          simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
          omega
        have nextReturn : bitValue (markedTowerLevelRemainingReturn present signature.absorbed)=
            bitValue originalReturn-((chosen++[signature]).map (fun sig => bitValue sig.absorbed)).sum := by
          rw [marked_tower_level_remaining_return_ENTIRE_bit present signature.absorbed step.2.2.2.2.2.1]
          simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
          omega
        have nextSlots : MarkedTowerLevelSlotTablesModel
            (slots++[(slotQuery signature current).1]) ((chosen++[signature]).map markedTowerLevelMappedSlot) := by
          rw [List.map_append,List.map_cons,List.map_nil]
          exact marked_tower_level_slot_tables_model_ENTIRE_append slotInvariant (.cons query.1 .nil)
        have child := ih (size-signature.size) (mu-signature.markCount) (chi-signature.childCount)
          (phi-levelSlotSignatureFiller signature) (markedTowerLevelRemainingReturn present signature.absorbed)
          (some signature) (chosen++[signature]) (slots++[(slotQuery signature current).1])
          (slotQuery signature current).2 query.2.2 nextSize nextReturn nextSlots
        simpa only [List.append_assoc,List.singleton_append] using child
    have all := marked_tower_level_state_flatMap_ENTIRE_measured_execution models visit measure emit steps visits cache valid
    refine ⟨all.1.trans ?_,all.2⟩
    rw [markedTowerLevelMappedPrunedDFS,List.map_flatMap]
    apply congrArg (fun f => steps.flatMap f)
    funext signature
    dsimp only [emit]
    split <;> simp [List.map_map,Function.comp_def]

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical
universe u w

/-- The source mapped-slot MISS body: query the smaller raw level dictionary,
    then perform the actual own-bit/key accumulation. No native oracle is run. -/
def markedTowerLevelRawMappedQuery {Cache : Type w}
    (childQuery : Nat → Nat → Nat → Bool → Cache → FiniteWeightedTable MarkedTowerLevelLiteralParentKey × Cache)
    (signature : LevelSlotSignature) (cache : Cache) :
    FiniteWeightedTable MarkedTowerLevelMappedSlotKey × Cache :=
  let child := childQuery (signature.size-1) (levelSlotRecursiveMarkBudget signature)
    (levelSlotRecursiveChildBudget signature) signature.absorbed cache
  (markedTowerLevelRawMappedRun (levelSlotRootChildFlag signature.rootColor) child.1,child.2)

theorem marked_tower_level_raw_mapped_query_ENTIRE_dictionary_contract {Cache : Type w}
    (bound : Nat) (models : Cache → Prop)
    (childQuery : Nat → Nat → Nat → Bool → Cache → FiniteWeightedTable MarkedTowerLevelLiteralParentKey × Cache)
    (childCorrect : ∀ size,size<bound → ∀ mu chi present cache,models cache →
      (∀ entry ∈ (childQuery size mu chi present cache).1,0<entry.2) ∧
      (∀ key,weightedTableLookup (childQuery size mu chi present cache).1 key=
        weightedTableLookup (markedTowerLevelReducedDictionary size mu chi present) key) ∧
      models (childQuery size mu chi present cache).2)
    (signature : LevelSlotSignature) (smaller : signature.size-1<bound)
    (cache : Cache) (valid : models cache) :
    (∀ observe,weightedTableObservation (markedTowerLevelRawMappedQuery childQuery signature cache).1 observe=
      weightedTableObservation (markedTowerLevelMappedSlot signature) observe) ∧
    ((markedTowerLevelRawMappedQuery childQuery signature cache).1=[] ↔ markedTowerLevelMappedSlot signature=[]) ∧
    models (markedTowerLevelRawMappedQuery childQuery signature cache).2 := by
  have child := childCorrect (signature.size-1) smaller (levelSlotRecursiveMarkBudget signature)
    (levelSlotRecursiveChildBudget signature) signature.absorbed cache valid
  exact ⟨marked_tower_level_raw_mapped_ENTIRE_dictionary_transport signature _ child.2.1,
    marked_tower_level_raw_mapped_ENTIRE_native_empty signature _ child.1 child.2.1,child.2.2⟩

section SemanticOriginalCensus
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (target : LevelFiniteRefinedKey (listing.elements.length-1) (selectionSize listing.elements children))

theorem marked_tower_level_executed_leaf_contribution_ENTIRE_dictionary_transport
    (c : Nat) (rows : List LevelSlotSignature) (first second : FiniteWeightedTable MarkedTowerLevelLiteralParentKey)
    (same : ∀ observe,weightedTableObservation first observe=weightedTableObservation second observe) :
    markedTowerLevelExecutedLeafContribution (h := h) (marks := marks) (ret := ret) listing target c (rows,first)=
      markedTowerLevelExecutedLeafContribution (h := h) (marks := marks) (ret := ret) listing target c (rows,second) := by
  unfold markedTowerLevelExecutedLeafContribution
  dsimp only
  rw [same]

variable {Cache : Type w} (models : Cache → Prop)
    (slotQuery : LevelSlotSignature → Cache → FiniteWeightedTable MarkedTowerLevelMappedSlotKey × Cache)
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → Cache →
      FiniteWeightedTable (Nat × Nat × Bool) × Cache)
    (slotCorrect : ∀ signature,0<signature.size → signature.size-1<listing.elements.length-1 →
      ∀ cache,models cache →
        (∀ observe,weightedTableObservation (slotQuery signature cache).1 observe=
          weightedTableObservation (markedTowerLevelMappedSlot signature) observe) ∧
        ((slotQuery signature cache).1=[] ↔ markedTowerLevelMappedSlot signature=[]) ∧
        models (slotQuery signature cache).2)
    (assemblyCorrect : ∀ rows size present cache,models cache →
      (∀ observe,weightedTableObservation (assemblyQuery rows size present cache).1 observe=
        weightedTableObservation (markedTowerLevelLiteralAssemblyTable
          (markedTowerLevelLiteralWordArray rows.length rows) size present) observe) ∧
      models (assemblyQuery rows size present cache).2)

include slotCorrect assemblyCorrect in
theorem marked_tower_level_cached_stratum_ENTIRE_dictionary_source_numerator
    (c : Nat) (cache : Cache) (valid : models cache) :
    (markedTowerLevelCachedStratumNumerator (h := h) (marks := marks) (ret := ret)
      listing target slotQuery assemblyQuery c cache).1=
      markedTowerLevelLiteralSourceDFSNumerator (h := h) (marks := marks) (ret := ret) listing target c ∧
    models (markedTowerLevelCachedStratumNumerator (h := h) (marks := marks) (ret := ret)
      listing target slotQuery assemblyQuery c cache).2 := by
  let measure := markedTowerLevelExecutedLeafContribution (h := h) (marks := marks) (ret := ret) listing target c
  have respects := marked_tower_level_executed_leaf_contribution_ENTIRE_dictionary_transport
    (h := h) (marks := marks) (children := children) (ret := ret) listing target c
  have executed := marked_tower_level_cached_DFS_ENTIRE_dictionary_execution (listing.elements.length-1) ret.isSome
    models slotQuery assemblyQuery slotCorrect assemblyCorrect measure respects c (listing.elements.length-1)
    (selectionSize listing.elements marks) (selectionSize listing.elements children)
    (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome none [] [] cache valid
    (by simp) (by simp) .nil
  refine ⟨?_,executed.2⟩
  change ((markedTowerLevelCachedDFS slotQuery assemblyQuery c (listing.elements.length-1)
    (selectionSize listing.elements marks) (selectionSize listing.elements children)
    (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome none [] [] cache).1.map measure).sum=_
  rw [executed.1]
  unfold markedTowerLevelLiteralSourceDFSNumerator
  apply congrArg List.sum
  apply List.map_congr_left
  intro rows member
  simpa only [List.nil_append] using marked_tower_level_executed_leaf_ENTIRE_contribution listing target c rows member

include colors slotCorrect assemblyCorrect in
/-- END-TO-END: arbitrary-order actual dictionaries, prefix cache execution and
    original cone-stratum graph counts, with exact factorial division. -/
theorem marked_tower_level_cached_stratum_ENTIRE_dictionary_original_graph_divmod
    (c : Nat) (cache : Cache) (valid : models cache) :
    let run := markedTowerLevelCachedStratumNumerator (h := h) (marks := marks) (ret := ret)
      listing target slotQuery assemblyQuery c cache
    run.1/Factorial c=finiteCardinality ⟨levelMarkedGraphConeStratumListing listing h
      (fun v => marks v ∨ children v) ret c (levelMarkedRefinedGraphSelection listing h marks children ret
        (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target))⟩ ∧
      run.1%Factorial c=0 ∧ models run.2 := by
  have run := marked_tower_level_cached_stratum_ENTIRE_dictionary_source_numerator
    (h := h) (marks := marks) (children := children) (ret := ret) listing target models slotQuery assemblyQuery
    slotCorrect assemblyCorrect c cache valid
  have counted := marked_tower_level_literal_source_DFS_ENTIRE_original_graph_divmod listing colors target c
  exact ⟨run.1 ▸ counted.1,run.1 ▸ counted.2,run.2⟩

include slotCorrect assemblyCorrect in
theorem marked_tower_level_cached_complete_ENTIRE_dictionary_source_coefficient
    (cache : Cache) (valid : models cache) :
    (markedTowerLevelCachedCompleteCoefficient (h := h) (marks := marks) (ret := ret)
      listing target slotQuery assemblyQuery cache).1=
      markedTowerLevelLiteralSourceDFSCompleteCoefficient (h := h) (marks := marks) (ret := ret) listing target ∧
    models (markedTowerLevelCachedCompleteCoefficient (h := h) (marks := marks) (ret := ret)
      listing target slotQuery assemblyQuery cache).2 := by
  let visit := fun c : Fin (listing.elements.length-1+1) => fun current =>
    let stratum := markedTowerLevelCachedStratumNumerator (h := h) (marks := marks) (ret := ret)
      listing target slotQuery assemblyQuery c.val current
    ([stratum.1/Factorial c.val],stratum.2)
  let emit := fun c : Fin (listing.elements.length-1+1) =>
    [markedTowerLevelLiteralSourceDFSNumerator (h := h) (marks := marks) (ret := ret) listing target c.val/Factorial c.val]
  have correct : ∀ c ∈ (finListing (listing.elements.length-1+1)).elements,∀ current,models current →
      (visit c current).1=emit c ∧ models (visit c current).2 := by
    intro c _ current valid
    have run := marked_tower_level_cached_stratum_ENTIRE_dictionary_source_numerator
      (h := h) (marks := marks) (children := children) (ret := ret) listing target models slotQuery assemblyQuery
      slotCorrect assemblyCorrect c.val current valid
    exact ⟨congrArg (fun n => [n/Factorial c.val]) run.1,run.2⟩
  have executed := marked_tower_level_state_flatMap_ENTIRE_execution models visit emit _ correct cache valid
  refine ⟨?_,executed.2⟩
  change (markedTowerLevelStateFlatMap visit _ cache).1.sum=_
  rw [executed.1]
  change ((finListing (listing.elements.length-1+1)).elements.flatMap (fun c =>
    [markedTowerLevelLiteralSourceDFSNumerator (h := h) (marks := marks) (ret := ret) listing target c.val/Factorial c.val])).sum=_
  rw [←List.map_eq_flatMap]
  rfl

include colors slotCorrect assemblyCorrect in
theorem marked_tower_level_cached_complete_ENTIRE_dictionary_original_graph_count
    (cache : Cache) (valid : models cache) :
    let run := markedTowerLevelCachedCompleteCoefficient (h := h) (marks := marks) (ret := ret)
      listing target slotQuery assemblyQuery cache
    run.1=finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) ret)
      (levelMarkedRefinedGraphSelection listing h marks children ret
        (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target))⟩ ∧ models run.2 := by
  have run := marked_tower_level_cached_complete_ENTIRE_dictionary_source_coefficient
    (h := h) (marks := marks) (children := children) (ret := ret) listing target models slotQuery assemblyQuery
    slotCorrect assemblyCorrect cache valid
  exact ⟨run.1.trans (marked_tower_level_literal_source_DFS_ENTIRE_original_graph_count listing colors target),run.2⟩

include colors slotCorrect assemblyCorrect in
theorem marked_tower_level_cached_complete_ENTIRE_dictionary_original_native_coefficient
    (cache : Cache) (valid : models cache) :
    let run := markedTowerLevelCachedCompleteCoefficient (h := h) (marks := marks) (ret := ret)
      listing target slotQuery assemblyQuery cache
    run.1=levelRefinedNativeCoefficient (listing.elements.length-1) (selectionSize listing.elements marks)
      (selectionSize listing.elements children) ret.isSome target ∧ models run.2 := by
  have run := marked_tower_level_cached_complete_ENTIRE_dictionary_source_coefficient
    (h := h) (marks := marks) (children := children) (ret := ret) listing target models slotQuery assemblyQuery
    slotCorrect assemblyCorrect cache valid
  exact ⟨run.1.trans (marked_tower_level_literal_source_DFS_ENTIRE_original_native_coefficient listing colors target),run.2⟩

end SemanticOriginalCensus

/-- The actual raw mapped-query body is joined to the ENTIRE original graph
    census. The remaining hypotheses are the explicitly smaller raw recursive
    query and assembly execution contracts, not an assumed graph grammar. -/
theorem marked_tower_level_raw_child_queries_ENTIRE_original_census
    {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (target : LevelFiniteRefinedKey (listing.elements.length-1) (selectionSize listing.elements children))
    {Cache : Type w} (models : Cache → Prop)
    (childQuery : Nat → Nat → Nat → Bool → Cache → FiniteWeightedTable MarkedTowerLevelLiteralParentKey × Cache)
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → Cache →
      FiniteWeightedTable (Nat × Nat × Bool) × Cache)
    (childCorrect : ∀ size,size<listing.elements.length-1 → ∀ mu chi present cache,models cache →
      (∀ entry ∈ (childQuery size mu chi present cache).1,0<entry.2) ∧
      (∀ key,weightedTableLookup (childQuery size mu chi present cache).1 key=
        weightedTableLookup (markedTowerLevelReducedDictionary size mu chi present) key) ∧
      models (childQuery size mu chi present cache).2)
    (assemblyCorrect : ∀ rows size present cache,models cache →
      (∀ observe,weightedTableObservation (assemblyQuery rows size present cache).1 observe=
        weightedTableObservation (markedTowerLevelLiteralAssemblyTable
          (markedTowerLevelLiteralWordArray rows.length rows) size present) observe) ∧
      models (assemblyQuery rows size present cache).2)
    (cache : Cache) (valid : models cache) :
    let run := markedTowerLevelCachedCompleteCoefficient (h := h) (marks := marks) (ret := ret)
      listing target (markedTowerLevelRawMappedQuery childQuery) assemblyQuery cache
    run.1=finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) ret)
      (levelMarkedRefinedGraphSelection listing h marks children ret
        (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target))⟩ ∧
    run.1=levelRefinedNativeCoefficient (listing.elements.length-1) (selectionSize listing.elements marks)
      (selectionSize listing.elements children) ret.isSome target ∧ models run.2 := by
  have mapped : ∀ signature,0<signature.size → signature.size-1<listing.elements.length-1 →
      ∀ cache,models cache →
        (∀ observe,weightedTableObservation (markedTowerLevelRawMappedQuery childQuery signature cache).1 observe=
          weightedTableObservation (markedTowerLevelMappedSlot signature) observe) ∧
        ((markedTowerLevelRawMappedQuery childQuery signature cache).1=[] ↔ markedTowerLevelMappedSlot signature=[]) ∧
        models (markedTowerLevelRawMappedQuery childQuery signature cache).2 := by
    intro signature _ smaller cache valid
    exact marked_tower_level_raw_mapped_query_ENTIRE_dictionary_contract _ models childQuery childCorrect signature smaller cache valid
  have graph := marked_tower_level_cached_complete_ENTIRE_dictionary_original_graph_count listing colors target models
    (markedTowerLevelRawMappedQuery childQuery) assemblyQuery mapped assemblyCorrect cache valid
  have native := marked_tower_level_cached_complete_ENTIRE_dictionary_original_native_coefficient listing colors target models
    (markedTowerLevelRawMappedQuery childQuery) assemblyQuery mapped assemblyCorrect cache valid
  exact ⟨graph.1,native.1,graph.2⟩

/-- The raw reduced getter covers ALL numeric budgets, including invalid
    colors and every unsupported zero key; no original graph is supplied. -/
theorem marked_tower_level_reduced_dictionary_ENTIRE_numeric_getter
    (size mu chi : Nat) (present : Bool) (wanted : LevelFiniteRefinedKey size chi) :
    weightedTableLookup (markedTowerLevelReducedDictionary size mu chi present)
      (markedTowerLevelReducedDictionaryKey wanted)=
      (levelRefinedNativeReducedReturnCoefficient size mu chi present wanted : Int) := by
  by_cases guard : mu+chi+bitValue present≤size
  · have each := marked_tower_level_reduced_dictionary_ENTIRE_original_finite_getter
      (levelNumericInputListing size mu chi present) (levelNumericInputColorSpec size mu chi present)
    rw [level_numeric_input_parent_size size mu chi present guard,level_numeric_input_mark_count,
      level_numeric_input_child_count,level_numeric_input_return_flag] at each
    exact each wanted
  · rw [level_refined_native_reduced_return_invalid size mu chi present wanted guard]
    unfold markedTowerLevelReducedDictionary
    rw [level_refined_native_reduced_return_sparse_invalid size mu chi present guard]
    rfl

end ReducibleFlow.Formal

/-! FR518: whole physical raw alphabet and actual stored dictionary census. -/

namespace ReducibleFlow.Formal
open Classical
universe u w

/-- The original plain assembly key obeys the literal absent-return guard. -/
theorem marked_tower_level_plain_assembly_ENTIRE_literal_guard
    {C : Type u} {F : Type w} (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) :
    markedTowerLevelLiteralAssemblyGuard ret.isSome (levelAssemblyPlainKey cones frees data ret)=true := by
  cases ret <;> simp [markedTowerLevelLiteralAssemblyGuard,levelAssemblyPlainKey]

theorem marked_tower_level_literal_parent_ENTIRE_guarded_entry
    (assembly : Nat × Nat × Bool) (present : Bool)
    (guard : markedTowerLevelLiteralAssemblyGuard present assembly=true)
    (children : MarkedTowerLevelMappedSlotKey) :
    ((markedTowerLevelLiteralParentKey present assembly children).1,
      (markedTowerLevelLiteralParentKey present assembly children).2.1)=levelRecursiveArithmeticEntry assembly := by
  cases present with
  | true => rfl
  | false =>
    have pins : assembly.2.1=0 ∧ assembly.2.2=false := by
      simpa [markedTowerLevelLiteralAssemblyGuard] using guard
    simp [markedTowerLevelLiteralParentKey,levelRecursiveArithmeticEntry,pins.2]

section PhysicalParent
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (allocation : LevelColoredSlotArray h marks children ret c)

/-- The actual independent returned-child graphs, reindexed onto physical
    partition roots. Only the logically equivalent root-removed seed predicate
    is transported; the entire child edge relation is retained. -/
noncomputable def markedTowerLevelAllocatedPhysicalContents
    (word : ∀ i,MarkedTowerLevelAllocatedMappedChoice listing colors allocation i) :
    LevelPartialRecursiveContents (levelRecursiveAllocationIndexed colors allocation).val.partition
      (fun v => marks v ∨ children v) ret :=
  (dependentPiReindexLabels
    (levelIndexedPartialRootLabels (levelRecursiveAllocationIndexed colors allocation).val)
    (LevelPartialRecursiveGraph (levelRecursiveAllocationIndexed colors allocation).val.partition
      (fun v => marks v ∨ children v) ret)).backward
    (fun i => ⟨(word i).1.val, by
      have checked := (word i).1.property
      have predicates :
          (fun v : LevelPartialFiber (levelRecursiveAllocationIndexed colors allocation).val.partition
            (levelRecursiveAllocationRoot colors allocation i) =>
            (marks v.val ∧ v ≠ levelPartialFiberRoot _ _) ∨
            (children v.val ∧ v ≠ levelPartialFiberRoot _ _)) =
          (fun v => (marks v.val ∨ children v.val) ∧ v ≠ levelPartialFiberRoot _ _) := by
        funext v
        exact propext or_and_right.symm
      exact (congrArg (fun selected => LevelMarkedFlatSpec (word i).1.val
        (levelPartialFiberRoot _ _) selected (levelPartialContentReturn _ ret _)) predicates).mp checked⟩)

theorem marked_tower_level_allocated_physical_contents_ENTIRE_slot
    (word : ∀ i,MarkedTowerLevelAllocatedMappedChoice listing colors allocation i) (i : Fin c) :
    (markedTowerLevelAllocatedPhysicalContents listing colors allocation word
      (levelRecursiveAllocationRoot colors allocation i)).val = (word i).1.val := by
  unfold markedTowerLevelAllocatedPhysicalContents
  change (dependentPiPushforward
    (levelIndexedPartialRootLabels (levelRecursiveAllocationIndexed colors allocation).val)
    (LevelPartialRecursiveGraph (levelRecursiveAllocationIndexed colors allocation).val.partition
      (fun v => marks v ∨ children v) ret) _
    ((levelIndexedPartialRootLabels (levelRecursiveAllocationIndexed colors allocation).val).forward i)).val = _
  rw [dependent_pi_pushforward_at_forward]


noncomputable def markedTowerLevelAllocatedPhysicalOwn
    (word : ∀ i,MarkedTowerLevelAllocatedMappedChoice listing colors allocation i) :
    LevelPartialRecursiveOwnBits (levelRecursiveAllocationIndexed colors allocation).val.partition
      (fun v => marks v ∨ children v) ret
      (markedTowerLevelAllocatedPhysicalContents listing colors allocation word) := by
  let labels := levelIndexedPartialRootLabels (levelRecursiveAllocationIndexed colors allocation).val
  let own := fun root => (word (labels.backward root)).2.val
  refine ⟨own, (level_partial_recursive_own_rule_numeric listing _ _ _ _ own).mpr ?_⟩
  intro root forced
  obtain ⟨i,rfl⟩ : ∃ i,labels.forward i=root := ⟨labels.backward root,labels.right_inverse root⟩
  change (word (labels.backward (labels.forward i))).2.val=true
  rw [labels.left_inverse]
  apply (word i).2.property
  change (bipartiteOutDegree _ _ _)-bitValue (levelActualReturnShot _ _ _)=0 at forced ⊢
  have edges := marked_tower_level_allocated_physical_contents_ENTIRE_slot listing colors allocation word i
  change (markedTowerLevelAllocatedPhysicalContents listing colors allocation word (labels.forward i)).val = _ at edges
  rw [edges] at forced
  exact forced

theorem marked_tower_level_allocated_physical_own_ENTIRE_slot
    (word : ∀ i,MarkedTowerLevelAllocatedMappedChoice listing colors allocation i) (i : Fin c) :
    (markedTowerLevelAllocatedPhysicalOwn listing colors allocation word).val
      (levelRecursiveAllocationRoot colors allocation i) = (word i).2.val := by
  change (word ((levelIndexedPartialRootLabels (levelRecursiveAllocationIndexed colors allocation).val).backward
    ((levelIndexedPartialRootLabels (levelRecursiveAllocationIndexed colors allocation).val).forward i))).2.val = _
  rw [LabelIso.left_inverse]

/-- An actual original graph built by the proved converse from each source
    assembly and independently chosen returned graphs/own bits. The free escape
    choice is all true; it does not alter any reduced parent coordinate. -/
noncomputable def markedTowerLevelAllocatedPhysicalComponents
    (assembly : LevelPartialRecursiveAssembly (levelRecursiveAllocationIndexed colors allocation).val.partition
      (fun v => marks v ∨ children v) ret)
    (word : ∀ i,MarkedTowerLevelAllocatedMappedChoice listing colors allocation i) :
    LevelPartialRecursiveComponents listing (levelRecursiveAllocationIndexed colors allocation).val.partition
      (fun v => marks v ∨ children v) ret :=
  ⟨assembly,markedTowerLevelAllocatedPhysicalContents listing colors allocation word,
    markedTowerLevelAllocatedPhysicalOwn listing colors allocation word,⟨fun _ => true,fun _ _ => rfl⟩⟩

noncomputable def markedTowerLevelAllocatedPhysicalGraph
    (assembly : LevelPartialRecursiveAssembly (levelRecursiveAllocationIndexed colors allocation).val.partition
      (fun v => marks v ∨ children v) ret)
    (word : ∀ i,MarkedTowerLevelAllocatedMappedChoice listing colors allocation i) :
    LevelMarkedFlatGraph V h (fun v => marks v ∨ children v) ret :=
  levelMarkedDecorationGraph listing h (fun v => marks v ∨ children v) ret
    ⟨(levelRecursiveAllocationIndexed colors allocation).val.partition,
      levelPartialRecursiveComponentsDecoration listing _ _ _
        (fun v selected => selected.elim (colors.markNonroot v) (colors.childNonroot v))
        (fun r returned => ⟨(colors.properReturn r returned).1.symm,
          fun selected => selected.elim (colors.properReturn r returned).2.1 (colors.properReturn r returned).2.2⟩)
        (levelRecursiveAllocationIndexed colors allocation).property.2
        (markedTowerLevelAllocatedPhysicalComponents listing colors allocation assembly word)⟩

/-- Complete physical child keys; the source uses their proved reduced-return
    coordinate without changing the independent returned graphs. -/
noncomputable def markedTowerLevelAllocatedPhysicalFullKey
    (word : ∀ i,MarkedTowerLevelAllocatedMappedChoice listing colors allocation i) (i : Fin c) :=
  levelActualFiniteRefinedKey
    (levelPartialFiberListing listing (levelRecursiveAllocationIndexed colors allocation).val.partition
      (levelRecursiveAllocationRoot colors allocation i))
    (levelPartialFiberRoot (levelRecursiveAllocationIndexed colors allocation).val.partition
      (levelRecursiveAllocationRoot colors allocation i))
    (fun v => children v.val ∧ v ≠ levelPartialFiberRoot _ _)
    (levelPartialContentReturn (levelRecursiveAllocationIndexed colors allocation).val.partition ret
      (levelRecursiveAllocationRoot colors allocation i)) (word i).1.val (word i).1.property.loopless

theorem marked_tower_level_allocated_physical_full_key_ENTIRE_support
    (word : ∀ i,MarkedTowerLevelAllocatedMappedChoice listing colors allocation i) (i : Fin c) :
    LevelFiniteRefinedFullReturnSupport (markedTowerLevelAllocatedPhysicalFullKey listing colors allocation word i) := by
  apply level_actual_finite_refined_full_return_support
    (levelPartialFiberListing listing (levelRecursiveAllocationIndexed colors allocation).val.partition
      (levelRecursiveAllocationRoot colors allocation i)) _ (fun selected => selected.2 rfl)
    (levelListedChildIndexLabels _ _) (word i).1

theorem marked_tower_level_allocated_physical_contents_ENTIRE_entry
    (word : ∀ i,MarkedTowerLevelAllocatedMappedChoice listing colors allocation i) (i : Fin c) :
    levelPartialRecursiveEntryCoefficient listing (levelRecursiveAllocationIndexed colors allocation).val.partition
      (fun v => marks v ∨ children v) ret (markedTowerLevelAllocatedPhysicalContents listing colors allocation word)
      (levelRecursiveAllocationRoot colors allocation i) =
      levelFiniteRefinedEntry (markedTowerLevelAllocatedPhysicalFullKey listing colors allocation word i) := by
  unfold levelPartialRecursiveEntryCoefficient
  rw [marked_tower_level_allocated_physical_contents_ENTIRE_slot]
  exact (level_actual_finite_refined_entry _ _ _ _ _ _).symm

theorem marked_tower_level_allocated_physical_contents_ENTIRE_histogram
    (word : ∀ i,MarkedTowerLevelAllocatedMappedChoice listing colors allocation i) (i : Fin c) (tag : Nat × Bool) :
    levelPartialRecursiveChildCoefficient listing (levelRecursiveAllocationIndexed colors allocation).val.partition
      (fun v => marks v ∨ children v) children ret (markedTowerLevelAllocatedPhysicalContents listing colors allocation word)
      (levelRecursiveAllocationRoot colors allocation i) tag =
      levelFiniteRefinedHistogram (markedTowerLevelAllocatedPhysicalFullKey listing colors allocation word i) tag := by
  unfold levelPartialRecursiveChildCoefficient
  rw [marked_tower_level_allocated_physical_contents_ENTIRE_slot]
  exact (level_actual_finite_refined_histogram _ _ _ _ _ _ tag).symm

theorem marked_tower_level_allocated_physical_contents_ENTIRE_return
    (word : ∀ i,MarkedTowerLevelAllocatedMappedChoice listing colors allocation i) (i : Fin c) :
    levelPartialRecursiveReturnCoefficient listing (levelRecursiveAllocationIndexed colors allocation).val.partition
      (fun v => marks v ∨ children v) ret (markedTowerLevelAllocatedPhysicalContents listing colors allocation word)
      (levelRecursiveAllocationRoot colors allocation i) =
      levelFiniteRefinedReturn (markedTowerLevelAllocatedPhysicalFullKey listing colors allocation word i) := by
  unfold levelPartialRecursiveReturnCoefficient
  rw [marked_tower_level_allocated_physical_contents_ENTIRE_slot]
  rfl

noncomputable def markedTowerLevelAllocatedPhysicalParentKey
    (assembly : LevelPartialRecursiveAssembly (levelRecursiveAllocationIndexed colors allocation).val.partition
      (fun v => marks v ∨ children v) ret)
    (word : ∀ i,MarkedTowerLevelAllocatedMappedChoice listing colors allocation i) : MarkedTowerLevelLiteralParentKey :=
  markedTowerLevelLiteralParentKey
    (levelPartialAssemblyReturn (levelRecursiveAllocationIndexed colors allocation).val.partition ret).isSome
    (levelAssemblyPlainKey
      (levelPartialRootListing listing (levelRecursiveAllocationIndexed colors allocation).val.partition)
      (levelPartialFreeListing listing (levelRecursiveAllocationIndexed colors allocation).val.partition)
      assembly.val (levelPartialAssemblyReturn (levelRecursiveAllocationIndexed colors allocation).val.partition ret))
    (markedTowerLevelMappedProductWord ([],0) (fun i =>
      markedTowerLevelAllocatedMappedProjection listing colors allocation i (word i)))

variable (assembly : LevelPartialRecursiveAssembly (levelRecursiveAllocationIndexed colors allocation).val.partition
      (fun v => marks v ∨ children v) ret)
    (word : ∀ i,MarkedTowerLevelAllocatedMappedChoice listing colors allocation i)

/-- The actual source parent root coordinates are the original graph getters. -/
theorem marked_tower_level_allocated_physical_parent_ENTIRE_entry :
    ((markedTowerLevelAllocatedPhysicalParentKey listing colors allocation assembly word).1,
      (markedTowerLevelAllocatedPhysicalParentKey listing colors allocation assembly word).2.1) =
    (bipartiteOutDegree listing (markedTowerLevelAllocatedPhysicalGraph listing colors allocation assembly word).val h,
      levelActualReturnShot (markedTowerLevelAllocatedPhysicalGraph listing colors allocation assembly word).val ret h) := by
  have graph := level_recursive_components_entry_key listing
    (levelRecursiveAllocationIndexed colors allocation).val.partition (fun v => marks v ∨ children v) ret
    (fun v selected => selected.elim (colors.markNonroot v) (colors.childNonroot v))
    (fun r returned => ⟨(colors.properReturn r returned).1.symm,
      fun selected => selected.elim (colors.properReturn r returned).2.1 (colors.properReturn r returned).2.2⟩)
    (levelRecursiveAllocationIndexed colors allocation).property.2
    (markedTowerLevelAllocatedPhysicalComponents listing colors allocation assembly word)
  change (bipartiteOutDegree listing (markedTowerLevelAllocatedPhysicalGraph listing colors allocation assembly word).val h,
    levelActualReturnShot (markedTowerLevelAllocatedPhysicalGraph listing colors allocation assembly word).val ret h) = _ at graph
  rw [graph]
  exact marked_tower_level_literal_parent_ENTIRE_guarded_entry _ _
    (marked_tower_level_plain_assembly_ENTIRE_literal_guard _ _ assembly.val _) _


/-- All histogram coordinates of every emitted physical parent key, with no
    finite degree cut-off or assumed output alphabet. -/
theorem marked_tower_level_allocated_physical_parent_ENTIRE_histogram (tag : Nat × Bool) :
    (markedTowerLevelAllocatedPhysicalParentKey listing colors allocation assembly word).2.2.1.count tag =
    levelActualChildKeyHistogram listing (markedTowerLevelAllocatedPhysicalGraph listing colors allocation assembly word).val
      ret children tag := by
  have graph := level_recursive_components_child_keys listing
    (levelRecursiveAllocationIndexed colors allocation).val.partition (fun v => marks v ∨ children v) children ret
    (fun v selected => selected.elim (colors.markNonroot v) (colors.childNonroot v))
    (fun r returned => ⟨(colors.properReturn r returned).1.symm,
      fun selected => selected.elim (colors.properReturn r returned).2.1 (colors.properReturn r returned).2.2⟩)
    (levelRecursiveAllocationIndexed colors allocation).property.2 (fun _ selected => Or.inr selected)
    (markedTowerLevelAllocatedPhysicalComponents listing colors allocation assembly word) tag
  have reindex := level_recursive_arithmetic_children_reindex (finListing c)
    (levelPartialRootListing listing (levelRecursiveAllocationIndexed colors allocation).val.partition)
    (levelIndexedPartialRootLabels (levelRecursiveAllocationIndexed colors allocation).val)
    (fun root => decide (children root.val))
    (levelPartialRecursiveEntryCoefficient listing _ (fun v => marks v ∨ children v) ret
      (markedTowerLevelAllocatedPhysicalContents listing colors allocation word))
    (levelPartialRecursiveChildCoefficient listing _ (fun v => marks v ∨ children v) children ret
      (markedTowerLevelAllocatedPhysicalContents listing colors allocation word))
    (markedTowerLevelAllocatedPhysicalOwn listing colors allocation word).val tag
  change _ = _ at reindex
  change levelActualChildKeyHistogram listing (markedTowerLevelAllocatedPhysicalGraph listing colors allocation assembly word).val ret children tag = _ at graph
  dsimp only [markedTowerLevelAllocatedPhysicalComponents] at graph
  rw [graph,reindex]
  change (markedTowerLevelMappedProductWord ([],0) (fun i =>
    markedTowerLevelMappedInputKey (decide (children (levelRecursiveAllocationRoot colors allocation i).val))
      (levelFiniteRefinedReducedReturnKey (markedTowerLevelAllocatedPhysicalFullKey listing colors allocation word i))
      (word i).2.val)).1.count tag = _
  rw [marked_tower_level_mapped_product_word_ENTIRE_native_histogram]
  change levelRecursiveArithmeticChildren (finListing c).elements
    (fun i => decide (children (levelRecursiveAllocationRoot colors allocation i).val))
    (fun i => levelFiniteRefinedEntry (markedTowerLevelAllocatedPhysicalFullKey listing colors allocation word i))
    (fun i => levelFiniteRefinedHistogram (markedTowerLevelAllocatedPhysicalFullKey listing colors allocation word i))
    (fun i => (word i).2.val) tag =
    levelRecursiveArithmeticChildren (finListing c).elements
      (fun i => decide (children (levelRecursiveAllocationRoot colors allocation i).val))
      (fun i => levelPartialRecursiveEntryCoefficient listing _ _ _
        (markedTowerLevelAllocatedPhysicalContents listing colors allocation word) (levelRecursiveAllocationRoot colors allocation i))
      (fun i => levelPartialRecursiveChildCoefficient listing _ _ _ _
        (markedTowerLevelAllocatedPhysicalContents listing colors allocation word) (levelRecursiveAllocationRoot colors allocation i))
      (fun i => (markedTowerLevelAllocatedPhysicalOwn listing colors allocation word).val (levelRecursiveAllocationRoot colors allocation i)) tag
  simp only [marked_tower_level_allocated_physical_contents_ENTIRE_entry,
    marked_tower_level_allocated_physical_own_ENTIRE_slot]
  congr 1
  funext i tag
  exact (marked_tower_level_allocated_physical_contents_ENTIRE_histogram listing colors allocation word i tag).symm


/-- The literal reconstructed full Q equals the original graph's entire
    physical return column, not a reduced coordinate or finite-prefix check. -/
theorem marked_tower_level_allocated_physical_parent_ENTIRE_full_return :
    markedTowerLevelLiteralParentFullReturn (markedTowerLevelAllocatedPhysicalParentKey listing colors allocation assembly word) =
    levelActualReturnInDegree listing (markedTowerLevelAllocatedPhysicalGraph listing colors allocation assembly word).val ret := by
  have graph := level_recursive_components_return_key listing
    (levelRecursiveAllocationIndexed colors allocation).val.partition (fun v => marks v ∨ children v) ret
    (fun v selected => selected.elim (colors.markNonroot v) (colors.childNonroot v))
    (fun r returned => ⟨(colors.properReturn r returned).1.symm,
      fun selected => selected.elim (colors.properReturn r returned).2.1 (colors.properReturn r returned).2.2⟩)
    (levelRecursiveAllocationIndexed colors allocation).property.2
    (markedTowerLevelAllocatedPhysicalComponents listing colors allocation assembly word)
  change levelActualReturnInDegree listing (markedTowerLevelAllocatedPhysicalGraph listing colors allocation assembly word).val ret = _ at graph
  rw [graph,level_recursive_arithmetic_return_reindex (finListing c) _
    (levelIndexedPartialRootLabels (levelRecursiveAllocationIndexed colors allocation).val)]
  have guard : markedTowerLevelLiteralAssemblyGuard
      (levelPartialAssemblyReturn (levelRecursiveAllocationIndexed colors allocation).val.partition ret).isSome
      (levelAssemblyPlainKey
        (levelPartialRootListing listing (levelRecursiveAllocationIndexed colors allocation).val.partition)
        (levelPartialFreeListing listing (levelRecursiveAllocationIndexed colors allocation).val.partition)
        assembly.val (levelPartialAssemblyReturn (levelRecursiveAllocationIndexed colors allocation).val.partition ret))=true :=
    marked_tower_level_plain_assembly_ENTIRE_literal_guard _ _ assembly.val _

  unfold markedTowerLevelAllocatedPhysicalParentKey
  change markedTowerLevelLiteralParentFullReturn (markedTowerLevelLiteralParentKey _ _
    (markedTowerLevelMappedProductWord ([],0) (fun i =>
      markedTowerLevelMappedInputKey (decide (children (levelRecursiveAllocationRoot colors allocation i).val))
        (levelFiniteRefinedReducedReturnKey (markedTowerLevelAllocatedPhysicalFullKey listing colors allocation word i))
        (word i).2.val))) = _
  rw [marked_tower_level_literal_parent_ENTIRE_full_return _ _ _ _ _
    (marked_tower_level_allocated_physical_full_key_ENTIRE_support listing colors allocation word) _ _ guard]
  apply congrArg (levelRecursiveArithmeticReturn (finListing c).elements _)
  exact funext (fun i => (marked_tower_level_allocated_physical_contents_ENTIRE_return listing colors allocation word i).symm)

end PhysicalParent
end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
open Classical
universe u

/-- The source's Python tuple ordering for physical nonreturn child tags. -/
def markedTowerLevelRawChildLE (a b : Nat × Bool) : Bool :=
  decide (a.1<b.1 ∨ a.1=b.1 ∧ bitValue a.2≤bitValue b.2)

theorem marked_tower_level_raw_child_order_ENTIRE_transitive (a b c : Nat × Bool)
    (ab : markedTowerLevelRawChildLE a b=true) (bc : markedTowerLevelRawChildLE b c=true) :
    markedTowerLevelRawChildLE a c=true := by
  simp only [markedTowerLevelRawChildLE,decide_eq_true_eq] at *
  omega

theorem marked_tower_level_raw_child_order_ENTIRE_total (a b : Nat × Bool) :
    markedTowerLevelRawChildLE a b || markedTowerLevelRawChildLE b a=true := by
  simp only [Bool.or_eq_true,markedTowerLevelRawChildLE,decide_eq_true_eq]
  omega

theorem marked_tower_level_raw_child_order_ENTIRE_antisymmetric (a b : Nat × Bool)
    (ab : markedTowerLevelRawChildLE a b=true) (ba : markedTowerLevelRawChildLE b a=true) : a=b := by
  simp only [markedTowerLevelRawChildLE,decide_eq_true_eq] at ab ba
  exact Prod.ext (by omega) (marked_tower_level_bool_ENTIRE_value_eq a.2 b.2 (by omega))

/-- Repeated literal cartesian updates retain canonical tuple order even when
    an individual mapped child appends a root tag at the end of its own word. -/
theorem marked_tower_level_mapped_product_word_ENTIRE_sorted {c : Nat}
    (seed : MarkedTowerLevelMappedSlotKey) (word : Fin c → MarkedTowerLevelMappedSlotKey)
    (ordered : seed.1.Pairwise (fun a b => markedTowerLevelRawChildLE a b=true)) :
    (markedTowerLevelMappedProductWord seed word).1.Pairwise (fun a b => markedTowerLevelRawChildLE a b=true) := by
  induction c generalizing seed with
  | zero => simpa [markedTowerLevelMappedProductWord] using ordered
  | succ c ih =>
    change ((List.ofFn word).foldl markedTowerLevelMappedProductKey seed).1.Pairwise _
    rw [List.ofFn_succ,List.foldl_cons]
    apply ih
    exact List.pairwise_mergeSort marked_tower_level_raw_child_order_ENTIRE_transitive
      marked_tower_level_raw_child_order_ENTIRE_total _

theorem marked_tower_level_literal_child_word_ENTIRE_sorted {bound chi : Nat}
    (key : LevelFiniteRefinedKey bound chi) :
    (markedTowerLevelLiteralChildWord key).Pairwise (fun a b => markedTowerLevelRawChildLE a b=true) :=
  List.pairwise_mergeSort marked_tower_level_raw_child_order_ENTIRE_transitive
    marked_tower_level_raw_child_order_ENTIRE_total _

/-- All histogram coordinates identify the actual sorted raw word, including
    any malformed or out-of-range tag that a finite parent check could miss. -/
theorem marked_tower_level_raw_child_words_ENTIRE_equal (first second : List (Nat × Bool))
    (orderedFirst : first.Pairwise (fun a b => markedTowerLevelRawChildLE a b=true))
    (orderedSecond : second.Pairwise (fun a b => markedTowerLevelRawChildLE a b=true))
    (counts : ∀ tag,first.count tag=second.count tag) : first=second :=
  List.Perm.eq_of_pairwise (fun a b _ _ => marked_tower_level_raw_child_order_ENTIRE_antisymmetric a b)
    orderedFirst orderedSecond (List.perm_iff_count.mpr counts)

/-- Every supported finite FULL key has exactly the literal raw full-return
    getter after reducing q; all child return shots are restored. -/
theorem marked_tower_level_reduced_dictionary_key_ENTIRE_full_return {bound chi : Nat}
    (key : LevelFiniteRefinedKey bound chi) (supported : LevelFiniteRefinedFullReturnSupport key) :
    markedTowerLevelLiteralParentFullReturn
      (markedTowerLevelReducedDictionaryKey (levelFiniteRefinedReducedReturnKey key))=levelFiniteRefinedReturn key := by
  change levelFiniteRefinedReturn (levelFiniteRefinedReducedReturnKey key) + bitValue key.1.2 +
    ((markedTowerLevelLiteralChildWord (levelFiniteRefinedReducedReturnKey key)).map (fun tag => bitValue tag.2)).sum = _
  rw [marked_tower_level_literal_child_word_ENTIRE_return_shots]
  change key.2.2.val-levelFiniteRefinedTrackedReturnShots key + bitValue key.1.2 +
    levelFiniteRefinedChildReturnShots key=key.2.2.val
  rw [Nat.add_assoc]
  exact Nat.sub_add_cancel supported

section PhysicalRawParent
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (allocation : LevelColoredSlotArray h marks children ret c)
    (assembly : LevelPartialRecursiveAssembly (levelRecursiveAllocationIndexed colors allocation).val.partition
      (fun v => marks v ∨ children v) ret)
    (word : ∀ i,MarkedTowerLevelAllocatedMappedChoice listing colors allocation i)

/-- Every independent physical source assembly/returned-child/own-bit choice
    emits the EXACT reduced dictionary key of its actual original graph.
    No finite-support or desired grammar premise is supplied. -/
theorem marked_tower_level_allocated_physical_parent_ENTIRE_raw_graph_key :
    markedTowerLevelAllocatedPhysicalParentKey listing colors allocation assembly word =
    markedTowerLevelActualReducedDictionaryKey (marks := marks) listing
      (markedTowerLevelAllocatedPhysicalGraph listing colors allocation assembly word) := by
  let graph := markedTowerLevelAllocatedPhysicalGraph listing colors allocation assembly word
  let full := levelActualFiniteRefinedKey listing h children ret graph.val graph.property.loopless
  let key := markedTowerLevelAllocatedPhysicalParentKey listing colors allocation assembly word
  have entry := marked_tower_level_allocated_physical_parent_ENTIRE_entry listing colors allocation assembly word
  have actualEntry := level_actual_finite_refined_entry listing h children ret graph.val graph.property.loopless
  change (key.1,key.2.1)=_ at entry
  have entries : (key.1,key.2.1)=levelFiniteRefinedEntry full := entry.trans actualEntry.symm
  have actualHist := level_actual_finite_refined_histogram listing h children ret graph.val graph.property.loopless
  have words : key.2.2.1=markedTowerLevelLiteralChildWord (levelFiniteRefinedReducedReturnKey full) := by
    apply marked_tower_level_raw_child_words_ENTIRE_equal
    · exact marked_tower_level_mapped_product_word_ENTIRE_sorted ([],0) _ (by simp)
    · exact marked_tower_level_literal_child_word_ENTIRE_sorted _
    · intro tag
      rw [marked_tower_level_literal_child_word_ENTIRE_histogram]
      exact (marked_tower_level_allocated_physical_parent_ENTIRE_histogram listing colors allocation assembly word tag).trans
        (actualHist tag).symm
  have supported := level_actual_finite_refined_full_return_support listing h
    (fun selected => colors.childNonroot h selected rfl) (levelListedChildIndexLabels listing children) graph
  have fullReturn := marked_tower_level_allocated_physical_parent_ENTIRE_full_return listing colors allocation assembly word
  have finiteReturn := marked_tower_level_reduced_dictionary_key_ENTIRE_full_return full supported
  have returns : markedTowerLevelLiteralParentFullReturn key =
      markedTowerLevelLiteralParentFullReturn (markedTowerLevelReducedDictionaryKey (levelFiniteRefinedReducedReturnKey full)) :=
    fullReturn.trans finiteReturn.symm
  change key=markedTowerLevelReducedDictionaryKey (levelFiniteRefinedReducedReturnKey full)
  apply Prod.ext
  · exact congrArg (fun entry : Nat × Bool => entry.1) entries
  · apply Prod.ext
    · exact congrArg (fun entry : Nat × Bool => entry.2) entries
    · apply Prod.ext words
      change key.2.2.2=(levelFiniteRefinedReducedReturnKey full).2.2.val
      have root : key.2.1=full.1.2 := congrArg Prod.snd entries
      unfold markedTowerLevelLiteralParentFullReturn markedTowerLevelReducedDictionaryKey at returns
      change key.2.2.2+bitValue key.2.1+(key.2.2.1.map (fun tag => bitValue tag.2)).sum =
        (levelFiniteRefinedReducedReturnKey full).2.2.val+bitValue full.1.2+
          ((markedTowerLevelLiteralChildWord (levelFiniteRefinedReducedReturnKey full)).map (fun tag => bitValue tag.2)).sum at returns
      rw [root,words] at returns
      omega

end PhysicalRawParent
end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
open Classical
universe u

/-- The finite FULL-parent detector distinguishes every supported original key.
    Its finite histogram comparison is complete because the actual key supplies
    the outside-zero law, rather than a presumed source alphabet. -/
theorem marked_tower_level_raw_full_target_ENTIRE_finite_equality {bound chi : Nat}
    (first second : LevelFiniteRefinedKey bound chi)
    (supported : LevelFiniteRefinedFullReturnSupport first) :
    markedTowerLevelLiteralParentFullTargetCheck second
      (markedTowerLevelReducedDictionaryKey (levelFiniteRefinedReducedReturnKey first))=decide (first=second) := by
  apply Bool.eq_iff_iff.mpr
  simp only [markedTowerLevelLiteralParentFullTargetCheck,Bool.and_eq_true,
    level_finite_listing_boolean_all,decide_eq_true_eq]
  change (((levelFiniteRefinedEntry first=levelFiniteRefinedEntry second) ∧
    (∀ tag : LevelBoundedDegreeShot bound,
      (markedTowerLevelLiteralChildWord (levelFiniteRefinedReducedReturnKey first)).count (tag.1.val,tag.2)=
        levelFiniteRefinedHistogram second (tag.1.val,tag.2))) ∧
    markedTowerLevelLiteralParentFullReturn
      (markedTowerLevelReducedDictionaryKey (levelFiniteRefinedReducedReturnKey first))=levelFiniteRefinedReturn second) ↔ _
  rw [marked_tower_level_reduced_dictionary_key_ENTIRE_full_return first supported]
  simp only [marked_tower_level_literal_child_word_ENTIRE_histogram]
  constructor
  · rintro ⟨⟨entry,hist⟩,returned⟩
    apply level_finite_refined_key_lift_injective first second entry _ returned
    intro tag
    by_cases inside : tag.1≤bound
    · exact hist (⟨tag.1,by omega⟩,tag.2)
    · rw [level_finite_refined_histogram_outside first tag (by omega),
        level_finite_refined_histogram_outside second tag (by omega)]
  · intro same
    subst second
    exact ⟨⟨rfl,fun _ => rfl⟩,rfl⟩

theorem marked_tower_level_supported_full_keys_ENTIRE_raw_injective {bound chi : Nat}
    (first second : LevelFiniteRefinedKey bound chi)
    (supportedFirst : LevelFiniteRefinedFullReturnSupport first)
    (supportedSecond : LevelFiniteRefinedFullReturnSupport second)
    (same : markedTowerLevelReducedDictionaryKey (levelFiniteRefinedReducedReturnKey first)=
      markedTowerLevelReducedDictionaryKey (levelFiniteRefinedReducedReturnKey second)) : first=second := by
  have checked := marked_tower_level_raw_full_target_ENTIRE_finite_equality first second supportedFirst
  rw [same,marked_tower_level_raw_full_target_ENTIRE_finite_equality second second supportedSecond] at checked
  simpa using checked.symm

theorem marked_tower_level_raw_full_target_ENTIRE_raw_equality {bound chi : Nat}
    (first second : LevelFiniteRefinedKey bound chi)
    (supportedFirst : LevelFiniteRefinedFullReturnSupport first)
    (supportedSecond : LevelFiniteRefinedFullReturnSupport second) :
    markedTowerLevelLiteralParentFullTargetCheck second
      (markedTowerLevelReducedDictionaryKey (levelFiniteRefinedReducedReturnKey first))=
      decide (markedTowerLevelReducedDictionaryKey (levelFiniteRefinedReducedReturnKey first)=
        markedTowerLevelReducedDictionaryKey (levelFiniteRefinedReducedReturnKey second)) := by
  rw [marked_tower_level_raw_full_target_ENTIRE_finite_equality first second supportedFirst]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨fun same => congrArg (fun key => markedTowerLevelReducedDictionaryKey (levelFiniteRefinedReducedReturnKey key)) same,
    marked_tower_level_supported_full_keys_ENTIRE_raw_injective first second supportedFirst supportedSecond⟩

section RawPopulation
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (signatures : Fin c → LevelSlotSignature)
    (allocation : LevelSignatureAllocationStratum listing h marks children ret c signatures)

include colors allocation

/-- The entire literal source product is observed on genuine original graphs,
    for every raw key and arbitrary signed observables. -/
theorem marked_tower_level_literal_assembly_product_ENTIRE_physical_raw_population
    (observe : MarkedTowerLevelLiteralParentKey → Int) :
    weightedTableObservation (markedTowerLevelLiteralAssemblyProduct signatures
      (levelSlotRecursiveFreeCount (listing.elements.length-1) signatures)
      (levelSlotRecursiveResidualReturn ret.isSome signatures)) observe =
      ((levelPartialRecursiveAssemblyListing listing
        (levelRecursiveAllocationIndexed colors allocation.val).val.partition
        (fun v => marks v ∨ children v) ret).elements.map (fun assembly =>
          (markedTowerLevelOriginalAssemblyWeight listing colors signatures allocation assembly : Int) *
            ((generalPiListing (finListing c) (fun i =>
              markedTowerLevelAllocatedMappedChoiceListing listing colors allocation.val i)).elements.map (fun word =>
                observe (markedTowerLevelActualReducedDictionaryKey (marks := marks) listing
                  (markedTowerLevelAllocatedPhysicalGraph listing colors allocation.val assembly word)))).sum)).sum := by
  rw [marked_tower_level_literal_assembly_product_ENTIRE_original_population listing colors signatures allocation]
  apply congrArg List.sum
  apply List.map_congr_left
  intro assembly _
  apply congrArg (fun value : Int => (markedTowerLevelOriginalAssemblyWeight listing colors signatures allocation assembly : Int)*value)
  apply congrArg List.sum
  apply List.map_congr_left
  intro word _
  rw [level_recursive_allocation_assembly_return_flag]
  exact congrArg observe (marked_tower_level_allocated_physical_parent_ENTIRE_raw_graph_key
    listing colors allocation.val assembly word)

/-- Equality of observations on ALL original graphs is enough for the literal
    source product; extraneous raw keys are not hidden by finite checks. -/
theorem marked_tower_level_literal_assembly_product_ENTIRE_original_observation_ext
    (first second : MarkedTowerLevelLiteralParentKey → Int)
    (same : ∀ graph : LevelMarkedFlatGraph V h (fun v => marks v ∨ children v) ret,
      first (markedTowerLevelActualReducedDictionaryKey (marks := marks) listing graph)=
        second (markedTowerLevelActualReducedDictionaryKey (marks := marks) listing graph)) :
    weightedTableObservation (markedTowerLevelLiteralAssemblyProduct signatures
      (levelSlotRecursiveFreeCount (listing.elements.length-1) signatures)
      (levelSlotRecursiveResidualReturn ret.isSome signatures)) first =
    weightedTableObservation (markedTowerLevelLiteralAssemblyProduct signatures
      (levelSlotRecursiveFreeCount (listing.elements.length-1) signatures)
      (levelSlotRecursiveResidualReturn ret.isSome signatures)) second := by
  rw [marked_tower_level_literal_assembly_product_ENTIRE_physical_raw_population listing colors signatures allocation,
    marked_tower_level_literal_assembly_product_ENTIRE_physical_raw_population listing colors signatures allocation]
  simp only [same]

/-- Unsupported raw keys have zero source coefficient without assuming a
    finite output grammar or changing the physical label populations. -/
theorem marked_tower_level_literal_assembly_product_ENTIRE_raw_outside
    (wanted : MarkedTowerLevelLiteralParentKey)
    (absent : ∀ graph : LevelMarkedFlatGraph V h (fun v => marks v ∨ children v) ret,
      markedTowerLevelActualReducedDictionaryKey (marks := marks) listing graph≠wanted) :
    weightedTableLookup (markedTowerLevelLiteralAssemblyProduct signatures
      (levelSlotRecursiveFreeCount (listing.elements.length-1) signatures)
      (levelSlotRecursiveResidualReturn ret.isSome signatures)) wanted=0 := by
  have equal := marked_tower_level_literal_assembly_product_ENTIRE_original_observation_ext
    listing colors signatures allocation (fun key => if key=wanted then 1 else 0) (fun _ => 0)
    (fun graph => by simp [absent graph])
  exact equal.trans (by
    simp only [weightedTableObservation,Int.mul_zero]
    exact sum_map_zero_integer _)

/-- For every original parent key the literal raw lookup is exactly its FULL
    target observation, now including the derived complete output alphabet. -/
theorem marked_tower_level_literal_assembly_product_ENTIRE_raw_full_lookup
    (graph : LevelMarkedFlatGraph V h (fun v => marks v ∨ children v) ret) :
    weightedTableLookup (markedTowerLevelLiteralAssemblyProduct signatures
      (levelSlotRecursiveFreeCount (listing.elements.length-1) signatures)
      (levelSlotRecursiveResidualReturn ret.isSome signatures))
        (markedTowerLevelActualReducedDictionaryKey (marks := marks) listing graph) =
    weightedTableObservation (markedTowerLevelLiteralAssemblyProduct signatures
      (levelSlotRecursiveFreeCount (listing.elements.length-1) signatures)
      (levelSlotRecursiveResidualReturn ret.isSome signatures)) (fun key =>
        if markedTowerLevelLiteralParentFullTargetCheck
          (levelActualFiniteRefinedKey listing h children ret graph.val graph.property.loopless) key then 1 else 0) := by
  apply marked_tower_level_literal_assembly_product_ENTIRE_original_observation_ext listing colors signatures allocation
  intro candidate
  have supported := fun (g : LevelMarkedFlatGraph V h (fun v => marks v ∨ children v) ret) =>
    level_actual_finite_refined_full_return_support listing h
      (fun selected => colors.childNonroot h selected rfl) (levelListedChildIndexLabels listing children) g
  have checked : markedTowerLevelLiteralParentFullTargetCheck
      (levelActualFiniteRefinedKey listing h children ret graph.val graph.property.loopless)
      (markedTowerLevelActualReducedDictionaryKey (marks := marks) listing candidate)=
      decide (markedTowerLevelActualReducedDictionaryKey (marks := marks) listing candidate=
        markedTowerLevelActualReducedDictionaryKey (marks := marks) listing graph) :=
    marked_tower_level_raw_full_target_ENTIRE_raw_equality _ _ (supported candidate) (supported graph)
  simp only [checked,decide_eq_true_eq]

end RawPopulation
end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
open Classical
universe u w

section RawSource
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)

noncomputable def markedTowerLevelRawLeafContribution (c : Nat) (wanted : MarkedTowerLevelLiteralParentKey)
    (leaf : MarkedTowerLevelExecutedLeaf) : Nat :=
  (Factorial c / markedTowerLevelLiteralCounterFactor leaf.1) *
    (markedTowerLevelLiteralWordLabelProduct (selectionSize listing.elements marks)
      (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome leaf.1 *
      (weightedTableLookup leaf.2 wanted).toNat)

include colors

/-- The physical label factor removes precisely empty allocation strata;
    every other actual DFS word inherits arbitrary original-graph observations. -/
theorem marked_tower_level_literal_source_word_ENTIRE_raw_observation_ext {c : Nat}
    (word : LevelSlotSignatureWord (listing.elements.length-1) c)
    (guard : levelSlotSignatureBudgetGuard (selectionSize listing.elements marks) (selectionSize listing.elements children)
      ret.isSome (levelSlotSignatureWordList word)=true)
    (first second : MarkedTowerLevelLiteralParentKey → Int)
    (same : ∀ graph : LevelMarkedFlatGraph V h (fun v => marks v ∨ children v) ret,
      first (markedTowerLevelActualReducedDictionaryKey (marks := marks) listing graph)=
        second (markedTowerLevelActualReducedDictionaryKey (marks := marks) listing graph)) :
    let rows := levelSlotSignatureWordList word
    let signatures := markedTowerLevelLiteralWordArray c rows
    let table := markedTowerLevelLiteralAssemblyProduct signatures
      (levelSlotRecursiveFreeCount (listing.elements.length-1) signatures)
      (levelSlotRecursiveResidualReturn ret.isSome signatures)
    let labels := markedTowerLevelLiteralWordLabelProduct (selectionSize listing.elements marks)
      (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome rows
    labels*(weightedTableObservation table first).toNat=labels*(weightedTableObservation table second).toNat := by
  dsimp only
  rw [marked_tower_level_literal_label_product_ENTIRE_complete_factor _ _ _ _ word guard]
  by_cases zero : levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome (levelSlotSignatureWordList word)=0
  · simp only [zero,Nat.zero_mul]
  · let signatures := fun i => (word.val i).val
    have nonempty : (levelSignatureAllocationStratumListing listing colors c signatures).elements ≠ [] := by
      intro empty
      have counted := level_signature_allocation_stratum_count listing colors c signatures
      have sized := cardinality_from_listing ⟨levelSignatureAllocationStratumListing listing colors c signatures⟩
        (levelSignatureAllocationStratumListing listing colors c signatures)
      rw [empty] at sized
      exact zero (counted.symm.trans sized)
    obtain ⟨allocation,_⟩ := List.exists_mem_of_ne_nil _ nonempty
    rw [marked_tower_level_literal_word_array_ENTIRE_word,
      marked_tower_level_literal_assembly_product_ENTIRE_original_observation_ext listing colors signatures allocation first second same]

/-- Actual DFS visitation supplies the bounded word and budget guard. -/
theorem marked_tower_level_source_visited_ENTIRE_bounded_word {c : Nat}
    (rows : List LevelSlotSignature)
    (literal : rows ∈ markedTowerLevelLiteralDescriptorDFS c (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome none) :
    ∃ word : LevelSlotSignatureWord (listing.elements.length-1) c,
      levelSlotSignatureWordList word=rows ∧
      levelSlotSignatureBudgetGuard (selectionSize listing.elements marks) (selectionSize listing.elements children)
        ret.isSome (levelSlotSignatureWordList word)=true := by
  have permutation := marked_tower_level_literal_DFS_ENTIRE_permutation c (listing.elements.length-1)
    (selectionSize listing.elements marks) (selectionSize listing.elements children)
    (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome
    (none : Option (LevelBoundedSlotSignature (listing.elements.length-1))) (Nat.le_refl _)
    (marked_tower_level_DFS_ENTIRE_initial_populations listing colors)
  obtain ⟨bounded,visited,sameRows⟩ := List.mem_map.mp (permutation.mem_iff.mp literal)
  let word := markedTowerLevelDFSVisitedWord c (listing.elements.length-1)
    (selectionSize listing.elements marks) (selectionSize listing.elements children)
    (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome
    (marked_tower_level_DFS_ENTIRE_initial_populations listing colors) ⟨bounded,visited⟩
  have actual : levelSlotSignatureWordList word.val.val=rows := by
    rw [marked_tower_level_word_ENTIRE_raw_list,marked_tower_level_DFS_visited_word_ENTIRE_list,sameRows]
  have guard : levelSlotSignatureBudgetGuard (selectionSize listing.elements marks) (selectionSize listing.elements children)
      ret.isSome (levelSlotSignatureWordList word.val.val)=true := by
    rw [marked_tower_level_word_ENTIRE_raw_list,marked_tower_level_DFS_visited_word_ENTIRE_list]
    exact ((marked_tower_level_descriptor_DFS_ENTIRE_membership c (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome none bounded
      (marked_tower_level_DFS_ENTIRE_initial_populations listing colors)).mp visited).2.2.2.1
  exact ⟨word.val.val,actual,guard⟩

/-- Every genuinely visited source word has the complete raw observation law;
    size/budget bounds and physical allocation existence are derived from DFS. -/
theorem marked_tower_level_complete_prefix_leaf_ENTIRE_raw_observation_ext {c : Nat}
    (rows : List LevelSlotSignature)
    (visited : rows ∈ markedTowerLevelMappedPrunedDFS c (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome none)
    (first second : MarkedTowerLevelLiteralParentKey → Int)
    (same : ∀ graph : LevelMarkedFlatGraph V h (fun v => marks v ∨ children v) ret,
      first (markedTowerLevelActualReducedDictionaryKey (marks := marks) listing graph)=
        second (markedTowerLevelActualReducedDictionaryKey (marks := marks) listing graph)) :
    markedTowerLevelLiteralWordLabelProduct (selectionSize listing.elements marks)
      (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome rows *
      (weightedTableObservation (markedTowerLevelCompletePrefixLeaf (listing.elements.length-1) ret.isSome rows).2 first).toNat =
    markedTowerLevelLiteralWordLabelProduct (selectionSize listing.elements marks)
      (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome rows *
      (weightedTableObservation (markedTowerLevelCompletePrefixLeaf (listing.elements.length-1) ret.isSome rows).2 second).toNat := by
  rw [marked_tower_level_mapped_pruned_DFS_ENTIRE_filter] at visited
  have literal := (List.mem_filter.mp visited).1
  have positive := marked_tower_level_literal_DFS_ENTIRE_positive _ _ _ _ _ _ _ rows literal
  have length := marked_tower_level_literal_DFS_ENTIRE_length _ _ _ _ _ _ _ rows literal
  rw [marked_tower_level_complete_prefix_leaf_ENTIRE_word _ _ rows positive]
  obtain ⟨word,actual,guard⟩ := marked_tower_level_source_visited_ENTIRE_bounded_word listing colors rows literal
  have result := marked_tower_level_literal_source_word_ENTIRE_raw_observation_ext
    listing colors word guard first second same
  change _ = _ at result
  rw [actual] at result
  rw [length]
  exact result

/-- Every original graph's raw key is identified by the FULL-parent check on
    every other original graph, without an assumed supported source alphabet. -/
theorem marked_tower_level_original_raw_key_ENTIRE_full_target
    (graph candidate : LevelMarkedFlatGraph V h (fun v => marks v ∨ children v) ret) :
    markedTowerLevelLiteralParentFullTargetCheck
      (levelActualFiniteRefinedKey listing h children ret graph.val graph.property.loopless)
      (markedTowerLevelActualReducedDictionaryKey (marks := marks) listing candidate)=
      decide (markedTowerLevelActualReducedDictionaryKey (marks := marks) listing candidate=
        markedTowerLevelActualReducedDictionaryKey (marks := marks) listing graph) := by
  have supported := fun (g : LevelMarkedFlatGraph V h (fun v => marks v ∨ children v) ret) =>
    level_actual_finite_refined_full_return_support listing h
      (fun selected => colors.childNonroot h selected rfl) (levelListedChildIndexLabels listing children) g
  exact marked_tower_level_raw_full_target_ENTIRE_raw_equality _ _ (supported candidate) (supported graph)

end RawSource
end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
open Classical
universe u w

section CachedRawSource
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    {Cache : Type w} (models : Cache → Prop)
    (slotQuery : LevelSlotSignature → Cache → FiniteWeightedTable MarkedTowerLevelMappedSlotKey × Cache)
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → Cache →
      FiniteWeightedTable (Nat × Nat × Bool) × Cache)
    (slotCorrect : ∀ signature,0<signature.size → signature.size-1<listing.elements.length-1 →
      ∀ cache,models cache →
        (∀ observe,weightedTableObservation (slotQuery signature cache).1 observe=
          weightedTableObservation (markedTowerLevelMappedSlot signature) observe) ∧
        ((slotQuery signature cache).1=[] ↔ markedTowerLevelMappedSlot signature=[]) ∧
        models (slotQuery signature cache).2)
    (assemblyCorrect : ∀ rows size present cache,models cache →
      (∀ observe,weightedTableObservation (assemblyQuery rows size present cache).1 observe=
        weightedTableObservation (markedTowerLevelLiteralAssemblyTable
          (markedTowerLevelLiteralWordArray rows.length rows) size present) observe) ∧
      models (assemblyQuery rows size present cache).2)

/-- Raw dictionary reads from the same actual stateful prefix execution. This
    observes an arbitrary unbounded raw key rather than a finite parent target. -/
noncomputable def markedTowerLevelCachedRawStratumNumerator
    (wanted : MarkedTowerLevelLiteralParentKey) (c : Nat) (cache : Cache) : Nat × Cache :=
  let run := markedTowerLevelCachedDFS slotQuery assemblyQuery c (listing.elements.length-1)
    (selectionSize listing.elements marks) (selectionSize listing.elements children)
    (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome none [] [] cache
  ((run.1.map (markedTowerLevelRawLeafContribution (h := h) (marks := marks) (children := children) (ret := ret) listing c wanted)).sum,run.2)

noncomputable def markedTowerLevelPureRawStratumNumerator
    (wanted : MarkedTowerLevelLiteralParentKey) (c : Nat) : Nat :=
  ((markedTowerLevelMappedPrunedDFS c (listing.elements.length-1)
    (selectionSize listing.elements marks) (selectionSize listing.elements children)
    (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome none).map (fun rows =>
      markedTowerLevelRawLeafContribution (h := h) (marks := marks) (children := children) (ret := ret) listing c wanted
        (markedTowerLevelCompletePrefixLeaf (listing.elements.length-1) ret.isSome rows))).sum

include slotCorrect assemblyCorrect in
theorem marked_tower_level_cached_raw_stratum_ENTIRE_execution
    (wanted : MarkedTowerLevelLiteralParentKey) (c : Nat) (cache : Cache) (valid : models cache) :
    (markedTowerLevelCachedRawStratumNumerator (h := h) (marks := marks) (children := children) (ret := ret)
      listing slotQuery assemblyQuery wanted c cache).1=
      markedTowerLevelPureRawStratumNumerator (h := h) (marks := marks) (children := children) (ret := ret) listing wanted c ∧
    models (markedTowerLevelCachedRawStratumNumerator (h := h) (marks := marks) (children := children) (ret := ret)
      listing slotQuery assemblyQuery wanted c cache).2 := by
  let measure := markedTowerLevelRawLeafContribution (h := h) (marks := marks) (children := children) (ret := ret) listing c wanted
  have respects : ∀ rows first second,
      (∀ observe,weightedTableObservation first observe=weightedTableObservation second observe) →
      measure (rows,first)=measure (rows,second) := by
    intro rows first second same
    unfold measure markedTowerLevelRawLeafContribution weightedTableLookup
    dsimp only
    rw [same]
  have run := marked_tower_level_cached_DFS_ENTIRE_dictionary_execution (listing.elements.length-1) ret.isSome
    models slotQuery assemblyQuery slotCorrect assemblyCorrect measure respects c (listing.elements.length-1)
    (selectionSize listing.elements marks) (selectionSize listing.elements children)
    (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome none [] [] cache valid
    (by simp) (by simp) .nil
  exact ⟨congrArg List.sum (by simpa only [List.nil_append] using run.1),run.2⟩

include colors in
/-- The actual raw-key numerator vanishes at EVERY key outside the original
    graph alphabet, including malformed unbounded child words. -/
theorem marked_tower_level_pure_raw_stratum_ENTIRE_outside
    (wanted : MarkedTowerLevelLiteralParentKey)
    (absent : ∀ graph : LevelMarkedFlatGraph V h (fun v => marks v ∨ children v) ret,
      markedTowerLevelActualReducedDictionaryKey (marks := marks) listing graph≠wanted) (c : Nat) :
    markedTowerLevelPureRawStratumNumerator (h := h) (marks := marks) (children := children) (ret := ret) listing wanted c=0 := by
  unfold markedTowerLevelPureRawStratumNumerator
  rw [marked_tower_level_sum_ENTIRE_zero]
  intro rows visited
  have equal := marked_tower_level_complete_prefix_leaf_ENTIRE_raw_observation_ext listing colors rows visited
    (fun key => if key=wanted then 1 else 0) (fun _ => 0) (fun graph => by simp [absent graph])
  have zero : weightedTableObservation
      (markedTowerLevelCompletePrefixLeaf (listing.elements.length-1) ret.isSome rows).2 (fun _ => (0:Int))=0 := by
    simp only [weightedTableObservation,Int.mul_zero]
    exact sum_map_zero_integer _
  rw [zero] at equal
  unfold markedTowerLevelRawLeafContribution
  rw [show (markedTowerLevelCompletePrefixLeaf (listing.elements.length-1) ret.isSome rows).1=rows from rfl]
  change _ * (_ * (weightedTableObservation _ (fun key => if key=wanted then 1 else 0)).toNat)=0
  rw [equal]
  simp

include colors in
/-- The literal raw-key numerator, on its derived entire alphabet, is the
    already proved FULL-target numerator with exact labels and symmetry factor. -/
theorem marked_tower_level_pure_raw_stratum_ENTIRE_full_target
    (graph : LevelMarkedFlatGraph V h (fun v => marks v ∨ children v) ret) (c : Nat) :
    markedTowerLevelPureRawStratumNumerator (h := h) (marks := marks) (children := children) (ret := ret) listing
      (markedTowerLevelActualReducedDictionaryKey (marks := marks) listing graph) c=
    markedTowerLevelLiteralSourceDFSNumerator (h := h) (marks := marks) (children := children) (ret := ret) listing
      (levelActualFiniteRefinedKey listing h children ret graph.val graph.property.loopless) c := by
  unfold markedTowerLevelPureRawStratumNumerator markedTowerLevelLiteralSourceDFSNumerator
  apply congrArg List.sum
  apply List.map_congr_left
  intro rows visited
  have equal := marked_tower_level_complete_prefix_leaf_ENTIRE_raw_observation_ext listing colors rows visited
    (fun key => if key=markedTowerLevelActualReducedDictionaryKey (marks := marks) listing graph then 1 else 0)
    (fun key => if markedTowerLevelLiteralParentFullTargetCheck
      (levelActualFiniteRefinedKey listing h children ret graph.val graph.property.loopless) key then 1 else 0)
    (fun candidate => by simp only [marked_tower_level_original_raw_key_ENTIRE_full_target listing colors graph candidate,decide_eq_true_eq])
  have contribution := marked_tower_level_executed_leaf_ENTIRE_contribution listing
    (levelActualFiniteRefinedKey listing h children ret graph.val graph.property.loopless) c rows visited
  rw [←contribution]
  unfold markedTowerLevelRawLeafContribution markedTowerLevelExecutedLeafContribution
  change _ * _ = _ * _
  exact congrArg (fun value : Nat => (Factorial c / markedTowerLevelLiteralCounterFactor rows)*value) equal

/-- All strata use the real ordered cache traversal and the source's whole
    J! division. The key is arbitrary and is never enumerated by a finite proxy. -/
noncomputable def markedTowerLevelCachedRawCompleteLookup
    (wanted : MarkedTowerLevelLiteralParentKey) (cache : Cache) : Nat × Cache :=
  let run := markedTowerLevelStateFlatMap (fun c : Fin (listing.elements.length-1+1) => fun current =>
    let stratum := markedTowerLevelCachedRawStratumNumerator (h := h) (marks := marks) (children := children) (ret := ret)
      listing slotQuery assemblyQuery wanted c.val current
    ([stratum.1/Factorial c.val],stratum.2)) (finListing (listing.elements.length-1+1)).elements cache
  (run.1.sum,run.2)

include slotCorrect assemblyCorrect in
theorem marked_tower_level_cached_raw_complete_ENTIRE_execution
    (wanted : MarkedTowerLevelLiteralParentKey) (cache : Cache) (valid : models cache) :
    (markedTowerLevelCachedRawCompleteLookup (h := h) (marks := marks) (children := children) (ret := ret)
      listing slotQuery assemblyQuery wanted cache).1=
      ((finListing (listing.elements.length-1+1)).elements.map (fun c =>
        markedTowerLevelPureRawStratumNumerator (h := h) (marks := marks) (children := children) (ret := ret) listing wanted c.val/Factorial c.val)).sum ∧
    models (markedTowerLevelCachedRawCompleteLookup (h := h) (marks := marks) (children := children) (ret := ret)
      listing slotQuery assemblyQuery wanted cache).2 := by
  let visit := fun c : Fin (listing.elements.length-1+1) => fun current =>
    let stratum := markedTowerLevelCachedRawStratumNumerator (h := h) (marks := marks) (children := children) (ret := ret)
      listing slotQuery assemblyQuery wanted c.val current
    ([stratum.1/Factorial c.val],stratum.2)
  let emit := fun c : Fin (listing.elements.length-1+1) =>
    [markedTowerLevelPureRawStratumNumerator (h := h) (marks := marks) (children := children) (ret := ret) listing wanted c.val/Factorial c.val]
  have correct : ∀ c ∈ (finListing (listing.elements.length-1+1)).elements,∀ current,models current →
      (visit c current).1=emit c ∧ models (visit c current).2 := by
    intro c _ current valid
    have run := marked_tower_level_cached_raw_stratum_ENTIRE_execution
      (h := h) (marks := marks) (children := children) (ret := ret) listing models slotQuery assemblyQuery
      slotCorrect assemblyCorrect wanted c.val current valid
    exact ⟨congrArg (fun n => [n/Factorial c.val]) run.1,run.2⟩
  have executed := marked_tower_level_state_flatMap_ENTIRE_execution models visit emit _ correct cache valid
  refine ⟨?_,executed.2⟩
  change (markedTowerLevelStateFlatMap visit _ cache).1.sum=_
  rw [executed.1,←List.map_eq_flatMap]

include colors slotCorrect assemblyCorrect in
/-- END-TO-END ALL raw-key source getters equal the original graph dictionary.
    Complete raw support is derived from independent physical graph assembly;
    only smaller-child and assembly cache execution contracts remain explicit. -/
theorem marked_tower_level_cached_raw_complete_ENTIRE_original_dictionary
    (wanted : MarkedTowerLevelLiteralParentKey) (cache : Cache) (valid : models cache) :
    ((markedTowerLevelCachedRawCompleteLookup (h := h) (marks := marks) (children := children) (ret := ret)
      listing slotQuery assemblyQuery wanted cache).1 : Int)=
      weightedTableLookup (markedTowerLevelReducedDictionary (listing.elements.length-1)
        (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome) wanted ∧
    models (markedTowerLevelCachedRawCompleteLookup (h := h) (marks := marks) (children := children) (ret := ret)
      listing slotQuery assemblyQuery wanted cache).2 := by
  have executed := marked_tower_level_cached_raw_complete_ENTIRE_execution
    (h := h) (marks := marks) (children := children) (ret := ret) listing models slotQuery assemblyQuery
    slotCorrect assemblyCorrect wanted cache valid
  refine ⟨?_,executed.2⟩
  rw [executed.1,marked_tower_level_reduced_dictionary_ENTIRE_original_graph_lookup listing colors]
  by_cases supported : ∃ graph : LevelMarkedFlatGraph V h (fun v => marks v ∨ children v) ret,
      markedTowerLevelActualReducedDictionaryKey (marks := marks) listing graph=wanted
  · obtain ⟨graph,rfl⟩ := supported
    simp only [marked_tower_level_pure_raw_stratum_ENTIRE_full_target listing colors graph]
    have counted := marked_tower_level_literal_source_DFS_ENTIRE_original_graph_count listing colors
      (levelActualFiniteRefinedKey listing h children ret graph.val graph.property.loopless)
    have predicate : (fun candidate : LevelMarkedFlatGraph V h (fun v => marks v ∨ children v) ret =>
        markedTowerLevelActualReducedDictionaryKey (marks := marks) listing candidate=
          markedTowerLevelActualReducedDictionaryKey (marks := marks) listing graph)=
      levelMarkedRefinedGraphSelection listing h marks children ret
        (levelFiniteRefinedEntry (levelActualFiniteRefinedKey listing h children ret graph.val graph.property.loopless))
        (levelFiniteRefinedHistogram (levelActualFiniteRefinedKey listing h children ret graph.val graph.property.loopless))
        (levelFiniteRefinedReturn (levelActualFiniteRefinedKey listing h children ret graph.val graph.property.loopless)) := by
      funext candidate
      apply propext
      have checked := marked_tower_level_original_raw_key_ENTIRE_full_target listing colors graph candidate
      have finite := marked_tower_level_raw_full_target_ENTIRE_finite_equality
        (levelActualFiniteRefinedKey listing h children ret candidate.val candidate.property.loopless)
        (levelActualFiniteRefinedKey listing h children ret graph.val graph.property.loopless)
        (level_actual_finite_refined_full_return_support listing h
          (fun selected => colors.childNonroot h selected rfl) (levelListedChildIndexLabels listing children) candidate)
      have same : (markedTowerLevelActualReducedDictionaryKey (marks := marks) listing candidate=
          markedTowerLevelActualReducedDictionaryKey (marks := marks) listing graph) ↔
        levelActualFiniteRefinedKey listing h children ret candidate.val candidate.property.loopless=
          levelActualFiniteRefinedKey listing h children ret graph.val graph.property.loopless := by
        have boolEq := checked.symm.trans finite
        simpa only [decide_eq_true_eq] using Bool.eq_iff_iff.mp boolEq
      exact same.trans (level_actual_finite_refined_selection listing h children ret candidate.val
        candidate.property.loopless _).symm
    rw [predicate]
    exact congrArg (fun n : Nat => (n : Int)) counted
  · have absent : ∀ graph : LevelMarkedFlatGraph V h (fun v => marks v ∨ children v) ret,
        markedTowerLevelActualReducedDictionaryKey (marks := marks) listing graph≠wanted := by
      intro graph same
      exact supported ⟨graph,same⟩
    simp only [marked_tower_level_pure_raw_stratum_ENTIRE_outside listing colors wanted absent,Nat.zero_div]
    rw [sum_map_zero_weights]
    have empty := cardinality_empty
      ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) ret)
        (fun graph => markedTowerLevelActualReducedDictionaryKey (marks := marks) listing graph=wanted)⟩
      (fun graph => absent graph.val graph.property)
    rw [empty]

end CachedRawSource
end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
open Classical
universe u w

theorem marked_tower_source_sum_ENTIRE_nonnegative {A : Type u} (xs : List A) (weight : A → Int)
    (positive : ∀ a∈xs,0≤weight a) : 0≤(xs.map weight).sum := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons a xs ih =>
    exact Int.add_nonneg (positive a List.mem_cons_self)
      (ih (fun b member => positive b (List.mem_cons_of_mem a member)))

section RawWeights
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)

include colors in
/-- Arbitrary nonnegative raw observations are nonnegative because the source
    product is a sum over actual independently assembled original graphs. -/
theorem marked_tower_level_literal_product_ENTIRE_raw_nonnegative {c : Nat}
    (signatures : Fin c → LevelSlotSignature)
    (allocation : LevelSignatureAllocationStratum listing h marks children ret c signatures)
    (observe : MarkedTowerLevelLiteralParentKey → Int) (positive : ∀ key,0≤observe key) :
    0≤weightedTableObservation (markedTowerLevelLiteralAssemblyProduct signatures
      (levelSlotRecursiveFreeCount (listing.elements.length-1) signatures)
      (levelSlotRecursiveResidualReturn ret.isSome signatures)) observe := by
  rw [marked_tower_level_literal_assembly_product_ENTIRE_physical_raw_population listing colors signatures allocation]
  apply marked_tower_source_sum_ENTIRE_nonnegative
  intro assembly _
  apply Int.mul_nonneg (Int.natCast_nonneg _)
  exact marked_tower_source_sum_ENTIRE_nonnegative _ _ (fun _ _ => positive _)

include colors in
/-- Source natural-number conversion loses no signed mass: actual label
    weights derive nonnegative raw coefficients, with empty strata handled by
    the real zero label factor rather than an assumed grammar. -/
theorem marked_tower_level_literal_source_word_ENTIRE_raw_integer_weight {c : Nat}
    (word : LevelSlotSignatureWord (listing.elements.length-1) c)
    (guard : levelSlotSignatureBudgetGuard (selectionSize listing.elements marks) (selectionSize listing.elements children)
      ret.isSome (levelSlotSignatureWordList word)=true)
    (observe : MarkedTowerLevelLiteralParentKey → Int) (positive : ∀ key,0≤observe key) :
    let rows := levelSlotSignatureWordList word
    let signatures := markedTowerLevelLiteralWordArray c rows
    let table := markedTowerLevelLiteralAssemblyProduct signatures
      (levelSlotRecursiveFreeCount (listing.elements.length-1) signatures)
      (levelSlotRecursiveResidualReturn ret.isSome signatures)
    let labels := markedTowerLevelLiteralWordLabelProduct (selectionSize listing.elements marks)
      (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome rows
    ((labels*(weightedTableObservation table observe).toNat : Nat) : Int)=
      (labels:Int)*weightedTableObservation table observe := by
  dsimp only
  rw [marked_tower_level_literal_label_product_ENTIRE_complete_factor _ _ _ _ word guard]
  by_cases zero : levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome (levelSlotSignatureWordList word)=0
  · simp only [zero,Nat.zero_mul,Int.natCast_zero,Int.zero_mul]
  · let signatures := fun i => (word.val i).val
    have nonempty : (levelSignatureAllocationStratumListing listing colors c signatures).elements ≠ [] := by
      intro empty
      have counted := level_signature_allocation_stratum_count listing colors c signatures
      have sized := cardinality_from_listing ⟨levelSignatureAllocationStratumListing listing colors c signatures⟩
        (levelSignatureAllocationStratumListing listing colors c signatures)
      rw [empty] at sized
      exact zero (counted.symm.trans sized)
    obtain ⟨allocation,_⟩ := List.exists_mem_of_ne_nil _ nonempty
    rw [marked_tower_level_literal_word_array_ENTIRE_word,Int.natCast_mul,
      Int.toNat_of_nonneg (marked_tower_level_literal_product_ENTIRE_raw_nonnegative
        listing colors signatures allocation observe positive)]

include colors in
/-- Every visited physical-label leaf has its genuine signed integer weight;
    no negative unsupported output is erased by conversion to naturals. -/
theorem marked_tower_level_complete_prefix_leaf_ENTIRE_raw_integer_weight {c : Nat}
    (rows : List LevelSlotSignature)
    (visited : rows ∈ markedTowerLevelMappedPrunedDFS c (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome none)
    (observe : MarkedTowerLevelLiteralParentKey → Int) (positive : ∀ key,0≤observe key) :
    let labels := markedTowerLevelLiteralWordLabelProduct (selectionSize listing.elements marks)
      (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome rows
    ((labels*(weightedTableObservation
      (markedTowerLevelCompletePrefixLeaf (listing.elements.length-1) ret.isSome rows).2 observe).toNat : Nat) : Int)=
      (labels:Int)*weightedTableObservation
        (markedTowerLevelCompletePrefixLeaf (listing.elements.length-1) ret.isSome rows).2 observe := by
  rw [marked_tower_level_mapped_pruned_DFS_ENTIRE_filter] at visited
  have literal := (List.mem_filter.mp visited).1
  have positiveSize := marked_tower_level_literal_DFS_ENTIRE_positive _ _ _ _ _ _ _ rows literal
  have length := marked_tower_level_literal_DFS_ENTIRE_length _ _ _ _ _ _ _ rows literal
  obtain ⟨word,actual,guard⟩ := marked_tower_level_source_visited_ENTIRE_bounded_word listing colors rows literal
  have result := marked_tower_level_literal_source_word_ENTIRE_raw_integer_weight listing colors word guard observe positive
  change _ = _ at result
  rw [actual] at result
  rw [marked_tower_level_complete_prefix_leaf_ENTIRE_word _ _ rows positiveSize,length]
  exact result

variable {Cache : Type w} (models : Cache → Prop)
    (slotQuery : LevelSlotSignature → Cache → FiniteWeightedTable MarkedTowerLevelMappedSlotKey × Cache)
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → Cache →
      FiniteWeightedTable (Nat × Nat × Bool) × Cache)
    (slotCorrect : ∀ signature,0<signature.size → signature.size-1<listing.elements.length-1 →
      ∀ cache,models cache →
        (∀ observe,weightedTableObservation (slotQuery signature cache).1 observe=
          weightedTableObservation (markedTowerLevelMappedSlot signature) observe) ∧
        ((slotQuery signature cache).1=[] ↔ markedTowerLevelMappedSlot signature=[]) ∧
        models (slotQuery signature cache).2)
    (assemblyCorrect : ∀ rows size present cache,models cache →
      (∀ observe,weightedTableObservation (assemblyQuery rows size present cache).1 observe=
        weightedTableObservation (markedTowerLevelLiteralAssemblyTable
          (markedTowerLevelLiteralWordArray rows.length rows) size present) observe) ∧
      models (assemblyQuery rows size present cache).2)

include colors slotCorrect assemblyCorrect in
/-- Whole raw-key J! division is exact at every cone stratum, including every
    malformed/outside key. This is the actual cache-threaded prefix execution. -/
theorem marked_tower_level_cached_raw_stratum_ENTIRE_exact_division
    (wanted : MarkedTowerLevelLiteralParentKey) (c : Nat) (cache : Cache) (valid : models cache) :
    (markedTowerLevelCachedRawStratumNumerator (h := h) (marks := marks) (children := children) (ret := ret)
      listing slotQuery assemblyQuery wanted c cache).1 % Factorial c=0 ∧
    models (markedTowerLevelCachedRawStratumNumerator (h := h) (marks := marks) (children := children) (ret := ret)
      listing slotQuery assemblyQuery wanted c cache).2 := by
  have executed := marked_tower_level_cached_raw_stratum_ENTIRE_execution
    (h := h) (marks := marks) (children := children) (ret := ret) listing models slotQuery assemblyQuery
    slotCorrect assemblyCorrect wanted c cache valid
  refine ⟨?_,executed.2⟩
  rw [executed.1]
  by_cases supported : ∃ graph : LevelMarkedFlatGraph V h (fun v => marks v ∨ children v) ret,
      markedTowerLevelActualReducedDictionaryKey (marks := marks) listing graph=wanted
  · obtain ⟨graph,rfl⟩ := supported
    rw [marked_tower_level_pure_raw_stratum_ENTIRE_full_target listing colors graph]
    exact (marked_tower_level_literal_source_DFS_ENTIRE_original_graph_divmod listing colors _ c).2
  · rw [marked_tower_level_pure_raw_stratum_ENTIRE_outside listing colors wanted
      (fun graph same => supported ⟨graph,same⟩)]
    exact Nat.zero_mod _

end RawWeights
end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
open Classical
universe u w

theorem marked_tower_source_sum_ENTIRE_signed_parts {A : Type u} (xs : List A) (weight : A → Int) :
    (xs.map weight).sum=((xs.map (fun a => (weight a).toNat)).sum : Int)-
      ((xs.map (fun a => (-weight a).toNat)).sum : Int) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,Int.natCast_add]
    omega

theorem marked_tower_source_table_ENTIRE_flatMap_lookup {A : Type u} {K : Type w}
    [DecidableEq K] (xs : List A) (tables : A → FiniteWeightedTable K) (wanted : K) :
    weightedTableLookup (xs.flatMap tables) wanted=(xs.map (fun a => weightedTableLookup (tables a) wanted)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons,weightedTableLookup,weighted_table_observation_append]
    change _+weightedTableLookup (xs.flatMap tables) wanted=_
    rw [ih]
    rfl

section RawStoredTable
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    {Cache : Type w} (models : Cache → Prop)
    (slotQuery : LevelSlotSignature → Cache → FiniteWeightedTable MarkedTowerLevelMappedSlotKey × Cache)
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → Cache →
      FiniteWeightedTable (Nat × Nat × Bool) × Cache)
    (slotCorrect : ∀ signature,0<signature.size → signature.size-1<listing.elements.length-1 →
      ∀ cache,models cache →
        (∀ observe,weightedTableObservation (slotQuery signature cache).1 observe=
          weightedTableObservation (markedTowerLevelMappedSlot signature) observe) ∧
        ((slotQuery signature cache).1=[] ↔ markedTowerLevelMappedSlot signature=[]) ∧
        models (slotQuery signature cache).2)
    (assemblyCorrect : ∀ rows size present cache,models cache →
      (∀ observe,weightedTableObservation (assemblyQuery rows size present cache).1 observe=
        weightedTableObservation (markedTowerLevelLiteralAssemblyTable
          (markedTowerLevelLiteralWordArray rows.length rows) size present) observe) ∧
      models (assemblyQuery rows size present cache).2)

include slotCorrect assemblyCorrect in
/-- Signed observations of the SAME executed prefix leaves are preserved even
    when smaller dictionaries have arbitrary order or signed duplicate entries. -/
theorem marked_tower_level_cached_DFS_ENTIRE_signed_leaf_sum
    (measure : MarkedTowerLevelExecutedLeaf → Int)
    (respects : ∀ rows first second,
      (∀ observe,weightedTableObservation first observe=weightedTableObservation second observe) →
      measure (rows,first)=measure (rows,second))
    (c : Nat) (cache : Cache) (valid : models cache) :
    ((markedTowerLevelCachedDFS slotQuery assemblyQuery c (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome none [] [] cache).1.map measure).sum=
    ((markedTowerLevelMappedPrunedDFS c (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome none).map
        (fun rows => measure (markedTowerLevelCompletePrefixLeaf (listing.elements.length-1) ret.isSome rows))).sum := by
  have execute (f : Int → Nat) := marked_tower_level_cached_DFS_ENTIRE_dictionary_execution
    (listing.elements.length-1) ret.isSome models slotQuery assemblyQuery slotCorrect assemblyCorrect
    (fun leaf => f (measure leaf)) (fun rows first second same => congrArg f (respects rows first second same))
    c (listing.elements.length-1) (selectionSize listing.elements marks) (selectionSize listing.elements children)
    (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome none [] [] cache valid
    (by simp) (by simp) .nil
  have pos := congrArg List.sum (execute Int.toNat).1
  have neg := congrArg List.sum (execute (fun z => (-z).toNat)).1
  simp only [List.nil_append] at pos neg
  rw [marked_tower_source_sum_ENTIRE_signed_parts]
  have pure := marked_tower_source_sum_ENTIRE_signed_parts
    (markedTowerLevelMappedPrunedDFS c (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome none)
    (fun rows => measure (markedTowerLevelCompletePrefixLeaf (listing.elements.length-1) ret.isSome rows))
  rw [pos,neg,pure]

noncomputable def markedTowerLevelRawLeafMultiplier (c : Nat) (rows : List LevelSlotSignature) : Nat :=
  (Factorial c / markedTowerLevelLiteralCounterFactor rows)*
    markedTowerLevelLiteralWordLabelProduct (selectionSize listing.elements marks)
      (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome rows

/-- Actual raw tmp dictionary: coalesce every weighted emitted key from the
    cache-threaded DFS before the source's J! division. No target is enumerated. -/
noncomputable def markedTowerLevelCachedRawStratumTable
    (c : Nat) (cache : Cache) : FiniteWeightedTable MarkedTowerLevelLiteralParentKey × Cache :=
  let run := markedTowerLevelCachedDFS slotQuery assemblyQuery c (listing.elements.length-1)
    (selectionSize listing.elements marks) (selectionSize listing.elements children)
    (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome none [] [] cache
  (weightedTableCompact (run.1.flatMap (fun leaf => weightedTableScale
    ((markedTowerLevelRawLeafMultiplier (h := h) (marks := marks) (children := children) (ret := ret) listing c leaf.1 : Nat) : Int) leaf.2)),run.2)

include colors slotCorrect assemblyCorrect in
/-- Every stored raw tmp coefficient equals the genuine natural numerator;
    integer accumulation has no hidden cancellation or clipping. -/
theorem marked_tower_level_cached_raw_stratum_table_ENTIRE_lookup
    (wanted : MarkedTowerLevelLiteralParentKey) (c : Nat) (cache : Cache) (valid : models cache) :
    weightedTableLookup (markedTowerLevelCachedRawStratumTable (h := h) (marks := marks) (children := children) (ret := ret)
      listing slotQuery assemblyQuery c cache).1 wanted=
      ((markedTowerLevelPureRawStratumNumerator (h := h) (marks := marks) (children := children) (ret := ret) listing wanted c : Nat) : Int) ∧
    models (markedTowerLevelCachedRawStratumTable (h := h) (marks := marks) (children := children) (ret := ret)
      listing slotQuery assemblyQuery c cache).2 := by
  let measure := fun leaf : MarkedTowerLevelExecutedLeaf =>
    (markedTowerLevelRawLeafMultiplier (h := h) (marks := marks) (children := children) (ret := ret) listing c leaf.1 : Int)*
      weightedTableLookup leaf.2 wanted
  have respects : ∀ rows first second,
      (∀ observe,weightedTableObservation first observe=weightedTableObservation second observe) →
      measure (rows,first)=measure (rows,second) := by
    intro rows first second same
    change _*weightedTableObservation first _=_*weightedTableObservation second _
    rw [same]
  have run := marked_tower_level_cached_DFS_ENTIRE_signed_leaf_sum (h := h) (marks := marks) (children := children) (ret := ret)
    listing models slotQuery assemblyQuery slotCorrect assemblyCorrect measure respects c cache valid
  have native := marked_tower_level_cached_raw_stratum_ENTIRE_execution (h := h) (marks := marks) (children := children) (ret := ret)
    listing models slotQuery assemblyQuery slotCorrect assemblyCorrect wanted c cache valid
  refine ⟨?_,native.2⟩
  change weightedTableLookup (weightedTableCompact _) wanted=_
  rw [weighted_table_compact_lookup,marked_tower_source_table_ENTIRE_flatMap_lookup]
  simp only [weighted_table_scale_lookup]
  rw [show (fun leaf : MarkedTowerLevelExecutedLeaf =>
    (markedTowerLevelRawLeafMultiplier (h := h) (marks := marks) (children := children) (ret := ret) listing c leaf.1 : Int)*
      weightedTableLookup leaf.2 wanted)=measure from rfl,run]
  unfold markedTowerLevelPureRawStratumNumerator
  rw [←sum_map_nat_cast]
  apply congrArg List.sum
  apply List.map_congr_left
  intro rows visited
  have faithful := marked_tower_level_complete_prefix_leaf_ENTIRE_raw_integer_weight listing colors rows visited
    (fun key => if key=wanted then 1 else 0) (fun _ => by split <;> omega)
  change _=_ at faithful
  dsimp only [measure,markedTowerLevelRawLeafMultiplier,markedTowerLevelRawLeafContribution]
  rw [show (markedTowerLevelCompletePrefixLeaf (listing.elements.length-1) ret.isSome rows).1=rows from rfl]
  unfold weightedTableLookup
  rw [Int.natCast_mul,Int.natCast_mul,faithful,Int.mul_assoc]

end RawStoredTable
end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
open Classical
universe u w

section RawDictionaryUtilities
variable {K : Type u} [DecidableEq K]

theorem marked_tower_source_table_insert_ENTIRE_unique (added : K × Int) (table : FiniteWeightedTable K)
    (unique : (table.map Prod.fst).Nodup) : ((weightedTableInsert added table).map Prod.fst).Nodup := by
  induction table with
  | nil => simp [weightedTableInsert]
  | cons head tail ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    by_cases same : head.1=added.1
    · rw [weightedTableInsert,ite_eq_left same]
      exact List.nodup_cons.mpr ⟨fresh,rest⟩
    · rw [weightedTableInsert,ite_eq_right same]
      apply List.nodup_cons.mpr
      refine ⟨?_,ih rest⟩
      intro member
      obtain ⟨entry,inside,equal⟩ := List.mem_map.mp member
      have property := weighted_table_insert_key_property (fun key => key≠head.1) added tail
        (Ne.symm same) (fun e m eq => fresh (List.mem_map.mpr ⟨e,m,eq⟩))
      exact property entry inside equal

theorem marked_tower_source_table_coalesce_ENTIRE_unique (table : FiniteWeightedTable K) :
    ((weightedTableCoalesce table).map Prod.fst).Nodup := by
  induction table with
  | nil => exact List.nodup_nil
  | cons head tail ih => exact marked_tower_source_table_insert_ENTIRE_unique head _ ih

omit [DecidableEq K] in
theorem marked_tower_source_table_remove_zeros_ENTIRE_unique (table : FiniteWeightedTable K)
    (unique : (table.map Prod.fst).Nodup) : ((weightedTableRemoveZeros table).map Prod.fst).Nodup := by
  induction table with
  | nil => exact List.nodup_nil
  | cons head tail ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    rw [weightedTableRemoveZeros]
    split
    · exact ih rest
    · apply List.nodup_cons.mpr
      refine ⟨?_,ih rest⟩
      intro member
      obtain ⟨entry,inside,equal⟩ := List.mem_map.mp member
      have property := weighted_table_remove_zeros_key_property (fun key => key≠head.1) tail
        (fun e m eq => fresh (List.mem_map.mpr ⟨e,m,eq⟩))
      exact property entry inside equal

theorem marked_tower_source_table_compact_ENTIRE_unique (table : FiniteWeightedTable K) :
    ((weightedTableCompact table).map Prod.fst).Nodup :=
  marked_tower_source_table_remove_zeros_ENTIRE_unique _ (marked_tower_source_table_coalesce_ENTIRE_unique table)

omit [DecidableEq K] in
theorem marked_tower_source_table_remove_zeros_ENTIRE_nonzero (table : FiniteWeightedTable K) :
    ∀ entry ∈ weightedTableRemoveZeros table,entry.2≠0 := by
  induction table with
  | nil => intro entry member; cases member
  | cons head tail ih =>
    rw [weightedTableRemoveZeros]
    split
    · exact ih
    · intro entry member
      rcases List.mem_cons.mp member with rfl | inside
      · assumption
      · exact ih entry inside

theorem marked_tower_source_table_ENTIRE_absent_lookup (table : FiniteWeightedTable K) (wanted : K)
    (absent : wanted ∉ table.map Prod.fst) : weightedTableLookup table wanted=0 := by
  induction table with
  | nil => rfl
  | cons head tail ih =>
    have different : head.1≠wanted := by
      intro same
      exact absent (List.mem_map.mpr ⟨head,List.mem_cons_self,same⟩)
    have rest : wanted ∉ tail.map Prod.fst := fun member => absent (List.mem_cons_of_mem head.1 member)
    change head.2*(if head.1=wanted then 1 else 0)+weightedTableLookup tail wanted=0
    rw [ite_eq_right different,Int.mul_zero,Int.zero_add,ih rest]

theorem marked_tower_source_table_ENTIRE_entry_lookup (table : FiniteWeightedTable K)
    (unique : (table.map Prod.fst).Nodup) (entry : K × Int) (member : entry ∈ table) :
    weightedTableLookup table entry.1=entry.2 := by
  induction table with
  | nil => cases member
  | cons head tail ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp member with equal | inside
    · subst entry
      change head.2*(if head.1=head.1 then 1 else 0)+weightedTableLookup tail head.1=head.2
      rw [ite_eq_left rfl,Int.mul_one,marked_tower_source_table_ENTIRE_absent_lookup tail head.1 fresh,Int.add_zero]
    · have different : head.1≠entry.1 := by
        intro same
        exact fresh (List.mem_map.mpr ⟨entry,inside,same.symm⟩)
      change head.2*(if head.1=entry.1 then 1 else 0)+weightedTableLookup tail entry.1=entry.2
      rw [ite_eq_right different,Int.mul_zero,Int.zero_add,ih rest inside]

theorem marked_tower_source_table_ENTIRE_map_weights_lookup (table : FiniteWeightedTable K)
    (unique : (table.map Prod.fst).Nodup) (transform : Int → Int) (zero : transform 0=0) (wanted : K) :
    weightedTableLookup (table.map (fun entry => (entry.1,transform entry.2))) wanted=
      transform (weightedTableLookup table wanted) := by
  induction table with
  | nil => exact zero.symm
  | cons head tail ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    have tailKeys : ((tail.map (fun entry => (entry.1,transform entry.2))).map Prod.fst)=tail.map Prod.fst := by
      simp only [List.map_map,Function.comp_def]
    by_cases same : head.1=wanted
    · have absent : wanted ∉ tail.map Prod.fst := same ▸ fresh
      have mappedAbsent := marked_tower_source_table_ENTIRE_absent_lookup
        (tail.map (fun entry => (entry.1,transform entry.2))) wanted (by rw [tailKeys]; exact absent)
      change transform head.2*(if head.1=wanted then 1 else 0)+
        weightedTableLookup (tail.map (fun entry => (entry.1,transform entry.2))) wanted=
        transform (head.2*(if head.1=wanted then 1 else 0)+weightedTableLookup tail wanted)
      rw [ite_eq_left same,Int.mul_one,Int.mul_one,mappedAbsent,
        marked_tower_source_table_ENTIRE_absent_lookup tail wanted absent,Int.add_zero,Int.add_zero]
    · change transform head.2*(if head.1=wanted then 1 else 0)+
        weightedTableLookup (tail.map (fun entry => (entry.1,transform entry.2))) wanted=
        transform (head.2*(if head.1=wanted then 1 else 0)+weightedTableLookup tail wanted)
      rw [ite_eq_right same,Int.mul_zero,Int.mul_zero,Int.zero_add,Int.zero_add,ih rest]

end RawDictionaryUtilities

/-- The source's quotient/filter stage acts on already coalesced tmp keys. -/
def markedTowerRawQuotientTable {K : Type u} (divisor : Nat) (table : FiniteWeightedTable K) : FiniteWeightedTable K :=
  weightedTableRemoveZeros (table.map (fun entry => (entry.1,((entry.2.toNat/divisor : Nat) : Int))))

theorem marked_tower_raw_quotient_table_ENTIRE_lookup {K : Type u} [DecidableEq K]
    (divisor : Nat) (table : FiniteWeightedTable K) (unique : (table.map Prod.fst).Nodup) (wanted : K) :
    weightedTableLookup (markedTowerRawQuotientTable divisor table) wanted=
      (((weightedTableLookup table wanted).toNat/divisor : Nat) : Int) := by
  rw [markedTowerRawQuotientTable,weightedTableLookup,weighted_table_remove_zeros_observation]
  exact marked_tower_source_table_ENTIRE_map_weights_lookup table unique
    (fun weight => ((weight.toNat/divisor : Nat) : Int)) (by simp) wanted

section RawStoredOutput
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    {Cache : Type w} (models : Cache → Prop)
    (slotQuery : LevelSlotSignature → Cache → FiniteWeightedTable MarkedTowerLevelMappedSlotKey × Cache)
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → Cache →
      FiniteWeightedTable (Nat × Nat × Bool) × Cache)
    (slotCorrect : ∀ signature,0<signature.size → signature.size-1<listing.elements.length-1 →
      ∀ cache,models cache →
        (∀ observe,weightedTableObservation (slotQuery signature cache).1 observe=
          weightedTableObservation (markedTowerLevelMappedSlot signature) observe) ∧
        ((slotQuery signature cache).1=[] ↔ markedTowerLevelMappedSlot signature=[]) ∧
        models (slotQuery signature cache).2)
    (assemblyCorrect : ∀ rows size present cache,models cache →
      (∀ observe,weightedTableObservation (assemblyQuery rows size present cache).1 observe=
        weightedTableObservation (markedTowerLevelLiteralAssemblyTable
          (markedTowerLevelLiteralWordArray rows.length rows) size present) observe) ∧
      models (assemblyQuery rows size present cache).2)

noncomputable def markedTowerLevelCachedRawStratumOutput
    (c : Nat) (cache : Cache) : FiniteWeightedTable MarkedTowerLevelLiteralParentKey × Cache :=
  let run := markedTowerLevelCachedRawStratumTable (h := h) (marks := marks) (children := children) (ret := ret)
    listing slotQuery assemblyQuery c cache
  (markedTowerRawQuotientTable (Factorial c) run.1,run.2)

include colors slotCorrect assemblyCorrect in
theorem marked_tower_level_cached_raw_stratum_output_ENTIRE_lookup
    (wanted : MarkedTowerLevelLiteralParentKey) (c : Nat) (cache : Cache) (valid : models cache) :
    weightedTableLookup (markedTowerLevelCachedRawStratumOutput (h := h) (marks := marks) (children := children) (ret := ret)
      listing slotQuery assemblyQuery c cache).1 wanted=
      ((markedTowerLevelPureRawStratumNumerator (h := h) (marks := marks) (children := children) (ret := ret) listing wanted c/Factorial c : Nat) : Int) ∧
    models (markedTowerLevelCachedRawStratumOutput (h := h) (marks := marks) (children := children) (ret := ret)
      listing slotQuery assemblyQuery c cache).2 := by
  have tmp := marked_tower_level_cached_raw_stratum_table_ENTIRE_lookup listing colors models slotQuery assemblyQuery
    slotCorrect assemblyCorrect wanted c cache valid
  refine ⟨?_,tmp.2⟩
  change weightedTableLookup (markedTowerRawQuotientTable _ _) wanted=_
  rw [marked_tower_raw_quotient_table_ENTIRE_lookup]
  · rw [tmp.1,Int.toNat_natCast]
  · exact marked_tower_source_table_compact_ENTIRE_unique _

/-- Stored output dictionary from ALL strata in the actual cache order. -/
noncomputable def markedTowerLevelCachedRawCompleteTable
    (cache : Cache) : FiniteWeightedTable MarkedTowerLevelLiteralParentKey × Cache :=
  let run := markedTowerLevelStateFlatMap (fun c : Fin (listing.elements.length-1+1) => fun current =>
    markedTowerLevelCachedRawStratumOutput (h := h) (marks := marks) (children := children) (ret := ret)
      listing slotQuery assemblyQuery c.val current) (finListing (listing.elements.length-1+1)).elements cache
  (weightedTableCompact run.1,run.2)

include colors slotCorrect assemblyCorrect in
/-- The coalesced, divided, filtered stored output has the ENTIRE original
    graph dictionary at every unbounded raw key, preserving the actual cache. -/
theorem marked_tower_level_cached_raw_complete_table_ENTIRE_original_dictionary
    (wanted : MarkedTowerLevelLiteralParentKey) (cache : Cache) (valid : models cache) :
    weightedTableLookup (markedTowerLevelCachedRawCompleteTable (h := h) (marks := marks) (children := children) (ret := ret)
      listing slotQuery assemblyQuery cache).1 wanted=
      weightedTableLookup (markedTowerLevelReducedDictionary (listing.elements.length-1)
        (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome) wanted ∧
    models (markedTowerLevelCachedRawCompleteTable (h := h) (marks := marks) (children := children) (ret := ret)
      listing slotQuery assemblyQuery cache).2 := by
  let visit := fun c : Fin (listing.elements.length-1+1) => fun current =>
    markedTowerLevelCachedRawStratumOutput (h := h) (marks := marks) (children := children) (ret := ret)
      listing slotQuery assemblyQuery c.val current
  let emit := fun c : Fin (listing.elements.length-1+1) =>
    [((markedTowerLevelPureRawStratumNumerator (h := h) (marks := marks) (children := children) (ret := ret)
      listing wanted c.val/Factorial c.val : Nat) : Int)]
  let measure := fun entry : MarkedTowerLevelLiteralParentKey × Int => entry.2*(if entry.1=wanted then 1 else 0)
  have correct : ∀ c ∈ (finListing (listing.elements.length-1+1)).elements,∀ current,models current →
      ((visit c current).1.map measure).sum=(emit c).sum ∧ models (visit c current).2 := by
    intro c _ current valid
    exact marked_tower_level_cached_raw_stratum_output_ENTIRE_lookup listing colors models slotQuery assemblyQuery
      slotCorrect assemblyCorrect wanted c.val current valid
  have sums : ∀ (xs : List (Fin (listing.elements.length-1+1))) (current : Cache),models current →
      (((markedTowerLevelStateFlatMap visit xs current).1.map measure).sum=
        (xs.map (fun c => (emit c).sum)).sum) ∧ models (markedTowerLevelStateFlatMap visit xs current).2 := by
    intro xs
    induction xs with
    | nil => intro current valid; exact ⟨rfl,valid⟩
    | cons c rest ih =>
      intro current valid
      have first := correct c ((finListing _).complete c) current valid
      have later := ih _ first.2
      refine ⟨?_,later.2⟩
      change (((visit c current).1++_).map measure).sum=_
      rw [List.map_append,List.sum_append,first.1,later.1]
      rfl
  have run := sums (finListing _).elements cache valid
  have lookup := marked_tower_level_cached_raw_complete_ENTIRE_original_dictionary listing colors models slotQuery assemblyQuery
    slotCorrect assemblyCorrect wanted cache valid
  have pure := marked_tower_level_cached_raw_complete_ENTIRE_execution (h := h) (marks := marks) (children := children) (ret := ret)
    listing models slotQuery assemblyQuery slotCorrect assemblyCorrect wanted cache valid
  refine ⟨?_,run.2⟩
  change weightedTableLookup (weightedTableCompact _) wanted=_
  rw [weighted_table_compact_lookup]
  change ((markedTowerLevelStateFlatMap visit _ cache).1.map measure).sum=_
  rw [run.1]
  change (_ : Int)=_
  have cast := sum_map_nat_cast (finListing (listing.elements.length-1+1)).elements
    (fun c => markedTowerLevelPureRawStratumNumerator (h := h) (marks := marks) (children := children) (ret := ret)
      listing wanted c.val/Factorial c.val)
  exact cast.trans ((congrArg (fun n : Nat => (n : Int)) pure.1).symm.trans lookup.1)

include colors slotCorrect assemblyCorrect in
/-- The actual tmp dictionary has nonnegative coefficients and the source's
    asserted remainder is zero at EVERY raw key, not just supported queries. -/
theorem marked_tower_level_cached_raw_stratum_table_ENTIRE_exact_divmod
    (wanted : MarkedTowerLevelLiteralParentKey) (c : Nat) (cache : Cache) (valid : models cache) :
    let value := weightedTableLookup (markedTowerLevelCachedRawStratumTable
      (h := h) (marks := marks) (children := children) (ret := ret) listing slotQuery assemblyQuery c cache).1 wanted
    0≤value ∧ value.toNat % Factorial c=0 := by
  have stored := marked_tower_level_cached_raw_stratum_table_ENTIRE_lookup listing colors models slotQuery assemblyQuery
    slotCorrect assemblyCorrect wanted c cache valid
  have divides := marked_tower_level_cached_raw_stratum_ENTIRE_exact_division listing colors models slotQuery assemblyQuery
    slotCorrect assemblyCorrect wanted c cache valid
  have executed := marked_tower_level_cached_raw_stratum_ENTIRE_execution (h := h) (marks := marks) (children := children) (ret := ret)
    listing models slotQuery assemblyQuery slotCorrect assemblyCorrect wanted c cache valid
  dsimp only
  rw [stored.1,Int.toNat_natCast]
  exact ⟨Int.natCast_nonneg _,executed.1 ▸ divides.1⟩

/-- The stored raw source output is a genuine dictionary, with no repeated
    keys. This is structural and does not assume smaller-call semantics. -/
theorem marked_tower_level_cached_raw_complete_table_ENTIRE_unique (cache : Cache) :
    (((markedTowerLevelCachedRawCompleteTable (h := h) (marks := marks) (children := children) (ret := ret)
      listing slotQuery assemblyQuery cache).1).map Prod.fst).Nodup :=
  marked_tower_source_table_compact_ENTIRE_unique _

include colors slotCorrect assemblyCorrect in
/-- Every actual stored output entry is strictly positive. Natural conversion,
    quotient and zero filtering lose no genuine original graph coefficient. -/
theorem marked_tower_level_cached_raw_complete_table_ENTIRE_positive (cache : Cache) (valid : models cache) :
    ∀ entry ∈ (markedTowerLevelCachedRawCompleteTable (h := h) (marks := marks) (children := children) (ret := ret)
      listing slotQuery assemblyQuery cache).1,0<entry.2 := by
  intro entry member
  have unique := marked_tower_level_cached_raw_complete_table_ENTIRE_unique (h := h) (marks := marks) (children := children) (ret := ret)
    listing slotQuery assemblyQuery cache
  have lookup := marked_tower_source_table_ENTIRE_entry_lookup _ unique entry member
  have counted := (marked_tower_level_cached_raw_complete_table_ENTIRE_original_dictionary listing colors models slotQuery assemblyQuery
    slotCorrect assemblyCorrect entry.1 cache valid).1
  rw [marked_tower_level_reduced_dictionary_ENTIRE_original_graph_lookup listing colors] at counted
  have nonzero : entry.2≠0 := marked_tower_source_table_remove_zeros_ENTIRE_nonzero _ entry member
  have nonnegative : 0≤entry.2 := by rw [←lookup,counted]; exact Int.natCast_nonneg _
  omega

include colors slotCorrect assemblyCorrect in
/-- The stored source dictionary is supported EXACTLY on original graphs.
    This covers every signed/unbounded raw key, including malformed child words. -/
theorem marked_tower_level_cached_raw_complete_table_ENTIRE_original_support
    (wanted : MarkedTowerLevelLiteralParentKey) (cache : Cache) (valid : models cache) :
    (0<weightedTableLookup (markedTowerLevelCachedRawCompleteTable
      (h := h) (marks := marks) (children := children) (ret := ret) listing slotQuery assemblyQuery cache).1 wanted) ↔
    ∃ graph : LevelMarkedFlatGraph V h (fun v => marks v ∨ children v) ret,
      markedTowerLevelActualReducedDictionaryKey (marks := marks) listing graph=wanted := by
  rw [(marked_tower_level_cached_raw_complete_table_ENTIRE_original_dictionary listing colors models slotQuery assemblyQuery
    slotCorrect assemblyCorrect wanted cache valid).1]
  constructor
  · intro positive
    exact marked_tower_level_reduced_dictionary_ENTIRE_nonzero_support listing colors wanted (Int.ne_of_gt positive)
  · rintro ⟨graph,same⟩
    rw [marked_tower_level_reduced_dictionary_ENTIRE_original_graph_lookup listing colors]
    let fiber := subtypeListing (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) ret)
      (fun candidate => markedTowerLevelActualReducedDictionaryKey (marks := marks) listing candidate=wanted)
    have nonzero : finiteCardinality ⟨fiber⟩≠0 := by
      rw [cardinality_from_listing ⟨fiber⟩ fiber]
      intro zero
      have member := fiber.complete ⟨graph,same⟩
      rw [List.length_eq_zero_iff.mp zero] at member
      cases member
    change (0:Int)<(finiteCardinality ⟨fiber⟩ : Int)
    omega

include colors slotCorrect assemblyCorrect in
/-- In particular, absent original fibers have zero actual stored output,
    rather than being suppressed by a finite probe or grammar hypothesis. -/
theorem marked_tower_level_cached_raw_complete_table_ENTIRE_outside
    (wanted : MarkedTowerLevelLiteralParentKey)
    (absent : ∀ graph : LevelMarkedFlatGraph V h (fun v => marks v ∨ children v) ret,
      markedTowerLevelActualReducedDictionaryKey (marks := marks) listing graph≠wanted)
    (cache : Cache) (valid : models cache) :
    weightedTableLookup (markedTowerLevelCachedRawCompleteTable
      (h := h) (marks := marks) (children := children) (ret := ret) listing slotQuery assemblyQuery cache).1 wanted=0 := by
  rw [(marked_tower_level_cached_raw_complete_table_ENTIRE_original_dictionary listing colors models slotQuery assemblyQuery
    slotCorrect assemblyCorrect wanted cache valid).1,
    marked_tower_level_reduced_dictionary_ENTIRE_original_graph_lookup listing colors]
  have empty := cardinality_empty
    ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) ret)
      (fun graph => markedTowerLevelActualReducedDictionaryKey (marks := marks) listing graph=wanted)⟩
    (fun graph => absent graph.val graph.property)
  rw [empty]
  rfl

end RawStoredOutput
end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
open Classical
universe u w

/-- Literal numeric tmp/quotient loop. All budgets are the source arguments;
    no physical graph population is called by this execution. -/
noncomputable def markedTowerLevelNumericRawStratum {Cache : Type w}
    (slotQuery : LevelSlotSignature → Cache → FiniteWeightedTable MarkedTowerLevelMappedSlotKey × Cache)
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → Cache → FiniteWeightedTable (Nat × Nat × Bool) × Cache)
    (size mu chi : Nat) (present : Bool) (c : Nat) (cache : Cache) :
    FiniteWeightedTable MarkedTowerLevelLiteralParentKey × Cache :=
  let run := markedTowerLevelCachedDFS slotQuery assemblyQuery c size mu chi
    (size-mu-chi-bitValue present) present none [] [] cache
  let tmp := weightedTableCompact (run.1.flatMap (fun leaf => weightedTableScale
    (((Factorial c / markedTowerLevelLiteralCounterFactor leaf.1)*
      markedTowerLevelLiteralWordLabelProduct mu chi (size-mu-chi-bitValue present) present leaf.1 : Nat) : Int) leaf.2))
  (markedTowerRawQuotientTable (Factorial c) tmp,run.2)

/-- Actual numeric miss body, including invalid and empty budgets and ALL cone
    strata. The only recursive work occurs through the explicit callbacks. -/
noncomputable def markedTowerLevelNumericRawMiss {Cache : Type w}
    (slotQuery : LevelSlotSignature → Cache → FiniteWeightedTable MarkedTowerLevelMappedSlotKey × Cache)
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → Cache → FiniteWeightedTable (Nat × Nat × Bool) × Cache)
    (size mu chi : Nat) (present : Bool) (cache : Cache) :
    FiniteWeightedTable MarkedTowerLevelLiteralParentKey × Cache :=
  if mu+chi+bitValue present≤size then
    let run := markedTowerLevelStateFlatMap (fun c : Fin (size+1) =>
      markedTowerLevelNumericRawStratum slotQuery assemblyQuery size mu chi present c.val)
      (finListing (size+1)).elements cache
    (weightedTableCompact run.1,run.2)
  else ([],cache)

/-- The literal numeric loop is the protected actual physical output loop.
    Filler and numeric guards are derived from the independent color stocks. -/
theorem marked_tower_level_numeric_raw_miss_ENTIRE_physical_loop
    {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    {Cache : Type w}
    (slotQuery : LevelSlotSignature → Cache → FiniteWeightedTable MarkedTowerLevelMappedSlotKey × Cache)
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → Cache → FiniteWeightedTable (Nat × Nat × Bool) × Cache)
    (cache : Cache) :
    markedTowerLevelNumericRawMiss slotQuery assemblyQuery (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome cache=
    markedTowerLevelCachedRawCompleteTable (h := h) (marks := marks) (children := children) (ret := ret)
      listing slotQuery assemblyQuery cache := by
  have guard := level_marked_input_numeric_guard listing colors
  have filler := level_marked_input_filler_budget listing colors
  unfold markedTowerLevelNumericRawMiss
  rw [ite_eq_left guard]
  simp only [markedTowerLevelCachedRawCompleteTable,markedTowerLevelCachedRawStratumOutput,
    markedTowerLevelCachedRawStratumTable,markedTowerLevelRawLeafMultiplier,filler]
  rfl

section NumericContract
variable {Cache : Type w} (models : Cache → Prop)
    (slotQuery : LevelSlotSignature → Cache → FiniteWeightedTable MarkedTowerLevelMappedSlotKey × Cache)
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → Cache → FiniteWeightedTable (Nat × Nat × Bool) × Cache)
    (size mu chi : Nat) (present : Bool)
    (slotCorrect : ∀ signature,0<signature.size → signature.size-1<size → ∀ cache,models cache →
      (∀ observe,weightedTableObservation (slotQuery signature cache).1 observe=
        weightedTableObservation (markedTowerLevelMappedSlot signature) observe) ∧
      ((slotQuery signature cache).1=[] ↔ markedTowerLevelMappedSlot signature=[]) ∧ models (slotQuery signature cache).2)
    (assemblyCorrect : ∀ rows remaining flag cache,models cache →
      (∀ observe,weightedTableObservation (assemblyQuery rows remaining flag cache).1 observe=
        weightedTableObservation (markedTowerLevelLiteralAssemblyTable
          (markedTowerLevelLiteralWordArray rows.length rows) remaining flag) observe) ∧
      models (assemblyQuery rows remaining flag cache).2)

include slotCorrect assemblyCorrect in
/-- ALL numeric inputs, with no graph inhabitant or alphabet premise: the
    literal miss produces a positive, unique dictionary at every raw key. -/
theorem marked_tower_level_numeric_raw_miss_ENTIRE_dictionary
    (cache : Cache) (valid : models cache) :
    (∀ entry ∈ (markedTowerLevelNumericRawMiss slotQuery assemblyQuery size mu chi present cache).1,0<entry.2) ∧
    (∀ key,weightedTableLookup (markedTowerLevelNumericRawMiss slotQuery assemblyQuery size mu chi present cache).1 key=
      weightedTableLookup (markedTowerLevelReducedDictionary size mu chi present) key) ∧
    (((markedTowerLevelNumericRawMiss slotQuery assemblyQuery size mu chi present cache).1).map Prod.fst).Nodup ∧
    models (markedTowerLevelNumericRawMiss slotQuery assemblyQuery size mu chi present cache).2 := by
  by_cases guard : mu+chi+bitValue present≤size
  · let listing := levelNumericInputListing size mu chi present
    let colors := levelNumericInputColorSpec size mu chi present
    have n := level_numeric_input_parent_size size mu chi present guard
    have m := level_numeric_input_mark_count size mu chi present
    have c := level_numeric_input_child_count size mu chi present
    have r := level_numeric_input_return_flag size mu chi present
    have physical := marked_tower_level_numeric_raw_miss_ENTIRE_physical_loop listing colors slotQuery assemblyQuery cache
    dsimp only [listing] at physical
    rw [n,m,c,r] at physical
    rw [physical]
    have slots : ∀ signature,0<signature.size → signature.size-1<listing.elements.length-1 →
        ∀ cache,models cache →
        (∀ observe,weightedTableObservation (slotQuery signature cache).1 observe=
          weightedTableObservation (markedTowerLevelMappedSlot signature) observe) ∧
        ((slotQuery signature cache).1=[] ↔ markedTowerLevelMappedSlot signature=[]) ∧ models (slotQuery signature cache).2 := by
      simpa only [listing,n] using slotCorrect
    have correct := marked_tower_level_cached_raw_complete_table_ENTIRE_original_dictionary listing colors models
      slotQuery assemblyQuery slots assemblyCorrect
    refine ⟨marked_tower_level_cached_raw_complete_table_ENTIRE_positive listing colors models slotQuery assemblyQuery
      slots assemblyCorrect cache valid,?_,marked_tower_level_cached_raw_complete_table_ENTIRE_unique listing slotQuery assemblyQuery cache,
      (correct (0,false,[],0) cache valid).2⟩
    intro key
    simpa only [listing,n,m,c,r] using (correct key cache valid).1
  · have empty : markedTowerLevelReducedDictionary size mu chi present=[] := by
      unfold markedTowerLevelReducedDictionary
      rw [level_refined_native_reduced_return_sparse_invalid size mu chi present guard]
      rfl
    simp only [markedTowerLevelNumericRawMiss,ite_eq_right guard,empty]
    exact ⟨(by intro entry member; cases member),(by intros; trivial),List.nodup_nil,valid⟩

end NumericContract
end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
open Classical
universe u v w

/-- Finite representation of a dictionary namespace; a hit returns its literal
    stored value. No semantic oracle is part of lookup or insertion. -/
noncomputable def markedTowerSourceMemoFind {K : Type u} {A : Type v} (key : K) : List (K × A) → Option A
  | [] => none
  | first::rest => if first.1=key then some first.2 else markedTowerSourceMemoFind key rest

noncomputable def markedTowerSourceMemoStore {K : Type u} {A : Type v}
    (key : K) (value : A) (cache : List (K × A)) : List (K × A) :=
  (key,value)::cache.filter (fun entry => decide (entry.1≠key))

def MarkedTowerSourceMemoModels {K : Type u} {A : Type v}
    (correct : K → A → Prop) (cache : List (K × A)) : Prop :=
  (cache.map Prod.fst).Nodup ∧ ∀ entry∈cache,correct entry.1 entry.2

theorem marked_tower_source_memo_ENTIRE_empty {K : Type u} {A : Type v} (correct : K → A → Prop) :
    MarkedTowerSourceMemoModels correct [] := ⟨List.nodup_nil,by intro _ member; cases member⟩

theorem marked_tower_source_memo_ENTIRE_find {K : Type u} {A : Type v} (correct : K → A → Prop)
    (key : K) (cache : List (K × A)) (models : MarkedTowerSourceMemoModels correct cache)
    (value : A) (found : markedTowerSourceMemoFind key cache=some value) : correct key value := by
  induction cache with
  | nil => cases found
  | cons first rest ih =>
    rw [markedTowerSourceMemoFind] at found
    split at found
    · rename_i same
      have valueSame := Option.some.inj found
      rw [←same,←valueSame]
      exact models.2 first List.mem_cons_self
    · exact ih ⟨(List.nodup_cons.mp models.1).2,fun e member => models.2 e (List.mem_cons_of_mem _ member)⟩ found

theorem marked_tower_source_memo_ENTIRE_store {K : Type u} {A : Type v} (correct : K → A → Prop)
    (key : K) (value : A) (cache : List (K × A)) (models : MarkedTowerSourceMemoModels correct cache)
    (valid : correct key value) : MarkedTowerSourceMemoModels correct (markedTowerSourceMemoStore key value cache) := by
  constructor
  · apply List.nodup_cons.mpr
    constructor
    · intro member
      obtain ⟨entry,filtered,same⟩ := List.mem_map.mp member
      exact (of_decide_eq_true (List.mem_filter.mp filtered).2) same
    · exact models.1.sublist (List.filter_sublist.map Prod.fst)
  · intro entry member
    rcases List.mem_cons.mp member with same | old
    · subst entry; exact valid
    · exact models.2 entry (List.mem_filter.mp old).1

theorem marked_tower_source_memo_ENTIRE_stored_find {K : Type u} {A : Type v}
    (key : K) (value : A) (cache : List (K × A)) :
    markedTowerSourceMemoFind key (markedTowerSourceMemoStore key value cache)=some value := by
  simp [markedTowerSourceMemoStore,markedTowerSourceMemoFind]

abbrev MarkedTowerLevelRawCacheKey := Nat × Nat × Nat × Bool

def MarkedTowerLevelRawTableCorrect (key : MarkedTowerLevelRawCacheKey)
    (table : FiniteWeightedTable MarkedTowerLevelLiteralParentKey) : Prop :=
  (∀ entry∈table,0<entry.2) ∧
  (∀ wanted,weightedTableLookup table wanted=
    weightedTableLookup (markedTowerLevelReducedDictionary key.1 key.2.1 key.2.2.1 key.2.2.2) wanted) ∧
  (table.map Prod.fst).Nodup

def MarkedTowerLevelMappedTableCorrect (signature : LevelSlotSignature)
    (table : FiniteWeightedTable MarkedTowerLevelMappedSlotKey) : Prop :=
  (∀ observe,weightedTableObservation table observe=weightedTableObservation (markedTowerLevelMappedSlot signature) observe) ∧
  (table=[] ↔ markedTowerLevelMappedSlot signature=[])

/-- The lvl namespace and unbounded mapped-slot LRU are separate. Assembly
    state is retained in its own namespace rather than mixed with level keys. -/
structure MarkedTowerLevelRawCache (A : Type w) where
  levels : List (MarkedTowerLevelRawCacheKey × FiniteWeightedTable MarkedTowerLevelLiteralParentKey)
  mapped : List (LevelSlotSignature × FiniteWeightedTable MarkedTowerLevelMappedSlotKey)
  assembly : A

def MarkedTowerLevelRawCacheModels {A : Type w} (assemblyModels : A → Prop)
    (cache : MarkedTowerLevelRawCache A) : Prop :=
  MarkedTowerSourceMemoModels MarkedTowerLevelRawTableCorrect cache.levels ∧
  MarkedTowerSourceMemoModels MarkedTowerLevelMappedTableCorrect cache.mapped ∧
  assemblyModels cache.assembly

abbrev MarkedTowerLevelRawCachedQuery (A : Type w) :=
  Nat → Nat → Nat → Bool → MarkedTowerLevelRawCache A →
    FiniteWeightedTable MarkedTowerLevelLiteralParentKey × MarkedTowerLevelRawCache A

/-- Actual mapped-slot hit/miss. Only the miss queries a smaller raw level;
    own-bit accumulation precedes insertion in the mapped-slot namespace. -/
noncomputable def markedTowerLevelRawMappedCached {A : Type w}
    (childQuery : MarkedTowerLevelRawCachedQuery A) (signature : LevelSlotSignature)
    (cache : MarkedTowerLevelRawCache A) :
    FiniteWeightedTable MarkedTowerLevelMappedSlotKey × MarkedTowerLevelRawCache A :=
  match markedTowerSourceMemoFind signature cache.mapped with
  | some table => (table,cache)
  | none =>
    let run := markedTowerLevelRawMappedQuery childQuery signature cache
    (run.1,{run.2 with mapped := markedTowerSourceMemoStore signature run.1 run.2.mapped})

/-- Assembly calls can mutate only their actual assembly namespace. -/
def markedTowerLevelRawAssemblyQuery {A : Type w}
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → A → FiniteWeightedTable (Nat × Nat × Bool) × A)
    (rows : List LevelSlotSignature) (size : Nat) (present : Bool) (cache : MarkedTowerLevelRawCache A) :
    FiniteWeightedTable (Nat × Nat × Bool) × MarkedTowerLevelRawCache A :=
  let run := assemblyQuery rows size present cache.assembly
  (run.1,{cache with assembly := run.2})

/-- The cold recursion is bounded by physical size. Every miss runs the literal
    numeric prefix DFS and quotient loop with the cache returned by prior calls. -/
noncomputable def markedTowerLevelRawCachedFuel {A : Type w}
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → A → FiniteWeightedTable (Nat × Nat × Bool) × A) :
    Nat → MarkedTowerLevelRawCachedQuery A
  | 0,size,mu,chi,present,cache =>
    ((markedTowerSourceMemoFind (size,mu,chi,present) cache.levels).getD [],cache)
  | fuel+1,size,mu,chi,present,cache =>
    match markedTowerSourceMemoFind (size,mu,chi,present) cache.levels with
    | some table => (table,cache)
    | none =>
      let run := markedTowerLevelNumericRawMiss
        (markedTowerLevelRawMappedCached (markedTowerLevelRawCachedFuel assemblyQuery fuel))
        (markedTowerLevelRawAssemblyQuery assemblyQuery) size mu chi present cache
      (run.1,{run.2 with levels := markedTowerSourceMemoStore (size,mu,chi,present) run.1 run.2.levels})

noncomputable def markedTowerLevelRawCachedSource {A : Type w}
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → A → FiniteWeightedTable (Nat × Nat × Bool) × A)
    (size mu chi : Nat) (present : Bool) : MarkedTowerLevelRawCache A →
    FiniteWeightedTable MarkedTowerLevelLiteralParentKey × MarkedTowerLevelRawCache A :=
  markedTowerLevelRawCachedFuel assemblyQuery (size+1) size mu chi present

section RecursiveRawContract
variable {A : Type w} (assemblyModels : A → Prop)
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → A → FiniteWeightedTable (Nat × Nat × Bool) × A)
    (assemblyCorrect : ∀ rows size present cache,assemblyModels cache →
      (∀ observe,weightedTableObservation (assemblyQuery rows size present cache).1 observe=
        weightedTableObservation (markedTowerLevelLiteralAssemblyTable
          (markedTowerLevelLiteralWordArray rows.length rows) size present) observe) ∧
      assemblyModels (assemblyQuery rows size present cache).2)

theorem marked_tower_level_raw_mapped_cached_ENTIRE_dictionary
    (bound : Nat) (childQuery : MarkedTowerLevelRawCachedQuery A)
    (childCorrect : ∀ size,size<bound → ∀ mu chi present cache,MarkedTowerLevelRawCacheModels assemblyModels cache →
      MarkedTowerLevelRawTableCorrect (size,mu,chi,present) (childQuery size mu chi present cache).1 ∧
      MarkedTowerLevelRawCacheModels assemblyModels (childQuery size mu chi present cache).2)
    (signature : LevelSlotSignature) (smaller : signature.size-1<bound)
    (cache : MarkedTowerLevelRawCache A) (valid : MarkedTowerLevelRawCacheModels assemblyModels cache) :
    MarkedTowerLevelMappedTableCorrect signature (markedTowerLevelRawMappedCached childQuery signature cache).1 ∧
    MarkedTowerLevelRawCacheModels assemblyModels (markedTowerLevelRawMappedCached childQuery signature cache).2 := by
  cases found : markedTowerSourceMemoFind signature cache.mapped with
  | some table =>
    simp only [markedTowerLevelRawMappedCached,found]
    exact ⟨marked_tower_source_memo_ENTIRE_find _ _ _ valid.2.1 table found,valid⟩
  | none =>
    have smallerCorrect : ∀ size,size<bound → ∀ mu chi present cache,MarkedTowerLevelRawCacheModels assemblyModels cache →
        (∀ entry∈(childQuery size mu chi present cache).1,0<entry.2) ∧
        (∀ key,weightedTableLookup (childQuery size mu chi present cache).1 key=
          weightedTableLookup (markedTowerLevelReducedDictionary size mu chi present) key) ∧
        MarkedTowerLevelRawCacheModels assemblyModels (childQuery size mu chi present cache).2 := by
      intro size small mu chi present current models
      have result := childCorrect size small mu chi present current models
      exact ⟨result.1.1,result.1.2.1,result.2⟩
    have result := marked_tower_level_raw_mapped_query_ENTIRE_dictionary_contract bound
      (MarkedTowerLevelRawCacheModels assemblyModels) childQuery smallerCorrect signature smaller cache valid
    have correct : MarkedTowerLevelMappedTableCorrect signature (markedTowerLevelRawMappedQuery childQuery signature cache).1 :=
      ⟨result.1,result.2.1⟩
    simp only [markedTowerLevelRawMappedCached,found]
    exact ⟨correct,result.2.2.1,
      marked_tower_source_memo_ENTIRE_store _ signature _ _ result.2.2.2.1 correct,result.2.2.2.2⟩

include assemblyCorrect in
theorem marked_tower_level_raw_assembly_query_ENTIRE_dictionary
    (rows : List LevelSlotSignature) (size : Nat) (present : Bool)
    (cache : MarkedTowerLevelRawCache A) (valid : MarkedTowerLevelRawCacheModels assemblyModels cache) :
    (∀ observe,weightedTableObservation (markedTowerLevelRawAssemblyQuery assemblyQuery rows size present cache).1 observe=
      weightedTableObservation (markedTowerLevelLiteralAssemblyTable
        (markedTowerLevelLiteralWordArray rows.length rows) size present) observe) ∧
    MarkedTowerLevelRawCacheModels assemblyModels (markedTowerLevelRawAssemblyQuery assemblyQuery rows size present cache).2 := by
  have result := assemblyCorrect rows size present cache.assembly valid.2.2
  exact ⟨result.1,valid.1,valid.2.1,result.2⟩

include assemblyCorrect in
/-- ALL sizes and raw keys: smaller-child and mapped-slot contracts are proved
    recursively, rather than supplied. Only the separate assembly contract remains. -/
theorem marked_tower_level_raw_cached_fuel_ENTIRE_dictionary
    (fuel size mu chi : Nat) (present : Bool) (enough : size<fuel)
    (cache : MarkedTowerLevelRawCache A) (valid : MarkedTowerLevelRawCacheModels assemblyModels cache) :
    MarkedTowerLevelRawTableCorrect (size,mu,chi,present)
      (markedTowerLevelRawCachedFuel assemblyQuery fuel size mu chi present cache).1 ∧
    MarkedTowerLevelRawCacheModels assemblyModels
      (markedTowerLevelRawCachedFuel assemblyQuery fuel size mu chi present cache).2 := by
  induction fuel generalizing size mu chi present cache with
  | zero => omega
  | succ fuel ih =>
    cases found : markedTowerSourceMemoFind (size,mu,chi,present) cache.levels with
    | some table =>
      simp only [markedTowerLevelRawCachedFuel,found]
      exact ⟨marked_tower_source_memo_ENTIRE_find _ _ _ valid.1 table found,valid⟩
    | none =>
      have childrenCorrect : ∀ child,child<size → ∀ m c p current,MarkedTowerLevelRawCacheModels assemblyModels current →
          MarkedTowerLevelRawTableCorrect (child,m,c,p)
            (markedTowerLevelRawCachedFuel assemblyQuery fuel child m c p current).1 ∧
          MarkedTowerLevelRawCacheModels assemblyModels
            (markedTowerLevelRawCachedFuel assemblyQuery fuel child m c p current).2 := by
        intro child smaller m c p current models
        exact ih child m c p (by omega) current models
      have slots : ∀ signature,0<signature.size → signature.size-1<size → ∀ current,
          MarkedTowerLevelRawCacheModels assemblyModels current →
          (∀ observe,weightedTableObservation
            (markedTowerLevelRawMappedCached (markedTowerLevelRawCachedFuel assemblyQuery fuel) signature current).1 observe=
            weightedTableObservation (markedTowerLevelMappedSlot signature) observe) ∧
          ((markedTowerLevelRawMappedCached (markedTowerLevelRawCachedFuel assemblyQuery fuel) signature current).1=[] ↔
            markedTowerLevelMappedSlot signature=[]) ∧
          MarkedTowerLevelRawCacheModels assemblyModels
            (markedTowerLevelRawMappedCached (markedTowerLevelRawCachedFuel assemblyQuery fuel) signature current).2 := by
        intro signature _ smaller current models
        have result := marked_tower_level_raw_mapped_cached_ENTIRE_dictionary assemblyModels size _ childrenCorrect
          signature smaller current models
        exact ⟨result.1.1,result.1.2,result.2⟩
      have assemblies := marked_tower_level_raw_assembly_query_ENTIRE_dictionary assemblyModels assemblyQuery assemblyCorrect
      have fresh := marked_tower_level_numeric_raw_miss_ENTIRE_dictionary (MarkedTowerLevelRawCacheModels assemblyModels)
        (markedTowerLevelRawMappedCached (markedTowerLevelRawCachedFuel assemblyQuery fuel))
        (markedTowerLevelRawAssemblyQuery assemblyQuery) size mu chi present slots assemblies cache valid
      have correct : MarkedTowerLevelRawTableCorrect (size,mu,chi,present)
          (markedTowerLevelNumericRawMiss
            (markedTowerLevelRawMappedCached (markedTowerLevelRawCachedFuel assemblyQuery fuel))
            (markedTowerLevelRawAssemblyQuery assemblyQuery) size mu chi present cache).1 :=
        ⟨fresh.1,fresh.2.1,fresh.2.2.1⟩
      simp only [markedTowerLevelRawCachedFuel,found]
      exact ⟨correct,marked_tower_source_memo_ENTIRE_store _ (size,mu,chi,present) _ _ fresh.2.2.2.1 correct,
        fresh.2.2.2.2⟩

include assemblyCorrect in
theorem marked_tower_level_raw_cached_source_ENTIRE_dictionary
    (size mu chi : Nat) (present : Bool) (cache : MarkedTowerLevelRawCache A)
    (valid : MarkedTowerLevelRawCacheModels assemblyModels cache) :
    MarkedTowerLevelRawTableCorrect (size,mu,chi,present)
      (markedTowerLevelRawCachedSource assemblyQuery size mu chi present cache).1 ∧
    MarkedTowerLevelRawCacheModels assemblyModels
      (markedTowerLevelRawCachedSource assemblyQuery size mu chi present cache).2 :=
  marked_tower_level_raw_cached_fuel_ENTIRE_dictionary assemblyModels assemblyQuery assemblyCorrect
    (size+1) size mu chi present (by omega) cache valid

end RecursiveRawContract
end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
open Classical
universe u w

/-- Literal hits bypass all recursive and assembly work, for every fuel. -/
theorem marked_tower_level_raw_cached_fuel_ENTIRE_hit {A : Type w}
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → A → FiniteWeightedTable (Nat × Nat × Bool) × A)
    (fuel size mu chi : Nat) (present : Bool) (cache : MarkedTowerLevelRawCache A)
    (table : FiniteWeightedTable MarkedTowerLevelLiteralParentKey)
    (found : markedTowerSourceMemoFind (size,mu,chi,present) cache.levels=some table) :
    markedTowerLevelRawCachedFuel assemblyQuery fuel size mu chi present cache=(table,cache) := by
  cases fuel <;> simp only [markedTowerLevelRawCachedFuel,found,Option.getD_some]

/-- The actual miss performs all ordered child/assembly calls and ALL J!
    quotients before inserting this parent key in the level namespace. -/
theorem marked_tower_level_raw_cached_source_ENTIRE_miss {A : Type w}
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → A → FiniteWeightedTable (Nat × Nat × Bool) × A)
    (size mu chi : Nat) (present : Bool) (cache : MarkedTowerLevelRawCache A)
    (absent : markedTowerSourceMemoFind (size,mu,chi,present) cache.levels=none) :
    markedTowerLevelRawCachedSource assemblyQuery size mu chi present cache=
      let run := markedTowerLevelNumericRawMiss
        (markedTowerLevelRawMappedCached (markedTowerLevelRawCachedFuel assemblyQuery size))
        (markedTowerLevelRawAssemblyQuery assemblyQuery) size mu chi present cache
      (run.1,{run.2 with levels := markedTowerSourceMemoStore (size,mu,chi,present) run.1 run.2.levels}) := by
  simp only [markedTowerLevelRawCachedSource,markedTowerLevelRawCachedFuel,absent]

/-- Parent insertion also holds for zero or invalid populations and does not
    require a semantic premise on either cache namespace. -/
theorem marked_tower_level_raw_cached_source_ENTIRE_parent_present {A : Type w}
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → A → FiniteWeightedTable (Nat × Nat × Bool) × A)
    (size mu chi : Nat) (present : Bool) (cache : MarkedTowerLevelRawCache A) :
    markedTowerSourceMemoFind (size,mu,chi,present)
      (markedTowerLevelRawCachedSource assemblyQuery size mu chi present cache).2.levels=
      some (markedTowerLevelRawCachedSource assemblyQuery size mu chi present cache).1 := by
  cases found : markedTowerSourceMemoFind (size,mu,chi,present) cache.levels with
  | some table =>
    rw [show markedTowerLevelRawCachedSource assemblyQuery size mu chi present cache=(table,cache) from
      marked_tower_level_raw_cached_fuel_ENTIRE_hit assemblyQuery (size+1) size mu chi present cache table found]
    exact found
  | none =>
    rw [marked_tower_level_raw_cached_source_ENTIRE_miss assemblyQuery size mu chi present cache found]
    exact marked_tower_source_memo_ENTIRE_stored_find _ _ _

/-- Repeating a completed query is an unchanged literal hit. -/
theorem marked_tower_level_raw_cached_source_ENTIRE_repeat {A : Type w}
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → A → FiniteWeightedTable (Nat × Nat × Bool) × A)
    (size mu chi : Nat) (present : Bool) (cache : MarkedTowerLevelRawCache A) :
    let first := markedTowerLevelRawCachedSource assemblyQuery size mu chi present cache
    markedTowerLevelRawCachedSource assemblyQuery size mu chi present first.2=(first.1,first.2) :=
  marked_tower_level_raw_cached_fuel_ENTIRE_hit assemblyQuery (size+1) size mu chi present _ _
    (marked_tower_level_raw_cached_source_ENTIRE_parent_present assemblyQuery size mu chi present cache)

/-- Invalid budget misses store the empty result without running a child,
    mapped-slot query or assembly call. -/
theorem marked_tower_level_raw_cached_source_ENTIRE_invalid_miss {A : Type w}
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → A → FiniteWeightedTable (Nat × Nat × Bool) × A)
    (size mu chi : Nat) (present : Bool) (cache : MarkedTowerLevelRawCache A)
    (absent : markedTowerSourceMemoFind (size,mu,chi,present) cache.levels=none)
    (invalid : ¬mu+chi+bitValue present≤size) :
    markedTowerLevelRawCachedSource assemblyQuery size mu chi present cache=
      ([],{cache with levels := markedTowerSourceMemoStore (size,mu,chi,present) [] cache.levels}) := by
  rw [marked_tower_level_raw_cached_source_ENTIRE_miss assemblyQuery size mu chi present cache absent]
  simp only [markedTowerLevelNumericRawMiss,ite_eq_right invalid]

/-- Completed mapped-slot queries are present in their separate unbounded LRU. -/
theorem marked_tower_level_raw_mapped_cached_ENTIRE_parent_present {A : Type w}
    (childQuery : MarkedTowerLevelRawCachedQuery A) (signature : LevelSlotSignature)
    (cache : MarkedTowerLevelRawCache A) :
    markedTowerSourceMemoFind signature (markedTowerLevelRawMappedCached childQuery signature cache).2.mapped=
      some (markedTowerLevelRawMappedCached childQuery signature cache).1 := by
  cases found : markedTowerSourceMemoFind signature cache.mapped with
  | some table => simp only [markedTowerLevelRawMappedCached,found]
  | none =>
    simp only [markedTowerLevelRawMappedCached,found]
    exact marked_tower_source_memo_ENTIRE_stored_find _ _ _

/-- An unbounded mapped-slot LRU hit performs no repeated child query. -/
theorem marked_tower_level_raw_mapped_cached_ENTIRE_repeat {A : Type w}
    (childQuery : MarkedTowerLevelRawCachedQuery A) (signature : LevelSlotSignature)
    (cache : MarkedTowerLevelRawCache A) :
    let first := markedTowerLevelRawMappedCached childQuery signature cache
    markedTowerLevelRawMappedCached childQuery signature first.2=(first.1,first.2) := by
  have hit : ∀ (current : MarkedTowerLevelRawCache A) (table : FiniteWeightedTable MarkedTowerLevelMappedSlotKey),
      markedTowerSourceMemoFind signature current.mapped=some table →
      markedTowerLevelRawMappedCached childQuery signature current=(table,current) := by
    intro current table found
    rw [markedTowerLevelRawMappedCached,found]
  exact hit _ _ (marked_tower_level_raw_mapped_cached_ENTIRE_parent_present childQuery signature cache)

section ColdRawContract
variable {A : Type w} (assemblyModels : A → Prop)
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → A → FiniteWeightedTable (Nat × Nat × Bool) × A)
    (assemblyCorrect : ∀ rows size present cache,assemblyModels cache →
      (∀ observe,weightedTableObservation (assemblyQuery rows size present cache).1 observe=
        weightedTableObservation (markedTowerLevelLiteralAssemblyTable
          (markedTowerLevelLiteralWordArray rows.length rows) size present) observe) ∧
      assemblyModels (assemblyQuery rows size present cache).2)

include assemblyCorrect in
/-- END-TO-END cold _ff_levelG plus _ff_mapped_slot execution for ALL numeric
    budgets, not a supplied smaller-child oracle. Empty namespaces are genuine
    initial state; all later hits are established by the recursive proof. -/
theorem marked_tower_level_raw_cached_source_ENTIRE_cold_dictionary
    (size mu chi : Nat) (present : Bool) (initialAssembly : A) (initial : assemblyModels initialAssembly) :
    let run := markedTowerLevelRawCachedSource assemblyQuery size mu chi present ⟨[],[],initialAssembly⟩
    MarkedTowerLevelRawTableCorrect (size,mu,chi,present) run.1 ∧
    MarkedTowerLevelRawCacheModels assemblyModels run.2 ∧
    markedTowerSourceMemoFind (size,mu,chi,present) run.2.levels=some run.1 := by
  have valid : MarkedTowerLevelRawCacheModels assemblyModels ⟨[],[],initialAssembly⟩ :=
    ⟨marked_tower_source_memo_ENTIRE_empty _,marked_tower_source_memo_ENTIRE_empty _,initial⟩
  have run := marked_tower_level_raw_cached_source_ENTIRE_dictionary assemblyModels assemblyQuery assemblyCorrect
    size mu chi present ⟨[],[],initialAssembly⟩ valid
  exact ⟨run.1,run.2,marked_tower_level_raw_cached_source_ENTIRE_parent_present assemblyQuery size mu chi present _⟩

include assemblyCorrect in
/-- The production reduced getter at every numeric FULL key is now a cold
    recursive cache execution, including invalid budgets and zero coefficients. -/
theorem marked_tower_level_raw_cached_source_ENTIRE_cold_numeric_getter
    (size mu chi : Nat) (present : Bool) (wanted : LevelFiniteRefinedKey size chi)
    (initialAssembly : A) (initial : assemblyModels initialAssembly) :
    weightedTableLookup (markedTowerLevelRawCachedSource assemblyQuery size mu chi present ⟨[],[],initialAssembly⟩).1
      (markedTowerLevelReducedDictionaryKey wanted)=
      (levelRefinedNativeReducedReturnCoefficient size mu chi present wanted : Int) := by
  have result := marked_tower_level_raw_cached_source_ENTIRE_cold_dictionary assemblyModels assemblyQuery assemblyCorrect
    size mu chi present initialAssembly initial
  exact (result.1.2.1 _).trans (marked_tower_level_reduced_dictionary_ENTIRE_numeric_getter size mu chi present wanted)

include assemblyCorrect in
/-- Original physical graph fibers, with every pin and complete return column,
    equal the actual cold recursive cache output at EACH unbounded raw key. -/
theorem marked_tower_level_raw_cached_source_ENTIRE_cold_original_graph
    {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (wanted : MarkedTowerLevelLiteralParentKey) (initialAssembly : A) (initial : assemblyModels initialAssembly) :
    weightedTableLookup (markedTowerLevelRawCachedSource assemblyQuery (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome ⟨[],[],initialAssembly⟩).1 wanted=
      (finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) ret)
        (fun graph => markedTowerLevelActualReducedDictionaryKey (marks := marks) listing graph=wanted)⟩ : Int) := by
  have result := marked_tower_level_raw_cached_source_ENTIRE_cold_dictionary assemblyModels assemblyQuery assemblyCorrect
    (listing.elements.length-1) (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome
    initialAssembly initial
  exact (result.1.2.1 wanted).trans (marked_tower_level_reduced_dictionary_ENTIRE_original_graph_lookup listing colors wanted)

include assemblyCorrect in
/-- Cold recursive output support is EXACTLY the original graph image, over
    ALL raw keys. This derives the alphabet rather than taking it as a premise. -/
theorem marked_tower_level_raw_cached_source_ENTIRE_cold_original_support
    {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (wanted : MarkedTowerLevelLiteralParentKey) (initialAssembly : A) (initial : assemblyModels initialAssembly) :
    (0<weightedTableLookup (markedTowerLevelRawCachedSource assemblyQuery (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome ⟨[],[],initialAssembly⟩).1 wanted) ↔
      ∃ graph : LevelMarkedFlatGraph V h (fun v => marks v ∨ children v) ret,
        markedTowerLevelActualReducedDictionaryKey (marks := marks) listing graph=wanted := by
  rw [marked_tower_level_raw_cached_source_ENTIRE_cold_original_graph assemblyModels assemblyQuery assemblyCorrect
    listing colors wanted initialAssembly initial]
  let fiber := subtypeListing (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) ret)
    (fun graph => markedTowerLevelActualReducedDictionaryKey (marks := marks) listing graph=wanted)
  change (0:Int)<(finiteCardinality ⟨fiber⟩ : Int) ↔ _
  rw [cardinality_from_listing ⟨fiber⟩ fiber]
  constructor
  · intro positive
    have notEmpty : fiber.elements≠[] := by intro empty; rw [empty] at positive; contradiction
    obtain ⟨graph,_⟩ := List.exists_mem_of_ne_nil _ notEmpty
    exact ⟨graph.val,graph.property⟩
  · rintro ⟨graph,same⟩
    have member := fiber.complete ⟨graph,same⟩
    have positive := List.length_pos_of_mem member
    omega

end ColdRawContract
end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
open Classical
universe u w

section RawMissDivmod
variable {A : Type w} (assemblyModels : A → Prop)
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → A → FiniteWeightedTable (Nat × Nat × Bool) × A)
    (assemblyCorrect : ∀ rows size present cache,assemblyModels cache →
      (∀ observe,weightedTableObservation (assemblyQuery rows size present cache).1 observe=
        weightedTableObservation (markedTowerLevelLiteralAssemblyTable
          (markedTowerLevelLiteralWordArray rows.length rows) size present) observe) ∧
      assemblyModels (assemblyQuery rows size present cache).2)

include assemblyCorrect in
/-- Size-founded raw recursion establishes the actual slot callbacks used in
    a parent miss, for ANY valid intermediate state from earlier strata. -/
theorem marked_tower_level_raw_cached_miss_ENTIRE_slot_contract
    (size : Nat) (signature : LevelSlotSignature) (smaller : signature.size-1<size)
    (cache : MarkedTowerLevelRawCache A) (valid : MarkedTowerLevelRawCacheModels assemblyModels cache) :
    MarkedTowerLevelMappedTableCorrect signature
      (markedTowerLevelRawMappedCached (markedTowerLevelRawCachedFuel assemblyQuery size) signature cache).1 ∧
    MarkedTowerLevelRawCacheModels assemblyModels
      (markedTowerLevelRawMappedCached (markedTowerLevelRawCachedFuel assemblyQuery size) signature cache).2 := by
  apply marked_tower_level_raw_mapped_cached_ENTIRE_dictionary assemblyModels size _ ?_ signature smaller cache valid
  intro child smaller mu chi present current models
  exact marked_tower_level_raw_cached_fuel_ENTIRE_dictionary assemblyModels assemblyQuery assemblyCorrect
    size child mu chi present smaller current models

end RawMissDivmod
end ReducibleFlow.Formal

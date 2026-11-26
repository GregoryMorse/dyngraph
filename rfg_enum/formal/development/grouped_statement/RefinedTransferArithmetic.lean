module
public import RefinedClassSums

/-! Scalar refined transitions on raw numeric coordinates. Erased validity
and descent witnesses are used in the proofs, not stored as runtime data. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u
set_option maxHeartbeats 0

abbrev RefinedRawLookup (C : Type u) := LayerRefinedProductionCacheData C →
  (Nat×Nat×Bool) → ((Nat×Bool) → Nat) → Int

theorem refined_fresh_rows_finite (fresh : Nat) :
    Finite (NumericPopulationRow fresh layerOutgoingCellClasses) := by
  let listing := numericPopulationRowListing fresh layerOutgoingCellClasses
  letI := Fintype.ofList listing.elements listing.complete
  infer_instance

/-- All correct-total fresh four-cell compositions, with their exact
multinomial weights and the full signed cone/return packet continuation. -/
def refinedIncomingMass {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (observe : LayerPlainRegimeSummary → Int) : Int :=
  let kinds := layerPlainProductionCacheConeKinds cones focus cache chosen
  letI := refined_fresh_rows_finite fresh
  populationSum (fun row : NumericPopulationRow fresh layerOutgoingCellClasses =>
    (numericSequentialMultinomial fresh (layerOutgoingCellClasses.elements.map (fun code => (row.val code).val)) : Int) *
      plainPacketTransition (layerConePickerKindCount .plain kinds) (layerConePickerKindCount .single kinds)
        (layerConePickerKindCount .late kinds) pickedReturn (fun code => (row.val code).val) observe)

def refinedRawObservation {C : Type u} (lookup : RefinedRawLookup C)
    (key : Nat×Nat×Bool) (histogram : (Nat×Bool) → Nat)
    (data : LayerRefinedProductionCacheData C×(Nat×Nat×Bool)) : Int :=
  layerPlainProductionShiftLookup data.snd key (fun leaf => lookup data.fst leaf histogram)

/-- Complete previous/older class sums, with both actual canonicalization
domains retained. All degree and shot correlations survive the join. -/
def refinedFixedClassMass {C : Type u} (cones : FiniteListing C) (width : Nat)
    (cache : LayerRefinedProductionCacheData C) (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (summary : LayerPlainRegimeSummary) (observe : LayerRefinedProductionClassKey → Int) : Int :=
  let oldCap := width-layerRefinedProductionCacheRemaining cones cache
  let jointCap := oldCap+max summary.previousTargets summary.olderTargets
  let childCap := layerRefinedProductionFixedChildCap cones width cache chosen fresh pickedReturn
  refinedClassMass summary.previousTargets summary.previousReturn
    (layerRefinedProductionPreviousClasses cache.previousPhysical) (fun previous =>
      refinedClassMass summary.olderTargets summary.olderReturn cache.olderPhysical (fun older =>
        observe (layerRefinedProductionCanonicalClassKey childCap
          (layerRefinedProductionCanonicalClassKey jointCap (layerRefinedProductionJoinClassKeys previous older)))))

def refinedRecordMass {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (width : Nat) (cache : LayerRefinedProductionCacheData C)
    (record : LayerPlainProductionRecord cones focus (layerRefinedProductionCachePlain cache))
    (lookup : RefinedRawLookup C) (key : Nat×Nat×Bool) (histogram : (Nat×Bool) → Nat) : Int :=
  let chosen := record.val.fst.fst
  let fresh := record.val.snd.val
  let pickedReturn := record.val.fst.snd
  if layerPlainProductionCacheFirstCheck cones (layerRefinedProductionCachePlain cache)=true then
    refinedRawObservation lookup key histogram
      (layerRefinedProductionInitialTransition cones cache chosen fresh pickedReturn)
  else refinedIncomingMass cones focus (layerRefinedProductionCachePlain cache) chosen fresh pickedReturn
    (fun summary => refinedFixedClassMass cones width cache chosen fresh pickedReturn summary
      (fun outcome => refinedRawObservation lookup key histogram
        (layerRefinedProductionClassTransition cache chosen fresh pickedReturn summary outcome)))

/-- The original checked record loop, with numerical child reads only. -/
def refinedRawStep {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (width : Nat) (cache : LayerRefinedProductionCacheData C) (lookup : RefinedRawLookup C)
    (key : Nat×Nat×Bool) (histogram : (Nat×Bool) → Nat) : Int :=
  ((layerPlainProductionRecordListing cones focus (layerRefinedProductionCachePlain cache)).elements.map
    (fun record => (Binomial cache.unplacedPhysical record.val.snd.val : Int) *
      refinedRecordMass cones focus width cache record lookup key histogram)).sum

theorem refined_fixed_class_mass_native {C : Type u} (cones : FiniteListing C) width
    (cache : LayerRefinedProductionCacheData C) chosen fresh pickedReturn summary observe :
    refinedFixedClassMass cones width cache chosen fresh pickedReturn summary observe=
      weightedTableObservation (layerRefinedProductionFixedChildClassTable cones width cache chosen fresh pickedReturn
        summary.previousTargets summary.olderTargets summary.previousReturn summary.olderReturn) observe := by
  simp only [refinedFixedClassMass,layerRefinedProductionFixedChildClassTable,layerRefinedProductionCacheClassTable,
    layerRefinedProductionCanonicalBothClassesTable,layerRefinedProductionBothClassesTable,
    weighted_table_compact_observation,weighted_table_pushforward_observation,weighted_table_bind_observation]
  rw [refined_class_mass_native]
  apply weighted_table_observation_congr
  intro previous
  rw [refined_class_mass_native]

theorem refined_incoming_mass_native {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    cache chosen fresh pickedReturn observe : refinedIncomingMass cones focus cache chosen fresh pickedReturn observe=
      layerPlainProductionCacheIncoming cones focus cache chosen fresh pickedReturn observe := by
  letI := refined_fresh_rows_finite fresh
  unfold refinedIncomingMass layerPlainProductionCacheIncoming
  rw [listing_sum (numericPopulationRowListing fresh layerOutgoingCellClasses)]
  simp only [plain_packet_native]
  rfl

theorem refined_record_mass_native {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    width (cache : LayerRefinedProductionCacheData C) (valid : LayerRefinedProductionCacheValid cones focus width cache)
    (record : LayerPlainProductionRecord cones focus (layerRefinedProductionCachePlain cache))
    (lookup : RefinedRawLookup C) key histogram :
    refinedRecordMass cones focus width cache record lookup key histogram=
      weightedTableObservation (layerRefinedProductionRecordChildTable cones focus width cache valid record)
        (fun child => refinedRawObservation lookup key histogram child.val) := by
  unfold refinedRecordMass layerRefinedProductionRecordChildTable
  dsimp only
  by_cases first : layerPlainProductionCacheFirstCheck cones (layerRefinedProductionCachePlain cache)=true
  · rw [if_pos first,if_pos first]
    simp only [weightedTableObservation,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.one_mul,Int.add_zero]
    rfl
  · rw [if_neg first,if_neg first,layer_refined_production_compact_incoming_child_table_observation]
    rw [refined_incoming_mass_native,← layer_plain_incoming_table_observation]
    apply weighted_table_observation_congr
    intro summary
    exact refined_fixed_class_mass_native cones width cache record.val.fst.fst record.val.snd.val record.val.fst.snd
      summary _

theorem refined_raw_step_native {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    width (cache : LayerRefinedProductionCacheData C) (valid : LayerRefinedProductionCacheValid cones focus width cache)
    (lookup : RefinedRawLookup C) key histogram :
    refinedRawStep cones focus width cache lookup key histogram=
      layerRefinedProductionLookupStep cones focus width cache valid
        (fun child _ leaf full => lookup child leaf full) key histogram := by
  unfold layerRefinedProductionLookupStep
  rw [layer_refined_production_compact_child_table_observation]
  unfold refinedRawStep
  apply congrArg List.sum
  apply List.map_congr_left
  intro record _
  apply congrArg (fun term => (Binomial cache.unplacedPhysical record.val.snd.val : Int)*term)
  exact refined_record_mass_native cones focus width cache valid record lookup key histogram

end ReducibleFlow.Statement

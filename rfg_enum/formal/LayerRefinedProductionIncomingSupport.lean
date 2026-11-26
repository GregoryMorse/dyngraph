module
public import LayerRefinedProductionIncomingCompiler
public import FiniteWeightedTableKeyProperties

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

def LayerConePickerBudget (total : Nat) (key : LayerConePickerKey) : Prop :=
  key.fst + key.snd.fst ≤ total ∧ key.snd.snd ≤ total

theorem layer_cone_picker_cells_budget (kind : LayerConePickerKind) :
    WeightedTableKeyProperty (LayerConePickerBudget 1) (layerConePickerCells kind) := by
  intro entry member
  cases kind with
  | plain =>
    rw [layer_cone_picker_plain_cells] at member
    rcases List.mem_cons.mp member with rfl | member
    · simp [LayerConePickerBudget]
    · have same := List.mem_singleton.mp member
      subst entry
      simp [LayerConePickerBudget]
  | single =>
    rw [layer_cone_picker_single_cells] at member
    rcases List.mem_cons.mp member with rfl | member
    · simp [LayerConePickerBudget]
    · rcases List.mem_cons.mp member with rfl | member
      · simp [LayerConePickerBudget]
      · have same := List.mem_singleton.mp member
        subst entry
        simp [LayerConePickerBudget]
  | late =>
    rw [layer_cone_picker_late_cells] at member
    rcases List.mem_cons.mp member with rfl | member
    · simp [LayerConePickerBudget]
    · rcases List.mem_cons.mp member with rfl | member
      · simp [LayerConePickerBudget]
      · rcases List.mem_cons.mp member with rfl | member
        · simp [LayerConePickerBudget]
        · have same := List.mem_singleton.mp member
          subst entry
          simp [LayerConePickerBudget]

/-- Signed coalescing cannot introduce a cone packet outside the exact
target and direct-count budget of its selected cone list. -/
theorem layer_cone_picker_fold_budget (kinds : List LayerConePickerKind) :
    WeightedTableKeyProperty (LayerConePickerBudget kinds.length) (layerConePickerFold kinds) := by
  induction kinds with
  | nil =>
    intro entry member
    have same := List.mem_singleton.mp member
    subst entry
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons kind rest ih =>
    unfold layerConePickerFold layerConePickerConvolve
    apply weighted_table_compact_key_property
    intro entry member
    obtain ⟨first, firstMember, secondMap⟩ := List.mem_flatMap.mp member
    obtain ⟨second, secondMember, equal⟩ := List.mem_map.mp secondMap
    subst entry
    have firstBound := ih first firstMember
    have secondBound := layer_cone_picker_cells_budget kind second secondMember
    unfold LayerConePickerBudget layerConePickerKeyAdd at *
    dsimp only at *
    simp only [List.length_cons]
    constructor <;> omega

theorem layer_cone_picker_groups_budget (plain single late : Nat) :
    WeightedTableKeyProperty (LayerConePickerBudget (plain + single + late))
      (layerConePickerGroups plain single late) := by
  have budget := layer_cone_picker_fold_budget
    (List.replicate plain .plain ++ List.replicate single .single ++ List.replicate late .late)
  simpa only [layerConePickerGroups, List.length_append, List.length_replicate] using budget

theorem layer_cone_picker_kind_count_total (kinds : List LayerConePickerKind) :
    layerConePickerKindCount .plain kinds + layerConePickerKindCount .single kinds +
      layerConePickerKindCount .late kinds = kinds.length := by
  have count := (layer_cone_picker_grouped_permutation kinds).length_eq
  simpa only [List.length_append, List.length_replicate] using count

/-- Complete numeric incoming support: physical target budgets, both
return eligibility flags, and both root-counter budgets. -/
structure LayerProductionIncomingGuard (physical : Nat) (pickedReturn : Bool)
    (summary : LayerPlainRegimeSummary) : Prop where
  previousTargets : summary.previousTargets ≤ physical
  olderTargets : summary.olderTargets ≤ physical
  previousReturn : summary.previousReturn = true → pickedReturn = true
  olderReturn : summary.olderReturn = true → pickedReturn = true
  direct : summary.direct ≤ physical + bitValue pickedReturn
  returnDirect : summary.returnDirect ≤ bitValue pickedReturn

theorem layer_return_picker_table_guard (pickedReturn : Bool) :
    WeightedTableKeyProperty (fun key =>
      (layerReturnPacketPrevious key = true → pickedReturn = true) ∧
      (layerReturnPacketOlder key = true → pickedReturn = true) ∧
      key.snd.snd ≤ bitValue pickedReturn) (layerReturnPickerTable pickedReturn) := by
  intro entry member
  cases pickedReturn with
  | false =>
    have same := List.mem_singleton.mp member
    subst entry
    exact ⟨by decide, by decide, Nat.le_refl _⟩
  | true =>
    refine ⟨fun _ => rfl, fun _ => rfl, ?_⟩
    exact (layer_cone_picker_cells_budget .late entry member).2

theorem layer_numeric_fresh_row_packet_budget (fresh : Nat)
    (row : NumericPopulationRow fresh layerOutgoingCellClasses) :
    layerFreshPacketPrevious (fun code => (row.val code).val) ≤ fresh ∧
      layerFreshPacketOlder (fun code => (row.val code).val) = fresh ∧
      layerFreshPacketDirect (fun code => (row.val code).val) ≤ fresh := by
  have total := row.property
  simp [layerOutgoingCellClasses, productListing, boolListing, listProduct] at total
  unfold layerFreshPacketPrevious layerFreshPacketOlder layerFreshPacketDirect
  dsimp only
  constructor
  · omega
  · constructor <;> omega

/-- Every raw numerical packet entry has legal support, before any
signed cancellation and without a literal incoming-regime witness. -/
theorem layer_plain_numeric_packet_table_guard (plain single late fresh : Nat)
    (pickedReturn : Bool) (row : NumericPopulationRow fresh layerOutgoingCellClasses) :
    WeightedTableKeyProperty (LayerProductionIncomingGuard (plain + single + late + fresh) pickedReturn)
      (layerPlainProductionNumericPacketTable plain single late pickedReturn
        (fun code => (row.val code).val)) := by
  unfold layerPlainProductionNumericPacketTable
  apply weighted_table_bind_key_property
  intro cone coneMember
  have coneBound := layer_cone_picker_groups_budget plain single late cone coneMember
  apply weighted_table_bind_key_property
  intro ret retMember
  have retBound := layer_return_picker_table_guard pickedReturn ret retMember
  have freshBound := layer_numeric_fresh_row_packet_budget fresh row
  intro entry member
  have same := List.mem_singleton.mp member
  subst entry
  unfold LayerConePickerBudget at coneBound
  constructor
  all_goals dsimp only [layerPlainPacketSummary]
  · omega
  · omega
  · exact retBound.1
  · exact retBound.2.1
  · omega
  · exact retBound.2.2

/-- The executable incoming dictionary obeys the physical selected
budget on every stored key, including negative and zero signed entries. -/
theorem layer_plain_production_incoming_table_guard [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (chosen : C → Bool)
    (fresh : Nat) (pickedReturn : Bool) :
    WeightedTableKeyProperty
      (LayerProductionIncomingGuard ((cones.elements.filter chosen).length + fresh) pickedReturn)
      (layerPlainProductionIncomingTable cones focus cache chosen fresh pickedReturn) := by
  let kinds := layerPlainProductionCacheConeKinds cones focus cache chosen
  have kindsLength : kinds.length = (cones.elements.filter chosen).length := List.length_map _
  have count := layer_cone_picker_kind_count_total kinds
  rw [kindsLength] at count
  unfold layerPlainProductionIncomingTable
  apply weighted_table_bind_key_property
  intro entry member
  have numeric := layer_plain_numeric_packet_table_guard
    (layerConePickerKindCount .plain kinds) (layerConePickerKindCount .single kinds)
    (layerConePickerKindCount .late kinds) fresh pickedReturn entry.fst
  rw [count] at numeric
  exact numeric

/-- Numeric incoming support supplies precisely the target and return
guards required by the canonical refined child-class validity theorem. -/
theorem layer_refined_production_incoming_child_guards [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerRefinedProductionCacheData C) (chosen : C → Bool)
    (fresh : Nat) (pickedReturn : Bool) (entry : LayerPlainRegimeSummary × Int)
    (member : entry ∈ layerPlainProductionIncomingTable cones focus
      (layerRefinedProductionCachePlain cache) chosen fresh pickedReturn) :
    entry.fst.previousTargets ≤ layerPlainProductionSelectedSize cones chosen fresh pickedReturn ∧
    entry.fst.olderTargets ≤ layerPlainProductionSelectedSize cones chosen fresh pickedReturn ∧
    (entry.fst.previousReturn = true → pickedReturn = true) ∧
    (entry.fst.olderReturn = true → pickedReturn = true) := by
  have guard := layer_plain_production_incoming_table_guard cones focus
    (layerRefinedProductionCachePlain cache) chosen fresh pickedReturn entry member
  unfold layerPlainProductionSelectedSize
  refine ⟨?_, ?_, guard.previousReturn, guard.olderReturn⟩
  · exact Nat.le_trans guard.previousTargets (Nat.le_add_right _ _)
  · exact Nat.le_trans guard.olderTargets (Nat.le_add_right _ _)

end ReducibleFlow.Formal


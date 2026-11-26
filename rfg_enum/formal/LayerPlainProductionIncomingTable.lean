module
public import FiniteWeightedTableBind
public import LayerPlainProductionCacheIncoming

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

/-- A finite signed packet table with all six summary coordinates
retained jointly. Repeated summary keys are not discarded. -/
def layerPlainProductionNumericPacketTable (plain single late : Nat) (returnPresent : Bool)
    (fresh : LayerFreshPacketCounts) : FiniteWeightedTable LayerPlainRegimeSummary :=
  weightedTableBind (layerConePickerGroups plain single late) (fun cone =>
    weightedTableBind (layerReturnPickerTable returnPresent) (fun ret =>
      [(layerPlainPacketSummary cone fresh (layerReturnPacketPrevious ret)
        (layerReturnPacketOlder ret) ret.snd.snd, AlternatingSign (layerFreshPacketPinned fresh))]))

theorem layer_plain_numeric_packet_table_observation (plain single late : Nat) (returnPresent : Bool)
    (fresh : LayerFreshPacketCounts) (continuation : LayerPlainRegimeSummary → Int) :
    weightedTableObservation (layerPlainProductionNumericPacketTable plain single late returnPresent fresh)
      continuation = layerNumericPacketTransition plain single late returnPresent fresh continuation := by
  unfold layerPlainProductionNumericPacketTable
  rw [weighted_table_bind_observation]
  unfold layerNumericPacketTransition
  apply weighted_table_observation_congr
  intro cone
  rw [weighted_table_bind_observation]
  apply weighted_table_observation_congr
  intro ret
  simp only [weightedTableObservation, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]

def layerPlainProductionFreshRowTable (fresh : Nat) :
    FiniteWeightedTable (NumericPopulationRow fresh layerOutgoingCellClasses) :=
  (numericPopulationRowListing fresh layerOutgoingCellClasses).elements.map (fun row =>
    (row, (numericSequentialMultinomial fresh
      (numericPopulationParts fresh layerOutgoingCellClasses row).val : Int)))

/-- Complete incoming table: fresh four-cell multinomials followed by
the signed cone/return packet compiler. All continuation correlations
are represented explicitly in the resulting finite table. -/
def layerPlainProductionIncomingTable [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool) : FiniteWeightedTable LayerPlainRegimeSummary :=
  let kinds := layerPlainProductionCacheConeKinds cones focus cache chosen
  weightedTableBind (layerPlainProductionFreshRowTable fresh) (fun row =>
    layerPlainProductionNumericPacketTable
      (layerConePickerKindCount .plain kinds) (layerConePickerKindCount .single kinds)
      (layerConePickerKindCount .late kinds) pickedReturn (fun code => (row.val code).val))

theorem layer_plain_incoming_table_observation [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (continuation : LayerPlainRegimeSummary → Int) :
    weightedTableObservation (layerPlainProductionIncomingTable cones focus cache chosen fresh pickedReturn)
      continuation = layerPlainProductionCacheIncoming cones focus cache chosen fresh pickedReturn continuation := by
  dsimp only [layerPlainProductionIncomingTable, layerPlainProductionCacheIncoming]
  rw [weighted_table_bind_observation]
  unfold layerPlainProductionFreshRowTable weightedTableObservation
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro row _
  apply congrArg (fun value => (numericSequentialMultinomial fresh
    (numericPopulationParts fresh layerOutgoingCellClasses row).val : Int) * value)
  exact layer_plain_numeric_packet_table_observation _ _ _ _ _ continuation

end ReducibleFlow.Formal



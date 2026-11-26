module
public import PlainCompressedPackages

/-! Literal arithmetic in a compiler-independent eliminator form. Each
definition is proved equal to the original production numeric transition. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u
set_option maxHeartbeats 0

def plainPickerKey (regime : LayerIncomingRegime) : Nat×Nat×Nat :=
  LayerIncomingRegime.casesOn regime (0,0,1)
    (fun direct => (1,0,bitValue direct)) (fun direct => (0,1,bitValue direct)) (0,0,0)

def plainPickerSign (regime : LayerIncomingRegime) : Int :=
  LayerIncomingRegime.casesOn regime 1 (fun _ => 1) (fun _ => -1) (-1)

def plainPickerRegimes (kind : LayerConePickerKind) : List LayerIncomingRegime :=
  LayerConePickerKind.casesOn kind
    [.unconstrained false,.unconstrained true]
    [.unconstrained false,.unconstrained true,.singleton]
    [.unconstrained false,.unconstrained true,.pinned false,.pinned true]

def plainPickerCells (kind : LayerConePickerKind) : FiniteWeightedTable LayerConePickerKey :=
  (plainPickerRegimes kind).map (fun regime => (plainPickerKey regime,plainPickerSign regime))

def plainReturnTable (present : Bool) : FiniteWeightedTable LayerConePickerKey :=
  Bool.rec [((0,0,0),1)] (plainPickerCells .late) present

def plainPickerFold (kinds : List LayerConePickerKind) : FiniteWeightedTable LayerConePickerKey :=
  kinds.foldr (fun kind tail => layerConePickerConvolve tail (plainPickerCells kind)) [((0,0,0),1)]

def plainPickerGroups (plain single late : Nat) : FiniteWeightedTable LayerConePickerKey :=
  plainPickerFold (List.replicate plain .plain ++ List.replicate single .single ++ List.replicate late .late)

def plainPacketTransition (plain single late : Nat) (returnPresent : Bool)
    (fresh : LayerFreshPacketCounts) (continuation : LayerPlainRegimeSummary → Int) : Int :=
  weightedTableObservation (plainPickerGroups plain single late) (fun cone =>
    weightedTableObservation (plainReturnTable returnPresent) (fun ret =>
      AlternatingSign (layerFreshPacketPinned fresh) * continuation
        (layerPlainPacketSummary cone fresh (layerReturnPacketPrevious ret) (layerReturnPacketOlder ret) ret.snd.snd)))

def plainCacheIncoming {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool) (continuation : LayerPlainRegimeSummary → Int) : Int :=
  let kinds := layerPlainProductionCacheConeKinds cones focus cache chosen
  ((numericPopulationRowListing fresh layerOutgoingCellClasses).elements.map (fun row =>
    (numericSequentialMultinomial fresh (numericPopulationParts fresh layerOutgoingCellClasses row).val : Int) *
      plainPacketTransition (layerConePickerKindCount .plain kinds) (layerConePickerKindCount .single kinds)
        (layerConePickerKindCount .late kinds) pickedReturn (fun code => (row.val code).val) continuation)).sum

def plainRecordStep {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (record : LayerPlainProductionRecord cones focus cache)
    (continuation : LayerPlainProductionLookup focus) (key : Nat×Nat×Bool) : Int :=
  let chosen := record.val.fst.fst
  let fresh := record.val.snd.val
  let pickedReturn := record.val.fst.snd
  let legal := layer_plain_cache_record_legal cones focus cache record
  if layerPlainProductionCacheFirstCheck cones cache=true then
    let transition := layerPlainProductionInitialTransition cones cache chosen fresh pickedReturn
    layerPlainProductionShiftLookup transition.snd key (continuation transition.fst
      (layer_plain_cache_next_valid focus cache valid chosen fresh (fun _ => 0) pickedReturn legal))
  else plainCacheIncoming cones focus cache chosen fresh pickedReturn (fun summary =>
    layerPlainProductionClassLookupStep cones focus cache valid chosen fresh pickedReturn legal summary continuation key)

def plainCheckedStep {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache)
    (lookup : LayerPlainProductionLookup focus) (key : Nat×Nat×Bool) : Int :=
  ((layerPlainProductionRecordListing cones focus cache).elements.map (fun record =>
    if layerPlainProductionFedRecordCheck cones focus cache record.val=true then
      (Binomial cache.unplacedPhysical record.val.snd.val : Int) * plainRecordStep cones focus cache valid record lookup key
    else 0)).sum

theorem plain_picker_cells_native (kind : LayerConePickerKind) : plainPickerCells kind=layerConePickerCells kind := by
  have keys : plainPickerKey=layerConePickerRegimeKey := by funext regime; cases regime <;> rfl
  have signs : plainPickerSign=layerIncomingRegimeSign := by funext regime; cases regime <;> rfl
  have regimes : plainPickerRegimes=layerConePickerRegimes := by funext kind; cases kind <;> rfl
  simp only [plainPickerCells,layerConePickerCells,keys,signs,regimes]

theorem plain_picker_fold_native (kinds : List LayerConePickerKind) : plainPickerFold kinds=layerConePickerFold kinds := by
  induction kinds with
  | nil => rfl
  | cons kind rest ih =>
    change layerConePickerConvolve (plainPickerFold rest) (plainPickerCells kind)=_
    rw [ih,plain_picker_cells_native]
    rfl

theorem plain_packet_native (plain single late : Nat) (returnPresent : Bool)
    (fresh : LayerFreshPacketCounts) (continuation : LayerPlainRegimeSummary → Int) :
    plainPacketTransition plain single late returnPresent fresh continuation=
      layerNumericPacketTransition plain single late returnPresent fresh continuation := by
  have returns : plainReturnTable returnPresent=layerReturnPickerTable returnPresent := by
    cases returnPresent with
    | false => rfl
    | true => exact plain_picker_cells_native .late
  unfold plainPacketTransition layerNumericPacketTransition plainPickerGroups layerConePickerGroups
  rw [plain_picker_fold_native,returns]

theorem plain_cache_incoming_native {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool) (continuation : LayerPlainRegimeSummary → Int) :
    plainCacheIncoming cones focus cache chosen fresh pickedReturn continuation=
      layerPlainProductionCacheIncoming cones focus cache chosen fresh pickedReturn continuation := by
  simp only [plainCacheIncoming,layerPlainProductionCacheIncoming,plain_packet_native]

theorem plain_record_native {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (record : LayerPlainProductionRecord cones focus cache)
    (lookup : LayerPlainProductionLookup focus) (key : Nat×Nat×Bool) :
    plainRecordStep cones focus cache valid record lookup key=
      layerPlainProductionRecordLookupStep cones focus cache valid record lookup key := by
  simp only [plainRecordStep,layerPlainProductionRecordLookupStep,plain_cache_incoming_native]

theorem plain_checked_step_native {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (lookup : LayerPlainProductionLookup focus) (key : Nat×Nat×Bool) :
    plainCheckedStep cones focus cache valid lookup key=layerPlainProductionPrunedLookupStep cones focus cache valid lookup key := by
  simp only [plainCheckedStep,layerPlainProductionPrunedLookupStep,plain_record_native]

end ReducibleFlow.Statement

module
public import ScalarCellPopulation

/-! Signed picker polynomials as scalar operators. Coalescing and sparse
dictionary storage are proof-side implementation details, not arithmetic
inputs. Every observation of every complete picker statistic is retained. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u
set_option maxHeartbeats 0

/-- The three exact picker factors: U, U-1, and U-P, where each of U
and P has both possible direct bits. -/
def scalarPickerCell (kind : LayerConePickerKind) (base : Nat×Nat×Nat)
    (observe : (Nat×Nat×Nat) → Int) : Int :=
  let unrestricted := observe (layerConePickerKeyAdd base (1,0,0)) +
    observe (layerConePickerKeyAdd base (1,0,1))
  LayerConePickerKind.casesOn kind unrestricted (unrestricted-observe base)
    (unrestricted-observe (layerConePickerKeyAdd base (0,1,0))-
      observe (layerConePickerKeyAdd base (0,1,1)))

/-- Product of all signed picker factors, applied to an arbitrary complete
statistic observation. No key is discarded and no coefficient is assumed. -/
def scalarPickerFold (kinds : List LayerConePickerKind) (observe : (Nat×Nat×Nat) → Int) : Int :=
  List.rec (fun value => value (0,0,0))
    (fun kind _ prior value => prior (fun base => scalarPickerCell kind base value)) kinds observe

theorem scalar_picker_cell_native (kind : LayerConePickerKind) base observe :
    scalarPickerCell kind base observe=weightedTableObservation (plainPickerCells kind)
      (fun other => observe (layerConePickerKeyAdd base other)) := by
  have zero : layerConePickerKeyAdd base (0,0,0)=base :=
    (layer_cone_picker_key_add_comm _ _).trans (layer_cone_picker_key_add_zero _)
  cases kind <;>
    simp [scalarPickerCell,plainPickerCells,plainPickerRegimes,plainPickerKey,plainPickerSign,
      weightedTableObservation,zero,bitValue,Int.sub_eq_add_neg,Int.add_assoc]

theorem scalar_picker_fold_native (kinds : List LayerConePickerKind) observe :
    scalarPickerFold kinds observe=weightedTableObservation (plainPickerFold kinds) observe := by
  induction kinds generalizing observe with
  | nil => simp [scalarPickerFold,plainPickerFold,weightedTableObservation]
  | cons kind rest ih =>
    change scalarPickerFold rest (fun base => scalarPickerCell kind base observe)=_
    rw [ih]
    change _=weightedTableObservation (layerConePickerConvolve (plainPickerFold rest)
      (plainPickerCells kind)) observe
    rw [layer_cone_picker_convolution_observation]
    apply congrArg (weightedTableObservation (plainPickerFold rest))
    funext base
    exact scalar_picker_cell_native kind base observe

/-- Optional return has the same complete late-picker factor. Fresh pinned
columns contribute their inclusion-exclusion sign before continuation. -/
def scalarPacketTransition (plain single late : Nat) (returnPresent : Bool)
    (fresh : LayerFreshPacketCounts) (observe : LayerPlainRegimeSummary → Int) : Int :=
  scalarPickerFold (List.replicate plain .plain ++ List.replicate single .single ++ List.replicate late .late)
    (fun cone =>
      let continuation := fun ret => AlternatingSign (layerFreshPacketPinned fresh) *
        observe (layerPlainPacketSummary cone fresh (layerReturnPacketPrevious ret)
          (layerReturnPacketOlder ret) ret.snd.snd)
      if returnPresent then scalarPickerCell .late (0,0,0) continuation else continuation (0,0,0))

theorem scalar_packet_transition_native plain single late returnPresent fresh observe :
    scalarPacketTransition plain single late returnPresent fresh observe=
      plainPacketTransition plain single late returnPresent fresh observe := by
  unfold scalarPacketTransition plainPacketTransition plainPickerGroups
  rw [scalar_picker_fold_native]
  apply congrArg (weightedTableObservation (plainPickerFold _))
  funext cone
  cases returnPresent with
  | false => simp [plainReturnTable,weightedTableObservation]
  | true =>
    rw [ite_eq_left rfl,scalar_picker_cell_native]
    simp only [plainReturnTable]
    apply congrArg (weightedTableObservation (plainPickerCells .late))
    funext other
    rw [layer_cone_picker_key_add_zero]

/-- Complete fresh four-cell sum with the direct signed picker operator. -/
def scalarIncomingMass {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (observe : LayerPlainRegimeSummary → Int) : Int :=
  let kinds := layerPlainProductionCacheConeKinds cones focus cache chosen
  letI := scalar_four_rows_finite fresh
  populationSum (fun row : NumericPopulationRow fresh scalarCells =>
    (numericSequentialMultinomial fresh (scalarCells.elements.map (fun code => (row.val code).val)) : Int) *
      scalarPacketTransition (layerConePickerKindCount .plain kinds) (layerConePickerKindCount .single kinds)
        (layerConePickerKindCount .late kinds) pickedReturn (fun code => (row.val code).val) observe)

theorem scalar_incoming_mass_native {C : Type u} [DecidableEq C] (cones : FiniteListing C) focus
    (cache : LayerPlainProductionCacheData C) chosen fresh pickedReturn observe :
    scalarIncomingMass cones focus cache chosen fresh pickedReturn observe=
      refinedIncomingMass cones focus cache chosen fresh pickedReturn observe := by
  simp only [scalarIncomingMass,refinedIncomingMass,scalar_packet_transition_native,scalar_cells_native]

/-- Terminal contribution is a single scalar coefficient, not a dictionary. -/
def scalarTerminalValue {C : Type u} (cones : FiniteListing C) (cache : LayerPlainProductionCacheData C)
    (key : Nat×Nat×Bool) : Int :=
  if layerPlainProductionCacheTerminalCheck cones cache=true ∧ key=(0,0,false)
    then (layerPlainProductionCacheTerminalWeight cache : Int) else 0

theorem scalar_terminal_value_native {C : Type u} (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) key :
    scalarTerminalValue cones cache key=layerPlainProductionZeroLookup cones cache key := by
  by_cases terminal : layerPlainProductionCacheTerminalCheck cones cache=true <;>
    by_cases same : key=(0,0,false) <;>
    simp [scalarTerminalValue,layerPlainProductionZeroLookup,terminal,same,Eq.comm,
      weightedTableLookup,layerPlainProductionCacheTerminalTable,weightedTableObservation]

end ReducibleFlow.Statement

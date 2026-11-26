module
public import LayerPlainOutputEvaluation

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

/-- The three selected-cone profiles used in the production convolution. -/
inductive LayerConePickerKind where
  | plain
  | single
  | late
  deriving DecidableEq

def layerConePickerRegimes : LayerConePickerKind → List LayerIncomingRegime
  | .plain => [.unconstrained false, .unconstrained true]
  | .single => [.unconstrained false, .unconstrained true, .singleton]
  | .late => [.unconstrained false, .unconstrained true, .pinned false, .pinned true]

noncomputable def layerConePickerKind (profile : LayerIncomingProfile C F) : LayerConePickerKind :=
  if LayerForcedPrevious profile then
    if LayerSingletonForced profile then .single else .plain
  else .late

/-- The finite two/three/four-letter technology alphabet is exactly
the complete enabled cone regime alphabet at a noninitial layer. -/
theorem layer_cone_picker_enabled_kind (profile : LayerIncomingProfile C F)
    (noninitial : profile.first = false) (regime : LayerIncomingRegime) :
    LayerIncomingRegimeEnabled profile regime ↔ regime ∈ layerConePickerRegimes (layerConePickerKind profile) := by
  by_cases previous : LayerForcedPrevious profile <;> by_cases single : LayerSingletonForced profile
  all_goals
    cases regime with
    | first => simp [LayerIncomingRegimeEnabled, layerConePickerKind, previous, single, layerConePickerRegimes, noninitial]
    | singleton => simp [LayerIncomingRegimeEnabled, layerConePickerKind, previous, single, layerConePickerRegimes, noninitial]
    | unconstrained direct =>
      cases direct <;> simp [LayerIncomingRegimeEnabled, layerConePickerKind, previous, single, layerConePickerRegimes, noninitial]
    | pinned direct =>
      cases direct <;> simp [LayerIncomingRegimeEnabled, layerConePickerKind, previous, single, layerConePickerRegimes, noninitial]

theorem layer_next_cone_picker_enabled_kind (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (later : plan.depth ≠ 0) (target : {node : Sum C F // selected node}) (regime : LayerIncomingRegime) :
    LayerIncomingRegimeEnabled (LayerNextProfiles plan selected target) regime ↔
      regime ∈ layerConePickerRegimes (layerConePickerKind (LayerNextProfiles plan selected target)) := by
  apply layer_cone_picker_enabled_kind
  simp [LayerNextProfiles, layerNextIncomingProfile, later]

/-- (unrestricted physical pickers, previous-only physical pickers,
direct-count increment), with the signed singleton contributing no picker. -/
def layerConePickerRegimeKey : LayerIncomingRegime → Nat × Nat × Nat
  | .first => (0, 0, 1)
  | .unconstrained direct => (1, 0, bitValue direct)
  | .pinned direct => (0, 1, bitValue direct)
  | .singleton => (0, 0, 0)

def layerConePickerCells (kind : LayerConePickerKind) : FiniteWeightedTable (Nat × Nat × Nat) :=
  (layerConePickerRegimes kind).map (fun regime => (layerConePickerRegimeKey regime, layerIncomingRegimeSign regime))

theorem layer_cone_picker_plain_cells :
    layerConePickerCells .plain = [((1, 0, 0), 1), ((1, 0, 1), 1)] := by decide

theorem layer_cone_picker_single_cells :
    layerConePickerCells .single = [((1, 0, 0), 1), ((1, 0, 1), 1), ((0, 0, 0), -1)] := by decide

theorem layer_cone_picker_late_cells :
    layerConePickerCells .late = [((1, 0, 0), 1), ((1, 0, 1), 1), ((0, 1, 0), -1), ((0, 1, 1), -1)] := by decide

theorem layer_cone_picker_previous_open (regime : LayerIncomingRegime) :
    (layerConePickerRegimeKey regime).fst = bitValue (decide (layerRegimePreviousOpen regime)) := by
  rw [bit_value_decide]
  cases regime <;> simp [layerConePickerRegimeKey, layerRegimePreviousOpen]

theorem layer_cone_picker_older_open (regime : LayerIncomingRegime) :
    (layerConePickerRegimeKey regime).fst + (layerConePickerRegimeKey regime).snd.fst =
      bitValue (decide (layerRegimeOlderOpen regime)) := by
  rw [bit_value_decide]
  cases regime <;> simp [layerConePickerRegimeKey, layerRegimeOlderOpen]

theorem layer_cone_picker_direct_bit (regime : LayerIncomingRegime) :
    (layerConePickerRegimeKey regime).snd.snd = bitValue (layerRegimeDirectBit regime) := by
  cases regime <;> rfl

end ReducibleFlow.Formal


module
public import LevelMarkedSlotNumericRealization

@[expose] public section

/-! The original full-size one-slot factor, with impossible color-size
states rejected and ordinary fillers exactly s-m-x-r. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}

open Classical

def levelSlotMasterLabelFactor (mu chi phi s m x : Nat) (absorbed present : Bool) (color : LevelSlotRootColor) : Nat :=
  if m + x + bitValue absorbed ≤ s then
    levelSlotLabelFactor mu chi phi m x (s - m - x - bitValue absorbed) absorbed present color
  else 0

abbrev LevelSlotFullSizeStratum (listing : FiniteListing V) (h : V) (marks children : V → Prop) (ret : Option V)
    (markPool childPool fillerPool : V → Prop) (s m x : Nat) (absorbed : Bool) (color : LevelSlotRootColor) :=
  {data : LevelSlotNumericStratum listing h marks children ret markPool childPool fillerPool
    m x (s - m - x - bitValue absorbed) absorbed color //
      selectionSize listing.elements (levelColoredSlotJoinedLabels data.val) = s}

variable (listing : FiniteListing V) (markPool childPool fillerPool : V → Prop)
  (s m x : Nat) (absorbed : Bool) (color : LevelSlotRootColor)

noncomputable def levelSlotFullSizeStratumListing (pools : LevelSlotPoolSpec h marks children ret markPool childPool fillerPool) :
    FiniteListing (LevelSlotFullSizeStratum listing h marks children ret markPool childPool fillerPool s m x absorbed color) :=
  subtypeListing (levelSlotNumericStratumListing listing markPool childPool fillerPool
    m x (s - m - x - bitValue absorbed) absorbed color pools) _

theorem level_slot_full_size_stratum_count (colors : LevelSlotColorSpec h marks children ret)
    (pools : LevelSlotPoolSpec h marks children ret markPool childPool fillerPool) :
    finiteCardinality ⟨levelSlotFullSizeStratumListing listing markPool childPool fillerPool s m x absorbed color pools⟩ =
    levelSlotMasterLabelFactor (selectionSize listing.elements markPool) (selectionSize listing.elements childPool)
      (selectionSize listing.elements fillerPool) s m x absorbed ret.isSome color := by
  by_cases bounded : m + x + bitValue absorbed ≤ s
  · rw [levelSlotMasterLabelFactor, ite_eq_left bounded]
    have every (data : LevelSlotNumericStratum listing h marks children ret markPool childPool fillerPool
        m x (s - m - x - bitValue absorbed) absorbed color) :
        selectionSize listing.elements (levelColoredSlotJoinedLabels data.val) = s := by
      have size := level_slot_numeric_stratum_size listing markPool childPool fillerPool
        m x (s - m - x - bitValue absorbed) absorbed color colors data
      omega
    have counted := cardinality_bijection
      ⟨levelSlotFullSizeStratumListing listing markPool childPool fillerPool s m x absorbed color pools⟩
      ⟨levelSlotNumericStratumListing listing markPool childPool fillerPool m x (s - m - x - bitValue absorbed) absorbed color pools⟩
      (fun data => data.val) (fun data => ⟨data, every data⟩) (fun _ => Subtype.ext rfl) (fun _ => rfl)
    exact counted.trans (level_slot_numeric_stratum_count listing markPool childPool fillerPool
      m x (s - m - x - bitValue absorbed) absorbed color pools)
  · rw [levelSlotMasterLabelFactor, ite_eq_right bounded]
    apply cardinality_empty
    intro data
    have size := level_slot_numeric_stratum_size listing markPool childPool fillerPool
      m x (s - m - x - bitValue absorbed) absorbed color colors data.val
    rw [data.property] at size
    omega

theorem level_slot_master_label_factor_size (mu chi phi m x z : Nat) (absorbed present : Bool) (color : LevelSlotRootColor) :
    levelSlotMasterLabelFactor mu chi phi (m + x + bitValue absorbed + z) m x absorbed present color =
      levelSlotLabelFactor mu chi phi m x z absorbed present color := by
  have bounded : m + x + bitValue absorbed ≤ m + x + bitValue absorbed + z := by omega
  have fillers : m + x + bitValue absorbed + z - m - x - bitValue absorbed = z := by omega
  rw [levelSlotMasterLabelFactor, ite_eq_left bounded, fillers]

noncomputable def levelSlotNumericAtActualSize (listing : FiniteListing V) (markPool childPool fillerPool : V → Prop)
    (m x z : Nat) (absorbed : Bool) (color : LevelSlotRootColor) (colors : LevelSlotColorSpec h marks children ret)
    (data : LevelSlotNumericStratum listing h marks children ret markPool childPool fillerPool m x z absorbed color) :
    LevelSlotFullSizeStratum listing h marks children ret markPool childPool fillerPool
      (selectionSize listing.elements (levelColoredSlotJoinedLabels data.val)) m x absorbed color := by
  have size := level_slot_numeric_stratum_size listing markPool childPool fillerPool m x z absorbed color colors data
  have fillers : selectionSize listing.elements data.val.fillerLabels =
      selectionSize listing.elements (levelColoredSlotJoinedLabels data.val) - m - x - bitValue absorbed := by
    rw [data.property.fillerSize]
    omega
  refine ⟨⟨data.val, {
    marked := data.property.marked
    child := data.property.child
    filler := data.property.filler
    markSize := data.property.markSize
    childSize := data.property.childSize
    fillerSize := fillers
    returnFlag := data.property.returnFlag
    rootColor := data.property.rootColor
  }⟩, rfl⟩

theorem level_slot_numeric_at_actual_size_data (listing : FiniteListing V) (markPool childPool fillerPool : V → Prop)
    (m x z : Nat) (absorbed : Bool) (color : LevelSlotRootColor) (colors : LevelSlotColorSpec h marks children ret)
    (data : LevelSlotNumericStratum listing h marks children ret markPool childPool fillerPool m x z absorbed color) :
    (levelSlotNumericAtActualSize listing markPool childPool fillerPool m x z absorbed color colors data).val.val = data.val := rfl

end ReducibleFlow.Formal


module
public import LevelMarkedOrderedColorAllocation

@[expose] public section

/-! Exact numerical strata of the original colored slot selections,
with actual remaining pools, designated root color and return bit. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

inductive LevelSlotRootColor where
  | mark
  | child
  | filler

def levelSlotRootPredicate (color : LevelSlotRootColor) (marked child filler : V → Prop) : V → Prop :=
  match color with
  | .mark => marked
  | .child => child
  | .filler => filler

def levelSlotRootChoiceCount (color : LevelSlotRootColor) (m x z : Nat) : Nat :=
  match color with
  | .mark => m
  | .child => x
  | .filler => z

structure LevelSlotPoolSpec (h : V) (marks children : V → Prop) (ret : Option V)
    (markPool childPool fillerPool : V → Prop) : Prop where
  marked : ∀ v, markPool v → marks v
  child : ∀ v, childPool v → children v
  filler : ∀ v, fillerPool v → LevelOrdinaryFiller h marks children ret v

structure LevelSlotNumericSpec (listing : FiniteListing V) {h : V} {marks children : V → Prop} {ret : Option V}
    (markPool childPool fillerPool : V → Prop) (m x z : Nat) (absorbed : Bool) (color : LevelSlotRootColor)
    (data : LevelColoredSlotData h marks children ret) : Prop where
  marked : ∀ v, data.markLabels v → markPool v
  child : ∀ v, data.childLabels v → childPool v
  filler : ∀ v, data.fillerLabels v → fillerPool v
  markSize : selectionSize listing.elements data.markLabels = m
  childSize : selectionSize listing.elements data.childLabels = x
  fillerSize : selectionSize listing.elements data.fillerLabels = z
  returnFlag : data.absorbed = absorbed
  rootColor : levelSlotRootPredicate color data.markLabels data.childLabels data.fillerLabels data.root

abbrev LevelSlotNumericStratum (listing : FiniteListing V) (h : V) (marks children : V → Prop) (ret : Option V)
    (markPool childPool fillerPool : V → Prop) (m x z : Nat) (absorbed : Bool) (color : LevelSlotRootColor) :=
  {data : LevelColoredSlotData h marks children ret // LevelSlotNumericSpec listing markPool childPool fillerPool m x z absorbed color data}

abbrev LevelSlotRootedSelections (listing : FiniteListing V) (markPool childPool fillerPool : V → Prop)
    (m x z : Nat) (color : LevelSlotRootColor) :=
  LevelSlotPointedLabels listing markPool childPool fillerPool m x z
    (fun selection => levelSlotRootPredicate color selection.1.val selection.2.1.val selection.2.2.val)

noncomputable def levelSlotRootedSelectionsListing (listing : FiniteListing V) (markPool childPool fillerPool : V → Prop)
    (m x z : Nat) (color : LevelSlotRootColor) : FiniteListing (LevelSlotRootedSelections listing markPool childPool fillerPool m x z color) :=
  levelSlotPointedLabelsListing listing markPool childPool fillerPool m x z _

theorem level_slot_rooted_selections_count (listing : FiniteListing V) (markPool childPool fillerPool : V → Prop)
    (m x z : Nat) (color : LevelSlotRootColor) :
    finiteCardinality ⟨levelSlotRootedSelectionsListing listing markPool childPool fillerPool m x z color⟩ =
    Binomial (selectionSize listing.elements markPool) m * Binomial (selectionSize listing.elements childPool) x *
      Binomial (selectionSize listing.elements fillerPool) z * levelSlotRootChoiceCount color m x z := by
  cases color with
  | mark => exact level_slot_mark_root_label_factor listing markPool childPool fillerPool m x z
  | child => exact level_slot_child_root_label_factor listing markPool childPool fillerPool m x z
  | filler => exact level_slot_filler_root_label_factor listing markPool childPool fillerPool m x z

end ReducibleFlow.Formal


module
public import LevelMarkedOrderedSlotLabels

@[expose] public section

/-! One actual pointed block and its independent colored label data.
The physical return is separate from marks, children and ordinary fillers. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

structure LevelSlotColorSpec (h : V) (marks children : V → Prop) (ret : Option V) : Prop where
  markNonroot : ∀ v, marks v → v ≠ h
  childNonroot : ∀ v, children v → v ≠ h
  disjoint : ∀ v, marks v → ¬ children v
  properReturn : ∀ r, ret = some r → r ≠ h ∧ ¬ marks r ∧ ¬ children r

structure LevelPointedSlotBlockSpec (h : V) (ret : Option V) (labels : V → Prop) (root : V) : Prop where
  rootMember : labels root
  entryExcluded : ∀ v, labels v → v ≠ h
  rootNonreturn : ret ≠ some root

abbrev LevelPointedSlotBlock (V : Type u) (h : V) (ret : Option V) :=
  {data : (V → Prop) × V // LevelPointedSlotBlockSpec h ret data.1 data.2}

structure LevelColoredSlotData (h : V) (marks children : V → Prop) (ret : Option V) where
  markLabels : V → Prop
  childLabels : V → Prop
  fillerLabels : V → Prop
  absorbed : Bool
  root : V
  markContained : ∀ v, markLabels v → marks v
  childContained : ∀ v, childLabels v → children v
  fillerContained : ∀ v, fillerLabels v → LevelOrdinaryFiller h marks children ret v
  returnPresent : absorbed = true → ret.isSome = true
  rootSelected : markLabels root ∨ childLabels root ∨ fillerLabels root

theorem level_colored_slot_data_ext {h : V} {marks children : V → Prop} {ret : Option V}
    {first second : LevelColoredSlotData h marks children ret}
    (marked : first.markLabels = second.markLabels) (child : first.childLabels = second.childLabels)
    (filler : first.fillerLabels = second.fillerLabels) (absorbed : first.absorbed = second.absorbed)
    (root : first.root = second.root) : first = second := by
  cases first
  cases second
  cases marked
  cases child
  cases filler
  cases absorbed
  cases root
  rfl

open Classical

noncomputable def levelSlotAbsorbedReturnFlag (labels : V → Prop) (ret : Option V) : Bool :=
  decide (∃ r, ret = some r ∧ labels r)

theorem level_slot_absorbed_return_flag_iff (labels : V → Prop) (ret : Option V) :
    levelSlotAbsorbedReturnFlag labels ret = true ↔ ∃ r, ret = some r ∧ labels r := by
  simp [levelSlotAbsorbedReturnFlag]

def levelColoredSlotJoinedLabels {h : V} {marks children : V → Prop} {ret : Option V}
    (data : LevelColoredSlotData h marks children ret) (v : V) : Prop :=
  data.markLabels v ∨ data.childLabels v ∨ data.fillerLabels v ∨ (data.absorbed = true ∧ ret = some v)

end ReducibleFlow.Formal


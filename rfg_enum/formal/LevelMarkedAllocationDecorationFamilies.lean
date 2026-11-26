module
public import LevelCompleteAllocationListings
public import EquivariantPointedDecorationReindexing

@[expose] public section

/-! Independent original assembly/content decorations over complete
indexed allocations, with the original source graph selection retained. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}
variable (listing : FiniteListing V) (h : V) (marks children : V → Prop) (ret : Option V)
  (c : Nat) (selected : LevelMarkedFlatGraph V h (fun v => marks v ∨ children v) ret → Prop)

abbrev LevelMarkedCompleteIndexedDecorationFiber
    (indexed : LevelCompleteIndexedPartition V h marks children ret c) :=
  {data : {data : LevelConeGraftData (LevelPartialRoot indexed.val.partition) (LevelPartialFree indexed.val.partition)
      (LevelPartialFiber indexed.val.partition) //
    LevelMarkedDecorationSpec listing indexed.val.partition data (fun v => marks v ∨ children v) ret} //
    selected (levelMarkedDecorationGraph listing h (fun v => marks v ∨ children v) ret ⟨indexed.val.partition, data⟩)}

abbrev LevelMarkedCompleteIndexedDecorations :=
  Sigma (LevelMarkedCompleteIndexedDecorationFiber listing h marks children ret c selected)

noncomputable def levelMarkedIndexedToComplete
    (indexed : LevelMarkedIndexedDecorations listing h (fun v => marks v ∨ children v) ret c selected) :
    LevelMarkedCompleteIndexedDecorations listing h marks children ret c selected := by
  have nonreturned : ∀ i, ret ≠ some (indexed.fst.roots i) := by
    intro i
    exact level_marked_root_not_return listing indexed.fst.partition indexed.snd.val.val
      (fun v => marks v ∨ children v) ret indexed.snd.val.property ⟨indexed.fst.roots i, indexed.fst.rootFixed i⟩
  let complete : LevelCompleteIndexedPartition V h marks children ret c :=
    ⟨indexed.fst, nonreturned, indexed.snd.val.property.covered⟩
  exact ⟨complete, indexed.snd⟩

def levelMarkedCompleteToIndexed
    (indexed : LevelMarkedCompleteIndexedDecorations listing h marks children ret c selected) :
    LevelMarkedIndexedDecorations listing h (fun v => marks v ∨ children v) ret c selected :=
  ⟨indexed.fst.val, indexed.snd⟩

theorem level_marked_complete_indexed_complete
    (indexed : LevelMarkedCompleteIndexedDecorations listing h marks children ret c selected) :
    levelMarkedIndexedToComplete listing h marks children ret c selected
      (levelMarkedCompleteToIndexed listing h marks children ret c selected indexed) = indexed := by
  apply Sigma.ext
  · exact Subtype.ext rfl
  · rfl

theorem level_marked_indexed_complete_indexed
    (indexed : LevelMarkedIndexedDecorations listing h (fun v => marks v ∨ children v) ret c selected) :
    levelMarkedCompleteToIndexed listing h marks children ret c selected
      (levelMarkedIndexedToComplete listing h marks children ret c selected indexed) = indexed := rfl

abbrev LevelMarkedAllocationDecorationFiber (colors : LevelSlotColorSpec h marks children ret)
    (allocation : LevelColoredSlotArray h marks children ret c) :=
  LevelMarkedCompleteIndexedDecorationFiber listing h marks children ret c selected
    ((levelCompleteIndexedAllocationLabels colors).backward allocation)

abbrev LevelMarkedAllocationDecorations (colors : LevelSlotColorSpec h marks children ret) :=
  Sigma (LevelMarkedAllocationDecorationFiber listing h marks children ret c selected colors)

noncomputable def levelMarkedAllocationDecorationLabels (colors : LevelSlotColorSpec h marks children ret) :
    LabelIso (LevelMarkedOrderedConeDecorations listing h (fun v => marks v ∨ children v) ret c selected)
      (LevelMarkedAllocationDecorations listing h marks children ret c selected colors) :=
  (⟨levelMarkedOrderedToIndexed listing h (fun v => marks v ∨ children v) ret c selected,
    levelMarkedIndexedToOrdered listing h (fun v => marks v ∨ children v) ret c selected,
    level_marked_ordered_indexed_ordered listing h (fun v => marks v ∨ children v) ret c selected,
    level_marked_indexed_ordered_indexed listing h (fun v => marks v ∨ children v) ret c selected⟩ :
    LabelIso (LevelMarkedOrderedConeDecorations listing h (fun v => marks v ∨ children v) ret c selected)
      (LevelMarkedIndexedDecorations listing h (fun v => marks v ∨ children v) ret c selected)).trans
    ((⟨levelMarkedIndexedToComplete listing h marks children ret c selected,
      levelMarkedCompleteToIndexed listing h marks children ret c selected,
      level_marked_indexed_complete_indexed listing h marks children ret c selected,
      level_marked_complete_indexed_complete listing h marks children ret c selected⟩ :
      LabelIso (LevelMarkedIndexedDecorations listing h (fun v => marks v ∨ children v) ret c selected)
        (LevelMarkedCompleteIndexedDecorations listing h marks children ret c selected)).trans
      (dependentSigmaReindexLabels (levelCompleteIndexedAllocationLabels colors).symm
        (LevelMarkedCompleteIndexedDecorationFiber listing h marks children ret c selected)).symm)

end ReducibleFlow.Formal


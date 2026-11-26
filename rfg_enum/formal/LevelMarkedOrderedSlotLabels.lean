module
public import LevelIndexedPartialPartitions
public import FinitePermutationWords

@[expose] public section

/-! Every actual ordered independent decoration supplies an indexed
partial partition and the corresponding independent pointed slot data.
The root order and every original fiber membership are retained. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {c : Nat}

noncomputable def levelIndexedPartialFromRootLabels (partition : LevelPartialPartition V h)
    (index : LabelIso (Fin c) (LevelPartialRoot partition)) : LevelIndexedPartialPartition V h c where
  partition := partition
  roots := fun i => (index.forward i).val
  rootFixed := fun i => (index.forward i).property
  distinct := fun _ _ same => label_iso_injective index (Subtype.ext same)
  complete := fun r fixed => ⟨index.backward ⟨r, fixed⟩, congrArg Subtype.val (index.right_inverse ⟨r, fixed⟩)⟩

variable (listing : FiniteListing V) (h : V) (seeds : V → Prop) (ret : Option V)
  (c : Nat) (selected : LevelMarkedFlatGraph V h seeds ret → Prop)

noncomputable def levelMarkedOrderedDecorationRootLabels
    (ordered : LevelMarkedOrderedConeDecorations listing h seeds ret c selected) :
    LabelIso (Fin c) (LevelPartialRoot ordered.fst.val.fst) := by
  let roots := levelPartialRootListing listing ordered.fst.val.fst
  let word := permutationWordVertices roots ordered.snd
  have size : word.elements.length = c := ordered.snd.property.length_eq.trans ordered.fst.property.1
  exact (finLabelIso size.symm).trans (listingLabelIso word).symm

noncomputable def levelMarkedOrderedDecorationIndexed
    (ordered : LevelMarkedOrderedConeDecorations listing h seeds ret c selected) : LevelIndexedPartialPartition V h c :=
  levelIndexedPartialFromRootLabels ordered.fst.val.fst
    (levelMarkedOrderedDecorationRootLabels listing h seeds ret c selected ordered)

theorem level_marked_ordered_decoration_indexed_partition
    (ordered : LevelMarkedOrderedConeDecorations listing h seeds ret c selected) :
    (levelMarkedOrderedDecorationIndexed listing h seeds ret c selected ordered).partition = ordered.fst.val.fst := rfl

theorem level_marked_ordered_decoration_word_size
    (ordered : LevelMarkedOrderedConeDecorations listing h seeds ret c selected) : ordered.snd.val.length = c :=
  ordered.snd.property.length_eq.trans ordered.fst.property.1

theorem level_marked_ordered_decoration_indexed_root
    (ordered : LevelMarkedOrderedConeDecorations listing h seeds ret c selected) (i : Fin c) :
    (levelMarkedOrderedDecorationIndexed listing h seeds ret c selected ordered).roots i =
    (ordered.snd.val[i.val]'(by rw [level_marked_ordered_decoration_word_size listing h seeds ret c selected ordered]; exact i.isLt)).val := rfl

noncomputable def levelMarkedOrderedDecorationSlots
    (ordered : LevelMarkedOrderedConeDecorations listing h seeds ret c selected) : LevelOrderedPointedSlotData V h c :=
  levelIndexedPartialSplit (levelMarkedOrderedDecorationIndexed listing h seeds ret c selected ordered)

theorem level_marked_ordered_decoration_slot_fiber
    (ordered : LevelMarkedOrderedConeDecorations listing h seeds ret c selected) (i : Fin c) (v : V) :
    (levelMarkedOrderedDecorationSlots listing h seeds ret c selected ordered).val.1 i v ↔
      ordered.fst.val.fst.owner v = some
        ((ordered.snd.val[i.val]'(by rw [level_marked_ordered_decoration_word_size listing h seeds ret c selected ordered]; exact i.isLt)).val) := by
  change ordered.fst.val.fst.owner v = some
    ((levelMarkedOrderedDecorationIndexed listing h seeds ret c selected ordered).roots i) ↔ _
  rw [level_marked_ordered_decoration_indexed_root]

theorem level_marked_ordered_decoration_slots_reconstructed
    (ordered : LevelMarkedOrderedConeDecorations listing h seeds ret c selected) :
    levelIndexedPartialJoin (levelMarkedOrderedDecorationSlots listing h seeds ret c selected ordered) =
      levelMarkedOrderedDecorationIndexed listing h seeds ret c selected ordered :=
  level_indexed_partial_join_split (levelMarkedOrderedDecorationIndexed listing h seeds ret c selected ordered)

end ReducibleFlow.Formal


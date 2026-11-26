module
public import LevelIndexedRootWords

@[expose] public section

/-! Independent original decoration data over an indexed partial
partition, with both inverse maps to the original ordered source family. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}
variable (listing : FiniteListing V) (h : V) (seeds : V → Prop) (ret : Option V)
  (c : Nat) (selected : LevelMarkedFlatGraph V h seeds ret → Prop)

abbrev LevelMarkedIndexedDecorations :=
  Sigma (fun indexed : LevelIndexedPartialPartition V h c =>
    {data : {data : LevelConeGraftData (LevelPartialRoot indexed.partition) (LevelPartialFree indexed.partition)
        (LevelPartialFiber indexed.partition) // LevelMarkedDecorationSpec listing indexed.partition data seeds ret} //
      selected (levelMarkedDecorationGraph listing h seeds ret ⟨indexed.partition, data⟩)})

noncomputable def levelMarkedOrderedToIndexed
    (ordered : LevelMarkedOrderedConeDecorations listing h seeds ret c selected) :
    LevelMarkedIndexedDecorations listing h seeds ret c selected :=
  ⟨levelMarkedOrderedDecorationIndexed listing h seeds ret c selected ordered,
    ⟨ordered.fst.val.snd, ordered.fst.property.2⟩⟩

noncomputable def levelMarkedIndexedToOrdered
    (indexed : LevelMarkedIndexedDecorations listing h seeds ret c selected) :
    LevelMarkedOrderedConeDecorations listing h seeds ret c selected :=
  ⟨⟨⟨indexed.fst.partition, indexed.snd.val⟩, level_indexed_root_listing_size listing indexed.fst, indexed.snd.property⟩,
    levelIndexedPartialRootWord listing indexed.fst⟩

theorem level_marked_indexed_ordered_root
    (indexed : LevelMarkedIndexedDecorations listing h seeds ret c selected) (i : Fin c) :
    (levelMarkedOrderedToIndexed listing h seeds ret c selected
      (levelMarkedIndexedToOrdered listing h seeds ret c selected indexed)).fst.roots i = indexed.fst.roots i := by
  rw [levelMarkedOrderedToIndexed, level_marked_ordered_decoration_indexed_root]
  exact level_indexed_root_word_get listing indexed.fst i

theorem level_marked_indexed_ordered_indexed
    (indexed : LevelMarkedIndexedDecorations listing h seeds ret c selected) :
    levelMarkedOrderedToIndexed listing h seeds ret c selected
      (levelMarkedIndexedToOrdered listing h seeds ret c selected indexed) = indexed := by
  apply Sigma.ext
  · apply level_indexed_partial_partition_ext
    · rfl
    · funext i
      exact level_marked_indexed_ordered_root listing h seeds ret c selected indexed i
  · rfl

theorem level_marked_ordered_indexed_word
    (ordered : LevelMarkedOrderedConeDecorations listing h seeds ret c selected) :
    levelIndexedPartialRootWord listing (levelMarkedOrderedToIndexed listing h seeds ret c selected ordered).fst = ordered.snd := by
  apply Subtype.ext
  change List.ofFn (fun i : Fin c => (⟨(levelMarkedOrderedDecorationIndexed listing h seeds ret c selected ordered).roots i,
    (levelMarkedOrderedDecorationIndexed listing h seeds ret c selected ordered).rootFixed i⟩ :
      LevelPartialRoot ordered.fst.val.fst)) = ordered.snd.val
  apply List.ext_getElem
  · rw [List.length_ofFn]
    exact (level_marked_ordered_decoration_word_size listing h seeds ret c selected ordered).symm
  · intro i first second
    simp only [List.getElem_ofFn]
    apply Subtype.ext
    have within : i < c := by simpa only [List.length_ofFn] using first
    exact level_marked_ordered_decoration_indexed_root listing h seeds ret c selected ordered ⟨i, within⟩

theorem level_marked_ordered_indexed_ordered
    (ordered : LevelMarkedOrderedConeDecorations listing h seeds ret c selected) :
    levelMarkedIndexedToOrdered listing h seeds ret c selected
      (levelMarkedOrderedToIndexed listing h seeds ret c selected ordered) = ordered := by
  apply Sigma.ext
  · rfl
  · exact heq_of_eq (level_marked_ordered_indexed_word listing h seeds ret c selected ordered)

end ReducibleFlow.Formal


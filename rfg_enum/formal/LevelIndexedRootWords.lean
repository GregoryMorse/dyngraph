module
public import LevelSlotSignatureUniqueness

@[expose] public section

/-! An indexed partial partition determines its exact original root
ordering word, with no lost roots or duplicate order entries. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {c : Nat}

def levelIndexedPartialRootLabel (indexed : LevelIndexedPartialPartition V h c) (i : Fin c) :
    LevelPartialRoot indexed.partition := ⟨indexed.roots i, indexed.rootFixed i⟩

theorem level_indexed_root_word_nodup (indexed : LevelIndexedPartialPartition V h c) :
    (List.ofFn (levelIndexedPartialRootLabel indexed)).Nodup := by
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j first second same
  simp only [List.getElem_ofFn] at same
  exact congrArg Fin.val (indexed.distinct _ _ (congrArg Subtype.val same))

theorem level_indexed_root_word_complete (indexed : LevelIndexedPartialPartition V h c)
    (root : LevelPartialRoot indexed.partition) : root ∈ List.ofFn (levelIndexedPartialRootLabel indexed) := by
  obtain ⟨i, same⟩ := indexed.complete root.val root.property
  exact List.mem_ofFn.mpr ⟨i, Subtype.ext same⟩

noncomputable def levelIndexedPartialRootWord (listing : FiniteListing V) (indexed : LevelIndexedPartialPartition V h c) :
    PermutationWord (levelPartialRootListing listing indexed.partition).elements := by
  refine ⟨List.ofFn (levelIndexedPartialRootLabel indexed), ?_⟩
  apply (List.perm_ext_iff_of_nodup (level_indexed_root_word_nodup indexed)
    (levelPartialRootListing listing indexed.partition).nodup).mpr
  intro root
  exact ⟨fun _ => (levelPartialRootListing listing indexed.partition).complete root,
    fun _ => level_indexed_root_word_complete indexed root⟩

theorem level_indexed_root_listing_size (listing : FiniteListing V) (indexed : LevelIndexedPartialPartition V h c) :
    (levelPartialRootListing listing indexed.partition).elements.length = c :=
  (levelIndexedPartialRootWord listing indexed).property.length_eq.symm.trans List.length_ofFn

theorem level_indexed_root_word_size (listing : FiniteListing V) (indexed : LevelIndexedPartialPartition V h c) :
    (levelIndexedPartialRootWord listing indexed).val.length = c := List.length_ofFn

theorem level_indexed_root_word_get (listing : FiniteListing V) (indexed : LevelIndexedPartialPartition V h c) (i : Fin c) :
    ((levelIndexedPartialRootWord listing indexed).val[i.val]'(by
      rw [level_indexed_root_word_size listing indexed]; exact i.isLt)).val = indexed.roots i := by
  simp only [levelIndexedPartialRootWord, List.getElem_ofFn, levelIndexedPartialRootLabel]

end ReducibleFlow.Formal


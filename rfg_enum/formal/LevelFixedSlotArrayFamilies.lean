module
public import LevelFixedSlotTupleIndices

@[expose] public section

/-! Fixed-signature indexed arrays and literal tuple indexing. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev LevelFixedSlotArray (listing : FiniteListing V) (h : V) (marks children : V → Prop) (ret : Option V)
    (markPool childPool fillerPool : V → Prop) (signatures : List LevelSlotSignature) :=
  {data : Fin signatures.length → LevelColoredSlotData h marks children ret //
    (∀ i, LevelSlotSignatureSpec listing markPool childPool fillerPool signatures[i.val] (data i)) ∧
    LevelOrderedSlotColorDisjoint data}

noncomputable def levelFixedSlotTupleRead (listing : FiniteListing V) (h : V) (marks children : V → Prop) (ret : Option V)
    (markPool childPool fillerPool : V → Prop) (signatures : List LevelSlotSignature)
    (tuple : LevelFixedSlotTuple (h := h) (marks := marks) (children := children) (ret := ret)
      listing markPool childPool fillerPool signatures) : Fin signatures.length → LevelColoredSlotData h marks children ret :=
  fun i => tuple.val[i.val]'(by rw [level_fixed_slot_tuple_length listing markPool childPool fillerPool signatures tuple]; exact i.isLt)

theorem level_fixed_slot_tuple_read_spec (listing : FiniteListing V) (h : V) (marks children : V → Prop) (ret : Option V)
    (markPool childPool fillerPool : V → Prop) (signatures : List LevelSlotSignature)
    (tuple : LevelFixedSlotTuple (h := h) (marks := marks) (children := children) (ret := ret)
      listing markPool childPool fillerPool signatures) (i : Fin signatures.length) :
    LevelSlotSignatureSpec listing markPool childPool fillerPool signatures[i.val]
      (levelFixedSlotTupleRead listing h marks children ret markPool childPool fillerPool signatures tuple i) :=
  level_fixed_slot_tuple_index_spec listing markPool childPool fillerPool signatures tuple.val tuple.property i.val i.isLt _

theorem level_fixed_slot_tuple_read_disjoint (listing : FiniteListing V) (h : V) (marks children : V → Prop) (ret : Option V)
    (markPool childPool fillerPool : V → Prop) (signatures : List LevelSlotSignature)
    (tuple : LevelFixedSlotTuple (h := h) (marks := marks) (children := children) (ret := ret)
      listing markPool childPool fillerPool signatures) :
    LevelOrderedSlotColorDisjoint (levelFixedSlotTupleRead listing h marks children ret markPool childPool fillerPool signatures tuple) := by
  have pairwise := level_fixed_slot_tuple_pairwise listing markPool childPool fillerPool signatures tuple.val tuple.property
  have apart (i j : Fin signatures.length) (different : i ≠ j) :
      LevelSlotColorApart (levelFixedSlotTupleRead listing h marks children ret markPool childPool fillerPool signatures tuple i)
        (levelFixedSlotTupleRead listing h marks children ret markPool childPool fillerPool signatures tuple j) := by
    have hi : i.val < tuple.val.length := by rw [level_fixed_slot_tuple_length listing markPool childPool fillerPool signatures tuple]; exact i.isLt
    have hj : j.val < tuple.val.length := by rw [level_fixed_slot_tuple_length listing markPool childPool fillerPool signatures tuple]; exact j.isLt
    by_cases before : i.val < j.val
    · exact pairwise.rel_getElem_of_lt hi hj before
    · have after : j.val < i.val := by
        have values : i.val ≠ j.val := fun same => different (Fin.ext same)
        omega
      exact level_slot_color_apart_symm _ _ (pairwise.rel_getElem_of_lt hj hi after)
  exact ⟨fun i j different => (apart i j different).1,
    fun i j different => (apart i j different).2.1, fun i j different => (apart i j different).2.2⟩

theorem level_fixed_slot_tuple_read_word (listing : FiniteListing V) (h : V) (marks children : V → Prop) (ret : Option V)
    (markPool childPool fillerPool : V → Prop) (signatures : List LevelSlotSignature)
    (tuple : LevelFixedSlotTuple (h := h) (marks := marks) (children := children) (ret := ret)
      listing markPool childPool fillerPool signatures) :
    List.ofFn (levelFixedSlotTupleRead listing h marks children ret markPool childPool fillerPool signatures tuple) = tuple.val := by
  apply List.ext_getElem
  · rw [List.length_ofFn, level_fixed_slot_tuple_length listing markPool childPool fillerPool signatures tuple]
  · intro i first second
    simp only [List.getElem_ofFn, levelFixedSlotTupleRead]

end ReducibleFlow.Formal


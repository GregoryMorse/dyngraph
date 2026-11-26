module
public import LevelFixedSlotArrayFamilies

@[expose] public section

/-! Both representations retain the original indexed slot data. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}

theorem level_ordered_fixed_slot_word_spec (listing : FiniteListing V)
    (markPool childPool fillerPool : V → Prop) (c : Nat) (signatures : Fin c → LevelSlotSignature)
    (data : Fin c → LevelColoredSlotData h marks children ret)
    (fixed : ∀ i, LevelSlotSignatureSpec listing markPool childPool fillerPool (signatures i) (data i))
    (disjoint : LevelOrderedSlotColorDisjoint data) :
    LevelFixedSlotTupleSpec listing markPool childPool fillerPool (List.ofFn signatures) (List.ofFn data) := by
  induction c with
  | zero => simp only [List.ofFn_zero, LevelFixedSlotTupleSpec]
  | succ c ih =>
      rw [List.ofFn_succ, List.ofFn_succ]
      refine ⟨fixed 0, ih (fun i => signatures i.succ) (fun i => data i.succ) (fun i => fixed i.succ) ⟨?_, ?_, ?_⟩, ?_⟩
      · intro i j different v first second
        exact disjoint.1 i.succ j.succ (fun same => different (Fin.succ_inj.mp same)) v first second
      · intro i j different v first second
        exact disjoint.2.1 i.succ j.succ (fun same => different (Fin.succ_inj.mp same)) v first second
      · intro i j different v first second
        exact disjoint.2.2 i.succ j.succ (fun same => different (Fin.succ_inj.mp same)) v first second
      · intro later member
        obtain ⟨i, same⟩ := List.mem_ofFn.mp member
        subst later
        have different : (0 : Fin (c + 1)) ≠ i.succ := by
          intro equal
          have values := congrArg Fin.val equal
          simp only [Fin.val_zero, Fin.val_succ] at values
          omega
        exact ⟨disjoint.1 0 i.succ different, disjoint.2.1 0 i.succ different, disjoint.2.2 0 i.succ different⟩

noncomputable def levelFixedSlotTupleToArray (listing : FiniteListing V) (h : V) (marks children : V → Prop) (ret : Option V)
    (markPool childPool fillerPool : V → Prop) (signatures : List LevelSlotSignature)
    (tuple : LevelFixedSlotTuple (h := h) (marks := marks) (children := children) (ret := ret)
      listing markPool childPool fillerPool signatures) :
    LevelFixedSlotArray listing h marks children ret markPool childPool fillerPool signatures :=
  ⟨levelFixedSlotTupleRead listing h marks children ret markPool childPool fillerPool signatures tuple,
    level_fixed_slot_tuple_read_spec listing h marks children ret markPool childPool fillerPool signatures tuple,
    level_fixed_slot_tuple_read_disjoint listing h marks children ret markPool childPool fillerPool signatures tuple⟩

noncomputable def levelFixedSlotArrayToTuple (listing : FiniteListing V) (h : V) (marks children : V → Prop) (ret : Option V)
    (markPool childPool fillerPool : V → Prop) (signatures : List LevelSlotSignature)
    (array : LevelFixedSlotArray listing h marks children ret markPool childPool fillerPool signatures) :
    LevelFixedSlotTuple (h := h) (marks := marks) (children := children) (ret := ret)
      listing markPool childPool fillerPool signatures := by
  refine ⟨List.ofFn array.val, ?_⟩
  have valid := level_ordered_fixed_slot_word_spec listing markPool childPool fillerPool signatures.length
    (fun i => signatures[i.val]) array.val array.property.1 array.property.2
  simpa only [List.ofFn_getElem] using valid

theorem level_fixed_slot_array_tuple_roundtrip (listing : FiniteListing V) (h : V) (marks children : V → Prop) (ret : Option V)
    (markPool childPool fillerPool : V → Prop) (signatures : List LevelSlotSignature)
    (tuple : LevelFixedSlotTuple (h := h) (marks := marks) (children := children) (ret := ret)
      listing markPool childPool fillerPool signatures) :
    levelFixedSlotArrayToTuple listing h marks children ret markPool childPool fillerPool signatures
      (levelFixedSlotTupleToArray listing h marks children ret markPool childPool fillerPool signatures tuple) = tuple :=
  Subtype.ext (level_fixed_slot_tuple_read_word listing h marks children ret markPool childPool fillerPool signatures tuple)

theorem level_fixed_slot_tuple_array_roundtrip (listing : FiniteListing V) (h : V) (marks children : V → Prop) (ret : Option V)
    (markPool childPool fillerPool : V → Prop) (signatures : List LevelSlotSignature)
    (array : LevelFixedSlotArray listing h marks children ret markPool childPool fillerPool signatures) :
    levelFixedSlotTupleToArray listing h marks children ret markPool childPool fillerPool signatures
      (levelFixedSlotArrayToTuple listing h marks children ret markPool childPool fillerPool signatures array) = array := by
  apply Subtype.ext
  funext i
  change (List.ofFn array.val)[i.val] = array.val i
  simp only [List.getElem_ofFn]

end ReducibleFlow.Formal


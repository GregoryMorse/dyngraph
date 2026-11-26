module
public import LevelSlotActualSignatures

@[expose] public section

/-! Original disjoint ordered arrays inhabit exactly the tuple family
counted by the sequential product, at their actual numerical signatures. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}

theorem level_ordered_actual_slot_tuple_spec (listing : FiniteListing V)
    (colors : LevelSlotColorSpec h marks children ret) (c : Nat)
    (data : Fin c → LevelColoredSlotData h marks children ret) (disjoint : LevelOrderedSlotColorDisjoint data) :
    LevelFixedSlotTupleSpec listing marks children (LevelOrdinaryFiller h marks children ret)
      (List.ofFn (fun i => levelSlotActualSignature listing (data i))) (List.ofFn data) := by
  induction c with
  | zero => simp only [List.ofFn_zero, LevelFixedSlotTupleSpec]
  | succ c ih =>
      rw [List.ofFn_succ, List.ofFn_succ]
      refine ⟨level_slot_actual_signature_spec listing colors (data 0),
        ih (fun i => data i.succ) ⟨?_, ?_, ?_⟩, ?_⟩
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
        exact ⟨disjoint.1 0 i.succ different, disjoint.2.1 0 i.succ different,
          disjoint.2.2 0 i.succ different⟩

noncomputable def levelOrderedActualSlotTuple (listing : FiniteListing V)
    (colors : LevelSlotColorSpec h marks children ret) (c : Nat)
    (data : Fin c → LevelColoredSlotData h marks children ret) (disjoint : LevelOrderedSlotColorDisjoint data) :
    LevelFixedSlotTuple (h := h) (marks := marks) (children := children) (ret := ret)
      listing marks children (LevelOrdinaryFiller h marks children ret)
      (List.ofFn (fun i => levelSlotActualSignature listing (data i))) :=
  ⟨List.ofFn data, level_ordered_actual_slot_tuple_spec listing colors c data disjoint⟩

theorem level_ordered_actual_slot_tuple_data (listing : FiniteListing V)
    (colors : LevelSlotColorSpec h marks children ret) (c : Nat)
    (data : Fin c → LevelColoredSlotData h marks children ret) (disjoint : LevelOrderedSlotColorDisjoint data) :
    (levelOrderedActualSlotTuple listing colors c data disjoint).val = List.ofFn data := rfl

end ReducibleFlow.Formal


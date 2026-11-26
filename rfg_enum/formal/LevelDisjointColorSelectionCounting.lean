module
public import LevelOrderedSlotReturnBudget

@[expose] public section

/-! Both inverse maps for a disjoint union of actual selected labels,
and its exact cardinality. No coverage count is assumed. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {c : Nat}

def LevelSlotColorUsed (selected : Fin c → V → Prop) (v : V) : Prop := ∃ i, selected i v

abbrev LevelSlotColorDomain (selected : Fin c → V → Prop) := Sigma (fun i : Fin c => {v : V // selected i v})

noncomputable def levelSlotColorUnionEncode (selected : Fin c → V → Prop) (v : {v : V // LevelSlotColorUsed selected v}) :
    LevelSlotColorDomain selected :=
  ⟨Classical.choose v.property, ⟨v.val, Classical.choose_spec v.property⟩⟩

def levelSlotColorUnionDecode {selected : Fin c → V → Prop} (v : LevelSlotColorDomain selected) :
    {v : V // LevelSlotColorUsed selected v} := ⟨v.snd.val, v.fst, v.snd.property⟩

theorem level_slot_color_domain_ext {selected : Fin c → V → Prop} {first second : LevelSlotColorDomain selected}
    (index : first.fst = second.fst) (vertex : first.snd.val = second.snd.val) : first = second := by
  obtain ⟨i, a⟩ := first
  obtain ⟨j, b⟩ := second
  change i = j at index
  cases index
  have same : a = b := Subtype.ext vertex
  cases same
  rfl

theorem level_slot_color_union_decode_encode (selected : Fin c → V → Prop) (v : {v : V // LevelSlotColorUsed selected v}) :
    levelSlotColorUnionDecode (levelSlotColorUnionEncode selected v) = v := Subtype.ext rfl

theorem level_slot_color_union_encode_decode (selected : Fin c → V → Prop)
    (disjoint : ∀ i j, i ≠ j → ∀ v, selected i v → ¬ selected j v) (v : LevelSlotColorDomain selected) :
    levelSlotColorUnionEncode selected (levelSlotColorUnionDecode v) = v := by
  open Classical in
  apply level_slot_color_domain_ext
  · apply Classical.byContradiction
    intro different
    exact disjoint _ v.fst different v.snd.val
      (levelSlotColorUnionEncode selected (levelSlotColorUnionDecode v)).snd.property v.snd.property
  · rfl

theorem level_slot_disjoint_color_count (listing : FiniteListing V) (selected : Fin c → V → Prop)
    (disjoint : ∀ i j, i ≠ j → ∀ v, selected i v → ¬ selected j v) :
    selectionSize listing.elements (LevelSlotColorUsed selected) =
      ((finListing c).elements.map (fun i => selectionSize listing.elements (selected i))).sum := by
  let source := subtypeListing listing (LevelSlotColorUsed selected)
  let fibers := fun i : Fin c => subtypeListing listing (selected i)
  let target := sigmaListing (finListing c) fibers
  have moved := cardinality_bijection ⟨source⟩ ⟨target⟩ (levelSlotColorUnionEncode selected) levelSlotColorUnionDecode
    (level_slot_color_union_decode_encode selected) (level_slot_color_union_encode_decode selected disjoint)
  rw [cardinality_from_listing _ source, selection_size_listing, cardinality_sigma (finListing c) (fun i => ⟨fibers i⟩)] at moved
  have counted (i : Fin c) : finiteCardinality ⟨fibers i⟩ = selectionSize listing.elements (selected i) := by
    rw [cardinality_from_listing _ (fibers i), selection_size_listing]
  simpa only [counted] using moved

end ReducibleFlow.Formal


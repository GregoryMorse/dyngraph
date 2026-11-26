module
public import LevelMarkedGraphInteriorKeyTransport
public import SigmaCounting

@[expose] public section

/-! Every covered original color label has exactly one independent cone
owner. The inverse maps preserve labels and all tagged multiplicities. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

abbrev LevelPartialColorDomain (partition : LevelPartialPartition V h) (color : V → Prop) :=
  Sigma (fun c : LevelPartialRoot partition => {a : LevelPartialFiber partition c // color a.val})

theorem level_partial_owner_root_exists (partition : LevelPartialPartition V h) (v : V)
    (assigned : partition.owner v ≠ none) : ∃ c : LevelPartialRoot partition, partition.owner v = some c.val := by
  cases image : partition.owner v with
  | none => exact False.elim (assigned image)
  | some c => exact ⟨⟨c, (partition.assigned v c image).2⟩, rfl⟩

noncomputable def levelPartialColorEncode (partition : LevelPartialPartition V h) (color : V → Prop)
    (covered : ∀ v, color v → partition.owner v ≠ none) (v : {v : V // color v}) :
    LevelPartialColorDomain partition color :=
  let witness := level_partial_owner_root_exists partition v.val (covered v.val v.property)
  ⟨Classical.choose witness, ⟨⟨v.val, Classical.choose_spec witness⟩, v.property⟩⟩

def levelPartialColorDecode {partition : LevelPartialPartition V h} {color : V → Prop}
    (v : LevelPartialColorDomain partition color) : {v : V // color v} := ⟨v.snd.val.val, v.snd.property⟩

theorem level_partial_color_domain_ext {partition : LevelPartialPartition V h} {color : V → Prop}
    {first second : LevelPartialColorDomain partition color} (root : first.fst = second.fst)
    (vertex : first.snd.val.val = second.snd.val.val) : first = second := by
  obtain ⟨c, a⟩ := first
  obtain ⟨d, b⟩ := second
  change c = d at root
  cases root
  have same : a = b := Subtype.ext (Subtype.ext vertex)
  cases same
  rfl

theorem level_partial_color_decode_encode (partition : LevelPartialPartition V h) (color : V → Prop)
    (covered : ∀ v, color v → partition.owner v ≠ none) (v : {v : V // color v}) :
    levelPartialColorDecode (levelPartialColorEncode partition color covered v) = v := Subtype.ext rfl

theorem level_partial_color_encode_decode (partition : LevelPartialPartition V h) (color : V → Prop)
    (covered : ∀ v, color v → partition.owner v ≠ none) (v : LevelPartialColorDomain partition color) :
    levelPartialColorEncode partition color covered (levelPartialColorDecode v) = v := by
  apply level_partial_color_domain_ext
  · exact level_partial_fiber_root_unique partition _ _ v.snd.val.val
      (levelPartialColorEncode partition color covered (levelPartialColorDecode v)).snd.val.property v.snd.val.property
  · rfl

noncomputable def levelPartialColorDomainListing (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (color : V → Prop) : FiniteListing (LevelPartialColorDomain partition color) :=
  sigmaListing (levelPartialRootListing listing partition)
    (fun c => subtypeListing (levelPartialFiberListing listing partition c) (fun a => color a.val))

theorem level_partial_color_conservation (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (color : V → Prop) (covered : ∀ v, color v → partition.owner v ≠ none) :
    selectionSize listing.elements color =
      ((levelPartialRootListing listing partition).elements.map (fun c =>
        selectionSize (levelPartialFiberListing listing partition c).elements (fun a => color a.val))).sum := by
  let source := subtypeListing listing color
  let target := levelPartialColorDomainListing listing partition color
  calc
    selectionSize listing.elements color = finiteCardinality ⟨source⟩ := by
      rw [cardinality_from_listing _ source, selection_size_listing]
    _ = finiteCardinality ⟨target⟩ := cardinality_bijection _ _ (levelPartialColorEncode partition color covered)
      levelPartialColorDecode (level_partial_color_decode_encode partition color covered)
      (level_partial_color_encode_decode partition color covered)
    _ = ((levelPartialRootListing listing partition).elements.map (fun c =>
      finiteCardinality ⟨subtypeListing (levelPartialFiberListing listing partition c) (fun a => color a.val)⟩)).sum :=
      cardinality_sigma (levelPartialRootListing listing partition) _ _
    _ = _ := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro c _
      rw [cardinality_from_listing _ (subtypeListing (levelPartialFiberListing listing partition c) (fun a => color a.val)),
        selection_size_listing]

end ReducibleFlow.Formal


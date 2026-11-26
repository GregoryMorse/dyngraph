module
public import LevelSlotSourceLabelSelections

@[expose] public section

/-! Exact inverse labels for the colors used by an ordered prefix of
distinct actual cone roots. Remaining pools keep original labels. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

open Classical

def LevelPartialPrefixUsed (partition : LevelPartialPartition V h) (prior : List (LevelPartialRoot partition))
    (color : V → Prop) (v : V) : Prop :=
  color v ∧ ∃ c, c ∈ prior ∧ partition.owner v = some c.val

def LevelPartialRemainingColor (partition : LevelPartialPartition V h) (prior : List (LevelPartialRoot partition))
    (color : V → Prop) (v : V) : Prop :=
  color v ∧ ¬ ∃ c, c ∈ prior ∧ partition.owner v = some c.val

abbrev LevelPartialPrefixColorDomain (partition : LevelPartialPartition V h)
    (prior : List (LevelPartialRoot partition)) (color : V → Prop) :=
  Sigma (fun c : {c : LevelPartialRoot partition // c ∈ prior} =>
    {a : LevelPartialFiber partition c.val // color a.val})

noncomputable def levelPartialPrefixRootListing {partition : LevelPartialPartition V h}
    (prior : List (LevelPartialRoot partition)) (nodup : prior.Nodup) :
    FiniteListing {c : LevelPartialRoot partition // c ∈ prior} where
  elements := subtypeVertices (fun c => c ∈ prior) prior
  nodup := subtypeVertices_nodup _ nodup
  complete := subtypeVertices_complete prior (fun _ member => member)

theorem level_partial_prefix_root_listing_values {partition : LevelPartialPartition V h}
    (prior : List (LevelPartialRoot partition)) (nodup : prior.Nodup) :
    (levelPartialPrefixRootListing prior nodup).elements.map Subtype.val = prior := by
  rw [levelPartialPrefixRootListing, subtypeVertices_values]
  exact List.filter_eq_self.mpr (fun _ member => by simp [member])

noncomputable def levelPartialPrefixColorEncode (partition : LevelPartialPartition V h)
    (prior : List (LevelPartialRoot partition)) (color : V → Prop)
    (v : {v : V // LevelPartialPrefixUsed partition prior color v}) :
    LevelPartialPrefixColorDomain partition prior color :=
  let witness := v.property.2
  ⟨⟨Classical.choose witness, (Classical.choose_spec witness).1⟩,
    ⟨⟨v.val, (Classical.choose_spec witness).2⟩, v.property.1⟩⟩

def levelPartialPrefixColorDecode {partition : LevelPartialPartition V h}
    {prior : List (LevelPartialRoot partition)} {color : V → Prop}
    (v : LevelPartialPrefixColorDomain partition prior color) :
    {v : V // LevelPartialPrefixUsed partition prior color v} :=
  ⟨v.snd.val.val, v.snd.property, v.fst.val, v.fst.property, v.snd.val.property⟩

theorem level_partial_prefix_color_domain_ext {partition : LevelPartialPartition V h}
    {prior : List (LevelPartialRoot partition)} {color : V → Prop}
    {first second : LevelPartialPrefixColorDomain partition prior color}
    (root : first.fst = second.fst) (vertex : first.snd.val.val = second.snd.val.val) : first = second := by
  obtain ⟨c, a⟩ := first
  obtain ⟨d, b⟩ := second
  change c = d at root
  cases root
  have same : a = b := Subtype.ext (Subtype.ext vertex)
  cases same
  rfl

theorem level_partial_prefix_color_decode_encode (partition : LevelPartialPartition V h)
    (prior : List (LevelPartialRoot partition)) (color : V → Prop)
    (v : {v : V // LevelPartialPrefixUsed partition prior color v}) :
    levelPartialPrefixColorDecode (levelPartialPrefixColorEncode partition prior color v) = v := Subtype.ext rfl

theorem level_partial_prefix_color_encode_decode (partition : LevelPartialPartition V h)
    (prior : List (LevelPartialRoot partition)) (color : V → Prop)
    (v : LevelPartialPrefixColorDomain partition prior color) :
    levelPartialPrefixColorEncode partition prior color (levelPartialPrefixColorDecode v) = v := by
  apply level_partial_prefix_color_domain_ext
  · apply Subtype.ext
    exact level_partial_fiber_root_unique partition _ _ v.snd.val.val
      (levelPartialPrefixColorEncode partition prior color (levelPartialPrefixColorDecode v)).snd.val.property v.snd.val.property
  · rfl

theorem level_partial_prefix_used_color_count (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (prior : List (LevelPartialRoot partition)) (nodup : prior.Nodup) (color : V → Prop) :
    selectionSize listing.elements (LevelPartialPrefixUsed partition prior color) =
    (prior.map (fun c => selectionSize (levelPartialFiberListing listing partition c).elements (fun a => color a.val))).sum := by
  let roots := levelPartialPrefixRootListing prior nodup
  let fibers := fun c : {c : LevelPartialRoot partition // c ∈ prior} =>
    subtypeListing (levelPartialFiberListing listing partition c.val) (fun a => color a.val)
  let source := subtypeListing listing (LevelPartialPrefixUsed partition prior color)
  let target := sigmaListing roots fibers
  have moved := cardinality_bijection ⟨source⟩ ⟨target⟩ (levelPartialPrefixColorEncode partition prior color)
    levelPartialPrefixColorDecode (level_partial_prefix_color_decode_encode partition prior color)
    (level_partial_prefix_color_encode_decode partition prior color)
  rw [cardinality_from_listing _ source, selection_size_listing,
    cardinality_sigma roots (fun c => ⟨fibers c⟩)] at moved
  have fiberCount (c : {c : LevelPartialRoot partition // c ∈ prior}) :
      finiteCardinality ⟨fibers c⟩ =
      selectionSize (levelPartialFiberListing listing partition c.val).elements (fun a => color a.val) := by
    rw [cardinality_from_listing _ (fibers c), selection_size_listing]
  simp only [fiberCount] at moved
  have values := congrArg (fun cs =>
    (cs.map (fun c => selectionSize (levelPartialFiberListing listing partition c).elements (fun a => color a.val))).sum)
    (level_partial_prefix_root_listing_values prior nodup)
  rw [List.map_map] at values
  exact moved.trans values

theorem level_partial_remaining_color_budget (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (prior : List (LevelPartialRoot partition)) (nodup : prior.Nodup) (color : V → Prop) :
    selectionSize listing.elements (LevelPartialRemainingColor partition prior color) =
    selectionSize listing.elements color -
    (prior.map (fun c => selectionSize (levelPartialFiberListing listing partition c).elements (fun a => color a.val))).sum := by
  have split := selection_size_test_partition listing.elements color
    (fun v => ∃ c, c ∈ prior ∧ partition.owner v = some c.val)
  have remaining : (fun v => (¬ ∃ c, c ∈ prior ∧ partition.owner v = some c.val) ∧ color v) =
      LevelPartialRemainingColor partition prior color := by
    funext v
    exact propext And.comm
  have used : (fun v => (∃ c, c ∈ prior ∧ partition.owner v = some c.val) ∧ color v) =
      LevelPartialPrefixUsed partition prior color := by
    funext v
    exact propext And.comm
  rw [remaining, used, level_partial_prefix_used_color_count listing partition prior nodup color] at split
  omega

end ReducibleFlow.Formal


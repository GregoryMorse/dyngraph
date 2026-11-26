module
public import WeightedPiSums
public import WeightedRowCapacities
public import TaggedPredicateCounting

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {C : Type w}

theorem filtered_weighted_product (labels : List A) (P : A → Prop)
    [DecidablePred P] (weight : A → Nat) :
    ((labels.filter (fun a => decide (P a))).map weight).prod =
      (labels.map (fun a => if P a then weight a else 1)).prod := by
  induction labels with
  | nil => rfl
  | cons a labels ih => by_cases selected : P a <;> simp [selected, ih]

theorem weighted_subtype_product (listing : FiniteListing A) (P : A → Prop)
    [DecidablePred P] (weight : A → Nat) :
    ((subtypeListing listing P).elements.map (fun a => weight a.val)).prod =
      (listing.elements.map (fun a => if P a then weight a else 1)).prod := by
  classical
  change ((uniqueList (subtypeVertices P listing.elements)).map (fun a => weight a.val)).prod = _
  rw [uniqueList_eq_of_nodup (subtypeVertices_nodup P listing.nodup)]
  have mapped := congrArg (fun labels => (labels.map weight).prod)
    (subtypeVertices_values P listing.elements)
  rw [List.map_map] at mapped
  exact mapped.trans (filtered_weighted_product listing.elements P weight)

theorem product_group_by_fibers (listing : FiniteListing A) (classes : FiniteListing C)
    (tag : A → C) (weight : A → Nat) :
    (listing.elements.map weight).prod =
      (classes.elements.map (fun c =>
        ((tagFiberListing listing tag c).elements.map (fun a => weight a.val)).prod)).prod := by
  classical
  have single : ∀ a, (classes.elements.map (fun c => if tag a = c then weight a else 1)).prod = weight a := by
    intro a
    have terms : (fun c => if tag a = c then weight a else 1) =
        (fun c => if c = tag a then weight a else 1) := by
      funext c
      by_cases same : tag a = c <;> simp [same, Ne.symm]
    rw [terms]
    exact product_map_single classes.nodup _ (classes.complete _) _
  calc
    (listing.elements.map weight).prod =
        (listing.elements.map (fun a =>
          (classes.elements.map (fun c => if tag a = c then weight a else 1)).prod)).prod :=
      congrArg List.prod (List.map_congr_left (fun a _ => (single a).symm))
    _ = (classes.elements.map (fun c =>
        (listing.elements.map (fun a => if tag a = c then weight a else 1)).prod)).prod :=
      product_map_exchange _ _ _
    _ = _ := by
      apply congrArg List.prod
      apply List.map_congr_left
      intro c _
      exact (weighted_subtype_product listing (fun a => tag a = c) weight).symm

theorem predicate_capacity_sum (listing : FiniteListing A) (capacity : A → Nat) :
    ((predicateListing listing.elements listing.complete).elements.map
      (selectedSourceWeight listing.elements capacity)).sum =
      (listing.elements.map (fun a => 1 + capacity a)).prod := by
  change ((uniqueList (predicateCandidates listing.elements)).map _).sum = _
  rw [uniqueList_eq_of_nodup (predicateCandidates_nodup listing.nodup)]
  exact source_subset_capacity listing.nodup capacity

theorem selection_nonempty_iff (listing : FiniteListing A) (bits : A → Prop) :
    (∃ a, bits a) ↔ selectionSize listing.elements bits ≠ 0 := by
  classical
  constructor
  · intro ⟨a, chosen⟩ zero
    exact selection_size_zero_no_member zero (listing.complete a) chosen
  · intro positive
    apply Classical.byContradiction
    intro empty
    have same : bits = fun _ => False := by
      funext a
      apply propext
      exact ⟨fun chosen => empty ⟨a, chosen⟩, False.elim⟩
    apply positive
    simp [same, selectionSize]

theorem nonempty_predicate_capacity_sum (listing : FiniteListing A) (capacity : A → Nat) :
    ((nonemptyPredicateListing listing).elements.map
      (fun bits => selectedSourceWeight listing.elements capacity bits.val)).sum =
      (listing.elements.map (fun a => 1 + capacity a)).prod - 1 := by
  classical
  rw [nonemptyPredicateListing, weighted_subtype_sum]
  change ((uniqueList (predicateCandidates listing.elements)).map _).sum = _
  rw [uniqueList_eq_of_nodup (predicateCandidates_nodup listing.nodup)]
  have terms : ∀ bits : A → Prop,
      (if ∃ a, bits a then selectedSourceWeight listing.elements capacity bits else 0) =
        (if selectionSize listing.elements bits = 0 then 0 else
          selectedSourceWeight listing.elements capacity bits) := by
    intro bits
    rw [propext (selection_nonempty_iff listing bits)]
    by_cases zero : selectionSize listing.elements bits = 0 <;> simp [zero]
  rw [show ((predicateCandidates listing.elements).map (fun bits =>
      if ∃ a, bits a then selectedSourceWeight listing.elements capacity bits else 0)).sum =
      ((predicateCandidates listing.elements).map (fun bits =>
        if selectionSize listing.elements bits = 0 then 0 else
          selectedSourceWeight listing.elements capacity bits)).sum
      from congrArg List.sum (List.map_congr_left (fun bits _ => terms bits))]
  exact nonempty_source_subset_capacity listing.nodup capacity

noncomputable def tagBitWeight (listing : FiniteListing A) (tag : A → C)
    (capacity : A → Nat) {required : C → Prop} (c : C) (bits : TagBits tag required c) : Nat :=
  selectedSourceWeight (tagFiberListing listing tag c).elements (fun a => capacity a.val) bits.val

theorem tag_bit_capacity_sum (listing : FiniteListing A) (tag : A → C)
    (capacity : A → Nat) (required : C → Prop) [DecidablePred required] (c : C) :
    ((tagBitsListing listing tag required c).elements.map (tagBitWeight listing tag capacity c)).sum =
      if required c then
        ((tagFiberListing listing tag c).elements.map (fun a => 1 + capacity a.val)).prod - 1
      else ((tagFiberListing listing tag c).elements.map (fun a => 1 + capacity a.val)).prod := by
  classical
  let fiber := tagFiberListing listing tag c
  by_cases needed : required c
  · rw [if_pos needed]
    let iso : LabelIso (TagBits tag required c) {bits : TagFiber tag c → Prop // ∃ a, bits a} :=
      ⟨fun bits => ⟨bits.val, bits.property needed⟩,
        fun bits => ⟨bits.val, fun _ => bits.property⟩, fun _ => rfl, fun _ => rfl⟩
    rw [weighted_sum_relabel (tagBitsListing listing tag required c) (nonemptyPredicateListing fiber)
      iso (tagBitWeight listing tag capacity c)
      (fun bits => selectedSourceWeight fiber.elements (fun a => capacity a.val) bits.val) (fun _ => rfl)]
    exact nonempty_predicate_capacity_sum fiber _
  · rw [if_neg needed]
    let iso : LabelIso (TagBits tag required c) (TagFiber tag c → Prop) :=
      ⟨Subtype.val, fun bits => ⟨bits, fun impossible => False.elim (needed impossible)⟩,
        fun _ => rfl, fun _ => rfl⟩
    rw [weighted_sum_relabel (tagBitsListing listing tag required c)
      (predicateListing fiber.elements fiber.complete) iso (tagBitWeight listing tag capacity c)
      (selectedSourceWeight fiber.elements (fun a => capacity a.val)) (fun _ => rfl)]
    exact predicate_capacity_sum fiber _

theorem split_tag_bit_weight (listing : FiniteListing A) (classes : FiniteListing C)
    (tag : A → C) (capacity : A → Nat) {required : C → Prop} (bits : CoverTagBits tag required) :
    selectedSourceWeight listing.elements capacity bits.val =
      (classes.elements.map (fun c => tagBitWeight listing tag capacity c (splitTagBits bits c))).prod := by
  classical
  exact product_group_by_fibers listing classes tag (fun a => if bits.val a then capacity a else 1)

theorem cover_tag_bit_capacity_sum (listing : FiniteListing A) (classes : FiniteListing C)
    (tag : A → C) (capacity : A → Nat) (required : C → Prop) [DecidablePred required] :
    ((coverTagBitsListing listing tag required).elements.map
      (fun bits => selectedSourceWeight listing.elements capacity bits.val)).sum =
      (classes.elements.map (fun c => if required c then
        ((tagFiberListing listing tag c).elements.map (fun a => 1 + capacity a.val)).prod - 1
        else ((tagFiberListing listing tag c).elements.map (fun a => 1 + capacity a.val)).prod)).prod := by
  classical
  let fibers := tagBitsListing listing tag required
  let choices := generalPiListing classes fibers
  let iso : LabelIso (CoverTagBits tag required) (∀ c, TagBits tag required c) :=
    ⟨splitTagBits, joinTagBits, join_split_tag_bits, split_join_tag_bits⟩
  rw [weighted_sum_relabel (coverTagBitsListing listing tag required) choices iso
    (fun bits => selectedSourceWeight listing.elements capacity bits.val)
    (fun f => (classes.elements.map (fun c => tagBitWeight listing tag capacity c (f c))).prod)
    (fun bits => split_tag_bit_weight listing classes tag capacity bits),
    weighted_pi_sum_general]
  exact congrArg List.prod (List.map_congr_left (fun c _ => tag_bit_capacity_sum listing tag capacity required c))

end ReducibleFlow.Formal


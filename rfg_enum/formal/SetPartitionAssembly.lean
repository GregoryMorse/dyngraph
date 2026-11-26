module
public import FocusForestSpecies
public import AnchorListStates
public import EmptyMassAssembly

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

noncomputable def setPartitionWeight (vertices : FiniteListing V) (content : Nat → Nat)
    (partition : Setoid V) : Nat :=
  ((quotientListing vertices partition).elements.map (fun block =>
    content (partitionBlockListing vertices partition block).elements.length)).prod

noncomputable def setPartitionSum (vertices : FiniteListing V) (content : Nat → Nat) : Nat :=
  ((unrootedPartitionListing vertices).elements.map (setPartitionWeight vertices content)).sum

noncomputable def SetPartitionNumber (content : Nat → Nat) (n : Nat) : Nat :=
  setPartitionSum (finListing n) content

theorem set_partition_weight_relabel (source : FiniteListing V) (target : FiniteListing W)
    (iso : LabelIso V W) (content : Nat → Nat) (partition : Setoid V) :
    setPartitionWeight source content partition =
      setPartitionWeight target content (relabelSetoid iso partition) := by
  apply weighted_product_relabel _ _ (unrootedQuotientLabels iso partition)
  intro block
  apply congrArg content
  exact bijection_listing_length _ _ (unrootedBlockLabels iso partition block).forward
    (unrootedBlockLabels iso partition block).backward
    (unrootedBlockLabels iso partition block).left_inverse (unrootedBlockLabels iso partition block).right_inverse

theorem set_partition_sum_relabel (source : FiniteListing V) (target : FiniteListing W)
    (iso : LabelIso V W) (content : Nat → Nat) :
    setPartitionSum source content = setPartitionSum target content :=
  weighted_sum_relabel (unrootedPartitionListing source) (unrootedPartitionListing target)
    (unrootedSetoidLabels iso) (setPartitionWeight source content) (setPartitionWeight target content)
    (set_partition_weight_relabel source target iso content)

theorem set_partition_count_by_size (vertices : FiniteListing V) (content : Nat → Nat) :
    setPartitionSum vertices content = SetPartitionNumber content vertices.elements.length :=
  set_partition_sum_relabel vertices (finListing vertices.elements.length)
    (listingLabelIso vertices) content

theorem set_partition_empty (vertices : FiniteListing V) (empty : ∀ v : V, False) (content : Nat → Nat) :
    setPartitionSum vertices content = 1 := by
  let partition : Setoid V := ⟨fun _ _ => True, ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩⟩
  have unique : ∀ other : Setoid V, other = partition := by
    intro other
    apply partition_ext
    intro v _
    exact False.elim (empty v)
  have partitions := finite_listing_unique (unrootedPartitionListing vertices) partition unique
  have blocks := finite_listing_empty (quotientListing vertices partition) (empty_setoid_quotient empty partition)
  unfold setPartitionSum setPartitionWeight
  rw [partitions]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [blocks]
  rfl

theorem set_partition_number_zero (content : Nat → Nat) : SetPartitionNumber content 0 = 1 :=
  set_partition_empty (finListing 0) (fun v => Fin.elim0 v) content

theorem set_partition_anchor_factor {anchor : V} (vertices : FiniteListing V)
    (content : Nat → Nat) (data : UnrootedAnchorPartitionData V anchor) :
    setPartitionWeight vertices content (joinUnrootedAnchorPartition data) =
      content (subtypeListing vertices data.fst.val).elements.length *
        setPartitionWeight (subtypeListing vertices (fun v => ¬ data.fst.val v)) content data.snd := by
  let rest := subtypeListing vertices (fun v => ¬ data.fst.val v)
  let factor : Sum Unit (Quotient data.snd) → Nat := fun block => match block with
    | .inl _ => content (subtypeListing vertices data.fst.val).elements.length
    | .inr block => content (partitionBlockListing rest data.snd block).elements.length
  have moved := weighted_product_relabel
    (sumListing unitListing (quotientListing rest data.snd))
    (quotientListing vertices (joinUnrootedAnchorPartition data)) (anchorQuotientLabels data).symm
    factor (fun block => content
      (partitionBlockListing vertices (joinUnrootedAnchorPartition data) block).elements.length) (by
      intro block
      cases block with
      | inl unit =>
        cases unit
        exact congrArg content (bijection_listing_length
          (partitionBlockListing vertices (joinUnrootedAnchorPartition data) (Quotient.mk _ anchor))
          (subtypeListing vertices data.fst.val) (anchorBlockFiberLabels data).forward
          (anchorBlockFiberLabels data).backward (anchorBlockFiberLabels data).left_inverse
          (anchorBlockFiberLabels data).right_inverse).symm
      | inr block =>
        exact congrArg content (bijection_listing_length
          (partitionBlockListing rest data.snd block)
          (partitionBlockListing vertices (joinUnrootedAnchorPartition data) (anchorComplementQuotient data block))
          (anchorComplementFiberLabels data block).forward (anchorComplementFiberLabels data block).backward
          (anchorComplementFiberLabels data block).left_inverse (anchorComplementFiberLabels data block).right_inverse))
  symm
  simpa only [sumListing, unitListing, List.map_append, List.map_map, List.map_cons,
    List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, Nat.mul_one, factor,
    Function.comp_def, setPartitionWeight, rest] using moved

theorem set_partition_anchor_recurrence (vertices : FiniteListing V) (anchor : V) (content : Nat → Nat) :
    setPartitionSum vertices content =
      ((unrootedAnchorBlockListing vertices anchor).elements.map (fun block =>
        content (subtypeListing vertices block.val).elements.length *
          setPartitionSum (subtypeListing vertices (fun v => ¬ block.val v)) content)).sum := by
  have moved := weighted_sum_relabel (unrootedPartitionListing vertices)
    (unrootedAnchorPartitionListing vertices anchor) (unrootedAnchorPartitionLabels V anchor)
    (setPartitionWeight vertices content)
    (fun data => setPartitionWeight vertices content (joinUnrootedAnchorPartition data))
    (fun partition => congrArg (setPartitionWeight vertices content) (join_split_unrooted_anchor anchor partition).symm)
  refine moved.trans ?_
  unfold unrootedAnchorPartitionListing
  rw [weighted_sigma_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro block _
  have factors := congrArg List.sum (List.map_congr_left
    (l := (unrootedPartitionListing (subtypeListing vertices (fun v => ¬ block.val v))).elements)
    (fun partition _ => set_partition_anchor_factor vertices content ⟨block, partition⟩))
  exact factors.trans (sum_map_mul_left_nat
    (unrootedPartitionListing (subtypeListing vertices (fun v => ¬ block.val v))).elements
    (content (subtypeListing vertices block.val).elements.length)
    (setPartitionWeight (subtypeListing vertices (fun v => ¬ block.val v)) content))

theorem sum_anchor_selected_size (vertices : FiniteListing V) (selected : V → Prop) :
    (subtypeListing (sumListing unitListing vertices) (sumAnchorBlock selected).val).elements.length =
      1 + (subtypeListing vertices selected).elements.length := by
  have size := bijection_listing_length
    (subtypeListing (sumListing unitListing vertices) (sumAnchorBlock selected).val)
    (sumListing unitListing (subtypeListing vertices selected)) (sumAnchorSelectedLabels selected).forward
    (sumAnchorSelectedLabels selected).backward (sumAnchorSelectedLabels selected).left_inverse
    (sumAnchorSelectedLabels selected).right_inverse
  simpa only [sumListing, unitListing, List.length_append, List.length_map, List.length_cons,
    List.length_nil] using size

theorem set_partition_sum_unit_recurrence (vertices : FiniteListing V) (content : Nat → Nat) :
    setPartitionSum (sumListing unitListing vertices) content =
      ((predicateListing vertices.elements vertices.complete).elements.map (fun selected =>
        content (1 + (subtypeListing vertices selected).elements.length) *
          setPartitionSum (subtypeListing vertices (fun v => ¬ selected v)) content)).sum := by
  rw [set_partition_anchor_recurrence _ (Sum.inl ())]
  have moved := weighted_sum_relabel (predicateListing vertices.elements vertices.complete)
    (unrootedAnchorBlockListing (sumListing unitListing vertices) (Sum.inl ())) (sumAnchorBlockLabels V).symm
    (fun selected => content (1 + (subtypeListing vertices selected).elements.length) *
      setPartitionSum (subtypeListing vertices (fun v => ¬ selected v)) content)
    (fun block => content (subtypeListing (sumListing unitListing vertices) block.val).elements.length *
      setPartitionSum (subtypeListing (sumListing unitListing vertices) (fun v => ¬ block.val v)) content) (by
      intro selected
      change _ = content (subtypeListing (sumListing unitListing vertices) (sumAnchorBlock selected).val).elements.length *
        setPartitionSum (subtypeListing (sumListing unitListing vertices)
          (fun v => ¬ (sumAnchorBlock selected).val v)) content
      rw [sum_anchor_selected_size]
      exact congrArg (fun count => content (1 + (subtypeListing vertices selected).elements.length) * count)
        (set_partition_sum_relabel (subtypeListing vertices (fun v => ¬ selected v))
          (subtypeListing (sumListing unitListing vertices) (fun v => ¬ (sumAnchorBlock selected).val v))
          (sumAnchorComplementLabels selected).symm content))
  exact moved.symm

/-- A directly proved species bridge: the actual forest count is the
unordered assembly of the actual rooted-tree block content. -/
theorem focus_forest_set_partition_number (n : Nat) :
    FocusTopNumber n = SetPartitionNumber FocusTreeNumber n := by
  cases n with
  | zero => rw [focus_top_number_zero, set_partition_number_zero]
  | succ n => exact focus_assembly_unrooted_tree_sum (finListing (n + 1)) ⟨0, by omega⟩

end ReducibleFlow.Formal


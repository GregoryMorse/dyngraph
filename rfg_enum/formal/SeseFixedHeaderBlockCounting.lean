module
public import SeseIndependentCellFactors
public import GraphRelabeling

@[expose] public section

/-! Header choices for the literal manuscript block family. A fixed-header
block retains its actual internal graph and exit; relabeling proves that
each header contributes equally, before any division is made. -/
namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

noncomputable def seseFixedHeaderBlockListing (vertices : FiniteListing V) (h : V) :
    FiniteListing (SeseFixedHeaderBlock V h) :=
  subtypeListing (productListing (relationListing vertices.elements vertices.complete) vertices) _

def seseAttachReturnIso (labels : LabelIso V W) (relation : V → V → Prop) (exit h : V) :
    GraphIso (attachReturn relation exit h)
      (attachReturn (transportedRelation labels relation) (labels.forward exit) (labels.forward h)) where
  forward := Option.map labels.forward
  backward := Option.map labels.backward
  left_inverse := by
    intro x
    cases x with
    | none => rfl
    | some x => exact congrArg some (labels.left_inverse x)
  right_inverse := by
    intro x
    cases x with
    | none => rfl
    | some x => exact congrArg some (labels.right_inverse x)
  edge_iff := by
    intro a b
    cases a with
    | none =>
      cases b with
      | none => exact Iff.rfl
      | some b => exact ⟨congrArg labels.forward, label_iso_injective labels⟩
    | some a =>
      cases b with
      | none => exact ⟨congrArg labels.forward, label_iso_injective labels⟩
      | some b =>
        change relation a b ↔ relation (labels.backward (labels.forward a)) (labels.backward (labels.forward b))
        rw [labels.left_inverse, labels.left_inverse]

noncomputable def transportSeseFixedHeaderBlock {h : V} {j : W} (labels : LabelIso V W)
    (target : FiniteListing W) (roots : labels.forward h = j)
    (block : SeseFixedHeaderBlock V h) : SeseFixedHeaderBlock W j := by
  let relation := transportedRelation labels block.val.1
  let augmented := seseAttachReturnIso labels block.val.1 block.val.2 h
  have strong : Strong relation := graph_iso_strong (transportedRelationIso labels block.val.1) block.property.2.1
  refine ⟨(relation, labels.forward block.val.2), (fun x => block.property.1 (labels.backward x)), strong, ?_⟩
  intro root
  have valid := iso_hu augmented (collapse_hu (block.property.2.2 (augmented.backward root)))
  rw [augmented.right_inverse] at valid
  have hu : HUreducible (attachReturn relation (labels.forward block.val.2) j) root := by
    exact roots ▸ valid
  exact (finite_collapse_iff_hu (attachReturnVertices target.elements)
    (attach_return_vertices_complete target.elements target.complete)
    (attach_return_strong (u := labels.forward block.val.2) (h := j) strong root)).mpr hu

theorem sese_fixed_header_transport_roundtrip {h : V} {j : W} (labels : LabelIso V W)
    (source : FiniteListing V) (target : FiniteListing W) (roots : labels.forward h = j)
    (block : SeseFixedHeaderBlock V h) :
    transportSeseFixedHeaderBlock labels.symm source (label_iso_backward_root labels roots)
      (transportSeseFixedHeaderBlock labels target roots block) = block := by
  apply Subtype.ext
  exact Prod.ext (transported_relation_roundtrip labels block.val.1) (labels.left_inverse block.val.2)

theorem sese_fixed_header_count_relabel {h : V} {j : W} (source : FiniteListing V)
    (target : FiniteListing W) (labels : LabelIso V W) (roots : labels.forward h = j) :
    finiteCardinality ⟨seseFixedHeaderBlockListing source h⟩ =
      finiteCardinality ⟨seseFixedHeaderBlockListing target j⟩ := by
  apply cardinality_bijection _ _ (transportSeseFixedHeaderBlock labels target roots)
    (transportSeseFixedHeaderBlock labels.symm source (label_iso_backward_root labels roots))
  · exact sese_fixed_header_transport_roundtrip labels source target roots
  · intro block
    apply Subtype.ext
    exact Prod.ext (transported_relation_roundtrip labels.symm block.val.1) (labels.right_inverse block.val.2)

theorem sese_fixed_header_count_root_independent (vertices : FiniteListing V) (h j : V) :
    finiteCardinality ⟨seseFixedHeaderBlockListing vertices h⟩ =
      finiteCardinality ⟨seseFixedHeaderBlockListing vertices j⟩ :=
  sese_fixed_header_count_relabel vertices vertices (swapLabelIso h j) (swap_labels_first h j)

def splitSeseBlockHeader (block : SeseBlockStructure V) :
    Sigma (fun h : V => SeseFixedHeaderBlock V h) :=
  ⟨block.val.2.1, ⟨(block.val.1, block.val.2.2), block.property⟩⟩

def joinSeseBlockHeader (block : Sigma (fun h : V => SeseFixedHeaderBlock V h)) :
    SeseBlockStructure V :=
  ⟨(block.snd.val.1, (block.fst, block.snd.val.2)), block.snd.property⟩

theorem sese_block_header_join_split (block : SeseBlockStructure V) :
    joinSeseBlockHeader (splitSeseBlockHeader block) = block := Subtype.ext rfl

theorem sese_block_header_split_join (block : Sigma (fun h : V => SeseFixedHeaderBlock V h)) :
    splitSeseBlockHeader (joinSeseBlockHeader block) = block := by
  cases block
  rfl

theorem sese_block_header_choice_count (vertices : FiniteListing V) (h : V) :
    finiteCardinality ⟨seseBlockStructureListing vertices⟩ =
      vertices.elements.length * finiteCardinality ⟨seseFixedHeaderBlockListing vertices h⟩ := by
  let choices := sigmaListing vertices (seseFixedHeaderBlockListing vertices)
  rw [cardinality_bijection _ ⟨choices⟩ splitSeseBlockHeader joinSeseBlockHeader
    sese_block_header_join_split sese_block_header_split_join,
    cardinality_sigma vertices (fun root => ⟨seseFixedHeaderBlockListing vertices root⟩) ⟨choices⟩]
  have weights : (fun root => finiteCardinality ⟨seseFixedHeaderBlockListing vertices root⟩) =
      (fun _ : V => finiteCardinality ⟨seseFixedHeaderBlockListing vertices h⟩) :=
    funext (fun root => sese_fixed_header_count_root_independent vertices root h)
  rw [weights]
  exact sum_map_constant _ _

noncomputable def SeseFixedHeaderNumber : Nat → Nat
  | 0 => 0
  | n + 1 => finiteCardinality ⟨seseFixedHeaderBlockListing (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩⟩

theorem sese_fixed_header_count_by_size (vertices : FiniteListing V) (h : V) :
    finiteCardinality ⟨seseFixedHeaderBlockListing vertices h⟩ =
      SeseFixedHeaderNumber vertices.elements.length := by
  have positive := finite_listing_positive vertices h
  obtain ⟨n, size⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  rw [size]
  exact sese_fixed_header_count_relabel vertices (finListing (n + 1))
    (equalSizeRootedLabelIso vertices (finListing (n + 1)) (by rw [fin_listing_length]; exact size)
      h ⟨0, Nat.zero_lt_succ n⟩)
    (equal_size_rooted_labels vertices (finListing (n + 1)) (by rw [fin_listing_length]; exact size))

theorem sese_block_number_header_factor (n : Nat) :
    SeseBlockNumber n = n * SeseFixedHeaderNumber n := by
  cases n with
  | zero =>
    rw [Nat.zero_mul]
    exact cardinality_empty _ (fun block => Fin.elim0 block.val.2.1)
  | succ n =>
    simpa only [SeseBlockNumber, SeseFixedHeaderNumber, fin_listing_length] using
      sese_block_header_choice_count (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩

theorem sese_block_number_header_divisibility (n : Nat) : n ∣ SeseBlockNumber n :=
  ⟨SeseFixedHeaderNumber n, sese_block_number_header_factor n⟩

theorem sese_block_number_fixed_header_quotient (n : Nat) (positive : 0 < n) :
    SeseBlockNumber n / n = SeseFixedHeaderNumber n := by
  rw [sese_block_number_header_factor, Nat.mul_comm]
  exact Nat.mul_div_cancel _ positive

end ReducibleFlow.Formal


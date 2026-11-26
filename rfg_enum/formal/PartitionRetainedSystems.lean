module
public import PartitionRootAggregation

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

abbrev PartitionRetainedSystem (partition : Setoid V) :=
  ∀ block : Quotient partition, PartitionBlock partition block → Prop

def globalRetainedToBlocks (partition : Setoid V) (allowed : V → Prop) :
    PartitionRetainedSystem partition := fun _block v => allowed v.val

def blockRetainedToGlobal (partition : Setoid V) (system : PartitionRetainedSystem partition) :
    V → Prop := fun v => system (Quotient.mk partition v) ⟨v, rfl⟩

theorem block_retained_global_inverse (partition : Setoid V) (allowed : V → Prop) :
    blockRetainedToGlobal partition (globalRetainedToBlocks partition allowed) = allowed := rfl

theorem global_retained_block_inverse (partition : Setoid V) (system : PartitionRetainedSystem partition) :
    globalRetainedToBlocks partition (blockRetainedToGlobal partition system) = system := by
  funext block v
  rcases v with ⟨v, same⟩
  subst block
  rfl

def partitionRetainedSystemLabels (partition : Setoid V) :
    LabelIso (V → Prop) (PartitionRetainedSystem partition) :=
  ⟨globalRetainedToBlocks partition, blockRetainedToGlobal partition,
    block_retained_global_inverse partition, global_retained_block_inverse partition⟩

noncomputable def partitionRetainedSystemListing (vertices : FiniteListing V) (partition : Setoid V) :
    FiniteListing (PartitionRetainedSystem partition) :=
  generalPiListing (quotientListing vertices partition) (fun block =>
    predicateListing (partitionBlockListing vertices partition block).elements
      (partitionBlockListing vertices partition block).complete)

theorem partition_retained_system_sum (vertices : FiniteListing V) (partition : Setoid V)
    (weight : (V → Prop) → Int) :
    ((predicateListing vertices.elements vertices.complete).elements.map weight).sum =
      ((partitionRetainedSystemListing vertices partition).elements.map (fun system =>
        weight (blockRetainedToGlobal partition system))).sum :=
  weighted_sum_relabel_integer _ _ (partitionRetainedSystemLabels partition) _ _ (fun _ => rfl)

def vertexBlockLabels (partition : Setoid V) :
    LabelIso V (Sigma (fun block => PartitionBlock partition block)) where
  forward v := ⟨Quotient.mk partition v, ⟨v, rfl⟩⟩
  backward choice := choice.snd.val
  left_inverse _ := rfl
  right_inverse choice := by
    rcases choice with ⟨block, ⟨v, same⟩⟩
    subst block
    rfl

theorem partition_vertex_sum (vertices : FiniteListing V) (partition : Setoid V) (weight : V → Nat) :
    (vertices.elements.map weight).sum =
      ((quotientListing vertices partition).elements.map (fun block =>
        ((partitionBlockListing vertices partition block).elements.map (fun v => weight v.val)).sum)).sum := by
  have transported := weighted_sum_relabel vertices
    (sigmaListing (quotientListing vertices partition) (partitionBlockListing vertices partition))
    (vertexBlockLabels partition) weight (fun choice => weight choice.snd.val) (fun _ => rfl)
  exact transported.trans (weighted_sigma_sum (quotientListing vertices partition)
    (partitionBlockListing vertices partition) (fun choice => weight choice.snd.val))

theorem complement_size_indicator_sum (vertices : FiniteListing V) (allowed : V → Prop) :
    (vertices.elements.map (fun v => if allowed v then 0 else 1)).sum =
      vertices.elements.length - selectionSize vertices.elements allowed := by
  have split := forest_root_count_split vertices allowed
  rw [selection_size_listing vertices allowed] at split
  have indicator := weighted_subtype_sum vertices (fun v => ¬ allowed v) (fun _ => 1)
  have mask : (fun v : V => if ¬ allowed v then 1 else 0) =
      (fun v => if allowed v then 0 else 1) := by
    funext v
    by_cases member : allowed v <;> simp only [member, not_true_eq_false, not_false_eq_true, if_true, if_false]
  rw [mask, sum_map_constant, Nat.mul_one] at indicator
  exact indicator.symm.trans (by omega)

theorem partition_excluded_size_sum (vertices : FiniteListing V) (partition : Setoid V)
    (allowed : V → Prop) :
    vertices.elements.length - selectionSize vertices.elements allowed =
      ((quotientListing vertices partition).elements.map (fun block =>
        (partitionBlockListing vertices partition block).elements.length -
          selectionSize (partitionBlockListing vertices partition block).elements
            (globalRetainedToBlocks partition allowed block))).sum := by
  rw [← complement_size_indicator_sum]
  have split := partition_vertex_sum vertices partition (fun v => if allowed v then 0 else 1)
  exact split.trans (congrArg List.sum (List.map_congr_left (fun block _ =>
    complement_size_indicator_sum (partitionBlockListing vertices partition block)
      (globalRetainedToBlocks partition allowed block))))

theorem alternating_sign_list_sum (values : List Nat) :
    AlternatingSign values.sum = (values.map AlternatingSign).prod := by
  induction values with
  | nil => exact alternating_sign_zero
  | cons a values ih =>
    rw [List.sum_cons, alternating_sign_add, ih, List.map_cons, List.prod_cons]

theorem partition_retained_sign_product (vertices : FiniteListing V) (partition : Setoid V)
    (allowed : V → Prop) :
    AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed) =
      ((quotientListing vertices partition).elements.map (fun block =>
        AlternatingSign ((partitionBlockListing vertices partition block).elements.length -
          selectionSize (partitionBlockListing vertices partition block).elements
            (globalRetainedToBlocks partition allowed block)))).prod := by
  rw [partition_excluded_size_sum vertices partition allowed, alternating_sign_list_sum, List.map_map]
  rfl

end ReducibleFlow.Formal


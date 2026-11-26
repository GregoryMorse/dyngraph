module
public import SplitPartitionBlockWeights
public import MarkedHeaderGraphRelabeling
public import AcyclicRegionAssemblies

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

def splitSelectedHeaderOwner {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (data : SplitPointedPartitionData V h selected outside) (tail : {v : V // selected v}) : PartitionRoot data.fst :=
  partitionBlock data.fst (some tail) (by simp)

noncomputable def splitTailFromSum {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (_data : SplitPointedPartitionData V h selected outside) :
    Sum {v : V // selected v} {v : {v : V // ¬ selected v} // v ≠ ⟨h, outside⟩} → {v : V // v ≠ h}
  | .inl tail => ⟨tail.val, fun same => outside (same ▸ tail.property)⟩
  | .inr tail => ⟨tail.val.val, fun same => tail.property (Subtype.ext same)⟩

noncomputable def splitTailToSum {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (_data : SplitPointedPartitionData V h selected outside) (tail : {v : V // v ≠ h}) :
    Sum {v : V // selected v} {v : {v : V // ¬ selected v} // v ≠ ⟨h, outside⟩} :=
  if member : selected tail.val then .inl ⟨tail.val, member⟩
  else .inr ⟨⟨tail.val, member⟩, fun same => tail.property (congrArg Subtype.val same)⟩

theorem split_tail_sum_tail {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (data : SplitPointedPartitionData V h selected outside) (tail : {v : V // v ≠ h}) :
    splitTailFromSum data (splitTailToSum data tail) = tail := by
  unfold splitTailToSum
  split <;> exact Subtype.ext rfl

theorem split_sum_tail_sum {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (data : SplitPointedPartitionData V h selected outside)
    (tail : Sum {v : V // selected v} {v : {v : V // ¬ selected v} // v ≠ ⟨h, outside⟩}) :
    splitTailToSum data (splitTailFromSum data tail) = tail := by
  cases tail with
  | inl tail =>
    change splitTailToSum data ⟨tail.val, _⟩ = Sum.inl tail
    unfold splitTailToSum
    rw [dif_pos tail.property]
  | inr tail =>
    change splitTailToSum data ⟨tail.val.val, _⟩ = Sum.inr tail
    unfold splitTailToSum
    rw [dif_neg tail.val.property]

noncomputable def splitTailLabels {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (data : SplitPointedPartitionData V h selected outside) :
    LabelIso (Sum {v : V // selected v} {v : {v : V // ¬ selected v} // v ≠ ⟨h, outside⟩}) {v : V // v ≠ h} where
  forward := splitTailFromSum data
  backward := splitTailToSum data
  left_inverse := split_sum_tail_sum data
  right_inverse := split_tail_sum_tail data

theorem split_header_owners_commute {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (data : SplitPointedPartitionData V h selected outside)
    (tail : Sum {v : V // selected v} {v : {v : V // ¬ selected v} // v ≠ ⟨h, outside⟩}) :
    (splitJoinedRootLabels data).forward
      (Sum.map (splitSelectedHeaderOwner data) (regionAssemblyHeaderOwner data.snd) tail) =
        regionAssemblyHeaderOwner (joinSplitPointedPartition data) ((splitTailLabels data).forward tail) := by
  cases tail with
  | inl tail =>
    apply Subtype.ext
    change (optionNonrootValue (data.fst.owner (some tail)) _).val = joinSplitPointedOwner data tail.val
    rw [join_split_pointed_owner_selected data tail]
    apply congrArg Subtype.val
    apply Option.some.inj
    exact (option_nonroot_value_some (data.fst.owner (some tail)) _).symm.trans
      (ordinary_pointed_owner_some data.fst tail)
  | inr tail =>
    apply Subtype.ext
    exact (join_split_pointed_owner_complement data tail.val).symm

theorem split_header_marks_commute {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (data : SplitPointedPartitionData V h selected outside)
    (head : Sum (PartitionRoot data.fst) (PartitionRoot data.snd)) :
    selected ((splitJoinedRootLabels data).forward head).val ↔ leftSourceRequired head := by
  cases head with
  | inl head => exact ⟨fun _ => True.intro, fun _ => (optionNonrootValue head.val head.property.1).property⟩
  | inr head => exact ⟨fun member => head.val.property member, False.elim⟩

theorem split_marked_header_graph_count {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (vertices : FiniteListing V) (data : SplitPointedPartitionData V h selected outside) :
    finiteCardinality ⟨markedSourceHeaderGraphListing (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices (joinSplitPointedPartition data))
      (regionAssemblyHeaderOwner (joinSplitPointedPartition data)) (fun root => selected root.val)⟩ =
      finiteCardinality ⟨acyclicHeaderGraphListing
        (subtypeListing (splitComplementListing vertices selected) (fun v => v ≠ ⟨h, outside⟩))
        (partitionRootListing (splitComplementListing vertices selected) data.snd) (regionAssemblyHeaderOwner data.snd)⟩ *
          2 ^ ((splitSelectedListing vertices selected).elements.length *
            partitionBlockCount (splitComplementListing vertices selected) data.snd) := by
  let leftTails := splitSelectedListing vertices selected
  let rightTails := subtypeListing (splitComplementListing vertices selected) (fun v => v ≠ ⟨h, outside⟩)
  let leftHeads := partitionRootListing (optionListing leftTails) data.fst
  let rightHeads := partitionRootListing (splitComplementListing vertices selected) data.snd
  have reindex := marked_source_header_graph_count_relabel
    (sumListing leftTails rightTails) (subtypeListing vertices (fun v => v ≠ h))
    (sumListing leftHeads rightHeads) (partitionRootListing vertices (joinSplitPointedPartition data))
    (splitTailLabels data) (splitJoinedRootLabels data)
    (Sum.map (splitSelectedHeaderOwner data) (regionAssemblyHeaderOwner data.snd))
    (regionAssemblyHeaderOwner (joinSplitPointedPartition data)) (split_header_owners_commute data)
    leftSourceRequired (fun root => selected root.val) (split_header_marks_commute data)
  exact reindex.symm.trans (marked_source_layer_graph_count leftTails rightTails leftHeads rightHeads
    (splitSelectedHeaderOwner data) (regionAssemblyHeaderOwner data.snd))

end ReducibleFlow.Formal


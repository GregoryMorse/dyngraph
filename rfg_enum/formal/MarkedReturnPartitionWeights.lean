module
public import RootRegionReturnSieve
public import MarkedSaturatedPartitions
public import FixedMarkedSinkPoolCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

theorem outside_root_selection_size {h : V} (vertices : FiniteListing V) (selected : V → Prop)
    (outside : ¬ selected h) :
    selectionSize (subtypeListing vertices (fun v => v ≠ h)).elements (fun v => selected v.val) =
      selectionSize vertices.elements selected := by
  let first := subtypeListing (subtypeListing vertices (fun v => v ≠ h)) (fun v => selected v.val)
  let second := subtypeListing vertices selected
  have sizes := bijection_listing_length first second
    (fun v => (⟨v.val.val, v.property⟩ : {v : V // selected v}))
    (fun v => (⟨⟨v.val, fun same => outside (same ▸ v.property)⟩, v.property⟩ :
      {v : {v : V // v ≠ h} // selected v.val}))
    (fun _ => rfl) (fun _ => rfl)
  exact (selection_size_listing _ _).symm.trans (sizes.trans (selection_size_listing _ _))

theorem pointed_marked_nonroot_size {h : V} (vertices : FiniteListing V)
    (partition : PointedPartition V h) (marked : PartitionRoot partition → Prop) :
    selectionSize (subtypeListing vertices (fun v => v ≠ h)).elements
      (fun v => marked (regionAssemblyHeaderOwner partition v)) =
      selectionSize vertices.elements (markedPointedVertices partition marked) := by
  have predicates : (fun v : {v : V // v ≠ h} => marked (regionAssemblyHeaderOwner partition v)) =
      (fun v => markedPointedVertices partition marked v.val) := by
    funext v
    rw [markedPointedVertices, dif_pos v.property]
    rfl
  rw [predicates]
  exact outside_root_selection_size vertices _ (marked_pointed_vertices_root partition marked)

noncomputable def rootMarkedReturnWeight (vertices : FiniteListing V) {h : V}
    (data : RootMarkedPointedPartition V h) : Int :=
  AlternatingSign (selectionSize (partitionRootListing vertices data.fst).elements data.snd) *
    (finiteCardinality ⟨partitionReachableMarkedSinkPoolAssemblyListing unitListing vertices data.fst data.snd⟩ : Int) *
      (2 ^ (vertices.elements.length - 1 - selectionSize vertices.elements (markedPointedVertices data.fst data.snd)) : Nat)

theorem root_region_root_marked_return_sum (vertices : FiniteListing V) (h : V)
    (nontrivial : ∃ v, v ≠ h) :
    (StrongRootNumber vertices.elements.length : Int) =
      ((rootMarkedPartitionListing vertices h).elements.map (rootMarkedReturnWeight vertices)).sum := by
  rw [root_region_signed_partition_sieve vertices h nontrivial]
  have rows := weighted_sigma_sum_integer (pointedPartitionListing vertices h)
    (fun partition => predicateListing (partitionRootListing vertices partition).elements
      (partitionRootListing vertices partition).complete) (rootMarkedReturnWeight vertices)
  refine (congrArg List.sum (List.map_congr_left (fun partition _ => ?_))).trans rows.symm
  have elements : (predicateListing (partitionRootListing vertices partition).elements
      (partitionRootListing vertices partition).complete).elements =
      predicateCandidates (partitionRootListing vertices partition).elements :=
    uniqueList_eq_of_nodup (predicateCandidates_nodup (partitionRootListing vertices partition).nodup)
  rw [elements]
  apply congrArg List.sum
  apply List.map_congr_left
  intro marked _
  unfold rootMarkedReturnWeight
  have properSize : (subtypeListing vertices (fun v => v ≠ h)).elements.length = vertices.elements.length - 1 :=
    allowed_one_length vertices h
  rw [pointed_marked_nonroot_size, properSize]

noncomputable def saturatedReturnWeight (vertices : FiniteListing V) {h : V}
    (data : MarkedSaturatedPartitionData V h) : Int :=
  markedPartitionSign vertices data.snd.val data.fst.val *
    (finiteCardinality ⟨partitionReachableMarkedSinkPoolAssemblyListing unitListing vertices data.snd.val
      (fun c => data.fst.val c.val)⟩ : Int) *
      (2 ^ (vertices.elements.length - 1 - selectionSize vertices.elements data.fst.val) : Nat)

theorem root_marked_return_weight_saturated {h : V} (vertices : FiniteListing V)
    (data : MarkedSaturatedPartitionData V h) :
    rootMarkedReturnWeight vertices (saturatedToMarkedPartition data) = saturatedReturnWeight vertices data := by
  unfold rootMarkedReturnWeight saturatedReturnWeight markedPartitionSign
  dsimp only [saturatedToMarkedPartition]
  rw [saturated_marked_vertices_recover]

theorem root_region_saturated_return_sum (vertices : FiniteListing V) (h : V)
    (nontrivial : ∃ v, v ≠ h) :
    (StrongRootNumber vertices.elements.length : Int) =
      ((markedSaturatedPartitionListing vertices h).elements.map (saturatedReturnWeight vertices)).sum := by
  rw [root_region_root_marked_return_sum vertices h nontrivial,
    root_marked_saturated_partition_sum vertices h (rootMarkedReturnWeight vertices)]
  exact congrArg List.sum (List.map_congr_left (fun data _ => root_marked_return_weight_saturated vertices data))

end ReducibleFlow.Formal


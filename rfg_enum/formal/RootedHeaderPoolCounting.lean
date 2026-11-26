module
public import RootReachableHeaderRelabeling
public import SplitReachablePoolCounts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def joinedRootedTailLabels {h : V} (data : RootedHeaderSplitPartition V h) :
    LabelIso (Sum {v : V // data.fst.val v} (AnchorSetoidComplement data.fst)) V where
  forward := fun tag => match tag with
    | .inl v => v.val
    | .inr v => v.val
  backward v := if member : data.fst.val v then .inl ⟨v, member⟩ else .inr ⟨v, member⟩
  left_inverse := by
    intro tag
    cases tag with
    | inl v => simp only [dif_pos v.property]
    | inr v => simp only [dif_neg v.property]
  right_inverse := by
    intro v
    by_cases member : data.fst.val v
    · simp only [dif_pos member]
    · simp only [dif_neg member]

noncomputable def rootedSplitOutsideHeaderOwner {h : V} (data : RootedHeaderSplitPartition V h)
    (v : AnchorSetoidComplement data.fst) : PartitionRoot data.snd :=
  ⟨some (ordinaryPointedOwner data.snd v), by simp,
    (ordinary_pointed_owner_some data.snd _).trans (congrArg some (ordinary_pointed_owner_idempotent data.snd v))⟩

theorem rooted_split_header_owners_commute {h : V} (data : RootedHeaderSplitPartition V h)
    (tail : Sum {v : V // data.fst.val v} (AnchorSetoidComplement data.fst)) :
    (joinedRootedHeaderLabels data).forward (rootPoolHeaderOwner (rootedSplitOutsideHeaderOwner data) tail) =
      rootedHeaderOwner (joinRootedHeaderPartition data) ((joinedRootedTailLabels data).forward tail) := by
  cases tail with
  | inl v =>
    apply Subtype.ext
    exact (joined_rooted_header_owner_inside data v.val v.property).symm
  | inr v =>
    apply Subtype.ext
    exact (joined_rooted_header_owner_outside data v).symm

theorem rooted_split_outside_header_owners_commute {h : V} (data : RootedHeaderSplitPartition V h)
    (tail : AnchorSetoidComplement data.fst) :
    rootedSplitOutsideHeaderOwner data tail =
      regionAssemblyHeaderOwner data.snd ((someNonrootLabels _).forward tail) :=
  Subtype.ext (ordinary_pointed_owner_some data.snd tail).symm

theorem rooted_split_header_graph_pool_count {h : V} (vertices : FiniteListing V)
    (data : RootedHeaderSplitPartition V h) :
    finiteCardinality ⟨rootedHeaderGraphListing vertices (joinRootedHeaderPartition data)⟩ =
      finiteCardinality ⟨reachablePoolHeaderGraphListing (subtypeListing vertices data.fst.val)
        (subtypeListing (optionListing (subtypeListing vertices (fun v => ¬ data.fst.val v))) (fun v => v ≠ none))
        (partitionRootListing (optionListing (subtypeListing vertices (fun v => ¬ data.fst.val v))) data.snd)
        (regionAssemblyHeaderOwner data.snd)⟩ := by
  let pools := subtypeListing vertices data.fst.val
  let outside := subtypeListing vertices (fun v => ¬ data.fst.val v)
  let heads := partitionRootListing (optionListing outside) data.snd
  have reindex := root_reachable_header_count_relabel (sumListing pools outside) vertices
    (sumListing unitListing heads) (rootedHeaderListing vertices (joinRootedHeaderPartition data))
    (joinedRootedTailLabels data) (joinedRootedHeaderLabels data)
    (rootPoolHeaderOwner (rootedSplitOutsideHeaderOwner data)) (rootedHeaderOwner (joinRootedHeaderPartition data))
    (rooted_split_header_owners_commute data)
    (show (joinedRootedHeaderLabels data).forward (.inl ()) = rootedHeaderRoot (joinRootedHeaderPartition data) from rfl)
  have pool := root_flow_header_pool_count pools outside heads (rootedSplitOutsideHeaderOwner data)
  have ordinary := reachable_pool_header_graph_count_relabel pools outside
    (subtypeListing (optionListing outside) (fun v => v ≠ none)) heads heads
    (someNonrootLabels _) ⟨id, id, fun _ => rfl, fun _ => rfl⟩
    (rootedSplitOutsideHeaderOwner data) (regionAssemblyHeaderOwner data.snd)
    (rooted_split_outside_header_owners_commute data)
  exact reindex.symm.trans (pool.trans ordinary)

theorem rooted_split_assembly_factor_count {h : V} (vertices : FiniteListing V)
    (data : RootedHeaderSplitPartition V h) :
    finiteCardinality ⟨productListing (rootedHeaderRegionListing vertices (joinRootedHeaderPartition data))
        (rootedHeaderGraphListing vertices (joinRootedHeaderPartition data))⟩ =
      StrongRootNumber (subtypeListing vertices data.fst.val).elements.length *
        finiteCardinality ⟨partitionReachablePoolAssemblyListing (subtypeListing vertices data.fst.val)
          (optionListing (subtypeListing vertices (fun v => ¬ data.fst.val v))) data.snd⟩ := by
  rw [cardinality_product ⟨rootedHeaderRegionListing vertices (joinRootedHeaderPartition data)⟩
      ⟨rootedHeaderGraphListing vertices (joinRootedHeaderPartition data)⟩,
    rooted_split_header_region_count vertices data, rooted_split_header_graph_pool_count vertices data,
    partition_reachable_pool_assembly_count (subtypeListing vertices data.fst.val)
      (optionListing (subtypeListing vertices (fun v => ¬ data.fst.val v))) data.snd,
    Nat.mul_assoc]

end ReducibleFlow.Formal


module
public import PointedCoReachAssemblies
public import DoublyPointedLabels

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v p
variable {V : Type u} {W : Type v} {P : Type p}

theorem partition_co_reach_pointed_count_relabel {h : V} {j : W} (pools : FiniteListing P)
    (source : FiniteListing V) (target : FiniteListing W) (iso : LabelIso V W)
    (roots : iso.forward h = j) (exit : {v // v ≠ h}) (targetExit : {v // v ≠ j})
    (exits : iso.forward exit.val = targetExit.val) (partition : PointedPartition V h) :
    finiteCardinality ⟨partitionCoReachPointedAssemblyListing pools source partition exit⟩ =
      finiteCardinality ⟨partitionCoReachPointedAssemblyListing pools target (transportPointedPartition iso roots partition) targetExit⟩ := by
  rw [partition_co_reach_pointed_assembly_count pools source partition exit,
    partition_co_reach_pointed_assembly_count pools target (transportPointedPartition iso roots partition) targetExit,
    block_weight_relabel StrongRootNumber source target iso roots partition]
  apply congrArg (fun count => blockWeight StrongRootNumber target (transportPointedPartition iso roots partition) * count)
  have exitTail : (partitionNonrootLabels iso roots).forward exit = targetExit := Subtype.ext exits
  have exitOwner := (partition_header_owner_relabel iso roots partition exit).trans
    (congrArg (regionAssemblyHeaderOwner (transportPointedPartition iso roots partition)) exitTail)
  exact co_reach_pointed_pool_header_graph_count_relabel pools
    (subtypeListing source (fun v => v ≠ h)) (subtypeListing target (fun v => v ≠ j))
    (partitionRootListing source partition) (partitionRootListing target (transportPointedPartition iso roots partition))
    (partitionNonrootLabels iso roots) (partitionRootLabels iso roots partition) _ _
    (partition_header_owner_relabel iso roots partition) _ _ exitOwner

theorem region_co_reach_pointed_partition_sum (pools : FiniteListing P)
    (vertices : FiniteListing V) (h : V) (exit : {v // v ≠ h}) (k : Nat) :
    finiteCardinality ⟨regionCoReachPointedAssemblyListing pools vertices h exit k⟩ =
      ((pointedPartitionListing vertices h).elements.map (fun partition =>
        if partitionBlockCount vertices partition = k then
          finiteCardinality ⟨partitionCoReachPointedAssemblyListing pools vertices partition exit⟩ else 0)).sum := by
  classical
  have counted := cardinality_sigma (selectedPartitionListing vertices h k)
    (fun partition => ⟨partitionCoReachPointedAssemblyListing pools vertices partition.val exit⟩)
    ⟨regionCoReachPointedAssemblyListing pools vertices h exit k⟩
  exact counted.trans (weighted_subtype_sum (pointedPartitionListing vertices h)
    (fun partition => partitionBlockCount vertices partition = k)
    (fun partition => finiteCardinality ⟨partitionCoReachPointedAssemblyListing pools vertices partition exit⟩))

theorem region_co_reach_pointed_count_relabel {h : V} {j : W} (pools : FiniteListing P)
    (source : FiniteListing V) (target : FiniteListing W) (iso : LabelIso V W)
    (roots : iso.forward h = j) (exit : {v // v ≠ h}) (targetExit : {v // v ≠ j})
    (exits : iso.forward exit.val = targetExit.val) (k : Nat) :
    finiteCardinality ⟨regionCoReachPointedAssemblyListing pools source h exit k⟩ =
      finiteCardinality ⟨regionCoReachPointedAssemblyListing pools target j targetExit k⟩ := by
  classical
  rw [region_co_reach_pointed_partition_sum pools source h exit k,
    region_co_reach_pointed_partition_sum pools target j targetExit k]
  apply weighted_sum_relabel (pointedPartitionListing source h) (pointedPartitionListing target j)
    (pointedPartitionLabels iso roots)
  intro partition
  rw [partition_block_count_relabel source target iso roots partition,
    partition_co_reach_pointed_count_relabel pools source target iso roots exit targetExit exits partition]
  rfl

theorem region_co_reach_pointed_count_by_size (a : Nat) (vertices : FiniteListing V)
    (h : V) (exit : {v // v ≠ h}) (k : Nat) :
    finiteCardinality ⟨regionCoReachPointedAssemblyListing (finListing a) vertices h exit k⟩ =
      RegionCoReachPointedAssemblyNumber a (vertices.elements.length - 1) k := by
  have positive := finite_listing_positive (subtypeListing vertices (fun v => v ≠ h)) exit
  have restSize : (subtypeListing vertices (fun v => v ≠ h)).elements.length = vertices.elements.length - 1 :=
    allowed_one_length vertices h
  rw [restSize] at positive
  obtain ⟨n, size⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  rw [size]
  let target := finListing (n + 2)
  let j : Fin (n + 2) := ⟨0, by omega⟩
  let y : Fin (n + 2) := ⟨1, by omega⟩
  have different : j ≠ y := by
    intro same
    have values := congrArg Fin.val same
    change 0 = 1 at values
    omega
  have same : vertices.elements.length = target.elements.length := by
    rw [fin_listing_length]
    omega
  let labels := doublyPointedLabelIso vertices target same h exit.val j y
  exact region_co_reach_pointed_count_relabel (finListing a) vertices target labels
    (doubly_pointed_labels_root vertices target same h exit.val j y (Ne.symm exit.property) different)
    exit ⟨y, Ne.symm different⟩ (doubly_pointed_labels_exit vertices target same h exit.val j y) k

end ReducibleFlow.Formal


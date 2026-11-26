module
public import SourcePoolAssemblyLabels

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem source_pool_assembly_quotient {h : V} (partition : PointedPartition V h) (regions : PartitionRegions partition)
    (graph : PoolHeaderGraph Unit (regionAssemblyHeaderOwner partition)) :
    BlockCross (sourcePoolAssemblyRelation partition regions graph) (sourcePoolAssemblyLabel partition) =
      triangularRelation (headerCondensation (regionAssemblyHeaderOwner partition) graph.fst.val)
        (fun _ _ : Unit => False) (fun _ c => graph.snd () c) := by
  funext first second
  apply propext
  cases first with
  | inl c =>
    cases second with
    | inl d =>
      constructor
      · intro ⟨different, a, b, left, right, edge⟩
        have head := source_pool_assembly_cross_targets_header partition regions graph edge
          (fun same => different (left.symm.trans (same.trans right)))
        rw [right] at head
        change b = d.val at head
        have owner : partition.owner a = c.val := (source_pool_assembly_label_inl_iff partition a c).mp left
        have nonroot : a ≠ h := by
          intro same
          rw [same, partition.root] at owner
          exact c.property.1 owner.symm
        let tail : {v : V // v ≠ h} := ⟨a, nonroot⟩
        have own : regionAssemblyHeaderOwner partition tail = c := Subtype.ext owner
        have proper : regionAssemblyHeaderOwner partition tail ≠ d := by
          intro same
          exact different (congrArg Sum.inl (own.symm.trans same))
        have crossEdge : sourcePoolAssemblyRelation partition regions graph tail.val d.val := by
          simpa only [head] using edge
        exact ⟨tail, own, (source_pool_assembly_cross_edge_iff partition regions graph tail d proper).mp crossEdge⟩
      · intro ⟨tail, own, edge⟩
        have proper := graph.fst.property.1 tail d edge
        have different : (.inl c : Sum (PartitionRoot partition) Unit) ≠ .inl d := by
          intro same
          exact proper (own.trans (Sum.inl.inj same))
        exact ⟨different, tail.val, d.val,
          (source_pool_assembly_label_inl_iff partition tail.val c).mpr (congrArg Subtype.val own),
          (source_pool_assembly_label_inl_iff partition d.val d).mpr d.property.2,
          (source_pool_assembly_cross_edge_iff partition regions graph tail d proper).mpr edge⟩
    | inr tag =>
      cases tag
      constructor
      · intro ⟨_, a, b, _, right, edge⟩
        have same := (source_pool_assembly_label_inr_iff partition b).mp right
        exact source_pool_assembly_source partition regions graph a (same ▸ edge)
      · exact False.elim
  | inr tag =>
    cases tag
    cases second with
    | inl d =>
      constructor
      · intro ⟨different, a, b, left, right, edge⟩
        have root := (source_pool_assembly_label_inr_iff partition a).mp left
        have head := source_pool_assembly_cross_targets_header partition regions graph edge
          (fun same => different (left.symm.trans (same.trans right)))
        rw [right] at head
        change b = d.val at head
        have rootEdge : sourcePoolAssemblyRelation partition regions graph h d.val := by
          simpa only [root, head] using edge
        exact (source_pool_assembly_root_edge_iff partition regions graph d).mp rootEdge
      · intro feed
        refine ⟨?_, h, d.val, source_pool_assembly_label_root partition,
          (source_pool_assembly_label_inl_iff partition d.val d).mpr d.property.2,
          (source_pool_assembly_root_edge_iff partition regions graph d).mpr feed⟩
        intro impossible
        cases impossible
    | inr tag =>
      cases tag
      constructor
      · intro impossible
        exact impossible.1 rfl
      · exact False.elim

theorem source_pool_assembly_quotient_acyclic {h : V} (partition : PointedPartition V h)
    (regions : PartitionRegions partition) (graph : PoolHeaderGraph Unit (regionAssemblyHeaderOwner partition)) :
    Acyclic (BlockCross (sourcePoolAssemblyRelation partition regions graph) (sourcePoolAssemblyLabel partition)) := by
  rw [source_pool_assembly_quotient]
  exact (triangular_acyclic_iff _ _ _).mpr ⟨graph.fst.property.2, fun _ _ edge _ => edge⟩

theorem source_pool_assembly_quotient_reachable {h : V} (partition : PointedPartition V h)
    (regions : PartitionRegions partition) (graph : ReachablePoolHeaderGraph Unit (regionAssemblyHeaderOwner partition)) :
    Flow (BlockCross (sourcePoolAssemblyRelation partition regions graph.val) (sourcePoolAssemblyLabel partition))
      (sourcePoolAssemblyLabel partition h) := by
  rw [source_pool_assembly_quotient, source_pool_assembly_label_root]
  intro head
  cases head with
  | inr tag => cases tag; exact Reach.refl
  | inl head =>
    obtain ⟨pool, start, feed, path⟩ := graph.property head
    cases pool
    have initial : triangularRelation
        (headerCondensation (regionAssemblyHeaderOwner partition) graph.val.fst.val)
        (fun _ _ : Unit => False) (fun _ c => graph.val.snd () c) (.inr ()) (.inl start) := feed
    exact reach_trans (reach_edge initial) (triangular_left_reach_lift path)

end ReducibleFlow.Formal


module
public import GraftChildLabels
public import SubtreeRestriction

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem graft_reach_internal_iff {h : V} (partition : PointedPartition V h) (trees : PartitionTrees partition)
    (c : PartitionRoot partition) (a b : PartitionFiber partition c) :
    TreeCone (graftPartitionTree partition trees) a.val b.val ↔ TreeCone (trees c) a b := by
  constructor
  · exact graft_internal_reach partition trees c a b
  · exact reach_map Subtype.val (fun x y edge => (graft_arc_internal_iff partition trees c x y).mpr edge)

/-- The descendant cone of each top child is exactly its supplied partition
block, derived from the reconstructed tree rather than assumed as metadata. -/
theorem graft_block_cone_iff {h : V} (partition : PointedPartition V h) (trees : PartitionTrees partition)
    (c : PartitionRoot partition) (v : V) :
    TreeCone (graftPartitionTree partition trees) c.val v ↔ partition.owner v = c.val := by
  constructor
  · intro path
    have owners := graft_reach_preserves_owner partition trees path c.property.1
    exact owners.symm.trans c.property.2
  · intro member
    have flow := (trees c).flow (⟨v, member⟩ : PartitionFiber partition c)
    exact reach_map Subtype.val (fun x y edge => (graft_arc_internal_iff partition trees c x y).mpr edge) flow

def graftFiberConeLabels {h : V} (partition : PointedPartition V h) (trees : PartitionTrees partition)
    (c : PartitionRoot partition) :
    LabelIso (PartitionFiber partition c) (SubtreeVertex (graftPartitionTree partition trees) c.val) where
  forward := fun v => ⟨v.val, (graft_block_cone_iff partition trees c v.val).mpr v.property⟩
  backward := fun v => ⟨v.val, (graft_block_cone_iff partition trees c v.val).mp v.property⟩
  left_inverse := fun _ => Subtype.ext rfl
  right_inverse := fun _ => Subtype.ext rfl

end ReducibleFlow.Formal


module
public import PointedPartition
public import InducedGraph

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def graftParent {h : V} (partition : PointedPartition V h)
    (trees : PartitionTrees partition) (v : V) : V := by
  classical
  exact if root : v = h then h else if v = partition.owner v then h else
    ((trees (partitionBlock partition v root)).parent ⟨v, rfl⟩).val

def GraftArc {h : V} (partition : PointedPartition V h) (trees : PartitionTrees partition) (a b : V) : Prop :=
  b ≠ h ∧ a = graftParent partition trees b

theorem graft_parent_root {h : V} (partition : PointedPartition V h) (trees : PartitionTrees partition) :
    graftParent partition trees h = h := by
  classical
  simp [graftParent]

theorem graft_parent_block_root {h : V} (partition : PointedPartition V h)
    (trees : PartitionTrees partition) (c : PartitionRoot partition) :
    graftParent partition trees c.val = h := by
  classical
  simp [graftParent, c.property.1, c.property.2]

theorem fiber_parent_label_transport {h : V} (partition : PointedPartition V h)
    (trees : PartitionTrees partition) {c d : PartitionRoot partition} (labels : c = d)
    (v : PartitionFiber partition c) (w : PartitionFiber partition d) (same : v.val = w.val) :
    ((trees c).parent v).val = ((trees d).parent w).val := by
  cases labels
  have vertices : v = w := Subtype.ext same
  rw [vertices]

theorem graft_parent_internal {h : V} (partition : PointedPartition V h) (trees : PartitionTrees partition)
    (c : PartitionRoot partition) (v : PartitionFiber partition c)
    (different : v ≠ partitionFiberRoot partition c) :
    graftParent partition trees v.val = ((trees c).parent v).val := by
  classical
  have notRoot := partition_fiber_ne_root partition c v
  have notOwner : v.val ≠ partition.owner v := by
    intro same
    exact different (Subtype.ext (same.trans v.property))
  unfold graftParent
  rw [dif_neg notRoot, if_neg notOwner]
  exact fiber_parent_label_transport partition trees (partition_block_fiber partition c v) ⟨v.val, rfl⟩ v rfl

theorem graft_arc_internal_iff {h : V} (partition : PointedPartition V h) (trees : PartitionTrees partition)
    (c : PartitionRoot partition) (a b : PartitionFiber partition c) :
    GraftArc partition trees a.val b.val ↔ TreeArc (trees c) a b := by
  classical
  constructor
  · intro edge
    have different : b ≠ partitionFiberRoot partition c := by
      intro same
      have bRoot : b.val = c.val := congrArg Subtype.val same
      have aRoot : a.val = h := by simpa only [bRoot, graft_parent_block_root] using edge.2
      exact partition_fiber_ne_root partition c a aRoot
    refine ⟨different, ?_⟩
    apply Subtype.ext
    exact edge.2.trans (graft_parent_internal partition trees c b different)
  · intro edge
    exact ⟨partition_fiber_ne_root partition c b,
      (congrArg Subtype.val edge.2).trans (graft_parent_internal partition trees c b edge.1).symm⟩

theorem graft_reach_no_root {h a b : V} (partition : PointedPartition V h) (trees : PartitionTrees partition)
    (path : Reach (GraftArc partition trees) a b) (start : a ≠ h) : b ≠ h := by
  cases path with
  | refl => exact start
  | tail _ edge => exact edge.1

theorem graft_edge_preserves_owner {h a b : V} (partition : PointedPartition V h)
    (trees : PartitionTrees partition) (edge : GraftArc partition trees a b) (start : a ≠ h) :
    partition.owner a = partition.owner b := by
  classical
  have notOwner : b ≠ partition.owner b := by
    intro same
    have parentRoot : graftParent partition trees b = h := by
      unfold graftParent
      rw [dif_neg edge.1, if_pos same]
    exact start (edge.2.trans parentRoot)
  let key := partitionBlock partition b edge.1
  have bDifferent : (⟨b, rfl⟩ : PartitionFiber partition key) ≠ partitionFiberRoot partition key := by
    intro same
    exact notOwner (congrArg Subtype.val same)
  have parentEq := graft_parent_internal partition trees key ⟨b, rfl⟩ bDifferent
  have fiber := ((trees key).parent ⟨b, rfl⟩).property
  change partition.owner (((trees key).parent ⟨b, rfl⟩).val) = partition.owner b at fiber
  rw [edge.2.trans parentEq]
  exact fiber

theorem graft_reach_preserves_owner {h a b : V} (partition : PointedPartition V h)
    (trees : PartitionTrees partition) (path : Reach (GraftArc partition trees) a b) (start : a ≠ h) :
    partition.owner a = partition.owner b := by
  induction path with
  | refl => rfl
  | @tail x y before edge ih =>
    exact ih.trans (graft_edge_preserves_owner partition trees edge
      (graft_reach_no_root partition trees before start))

theorem graft_internal_reach {h : V} (partition : PointedPartition V h) (trees : PartitionTrees partition)
    (c : PartitionRoot partition) (a b : PartitionFiber partition c)
    (path : Reach (GraftArc partition trees) a.val b.val) : Reach (TreeArc (trees c)) a b := by
  have confined : Reach (inside (GraftArc partition trees) (fun v => partition.owner v = c.val))
      a.val b.val := by
    have start := partition_fiber_ne_root partition c a
    have general : ∀ {x y}, partition.owner x = c.val → x ≠ h →
        Reach (GraftArc partition trees) x y →
        Reach (inside (GraftArc partition trees) (fun v => partition.owner v = c.val)) x y := by
      intro x y member notRoot route
      induction route with
      | refl => exact .refl
      | @tail p q before edge ih =>
        have pMember : partition.owner p = c.val :=
          (graft_reach_preserves_owner partition trees before notRoot).symm.trans member
        have qMember : partition.owner q = c.val :=
          (graft_edge_preserves_owner partition trees edge
            (graft_reach_no_root partition trees before notRoot)).symm.trans pMember
        exact .tail ih ⟨pMember, qMember, edge⟩
    exact general a.property start path
  have lifted := reach_subtype_lift (E := GraftArc partition trees)
    (S := fun v => partition.owner v = c.val) a.property b.property confined
  exact reach_mono (fun x y edge => (graft_arc_internal_iff partition trees c x y).mp edge) lifted

theorem graft_arcs_acyclic {h : V} (partition : PointedPartition V h) (trees : PartitionTrees partition) :
    Acyclic (GraftArc partition trees) := by
  classical
  intro a b edge back
  by_cases root : a = h
  · subst a
    exact graft_reach_no_root partition trees back edge.1 rfl
  · let key := partitionBlock partition a root
    have bMember : partition.owner b = key.val := (graft_edge_preserves_owner partition trees edge root).symm
    let aLabel : PartitionFiber partition key := ⟨a, rfl⟩
    let bLabel : PartitionFiber partition key := ⟨b, bMember⟩
    exact (trees key).acyclic aLabel bLabel
      ((graft_arc_internal_iff partition trees key aLabel bLabel).mp edge)
      (graft_internal_reach partition trees key bLabel aLabel back)

theorem graft_root_flow {h : V} (partition : PointedPartition V h) (trees : PartitionTrees partition) :
    Flow (GraftArc partition trees) h := by
  classical
  intro v
  by_cases root : v = h
  · exact root.symm ▸ Reach.refl
  · let key := partitionBlock partition v root
    have entry : GraftArc partition trees h key.val := ⟨key.property.1,
      (graft_parent_block_root partition trees key).symm⟩
    have internal := (trees key).flow (⟨v, rfl⟩ : PartitionFiber partition key)
    have lifted : Reach (GraftArc partition trees) key.val v :=
      reach_map Subtype.val (fun a b edge => (graft_arc_internal_iff partition trees key a b).mpr edge) internal
    exact reach_trans (reach_edge entry) lifted

/-- Grafting arbitrary pointed-block parent trees gives a genuine parent tree,
with acyclicity and root reachability derived from the independent blocks. -/
noncomputable def graftPartitionTree {h : V} (partition : PointedPartition V h)
    (trees : PartitionTrees partition) : RootedParentTree V h where
  parent := graftParent partition trees
  root := graft_parent_root partition trees
  acyclic := graft_arcs_acyclic partition trees
  flow := graft_root_flow partition trees

end ReducibleFlow.Formal


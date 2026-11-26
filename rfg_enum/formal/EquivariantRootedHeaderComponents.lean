module
public import RegionAutomorphisms
public import RootedHeaderAssemblyBijection
public import InvariantGraphReachability
public import FinitePermutationForwardClosure

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem rooted_header_assembly_owner_commutes {h : V} (vertices : FiniteListing V)
    (partition : RootedHeaderPartition V h) (regions : RootedHeaderRegions partition)
    (graph : RootedHeaderGraph partition) (permutation : LabelIso V V)
    (fixed : permutation.forward h = h)
    (invariant : PermutationInvariant permutation (rootedHeaderAssemblyRelation partition regions graph.val))
    (v : V) : partition.owner (permutation.forward v) = permutation.forward (partition.owner v) := by
  let iso : GraphIso (rootedHeaderAssemblyRelation partition regions graph.val)
      (rootedHeaderAssemblyRelation partition regions graph.val) :=
    ⟨permutation.forward, permutation.backward, permutation.left_inverse, permutation.right_inverse, invariant⟩
  exact (assembly_header_automorphism vertices (rooted_header_assembly_valid vertices partition regions graph) iso fixed v).symm

theorem rooted_header_owner_backward_commutes {h : V} (partition : RootedHeaderPartition V h)
    (permutation : LabelIso V V)
    (commutes : ∀ v, partition.owner (permutation.forward v) = permutation.forward (partition.owner v)) (v : V) :
    partition.owner (permutation.backward v) = permutation.backward (partition.owner v) := by
  apply label_iso_injective permutation
  rw [← commutes (permutation.backward v), permutation.right_inverse, permutation.right_inverse]

def rootedHeaderPermutation {h : V} (partition : RootedHeaderPartition V h) (permutation : LabelIso V V)
    (commutes : ∀ v, partition.owner (permutation.forward v) = permutation.forward (partition.owner v)) :
    LabelIso (RootedHeader partition) (RootedHeader partition) where
  forward c := ⟨permutation.forward c.val, (commutes c.val).trans (congrArg permutation.forward c.property)⟩
  backward c := ⟨permutation.backward c.val,
    (rooted_header_owner_backward_commutes partition permutation commutes c.val).trans
      (congrArg permutation.backward c.property)⟩
  left_inverse c := Subtype.ext (permutation.left_inverse c.val)
  right_inverse c := Subtype.ext (permutation.right_inverse c.val)

def rootedHeaderFiberStep {h : V} (partition : RootedHeaderPartition V h) (permutation : LabelIso V V)
    (commutes : ∀ v, partition.owner (permutation.forward v) = permutation.forward (partition.owner v))
    (c : RootedHeader partition) :
    LabelIso (RootedHeaderFiber partition c)
      (RootedHeaderFiber partition ((rootedHeaderPermutation partition permutation commutes).forward c)) where
  forward v := ⟨permutation.forward v.val, (commutes v.val).trans (congrArg permutation.forward v.property)⟩
  backward v := ⟨permutation.backward v.val,
    (rooted_header_owner_backward_commutes partition permutation commutes v.val).trans
      ((congrArg permutation.backward v.property).trans (permutation.left_inverse c.val))⟩
  left_inverse v := Subtype.ext (permutation.left_inverse v.val)
  right_inverse v := Subtype.ext (permutation.right_inverse v.val)

def RootedHeaderRegionsInvariant {h : V} (partition : RootedHeaderPartition V h)
    (permutation : LabelIso V V)
    (commutes : ∀ v, partition.owner (permutation.forward v) = permutation.forward (partition.owner v))
    (regions : RootedHeaderRegions partition) : Prop :=
  ∀ c a b, (regions c).val a b ↔
    (regions ((rootedHeaderPermutation partition permutation commutes).forward c)).val
      ((rootedHeaderFiberStep partition permutation commutes c).forward a)
      ((rootedHeaderFiberStep partition permutation commutes c).forward b)

def RootedHeaderGraphInvariant {h : V} (partition : RootedHeaderPartition V h)
    (permutation : LabelIso V V)
    (commutes : ∀ v, partition.owner (permutation.forward v) = permutation.forward (partition.owner v))
    (graph : RootedHeaderGraph partition) : Prop :=
  ∀ tail c, graph.val.val tail c ↔ graph.val.val (permutation.forward tail)
    ((rootedHeaderPermutation partition permutation commutes).forward c)

theorem rooted_header_assembly_regions_invariant {h : V} (partition : RootedHeaderPartition V h)
    (regions : RootedHeaderRegions partition) (graph : RootedHeaderGraph partition)
    (permutation : LabelIso V V)
    (commutes : ∀ v, partition.owner (permutation.forward v) = permutation.forward (partition.owner v))
    (invariant : PermutationInvariant permutation (rootedHeaderAssemblyRelation partition regions graph.val)) :
    RootedHeaderRegionsInvariant partition permutation commutes regions := by
  intro c a b
  exact (rooted_header_assembly_local_iff partition regions graph.val c a b).symm.trans
    ((invariant a.val b.val).trans
      (rooted_header_assembly_local_iff partition regions graph.val
        ((rootedHeaderPermutation partition permutation commutes).forward c)
        ((rootedHeaderFiberStep partition permutation commutes c).forward a)
        ((rootedHeaderFiberStep partition permutation commutes c).forward b)))

theorem rooted_header_assembly_graph_invariant {h : V} (partition : RootedHeaderPartition V h)
    (regions : RootedHeaderRegions partition) (graph : RootedHeaderGraph partition)
    (permutation : LabelIso V V)
    (commutes : ∀ v, partition.owner (permutation.forward v) = permutation.forward (partition.owner v))
    (invariant : PermutationInvariant permutation (rootedHeaderAssemblyRelation partition regions graph.val)) :
    RootedHeaderGraphInvariant partition permutation commutes graph := by
  intro tail c
  by_cases own : rootedHeaderOwner partition tail = c
  · have nextOwn : rootedHeaderOwner partition (permutation.forward tail) =
        (rootedHeaderPermutation partition permutation commutes).forward c := by
      apply Subtype.ext
      exact (commutes tail).trans (congrArg permutation.forward (congrArg Subtype.val own))
    exact ⟨fun edge => False.elim (graph.val.property.1 tail c edge own),
      fun edge => False.elim (graph.val.property.1 (permutation.forward tail) _ edge nextOwn)⟩
  · have nextDifferent : rootedHeaderOwner partition (permutation.forward tail) ≠
        (rootedHeaderPermutation partition permutation commutes).forward c := by
      intro same
      apply own
      apply Subtype.ext
      apply label_iso_injective permutation
      exact (commutes tail).symm.trans (congrArg Subtype.val same)
    exact (rooted_header_assembly_cross_iff partition regions graph.val tail c own).symm.trans
      ((invariant tail c.val).trans
        (rooted_header_assembly_cross_iff partition regions graph.val (permutation.forward tail)
          ((rootedHeaderPermutation partition permutation commutes).forward c) nextDifferent))

theorem rooted_header_assembly_component_forward {h : V} (partition : RootedHeaderPartition V h)
    (regions : RootedHeaderRegions partition) (graph : RootedHeaderGraph partition)
    (permutation : LabelIso V V)
    (commutes : ∀ v, partition.owner (permutation.forward v) = permutation.forward (partition.owner v))
    (localInvariant : RootedHeaderRegionsInvariant partition permutation commutes regions)
    (crossInvariant : RootedHeaderGraphInvariant partition permutation commutes graph)
    (a b : V) (edge : rootedHeaderAssemblyRelation partition regions graph.val a b) :
    rootedHeaderAssemblyRelation partition regions graph.val (permutation.forward a) (permutation.forward b) := by
  rcases edge with ⟨c, first, second, firstEq, secondEq, localEdge⟩ | ⟨c, head, cross⟩
  · exact Or.inl ⟨(rootedHeaderPermutation partition permutation commutes).forward c,
      (rootedHeaderFiberStep partition permutation commutes c).forward first,
      (rootedHeaderFiberStep partition permutation commutes c).forward second,
      congrArg permutation.forward firstEq, congrArg permutation.forward secondEq,
      (localInvariant c first second).mp localEdge⟩
  · exact Or.inr ⟨(rootedHeaderPermutation partition permutation commutes).forward c,
      congrArg permutation.forward head, (crossInvariant a c).mp cross⟩

theorem rooted_header_assembly_invariant_of_components {h : V} (vertices : FiniteListing V)
    (partition : RootedHeaderPartition V h) (regions : RootedHeaderRegions partition)
    (graph : RootedHeaderGraph partition) (permutation : LabelIso V V)
    (commutes : ∀ v, partition.owner (permutation.forward v) = permutation.forward (partition.owner v))
    (localInvariant : RootedHeaderRegionsInvariant partition permutation commutes regions)
    (crossInvariant : RootedHeaderGraphInvariant partition permutation commutes graph) :
    PermutationInvariant permutation (rootedHeaderAssemblyRelation partition regions graph.val) :=
  finite_forward_closed_relation_invariant vertices permutation (rootedHeaderAssemblyRelation partition regions graph.val)
    (rooted_header_assembly_component_forward partition regions graph permutation commutes localInvariant crossInvariant)

theorem rooted_header_assembly_equivariant_iff {h : V} (vertices : FiniteListing V)
    (partition : RootedHeaderPartition V h) (regions : RootedHeaderRegions partition)
    (graph : RootedHeaderGraph partition) (permutation : LabelIso V V) (fixed : permutation.forward h = h) :
    PermutationInvariant permutation (rootedHeaderAssemblyRelation partition regions graph.val) ↔
      ∃ commutes : ∀ v, partition.owner (permutation.forward v) = permutation.forward (partition.owner v),
        RootedHeaderRegionsInvariant partition permutation commutes regions ∧
          RootedHeaderGraphInvariant partition permutation commutes graph := by
  constructor
  · intro invariant
    let commutes := rooted_header_assembly_owner_commutes vertices partition regions graph permutation fixed invariant
    exact ⟨commutes, rooted_header_assembly_regions_invariant partition regions graph permutation commutes invariant,
      rooted_header_assembly_graph_invariant partition regions graph permutation commutes invariant⟩
  · rintro ⟨commutes, localInvariant, crossInvariant⟩
    exact rooted_header_assembly_invariant_of_components vertices partition regions graph permutation commutes localInvariant crossInvariant

end ReducibleFlow.Formal


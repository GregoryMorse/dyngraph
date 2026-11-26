module
public import RootedHeaderAssemblyBijection
public import RootPointedHeaderGraphs

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem rooted_header_assembly_co_reach_iff {h : V} (partition : RootedHeaderPartition V h)
    (regions : RootedHeaderRegions partition) (graph : RootedHeaderGraph partition) (exit : V) :
    (∀ v, Reach (rootedHeaderAssemblyRelation partition regions graph.val) v exit) ↔
      ∀ head, Reach (headerCondensation (rootedHeaderOwner partition) graph.val.val)
        head (rootedHeaderOwner partition exit) := by
  constructor
  · intro all head
    have projected := reach_projects_blocks (label := rootedHeaderOwner partition) (all head.val)
    rw [rooted_header_owner_at_header, rooted_header_assembly_quotient] at projected
    exact projected
  · intro all v
    have path := all (rootedHeaderOwner partition v)
    rw [← rooted_header_assembly_quotient partition regions graph.val] at path
    exact blocks_reach_lift (rooted_header_assembly_fibers_strong partition regions graph.val) path v exit rfl rfl

theorem rooted_pointed_exit_in_root_forces_one_region {h : V} (partition : RootedHeaderPartition V h)
    (graph : RootedHeaderGraph partition) (exit : V) (inside : partition.owner exit = h)
    (all : ∀ head, Reach (headerCondensation (rootedHeaderOwner partition) graph.val.val)
      head (rootedHeaderOwner partition exit)) : ∀ v, partition.owner v = h := by
  have exitOwner : rootedHeaderOwner partition exit = rootedHeaderRoot partition := Subtype.ext inside
  intro v
  have backward := all (rootedHeaderOwner partition v)
  rw [exitOwner] at backward
  exact congrArg Subtype.val (acyclic_same_scc_eq graph.val.property.2
    ⟨backward, graph.property (rootedHeaderOwner partition v)⟩)

theorem rooted_pointed_exit_in_root_iff_strong {h : V}
    (partition : RootedHeaderPartition V h) (regions : RootedHeaderRegions partition)
    (graph : RootedHeaderGraph partition) (exit : V) (inside : partition.owner exit = h) :
    (∀ v, Reach (rootedHeaderAssemblyRelation partition regions graph.val) v exit) ↔
      Strong (rootedHeaderAssemblyRelation partition regions graph.val) := by
  constructor
  · intro all
    have owners := rooted_pointed_exit_in_root_forces_one_region partition graph exit inside
      ((rooted_header_assembly_co_reach_iff partition regions graph exit).mp all)
    intro a b
    exact reach_mono (fun _ _ edge => edge.2.2)
      (rooted_header_assembly_fibers_strong partition regions graph.val a b
        (Subtype.ext ((owners a).trans (owners b).symm)))
  · intro strong v
    exact strong v exit

end ReducibleFlow.Formal


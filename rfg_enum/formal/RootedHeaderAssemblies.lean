module
public import SingleSourceTableFormula
public import RegionAssembly

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

structure RootedHeaderPartition (V : Type u) (h : V) where
  owner : V → V
  root : owner h = h
  idempotent : ∀ v, owner (owner v) = owner v

theorem rooted_header_partition_ext {h : V} {first second : RootedHeaderPartition V h}
    (owners : first.owner = second.owner) : first = second := by
  cases first
  cases second
  cases owners
  rfl

abbrev RootedHeader {h : V} (partition : RootedHeaderPartition V h) :=
  {c : V // partition.owner c = c}

abbrev RootedHeaderFiber {h : V} (partition : RootedHeaderPartition V h) (c : RootedHeader partition) :=
  {v : V // partition.owner v = c.val}

def rootedHeaderFiberRoot {h : V} (partition : RootedHeaderPartition V h) (c : RootedHeader partition) :
    RootedHeaderFiber partition c := ⟨c.val, c.property⟩

def rootedHeaderOwner {h : V} (partition : RootedHeaderPartition V h) (v : V) : RootedHeader partition :=
  ⟨partition.owner v, partition.idempotent v⟩

def rootedHeaderRoot {h : V} (partition : RootedHeaderPartition V h) : RootedHeader partition :=
  ⟨h, partition.root⟩

theorem rooted_header_owner_at_header {h : V} (partition : RootedHeaderPartition V h) (c : RootedHeader partition) :
    rootedHeaderOwner partition c.val = c := Subtype.ext c.property

theorem rooted_header_owner_root {h : V} (partition : RootedHeaderPartition V h) :
    rootedHeaderOwner partition h = rootedHeaderRoot partition := Subtype.ext partition.root

noncomputable def rootedHeaderListing {h : V} (vertices : FiniteListing V) (partition : RootedHeaderPartition V h) :
    FiniteListing (RootedHeader partition) := subtypeListing vertices _

noncomputable def rootedHeaderFiberListing {h : V} (vertices : FiniteListing V)
    (partition : RootedHeaderPartition V h) (c : RootedHeader partition) : FiniteListing (RootedHeaderFiber partition c) :=
  subtypeListing vertices _

abbrev RootedHeaderPartitionCode (V : Type u) (h : V) :=
  {owner : V → V // owner h = h ∧ ∀ v, owner (owner v) = owner v}

def codeToRootedHeaderPartition {h : V} (code : RootedHeaderPartitionCode V h) : RootedHeaderPartition V h :=
  ⟨code.val, code.property.1, code.property.2⟩

def rootedHeaderPartitionToCode {h : V} (partition : RootedHeaderPartition V h) : RootedHeaderPartitionCode V h :=
  ⟨partition.owner, partition.root, partition.idempotent⟩

theorem rooted_header_partition_code_roundtrip {h : V} (partition : RootedHeaderPartition V h) :
    codeToRootedHeaderPartition (rootedHeaderPartitionToCode partition) = partition := by
  cases partition
  rfl

noncomputable def rootedHeaderPartitionListing (vertices : FiniteListing V) (h : V) :
    FiniteListing (RootedHeaderPartition V h) :=
  let codes : FiniteListing (RootedHeaderPartitionCode V h) := subtypeListing (functionListing vertices vertices h) _
  listingFromCover (codes.elements.map codeToRootedHeaderPartition) (fun partition =>
    List.mem_map.mpr ⟨rootedHeaderPartitionToCode partition, codes.complete _, rooted_header_partition_code_roundtrip partition⟩)

def RootedHeaderRegions {h : V} (partition : RootedHeaderPartition V h) :=
  ∀ c : RootedHeader partition, StrongRootedGraph (RootedHeaderFiber partition c) (rootedHeaderFiberRoot partition c)

noncomputable def rootedHeaderRegionListing {h : V} (vertices : FiniteListing V) (partition : RootedHeaderPartition V h) :
    FiniteListing (RootedHeaderRegions partition) :=
  piListing (rootedHeaderListing vertices partition)
    (fun c => strongRootedGraphListing (rootedHeaderFiberListing vertices partition c) (rootedHeaderFiberRoot partition c))
    (fun c => flatToStrongRootedGraph
      (starFlatGraph (rootedHeaderFiberListing vertices partition c) (rootedHeaderFiberRoot partition c)))

abbrev RootedHeaderGraph {h : V} (partition : RootedHeaderPartition V h) :=
  {graph : AcyclicHeaderGraph (rootedHeaderOwner partition) //
    Flow (headerCondensation (rootedHeaderOwner partition) graph.val) (rootedHeaderRoot partition)}

noncomputable def rootedHeaderGraphListing {h : V} (vertices : FiniteListing V) (partition : RootedHeaderPartition V h) :
    FiniteListing (RootedHeaderGraph partition) :=
  subtypeListing (acyclicHeaderGraphListing vertices (rootedHeaderListing vertices partition) (rootedHeaderOwner partition)) _

def rootedHeaderAssemblyRelation {h : V} (partition : RootedHeaderPartition V h) (regions : RootedHeaderRegions partition)
    (graph : AcyclicHeaderGraph (rootedHeaderOwner partition)) (a b : V) : Prop :=
  (∃ c : RootedHeader partition, ∃ first second : RootedHeaderFiber partition c,
    a = first.val ∧ b = second.val ∧ (regions c).val first second) ∨
  (∃ c : RootedHeader partition, b = c.val ∧ graph.val a c)

theorem rooted_header_assembly_local_iff {h : V} (partition : RootedHeaderPartition V h)
    (regions : RootedHeaderRegions partition) (graph : AcyclicHeaderGraph (rootedHeaderOwner partition))
    (c : RootedHeader partition) (first second : RootedHeaderFiber partition c) :
    rootedHeaderAssemblyRelation partition regions graph first.val second.val ↔ (regions c).val first second := by
  constructor
  · rintro (⟨d, a, b, firstEq, secondEq, localEdge⟩ | ⟨d, head, cross⟩)
    · have headers : c = d := Subtype.ext
        (first.property.symm.trans ((congrArg partition.owner firstEq).trans a.property))
      subst d
      have left : first = a := Subtype.ext firstEq
      have right : second = b := Subtype.ext secondEq
      exact left.symm ▸ right.symm ▸ localEdge
    · have owner : rootedHeaderOwner partition first.val = d := by
        apply Subtype.ext
        exact first.property.trans (second.property.symm.trans ((congrArg partition.owner head).trans d.property))
      exact False.elim (graph.property.1 first.val d cross owner)
  · intro localEdge
    exact Or.inl ⟨c, first, second, rfl, rfl, localEdge⟩

theorem rooted_header_assembly_cross_iff {h : V} (partition : RootedHeaderPartition V h)
    (regions : RootedHeaderRegions partition) (graph : AcyclicHeaderGraph (rootedHeaderOwner partition))
    (a : V) (c : RootedHeader partition) (different : rootedHeaderOwner partition a ≠ c) :
    rootedHeaderAssemblyRelation partition regions graph a c.val ↔ graph.val a c := by
  constructor
  · rintro (⟨d, first, second, left, right, _⟩ | ⟨d, head, edge⟩)
    · have owner : rootedHeaderOwner partition a = c := by
        apply Subtype.ext
        exact (congrArg partition.owner left).trans
          (first.property.trans (second.property.symm.trans ((congrArg partition.owner right).symm.trans c.property)))
      exact False.elim (different owner)
    · have same : c = d := Subtype.ext head
      exact same.symm ▸ edge
  · intro edge
    exact Or.inr ⟨c, rfl, edge⟩

theorem rooted_header_assembly_loopless {h : V} (partition : RootedHeaderPartition V h)
    (regions : RootedHeaderRegions partition) (graph : AcyclicHeaderGraph (rootedHeaderOwner partition)) :
    Loopless (rootedHeaderAssemblyRelation partition regions graph) := by
  intro v edge
  let c := rootedHeaderOwner partition v
  let localVertex : RootedHeaderFiber partition c := ⟨v, rfl⟩
  exact (regions c).property.2.1 localVertex
    ((rooted_header_assembly_local_iff partition regions graph c localVertex localVertex).mp edge)

end ReducibleFlow.Formal


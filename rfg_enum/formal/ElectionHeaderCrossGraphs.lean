module
public import SignedColoredAcyclicInventory
public import SignedElectionAssemblyFormula

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev ElectionUnmarkedHeaderSystem (partition : Setoid V) (regions : ElectionPartitionRegions partition)
    (marked : Quotient partition → Prop) :=
  ∀ C : {C : Quotient partition // ¬ marked C}, ValidHeader (regions C.val).val

noncomputable def electionUnmarkedHeaderSystemListing (vertices : FiniteListing V) (partition : Setoid V)
    (regions : ElectionPartitionRegions partition) (marked : Quotient partition → Prop) :
    FiniteListing (ElectionUnmarkedHeaderSystem partition regions marked) :=
  generalPiListing (subtypeListing (quotientListing vertices partition) (fun C => ¬ marked C))
    (fun C => validHeaderListing (partitionBlockListing vertices partition C.val) (regions C.val).val)

def ElectionCrossTargetsHeaders (partition : Setoid V) (regions : ElectionPartitionRegions partition)
    (marked : Quotient partition → Prop) (headers : ElectionUnmarkedHeaderSystem partition regions marked)
    (cross : V → V → Prop) : Prop :=
  ∀ a b, cross a b → ∃ absent : ¬ marked (Quotient.mk partition b),
    b = (headers ⟨Quotient.mk partition b, absent⟩).val.val

abbrev ElectionHeaderCrossGraph (partition : Setoid V) (regions : ElectionPartitionRegions partition)
    (marked : Quotient partition → Prop) (headers : ElectionUnmarkedHeaderSystem partition regions marked) :=
  {cross : V → V → Prop //
    (∀ a b, cross a b → ¬ partition.r a b) ∧
    Acyclic (BlockCross cross (Quotient.mk partition)) ∧
    ElectionCrossTargetsHeaders partition regions marked headers cross}

noncomputable def electionHeaderCrossGraphListing (vertices : FiniteListing V) (partition : Setoid V)
    (regions : ElectionPartitionRegions partition) (marked : Quotient partition → Prop)
    (headers : ElectionUnmarkedHeaderSystem partition regions marked) :
    FiniteListing (ElectionHeaderCrossGraph partition regions marked headers) :=
  subtypeListing (relationListing vertices.elements vertices.complete) _

def decodedElectionHeaderCross (partition : Setoid V) (regions : ElectionPartitionRegions partition)
    (marked : Quotient partition → Prop) (headers : ElectionUnmarkedHeaderSystem partition regions marked)
    (edges : V → Quotient partition → Prop) (a b : V) : Prop :=
  ∃ absent : ¬ marked (Quotient.mk partition b),
    b = (headers ⟨Quotient.mk partition b, absent⟩).val.val ∧ edges a (Quotient.mk partition b)

def encodedElectionHeaderCross (partition : Setoid V) (cross : V → V → Prop)
    (a : V) (C : Quotient partition) : Prop := ∃ b, Quotient.mk partition b = C ∧ cross a b

theorem marked_header_edge_unmarked (partition : Setoid V) (marked : Quotient partition → Prop)
    (graph : MarkedSourceHeaderGraph (Quotient.mk partition) marked)
    (a : V) (C : Quotient partition) (edge : graph.val.val a C) : ¬ marked C :=
  fun selected => graph.property C selected (Quotient.mk partition a) ⟨a, rfl, edge⟩

theorem decoded_election_cross_outside (partition : Setoid V) (regions : ElectionPartitionRegions partition)
    (marked : Quotient partition → Prop) (headers : ElectionUnmarkedHeaderSystem partition regions marked)
    (graph : MarkedSourceHeaderGraph (Quotient.mk partition) marked) (a b : V)
    (edge : decodedElectionHeaderCross partition regions marked headers graph.val.val a b) :
    ¬ partition.r a b := fun same => graph.val.property.1 a (Quotient.mk partition b) edge.choose_spec.2
      (Quotient.sound same)

theorem decoded_election_cross_condensation (partition : Setoid V) (regions : ElectionPartitionRegions partition)
    (marked : Quotient partition → Prop) (headers : ElectionUnmarkedHeaderSystem partition regions marked)
    (graph : MarkedSourceHeaderGraph (Quotient.mk partition) marked) :
    BlockCross (decodedElectionHeaderCross partition regions marked headers graph.val.val) (Quotient.mk partition) =
      headerCondensation (Quotient.mk partition) graph.val.val := by
  funext C D
  apply propext
  constructor
  · rintro ⟨_, a, b, first, second, absent, _, edge⟩
    exact ⟨a, first, second ▸ edge⟩
  · rintro ⟨a, first, edge⟩
    have absent := marked_header_edge_unmarked partition marked graph a D edge
    let h := headers ⟨D, absent⟩
    have owner : Quotient.mk partition h.val.val = D := h.val.property
    refine ⟨?_, a, h.val.val, first, owner, ?_⟩
    · intro same
      exact graph.val.property.1 a D edge (first.trans same)
    · unfold decodedElectionHeaderCross
      rw [owner]
      exact ⟨absent, rfl, edge⟩

def electionHeaderCrossDecode (partition : Setoid V) (regions : ElectionPartitionRegions partition)
    (marked : Quotient partition → Prop) (headers : ElectionUnmarkedHeaderSystem partition regions marked)
    (graph : MarkedSourceHeaderGraph (Quotient.mk partition) marked) :
    ElectionHeaderCrossGraph partition regions marked headers :=
  ⟨decodedElectionHeaderCross partition regions marked headers graph.val.val,
    decoded_election_cross_outside partition regions marked headers graph,
    (decoded_election_cross_condensation partition regions marked headers graph).symm ▸ graph.val.property.2,
    fun _ _ ⟨absent, target, _⟩ => ⟨absent, target⟩⟩

theorem encoded_election_cross_proper (partition : Setoid V) (cross : V → V → Prop)
    (outside : ∀ a b, cross a b → ¬ partition.r a b) :
    ProperHeaderEdges (Quotient.mk partition) (encodedElectionHeaderCross partition cross) := by
  intro a C ⟨b, owner, edge⟩ same
  exact outside a b edge (Quotient.exact (same.trans owner.symm))

theorem encoded_election_cross_condensation (partition : Setoid V) (cross : V → V → Prop)
    (outside : ∀ a b, cross a b → ¬ partition.r a b) :
    headerCondensation (Quotient.mk partition) (encodedElectionHeaderCross partition cross) =
      BlockCross cross (Quotient.mk partition) := by
  funext C D
  apply propext
  constructor
  · rintro ⟨a, first, b, second, edge⟩
    refine ⟨?_, a, b, first, second, edge⟩
    intro same
    exact outside a b edge (Quotient.exact (first.trans (same.trans second.symm)))
  · rintro ⟨_, a, b, first, second, edge⟩
    exact ⟨a, first, b, second, edge⟩

def electionHeaderCrossEncode (partition : Setoid V) (regions : ElectionPartitionRegions partition)
    (marked : Quotient partition → Prop) (headers : ElectionUnmarkedHeaderSystem partition regions marked)
    (cross : ElectionHeaderCrossGraph partition regions marked headers) :
    MarkedSourceHeaderGraph (Quotient.mk partition) marked :=
  ⟨⟨encodedElectionHeaderCross partition cross.val,
    encoded_election_cross_proper partition cross.val cross.property.1,
    (encoded_election_cross_condensation partition cross.val cross.property.1).symm ▸ cross.property.2.1⟩, by
      intro C selected predecessor ⟨a, _, b, owner, edge⟩
      obtain ⟨absent, _⟩ := cross.property.2.2 a b edge
      exact absent (owner.symm ▸ selected)⟩

end ReducibleFlow.Formal


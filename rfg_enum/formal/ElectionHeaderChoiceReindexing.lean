module
public import ElectionAssemblyFibers

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def electionMarkedAcceptedToHeaders (partition : Setoid V) (regions : ElectionPartitionRegions partition)
    (marked : Quotient partition → Prop) (rows : ElectionMarkedAcceptedRows partition regions marked) :
    ElectionSelectedHeaderRows partition regions marked :=
  ⟨(fun C => (rows.snd C).val), ⟨rows.fst.val.val, rows.fst.val.property.1, rows.fst.val.property.2, by
    intro a b edge
    have absent : ¬ marked (Quotient.mk partition b) := by
      intro chosen
      exact rows.fst.property (Quotient.mk partition b) chosen (Quotient.mk partition a)
        ⟨(fun same => rows.fst.val.property.1 a b edge (Quotient.exact same)), a, b, rfl, rfl, edge⟩
    exact ⟨absent, (rows.snd ⟨Quotient.mk partition b, absent⟩).property a b edge rfl⟩⟩⟩

def electionSelectedHeadersToAccepted (partition : Setoid V) (regions : ElectionPartitionRegions partition)
    (marked : Quotient partition → Prop) (rows : ElectionSelectedHeaderRows partition regions marked) :
    ElectionMarkedAcceptedRows partition regions marked :=
  ⟨⟨⟨rows.snd.val, rows.snd.property.1, rows.snd.property.2.1⟩,
    election_header_cross_marked_source partition regions marked rows.fst rows.snd⟩,
    electionHeaderCrossAcceptedHeader partition regions marked rows.fst rows.snd⟩

theorem election_marked_accepted_headers_roundtrip (partition : Setoid V)
    (regions : ElectionPartitionRegions partition) (marked : Quotient partition → Prop)
    (rows : ElectionMarkedAcceptedRows partition regions marked) :
    electionSelectedHeadersToAccepted partition regions marked
      (electionMarkedAcceptedToHeaders partition regions marked rows) = rows := by
  rcases rows with ⟨⟨⟨cross, outside, acyclic⟩, sources⟩, headers⟩
  rfl

theorem election_selected_headers_accepted_roundtrip (partition : Setoid V)
    (regions : ElectionPartitionRegions partition) (marked : Quotient partition → Prop)
    (rows : ElectionSelectedHeaderRows partition regions marked) :
    electionMarkedAcceptedToHeaders partition regions marked
      (electionSelectedHeadersToAccepted partition regions marked rows) = rows := by
  rcases rows with ⟨headers, ⟨cross, outside, acyclic, targets⟩⟩
  rfl

def electionHeaderChoiceReindexingLabels (partition : Setoid V)
    (regions : ElectionPartitionRegions partition) (marked : Quotient partition → Prop) :
    LabelIso (ElectionMarkedAcceptedRows partition regions marked)
      (ElectionSelectedHeaderRows partition regions marked) where
  forward := electionMarkedAcceptedToHeaders partition regions marked
  backward := electionSelectedHeadersToAccepted partition regions marked
  left_inverse := election_marked_accepted_headers_roundtrip partition regions marked
  right_inverse := election_selected_headers_accepted_roundtrip partition regions marked

noncomputable def electionMarkedAcceptedRowsListing (vertices : FiniteListing V) (partition : Setoid V)
    (regions : ElectionPartitionRegions partition) (marked : Quotient partition → Prop) :
    FiniteListing (ElectionMarkedAcceptedRows partition regions marked) :=
  sigmaListing (electionMarkedCrossGraphListing vertices partition marked)
    (electionUnmarkedAcceptedSystemListing vertices partition regions marked)

noncomputable def electionSelectedHeaderRowsListing (vertices : FiniteListing V) (partition : Setoid V)
    (regions : ElectionPartitionRegions partition) (marked : Quotient partition → Prop) :
    FiniteListing (ElectionSelectedHeaderRows partition regions marked) :=
  sigmaListing (electionUnmarkedHeaderSystemListing vertices partition regions marked)
    (electionHeaderCrossGraphListing vertices partition regions marked)

theorem election_header_choice_reindexing_count (vertices : FiniteListing V) (partition : Setoid V)
    (regions : ElectionPartitionRegions partition) (marked : Quotient partition → Prop) :
    finiteCardinality ⟨electionMarkedAcceptedRowsListing vertices partition regions marked⟩ =
      finiteCardinality ⟨electionSelectedHeaderRowsListing vertices partition regions marked⟩ :=
  cardinality_bijection _ _ (electionHeaderChoiceReindexingLabels partition regions marked).forward
    (electionHeaderChoiceReindexingLabels partition regions marked).backward
    (electionHeaderChoiceReindexingLabels partition regions marked).left_inverse
    (electionHeaderChoiceReindexingLabels partition regions marked).right_inverse

end ReducibleFlow.Formal


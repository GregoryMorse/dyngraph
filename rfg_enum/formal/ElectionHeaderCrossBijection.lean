module
public import ElectionHeaderCrossGraphs

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem decoded_encoded_election_header_cross (partition : Setoid V) (regions : ElectionPartitionRegions partition)
    (marked : Quotient partition → Prop) (headers : ElectionUnmarkedHeaderSystem partition regions marked)
    (cross : ElectionHeaderCrossGraph partition regions marked headers) :
    decodedElectionHeaderCross partition regions marked headers
      (encodedElectionHeaderCross partition cross.val) = cross.val := by
  funext a b
  apply propext
  constructor
  · rintro ⟨absent, target, c, owner, edge⟩
    obtain ⟨absentC, targetC⟩ := cross.property.2.2 a c edge
    have sameIndex : (⟨Quotient.mk partition c, absentC⟩ : {C : Quotient partition // ¬ marked C}) =
        ⟨Quotient.mk partition b, absent⟩ := Subtype.ext owner
    have sameHeader := congrArg (fun C : {C : Quotient partition // ¬ marked C} => (headers C).val.val) sameIndex
    have same : c = b := targetC.trans (sameHeader.trans target.symm)
    exact same ▸ edge
  · intro edge
    obtain ⟨absent, target⟩ := cross.property.2.2 a b edge
    exact ⟨absent, target, b, rfl, edge⟩

theorem encoded_decoded_election_header_cross (partition : Setoid V) (regions : ElectionPartitionRegions partition)
    (marked : Quotient partition → Prop) (headers : ElectionUnmarkedHeaderSystem partition regions marked)
    (graph : MarkedSourceHeaderGraph (Quotient.mk partition) marked) :
    encodedElectionHeaderCross partition
      (decodedElectionHeaderCross partition regions marked headers graph.val.val) = graph.val.val := by
  funext a C
  apply propext
  constructor
  · rintro ⟨b, owner, _, _, edge⟩
    exact owner ▸ edge
  · intro edge
    have absent := marked_header_edge_unmarked partition marked graph a C edge
    let h := headers ⟨C, absent⟩
    have owner : Quotient.mk partition h.val.val = C := h.val.property
    refine ⟨h.val.val, owner, ?_⟩
    unfold decodedElectionHeaderCross
    rw [owner]
    exact ⟨absent, rfl, edge⟩

theorem election_header_cross_decode_encode (partition : Setoid V) (regions : ElectionPartitionRegions partition)
    (marked : Quotient partition → Prop) (headers : ElectionUnmarkedHeaderSystem partition regions marked)
    (cross : ElectionHeaderCrossGraph partition regions marked headers) :
    electionHeaderCrossDecode partition regions marked headers
      (electionHeaderCrossEncode partition regions marked headers cross) = cross :=
  Subtype.ext (decoded_encoded_election_header_cross partition regions marked headers cross)

theorem election_header_cross_encode_decode (partition : Setoid V) (regions : ElectionPartitionRegions partition)
    (marked : Quotient partition → Prop) (headers : ElectionUnmarkedHeaderSystem partition regions marked)
    (graph : MarkedSourceHeaderGraph (Quotient.mk partition) marked) :
    electionHeaderCrossEncode partition regions marked headers
      (electionHeaderCrossDecode partition regions marked headers graph) = graph :=
  Subtype.ext (Subtype.ext (encoded_decoded_election_header_cross partition regions marked headers graph))

def electionHeaderCrossLabels (partition : Setoid V) (regions : ElectionPartitionRegions partition)
    (marked : Quotient partition → Prop) (headers : ElectionUnmarkedHeaderSystem partition regions marked) :
    LabelIso (ElectionHeaderCrossGraph partition regions marked headers)
      (MarkedSourceHeaderGraph (Quotient.mk partition) marked) where
  forward := electionHeaderCrossEncode partition regions marked headers
  backward := electionHeaderCrossDecode partition regions marked headers
  left_inverse := election_header_cross_decode_encode partition regions marked headers
  right_inverse := election_header_cross_encode_decode partition regions marked headers

theorem election_header_cross_graph_count (vertices : FiniteListing V) (partition : Setoid V)
    (regions : ElectionPartitionRegions partition) (marked : Quotient partition → Prop)
    (headers : ElectionUnmarkedHeaderSystem partition regions marked) :
    finiteCardinality ⟨electionHeaderCrossGraphListing vertices partition regions marked headers⟩ =
      coloredPartitionHeaderNumber vertices partition marked :=
  cardinality_bijection _ _ (electionHeaderCrossLabels partition regions marked headers).forward
    (electionHeaderCrossLabels partition regions marked headers).backward
    (electionHeaderCrossLabels partition regions marked headers).left_inverse
    (electionHeaderCrossLabels partition regions marked headers).right_inverse

def electionHeaderCrossAssembly (partition : Setoid V) (regions : ElectionPartitionRegions partition)
    (marked : Quotient partition → Prop) (headers : ElectionUnmarkedHeaderSystem partition regions marked)
    (cross : ElectionHeaderCrossGraph partition regions marked headers) : ElectionSCCAssembly V :=
  ⟨partition, regions, cross.val, cross.property.1, cross.property.2.1⟩

theorem election_header_cross_marked_source (partition : Setoid V) (regions : ElectionPartitionRegions partition)
    (marked : Quotient partition → Prop) (headers : ElectionUnmarkedHeaderSystem partition regions marked)
    (cross : ElectionHeaderCrossGraph partition regions marked headers) (C : Quotient partition) (selected : marked C) :
    Source (BlockCross cross.val (Quotient.mk partition)) C := by
  have actual := (electionHeaderCrossEncode partition regions marked headers cross).property C selected
  change Source (headerCondensation (Quotient.mk partition)
    (encodedElectionHeaderCross partition cross.val)) C at actual
  rw [encoded_election_cross_condensation partition cross.val cross.property.1] at actual
  exact actual

def electionHeaderCrossAcceptedHeader (partition : Setoid V) (regions : ElectionPartitionRegions partition)
    (marked : Quotient partition → Prop) (headers : ElectionUnmarkedHeaderSystem partition regions marked)
    (cross : ElectionHeaderCrossGraph partition regions marked headers) (C : {C : Quotient partition // ¬ marked C}) :
    ElectionAcceptedHeader (electionHeaderCrossAssembly partition regions marked headers cross) C.val :=
  ⟨headers C, by
    intro a b edge owner
    obtain ⟨absent, target⟩ := cross.property.2.2 a b edge
    have sameIndex : (⟨Quotient.mk partition b, absent⟩ : {C : Quotient partition // ¬ marked C}) = C :=
      Subtype.ext owner
    exact target.trans (congrArg (fun C : {C : Quotient partition // ¬ marked C} => (headers C).val.val) sameIndex)⟩

end ReducibleFlow.Formal


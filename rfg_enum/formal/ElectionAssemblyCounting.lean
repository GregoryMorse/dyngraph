module
public import ElectionAssemblyValidity
public import EquivariantEmptyHeaderCounts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def electionUnderlyingListing (vertices : FiniteListing V) :
    FiniteListing (ElectionUnderlyingGraph V) := subtypeListing (relationListing vertices.elements vertices.complete) _

noncomputable def electionAssemblyListing (vertices : FiniteListing V) : FiniteListing (ElectionSCCAssembly V) :=
  listingFromCover ((electionUnderlyingListing vertices).elements.map electionUnderlyingAssembly) (fun data =>
    List.mem_map.mpr ⟨electionAssemblyUnderlying data, (electionUnderlyingListing vertices).complete _,
      canonical_election_assembly_roundtrip data⟩)

abbrev ValidElectionAssembly (mode : ElectionMode) (V : Type u) :=
  {data : ElectionSCCAssembly V // ElectionAssemblyNonSourceValid data ∧ ElectionAssemblySourcesValid mode data}

noncomputable def validElectionAssemblyListing (vertices : FiniteListing V) (mode : ElectionMode) :
    FiniteListing (ValidElectionAssembly mode V) := subtypeListing (electionAssemblyListing vertices) _

def electionGraphToAssembly (vertices : FiniteListing V) (mode : ElectionMode)
    (graph : ElectionGraph mode V) : ValidElectionAssembly mode V :=
  ⟨canonicalElectionSCCAssembly graph.val graph.property.1, (election_mode_assembly_iff vertices mode _).mp
    ((canonical_election_assembly_relation graph.val graph.property.1).symm ▸ graph.property.2)⟩

def electionAssemblyToGraph (vertices : FiniteListing V) (mode : ElectionMode)
    (data : ValidElectionAssembly mode V) : ElectionGraph mode V :=
  ⟨data.val.relation, election_assembly_loopless data.val, (election_mode_assembly_iff vertices mode data.val).mpr data.property⟩

theorem election_assembly_graph_roundtrip (vertices : FiniteListing V) (mode : ElectionMode)
    (graph : ElectionGraph mode V) : electionAssemblyToGraph vertices mode (electionGraphToAssembly vertices mode graph) = graph :=
  Subtype.ext (canonical_election_assembly_relation graph.val graph.property.1)

theorem election_graph_assembly_roundtrip (vertices : FiniteListing V) (mode : ElectionMode)
    (data : ValidElectionAssembly mode V) : electionGraphToAssembly vertices mode (electionAssemblyToGraph vertices mode data) = data :=
  Subtype.ext (canonical_election_assembly_roundtrip data.val)

theorem election_graph_assembly_count (vertices : FiniteListing V) (mode : ElectionMode) :
    finiteCardinality ⟨electionGraphListing vertices mode⟩ = finiteCardinality ⟨validElectionAssemblyListing vertices mode⟩ :=
  cardinality_bijection _ _ (electionGraphToAssembly vertices mode) (electionAssemblyToGraph vertices mode)
    (election_assembly_graph_roundtrip vertices mode) (election_graph_assembly_roundtrip vertices mode)

noncomputable def electionAssemblyIndicator (mode : ElectionMode) (data : ElectionSCCAssembly V) : Int :=
  if ElectionAssemblyNonSourceValid data ∧ ElectionAssemblySourcesValid mode data then 1 else 0

theorem election_assembly_indicator_count (vertices : FiniteListing V) (mode : ElectionMode) :
    ((electionAssemblyListing vertices).elements.map (electionAssemblyIndicator mode)).sum =
      (finiteCardinality ⟨validElectionAssemblyListing vertices mode⟩ : Int) := by
  have count := cardinality_from_listing ⟨validElectionAssemblyListing vertices mode⟩ (validElectionAssemblyListing vertices mode)
  change finiteCardinality _ = (subtypeListing (electionAssemblyListing vertices)
    (fun data => ElectionAssemblyNonSourceValid data ∧ ElectionAssemblySourcesValid mode data)).elements.length at count
  rw [subtypeListing_length] at count
  exact (sum_map_predicate_integer _ _).trans (congrArg (fun n : Nat => (n : Int)) count).symm

theorem actual_election_assembly_indicator_formula (vertices : FiniteListing V) (mode : ElectionMode) :
    (ElectionGraphNumber mode vertices.elements.length : Int) =
      ((electionAssemblyListing vertices).elements.map (electionAssemblyIndicator mode)).sum := by
  have count := (election_graph_count_by_size vertices mode).symm.trans (election_graph_assembly_count vertices mode)
  exact (congrArg (fun n : Nat => (n : Int)) count).trans (election_assembly_indicator_count vertices mode).symm

theorem actual_election_empty_count (mode : ElectionMode) : ElectionGraphNumber mode 0 = 1 := by
  let E : Fin 0 → Fin 0 → Prop := fun _ _ => False
  have all : EveryElectionReducible E := small_every_election (finListing 0)
    (by rw [fin_listing_length]; omega) E
  have valid : ElectionModeValid mode E := by
    cases mode with
    | some => exact every_election_implies_some E all
    | every => exact all
  let point : ElectionGraph mode (Fin 0) := ⟨E, fun v => Fin.elim0 v, valid⟩
  exact finite_listing_unique_cardinality (electionGraphListing (finListing 0) mode) point (fun other => by
    apply Subtype.ext
    funext a
    exact Fin.elim0 a)

end ReducibleFlow.Formal


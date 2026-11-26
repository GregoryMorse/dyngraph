module
public import StandaloneValidHeaderElectionCacheHistory
public import OeisLabeledCfgFamilies

@[expose] public section

/-! Literal labeled graph families: elect one physical node per SOURCE
SCC, attach a new virtual root and require unique cycle headers for that
flow. Existential/all elections qualify a graph once, not as election pairs. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def OeisLabeledElectionValid (mode : ElectionMode) (relation : V → V → Prop) : Prop :=
  match mode with
  | .some => ∃ election : HeaderElection relation, OeisUniqueCycleHeaders (electionRelation relation election) none
  | .every => ∀ election : HeaderElection relation, OeisUniqueCycleHeaders (electionRelation relation election) none

def OeisLabeledElectionFamily (mode : ElectionMode) (V : Type u) :=
  {relation : V → V → Prop // Loopless relation ∧ OeisLabeledElectionValid mode relation}

theorem oeis_labeled_election_virtual_header_iff (vertices : FiniteListing V) (relation : V → V → Prop)
    (election : HeaderElection relation) :
    OeisUniqueCycleHeaders (electionRelation relation election) none ↔ T1T2Collapse (electionRelation relation election) none :=
  (oeis_unique_cycle_headers_hu_iff (election_virtual_flow vertices relation election)).trans
    (finite_collapse_iff_hu (optionListing vertices).elements (optionListing vertices).complete
      (election_virtual_flow vertices relation election)).symm

theorem oeis_labeled_election_valid_iff (vertices : FiniteListing V) (mode : ElectionMode) (relation : V → V → Prop) :
    OeisLabeledElectionValid mode relation ↔ ElectionModeValid mode relation := by
  cases mode with
  | some =>
    constructor
    · rintro ⟨election, valid⟩
      exact ⟨election, (oeis_labeled_election_virtual_header_iff vertices relation election).mp valid⟩
    · rintro ⟨election, valid⟩
      exact ⟨election, (oeis_labeled_election_virtual_header_iff vertices relation election).mpr valid⟩
  | every =>
    constructor
    · intro all election
      exact (oeis_labeled_election_virtual_header_iff vertices relation election).mp (all election)
    · intro all election
      exact (oeis_labeled_election_virtual_header_iff vertices relation election).mpr (all election)

def compileOeisLabeledElection (vertices : FiniteListing V) (mode : ElectionMode)
    (graph : OeisLabeledElectionFamily mode V) : ElectionGraph mode V :=
  ⟨graph.val, graph.property.1, (oeis_labeled_election_valid_iff vertices mode graph.val).mp graph.property.2⟩

def extractOeisLabeledElection (vertices : FiniteListing V) (mode : ElectionMode)
    (graph : ElectionGraph mode V) : OeisLabeledElectionFamily mode V :=
  ⟨graph.val, graph.property.1, (oeis_labeled_election_valid_iff vertices mode graph.val).mpr graph.property.2⟩

theorem oeis_labeled_election_extract_compile (vertices : FiniteListing V) (mode : ElectionMode)
    (graph : OeisLabeledElectionFamily mode V) :
    extractOeisLabeledElection vertices mode (compileOeisLabeledElection vertices mode graph) = graph := Subtype.ext rfl

theorem oeis_labeled_election_compile_extract (vertices : FiniteListing V) (mode : ElectionMode)
    (graph : ElectionGraph mode V) :
    compileOeisLabeledElection vertices mode (extractOeisLabeledElection vertices mode graph) = graph := Subtype.ext rfl

noncomputable def oeisLabeledElectionListing (vertices : FiniteListing V) (mode : ElectionMode) :
    FiniteListing (OeisLabeledElectionFamily mode V) := subtypeListing (relationListing vertices.elements vertices.complete) _

noncomputable def OeisLabeledElectionNumber (mode : ElectionMode) (n : Nat) : Nat :=
  finiteCardinality ⟨oeisLabeledElectionListing (finListing n) mode⟩

theorem oeis_labeled_election_literal_count (mode : ElectionMode) (n : Nat) :
    OeisLabeledElectionNumber mode n = ElectionGraphNumber mode n :=
  cardinality_bijection _ _ (compileOeisLabeledElection (finListing n) mode) (extractOeisLabeledElection (finListing n) mode)
    (oeis_labeled_election_extract_compile _ _) (oeis_labeled_election_compile_extract _ _)

theorem oeis_labeled_election_literal_empty (mode : ElectionMode) : OeisLabeledElectionNumber mode 0 = 1 := by
  rw [oeis_labeled_election_literal_count, actual_election_empty_count]

end ReducibleFlow.Formal


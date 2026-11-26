module
public import StandaloneValidHeaderElectionB2Persistence
public import StandaloneValidHeaderRobinsonHistories

@[expose] public section

/-! Actual seeded lexical B2 request histories: full original weighted
partition model/signed native query/no eviction/final requested getters.
Preparing actual election c/ch arrays and D2 remains a separate interface. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderElectionB2Requests (ordinary correction : Nat → Int) :=
  standaloneValidHeaderScalarRequests (standaloneValidHeaderElectionB2Query ordinary correction)

theorem standalone_valid_header_election_b2_requests_models (ordinary correction : Nat → Int)
    (keys : List StandaloneValidHeaderElectionB2Key) (memo : StandaloneValidHeaderElectionB2Memo)
    (models : StandaloneValidHeaderElectionB2Models ordinary correction memo) :
    (standaloneValidHeaderElectionB2Requests ordinary correction keys memo).fst =
        keys.map (standaloneValidHeaderElectionB2Value ordinary correction) ∧
      StandaloneValidHeaderElectionB2Models ordinary correction (standaloneValidHeaderElectionB2Requests ordinary correction keys memo).snd :=
  standalone_valid_header_scalar_requests_models _ _ (standalone_valid_header_election_b2_query_models ordinary correction) keys memo models

theorem standalone_valid_header_election_b2_seeded_requests (ordinary correction : Nat → Int)
    (keys : List StandaloneValidHeaderElectionB2Key) :
    (standaloneValidHeaderElectionB2Requests ordinary correction keys standaloneValidHeaderElectionB2Initial).fst =
        keys.map (standaloneValidHeaderElectionB2Value ordinary correction) ∧
      StandaloneValidHeaderElectionB2Models ordinary correction
        (standaloneValidHeaderElectionB2Requests ordinary correction keys standaloneValidHeaderElectionB2Initial).snd :=
  standalone_valid_header_election_b2_requests_models ordinary correction keys _ (standalone_valid_header_election_b2_initial_models ordinary correction)

theorem standalone_valid_header_election_b2_requests_retains (ordinary correction : Nat → Int)
    (keys : List StandaloneValidHeaderElectionB2Key) (memo : StandaloneValidHeaderElectionB2Memo) :
    StandaloneValidHeaderScalarRetains memo (standaloneValidHeaderElectionB2Requests ordinary correction keys memo).snd :=
  standalone_valid_header_scalar_requests_retains _ (standalone_valid_header_election_b2_query_retains ordinary correction) keys memo

theorem standalone_valid_header_election_b2_history_lookup (ordinary correction : Nat → Int)
    (keys : List StandaloneValidHeaderElectionB2Key) (memo : StandaloneValidHeaderElectionB2Memo)
    (models : StandaloneValidHeaderElectionB2Models ordinary correction memo)
    (key : StandaloneValidHeaderElectionB2Key) (member : key ∈ keys) :
    (standaloneValidHeaderElectionB2Requests ordinary correction keys memo).snd.lookup key =
      some (SignedColoredPartitionNumber ordinary correction key.fst key.snd.fst key.snd.snd) :=
  standalone_valid_header_scalar_requests_lookup _ _ (standalone_valid_header_election_b2_query_models ordinary correction)
    (standalone_valid_header_election_b2_query_retains ordinary correction)
    (standalone_valid_header_election_b2_query_parent ordinary correction) keys memo models key member

theorem standalone_valid_header_election_b2_seeded_native (ordinary correction : Nat → Int)
    (key : StandaloneValidHeaderElectionB2Key) :
    (standaloneValidHeaderElectionB2Query ordinary correction key standaloneValidHeaderElectionB2Initial).fst =
      signedColoredPartitionTable ordinary correction key.fst key.snd.fst key.snd.snd ∧
      StandaloneValidHeaderElectionB2Models ordinary correction
        (standaloneValidHeaderElectionB2Query ordinary correction key standaloneValidHeaderElectionB2Initial).snd :=
  ⟨standalone_valid_header_election_b2_query_native ordinary correction key _
      (standalone_valid_header_election_b2_initial_models ordinary correction),
    (standalone_valid_header_election_b2_query_models ordinary correction key _
      (standalone_valid_header_election_b2_initial_models ordinary correction)).2⟩

theorem standalone_valid_header_election_b2_arbitrary_frame {V : Type} (vertices : FiniteListing V)
    (ordinary correction : Nat → Int) (ku km : Nat) (memo : StandaloneValidHeaderElectionB2Memo)
    (models : StandaloneValidHeaderElectionB2Models ordinary correction memo) :
    (standaloneValidHeaderElectionB2Query ordinary correction (vertices.elements.length, ku, km) memo).fst =
      signedColoredPartitionSum vertices ordinary correction ku km :=
  (standalone_valid_header_election_b2_query_models ordinary correction _ memo models).1.trans
    (signed_colored_partition_count_by_size vertices ordinary correction ku km).symm

theorem standalone_valid_header_election_b2_actual_row_bounds (key : StandaloneValidHeaderElectionB2Key)
    (m : Nat) (member : m ∈ List.range' 1 key.fst) :
    0 < m ∧ m ≤ key.fst ∧ key.fst - m < key.fst := by
  have bounds := List.mem_range'.mp member
  omega

end ReducibleFlow.Formal


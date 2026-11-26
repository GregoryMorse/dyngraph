module
public import GammaDeterminantPackages

/-! The literal determinant evaluates every original root/retained Gamma block,
not merely an unrelated canonical matrix problem. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical

theorem gamma_block_determinant {V : Type} [Finite V] (vertices : FiniteListing V)
    (nodes : V → GammaNode) (choice : GammaChoice V)
    (periods : ∀ v, 0 < (nodes v).fst) (payloads : ∀ v d, d ∈ (nodes v).snd → 0 < d) :
    let retained := (electionT2ActualRetainedNonrootWord vertices choice.fst (gammaExcluded choice)).map nodes
    let absent := (electionT2ActualExcludedWord vertices (gammaExcluded choice)).map nodes
    gammaDeterminant (finListing (retained.length+absent.length))
      (gammaMinor (electionT2EqSourceTreeTupleNodes (nodes choice.fst) retained absent)
        ((List.finRange (retained.length+absent.length+1)).take (retained.length+1))) =
      (gammaTreeSum nodes choice.fst (fun v => ¬ gammaExcluded choice v) : Int) := by
  dsimp only
  let root := choice.fst
  let excluded := gammaExcluded choice
  have rootAllowed : ¬ excluded root := gamma_root_not_excluded choice
  let retained := (electionT2ActualRetainedNonrootWord vertices root excluded).map nodes
  let absent := (electionT2ActualExcludedWord vertices excluded).map nodes
  let tupleNodes := electionT2EqSourceTreeTupleNodes (nodes root) retained absent
  let labels := electionT2ActualRootFirstTupleLabels vertices root excluded rootAllowed nodes
  let parents := (List.finRange (retained.length+absent.length+1)).take (retained.length+1)
  have coordinates : ∀ i, nodes (labels.backward i) = tupleNodes i :=
    election_t2_actual_root_FIRST_tuple_ENTIRE_EVERY_original_node_payload_coordinate
      vertices root excluded rootAllowed nodes
  have tuplePeriods : ∀ i, 0 < (tupleNodes i).fst := by
    intro i
    rw [← coordinates i]
    exact periods _
  have tuplePayloads : ∀ i d, d ∈ (tupleNodes i).snd → 0 < d := by
    intro i d member
    rw [← coordinates i] at member
    exact payloads _ d member
  have allowance : ∀ v, ¬ excluded v ↔ labels.forward v ∈ parents := by
    intro v
    have law := election_t2_actual_root_FIRST_tuple_ENTIRE_literal_PARENT_prefix_IFF_original_ALLOWED_source
      vertices root excluded rootAllowed nodes (labels.forward v)
    change ¬ excluded (labels.backward (labels.forward v)) ↔ labels.forward v ∈ parents at law
    rw [labels.left_inverse] at law
    exact law
  have weights : ∀ a b, electionT2EqNativeParentWeight (nodes a) (nodes b).fst =
      electionT2EqNativeParentWeight (tupleNodes (labels.forward a)) (tupleNodes (labels.forward b)).fst := by
    intro a b
    have left : tupleNodes (labels.forward a) = nodes a :=
      (coordinates (labels.forward a)).symm.trans (congrArg nodes (labels.left_inverse a))
    have right : tupleNodes (labels.forward b) = nodes b :=
      (coordinates (labels.forward b)).symm.trans (congrArg nodes (labels.left_inverse b))
    rw [left, right]
  have transported := election_t2_actual_allowed_TREE_ENTIRE_two_endpoint_weighted_CENSUS_relabels
    vertices (finListing (retained.length+absent.length+1)) labels root 0
    (election_t2_actual_root_FIRST_tuple_ENTIRE_root_coordinate_IS_literal_ZERO vertices root excluded rootAllowed nodes)
    (fun v => ¬ excluded v) (fun v => v ∈ parents) allowance
    (fun a b => electionT2EqNativeParentWeight (nodes a) (nodes b).fst)
    (fun a b => electionT2EqNativeParentWeight (tupleNodes a) (tupleNodes b).fst) weights
  rw [← gamma_tree_sum_bridge vertices nodes root (fun v => ¬ excluded v),
    ← gamma_tree_sum_bridge (finListing (retained.length+absent.length+1)) tupleNodes 0
      (fun v => v ∈ parents)] at transported
  change gammaDeterminant (finListing (retained.length+absent.length)) (gammaMinor tupleNodes parents) = _
  rw [gamma_determinant_tree_identity _ tupleNodes parents ((List.nodup_finRange _).take)
    tuplePeriods tuplePayloads]
  exact congrArg (fun value : Nat => (value : Int)) transported.symm

#print axioms gamma_block_determinant
end ReducibleFlow.Statement

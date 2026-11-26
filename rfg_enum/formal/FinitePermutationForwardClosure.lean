module
public import FinitePermutationPeriods
public import CyclePairEdgeOrbits
public import InvariantGraphReachability

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem predicate_forward_closed_power (permutation : LabelIso V V) (predicate : V → Prop)
    (closed : ∀ vertex, predicate vertex → predicate (permutation.forward vertex))
    (n : Nat) (vertex : V) (member : predicate vertex) :
    predicate ((permutation.power n).forward vertex) := by
  induction n with
  | zero => exact member
  | succ n ih => exact closed _ ih

theorem finite_forward_closed_predicate_invariant (vertices : FiniteListing V)
    (permutation : LabelIso V V) (predicate : V → Prop)
    (closed : ∀ vertex, predicate vertex → predicate (permutation.forward vertex)) (vertex : V) :
    predicate vertex ↔ predicate (permutation.forward vertex) := by
  constructor
  · exact closed vertex
  · intro next
    obtain ⟨period, positive, _, returns⟩ := finite_permutation_positive_return vertices permutation vertex
    cases period with
    | zero => omega
    | succ n =>
      have previous := predicate_forward_closed_power permutation predicate closed n (permutation.forward vertex) next
      have returned : (permutation.power n).forward (permutation.forward vertex) = vertex :=
        (label_power_commutes permutation n vertex).trans
          ((label_power_succ_apply permutation n vertex).symm.trans returns)
      rw [returned] at previous
      exact previous

theorem finite_forward_closed_relation_invariant (vertices : FiniteListing V)
    (permutation : LabelIso V V) (E : V → V → Prop)
    (closed : ∀ a b, E a b → E (permutation.forward a) (permutation.forward b)) :
    PermutationInvariant permutation E := fun a b =>
  finite_forward_closed_predicate_invariant (productListing vertices vertices) (permutation.product permutation)
    (fun pair => E pair.fst pair.snd) (fun pair => closed pair.fst pair.snd) (a, b)

end ReducibleFlow.Formal


module
public import StrongSourceElections
public import MomentInversionCorollary

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

inductive ElectionMode where
  | some
  | every

def ElectionModeValid (mode : ElectionMode) (E : V → V → Prop) : Prop :=
  match mode with
  | .some => SomeElectionReducible E
  | .every => EveryElectionReducible E

def StrongElectionModeValid (mode : ElectionMode) (E : V → V → Prop) : Prop :=
  match mode with
  | .some => ∃ h, T1T2Collapse E h
  | .every => ∀ h, T1T2Collapse E h

theorem strong_election_mode_iff (vertices : FiniteListing V) (mode : ElectionMode)
    (E : V → V → Prop) (strong : Strong E) (nonempty : Nonempty V) :
    ElectionModeValid mode E ↔ StrongElectionModeValid mode E := by
  cases mode with
  | some => exact strong_some_election_iff vertices E strong nonempty
  | every => exact strong_every_election_iff vertices E strong

def StrongElectionKernelGraph (mode : ElectionMode) (V : Type u) :=
  {graph : StrongSimpleGraph V // StrongElectionModeValid mode graph.val}

noncomputable def strongElectionKernelListing (vertices : FiniteListing V) (mode : ElectionMode) :
    FiniteListing (StrongElectionKernelGraph mode V) := subtypeListing (strongSimpleGraphListing vertices) _

noncomputable def StrongElectionKernelNumber (mode : ElectionMode) (n : Nat) : Nat :=
  finiteCardinality ⟨strongElectionKernelListing (finListing n) mode⟩

theorem strong_election_some_kernel (n : Nat) :
    StrongElectionKernelNumber .some n = SomewhereStrongNumber n := rfl

theorem strong_election_every_kernel (n : Nat) :
    StrongElectionKernelNumber .every n = EverywhereStrongNumber n := by
  apply cardinality_bijection _ _
    (fun graph => ⟨graph.val.val, graph.val.property.1, graph.val.property.2, fun h _ => graph.property h⟩)
    (fun graph => ⟨⟨graph.val, graph.property.1, graph.property.2.1⟩, fun h => graph.property.2.2 h True.intro⟩)
    (fun _ => Subtype.ext rfl) (fun _ => Subtype.ext rfl)

noncomputable def strongElectionKernelIndicator (mode : ElectionMode)
    (graph : StrongSimpleGraph V) : Int :=
  if StrongElectionModeValid mode graph.val then 1 else 0

theorem strong_election_kernel_indicator_sum (vertices : FiniteListing V) (mode : ElectionMode) :
    ((strongSimpleGraphListing vertices).elements.map (strongElectionKernelIndicator mode)).sum =
      (finiteCardinality ⟨strongElectionKernelListing vertices mode⟩ : Int) := by
  classical
  have count := cardinality_from_listing ⟨strongElectionKernelListing vertices mode⟩
    (strongElectionKernelListing vertices mode)
  change finiteCardinality _ =
    (subtypeListing (strongSimpleGraphListing vertices) (fun graph => StrongElectionModeValid mode graph.val)).elements.length at count
  rw [subtypeListing_length] at count
  exact (sum_map_predicate_integer _ _).trans (congrArg (fun n : Nat => (n : Int)) count).symm

theorem strong_header_weight_sum (n : Nat) (positive : 1 ≤ n) :
    ((strongSimpleGraphListing (finListing n)).elements.map
      (fun graph => ValidHeaderNumber (finListing n) graph.val)).sum = n * StrongRootNumber n := by
  have mass := root_moment_mass n 1 positive
  rw [binomial_one_column, root_moment_one n positive] at mass
  have same : BinomialMomentMass n 1 =
      ((strongSimpleGraphListing (finListing n)).elements.map
        (fun graph => ValidHeaderNumber (finListing n) graph.val)).sum := by
    unfold BinomialMomentMass
    apply congrArg List.sum
    apply List.map_congr_left
    intro graph _
    exact binomial_one_column _
  exact same.symm.trans mass

noncomputable def strongElectionCorrection (vertices : FiniteListing V) (mode : ElectionMode)
    (graph : StrongSimpleGraph V) : Int :=
  strongElectionKernelIndicator mode graph - (ValidHeaderNumber vertices graph.val : Int)

theorem strong_election_pointwise_split (vertices : FiniteListing V) (mode : ElectionMode)
    (graph : StrongSimpleGraph V) :
    strongElectionKernelIndicator mode graph = (ValidHeaderNumber vertices graph.val : Int) +
      strongElectionCorrection vertices mode graph := by
  unfold strongElectionCorrection
  omega

theorem strong_election_correction_kernel (mode : ElectionMode) (n : Nat) (positive : 1 ≤ n) :
    ((strongSimpleGraphListing (finListing n)).elements.map
      (strongElectionCorrection (finListing n) mode)).sum =
      (StrongElectionKernelNumber mode n : Int) - (n * StrongRootNumber n : Nat) := by
  have split : ((strongSimpleGraphListing (finListing n)).elements.map
      (strongElectionKernelIndicator mode)).sum =
      ((strongSimpleGraphListing (finListing n)).elements.map
        (fun graph => (ValidHeaderNumber (finListing n) graph.val : Int) +
          strongElectionCorrection (finListing n) mode graph)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro graph _
    exact strong_election_pointwise_split (finListing n) mode graph
  rw [sum_map_add_integer] at split
  have kernel := strong_election_kernel_indicator_sum (finListing n) mode
  have ordinary := sum_map_nat_cast (strongSimpleGraphListing (finListing n)).elements
    (fun graph => ValidHeaderNumber (finListing n) graph.val)
  rw [strong_header_weight_sum n positive] at ordinary
  change _ = (StrongElectionKernelNumber mode n : Int) at kernel
  omega

end ReducibleFlow.Formal


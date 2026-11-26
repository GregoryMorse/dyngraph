module
public import ProtectedPartitionRootAggregation
public import TwoHeaderForestRecurrence

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

theorem protected_selection_restriction (a b : V) (selected : V → Prop)
    (first : ¬ selected a) (second : ¬ selected b) :
    protectedSelection a b (fun v => selected v.val) = selected := by
  funext v
  apply propext
  constructor
  · exact fun ⟨_, chosen⟩ => chosen
  · intro chosen
    exact ⟨⟨fun same => first (same ▸ chosen), fun same => second (same ▸ chosen)⟩, chosen⟩

theorem protected_selection_ordinary (a b : V) (selected : OrdinaryTwoMark a b → Prop) :
    (fun v : OrdinaryTwoMark a b => protectedSelection a b selected v.val) = selected := by
  funext v
  apply propext
  exact ⟨fun ⟨_, chosen⟩ => chosen, fun chosen => ⟨v.property, chosen⟩⟩

abbrev ProtectedEventAssignments (V : Type u) (a b : V) :=
  Σ selected : OrdinaryTwoMark a b → Prop, RootAssignment V (protectedSelection a b selected)

def protectedEventToAssignment (a b : V) (data : ProtectedEventAssignments V a b) :
    ProtectedAssignments V a b :=
  ⟨⟨protectedSelection a b data.fst, data.snd⟩, protected_selection_first data.fst, protected_selection_second data.fst⟩

def protectedAssignmentToEvent (a b : V) (data : ProtectedAssignments V a b) :
    ProtectedEventAssignments V a b :=
  ⟨fun v => data.val.fst v.val,
    { owner := data.val.snd.owner
      root := fun v ⟨_, chosen⟩ => data.val.snd.root v chosen
      fixed := fun v absent => data.val.snd.fixed v (fun chosen =>
        absent ⟨⟨fun same => data.property.1 (same ▸ chosen),
          fun same => data.property.2 (same ▸ chosen)⟩, chosen⟩) }⟩

theorem root_assignment_heq_of_owner {firstSelected secondSelected : V → Prop}
    (same : firstSelected = secondSelected) (first : RootAssignment V firstSelected)
    (second : RootAssignment V secondSelected) (owners : first.owner = second.owner) : HEq first second := by
  subst secondSelected
  apply heq_of_eq
  cases first
  cases second
  cases owners
  rfl

theorem protected_event_assignment_inverse (a b : V) (data : ProtectedAssignments V a b) :
    protectedEventToAssignment a b (protectedAssignmentToEvent a b data) = data := by
  apply Subtype.ext
  rcases data with ⟨⟨selected, assignment⟩, first, second⟩
  have same := protected_selection_restriction a b selected first second
  apply Sigma.ext same
  exact root_assignment_heq_of_owner same _ _ rfl

theorem protected_assignment_event_inverse (a b : V) (data : ProtectedEventAssignments V a b) :
    protectedAssignmentToEvent a b (protectedEventToAssignment a b data) = data := by
  rcases data with ⟨selected, assignment⟩
  have same := protected_selection_ordinary a b selected
  apply Sigma.ext same
  exact root_assignment_heq_of_owner (congrArg (protectedSelection a b) same) _ _ rfl

def protectedEventAssignmentLabels (a b : V) :
    LabelIso (ProtectedEventAssignments V a b) (ProtectedAssignments V a b) :=
  ⟨protectedEventToAssignment a b, protectedAssignmentToEvent a b,
    protected_assignment_event_inverse a b, protected_event_assignment_inverse a b⟩

noncomputable def protectedEventAssignmentsListing (vertices : FiniteListing V) (a b : V) :
    FiniteListing (ProtectedEventAssignments V a b) :=
  sigmaListing (predicateListing (ordinaryTwoMarkListing vertices a b).elements
    (ordinaryTwoMarkListing vertices a b).complete)
    (fun selected => rootAssignmentListing vertices (protectedSelection a b selected)
      ⟨a, protected_selection_first selected⟩)

theorem protected_event_assignment_sum (vertices : FiniteListing V) (a b : V)
    (weight : ProtectedAssignments V a b → Int) :
    ((predicateListing (ordinaryTwoMarkListing vertices a b).elements
      (ordinaryTwoMarkListing vertices a b).complete).elements.map (fun selected =>
        ((rootAssignmentListing vertices (protectedSelection a b selected)
          ⟨a, protected_selection_first selected⟩).elements.map (fun assignment =>
            weight (protectedEventToAssignment a b ⟨selected, assignment⟩))).sum)).sum =
      ((protectedAssignmentsListing vertices a b).elements.map weight).sum := by
  have first := weighted_sigma_sum_integer
    (predicateListing (ordinaryTwoMarkListing vertices a b).elements (ordinaryTwoMarkListing vertices a b).complete)
    (fun selected => rootAssignmentListing vertices (protectedSelection a b selected)
      ⟨a, protected_selection_first selected⟩)
    (fun data => weight (protectedEventToAssignment a b data))
  have transported := weighted_sum_relabel_integer (protectedEventAssignmentsListing vertices a b)
    (protectedAssignmentsListing vertices a b) (protectedEventAssignmentLabels a b)
    (fun data => weight (protectedEventToAssignment a b data)) weight (fun _ => rfl)
  exact first.symm.trans transported

noncomputable def protectedAssignmentInnerSieve (vertices : FiniteListing V) (mass : V → Nat)
    {a b : V} (data : ProtectedAssignments V a b) : Int :=
  ((rootRetainedSetListing vertices data.val.fst).elements.map (fun allowed =>
    AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed.val) *
      (markedRetainedAssignmentClosedMassTerm vertices mass data.val.snd allowed.val
        ⟨a, data.property.1⟩ ⟨b, data.property.2⟩ : Int))).sum

noncomputable def protectedAssignmentSieveTerm (vertices : FiniteListing V) (mass : V → Nat)
    {a b : V} (data : ProtectedAssignments V a b) : Int :=
  predecessorSieveSign vertices data.val.fst * protectedAssignmentInnerSieve vertices mass data

theorem protected_selected_mass_assignment_sieve (vertices : FiniteListing V) (mass : V → Nat)
    (a b : V) (selected : OrdinaryTwoMark a b → Prop) :
    (twoHeaderSelectedMass vertices (fun v => 2 ^ mass v - 1) a b selected : Int) =
      ((rootAssignmentListing vertices (protectedSelection a b selected)
        ⟨a, protected_selection_first selected⟩).elements.map (fun assignment =>
          protectedAssignmentInnerSieve vertices mass
            (protectedEventToAssignment a b ⟨selected, assignment⟩))).sum := by
  have expanded := selected_two_header_mass_retained_assignments_closed vertices mass
    (protectedSelection a b selected) ⟨a, protected_selection_first selected⟩ ⟨b, protected_selection_second selected⟩
  have rows : ∀ allowed : RootRetainedSet V (protectedSelection a b selected),
      AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed.val) *
        (((rootAssignmentListing vertices (protectedSelection a b selected)
          ⟨a, protected_selection_first selected⟩).elements.map (fun assignment =>
            markedRetainedAssignmentClosedMassTerm vertices mass assignment allowed.val
              ⟨a, protected_selection_first selected⟩ ⟨b, protected_selection_second selected⟩)).sum : Int) =
        ((rootAssignmentListing vertices (protectedSelection a b selected)
          ⟨a, protected_selection_first selected⟩).elements.map (fun assignment =>
            AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed.val) *
              (markedRetainedAssignmentClosedMassTerm vertices mass assignment allowed.val
                ⟨a, protected_selection_first selected⟩ ⟨b, protected_selection_second selected⟩ : Int))).sum := by
    intro allowed
    rw [← sum_map_nat_cast, sum_map_mul_left_integer]
  have changed := congrArg List.sum (List.map_congr_left
    (l := (rootRetainedSetListing vertices (protectedSelection a b selected)).elements)
    (fun allowed _ => rows allowed))
  have exchanged := sum_map_exchange_integer
    (rootRetainedSetListing vertices (protectedSelection a b selected)).elements
    (rootAssignmentListing vertices (protectedSelection a b selected) ⟨a, protected_selection_first selected⟩).elements
    (fun allowed assignment =>
      AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed.val) *
        (markedRetainedAssignmentClosedMassTerm vertices mass assignment allowed.val
          ⟨a, protected_selection_first selected⟩ ⟨b, protected_selection_second selected⟩ : Int))
  exact expanded.trans (changed.trans exchanged)

theorem protected_assignment_partition_sieve (vertices : FiniteListing V) (mass : V → Nat)
    (a b : V) (partition : Setoid V) (roots : ProtectedPartitionRoots partition a b) :
    protectedAssignmentSieveTerm vertices mass ((protectedAllPartitionLabels a b).backward ⟨partition, roots⟩) =
      protectedPartitionAssignmentSieve vertices partition mass roots := rfl

theorem two_header_mass_protected_partition_expansion (vertices : FiniteListing V) (mass : V → Nat)
    (a b : V) (different : a ≠ b) :
    (twoHeaderGraphMass vertices (fun v => 2 ^ mass v - 1) a b : Int) =
      (twoRootTerminalMass vertices (fun v => 2 ^ mass v - 1) a b : Int) +
        ((unrootedPartitionListing vertices).elements.map (fun partition =>
          ((protectedPartitionRootsListing vertices a partition a b).elements.map
            (protectedPartitionAssignmentSieve vertices partition mass)).sum)).sum := by
  rw [two_header_mass_outer_sieve vertices (fun v => 2 ^ mass v - 1) a b different]
  apply congrArg (fun value => (twoRootTerminalMass vertices (fun v => 2 ^ mass v - 1) a b : Int) + value)
  let predicates := predicateListing (ordinaryTwoMarkListing vertices a b).elements
    (ordinaryTwoMarkListing vertices a b).complete
  have predicateElements : predicates.elements = predicateCandidates (ordinaryTwoMarkListing vertices a b).elements :=
    uniqueList_eq_of_nodup (predicateCandidates_nodup (ordinaryTwoMarkListing vertices a b).nodup)
  have changed : ((predicateCandidates (ordinaryTwoMarkListing vertices a b).elements).map (fun selected =>
      (if selectionSize (ordinaryTwoMarkListing vertices a b).elements selected = 0 then 0 else
        AlternatingSign (selectionSize (ordinaryTwoMarkListing vertices a b).elements selected + 1)) *
          (twoHeaderSelectedMass vertices (fun v => 2 ^ mass v - 1) a b selected : Int))).sum =
      (predicates.elements.map (fun selected =>
        ((rootAssignmentListing vertices (protectedSelection a b selected)
          ⟨a, protected_selection_first selected⟩).elements.map (fun assignment =>
            protectedAssignmentSieveTerm vertices mass
              (protectedEventToAssignment a b ⟨selected, assignment⟩))).sum)).sum := by
    rw [predicateElements]
    apply congrArg List.sum
    apply List.map_congr_left
    intro selected _
    rw [protected_selected_mass_assignment_sieve vertices mass a b selected, ← sum_map_mul_left_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro assignment _
    unfold protectedAssignmentSieveTerm predecessorSieveSign
    change _ = (if selectionSize vertices.elements (protectedSelection a b selected) = 0 then 0 else
      AlternatingSign (selectionSize vertices.elements (protectedSelection a b selected) + 1)) * _
    rw [protected_selection_size]
  refine changed.trans ?_
  rw [protected_event_assignment_sum vertices a b, protected_assignment_partition_sum vertices a b]
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  apply congrArg List.sum
  apply List.map_congr_left
  intro roots _
  exact protected_assignment_partition_sieve vertices mass a b partition roots

/-- Exact graph-family recurrence after both outer selections and rooted
assignments have been regrouped into unrooted block factors. -/
theorem two_header_mass_unsigned_block_expansion (vertices : FiniteListing V) (mass : V → Nat)
    (a b : V) (different : a ≠ b) :
    (twoHeaderGraphMass vertices (fun v => 2 ^ mass v - 1) a b : Int) =
      (twoRootTerminalMass vertices (fun v => 2 ^ mass v - 1) a b : Int) +
        ((unrootedPartitionListing vertices).elements.map (fun partition =>
          partitionSieveSign vertices partition *
            ((predicateListing vertices.elements vertices.complete).elements.map (fun allowed =>
              AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed) *
                (((((quotientListing vertices partition).elements.map
                  (protectedPartitionUnsignedBlockFactor vertices partition mass allowed a b)).prod) *
                    protectedPartitionQuotientMass vertices partition mass allowed a b : Nat) : Int))).sum)).sum := by
  rw [two_header_mass_protected_partition_expansion vertices mass a b different]
  exact congrArg (fun value => (twoRootTerminalMass vertices (fun v => 2 ^ mass v - 1) a b : Int) + value)
    (congrArg List.sum (List.map_congr_left (fun partition _ =>
      protected_partition_assignment_sieve_aggregation vertices a partition mass a b)))

end ReducibleFlow.Formal


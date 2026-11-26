module
public import ProtectedAssemblySigns
public import RootMomentSequence
public import MassBaseCases

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem two_header_root_subset_count (vertices : FiniteListing V) (a b : V) :
    RootSubsetNumber vertices (fun v => v = a ∨ v = b) =
      finiteCardinality ⟨twoHeaderStrongGraphListing vertices a b⟩ :=
  cardinality_bijection _ _
    (fun graph => ⟨graph.val, graph.property.2.1, graph.property.1,
      graph.property.2.2 a (Or.inl rfl), graph.property.2.2 b (Or.inr rfl)⟩)
    (fun graph => ⟨graph.val, graph.property.2.1, graph.property.1, fun v chosen => by
      rcases chosen with first | second
      · exact first ▸ graph.property.2.2.1
      · exact second ▸ graph.property.2.2.2⟩)
    (fun _ => Subtype.ext rfl) (fun _ => Subtype.ext rfl)

theorem two_header_unit_graph_count (vertices : FiniteListing V) (a b : V) :
    twoHeaderGraphMass vertices (fun _ => 2 ^ (1 : Nat) - 1) a b =
      RootSubsetNumber vertices (fun v => v = a ∨ v = b) := by
  have weights : ∀ graph : TwoHeaderStrongGraph V a b,
      graphMassWeight vertices (fun _ => 2 ^ (1 : Nat) - 1) graph.val = 1 :=
    fun graph => unit_capacity_graph_mass vertices graph.val
  unfold twoHeaderGraphMass
  rw [show ((twoHeaderStrongGraphListing vertices a b).elements.map (fun graph =>
      graphMassWeight vertices (fun _ => 2 ^ (1 : Nat) - 1) graph.val)).sum =
      ((twoHeaderStrongGraphListing vertices a b).elements.map (fun _ => 1)).sum
      from congrArg List.sum (List.map_congr_left (fun graph _ => weights graph))]
  rw [sum_map_constant, Nat.mul_one]
  exact (cardinality_from_listing _ (twoHeaderStrongGraphListing vertices a b)).symm.trans
    (two_header_root_subset_count vertices a b).symm

/-- R_2(n) is the actual two-protected mass family on all-unit inputs,
not a definition of R_2 by the proposed recurrence. -/
theorem root_moment_two_unit_mass (n : Nat) (size : 2 ≤ n) :
    RootMomentNumber n 2 = canonicalTwoHeaderMass 1 1 (List.replicate (n - 2) 1) := by
  let first : Fin n := ⟨0, by omega⟩
  let second : Fin n := ⟨1, by omega⟩
  have different : first ≠ second := by
    intro same
    have values := congrArg Fin.val same
    change (0 : Nat) = 1 at values
    omega
  have selected : initialRootSubset n 2 = (fun v => v = first ∨ v = second) := by
    funext v
    apply propext
    constructor
    · intro chosen
      change v.val < 2 at chosen
      have values : v.val = 0 ∨ v.val = 1 := by omega
      exact values.elim (fun zero => Or.inl (Fin.ext zero)) (fun one => Or.inr (Fin.ext one))
    · intro chosen
      rcases chosen with zero | one
      · subst v
        exact Nat.zero_lt_succ 1
      · subst v
        exact Nat.lt_succ_self 1
  unfold RootMomentNumber
  rw [selected, ← two_header_unit_graph_count]
  have canonical := arbitrary_two_header_canonical_state (finListing n) (fun _ => 1) first second different
  change twoHeaderGraphMass (finListing n) (fun _ => 2 ^ (1 : Nat) - 1) first second =
    canonicalTwoHeaderMass 1 1
      ((ordinaryTwoMarkListing (finListing n) first second).elements.map (Function.const _ (1 : Nat))) at canonical
  rw [List.map_const] at canonical
  have counts := two_header_marked_size (finListing n) first second different
  rw [fin_listing_length] at counts
  have ordinarySize : (ordinaryTwoMarkListing (finListing n) first second).elements.length = n - 2 := by omega
  rw [ordinarySize] at canonical
  exact canonical

end ReducibleFlow.Formal


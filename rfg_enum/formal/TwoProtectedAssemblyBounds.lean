module
public import TwoProtectedSignedAssembly

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem two_protected_ordinary_state_size (vertices : FiniteListing V) (partition : Setoid V)
    (a b : V) (different : Quotient.mk partition a ≠ Quotient.mk partition b)
    (mass : Quotient partition → Nat) :
    2 + (twoProtectedOrdinaryMassState vertices partition a b mass).length =
      (quotientListing vertices partition).elements.length := by
  unfold twoProtectedOrdinaryMassState
  rw [sorted_mass_list_length, List.length_map]
  exact (two_header_marked_size (quotientListing vertices partition) _ _ different).symm

theorem two_protected_assembly_value_bounded (vertices : FiniteListing V) (mass : V → Nat)
    (a b : V) (left right : Nat → Nat → List Nat → Int)
    (same : ∀ first second ordinary, 2 + ordinary.length ≤ vertices.elements.length →
      left first second ordinary = right first second ordinary) :
    twoProtectedMassAssemblySum vertices mass a b left =
      twoProtectedMassAssemblySum vertices mass a b right := by
  unfold twoProtectedMassAssemblySum
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  apply congrArg List.sum
  apply List.map_congr_left
  intro vector _
  apply congrArg (fun value => protectedPartitionKernelCoefficient vertices partition.val mass a b vector * value)
  apply same
  rw [two_protected_ordinary_state_size vertices partition.val a b partition.property]
  exact partition_block_count_bound vertices partition.val

theorem list_two_protected_assembly_value_bounded (a b : Nat) (ordinary : List Nat)
    (left right : Nat → Nat → List Nat → Int)
    (same : ∀ first second state, state.length ≤ ordinary.length →
      left first second state = right first second state) :
    listTwoProtectedMassAssemblySum a b ordinary left =
      listTwoProtectedMassAssemblySum a b ordinary right := by
  apply two_protected_assembly_value_bounded
  intro first second state bounded
  apply same
  change 2 + state.length ≤ (twoMarkVertices (finListing ordinary.length)).elements.length at bounded
  simp only [twoMarkVertices, protectedBlockVertices, List.length_cons, List.length_map,
    fin_listing_length] at bounded
  omega

end ReducibleFlow.Formal


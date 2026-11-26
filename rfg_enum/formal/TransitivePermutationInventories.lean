module
public import PermutationOrbitInventories

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem transitive_permutation_unique_orbit (permutation : LabelIso V V) (anchor : V)
    (transitive : ∀ v, SamePermutationOrbit permutation anchor v) (orbit : PermutationOrbit permutation) :
    orbit = permutationOrbitOf permutation anchor := by
  induction orbit using Quotient.inductionOn with
  | h v => exact permutation_orbit_eq_iff.mpr (same_permutation_orbit_symm (transitive v))

def transitivePermutationFiberLabels (permutation : LabelIso V V) (anchor : V)
    (transitive : ∀ v, SamePermutationOrbit permutation anchor v) :
    LabelIso V (OrbitVertexFiber permutation (permutationOrbitOf permutation anchor)) where
  forward v := ⟨v, permutation_orbit_eq_iff.mpr (same_permutation_orbit_symm (transitive v))⟩
  backward v := v.val
  left_inverse _ := rfl
  right_inverse _ := Subtype.ext rfl

theorem transitive_permutation_orbit_length (vertices : FiniteListing V) (permutation : LabelIso V V)
    (anchor : V) (transitive : ∀ v, SamePermutationOrbit permutation anchor v) :
    PermutationOrbitLength vertices permutation (permutationOrbitOf permutation anchor) = finiteCardinality ⟨vertices⟩ := by
  let labels := transitivePermutationFiberLabels permutation anchor transitive
  exact (cardinality_bijection ⟨vertices⟩ ⟨orbitVertexFiberListing vertices permutation (permutationOrbitOf permutation anchor)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse).symm

theorem transitive_permutation_inventory (vertices : FiniteListing V) (permutation : LabelIso V V)
    (anchor : V) (transitive : ∀ v, SamePermutationOrbit permutation anchor v) (length : Nat) :
    PermutationOrbitInventory vertices permutation length = if finiteCardinality ⟨vertices⟩ = length then 1 else 0 := by
  let singleton : FiniteListing (PermutationOrbit permutation) :=
    ⟨[permutationOrbitOf permutation anchor], by simp,
      fun orbit => List.mem_singleton.mpr (transitive_permutation_unique_orbit permutation anchor transitive orbit)⟩
  have transported := weighted_sum_relabel (permutationOrbitListing vertices permutation) singleton
    (LabelIso.identity _) (fun orbit => if PermutationOrbitLength vertices permutation orbit = length then 1 else 0)
    (fun orbit => if PermutationOrbitLength vertices permutation orbit = length then 1 else 0) (fun _ => rfl)
  exact transported.trans (by
    change (if PermutationOrbitLength vertices permutation (permutationOrbitOf permutation anchor) = length then 1 else 0) + 0 = _
    rw [Nat.add_zero, transitive_permutation_orbit_length vertices permutation anchor transitive])

end ReducibleFlow.Formal


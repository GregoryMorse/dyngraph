module
public import ArithmeticInventoryConvolutions
public import NumericCycleInventorySplitting
public import TransitivePermutationInventories

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def fixedSingletonPredicate (permutation : LabelIso V V) (header : V)
    (fixed : permutation.forward header = header) : InvariantPredicate permutation :=
  ⟨fun vertex => vertex = header, fun _vertex =>
    ⟨fun same => (congrArg permutation.forward same).trans fixed,
      fun same => label_iso_injective permutation (same.trans fixed.symm)⟩⟩

theorem fixed_singleton_complement_predicate (permutation : LabelIso V V) (header : V)
    (fixed : permutation.forward header = header) :
    complementInvariantPredicate permutation (fixedSingletonPredicate permutation header fixed) =
      fixedRootComplementPredicate permutation header fixed := Subtype.ext rfl

theorem fixed_singleton_cardinality (vertices : FiniteListing V) (header : V) :
    finiteCardinality ⟨subtypeListing vertices (fun vertex => vertex = header)⟩ = 1 := by
  let only : FiniteListing {vertex : V // vertex = header} :=
    ⟨[⟨header, rfl⟩], by simp, fun vertex => List.mem_singleton.mpr (Subtype.ext vertex.property)⟩
  exact (cardinality_from_listing ⟨subtypeListing vertices (fun vertex => vertex = header)⟩ only).trans rfl

theorem fixed_singleton_orbit_inventory (vertices : FiniteListing V) (permutation : LabelIso V V)
    (header : V) (fixed : permutation.forward header = header) :
    PermutationOrbitInventory (subtypeListing vertices (fixedSingletonPredicate permutation header fixed).val)
        (invariantSubsetPermutation permutation (fixedSingletonPredicate permutation header fixed)) =
      singletonOrbitInventory 1 := by
  let root : {vertex : V // (fixedSingletonPredicate permutation header fixed).val vertex} := ⟨header, rfl⟩
  have transitive : ∀ vertex, SamePermutationOrbit
      (invariantSubsetPermutation permutation (fixedSingletonPredicate permutation header fixed)) root vertex := by
    intro vertex
    have same : vertex = root := Subtype.ext vertex.property
    rw [same]
    exact same_permutation_orbit_refl _ root
  funext length
  have counted := transitive_permutation_inventory
    (subtypeListing vertices (fixedSingletonPredicate permutation header fixed).val)
    (invariantSubsetPermutation permutation (fixedSingletonPredicate permutation header fixed)) root transitive length
  have one : finiteCardinality
      ⟨subtypeListing vertices (fixedSingletonPredicate permutation header fixed).val⟩ = 1 :=
    fixed_singleton_cardinality vertices header
  rw [one] at counted
  exact counted

theorem permutation_fixed_header_complement_inventory (vertices : FiniteListing V)
    (permutation : LabelIso V V) (header : V) (fixed : permutation.forward header = header) :
    PermutationOrbitInventory (subtypeListing vertices (fun vertex => vertex ≠ header))
        (fixedRootComplementPermutation permutation header fixed) =
      removeOrbitInventory (PermutationOrbitInventory vertices permutation) 1 := by
  let selected := fixedSingletonPredicate permutation header fixed
  have singleton := fixed_singleton_orbit_inventory vertices permutation header fixed
  have split : addOrbitInventories (singletonOrbitInventory 1)
      (PermutationOrbitInventory (subtypeListing vertices (fun vertex => ¬ selected.val vertex))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))) =
        PermutationOrbitInventory vertices permutation := by
    funext length
    have same := invariant_selection_cycle_inventory_split vertices permutation selected length
    rw [congrFun singleton length] at same
    exact same.symm
  have remaining := ((singleton_orbit_inventory_add_iff _ _ 1).mp split).2
  exact remaining

theorem permutation_fixed_header_has_unit_cycle (vertices : FiniteListing V)
    (permutation : LabelIso V V) (header : V) (fixed : permutation.forward header = header) :
    0 < PermutationOrbitInventory vertices permutation 1 := by
  have split := invariant_selection_cycle_inventory_split vertices permutation
    (fixedSingletonPredicate permutation header fixed) 1
  rw [congrFun (fixed_singleton_orbit_inventory vertices permutation header fixed) 1] at split
  change PermutationOrbitInventory vertices permutation 1 = 1 + _ at split
  omega

end ReducibleFlow.Formal


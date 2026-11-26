module
public import SingleBlockOrbitAnchorIndependence
public import SingleProtectedAssemblyTransport
public import TerminalRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def fixedRootComplementPredicate (permutation : LabelIso V V) (header : V) (fixed : permutation.forward header = header) :
    InvariantPredicate permutation := ⟨fun v => v ≠ header, fun _v =>
      ⟨fun missing returned => missing (label_iso_injective permutation (returned.trans fixed.symm)),
        fun missing same => missing ((congrArg permutation.forward same).trans fixed)⟩⟩

def fixedRootComplementPermutation (permutation : LabelIso V V) (header : V) (fixed : permutation.forward header = header) :
    LabelIso (RootComplement header) (RootComplement header) :=
  invariantSubsetPermutation permutation (fixedRootComplementPredicate permutation header fixed)

theorem split_fixed_root_permutation_commutes (permutation : LabelIso V V) (header : V)
    (fixed : permutation.forward header = header) (v : V) :
    (splitRootLabels header).forward (permutation.forward v) =
      (protectedOptionLabels (fixedRootComplementPermutation permutation header fixed)).forward ((splitRootLabels header).forward v) := by
  classical
  by_cases same : v = header
  · subst v
    rw [fixed, split_root_at_mark]
    rfl
  · have nextDifferent : permutation.forward v ≠ header :=
      fun returned => same (label_iso_injective permutation (returned.trans fixed.symm))
    rw [split_root_away_from_mark nextDifferent, split_root_away_from_mark same]
    rfl

/-- Literal invariant W-regions on one fixed header cell plus the
given remaining permutation. Identification with the recursive W_fix
table is a separate counting bridge, not built into this definition. -/
noncomputable def ActualFixedHeaderRegionNumber (vertices : FiniteListing V) (permutation : LabelIso V V) : Nat :=
  finiteCardinality ⟨equivariantStrongRootedGraphListing (optionListing vertices) (protectedOptionLabels permutation) none⟩

theorem equivariant_region_fixed_header_split (vertices : FiniteListing V) (permutation : LabelIso V V)
    (header : V) (fixed : permutation.forward header = header) :
    finiteCardinality ⟨equivariantStrongRootedGraphListing vertices permutation header⟩ =
      ActualFixedHeaderRegionNumber (subtypeListing vertices (fun v => v ≠ header)) (fixedRootComplementPermutation permutation header fixed) :=
  equivariant_region_count_relabel (splitRootLabels header) vertices (optionListing (subtypeListing vertices (fun v => v ≠ header)))
    (split_root_at_mark header) permutation (protectedOptionLabels (fixedRootComplementPermutation permutation header fixed))
    (split_fixed_root_permutation_commutes permutation header fixed)

theorem pointed_equivariant_region_fixed_header_split (vertices : FiniteListing V) (permutation : LabelIso V V)
    (header : V) (fixed : permutation.forward header = header) :
    finiteCardinality ⟨pointedEquivariantRegionListing vertices permutation⟩ =
      (permutationFixedPointListing vertices permutation).elements.length *
        ActualFixedHeaderRegionNumber (subtypeListing vertices (fun v => v ≠ header)) (fixedRootComplementPermutation permutation header fixed) :=
  (pointed_equivariant_region_count vertices permutation fixed).trans (congrArg
    (fun number => (permutationFixedPointListing vertices permutation).elements.length * number)
    (equivariant_region_fixed_header_split vertices permutation header fixed))

end ReducibleFlow.Formal


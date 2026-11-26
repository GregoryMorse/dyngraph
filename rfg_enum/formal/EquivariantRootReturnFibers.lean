module
public import EquivariantRootRegionBijection
public import FiniteMarkedSelection

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev EquivariantRootSourceCore (permutation : LabelIso V V) (header : V) :=
  {core : RootSourceCore V header // PermutationInvariant permutation core.val}

noncomputable def equivariantRootSourceCoreListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (header : V) : FiniteListing (EquivariantRootSourceCore permutation header) :=
  subtypeListing (rootSourceCoreListing vertices header) _

abbrev EquivariantRootReturnBits (permutation : LabelIso V V) (header : V)
    (fixed : permutation.forward header = header) (core : EquivariantRootSourceCore permutation header) :=
  {bits : InvariantPredicate (fixedRootComplementPermutation permutation header fixed) //
    CoversProperSinks core.val.val header bits.val}

noncomputable def equivariantRootReturnBitsListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (header : V) (fixed : permutation.forward header = header) (core : EquivariantRootSourceCore permutation header) :
    FiniteListing (EquivariantRootReturnBits permutation header fixed core) :=
  subtypeListing (invariantPredicateListing (subtypeListing vertices (fun vertex => vertex ≠ header))
    (fixedRootComplementPermutation permutation header fixed)) _

abbrev EquivariantRootRegionFiber (permutation : LabelIso V V) (header : V)
    (fixed : permutation.forward header = header) :=
  Sigma (fun core : EquivariantRootSourceCore permutation header => EquivariantRootReturnBits permutation header fixed core)

noncomputable def equivariantRootRegionFiberListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (header : V) (fixed : permutation.forward header = header) :
    FiniteListing (EquivariantRootRegionFiber permutation header fixed) :=
  sigmaListing (equivariantRootSourceCoreListing vertices permutation header)
    (equivariantRootReturnBitsListing vertices permutation header fixed)

def equivariantRootRegionFiberLabels (permutation : LabelIso V V) (header : V)
    (fixed : permutation.forward header = header) :
    LabelIso (EquivariantRootRegionData permutation header fixed) (EquivariantRootRegionFiber permutation header fixed) where
  forward data := ⟨⟨data.val.val.fst, data.property.1⟩, ⟨⟨data.val.val.snd, data.property.2⟩, data.val.property⟩⟩
  backward data := ⟨⟨(data.fst.val, data.snd.val.val), data.snd.property⟩, data.fst.property, data.snd.val.property⟩
  left_inverse data := Subtype.ext (Subtype.ext rfl)
  right_inverse := by intro ⟨core, bits⟩; rfl

theorem equivariant_root_region_fiber_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (header : V) (fixed : permutation.forward header = header) :
    finiteCardinality ⟨equivariantRootRegionDataListing vertices permutation header fixed⟩ =
      finiteCardinality ⟨equivariantRootRegionFiberListing vertices permutation header fixed⟩ := by
  let labels := equivariantRootRegionFiberLabels permutation header fixed
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

/-- Actual invariant strong regions are counted by invariant root-source
cores and their actual invariant return sets covering all proper sinks. -/
theorem equivariant_root_region_core_return_sum (vertices : FiniteListing V) (permutation : LabelIso V V)
    (header : V) (fixed : permutation.forward header = header) :
    finiteCardinality ⟨equivariantStrongRootedGraphListing vertices permutation header⟩ =
      ((equivariantRootSourceCoreListing vertices permutation header).elements.map (fun core =>
        finiteCardinality ⟨equivariantRootReturnBitsListing vertices permutation header fixed core⟩)).sum :=
  (equivariant_root_region_data_count vertices permutation header fixed).trans
    ((equivariant_root_region_fiber_count vertices permutation header fixed).trans
      (cardinality_sigma (equivariantRootSourceCoreListing vertices permutation header)
        (fun core => ⟨equivariantRootReturnBitsListing vertices permutation header fixed core⟩)
        ⟨equivariantRootRegionFiberListing vertices permutation header fixed⟩))

theorem actual_fixed_header_region_core_return_sum (vertices : FiniteListing V) (permutation : LabelIso V V) :
    ActualFixedHeaderRegionNumber vertices permutation =
      ((equivariantRootSourceCoreListing (optionListing vertices) (protectedOptionLabels permutation) none).elements.map
        (fun core => finiteCardinality ⟨equivariantRootReturnBitsListing (optionListing vertices)
          (protectedOptionLabels permutation) none rfl core⟩)).sum :=
  equivariant_root_region_core_return_sum (optionListing vertices) (protectedOptionLabels permutation) none rfl

end ReducibleFlow.Formal


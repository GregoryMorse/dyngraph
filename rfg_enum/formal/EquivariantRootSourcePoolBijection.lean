module
public import EquivariantRootReturnFibers
public import SourceCorePoolBijection

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- The invariant condition is on the literal assembled relation.
Its equivalence to separate partition, region and header-edge conditions
is a further bridge, not an assumption in this definition. -/
abbrev EquivariantSourcePoolRegionAssembly (permutation : LabelIso V V) (header : V) :=
  {data : SourcePoolRegionAssembly V header //
    PermutationInvariant permutation (sourcePoolAssemblyRelation data.fst data.snd.fst data.snd.snd.val)}

noncomputable def equivariantSourcePoolRegionAssemblyListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (header : V) : FiniteListing (EquivariantSourcePoolRegionAssembly permutation header) :=
  subtypeListing (sourcePoolRegionAssemblyListing vertices header) _

noncomputable def equivariantRootSourcePoolAssemblyLabels (vertices : FiniteListing V)
    (permutation : LabelIso V V) (header : V) :
    LabelIso (EquivariantRootSourceCore permutation header) (EquivariantSourcePoolRegionAssembly permutation header) :=
  markedSubtypeLabels (sourceCorePoolAssemblyLabels (h := header) vertices)
    (fun core => PermutationInvariant permutation core.val)
    (fun data => PermutationInvariant permutation (sourcePoolAssemblyRelation data.fst data.snd.fst data.snd.snd.val))
    (by
      intro core
      have reconstructed := congrArg Subtype.val (source_core_pool_core_roundtrip vertices core)
      change PermutationInvariant permutation
        (sourcePoolRegionAssemblyToCore vertices (sourceCoreToPoolRegionAssembly vertices core)).val ↔
          PermutationInvariant permutation core.val
      rw [reconstructed])

theorem equivariant_root_source_pool_assembly_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (header : V) :
    finiteCardinality ⟨equivariantRootSourceCoreListing vertices permutation header⟩ =
      finiteCardinality ⟨equivariantSourcePoolRegionAssemblyListing vertices permutation header⟩ := by
  let labels := equivariantRootSourcePoolAssemblyLabels vertices permutation header
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

theorem equivariant_root_source_pool_assembly_weighted_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (header : V) (weight : EquivariantRootSourceCore permutation header → Int) :
    ((equivariantRootSourceCoreListing vertices permutation header).elements.map weight).sum =
      ((equivariantSourcePoolRegionAssemblyListing vertices permutation header).elements.map (fun data =>
        weight ((equivariantRootSourcePoolAssemblyLabels vertices permutation header).backward data))).sum :=
  weighted_sum_relabel_integer _ _ (equivariantRootSourcePoolAssemblyLabels vertices permutation header) _ _
    (fun core => congrArg weight ((equivariantRootSourcePoolAssemblyLabels vertices permutation header).left_inverse core).symm)

end ReducibleFlow.Formal


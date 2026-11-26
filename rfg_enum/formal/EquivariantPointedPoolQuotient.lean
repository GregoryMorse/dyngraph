module
public import EquivariantSourcePoolQuotientReindexing

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p z
variable {V : Type u} {P : Type p}

abbrev EquivariantPointedPartitionGeneralPoolGraph {h : V} (permutation : LabelIso V V)
    (fixed : permutation.forward h = h) (partition : EquivariantPointedPartition permutation h)
    (poolPermutation : LabelIso P P) :=
  EquivariantReachablePoolHeaderGraph (regionAssemblyHeaderOwner partition.val)
    (fixedRootComplementPermutation permutation h fixed)
    (pointedPartitionRootPermutation partition.val permutation fixed partition.property) poolPermutation

noncomputable def equivariantPointedPartitionGeneralPoolGraphListing {h : V} (pools : FiniteListing P)
    (vertices : FiniteListing V) (permutation : LabelIso V V) (fixed : permutation.forward h = h)
    (partition : EquivariantPointedPartition permutation h) (poolPermutation : LabelIso P P) :
    FiniteListing (EquivariantPointedPartitionGeneralPoolGraph permutation fixed partition poolPermutation) :=
  equivariantReachablePoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
    (partitionRootListing vertices partition.val) (regionAssemblyHeaderOwner partition.val)
    (fixedRootComplementPermutation permutation h fixed)
    (pointedPartitionRootPermutation partition.val permutation fixed partition.property) poolPermutation

abbrev EquivariantPointedPoolComponents (permutation : LabelIso V V) (h : V)
    (fixed : permutation.forward h = h) (poolPermutation : LabelIso P P) :=
  Sigma (fun partition : EquivariantPointedPartition permutation h =>
    EquivariantPointedPartitionRegions permutation fixed partition ×
      EquivariantPointedPartitionGeneralPoolGraph permutation fixed partition poolPermutation)

noncomputable def equivariantPointedPoolComponentsListing (pools : FiniteListing P) (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h)
    (poolPermutation : LabelIso P P) : FiniteListing (EquivariantPointedPoolComponents permutation h fixed poolPermutation) :=
  sigmaListing (equivariantPointedPartitionListing vertices permutation h) (fun partition =>
    productListing (equivariantPointedPartitionRegionsListing vertices permutation fixed partition)
      (equivariantReachablePoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
        (partitionRootListing vertices partition.val) (regionAssemblyHeaderOwner partition.val)
        (fixedRootComplementPermutation permutation h fixed)
        (pointedPartitionRootPermutation partition.val permutation fixed partition.property) poolPermutation))

abbrev EquivariantQuotientPoolComponents (vertices : FiniteListing V) (permutation : LabelIso V V)
    (poolPermutation : LabelIso P P) :=
  Sigma (fun partition : EquivariantSetPartition permutation =>
    EquivariantPartitionRegionFamily vertices partition ×
      EquivariantReachablePoolHeaderGraph (Quotient.mk partition.val) permutation
        (equivariantPartitionBlockPermutation partition) poolPermutation)

noncomputable def equivariantQuotientPoolComponentsListing (pools : FiniteListing P) (vertices : FiniteListing V)
    (permutation : LabelIso V V) (poolPermutation : LabelIso P P) :
    FiniteListing (EquivariantQuotientPoolComponents vertices permutation poolPermutation) :=
  sigmaListing (equivariantSetPartitionListing vertices permutation) (fun partition =>
    productListing (equivariantPartitionRegionFamilyListing vertices partition)
      (equivariantReachablePoolHeaderGraphListing pools vertices (quotientListing vertices partition.val)
        (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) poolPermutation))

def equivariantRootSystemPayloadEraseLabels (vertices : FiniteListing V) (permutation : LabelIso V V)
    (payload : EquivariantSetPartition permutation → Type z) :
    LabelIso
      (Sigma (fun system : EquivariantPartitionRootSystems permutation =>
        EquivariantDecoratedRootSystemFiber vertices system × payload system.fst))
      (Sigma (fun partition : EquivariantSetPartition permutation =>
        EquivariantPartitionRegionFamily vertices partition × payload partition)) where
  forward data := ⟨data.fst.fst, data.snd.fst.val, data.snd.snd⟩
  backward data := ⟨⟨data.fst, equivariantPartitionRegionHeaders vertices data.fst data.snd.fst⟩,
    ⟨data.snd.fst, fun _ => rfl⟩, data.snd.snd⟩
  left_inverse := by
    intro ⟨⟨partition, ⟨system, commutes⟩⟩, ⟨⟨regions, headers⟩, value⟩⟩
    let predicate := fun (system : EquivariantPartitionRootSystem partition)
      (data : EquivariantPartitionRegionFamily vertices partition × payload partition) =>
        ∀ block, (data.fst.val block).fst = system.val block
    have same : equivariantPartitionRegionHeaders vertices partition regions =
        (⟨system, commutes⟩ : EquivariantPartitionRootSystem partition) := Subtype.ext (funext headers)
    have inner := sigma_subtype_components_ext predicate
      (first := ⟨equivariantPartitionRegionHeaders vertices partition regions, ⟨(regions, value), fun _ => rfl⟩⟩)
      (second := ⟨⟨system, commutes⟩, ⟨(regions, value), headers⟩⟩) same rfl
    exact congrArg (fun data : Sigma (fun system => {data // predicate system data}) =>
      (⟨⟨partition, data.fst⟩, ⟨data.snd.val.fst, data.snd.property⟩, data.snd.val.snd⟩ :
        Sigma (fun system : EquivariantPartitionRootSystems permutation =>
          EquivariantDecoratedRootSystemFiber vertices system × payload system.fst))) inner
  right_inverse := by
    intro ⟨partition, regions, value⟩
    rfl

def equivariantPointedQuotientGeneralPoolLabels {h : V} (permutation : LabelIso V V)
    (fixed : permutation.forward h = h) (partition : EquivariantPointedPartition permutation h)
    (poolPermutation : LabelIso P P) :
    LabelIso (EquivariantPointedPartitionGeneralPoolGraph permutation fixed partition poolPermutation)
      (EquivariantReachablePoolHeaderGraph (Quotient.mk (pointedComplementSetoid partition.val))
        (fixedRootComplementPermutation permutation h fixed)
        (equivariantPartitionBlockPermutation (equivariantPointedComplementPartition permutation fixed partition))
        poolPermutation) :=
  equivariantReachableHeaderTransportLabels (LabelIso.identity (RootComplement h))
    (pointedPartitionQuotientHeaderLabels partition.val)
    (regionAssemblyHeaderOwner partition.val) (Quotient.mk (pointedComplementSetoid partition.val))
    (pointed_quotient_header_owner partition.val)
    (fixedRootComplementPermutation permutation h fixed) (fixedRootComplementPermutation permutation h fixed)
    (pointedPartitionRootPermutation partition.val permutation fixed partition.property)
    (equivariantPartitionBlockPermutation (equivariantPointedComplementPartition permutation fixed partition))
    poolPermutation (fun _ => rfl) (equivariant_pointed_quotient_header_commutes permutation fixed partition)

noncomputable def equivariantPointedPoolQuotientLabels {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h) (poolPermutation : LabelIso P P) :
    LabelIso (EquivariantPointedPoolComponents permutation h fixed poolPermutation)
      (EquivariantQuotientPoolComponents (subtypeListing vertices (fun v => v ≠ h))
        (fixedRootComplementPermutation permutation h fixed) poolPermutation) :=
  (sigmaFiberwiseLabels
    (fun partition => EquivariantPointedPartitionRegions permutation fixed partition ×
      EquivariantPointedPartitionGeneralPoolGraph permutation fixed partition poolPermutation)
    (fun partition => EquivariantDecoratedRootSystemFiber (subtypeListing vertices (fun v => v ≠ h))
      ((equivariantPointedComplementRootSystemLabels permutation fixed).forward partition) ×
      EquivariantReachablePoolHeaderGraph
        (Quotient.mk ((equivariantPointedComplementRootSystemLabels permutation fixed).forward partition).fst.val)
        (fixedRootComplementPermutation permutation h fixed)
        (equivariantPartitionBlockPermutation
          ((equivariantPointedComplementRootSystemLabels permutation fixed).forward partition).fst) poolPermutation)
    (fun partition => productTransportLabels
      (equivariantPointedDecorationFiberLabels vertices permutation fixed partition)
      (equivariantPointedQuotientGeneralPoolLabels permutation fixed partition poolPermutation))).trans
    ((dependentSigmaReindexLabels (equivariantPointedComplementRootSystemLabels permutation fixed)
      (fun system => EquivariantDecoratedRootSystemFiber (subtypeListing vertices (fun v => v ≠ h)) system ×
        EquivariantReachablePoolHeaderGraph (Quotient.mk system.fst.val)
          (fixedRootComplementPermutation permutation h fixed)
          (equivariantPartitionBlockPermutation system.fst) poolPermutation)).trans
      (equivariantRootSystemPayloadEraseLabels (subtypeListing vertices (fun v => v ≠ h))
        (fixedRootComplementPermutation permutation h fixed)
        (fun partition => EquivariantReachablePoolHeaderGraph (Quotient.mk partition.val)
          (fixedRootComplementPermutation permutation h fixed)
          (equivariantPartitionBlockPermutation partition) poolPermutation)))

theorem equivariant_pointed_pool_quotient_count (pools : FiniteListing P) (vertices : FiniteListing V)
    (permutation : LabelIso V V) {h : V} (fixed : permutation.forward h = h) (poolPermutation : LabelIso P P) :
    finiteCardinality ⟨equivariantPointedPoolComponentsListing pools vertices permutation h fixed poolPermutation⟩ =
      finiteCardinality ⟨equivariantQuotientPoolComponentsListing pools (subtypeListing vertices (fun v => v ≠ h))
        (fixedRootComplementPermutation permutation h fixed) poolPermutation⟩ := by
  let labels := equivariantPointedPoolQuotientLabels vertices permutation fixed poolPermutation
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

end ReducibleFlow.Formal


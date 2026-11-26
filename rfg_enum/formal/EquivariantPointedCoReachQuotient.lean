module
public import EquivariantPointedPoolQuotient
public import EquivariantPointedCoReachRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

abbrev EquivariantPointedPartitionCoReachPoolGraph {h : V} (permutation : LabelIso V V)
    (fixed : permutation.forward h = h) (partition : EquivariantPointedPartition permutation h)
    (poolPermutation : LabelIso P P) (exit : RootComplement h) :=
  EquivariantCoReachPointedPoolHeaderGraph (regionAssemblyHeaderOwner partition.val)
    (fixedRootComplementPermutation permutation h fixed)
    (pointedPartitionRootPermutation partition.val permutation fixed partition.property) poolPermutation
    (regionAssemblyHeaderOwner partition.val exit)

noncomputable def equivariantPointedPartitionCoReachPoolGraphListing {h : V} (pools : FiniteListing P)
    (vertices : FiniteListing V) (permutation : LabelIso V V) (fixed : permutation.forward h = h)
    (partition : EquivariantPointedPartition permutation h) (poolPermutation : LabelIso P P)
    (exit : RootComplement h) :
    FiniteListing (EquivariantPointedPartitionCoReachPoolGraph permutation fixed partition poolPermutation exit) :=
  equivariantCoReachPointedPoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
    (partitionRootListing vertices partition.val) (regionAssemblyHeaderOwner partition.val)
    (fixedRootComplementPermutation permutation h fixed)
    (pointedPartitionRootPermutation partition.val permutation fixed partition.property) poolPermutation
    (regionAssemblyHeaderOwner partition.val exit)

abbrev EquivariantPointedCoReachPoolComponents (permutation : LabelIso V V) (h : V)
    (fixed : permutation.forward h = h) (poolPermutation : LabelIso P P) (exit : RootComplement h) :=
  Sigma (fun partition : EquivariantPointedPartition permutation h =>
    EquivariantPointedPartitionRegions permutation fixed partition ×
      EquivariantPointedPartitionCoReachPoolGraph permutation fixed partition poolPermutation exit)

noncomputable def equivariantPointedCoReachPoolComponentsListing (pools : FiniteListing P)
    (vertices : FiniteListing V) (permutation : LabelIso V V) (h : V)
    (fixed : permutation.forward h = h) (poolPermutation : LabelIso P P) (exit : RootComplement h) :
    FiniteListing (EquivariantPointedCoReachPoolComponents permutation h fixed poolPermutation exit) :=
  sigmaListing (equivariantPointedPartitionListing vertices permutation h) (fun partition =>
    productListing (equivariantPointedPartitionRegionsListing vertices permutation fixed partition)
      (equivariantPointedPartitionCoReachPoolGraphListing pools vertices permutation fixed partition poolPermutation exit))

abbrev EquivariantQuotientCoReachPoolComponents (vertices : FiniteListing V)
    (permutation : LabelIso V V) (poolPermutation : LabelIso P P) (exit : V) :=
  Sigma (fun partition : EquivariantSetPartition permutation =>
    EquivariantPartitionRegionFamily vertices partition ×
      EquivariantCoReachPointedPoolHeaderGraph (Quotient.mk partition.val) permutation
        (equivariantPartitionBlockPermutation partition) poolPermutation (Quotient.mk partition.val exit))

noncomputable def equivariantQuotientCoReachPoolComponentsListing (pools : FiniteListing P)
    (vertices : FiniteListing V) (permutation : LabelIso V V) (poolPermutation : LabelIso P P) (exit : V) :
    FiniteListing (EquivariantQuotientCoReachPoolComponents vertices permutation poolPermutation exit) :=
  sigmaListing (equivariantSetPartitionListing vertices permutation) (fun partition =>
    productListing (equivariantPartitionRegionFamilyListing vertices partition)
      (equivariantCoReachPointedPoolHeaderGraphListing pools vertices (quotientListing vertices partition.val)
        (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition)
        poolPermutation (Quotient.mk partition.val exit)))

def equivariantPointedQuotientCoReachPoolLabels {h : V} (permutation : LabelIso V V)
    (fixed : permutation.forward h = h) (partition : EquivariantPointedPartition permutation h)
    (poolPermutation : LabelIso P P) (exit : RootComplement h) :
    LabelIso (EquivariantPointedPartitionCoReachPoolGraph permutation fixed partition poolPermutation exit)
      (EquivariantCoReachPointedPoolHeaderGraph (Quotient.mk (pointedComplementSetoid partition.val))
        (fixedRootComplementPermutation permutation h fixed)
        (equivariantPartitionBlockPermutation (equivariantPointedComplementPartition permutation fixed partition))
        poolPermutation (Quotient.mk (pointedComplementSetoid partition.val) exit)) :=
  ⟨transportEquivariantCoReachPointedPoolGraph (LabelIso.identity (RootComplement h))
      (pointedPartitionQuotientHeaderLabels partition.val)
      (regionAssemblyHeaderOwner partition.val) (Quotient.mk (pointedComplementSetoid partition.val))
      (pointed_quotient_header_owner partition.val)
      (fixedRootComplementPermutation permutation h fixed) (fixedRootComplementPermutation permutation h fixed)
      (pointedPartitionRootPermutation partition.val permutation fixed partition.property)
      (equivariantPartitionBlockPermutation (equivariantPointedComplementPartition permutation fixed partition))
      poolPermutation (fun _ => rfl) (equivariant_pointed_quotient_header_commutes permutation fixed partition)
      (regionAssemblyHeaderOwner partition.val exit) (Quotient.mk (pointedComplementSetoid partition.val) exit)
      (pointed_quotient_header_owner partition.val exit),
    transportEquivariantCoReachPointedPoolGraph (LabelIso.identity (RootComplement h)).symm
      (pointedPartitionQuotientHeaderLabels partition.val).symm
      (Quotient.mk (pointedComplementSetoid partition.val)) (regionAssemblyHeaderOwner partition.val)
      (fun v => (header_owner_backward (LabelIso.identity (RootComplement h))
        (pointedPartitionQuotientHeaderLabels partition.val) _ _ (pointed_quotient_header_owner partition.val) v).symm)
      (fixedRootComplementPermutation permutation h fixed) (fixedRootComplementPermutation permutation h fixed)
      (equivariantPartitionBlockPermutation (equivariantPointedComplementPartition permutation fixed partition))
      (pointedPartitionRootPermutation partition.val permutation fixed partition.property)
      poolPermutation (fun _ => rfl)
      (conjugate_backward_commutes (pointedPartitionQuotientHeaderLabels partition.val) _ _
        (equivariant_pointed_quotient_header_commutes permutation fixed partition))
      (Quotient.mk (pointedComplementSetoid partition.val) exit) (regionAssemblyHeaderOwner partition.val exit)
      (label_iso_backward_root (pointedPartitionQuotientHeaderLabels partition.val)
        (pointed_quotient_header_owner partition.val exit)),
    transport_equivariant_coreach_pointed_pool_roundtrip (LabelIso.identity (RootComplement h))
      (pointedPartitionQuotientHeaderLabels partition.val) _ _ (pointed_quotient_header_owner partition.val)
      (fixedRootComplementPermutation permutation h fixed) (fixedRootComplementPermutation permutation h fixed)
      (pointedPartitionRootPermutation partition.val permutation fixed partition.property)
      (equivariantPartitionBlockPermutation (equivariantPointedComplementPartition permutation fixed partition))
      poolPermutation (fun _ => rfl)
      (equivariant_pointed_quotient_header_commutes permutation fixed partition) _ _
      (pointed_quotient_header_owner partition.val exit),
    transport_equivariant_coreach_pointed_pool_roundtrip (LabelIso.identity (RootComplement h)).symm
      (pointedPartitionQuotientHeaderLabels partition.val).symm _ _
      (fun v => (header_owner_backward (LabelIso.identity (RootComplement h))
        (pointedPartitionQuotientHeaderLabels partition.val) _ _ (pointed_quotient_header_owner partition.val) v).symm)
      (fixedRootComplementPermutation permutation h fixed) (fixedRootComplementPermutation permutation h fixed)
      (equivariantPartitionBlockPermutation (equivariantPointedComplementPartition permutation fixed partition))
      (pointedPartitionRootPermutation partition.val permutation fixed partition.property)
      poolPermutation (fun _ => rfl)
      (conjugate_backward_commutes (pointedPartitionQuotientHeaderLabels partition.val) _ _
        (equivariant_pointed_quotient_header_commutes permutation fixed partition)) _ _
      (label_iso_backward_root (pointedPartitionQuotientHeaderLabels partition.val)
        (pointed_quotient_header_owner partition.val exit))⟩

noncomputable def equivariantPointedCoReachPoolQuotientLabels {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h) (poolPermutation : LabelIso P P)
    (exit : RootComplement h) :
    LabelIso (EquivariantPointedCoReachPoolComponents permutation h fixed poolPermutation exit)
      (EquivariantQuotientCoReachPoolComponents (subtypeListing vertices (fun v => v ≠ h))
        (fixedRootComplementPermutation permutation h fixed) poolPermutation exit) :=
  (sigmaFiberwiseLabels
    (fun partition => EquivariantPointedPartitionRegions permutation fixed partition ×
      EquivariantPointedPartitionCoReachPoolGraph permutation fixed partition poolPermutation exit)
    (fun partition => EquivariantDecoratedRootSystemFiber (subtypeListing vertices (fun v => v ≠ h))
      ((equivariantPointedComplementRootSystemLabels permutation fixed).forward partition) ×
      EquivariantCoReachPointedPoolHeaderGraph
        (Quotient.mk ((equivariantPointedComplementRootSystemLabels permutation fixed).forward partition).fst.val)
        (fixedRootComplementPermutation permutation h fixed)
        (equivariantPartitionBlockPermutation
          ((equivariantPointedComplementRootSystemLabels permutation fixed).forward partition).fst)
        poolPermutation (Quotient.mk (pointedComplementSetoid partition.val) exit))
    (fun partition => productTransportLabels
      (equivariantPointedDecorationFiberLabels vertices permutation fixed partition)
      (equivariantPointedQuotientCoReachPoolLabels permutation fixed partition poolPermutation exit))).trans
    ((dependentSigmaReindexLabels (equivariantPointedComplementRootSystemLabels permutation fixed)
      (fun system => EquivariantDecoratedRootSystemFiber (subtypeListing vertices (fun v => v ≠ h)) system ×
        EquivariantCoReachPointedPoolHeaderGraph (Quotient.mk system.fst.val)
          (fixedRootComplementPermutation permutation h fixed)
          (equivariantPartitionBlockPermutation system.fst) poolPermutation (Quotient.mk system.fst.val exit))).trans
      (equivariantRootSystemPayloadEraseLabels (subtypeListing vertices (fun v => v ≠ h))
        (fixedRootComplementPermutation permutation h fixed)
        (fun partition => EquivariantCoReachPointedPoolHeaderGraph (Quotient.mk partition.val)
          (fixedRootComplementPermutation permutation h fixed)
          (equivariantPartitionBlockPermutation partition) poolPermutation (Quotient.mk partition.val exit))))

theorem equivariant_pointed_coreach_pool_quotient_count (pools : FiniteListing P) (vertices : FiniteListing V)
    (permutation : LabelIso V V) {h : V} (fixed : permutation.forward h = h)
    (poolPermutation : LabelIso P P) (exit : RootComplement h) :
    finiteCardinality ⟨equivariantPointedCoReachPoolComponentsListing pools vertices permutation h fixed poolPermutation exit⟩ =
      finiteCardinality ⟨equivariantQuotientCoReachPoolComponentsListing pools
        (subtypeListing vertices (fun v => v ≠ h)) (fixedRootComplementPermutation permutation h fixed) poolPermutation exit⟩ := by
  let labels := equivariantPointedCoReachPoolQuotientLabels vertices permutation fixed poolPermutation exit
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

end ReducibleFlow.Formal


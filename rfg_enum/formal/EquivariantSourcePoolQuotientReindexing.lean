module
public import EquivariantPointedDecorationReindexing
public import EquivariantReachableHeaderTransport
public import EquivariantSourcePoolComponentCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w v z
variable {V : Type u}

def productTransportLabels {A : Type u} {B : Type w} {C : Type v} {D : Type z}
    (first : LabelIso A B) (second : LabelIso C D) : LabelIso (A × C) (B × D) where
  forward data := (first.forward data.fst, second.forward data.snd)
  backward data := (first.backward data.fst, second.backward data.snd)
  left_inverse data := Prod.ext (first.left_inverse data.fst) (second.left_inverse data.snd)
  right_inverse data := Prod.ext (first.right_inverse data.fst) (second.right_inverse data.snd)

abbrev EquivariantQuotientSourcePoolGraph {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) :=
  EquivariantReachablePoolHeaderGraph (Quotient.mk partition.val) permutation
    (equivariantPartitionBlockPermutation partition) sourceRootPoolPermutation

abbrev EquivariantQuotientSourcePoolComponents (vertices : FiniteListing V) (permutation : LabelIso V V) :=
  Sigma (fun partition : EquivariantSetPartition permutation =>
    EquivariantPartitionRegionFamily vertices partition × EquivariantQuotientSourcePoolGraph partition)

abbrev EquivariantRootSystemSourcePoolComponents (vertices : FiniteListing V) (permutation : LabelIso V V) :=
  Sigma (fun system : EquivariantPartitionRootSystems permutation =>
    EquivariantDecoratedRootSystemFiber vertices system × EquivariantQuotientSourcePoolGraph system.fst)

def equivariantSourcePoolRootSystemEraseLabels (vertices : FiniteListing V) (permutation : LabelIso V V) :
    LabelIso (EquivariantRootSystemSourcePoolComponents vertices permutation)
      (EquivariantQuotientSourcePoolComponents vertices permutation) where
  forward data := ⟨data.fst.fst, data.snd.fst.val, data.snd.snd⟩
  backward data := ⟨⟨data.fst, equivariantPartitionRegionHeaders vertices data.fst data.snd.fst⟩,
    ⟨data.snd.fst, fun _ => rfl⟩, data.snd.snd⟩
  left_inverse := by
    intro ⟨⟨partition, ⟨system, commutes⟩⟩, ⟨⟨regions, headers⟩, graph⟩⟩
    let predicate := fun (system : EquivariantPartitionRootSystem partition)
      (data : EquivariantPartitionRegionFamily vertices partition × EquivariantQuotientSourcePoolGraph partition) =>
        ∀ block, (data.fst.val block).fst = system.val block
    have same : equivariantPartitionRegionHeaders vertices partition regions =
        (⟨system, commutes⟩ : EquivariantPartitionRootSystem partition) := Subtype.ext (funext headers)
    have inner := sigma_subtype_components_ext predicate
      (first := ⟨equivariantPartitionRegionHeaders vertices partition regions, ⟨(regions, graph), fun _ => rfl⟩⟩)
      (second := ⟨⟨system, commutes⟩, ⟨(regions, graph), headers⟩⟩) same rfl
    exact congrArg (fun data : Sigma (fun system => {value // predicate system value}) =>
      (⟨⟨partition, data.fst⟩, ⟨data.snd.val.fst, data.snd.property⟩, data.snd.val.snd⟩ :
        EquivariantRootSystemSourcePoolComponents vertices permutation)) inner
  right_inverse := by
    intro ⟨partition, regions, graph⟩
    rfl

noncomputable def equivariantSourcePoolQuotientLabels {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h) :
    LabelIso (EquivariantSourcePoolComponents permutation h fixed)
      (EquivariantQuotientSourcePoolComponents (subtypeListing vertices (fun v => v ≠ h))
        (fixedRootComplementPermutation permutation h fixed)) :=
  (sigmaFiberwiseLabels
    (fun partition => EquivariantPointedPartitionRegions permutation fixed partition ×
      EquivariantPointedPartitionPoolGraph permutation fixed partition)
    (fun partition => EquivariantDecoratedRootSystemFiber (subtypeListing vertices (fun v => v ≠ h))
        ((equivariantPointedComplementRootSystemLabels permutation fixed).forward partition) ×
      EquivariantQuotientSourcePoolGraph
        ((equivariantPointedComplementRootSystemLabels permutation fixed).forward partition).fst)
    (fun partition => productTransportLabels
      (equivariantPointedDecorationFiberLabels vertices permutation fixed partition)
      (equivariantPointedQuotientPoolGraphLabels permutation fixed partition))).trans
    ((dependentSigmaReindexLabels (equivariantPointedComplementRootSystemLabels permutation fixed)
      (fun system => EquivariantDecoratedRootSystemFiber (subtypeListing vertices (fun v => v ≠ h)) system ×
        EquivariantQuotientSourcePoolGraph system.fst)).trans
      (equivariantSourcePoolRootSystemEraseLabels (subtypeListing vertices (fun v => v ≠ h))
        (fixedRootComplementPermutation permutation h fixed)))

noncomputable def equivariantQuotientSourcePoolComponentsListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) : FiniteListing (EquivariantQuotientSourcePoolComponents vertices permutation) :=
  sigmaListing (equivariantSetPartitionListing vertices permutation) (fun partition =>
    productListing (equivariantPartitionRegionFamilyListing vertices partition)
      (equivariantReachablePoolHeaderGraphListing unitListing vertices (quotientListing vertices partition.val)
        (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) sourceRootPoolPermutation))

theorem equivariant_source_pool_quotient_count {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h) :
    finiteCardinality ⟨equivariantSourcePoolComponentsListing vertices permutation h fixed⟩ =
      finiteCardinality ⟨equivariantQuotientSourcePoolComponentsListing (subtypeListing vertices (fun v => v ≠ h))
        (fixedRootComplementPermutation permutation h fixed)⟩ := by
  let labels := equivariantSourcePoolQuotientLabels vertices permutation fixed
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

noncomputable def equivariantRootSourceQuotientLabels {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h) :
    LabelIso (EquivariantRootSourceCore permutation h)
      (EquivariantQuotientSourcePoolComponents (subtypeListing vertices (fun v => v ≠ h))
        (fixedRootComplementPermutation permutation h fixed)) :=
  (equivariantRootSourceComponentLabels vertices permutation h fixed).trans
    (equivariantSourcePoolQuotientLabels vertices permutation fixed)

theorem equivariant_root_source_quotient_count {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h) :
    finiteCardinality ⟨equivariantRootSourceCoreListing vertices permutation h⟩ =
      finiteCardinality ⟨equivariantQuotientSourcePoolComponentsListing (subtypeListing vertices (fun v => v ≠ h))
        (fixedRootComplementPermutation permutation h fixed)⟩ :=
  (equivariant_root_source_component_count vertices permutation h fixed).trans
    (equivariant_source_pool_quotient_count vertices permutation fixed)

theorem equivariant_root_source_quotient_weighted_sum {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h)
    (weight : EquivariantRootSourceCore permutation h → Nat) :
    ((equivariantRootSourceCoreListing vertices permutation h).elements.map weight).sum =
      ((equivariantQuotientSourcePoolComponentsListing (subtypeListing vertices (fun v => v ≠ h))
        (fixedRootComplementPermutation permutation h fixed)).elements.map (fun data =>
          weight ((equivariantRootSourceQuotientLabels vertices permutation fixed).backward data))).sum :=
  weighted_sum_relabel _ _ (equivariantRootSourceQuotientLabels vertices permutation fixed) _ _
    (fun core => congrArg weight ((equivariantRootSourceQuotientLabels vertices permutation fixed).left_inverse core).symm)

theorem equivariant_root_region_quotient_return_sum {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h) :
    finiteCardinality ⟨equivariantStrongRootedGraphListing vertices permutation h⟩ =
      ((equivariantQuotientSourcePoolComponentsListing (subtypeListing vertices (fun v => v ≠ h))
        (fixedRootComplementPermutation permutation h fixed)).elements.map (fun data =>
          finiteCardinality ⟨equivariantRootReturnBitsListing vertices permutation h fixed
            ((equivariantRootSourceQuotientLabels vertices permutation fixed).backward data)⟩)).sum :=
  (equivariant_root_region_core_return_sum vertices permutation h fixed).trans
    (equivariant_root_source_quotient_weighted_sum vertices permutation fixed
      (fun core => finiteCardinality ⟨equivariantRootReturnBitsListing vertices permutation h fixed core⟩))

end ReducibleFlow.Formal


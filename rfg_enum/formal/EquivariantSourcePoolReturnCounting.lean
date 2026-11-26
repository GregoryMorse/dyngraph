module
public import EquivariantSourcePoolComponentCounting
public import SourcePoolSinkReturns

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev EquivariantPartitionSinkReturnBits {h : V} (permutation : LabelIso V V)
    (fixed : permutation.forward h = h) (partition : EquivariantPointedPartition permutation h)
    (graph : EquivariantPointedPartitionPoolGraph permutation fixed partition) :=
  {bits : InvariantPredicate (fixedRootComplementPermutation permutation h fixed) //
    CoversPartitionSinks partition.val graph.val.val bits.val}

noncomputable def equivariantPartitionSinkReturnBitsListing {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h)
    (partition : EquivariantPointedPartition permutation h)
    (graph : EquivariantPointedPartitionPoolGraph permutation fixed partition) :
    FiniteListing (EquivariantPartitionSinkReturnBits permutation fixed partition graph) :=
  subtypeListing (invariantPredicateListing (subtypeListing vertices (fun v => v ≠ h))
    (fixedRootComplementPermutation permutation h fixed)) _

noncomputable def equivariantSourceComponentReturnLabels (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h)
    (data : EquivariantSourcePoolComponents permutation h fixed) :
    LabelIso (EquivariantRootReturnBits permutation h fixed
      ((equivariantRootSourceComponentLabels vertices permutation h fixed).backward data))
      (EquivariantPartitionSinkReturnBits permutation fixed data.fst data.snd.snd) where
  forward bits := ⟨bits.val,
    (source_pool_assembly_return_coverage_iff vertices data.fst.val data.snd.fst.val
      ⟨data.snd.snd.val.val, data.snd.snd.property⟩ bits.val.val).mp bits.property⟩
  backward bits := ⟨bits.val,
    (source_pool_assembly_return_coverage_iff vertices data.fst.val data.snd.fst.val
      ⟨data.snd.snd.val.val, data.snd.snd.property⟩ bits.val.val).mpr bits.property⟩
  left_inverse _bits := Subtype.ext rfl
  right_inverse _bits := Subtype.ext rfl

theorem equivariant_source_component_return_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h)
    (data : EquivariantSourcePoolComponents permutation h fixed) :
    finiteCardinality ⟨equivariantRootReturnBitsListing vertices permutation h fixed
      ((equivariantRootSourceComponentLabels vertices permutation h fixed).backward data)⟩ =
      finiteCardinality ⟨equivariantPartitionSinkReturnBitsListing vertices permutation fixed data.fst data.snd.snd⟩ := by
  let labels := equivariantSourceComponentReturnLabels vertices permutation h fixed data
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

theorem equivariant_root_region_partition_return_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h) :
    finiteCardinality ⟨equivariantStrongRootedGraphListing vertices permutation h⟩ =
      ((equivariantSourcePoolComponentsListing vertices permutation h fixed).elements.map (fun data =>
        finiteCardinality ⟨equivariantPartitionSinkReturnBitsListing vertices permutation fixed data.fst data.snd.snd⟩)).sum :=
  (equivariant_root_region_component_return_sum vertices permutation h fixed).trans
    (congrArg List.sum (List.map_congr_left (fun data _ =>
      equivariant_source_component_return_count vertices permutation h fixed data)))

theorem equivariant_source_pool_return_grouping (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h) :
    ((equivariantSourcePoolComponentsListing vertices permutation h fixed).elements.map (fun data =>
      finiteCardinality ⟨equivariantPartitionSinkReturnBitsListing vertices permutation fixed data.fst data.snd.snd⟩)).sum =
      ((equivariantPointedPartitionListing vertices permutation h).elements.map (fun partition =>
        finiteCardinality ⟨equivariantPointedPartitionRegionsListing vertices permutation fixed partition⟩ *
          ((equivariantPointedPartitionPoolGraphListing vertices permutation fixed partition).elements.map (fun graph =>
            finiteCardinality ⟨equivariantPartitionSinkReturnBitsListing vertices permutation fixed partition graph⟩)).sum)).sum := by
  have grouped := weighted_sigma_sum (equivariantPointedPartitionListing vertices permutation h)
    (fun partition => productListing (equivariantPointedPartitionRegionsListing vertices permutation fixed partition)
      (equivariantPointedPartitionPoolGraphListing vertices permutation fixed partition))
    (fun data => finiteCardinality ⟨equivariantPartitionSinkReturnBitsListing vertices permutation fixed data.fst data.snd.snd⟩)
  apply grouped.trans
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  let regions := equivariantPointedPartitionRegionsListing vertices permutation fixed partition
  let graphs := equivariantPointedPartitionPoolGraphListing vertices permutation fixed partition
  let weight := fun graph => finiteCardinality ⟨equivariantPartitionSinkReturnBitsListing vertices permutation fixed partition graph⟩
  have productSum := weighted_product_sum regions graphs (fun pair => weight pair.snd)
  exact productSum.trans ((sum_map_constant regions.elements (graphs.elements.map weight).sum).trans
    (congrArg (fun count => count * (graphs.elements.map weight).sum)
      (cardinality_from_listing ⟨regions⟩ regions).symm))

/-- Exact invariant W-region count, factored into compatible local regions
and reachable invariant header graphs with their sink-covering return sets.
The formula includes the singleton root without a special nonempty rule. -/
theorem equivariant_root_region_component_factorization (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h) :
    finiteCardinality ⟨equivariantStrongRootedGraphListing vertices permutation h⟩ =
      ((equivariantPointedPartitionListing vertices permutation h).elements.map (fun partition =>
        finiteCardinality ⟨equivariantPointedPartitionRegionsListing vertices permutation fixed partition⟩ *
          ((equivariantPointedPartitionPoolGraphListing vertices permutation fixed partition).elements.map (fun graph =>
            finiteCardinality ⟨equivariantPartitionSinkReturnBitsListing vertices permutation fixed partition graph⟩)).sum)).sum :=
  (equivariant_root_region_partition_return_sum vertices permutation h fixed).trans
    (equivariant_source_pool_return_grouping vertices permutation h fixed)

theorem actual_fixed_header_region_component_factorization (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    ActualFixedHeaderRegionNumber vertices permutation =
      ((equivariantPointedPartitionListing (optionListing vertices) (protectedOptionLabels permutation) none).elements.map
        (fun partition =>
          finiteCardinality ⟨equivariantPointedPartitionRegionsListing (optionListing vertices) (protectedOptionLabels permutation) rfl partition⟩ *
            ((equivariantPointedPartitionPoolGraphListing (optionListing vertices) (protectedOptionLabels permutation) rfl partition).elements.map
              (fun graph => finiteCardinality ⟨equivariantPartitionSinkReturnBitsListing (optionListing vertices)
                (protectedOptionLabels permutation) rfl partition graph⟩)).sum)).sum :=
  equivariant_root_region_component_factorization (optionListing vertices) (protectedOptionLabels permutation) none rfl

end ReducibleFlow.Formal


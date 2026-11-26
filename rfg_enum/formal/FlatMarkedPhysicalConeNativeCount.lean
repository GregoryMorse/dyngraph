module
public import FlatMarkedGlobalFrameBijection
public import FlatMarkedShellNativeProduct
public import FiniteLabeling

@[expose] public section

/-! Native cone/shell factors on ARBITRARY physical finite carriers. Exact
rooted label transport connects the whole family to executable SSD tables. -/
namespace ReducibleFlow.Formal
universe u w
variable {V : Type u} {W : Type w}

noncomputable def flatMarkedSingleSourceDAGTransport (labels : LabelIso V W) {h : V} {j : W}
    (roots : labels.forward h = j)
    (graph : {dag : DAGraph V // ∀ v, Source dag.val v ↔ v = h}) :
    {dag : DAGraph W // ∀ v, Source dag.val v ↔ v = j} := by
  let dag := transportDAG labels graph.val
  let iso := transportedRelationIso labels graph.val.val
  refine ⟨dag, ?_⟩
  intro v
  have sources := iso_source_iff iso (labels.backward v)
  change Source graph.val.val (labels.backward v) ↔ Source dag.val (labels.forward (labels.backward v)) at sources
  rw [labels.right_inverse, graph.property] at sources
  refine sources.symm.trans ?_
  constructor
  · intro same
    exact (labels.right_inverse v).symm.trans ((congrArg labels.forward same).trans roots)
  · intro same
    apply label_iso_injective labels
    exact (labels.right_inverse v).trans (same.trans roots.symm)

noncomputable def flatMarkedSingleSourceDAGLabels (labels : LabelIso V W) {h : V} {j : W}
    (roots : labels.forward h = j) :
    LabelIso {dag : DAGraph V // ∀ v, Source dag.val v ↔ v = h}
      {dag : DAGraph W // ∀ v, Source dag.val v ↔ v = j} where
  forward := flatMarkedSingleSourceDAGTransport labels roots
  backward := flatMarkedSingleSourceDAGTransport labels.symm (label_iso_backward_root labels roots)
  left_inverse := fun graph => Subtype.ext (transported_dag_roundtrip labels graph.val)
  right_inverse := fun graph => Subtype.ext (transported_dag_roundtrip labels.symm graph.val)

theorem flat_marked_cone_whole_count_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) {h : V} {j : W} (roots : labels.forward h = j) :
    finiteCardinality ⟨flatMarkedConeListing source h⟩ = finiteCardinality ⟨flatMarkedConeListing target j⟩ := by
  rw [flat_marked_cone_whole_weighted_count source h, flat_marked_cone_whole_weighted_count target j]
  apply weighted_sum_relabel _ _ (flatMarkedSingleSourceDAGLabels labels roots)
  intro graph
  have size := bijection_listing_length source target labels.forward labels.backward labels.left_inverse labels.right_inverse
  have sinks := transported_dag_sink_count source target labels graph.val
  change 2 ^ (source.elements.length - selectionSize source.elements (Sink graph.val.val)) =
    2 ^ (target.elements.length - selectionSize target.elements (Sink (transportDAG labels graph.val).val))
  rw [size, sinks]

theorem flat_marked_physical_cone_native_count (vertices : FiniteListing V) (portal : V) :
    finiteCardinality ⟨flatMarkedConeListing vertices portal⟩ = (flatMarkedConeNative vertices.elements.length).toNat := by
  let n := vertices.elements.length - 1
  let canonical := sumListing unitListing (finListing n)
  have positive := finite_listing_positive vertices portal
  have size : vertices.elements.length = canonical.elements.length := by
    simp only [canonical, sumListing, List.length_append, List.length_map, unitListing, List.length_cons, List.length_nil, fin_listing_length]
    dsimp only [n]
    omega
  let labels := equalSizeRootedLabelIso vertices canonical size portal (.inl ())
  have roots : labels.forward portal = .inl () := equal_size_rooted_labels vertices canonical size
  rw [flat_marked_cone_whole_count_relabel vertices canonical labels roots]
  have counted := flat_marked_cone_native_nat_count n
  have fullSize : n + 1 = vertices.elements.length := by dsimp only [n]; omega
  rw [fullSize] at counted
  exact counted

theorem flat_marked_physical_shell_factor_native_count {C L P : Type u}
    (cones : FiniteListing C) (limbos : FiniteListing L) (pool : FiniteListing P) (portal : C) :
    finiteCardinality ⟨flatMarkedShellFactorListing cones limbos pool portal⟩ =
      flatMarkedFixedCoreShellNative cones.elements.length limbos.elements.length pool.elements.length := by
  rw [cardinality_product ⟨flatMarkedConeListing cones portal⟩
      ⟨productListing (flatMarkedLimboListing limbos pool) (flatMarkedPortalBitsListing pool)⟩,
    cardinality_product ⟨flatMarkedLimboListing limbos pool⟩ ⟨flatMarkedPortalBitsListing pool⟩,
    flat_marked_physical_cone_native_count cones portal, flat_marked_limbo_general_native_count limbos pool,
    flat_marked_portal_bits_size_count limbos pool]
  simp only [flatMarkedFixedCoreShellNative, Nat.mul_assoc]

theorem flat_marked_physical_fixed_core_shell_native_count {C L P : Type u}
    (cones : FiniteListing C) (limbos : FiniteListing L) (cores : FiniteListing P)
    {portal : C} {entry focus : P} (core : FlatStrongGraph P entry) (valid : T1T2Collapse core.val focus) :
    finiteCardinality ⟨flatMarkedFixedCoreShellListing cones limbos cores (portal := portal) core valid⟩ =
      flatMarkedFixedCoreShellNative cones.elements.length limbos.elements.length
        (subtypeListing cores (fun p => p = entry ∨ ¬ Reach (deleteVertex core.val entry) focus p)).elements.length := by
  rw [flat_marked_fixed_core_shell_whole_count cones limbos cores core valid,
    flat_marked_physical_cone_native_count cones portal, flat_marked_limbo_general_native_count]
  rfl

end ReducibleFlow.Formal


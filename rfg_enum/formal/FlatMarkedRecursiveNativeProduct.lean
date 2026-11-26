module
public import FlatMarkedPhysicalConeNativeCount

@[expose] public section

/-! Whole independent recursive code fibers: genuine complete sigma listings
and exact scalar native products, not bounded enumeration prefixes. -/
namespace ReducibleFlow.Formal
universe u w
variable {V : Type u} {W : Type w}

noncomputable def flatMarkedTransportFlatStrong (labels : LabelIso V W) {h : V} {j : W}
    (roots : labels.forward h = j) (graph : FlatStrongGraph V h) : FlatStrongGraph W j := by
  let iso := transportedRelationIso labels graph.val
  refine ⟨transportedRelation labels graph.val, graph_iso_strong iso graph.property.1, ?_, ?_⟩
  · have flat := graph_iso_acyclic (iso.deleted h) graph.property.2.1
    change Acyclic (deleteVertex (transportedRelation labels graph.val) (labels.forward h)) at flat
    rw [roots] at flat
    exact flat
  · intro v edge
    exact graph.property.2.2 (labels.backward v) edge

theorem flat_marked_physical_flat_strong_native_count (vertices : FiniteListing V) (h : V) :
    finiteCardinality ⟨flatStrongGraphListing vertices h⟩ = FlatStrongNumber vertices.elements.length := by
  let n := vertices.elements.length - 1
  let canonical := optionVertexListing (finListing n)
  have positive := finite_listing_positive vertices h
  have size : vertices.elements.length = canonical.elements.length := by
    simp only [canonical, option_vertex_listing_length, fin_listing_length]
    dsimp only [n]
    omega
  let labels := equalSizeRootedLabelIso vertices canonical size h none
  have roots : labels.forward h = none := equal_size_rooted_labels vertices canonical size
  have relabel : finiteCardinality ⟨flatStrongGraphListing vertices h⟩ =
      finiteCardinality ⟨flatStrongGraphListing canonical none⟩ := by
    apply cardinality_bijection _ _ (flatMarkedTransportFlatStrong labels roots)
      (flatMarkedTransportFlatStrong labels.symm (label_iso_backward_root labels roots))
    · intro graph
      exact Subtype.ext (transported_relation_roundtrip labels graph.val)
    · intro graph
      exact Subtype.ext (transported_relation_roundtrip labels.symm graph.val)
  have fullSize : vertices.elements.length = n + 1 := by dsimp only [n]; omega
  rw [relabel, fullSize]
  rfl

noncomputable def flatMarkedRecursiveCodeListing (kg : List (Nat × Nat)) (c : Nat)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c)) :
    FiniteListing (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code := by
  cases kg with
  | nil =>
    rw [flatMarkedRecursiveFrameInterpreter.eq_def [] c vertices h allocation]
    exact flatStrongGraphListing vertices h
  | cons pair rest =>
    rcases pair with ⟨k, g⟩
    let remaining := flatMarkedRootLabelGroups rest c
    let chosen := flat_marked_independent_allocation_singleton_portal vertices h (k :: g :: remaining) allocation
    let x := Classical.choose chosen
    have firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x := (Classical.choose_spec chosen).2.2
    let cones := subtypeListing vertices (fun v => allocation.tag v = some 0 ∨ allocation.tag v = some 1)
    let limbos := subtypeListing vertices (fun v => allocation.tag v = some 2)
    let cores := subtypeListing vertices (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3))
    let entry := flatMarkedFrameEntry allocation
    let tailAllocation := flatMarkedIndependentFrameTailAllocation vertices h k g remaining allocation
    let child := flatMarkedRecursiveFrameInterpreter rest c cores entry tailAllocation
    let childListing := flatMarkedRecursiveCodeListing rest c cores entry tailAllocation
    let portal := flatMarkedFramePortal allocation firstPortal
    rw [flatMarkedRecursiveFrameInterpreter.eq_def ((k, g) :: rest) c vertices h allocation]
    exact sigmaListing childListing (fun code => flatMarkedShellFactorListing cones limbos
      (subtypeListing cores (fun p => p = entry ∨ ¬ Reach (deleteVertex (child.assemble code).val entry) child.mark p)) portal)
termination_by kg.length

noncomputable def flatMarkedRecursiveNativeProduct (kg : List (Nat × Nat)) (c : Nat) : Nat :=
  match kg with
  | [] => FlatStrongNumber c
  | (k, g) :: rest => flatMarkedRecursiveNativeProduct rest c *
      flatMarkedFixedCoreShellNative (1 + k) g (c + (rest.map Prod.snd).sum)

theorem flat_marked_recursive_native_whole_fiber (kg : List (Nat × Nat)) (c : Nat) (positive : 0 < c)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (finite : Nonempty (FiniteListing (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code)) :
    finiteCardinality finite = flatMarkedRecursiveNativeProduct kg c := by
  induction kg generalizing V with
  | nil =>
    revert finite
    rw [flatMarkedRecursiveFrameInterpreter.eq_def [] c vertices h allocation]
    intro finite
    have size := flat_marked_terminal_allocation_population vertices h c positive allocation
    change finiteCardinality ⟨flatStrongGraphListing vertices h⟩ = FlatStrongNumber c
    rw [flat_marked_physical_flat_strong_native_count, size]
  | cons pair rest ih =>
    rcases pair with ⟨k, g⟩
    let remaining := flatMarkedRootLabelGroups rest c
    let chosen := flat_marked_independent_allocation_singleton_portal vertices h (k :: g :: remaining) allocation
    let x := Classical.choose chosen
    have firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x := (Classical.choose_spec chosen).2.2
    let cones := subtypeListing vertices (fun v => allocation.tag v = some 0 ∨ allocation.tag v = some 1)
    let limbos := subtypeListing vertices (fun v => allocation.tag v = some 2)
    let cores := subtypeListing vertices (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3))
    let entry := flatMarkedFrameEntry allocation
    let tailAllocation := flatMarkedIndependentFrameTailAllocation vertices h k g remaining allocation
    let child := flatMarkedRecursiveFrameInterpreter rest c cores entry tailAllocation
    let childListing := flatMarkedRecursiveCodeListing rest c cores entry tailAllocation
    let portal := flatMarkedFramePortal allocation firstPortal
    let rows := fun code : child.Code => flatMarkedShellFactorListing cones limbos
      (subtypeListing cores (fun p => p = entry ∨ ¬ Reach (deleteVertex (child.assemble code).val entry) child.mark p)) portal
    have coneSize : cones.elements.length = 1 + k := flat_marked_independent_frame_cone_population vertices h x k g remaining allocation firstPortal
    have limboSize : limbos.elements.length = g := flat_marked_independent_frame_limbo_population vertices h k g remaining allocation
    have rowCount : ∀ code : child.Code, finiteCardinality ⟨rows code⟩ =
        flatMarkedFixedCoreShellNative (1 + k) g (c + (rest.map Prod.snd).sum) := by
      intro code
      have pool := flat_marked_recursive_code_exact_pool rest c positive cores entry tailAllocation code
      rw [flat_marked_physical_shell_factor_native_count]
      rw [coneSize, limboSize]
      exact congrArg (flatMarkedFixedCoreShellNative (1 + k) g) pool
    revert finite
    rw [flatMarkedRecursiveFrameInterpreter.eq_def ((k, g) :: rest) c vertices h allocation]
    intro finite
    change finiteCardinality ⟨sigmaListing childListing rows⟩ = flatMarkedRecursiveNativeProduct ((k, g) :: rest) c
    rw [cardinality_sigma childListing (fun code => ⟨rows code⟩)]
    have constant : (childListing.elements.map (fun code => finiteCardinality ⟨rows code⟩)).sum =
        (childListing.elements.map (fun _ => flatMarkedFixedCoreShellNative (1 + k) g (c + (rest.map Prod.snd).sum))).sum := by
      apply congrArg List.sum
      exact List.map_congr_left (fun code _ => rowCount code)
    rw [constant, sum_map_constant, ← cardinality_from_listing ⟨childListing⟩ childListing,
      ih cores entry tailAllocation ⟨childListing⟩]
    rfl

end ReducibleFlow.Formal


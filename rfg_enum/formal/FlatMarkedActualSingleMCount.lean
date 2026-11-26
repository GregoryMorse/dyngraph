module
public import FlatMarkedP2bMSingleShellProduct
public import FlatMarkedLastConeSingleSaved

@[expose] public section

/-! Complete actual single-frame saved-return M count. Original physical
FULL mark outdegree, mark-to-return incidence and FULL return indegree are
preserved by accepted graph/code/shell inverses; reduction is an explicit map. -/
namespace ReducibleFlow.Formal
universe u
open Classical

noncomputable def flatMarkedSingleMGraphFullKey {V : Type u} (vertices : FiniteListing V)
    (E : V → V → Prop) (x r : V) : StandaloneValidHeaderFMMP2bMKey :=
  (selectionSize vertices.elements (fun v => E x v),bitValue (decide (E x r)),graphInDegree vertices E r)

noncomputable def flatMarkedSingleMGraphSourceKey {V : Type u} (vertices : FiniteListing V)
    (E : V → V → Prop) (x r : V) : StandaloneValidHeaderFMMP2bMKey :=
  flatMarkedP2bMReduceFullKey (flatMarkedSingleMGraphFullKey vertices E x r)

theorem flat_marked_actual_single_saved_shell_labels_ALL_FULL_coordinates
    {V : Type u} (vertices : FiniteListing V) (h : V) (k g c : Nat)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups [(k,g)] c))
    (r : FlatMarkedAllocationCone allocation.tag)
    (different : flatMarkedFramePortal allocation (flat_marked_single_frame_portal_tag allocation) ≠ r)
    (code : FlatMarkedActualSingleSavedCode vertices h k g c allocation r) :
    let cones := subtypeListing vertices (fun v => allocation.tag v = some 0 ∨ allocation.tag v = some 1)
    let limbos := subtypeListing vertices (fun v => allocation.tag v = some 2)
    let cores := subtypeListing vertices (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n+3))
    let saved := (flatMarkedActualSingleSavedShellLabels vertices h k g c allocation r different).forward code
    flatMarkedSingleMGraphFullKey vertices
      ((flatMarkedRecursiveFrameInterpreter [(k,g)] c vertices h allocation).assemble code.val).val
      (flatMarkedSingleFramePortal allocation) r.val =
      flatMarkedP2bMShellFullKey (r := r) cones limbos cores saved.2.val.val := by
  let cones := subtypeListing vertices (fun v => allocation.tag v = some 0 ∨ allocation.tag v = some 1)
  let limbos := subtypeListing vertices (fun v => allocation.tag v = some 2)
  let cores := subtypeListing vertices (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n+3))
  let portal := flatMarkedFramePortal allocation (flat_marked_single_frame_portal_tag allocation)
  let payload := (flatMarkedActualSingleFramePayloadLabels vertices h k g c allocation).forward code.val
  let data := flatMarkedSingleFramePayloadShell payload
  let saved := (flatMarkedActualSingleSavedShellLabels vertices h k g c allocation r different).forward code
  have graph := flat_marked_actual_single_frame_payload_WHOLE_physical_graph vertices h k g c allocation code.val
  have savedData : saved.2.val.val = data := rfl
  change flatMarkedSingleMGraphFullKey vertices
    ((flatMarkedRecursiveFrameInterpreter [(k,g)] c vertices h allocation).assemble code.val).val
    (flatMarkedSingleFramePortal allocation) r.val = flatMarkedP2bMShellFullKey (r := r) cones limbos cores saved.2.val.val
  rw [savedData,graph]
  unfold flatMarkedSingleMGraphFullKey flatMarkedP2bMShellFullKey
  apply Prod.ext
  · exact (flat_marked_physical_frame_actual_portal_degree vertices data).trans
      (flat_marked_shell_actual_portal_degree cones limbos cores data).symm
  · apply Prod.ext
    · have edge := flat_marked_physical_frame_all_cells data (.inl portal) (.inl r)
      exact congrArg (fun condition => bitValue (decide condition)) (propext edge)
    · have actual := flat_marked_actual_single_frame_return_FULL_indegree_payload
        vertices h k g c allocation code.val r different
      rw [graph] at actual
      exact actual.trans (flat_marked_last_cone_return_FULL_indegree cones limbos cores data different).symm

theorem standalone_valid_header_fmm_actual_single_M_WHOLE_native_count
    {V : Type u} {Other : Type} (vertices : FiniteListing V) (h : V) (k g c : Nat)
    (positive : 0 < c) (interior : 1 ≤ k)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups [(k,g)] c))
    (r : FlatMarkedAllocationCone allocation.tag)
    (different : flatMarkedFramePortal allocation (flat_marked_single_frame_portal_tag allocation) ≠ r)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache)
    (observe : StandaloneValidHeaderFMMP2bMKey → Int) :
    ((flatMarkedActualSingleSavedCodeListing vertices h k g c allocation r different).elements.map (fun code =>
      observe (flatMarkedSingleMGraphSourceKey vertices
        ((flatMarkedRecursiveFrameInterpreter [(k,g)] c vertices h allocation).assemble code.val).val
        (flatMarkedSingleFramePortal allocation) r.val))).sum =
      (FlatStrongNumber c : Int) * (flatMarkedLimboNative g c * (2^c-(if g=0 then 1 else 0)) : Nat) *
        weightedTableObservation (standaloneValidHeaderFMMP2bMQuery (1+k) cache).1 observe := by
  let cones := subtypeListing vertices (fun v => allocation.tag v = some 0 ∨ allocation.tag v = some 1)
  let limbos := subtypeListing vertices (fun v => allocation.tag v = some 2)
  let cores := subtypeListing vertices (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n+3))
  let portal := flatMarkedFramePortal allocation (flat_marked_single_frame_portal_tag allocation)
  let entry := flatMarkedFrameEntry allocation
  let labels := flatMarkedActualSingleSavedShellLabels vertices h k g c allocation r different
  have moved := weighted_sum_relabel_integer (flatMarkedActualSingleSavedCodeListing vertices h k g c allocation r different)
    (flatMarkedLastConeAllCoreShellListing cones limbos cores portal r entry) labels
    (fun code => observe (flatMarkedSingleMGraphSourceKey vertices
      ((flatMarkedRecursiveFrameInterpreter [(k,g)] c vertices h allocation).assemble code.val).val
      (flatMarkedSingleFramePortal allocation) r.val))
    (fun saved => observe (flatMarkedP2bMShellSourceKey (r := r) cones limbos cores saved.2.val.val)) (fun code =>
      congrArg observe (congrArg flatMarkedP2bMReduceFullKey
        (flat_marked_actual_single_saved_shell_labels_ALL_FULL_coordinates vertices h k g c allocation r different code)))
  have coneSize : cones.elements.length = 1+k := flat_marked_independent_frame_cone_population
    vertices h (flatMarkedSingleFramePortal allocation) k g [c-1] allocation (flat_marked_single_frame_portal_tag allocation)
  have limboSize : limbos.elements.length = g := flat_marked_independent_frame_limbo_population vertices h k g [c-1] allocation
  let tailAllocation := flatMarkedIndependentFrameTailAllocation vertices h k g [c-1] allocation
  have coreSize : cores.elements.length = c := flat_marked_terminal_allocation_population cores entry c positive tailAllocation
  have size : cones.elements.length = (k-1)+2 := by omega
  have counted := standalone_valid_header_fmm_P2bM_ALL_terminal_core_shell_WHOLE_product
    cones limbos cores portal r entry different (k-1) size cache valid observe
  have width : (k-1)+2 = 1+k := by omega
  rw [limboSize,coreSize,width] at counted
  exact moved.trans counted

end ReducibleFlow.Formal


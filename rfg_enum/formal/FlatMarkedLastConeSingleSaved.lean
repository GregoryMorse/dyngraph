module
public import FlatMarkedLastConeSinglePayload

@[expose] public section

/-! Actual one-shell return deletion is exactly the saved P2 cone condition. -/
namespace ReducibleFlow.Formal
universe u

public def savedReturnInducedIso {A B : Type u} {E : A → A → Prop} {F : B → B → Prop}
    (iso : GraphIso E F) (r : A) :
    GraphIso (inducedRelation E (fun a => a ≠ r)) (inducedRelation F (fun b => b ≠ iso.forward r)) where
  forward a := ⟨iso.forward a.val,fun same => a.property (iso_injective iso same)⟩
  backward b := ⟨iso.backward b.val,fun same => b.property (by
    have hit := congrArg iso.forward same
    rw [iso.right_inverse] at hit
    exact hit)⟩
  left_inverse a := Subtype.ext (iso.left_inverse a.val)
  right_inverse b := Subtype.ext (iso.right_inverse b.val)
  edge_iff a b := iso.edge_iff a.val b.val

theorem flat_marked_physical_last_cone_remaining_Strong_iff
    {V : Type u} {vertices : FiniteListing V} {h x : V} {k g : Nat} {groups : List Nat}
    {allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups)}
    {firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x}
    (data : FlatMarkedPhysicalFrameShell allocation firstPortal (flatMarkedFrameEntry allocation))
    (r : FlatMarkedAllocationCone allocation.tag) :
    Strong (inducedRelation (flatMarkedPhysicalFrameRelation data) (fun v => v ≠ r.val)) ↔
      Strong (inducedRelation (flatMarkedShellRelation data) (fun v => v ≠ .inl r)) := by
  let iso := savedReturnInducedIso (flatMarkedPhysicalFrameGraphIso data) (.inl r)
  exact ⟨graph_iso_strong iso.symm,graph_iso_strong iso⟩

theorem flat_marked_actual_single_frame_physical_return_saved_iff_P2
    {V : Type u} (vertices : FiniteListing V) (h : V) (k g c : Nat)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups [(k,g)] c))
    (code : (flatMarkedRecursiveFrameInterpreter [(k,g)] c vertices h allocation).Code)
    (r : FlatMarkedAllocationCone allocation.tag)
    (different : flatMarkedFramePortal allocation (flat_marked_single_frame_portal_tag allocation) ≠ r) :
    let payload := (flatMarkedActualSingleFramePayloadLabels vertices h k g c allocation).forward code
    let data := flatMarkedSingleFramePayloadShell payload
    ((∀ b, ((flatMarkedRecursiveFrameInterpreter [(k,g)] c vertices h allocation).assemble code).val r.val b → b = h) ∧
      Strong (inducedRelation ((flatMarkedRecursiveFrameInterpreter [(k,g)] c vertices h allocation).assemble code).val
        (fun v => v ≠ r.val))) ↔
      Sink data.cone.fst.val.val r ∧ ∀ a, OnlyOutputNeighbor data.cone.fst.val.val r a → data.cone.snd.val a := by
  let payload := (flatMarkedActualSingleFramePayloadLabels vertices h k g c allocation).forward code
  let data := flatMarkedSingleFramePayloadShell payload
  have only := flat_marked_actual_single_frame_return_only_entry_iff_payload_cone_sink vertices h k g c allocation code r
  have strong : Strong (inducedRelation ((flatMarkedRecursiveFrameInterpreter [(k,g)] c vertices h allocation).assemble code).val
      (fun v => v ≠ r.val)) ↔ Strong (inducedRelation (flatMarkedShellRelation data) (fun v => v ≠ .inl r)) := by
    rw [flat_marked_actual_single_frame_payload_WHOLE_physical_graph]
    exact flat_marked_physical_last_cone_remaining_Strong_iff data r
  let cones := subtypeListing vertices (fun v => allocation.tag v = some 0 ∨ allocation.tag v = some 1)
  let limbos := subtypeListing vertices (fun v => allocation.tag v = some 2)
  let cores := subtypeListing vertices (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3))
  constructor
  · rintro ⟨entryOnly,saved⟩
    have sink := only.mp entryOnly
    exact ⟨sink,(flat_marked_last_cone_return_remaining_Strong_iff_forced_shooters cones limbos cores data different sink).mp
      (strong.mp saved)⟩
  · rintro ⟨sink,shooters⟩
    exact ⟨only.mpr sink,strong.mpr
      ((flat_marked_last_cone_return_remaining_Strong_iff_forced_shooters cones limbos cores data different sink).mpr shooters)⟩

abbrev FlatMarkedActualSingleSavedCode {V : Type u} (vertices : FiniteListing V) (h : V) (k g c : Nat)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups [(k,g)] c))
    (r : FlatMarkedAllocationCone allocation.tag) :=
  {code : (flatMarkedRecursiveFrameInterpreter [(k,g)] c vertices h allocation).Code //
    (∀ b, ((flatMarkedRecursiveFrameInterpreter [(k,g)] c vertices h allocation).assemble code).val r.val b → b = h) ∧
    Strong (inducedRelation ((flatMarkedRecursiveFrameInterpreter [(k,g)] c vertices h allocation).assemble code).val
      (fun v => v ≠ r.val))}

noncomputable def flatMarkedActualSingleSavedShellLabels
    {V : Type u} (vertices : FiniteListing V) (h : V) (k g c : Nat)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups [(k,g)] c))
    (r : FlatMarkedAllocationCone allocation.tag)
    (different : flatMarkedFramePortal allocation (flat_marked_single_frame_portal_tag allocation) ≠ r) :
    LabelIso (FlatMarkedActualSingleSavedCode vertices h k g c allocation r)
      (FlatMarkedLastConeAllCoreShell (FlatMarkedAllocationCone allocation.tag) (FlatMarkedAllocationLimbo allocation.tag)
        (FlatMarkedAllocationCore allocation.tag)
        (flatMarkedFramePortal allocation (flat_marked_single_frame_portal_tag allocation)) r (flatMarkedFrameEntry allocation)) := by
  let cones := subtypeListing vertices (fun v => allocation.tag v = some 0 ∨ allocation.tag v = some 1)
  let limbos := subtypeListing vertices (fun v => allocation.tag v = some 2)
  let cores := subtypeListing vertices (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3))
  let allowed := fun payload : FlatMarkedSingleFramePayload allocation =>
    Sink payload.2.1.fst.val.val r ∧ ∀ a, OnlyOutputNeighbor payload.2.1.fst.val.val r a → payload.2.1.snd.val a
  let actual := flatMarkedActualSingleFramePayloadLabels vertices h k g c allocation
  let selected := markedSubtypeLabels actual _ allowed (fun code =>
    (flat_marked_actual_single_frame_physical_return_saved_iff_P2 vertices h k g c allocation code r different).symm)
  let perCore := fun core : FlatStrongGraph (FlatMarkedAllocationCore allocation.tag) (flatMarkedFrameEntry allocation) => flatMarkedLastConeSavedFactorLabels cones limbos cores different core
  let grouped : LabelIso {payload : FlatMarkedSingleFramePayload allocation // allowed payload}
      (FlatMarkedLastConeAllCoreShell (FlatMarkedAllocationCone allocation.tag) (FlatMarkedAllocationLimbo allocation.tag)
        (FlatMarkedAllocationCore allocation.tag)
        (flatMarkedFramePortal allocation (flat_marked_single_frame_portal_tag allocation)) r (flatMarkedFrameEntry allocation)) :=
    ⟨fun code => ⟨code.val.1,(perCore code.val.1).forward ⟨⟨code.val.2.1,code.property⟩,code.val.2.2⟩⟩,
      fun code => let factors := (perCore code.1).backward code.2
        ⟨⟨code.1,⟨factors.1.val,factors.2⟩⟩,factors.1.property⟩,
      (by
        intro code
        apply Subtype.ext
        change Sigma.mk code.val.1 _ = code.val
        rw [(perCore code.val.1).left_inverse]),
      (by
        rintro ⟨core,shell⟩
        change Sigma.mk core ((perCore core).forward _) = Sigma.mk core shell
        have same := (perCore core).right_inverse shell
        exact congrArg (Sigma.mk core) same)⟩
  exact selected.trans grouped

noncomputable def flatMarkedActualSingleSavedCodeListing
    {V : Type u} (vertices : FiniteListing V) (h : V) (k g c : Nat)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups [(k,g)] c))
    (r : FlatMarkedAllocationCone allocation.tag)
    (different : flatMarkedFramePortal allocation (flat_marked_single_frame_portal_tag allocation) ≠ r) :
    FiniteListing (FlatMarkedActualSingleSavedCode vertices h k g c allocation r) :=
  listingViaLabels (flatMarkedActualSingleSavedShellLabels vertices h k g c allocation r different)
    (flatMarkedLastConeAllCoreShellListing
      (subtypeListing vertices (fun v => allocation.tag v = some 0 ∨ allocation.tag v = some 1))
      (subtypeListing vertices (fun v => allocation.tag v = some 2))
      (subtypeListing vertices (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3)))
      (flatMarkedFramePortal allocation (flat_marked_single_frame_portal_tag allocation)) r (flatMarkedFrameEntry allocation))

theorem standalone_valid_header_fmm_actual_single_shell_saved_WHOLE_native_count
    {V : Type} {Other : Type} (vertices : FiniteListing V) (h : V) (k g c : Nat)
    (positive : 0 < c) (interior : 1 ≤ k)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups [(k,g)] c))
    (r : FlatMarkedAllocationCone allocation.tag)
    (different : flatMarkedFramePortal allocation (flat_marked_single_frame_portal_tag allocation) ≠ r)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache)
    (observe : Nat → Int) :
    ((flatMarkedActualSingleSavedCodeListing vertices h k g c allocation r different).elements.map (fun code =>
      observe (graphInDegree vertices
        ((flatMarkedRecursiveFrameInterpreter [(k,g)] c vertices h allocation).assemble code.val).val r.val))).sum =
      (FlatStrongNumber c : Int) * (flatMarkedLimboNative g c * (2 ^ c - (if g = 0 then 1 else 0)) : Nat) *
        weightedTableObservation (standaloneValidHeaderFMMP2Query (1 + k) cache).1 observe := by
  let cones := subtypeListing vertices (fun v => allocation.tag v = some 0 ∨ allocation.tag v = some 1)
  let limbos := subtypeListing vertices (fun v => allocation.tag v = some 2)
  let cores := subtypeListing vertices (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3))
  let portal := flatMarkedFramePortal allocation (flat_marked_single_frame_portal_tag allocation)
  let entry := flatMarkedFrameEntry allocation
  let labels := flatMarkedActualSingleSavedShellLabels vertices h k g c allocation r different
  have moved := weighted_sum_relabel_integer
    (flatMarkedActualSingleSavedCodeListing vertices h k g c allocation r different)
    (flatMarkedLastConeAllCoreShellListing cones limbos cores portal r entry) labels
    (fun code => observe (graphInDegree vertices
      ((flatMarkedRecursiveFrameInterpreter [(k,g)] c vertices h allocation).assemble code.val).val r.val))
    (fun code => observe (graphInDegree (sumListing cones (sumListing limbos cores))
      (flatMarkedShellRelation code.2.val.val) (.inl r))) (fun code => by
        have actualDegree := flat_marked_actual_single_frame_return_FULL_indegree_payload vertices h k g c allocation code.val r different
        have shellDegree := flat_marked_last_cone_return_FULL_indegree cones limbos cores (labels.forward code).2.val.val different
        exact congrArg observe (actualDegree.trans shellDegree.symm))
  have coneSize : cones.elements.length = 1 + k :=
    flat_marked_independent_frame_cone_population vertices h (flatMarkedSingleFramePortal allocation) k g [c - 1]
      allocation (flat_marked_single_frame_portal_tag allocation)
  have limboSize : limbos.elements.length = g :=
    flat_marked_independent_frame_limbo_population vertices h k g [c - 1] allocation
  have coreSize : cores.elements.length = c := flat_marked_terminal_allocation_population cores entry c positive
    (flatMarkedIndependentFrameTailAllocation vertices h k g [c - 1] allocation)
  have p2Size : cones.elements.length = k - 1 + 2 := by omega
  have whole := standalone_valid_header_fmm_P2_ALL_terminal_core_shell_WHOLE_product
    cones limbos cores portal r entry different (k - 1) p2Size cache valid observe
  rw [coreSize,limboSize] at whole
  have input : k - 1 + 2 = 1 + k := by omega
  rw [input] at whole
  exact moved.trans whole

end ReducibleFlow.Formal


module
public import FlatMarkedTerminalCoreFrame
public import StandaloneValidHeaderFMMExclusionProduct

@[expose] public section

/-! Whole ACTUAL recursive-code population over a fixed FSP1 core and all
restored onlyR bits. Bit witnesses are UNIQUE, not multiplicities attached
to the same assembled code. ALL portal and pool-to-limbo rows are retained. -/
namespace ReducibleFlow.Formal
universe u
open Classical

public theorem portPrivate_FlatMarkedCompletedTerminalJointCount_flatMarkedSigmaSubtypeExt {A B : Type u} {P : A → B → Prop}
    {first second : (a : A) × {b // P a b}}
    (one : first.1 = second.1) (two : first.2.val = second.2.val) : first = second := by
  cases first with
  | mk a b =>
    cases second with
    | mk x y =>
      dsimp only at one two
      cases one
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext two))

public theorem portPrivate_FlatMarkedCompletedTerminalJointCount_flatMarkedCompletedTerminalPayloadBitsInjective
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (forbidden : V → Prop) {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation forbidden).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame kg c vertices h allocation forbidden).entry)
    (r : Other) (core : FlatMarkedReturnCoreCode Other r)
    {first second : FlatMarkedOnlyRBits core.1.val.val r}
    (same : flatMarkedActualCompletedTerminalPayload kg c vertices h allocation forbidden interiors labels roots r core first =
      flatMarkedActualCompletedTerminalPayload kg c vertices h allocation forbidden interiors labels roots r core second) : first = second := by
  funext a
  apply propext
  have one := (flat_marked_actual_completed_terminal_payload_return_bits_FULL_q
    kg c vertices h allocation forbidden interiors labels roots r core first).2.1 a
  have two := (flat_marked_actual_completed_terminal_payload_return_bits_FULL_q
    kg c vertices h allocation forbidden interiors labels roots r core second).2.1 a
  rw [same] at one
  constructor
  · intro bit
    exact Classical.byContradiction (fun off => (one.mp (two.mpr off)) bit)
  · intro bit
    exact Classical.byContradiction (fun off => (two.mp (one.mpr off)) bit)

noncomputable def flatMarkedCompletedTerminalJointListing
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (forbidden : V → Prop) {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation forbidden).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame kg c vertices h allocation forbidden).entry)
    (r : Other) (core : FlatMarkedReturnCoreCode Other r)
    (selected : {a // OnlyOutputNeighbor core.1.val.val r a} → Prop) :=
  subtypeListing (flatMarkedRecursiveCodeListing kg c vertices h allocation)
    (fun code => ∃ bits : {bits : FlatMarkedOnlyRBits core.1.val.val r // ∀ a, selected a → ¬ bits a},
      (flatMarkedRecursiveRowAvoidance kg c vertices h allocation forbidden).terminal code =
        flatMarkedActualCompletedTerminalPayload kg c vertices h allocation forbidden interiors labels roots r core bits.val ∧
      (flatMarkedRecursiveRowAvoidance kg c vertices h allocation forbidden).avoids code)

theorem flat_marked_completed_terminal_joint_WHOLE_code_native_count
    (kg : List (Nat × Nat)) (c : Nat) (positive : 0 < c)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (forbidden : V → Prop)
    (terminalLabels : ∀ v, forbidden v → FlatMarkedTerminalFrameLabel kg allocation.tag v)
    {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation forbidden).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame kg c vertices h allocation forbidden).entry)
    (r : Other) (core : FlatMarkedReturnCoreCode Other r)
    (selected : {a // OnlyOutputNeighbor core.1.val.val r a} → Prop) :
    finiteCardinality ⟨flatMarkedCompletedTerminalJointListing kg c vertices h allocation forbidden
      interiors labels roots r core selected⟩ =
      2 ^ (graphMonopolyCount interiors core.1.val.val r -
        selectionSize (subtypeListing interiors (OnlyOutputNeighbor core.1.val.val r)).elements selected) *
      flatMarkedRecursiveAvoidanceNative kg c (selectionSize vertices.elements forbidden) := by
  let bits := avoidingPredicateListing (subtypeListing interiors (OnlyOutputNeighbor core.1.val.val r)) selected
  let frame := flatMarkedRecursiveRowAvoidance kg c vertices h allocation forbidden
  let payload := flatMarkedActualCompletedTerminalPayload kg c vertices h allocation forbidden interiors labels roots r core
  let fibers := fun bit : {bits : FlatMarkedOnlyRBits core.1.val.val r // ∀ a, selected a → ¬ bits a} =>
    subtypeListing (flatMarkedRecursiveCodeListing kg c vertices h allocation)
      (fun code => frame.terminal code = payload bit.val ∧ frame.avoids code)
  let total := sigmaListing bits fibers
  let whole := flatMarkedCompletedTerminalJointListing kg c vertices h allocation forbidden interiors labels roots r core selected
  have count : finiteCardinality ⟨whole⟩ = finiteCardinality ⟨total⟩ := by
    let forward := fun value : (bit : {bits : FlatMarkedOnlyRBits core.1.val.val r // ∀ a, selected a → ¬ bits a}) ×
        {code // frame.terminal code = payload bit.val ∧ frame.avoids code} =>
      (⟨value.2.val, value.1, value.2.property⟩ : {code // ∃ bit : {bits : FlatMarkedOnlyRBits core.1.val.val r // ∀ a, selected a → ¬ bits a},
        frame.terminal code = payload bit.val ∧ frame.avoids code})
    let backward := fun value : {code // ∃ bit : {bits : FlatMarkedOnlyRBits core.1.val.val r // ∀ a, selected a → ¬ bits a},
        frame.terminal code = payload bit.val ∧ frame.avoids code} =>
      (⟨Classical.choose value.property, ⟨value.val, Classical.choose_spec value.property⟩⟩ :
        (bit : {bits : FlatMarkedOnlyRBits core.1.val.val r // ∀ a, selected a → ¬ bits a}) ×
          {code // frame.terminal code = payload bit.val ∧ frame.avoids code})
    apply (cardinality_bijection ⟨total⟩ ⟨whole⟩ forward backward ?_ ?_).symm
    · intro value
      have samePayload : payload (backward (forward value)).1.val = payload value.1.val :=
        (backward (forward value)).2.property.1.symm.trans value.2.property.1
      have sameBits : (backward (forward value)).1 = value.1 := Subtype.ext
        (portPrivate_FlatMarkedCompletedTerminalJointCount_flatMarkedCompletedTerminalPayloadBitsInjective kg c vertices h allocation forbidden interiors labels roots r core samePayload)
      exact portPrivate_FlatMarkedCompletedTerminalJointCount_flatMarkedSigmaSubtypeExt sameBits rfl
    · intro value
      rfl
  rw [count, cardinality_sigma bits (fun bit => ⟨fibers bit⟩) ⟨total⟩]
  have each : ∀ bit, finiteCardinality ⟨fibers bit⟩ =
      flatMarkedRecursiveAvoidanceNative kg c (selectionSize vertices.elements forbidden) := by
    intro bit
    exact flat_marked_recursive_row_avoidance_WHOLE_terminal_fiber kg c positive vertices h allocation
      forbidden terminalLabels (payload bit.val)
  have constant : bits.elements.map (fun bit => finiteCardinality ⟨fibers bit⟩) =
      bits.elements.map (fun _ => flatMarkedRecursiveAvoidanceNative kg c (selectionSize vertices.elements forbidden)) :=
    List.map_congr_left (fun bit _ => each bit)
  rw [constant, sum_map_constant, ← cardinality_from_listing ⟨bits⟩ bits,
    flat_marked_onlyR_selected_bits_off_count interiors core.1.val.val r selected]

public theorem portPrivate_FlatMarkedCompletedTerminalJointCount_flatMarkedInjectedReturnSelectedSize {A B : Type u}
    (source : FiniteListing A) (target : FiniteListing B) (f : A → B)
    (injective : ∀ {a b}, f a = f b → a = b) (E : A → A → Prop) (r : A)
    (sink : Sink E r) (selected : {a // OnlyOutputNeighbor E r a} → Prop) :
    selectionSize target.elements (fun v => v = f r ∨
      ∃ a : {a // OnlyOutputNeighbor E r a}, f a.val = v ∧ selected a) =
      1 + selectionSize (subtypeListing source (OnlyOutputNeighbor E r)).elements selected := by
  let picked : B → Prop := fun v => ∃ a : {a // OnlyOutputNeighbor E r a}, f a.val = v ∧ selected a
  have disjoint : ∀ v, v = f r → ¬ picked v := by
    rintro v rfl ⟨a, same, _⟩
    have atR := injective same
    have edge := a.property.1
    rw [atR] at edge
    exact sink r edge
  have one : selectionSize target.elements (fun v => v = f r) = 1 := by
    rw [← selection_size_listing, finite_listing_unique (subtypeListing target (fun v => v = f r))
      (⟨f r, rfl⟩ : {v // v = f r}) (fun v => Subtype.ext v.property)]
    rfl
  have chosen : selectionSize target.elements picked =
      selectionSize (subtypeListing source (OnlyOutputNeighbor E r)).elements selected := by
    rw [← selection_size_listing, ← selection_size_listing]
    let forward : {a : {a // OnlyOutputNeighbor E r a} // selected a} → {v // picked v} :=
      fun a => ⟨f a.val.val, ⟨a.val, rfl, a.property⟩⟩
    let backward : {v // picked v} → {a : {a // OnlyOutputNeighbor E r a} // selected a} :=
      fun v => ⟨Classical.choose v.property, (Classical.choose_spec v.property).2⟩
    exact (bijection_listing_length _ _ forward backward
      (fun a => Subtype.ext (Subtype.ext (injective (Classical.choose_spec
        (⟨a.val, rfl, a.property⟩ : picked (f a.val.val))).1)))
      (fun v => Subtype.ext (Classical.choose_spec v.property).1)).symm
  rw [endpoint_disjoint_selection_union target.elements (fun v => v = f r) picked disjoint, one, chosen]

theorem flat_marked_completed_terminal_joint_return_selected_query_WHOLE_count
    (kg : List (Nat × Nat)) (c : Nat) (positive : 0 < c)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (forbidden : V → Prop)
    (terminalLabels : ∀ v, forbidden v → FlatMarkedTerminalFrameLabel kg allocation.tag v)
    {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation forbidden).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame kg c vertices h allocation forbidden).entry)
    (r : Other) (core : FlatMarkedReturnCoreCode Other r)
    (selected : {a // OnlyOutputNeighbor core.1.val.val r a} → Prop)
    (physicalForbidden : ∀ v, forbidden v ↔
      v = (flatMarkedActualTerminalCoreFrame kg c vertices h allocation forbidden).physical (labels.forward (some r)) ∨
      ∃ a : {a // OnlyOutputNeighbor core.1.val.val r a},
        (flatMarkedActualTerminalCoreFrame kg c vertices h allocation forbidden).physical (labels.forward (some a.val)) = v ∧ selected a)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state) :
    let j := selectionSize (subtypeListing interiors (OnlyOutputNeighbor core.1.val.val r)).elements selected
    (2 ^ (graphMonopolyCount interiors core.1.val.val r - j) *
      (standaloneValidHeaderFMMShellQuery kg c (-1 - (j : Int)) false state).1 =
      finiteCardinality ⟨flatMarkedCompletedTerminalJointListing kg c vertices h allocation forbidden
        interiors labels roots r core selected⟩) ∧
    StandaloneValidHeaderFMMSSDCacheModels
      (standaloneValidHeaderFMMShellQuery kg c (-1 - (j : Int)) false state).2 := by
  let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation forbidden
  let f : Other → V := fun a => frame.physical (labels.forward (some a))
  have inj : ∀ {a b}, f a = f b → a = b := by
    intro a b same
    exact Option.some.inj (label_iso_injective labels (frame.physical_injective same))
  have footprint : forbidden = (fun v => v = f r ∨
      ∃ a : {a // OnlyOutputNeighbor core.1.val.val r a}, f a.val = v ∧ selected a) :=
    funext (fun v => propext (physicalForbidden v))
  have size : selectionSize vertices.elements forbidden =
      1 + selectionSize (subtypeListing interiors (OnlyOutputNeighbor core.1.val.val r)).elements selected := by
    rw [footprint]
    exact portPrivate_FlatMarkedCompletedTerminalJointCount_flatMarkedInjectedReturnSelectedSize interiors vertices f inj core.1.val.val r core.1.property selected
  have delta : -(selectionSize vertices.elements forbidden : Int) =
      -1 - (selectionSize (subtypeListing interiors (OnlyOutputNeighbor core.1.val.val r)).elements selected : Int) := by
    rw [size, Int.natCast_add]
    omega
  have queried := standalone_valid_header_fmm_shell_query_models kg c
    (-(selectionSize vertices.elements forbidden : Int)) false state valid
  have source := standalone_valid_header_fmm_excluded_source_native kg c _
    (flat_marked_terminal_forbidden_budget kg c positive vertices h allocation forbidden terminalLabels)
  rw [source, delta] at queried
  refine ⟨?_, queried.2⟩
  rw [queried.1, flat_marked_completed_terminal_joint_WHOLE_code_native_count kg c positive vertices h allocation
    forbidden terminalLabels interiors labels roots r core selected]


end ReducibleFlow.Formal


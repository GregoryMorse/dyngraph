module
public import FlatMarkedTerminalCoordinates
public import IntegerSubsetGrouping

@[expose] public section

/-! ONE canonical terminal population over a fixed FSP1 core and all
restored onlyR bits. Bit witnesses are UNIQUE, not multiplicities attached
to the same assembled code. ALL portal and pool-to-limbo rows are retained. -/
namespace ReducibleFlow.Formal
universe u
open Classical

public abbrev portPrivate_FlatMarkedCanonicalTerminalJointCount_flatMarkedListingCarrier {A : Type u} (_ : FiniteListing A) : Type u := A

public theorem portPrivate_FlatMarkedCanonicalTerminalJointCount_flatMarkedSigmaSubtypeExt {A B : Type u} {P : A → B → Prop}
    {first second : (a : A) × {b // P a b}}
    (one : first.1 = second.1) (two : first.2.val = second.2.val) : first = second := by
  cases first with
  | mk a b =>
    cases second with
    | mk x y =>
      dsimp only at one two
      cases one
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext two))

public theorem portPrivate_FlatMarkedCanonicalTerminalJointCount_flatMarkedCompletedTerminalPayloadBitsInjective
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

noncomputable def flatMarkedCanonicalTerminalJointListing
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (forbidden : V → Prop) {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).entry)
    (r : Other) (core : FlatMarkedReturnCoreCode Other r)
    (selected : {a // OnlyOutputNeighbor core.1.val.val r a} → Prop) :=
  subtypeListing (flatMarkedRecursiveCodeListing kg c vertices h allocation)
    (fun code => ∃ bits : {bits : FlatMarkedOnlyRBits core.1.val.val r // ∀ a, selected a → ¬ bits a},
      (flatMarkedRecursiveRowAvoidance kg c vertices h allocation (fun _ => False)).terminal code =
        flatMarkedActualCompletedTerminalPayload kg c vertices h allocation (fun _ => False) interiors labels roots r core bits.val ∧
      (flatMarkedRecursiveRowAvoidance kg c vertices h allocation forbidden).avoids code)

theorem flat_marked_canonical_terminal_joint_WHOLE_code_native_count
    (kg : List (Nat × Nat)) (c : Nat) (positive : 0 < c)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (forbidden : V → Prop)
    (terminalLabels : ∀ v, forbidden v → FlatMarkedTerminalFrameLabel kg allocation.tag v)
    {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).entry)
    (r : Other) (core : FlatMarkedReturnCoreCode Other r)
    (selected : {a // OnlyOutputNeighbor core.1.val.val r a} → Prop) :
    finiteCardinality ⟨flatMarkedCanonicalTerminalJointListing kg c vertices h allocation forbidden
      interiors labels roots r core selected⟩ =
      2 ^ (graphMonopolyCount interiors core.1.val.val r -
        selectionSize (subtypeListing interiors (OnlyOutputNeighbor core.1.val.val r)).elements selected) *
      flatMarkedRecursiveAvoidanceNative kg c (selectionSize vertices.elements forbidden) := by
  let bits := avoidingPredicateListing (subtypeListing interiors (OnlyOutputNeighbor core.1.val.val r)) selected
  let frame := flatMarkedRecursiveRowAvoidance kg c vertices h allocation (fun _ => False)
  let rows := flatMarkedRecursiveRowAvoidance kg c vertices h allocation forbidden
  let payload := flatMarkedActualCompletedTerminalPayload kg c vertices h allocation (fun _ => False) interiors labels roots r core
  let fibers := fun bit : {bits : FlatMarkedOnlyRBits core.1.val.val r // ∀ a, selected a → ¬ bits a} =>
    subtypeListing (flatMarkedRecursiveCodeListing kg c vertices h allocation)
      (fun code => frame.terminal code = payload bit.val ∧ rows.avoids code)
  let total := sigmaListing bits fibers
  let whole := flatMarkedCanonicalTerminalJointListing kg c vertices h allocation forbidden interiors labels roots r core selected
  have count : finiteCardinality ⟨whole⟩ = finiteCardinality ⟨total⟩ := by
    let forward := fun value : (bit : {bits : FlatMarkedOnlyRBits core.1.val.val r // ∀ a, selected a → ¬ bits a}) ×
        {code // frame.terminal code = payload bit.val ∧ rows.avoids code} =>
      (⟨value.2.val, value.1, value.2.property⟩ : {code // ∃ bit : {bits : FlatMarkedOnlyRBits core.1.val.val r // ∀ a, selected a → ¬ bits a},
        frame.terminal code = payload bit.val ∧ rows.avoids code})
    let backward := fun value : {code // ∃ bit : {bits : FlatMarkedOnlyRBits core.1.val.val r // ∀ a, selected a → ¬ bits a},
        frame.terminal code = payload bit.val ∧ rows.avoids code} =>
      (⟨Classical.choose value.property, ⟨value.val, Classical.choose_spec value.property⟩⟩ :
        (bit : {bits : FlatMarkedOnlyRBits core.1.val.val r // ∀ a, selected a → ¬ bits a}) ×
          {code // frame.terminal code = payload bit.val ∧ rows.avoids code})
    apply (cardinality_bijection ⟨total⟩ ⟨whole⟩ forward backward ?_ ?_).symm
    · intro value
      have samePayload : payload (backward (forward value)).1.val = payload value.1.val :=
        (backward (forward value)).2.property.1.symm.trans value.2.property.1
      have sameBits : (backward (forward value)).1 = value.1 := Subtype.ext
        (portPrivate_FlatMarkedCanonicalTerminalJointCount_flatMarkedCompletedTerminalPayloadBitsInjective kg c vertices h allocation (fun _ => False) interiors labels roots r core samePayload)
      exact portPrivate_FlatMarkedCanonicalTerminalJointCount_flatMarkedSigmaSubtypeExt sameBits rfl
    · intro value
      rfl
  rw [count, cardinality_sigma bits (fun bit => ⟨fibers bit⟩) ⟨total⟩]
  have each : ∀ bit, finiteCardinality ⟨fibers bit⟩ =
      flatMarkedRecursiveAvoidanceNative kg c (selectionSize vertices.elements forbidden) := by
    intro bit
    exact flat_marked_recursive_row_avoidance_ONE_coordinate_WHOLE_terminal_fiber kg c positive vertices h allocation
      forbidden terminalLabels (payload bit.val)
  have constant : bits.elements.map (fun bit => finiteCardinality ⟨fibers bit⟩) =
      bits.elements.map (fun _ => flatMarkedRecursiveAvoidanceNative kg c (selectionSize vertices.elements forbidden)) :=
    List.map_congr_left (fun bit _ => each bit)
  rw [constant, sum_map_constant, ← cardinality_from_listing ⟨bits⟩ bits,
    flat_marked_onlyR_selected_bits_off_count interiors core.1.val.val r selected]

public theorem portPrivate_FlatMarkedCanonicalTerminalJointCount_flatMarkedInjectedReturnSelectedSize {A B : Type u}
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

theorem flat_marked_canonical_terminal_joint_return_selected_query_WHOLE_count
    (kg : List (Nat × Nat)) (c : Nat) (positive : 0 < c)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (forbidden : V → Prop)
    (terminalLabels : ∀ v, forbidden v → FlatMarkedTerminalFrameLabel kg allocation.tag v)
    {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).entry)
    (r : Other) (core : FlatMarkedReturnCoreCode Other r)
    (selected : {a // OnlyOutputNeighbor core.1.val.val r a} → Prop)
    (physicalForbidden : ∀ v, forbidden v ↔
      v = (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).physical (labels.forward (some r)) ∨
      ∃ a : {a // OnlyOutputNeighbor core.1.val.val r a},
        (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).physical (labels.forward (some a.val)) = v ∧ selected a)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state) :
    let j := selectionSize (subtypeListing interiors (OnlyOutputNeighbor core.1.val.val r)).elements selected
    (2 ^ (graphMonopolyCount interiors core.1.val.val r - j) *
      (standaloneValidHeaderFMMShellQuery kg c (-1 - (j : Int)) false state).1 =
      finiteCardinality ⟨flatMarkedCanonicalTerminalJointListing kg c vertices h allocation forbidden
        interiors labels roots r core selected⟩) ∧
    StandaloneValidHeaderFMMSSDCacheModels
      (standaloneValidHeaderFMMShellQuery kg c (-1 - (j : Int)) false state).2 := by
  let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)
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
    exact portPrivate_FlatMarkedCanonicalTerminalJointCount_flatMarkedInjectedReturnSelectedSize interiors vertices f inj core.1.val.val r core.1.property selected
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
  rw [queried.1, flat_marked_canonical_terminal_joint_WHOLE_code_native_count kg c positive vertices h allocation
    forbidden terminalLabels interiors labels roots r core selected]


def flatMarkedCanonicalReturnSelectedFootprint
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    {Other : Type u}
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).Carrier)
    (r : Other) (core : FlatMarkedReturnCoreCode Other r)
    (selected : {a // OnlyOutputNeighbor core.1.val.val r a} → Prop) (v : V) : Prop :=
    let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)
    v = frame.physical (labels.forward (some r)) ∨
      ∃ a : {a // OnlyOutputNeighbor core.1.val.val r a}, frame.physical (labels.forward (some a.val)) = v ∧ selected a

theorem flat_marked_canonical_literal_return_selected_query_WHOLE_count
    (kg : List (Nat × Nat)) (c : Nat) (positive : 0 < c)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).entry)
    (r : Other) (core : FlatMarkedReturnCoreCode Other r)
    (selected : {a // OnlyOutputNeighbor core.1.val.val r a} → Prop)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state) :
    let j := selectionSize (subtypeListing interiors (OnlyOutputNeighbor core.1.val.val r)).elements selected
    (2 ^ (graphMonopolyCount interiors core.1.val.val r - j) *
      (standaloneValidHeaderFMMShellQuery kg c (-1 - (j : Int)) false state).1 =
      finiteCardinality ⟨flatMarkedCanonicalTerminalJointListing kg c vertices h allocation
        (flatMarkedCanonicalReturnSelectedFootprint kg c vertices h allocation labels r core selected)
        interiors labels roots r core selected⟩) ∧
    StandaloneValidHeaderFMMSSDCacheModels
      (standaloneValidHeaderFMMShellQuery kg c (-1 - (j : Int)) false state).2 := by
  have terminalLabels : ∀ v, flatMarkedCanonicalReturnSelectedFootprint kg c vertices h allocation labels r core selected v →
      FlatMarkedTerminalFrameLabel kg allocation.tag v := by
    rintro v (same | ⟨a, same, _⟩)
    · exact same.symm ▸ flat_marked_actual_terminal_core_physical_labels kg c vertices h allocation
        (fun _ => False) (labels.forward (some r))
    · exact same ▸ flat_marked_actual_terminal_core_physical_labels kg c vertices h allocation
        (fun _ => False) (labels.forward (some a.val))
  exact flat_marked_canonical_terminal_joint_return_selected_query_WHOLE_count kg c positive vertices h allocation
    _ terminalLabels interiors labels roots r core selected (fun _ => Iff.rfl) state valid


noncomputable def flatMarkedCanonicalUnsavedEvent
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    {Other : Type u}
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).Carrier)
    (r : Other) (core : FlatMarkedReturnCoreCode Other r)
    (code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code)
    (a : {a // OnlyOutputNeighbor core.1.val.val r a}) : Prop :=
  let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)
  flatMarkedRecursiveUnsavedOnlyR kg c vertices h allocation (frame.physical (labels.forward (some r)))
    (flat_marked_actual_terminal_core_physical_labels kg c vertices h allocation (fun _ => False) (labels.forward (some r)))
    code (frame.physical (labels.forward (some a.val)))

public theorem flatMarkedCanonicalSelectedIntersection
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).entry)
    (r : Other) (core : FlatMarkedReturnCoreCode Other r)
    (selected : {a // OnlyOutputNeighbor core.1.val.val r a} → Prop)
    (code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code) :
    ((∃ bits : {bits : FlatMarkedOnlyRBits core.1.val.val r // ∀ a, False → ¬ bits a},
      (flatMarkedRecursiveRowAvoidance kg c vertices h allocation (fun _ => False)).terminal code =
        flatMarkedActualCompletedTerminalPayload kg c vertices h allocation (fun _ => False) interiors labels roots r core bits.val ∧
      (flatMarkedRecursiveRowAvoidance kg c vertices h allocation
        (flatMarkedCanonicalReturnSelectedFootprint kg c vertices h allocation labels r core (fun _ => False))).avoids code) ∧
      ∀ a, selected a → flatMarkedCanonicalUnsavedEvent kg c vertices h allocation labels r core code a) ↔
    (∃ bits : {bits : FlatMarkedOnlyRBits core.1.val.val r // ∀ a, selected a → ¬ bits a},
      (flatMarkedRecursiveRowAvoidance kg c vertices h allocation (fun _ => False)).terminal code =
        flatMarkedActualCompletedTerminalPayload kg c vertices h allocation (fun _ => False) interiors labels roots r core bits.val ∧
      (flatMarkedRecursiveRowAvoidance kg c vertices h allocation
        (flatMarkedCanonicalReturnSelectedFootprint kg c vertices h allocation labels r core selected)).avoids code) := by
  let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)
  let ret := frame.physical (labels.forward (some r))
  let point := fun a : {a // OnlyOutputNeighbor core.1.val.val r a} => frame.physical (labels.forward (some a.val))
  let picked : V → Prop := fun v => ∃ a, point a = v ∧ selected a
  have retTerminal := flat_marked_actual_terminal_core_physical_labels kg c vertices h allocation
    (fun _ => False) (labels.forward (some r))
  have baseFootprint : flatMarkedCanonicalReturnSelectedFootprint kg c vertices h allocation labels r core (fun _ => False) =
      (fun v => v = ret) := by
    funext v
    simp only [flatMarkedCanonicalReturnSelectedFootprint, and_false, exists_false, or_false]
    rfl
  have footprint : flatMarkedCanonicalReturnSelectedFootprint kg c vertices h allocation labels r core selected =
      (fun v => v = ret ∨ picked v) := rfl
  have chosen : (∀ a, selected a → flatMarkedCanonicalUnsavedEvent kg c vertices h allocation labels r core code a) ↔
      ∀ v, picked v → flatMarkedRecursiveUnsavedOnlyR kg c vertices h allocation ret retTerminal code v := by
    constructor
    · rintro all v ⟨a, same, hit⟩
      exact same ▸ all a hit
    · intro all a hit
      exact all (point a) ⟨a, rfl, hit⟩
  have terminalBits : ∀ (bits : FlatMarkedOnlyRBits core.1.val.val r),
      (flatMarkedRecursiveRowAvoidance kg c vertices h allocation (fun _ => False)).terminal code =
        flatMarkedActualCompletedTerminalPayload kg c vertices h allocation (fun _ => False) interiors labels roots r core bits →
      ((∀ v, picked v → flatMarkedRecursiveTerminalBadEvent kg c vertices h allocation ret retTerminal code v) ↔
        ∀ a, selected a → ¬ bits a) := by
    intro bits getter
    have each : ∀ a : {a // OnlyOutputNeighbor core.1.val.val r a},
        flatMarkedRecursiveTerminalBadEvent kg c vertices h allocation ret retTerminal code (point a) ↔ ¬ bits a := by
      intro a
      have actual := (flat_marked_terminal_predicates_actual_getter_BOTH_iff kg c vertices h allocation
        (fun _ => False) ret retTerminal code).2 (point a)
      rw [getter] at actual
      exact actual.trans ((flat_marked_actual_completed_terminal_payload_return_bits_FULL_q
        kg c vertices h allocation (fun _ => False) interiors labels roots r core bits).2.1 a)
    constructor
    · intro all a hit
      exact (each a).mp (all (point a) ⟨a, rfl, hit⟩)
    · rintro all v ⟨a, same, hit⟩
      exact same ▸ (each a).mpr (all a hit)
  rw [baseFootprint, footprint, chosen]
  constructor
  · rintro ⟨⟨bits, getter, rows⟩, all⟩
    have saved := (flat_marked_recursive_return_and_selected_bad_events_BOTH_iff kg c vertices h allocation
      ret retTerminal picked code).mp ⟨rows, all⟩
    exact ⟨⟨bits.val, (terminalBits bits.val getter).mp saved.1⟩, getter, saved.2⟩
  · rintro ⟨bits, getter, rows⟩
    have events := (terminalBits bits.val getter).mpr bits.property
    have saved := (flat_marked_recursive_return_and_selected_bad_events_BOTH_iff kg c vertices h allocation
      ret retTerminal picked code).mpr ⟨events, rows⟩
    exact ⟨⟨⟨bits.val, fun _ impossible => False.elim impossible⟩, getter, saved.1⟩, saved.2⟩


theorem flat_marked_canonical_ACTUAL_selected_unsaved_intersection_source_count
    (kg : List (Nat × Nat)) (c : Nat) (positive : 0 < c)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).entry)
    (r : Other) (core : FlatMarkedReturnCoreCode Other r)
    (selected : {a // OnlyOutputNeighbor core.1.val.val r a} → Prop) :
    let population := flatMarkedCanonicalTerminalJointListing kg c vertices h allocation
      (flatMarkedCanonicalReturnSelectedFootprint kg c vertices h allocation labels r core (fun _ => False))
      interiors labels roots r core (fun _ => False)
    let events := subtypeListing interiors (OnlyOutputNeighbor core.1.val.val r)
    let j := selectionSize events.elements selected
    finiteCardinality ⟨selectedEventListing population events
      (fun code => flatMarkedCanonicalUnsavedEvent kg c vertices h allocation labels r core code.val) selected⟩ =
      2 ^ (graphMonopolyCount interiors core.1.val.val r - j) *
        standaloneValidHeaderFMMShellSource kg c (-1 - (j : Int)) false := by
  let population := flatMarkedCanonicalTerminalJointListing kg c vertices h allocation
    (flatMarkedCanonicalReturnSelectedFootprint kg c vertices h allocation labels r core (fun _ => False))
    interiors labels roots r core (fun _ => False)
  let events := subtypeListing interiors (OnlyOutputNeighbor core.1.val.val r)
  let hit := fun (code : portPrivate_FlatMarkedCanonicalTerminalJointCount_flatMarkedListingCarrier population) => flatMarkedCanonicalUnsavedEvent kg c vertices h allocation labels r core code.val
  let intersections := selectedEventListing population events hit selected
  let joint := flatMarkedCanonicalTerminalJointListing kg c vertices h allocation
    (flatMarkedCanonicalReturnSelectedFootprint kg c vertices h allocation labels r core selected)
    interiors labels roots r core selected
  have counts : finiteCardinality ⟨intersections⟩ = finiteCardinality ⟨joint⟩ := by
    let forward := fun value : {code : {code // ∃ bits : {bits : FlatMarkedOnlyRBits core.1.val.val r // ∀ a, False → ¬ bits a},
        (flatMarkedRecursiveRowAvoidance kg c vertices h allocation (fun _ => False)).terminal code =
          flatMarkedActualCompletedTerminalPayload kg c vertices h allocation (fun _ => False) interiors labels roots r core bits.val ∧
        (flatMarkedRecursiveRowAvoidance kg c vertices h allocation
          (flatMarkedCanonicalReturnSelectedFootprint kg c vertices h allocation labels r core (fun _ => False))).avoids code} //
        SelectionHit events.elements (hit code) selected} =>
      (⟨value.val.val, (flatMarkedCanonicalSelectedIntersection kg c vertices h allocation interiors labels roots r core selected value.val.val).mp
        ⟨value.val.property, fun a chosen => value.property a (events.complete a) chosen⟩⟩ : portPrivate_FlatMarkedCanonicalTerminalJointCount_flatMarkedListingCarrier joint)
    let backward := fun value : {code // ∃ bits : {bits : FlatMarkedOnlyRBits core.1.val.val r // ∀ a, selected a → ¬ bits a},
        (flatMarkedRecursiveRowAvoidance kg c vertices h allocation (fun _ => False)).terminal code =
          flatMarkedActualCompletedTerminalPayload kg c vertices h allocation (fun _ => False) interiors labels roots r core bits.val ∧
        (flatMarkedRecursiveRowAvoidance kg c vertices h allocation
          (flatMarkedCanonicalReturnSelectedFootprint kg c vertices h allocation labels r core selected)).avoids code} =>
      let facts := (flatMarkedCanonicalSelectedIntersection kg c vertices h allocation interiors labels roots r core selected value.val).mpr value.property
      (⟨⟨value.val, facts.1⟩, fun a _ chosen => facts.2 a chosen⟩ : portPrivate_FlatMarkedCanonicalTerminalJointCount_flatMarkedListingCarrier intersections)
    exact cardinality_bijection ⟨intersections⟩ ⟨joint⟩ forward backward
      (fun _ => rfl) (fun _ => rfl)
  have queried := flat_marked_canonical_literal_return_selected_query_WHOLE_count kg c positive vertices h allocation
    interiors labels roots r core selected _ standalone_valid_header_fmm_ssd_empty_cache_models
  have native := standalone_valid_header_fmm_shell_query_models kg c
    (-1 - (selectionSize events.elements selected : Int)) false _ standalone_valid_header_fmm_ssd_empty_cache_models
  exact counts.trans (queried.1.symm.trans (congrArg
    (fun n => 2 ^ (graphMonopolyCount interiors core.1.val.val r - selectionSize events.elements selected) * n) native.1))

theorem flat_marked_canonical_ACTUAL_unsaved_avoidance_signed_subset_source_count
    (kg : List (Nat × Nat)) (c : Nat) (positive : 0 < c)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).entry)
    (r : Other) (core : FlatMarkedReturnCoreCode Other r) :
    let population := flatMarkedCanonicalTerminalJointListing kg c vertices h allocation
      (flatMarkedCanonicalReturnSelectedFootprint kg c vertices h allocation labels r core (fun _ => False))
      interiors labels roots r core (fun _ => False)
    let events := subtypeListing interiors (OnlyOutputNeighbor core.1.val.val r)
    let hit := fun (code : portPrivate_FlatMarkedCanonicalTerminalJointCount_flatMarkedListingCarrier population) => flatMarkedCanonicalUnsavedEvent kg c vertices h allocation labels r core code.val
    (finiteCardinality ⟨subtypeListing population (fun code => ¬ SomeHit events.elements (hit code))⟩ : Int) =
      ((predicateCandidates events.elements).map (fun selected =>
        let j := selectionSize events.elements selected
        AlternatingSign j *
          ((2 ^ (graphMonopolyCount interiors core.1.val.val r - j) *
            standaloneValidHeaderFMMShellSource kg c (-1 - (j : Int)) false : Nat) : Int))).sum := by
  let population := flatMarkedCanonicalTerminalJointListing kg c vertices h allocation
    (flatMarkedCanonicalReturnSelectedFootprint kg c vertices h allocation labels r core (fun _ => False))
    interiors labels roots r core (fun _ => False)
  let events := subtypeListing interiors (OnlyOutputNeighbor core.1.val.val r)
  let hit := fun (code : portPrivate_FlatMarkedCanonicalTerminalJointCount_flatMarkedListingCarrier population) => flatMarkedCanonicalUnsavedEvent kg c vertices h allocation labels r core code.val
  have sieve := selected_event_avoidance_count population events hit
  apply sieve.trans
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  rw [flat_marked_canonical_ACTUAL_selected_unsaved_intersection_source_count kg c positive vertices h allocation
    interiors labels roots r core selected]

theorem flat_marked_canonical_ACTUAL_unsaved_avoidance_signed_binomial_source_count
    (kg : List (Nat × Nat)) (c : Nat) (positive : 0 < c)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).entry)
    (r : Other) (core : FlatMarkedReturnCoreCode Other r) :
    let population := flatMarkedCanonicalTerminalJointListing kg c vertices h allocation
      (flatMarkedCanonicalReturnSelectedFootprint kg c vertices h allocation labels r core (fun _ => False))
      interiors labels roots r core (fun _ => False)
    let events := subtypeListing interiors (OnlyOutputNeighbor core.1.val.val r)
    let ro := graphMonopolyCount interiors core.1.val.val r
    let hit := fun code => flatMarkedCanonicalUnsavedEvent kg c vertices h allocation labels r core code.val
    (finiteCardinality ⟨subtypeListing population (fun code => ¬ SomeHit events.elements (hit code))⟩ : Int) =
      IntPrefixSum (ro + 1) (fun j => (Binomial ro j : Int) * AlternatingSign j *
        ((2 ^ (ro - j) * standaloneValidHeaderFMMShellSource kg c (-1 - (j : Int)) false : Nat) : Int)) := by
  let events := subtypeListing interiors (OnlyOutputNeighbor core.1.val.val r)
  let ro := graphMonopolyCount interiors core.1.val.val r
  have grouped := subset_integer_size_sum events
    (fun j => AlternatingSign j * ((2 ^ (ro - j) *
      standaloneValidHeaderFMMShellSource kg c (-1 - (j : Int)) false : Nat) : Int))
  have size : events.elements.length = ro :=
    selection_size_listing interiors (OnlyOutputNeighbor core.1.val.val r)
  rw [size] at grouped
  have actual := flat_marked_canonical_ACTUAL_unsaved_avoidance_signed_subset_source_count kg c positive vertices h allocation
    interiors labels roots r core
  exact actual.trans (grouped.trans (congrArg (IntPrefixSum (ro + 1))
    (funext (fun j => (Int.mul_assoc (Binomial ro j : Int) (AlternatingSign j) _).symm))))


-- Public interface reuses the accepted concrete intersection equivalence.
theorem flat_marked_canonical_selected_unsaved_intersection_BOTH_conditions
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).entry)
    (r : Other) (core : FlatMarkedReturnCoreCode Other r)
    (selected : {a // OnlyOutputNeighbor core.1.val.val r a} → Prop)
    (code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code) :
    ((∃ bits : {bits : FlatMarkedOnlyRBits core.1.val.val r // ∀ a, False → ¬ bits a},
      (flatMarkedRecursiveRowAvoidance kg c vertices h allocation (fun _ => False)).terminal code =
        flatMarkedActualCompletedTerminalPayload kg c vertices h allocation (fun _ => False) interiors labels roots r core bits.val ∧
      (flatMarkedRecursiveRowAvoidance kg c vertices h allocation
        (flatMarkedCanonicalReturnSelectedFootprint kg c vertices h allocation labels r core (fun _ => False))).avoids code) ∧
      ∀ a, selected a → flatMarkedCanonicalUnsavedEvent kg c vertices h allocation labels r core code a) ↔
    (∃ bits : {bits : FlatMarkedOnlyRBits core.1.val.val r // ∀ a, selected a → ¬ bits a},
      (flatMarkedRecursiveRowAvoidance kg c vertices h allocation (fun _ => False)).terminal code =
        flatMarkedActualCompletedTerminalPayload kg c vertices h allocation (fun _ => False) interiors labels roots r core bits.val ∧
      (flatMarkedRecursiveRowAvoidance kg c vertices h allocation
        (flatMarkedCanonicalReturnSelectedFootprint kg c vertices h allocation labels r core selected)).avoids code) :=
  flatMarkedCanonicalSelectedIntersection kg c vertices h allocation interiors labels roots r core selected code

theorem flat_marked_injected_return_selected_footprint_size {A B : Type u}
    (source : FiniteListing A) (target : FiniteListing B) (f : A → B)
    (injective : ∀ {a b}, f a = f b → a = b) (E : A → A → Prop) (r : A)
    (sink : Sink E r) (selected : {a // OnlyOutputNeighbor E r a} → Prop) :
    selectionSize target.elements (fun v => v = f r ∨
      ∃ a : {a // OnlyOutputNeighbor E r a}, f a.val = v ∧ selected a) =
      1 + selectionSize (subtypeListing source (OnlyOutputNeighbor E r)).elements selected :=
  portPrivate_FlatMarkedCanonicalTerminalJointCount_flatMarkedInjectedReturnSelectedSize source target f injective E r sink selected

end ReducibleFlow.Formal


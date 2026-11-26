module
public import FlatMarkedCanonicalTerminalJointCount

@[expose] public section

/-! The actual terminal onlyR events exhaust EVERY original-node bad event.
Consequently the signed binomial source counts Strong on the WHOLE remaining
physical carrier, rather than merely avoiding a selected terminal prefix. -/
namespace ReducibleFlow.Formal
universe u

public abbrev flatMarkedRemainingListingCarrier {A : Type u} (_ : FiniteListing A) : Type u := A

public theorem flatMarkedCanonicalCompletedObserverBadExhaustion
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).entry)
    (r : Other) (core : FlatMarkedReturnCoreCode Other r) (bits : FlatMarkedOnlyRBits core.1.val.val r) (v : V) :
    let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)
    let payload := flatMarkedActualCompletedTerminalPayload kg c vertices h allocation (fun _ => False) interiors labels roots r core bits
    let observe := flatMarkedTerminalGraphObserver kg c vertices h allocation (fun _ => False) payload
    (OnlyOutputNeighbor (deleteVertex observe h) (frame.physical (labels.forward (some r))) v ∧ ¬ observe v h) ↔
      ∃ a : {a // OnlyOutputNeighbor core.1.val.val r a}, frame.physical (labels.forward (some a.val)) = v ∧ ¬ bits a := by
  let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)
  let full := flatMarkedCompletedReturnCoreGraph interiors r core bits
  let payload := flatMarkedActualCompletedTerminalPayload kg c vertices h allocation (fun _ => False) interiors labels roots r core bits
  let observe := flatMarkedTerminalGraphObserver kg c vertices h allocation (fun _ => False) payload
  let ret := frame.physical (labels.forward (some r))
  have decoded : frame.graphs.forward payload = flatMarkedTransportFlatStrong labels roots full := frame.graphs.right_inverse _
  let iso := transportedRelationIso labels full.val
  constructor
  · rintro bad
    obtain ⟨p, q, sameV, sameR, edge⟩ := (frame.arcs payload v ret).mp bad.1.1.2.2
    have atR : q = labels.forward (some r) := frame.physical_injective sameR
    have atP : (OnlyOutputNeighbor (deleteVertex observe h) ret (frame.physical p) ∧ ¬ observe (frame.physical p) h) :=
      sameV.symm ▸ bad
    have child := (flat_marked_actual_terminal_core_predicates_BOTH_iff kg c vertices h allocation
      (fun _ => False) payload (labels.forward (some r))).2 p |>.mp atP
    rw [decoded] at child
    cases old : labels.backward p with
    | none =>
      have located : labels.forward none = p := (congrArg labels.forward old).symm.trans (labels.right_inverse p)
      have ph : frame.physical p = h := (congrArg frame.physical (located.symm.trans roots)).trans frame.physical_entry
      exact False.elim (bad.1.1.1 (sameV.symm.trans ph))
    | some a =>
      have located : labels.forward (some a) = p := (congrArg labels.forward old).symm.trans (labels.right_inverse p)
      have onlyIso := iso_only_output_neighbor (iso.deleted none) (some r) (some a)
      dsimp only [GraphIso.deleted, iso, transportedRelationIso] at onlyIso
      rw [roots, located] at onlyIso
      have oldOnly := (flat_marked_completed_core_old_onlyR_iff interiors r core bits a).mp (onlyIso.mpr child.1)
      let selected : {a // OnlyOutputNeighbor core.1.val.val r a} := ⟨a, oldOnly⟩
      have entryIso := iso.edge_iff (some a) none
      change full.val (some a) none ↔ (flatMarkedTransportFlatStrong labels roots full).val (labels.forward (some a)) (labels.forward none) at entryIso
      rw [roots, located] at entryIso
      refine ⟨selected, (congrArg frame.physical located).trans sameV, ?_⟩
      intro bit
      exact child.2 (entryIso.mp ((flat_marked_completed_onlyR_return_iff interiors r core bits selected).mpr bit))
  · rintro ⟨a, same, off⟩
    have event := (flat_marked_actual_completed_terminal_payload_return_bits_FULL_q kg c vertices h allocation
      (fun _ => False) interiors labels roots r core bits).2.1 a |>.mpr off
    exact same ▸ event

theorem flat_marked_canonical_terminal_bad_EVERY_original_node_exhaustion
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).entry)
    (r : Other) (core : FlatMarkedReturnCoreCode Other r) (bits : FlatMarkedOnlyRBits core.1.val.val r)
    (code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code)
    (getter : (flatMarkedRecursiveRowAvoidance kg c vertices h allocation (fun _ => False)).terminal code =
      flatMarkedActualCompletedTerminalPayload kg c vertices h allocation (fun _ => False) interiors labels roots r core bits)
    (v : V) :
    let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)
    flatMarkedRecursiveTerminalBadEvent kg c vertices h allocation (frame.physical (labels.forward (some r)))
      (flat_marked_actual_terminal_core_physical_labels kg c vertices h allocation (fun _ => False) (labels.forward (some r))) code v ↔
      ∃ a : {a // OnlyOutputNeighbor core.1.val.val r a}, frame.physical (labels.forward (some a.val)) = v ∧ ¬ bits a := by
  have actual := (flat_marked_terminal_predicates_actual_getter_BOTH_iff kg c vertices h allocation (fun _ => False)
    _ (flat_marked_actual_terminal_core_physical_labels kg c vertices h allocation (fun _ => False) (labels.forward (some r))) code).2 v
  rw [getter] at actual
  exact actual.trans (flatMarkedCanonicalCompletedObserverBadExhaustion kg c vertices h allocation interiors labels roots r core bits v)

theorem flat_marked_canonical_unsaved_EVERY_original_node_exhaustion
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).entry)
    (r : Other) (core : FlatMarkedReturnCoreCode Other r) (bits : FlatMarkedOnlyRBits core.1.val.val r)
    (code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code)
    (getter : (flatMarkedRecursiveRowAvoidance kg c vertices h allocation (fun _ => False)).terminal code =
      flatMarkedActualCompletedTerminalPayload kg c vertices h allocation (fun _ => False) interiors labels roots r core bits)
    (v : V) :
    let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)
    flatMarkedRecursiveUnsavedOnlyR kg c vertices h allocation (frame.physical (labels.forward (some r)))
      (flat_marked_actual_terminal_core_physical_labels kg c vertices h allocation (fun _ => False) (labels.forward (some r))) code v ↔
      ∃ a : {a // OnlyOutputNeighbor core.1.val.val r a}, frame.physical (labels.forward (some a.val)) = v ∧
        flatMarkedCanonicalUnsavedEvent kg c vertices h allocation labels r core code a := by
  constructor
  · intro bad
    have terminal := (flat_marked_recursive_bad_event_ALL_singleton_rows_BOTH_iff kg c vertices h allocation _
      (flat_marked_actual_terminal_core_physical_labels kg c vertices h allocation (fun _ => False) (labels.forward (some r))) code v).mp bad |>.1
    obtain ⟨a, same, _⟩ := (flat_marked_canonical_terminal_bad_EVERY_original_node_exhaustion kg c vertices h allocation
      interiors labels roots r core bits code getter v).mp terminal
    refine ⟨a, same, ?_⟩
    change flatMarkedRecursiveUnsavedOnlyR kg c vertices h allocation _
      (flat_marked_actual_terminal_core_physical_labels kg c vertices h allocation (fun _ => False) (labels.forward (some r)))
      code ((flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).physical (labels.forward (some a.val)))
    exact same.symm ▸ bad
  · rintro ⟨a, same, bad⟩
    exact same ▸ bad

theorem flat_marked_canonical_WHOLE_remaining_Strong_ACTUAL_avoidance_iff
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).entry)
    (r : Other) (core : FlatMarkedReturnCoreCode Other r)
    (code : flatMarkedRemainingListingCarrier (flatMarkedCanonicalTerminalJointListing kg c vertices h allocation
      (flatMarkedCanonicalReturnSelectedFootprint kg c vertices h allocation labels r core (fun _ => False))
      interiors labels roots r core (fun _ => False))) :
    let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)
    Strong (inducedRelation ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code.val).val
      (fun v => v ≠ frame.physical (labels.forward (some r)))) ↔
      ¬ SomeHit (subtypeListing interiors (OnlyOutputNeighbor core.1.val.val r)).elements
        (flatMarkedCanonicalUnsavedEvent kg c vertices h allocation labels r core code.val) := by
  let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)
  let ret := frame.physical (labels.forward (some r))
  have retTerminal := flat_marked_actual_terminal_core_physical_labels kg c vertices h allocation
    (fun _ => False) (labels.forward (some r))
  have different : ret ≠ h := by
    intro same
    have atEntry := frame.physical_injective (same.trans frame.physical_entry.symm)
    have atRoot := label_iso_injective labels (atEntry.trans roots.symm)
    cases atRoot
  obtain ⟨bits, getter, rows⟩ := code.property
  have actual := flat_marked_terminal_predicates_actual_getter_BOTH_iff kg c vertices h allocation
    (fun _ => False) ret retTerminal code.val
  rw [getter] at actual
  have terminalReturn := actual.1.mpr (flat_marked_actual_completed_terminal_payload_return_bits_FULL_q kg c vertices h allocation
    (fun _ => False) interiors labels roots r core bits.val).1
  have baseFootprint : flatMarkedCanonicalReturnSelectedFootprint kg c vertices h allocation labels r core (fun _ => False) =
      (fun v => v = ret) := by
    funext v
    simp only [flatMarkedCanonicalReturnSelectedFootprint, and_false, exists_false, or_false]
    rfl
  have returnRows : (flatMarkedRecursiveRowAvoidance kg c vertices h allocation (fun v => v = ret)).avoids code.val :=
    Eq.mp (congrArg (fun forbidden => (flatMarkedRecursiveRowAvoidance kg c vertices h allocation forbidden).avoids code.val)
      baseFootprint) rows
  have whole := flat_marked_recursive_remaining_Strong_from_terminal_return_rows_iff kg c vertices h allocation
    ret retTerminal different code.val terminalReturn returnRows
  apply whole.trans
  constructor
  · rintro noBad ⟨a, _, hit⟩
    exact noBad (frame.physical (labels.forward (some a.val))) hit
  · intro noHit v bad
    obtain ⟨a, _, hit⟩ := (flat_marked_canonical_unsaved_EVERY_original_node_exhaustion kg c vertices h allocation
      interiors labels roots r core bits.val code.val getter v).mp bad
    exact noHit ⟨a, (subtypeListing interiors (OnlyOutputNeighbor core.1.val.val r)).complete a, hit⟩

theorem flat_marked_canonical_WHOLE_remaining_Strong_signed_binomial_source_count
    (kg : List (Nat × Nat)) (c : Nat) (positive : 0 < c)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).entry)
    (r : Other) (core : FlatMarkedReturnCoreCode Other r) :
    let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)
    let population := flatMarkedCanonicalTerminalJointListing kg c vertices h allocation
      (flatMarkedCanonicalReturnSelectedFootprint kg c vertices h allocation labels r core (fun _ => False))
      interiors labels roots r core (fun _ => False)
    let ro := graphMonopolyCount interiors core.1.val.val r
    (finiteCardinality ⟨subtypeListing population (fun code =>
      Strong (inducedRelation ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code.val).val
        (fun v => v ≠ frame.physical (labels.forward (some r)))))⟩ : Int) =
      IntPrefixSum (ro + 1) (fun j => (Binomial ro j : Int) * AlternatingSign j *
        ((2 ^ (ro - j) * standaloneValidHeaderFMMShellSource kg c (-1 - (j : Int)) false : Nat) : Int)) := by
  let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)
  let population := flatMarkedCanonicalTerminalJointListing kg c vertices h allocation
    (flatMarkedCanonicalReturnSelectedFootprint kg c vertices h allocation labels r core (fun _ => False))
    interiors labels roots r core (fun _ => False)
  have same : (fun code : flatMarkedRemainingListingCarrier population =>
      Strong (inducedRelation ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code.val).val
        (fun v => v ≠ frame.physical (labels.forward (some r))))) =
      (fun code => ¬ SomeHit (subtypeListing interiors (OnlyOutputNeighbor core.1.val.val r)).elements
        (flatMarkedCanonicalUnsavedEvent kg c vertices h allocation labels r core code.val)) := by
    funext code
    exact propext (flat_marked_canonical_WHOLE_remaining_Strong_ACTUAL_avoidance_iff kg c vertices h allocation
      interiors labels roots r core code)
  have counts := congrArg (fun predicate : flatMarkedRemainingListingCarrier population → Prop =>
    finiteCardinality ⟨subtypeListing population predicate⟩) same
  exact (congrArg (fun count : Nat => (count : Int)) counts).trans
    (flat_marked_canonical_ACTUAL_unsaved_avoidance_signed_binomial_source_count kg c positive vertices h allocation
      interiors labels roots r core)


end ReducibleFlow.Formal


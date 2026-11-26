module
public import FlatMarkedTerminalPredicateGetter
public import FlatMarkedShellReturnSave

@[expose] public section

/-! The ACTUAL retained terminal payload has its own finite physical carrier.
The graph/payload maps are inverse, without a source-match premise. -/
namespace ReducibleFlow.Formal
universe u

structure FlatMarkedTerminalCoreFrame {V : Type u} (h : V) (Terminal : Type u)
    (observe : Terminal → V → V → Prop) where
  Carrier : Type u
  vertices : FiniteListing Carrier
  entry : Carrier
  physical : Carrier → V
  physical_injective : ∀ {a b}, physical a = physical b → a = b
  physical_entry : physical entry = h
  graphs : LabelIso Terminal (FlatStrongGraph Carrier entry)
  arcs : ∀ graph a b, observe graph a b ↔
    ∃ p q, physical p = a ∧ physical q = b ∧ (graphs.forward graph).val p q

public def flatMarkedTerminalCastLabels {A B : Type u} (same : A = B) : LabelIso A B where
  forward := Eq.mp same
  backward := Eq.mpr same
  left_inverse := by cases same; exact fun _ => rfl
  right_inverse := by cases same; exact fun _ => rfl

noncomputable def flatMarkedActualTerminalCoreFrame (kg : List (Nat × Nat)) (c : Nat)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (forbidden : V → Prop) :
    FlatMarkedTerminalCoreFrame h (flatMarkedRecursiveRowAvoidance kg c vertices h allocation forbidden).Terminal
      (flatMarkedTerminalGraphObserver kg c vertices h allocation forbidden) := by
  cases kg with
  | nil =>
    have same : (flatMarkedRecursiveRowAvoidance [] c vertices h allocation forbidden).Terminal = FlatStrongGraph V h := by
      rw [flatMarkedRecursiveRowAvoidance.eq_def]
    refine ⟨V, vertices, h, id, fun eq => eq, rfl, flatMarkedTerminalCastLabels same, ?_⟩
    intro graph a b
    rw [flatMarkedTerminalGraphObserver.eq_def]
    change (Eq.mp same graph).val a b ↔ ∃ p q, p = a ∧ q = b ∧ (Eq.mp same graph).val p q
    constructor
    · exact fun edge => ⟨a, b, rfl, rfl, edge⟩
    · rintro ⟨p, q, rfl, rfl, edge⟩; exact edge
  | cons pair rest =>
    rcases pair with ⟨k, g⟩
    let remaining := flatMarkedRootLabelGroups rest c
    let cores := subtypeListing vertices
      (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3))
    let entry := flatMarkedFrameEntry allocation
    let tailAllocation := flatMarkedIndependentFrameTailAllocation vertices h k g remaining allocation
    let child := flatMarkedActualTerminalCoreFrame rest c cores entry tailAllocation (fun p => forbidden p.val)
    have same : (flatMarkedRecursiveRowAvoidance ((k, g) :: rest) c vertices h allocation forbidden).Terminal =
        (flatMarkedRecursiveRowAvoidance rest c cores entry tailAllocation (fun p => forbidden p.val)).Terminal := by
      rw [flatMarkedRecursiveRowAvoidance.eq_def ((k, g) :: rest) c vertices h allocation forbidden]
      rfl
    let casts := flatMarkedTerminalCastLabels same
    let graphs : LabelIso (flatMarkedRecursiveRowAvoidance ((k, g) :: rest) c vertices h allocation forbidden).Terminal
        (FlatStrongGraph child.Carrier child.entry) :=
      ⟨fun graph => child.graphs.forward (casts.forward graph),
        fun graph => casts.backward (child.graphs.backward graph),
        fun graph => by rw [child.graphs.left_inverse, casts.left_inverse],
        fun graph => by rw [casts.right_inverse, child.graphs.right_inverse]⟩
    refine ⟨child.Carrier, child.vertices, child.entry, fun p => (child.physical p).val,
      fun eq => child.physical_injective (Subtype.ext eq), congrArg Subtype.val child.physical_entry,
      graphs, ?_⟩
    intro graph a b
    rw [flatMarkedTerminalGraphObserver.eq_def]
    change (∃ p q : FlatMarkedAllocationCore allocation.tag, p.val = a ∧ q.val = b ∧
      flatMarkedTerminalGraphObserver rest c cores entry tailAllocation (fun p => forbidden p.val)
        (Eq.mp same graph) p q) ↔ ∃ p q : child.Carrier,
      (child.physical p).val = a ∧ (child.physical q).val = b ∧
        (child.graphs.forward (Eq.mp same graph)).val p q
    constructor
    · rintro ⟨p, q, sameA, sameB, edge⟩
      obtain ⟨x, y, atP, atQ, hit⟩ := (child.arcs (Eq.mp same graph) p q).mp edge
      exact ⟨x, y, (congrArg Subtype.val atP).trans sameA,
        (congrArg Subtype.val atQ).trans sameB, hit⟩
    · rintro ⟨p, q, sameA, sameB, edge⟩
      exact ⟨child.physical p, child.physical q, sameA, sameB,
        (child.arcs (Eq.mp same graph) (child.physical p) (child.physical q)).mpr ⟨p, q, rfl, rfl, edge⟩⟩
termination_by kg.length

theorem flat_marked_actual_terminal_core_frame_arcs (kg : List (Nat × Nat)) (c : Nat)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (forbidden : V → Prop)
    (graph : (flatMarkedRecursiveRowAvoidance kg c vertices h allocation forbidden).Terminal)
    (a b : (flatMarkedActualTerminalCoreFrame kg c vertices h allocation forbidden).Carrier) :
    flatMarkedTerminalGraphObserver kg c vertices h allocation forbidden graph
      ((flatMarkedActualTerminalCoreFrame kg c vertices h allocation forbidden).physical a)
      ((flatMarkedActualTerminalCoreFrame kg c vertices h allocation forbidden).physical b) ↔
      ((flatMarkedActualTerminalCoreFrame kg c vertices h allocation forbidden).graphs.forward graph).val a b := by
  let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation forbidden
  rw [frame.arcs]
  constructor
  · rintro ⟨p, q, sameA, sameB, edge⟩
    exact frame.physical_injective sameA ▸ frame.physical_injective sameB ▸ edge
  · exact fun edge => ⟨a, b, rfl, rfl, edge⟩

public theorem flatMarkedTerminalCoreFramePredicates {V T : Type u} {h : V}
    (observe : T → V → V → Prop) (frame : FlatMarkedTerminalCoreFrame h T observe)
    (graph : T) (r : frame.Carrier) :
    ((∀ b, observe graph (frame.physical r) b → b = h) ↔
      ∀ b, (frame.graphs.forward graph).val r b → b = frame.entry) ∧
    (∀ a, (OnlyOutputNeighbor (deleteVertex (observe graph) h) (frame.physical r) (frame.physical a) ∧
      ¬ observe graph (frame.physical a) h) ↔
      OnlyOutputNeighbor (deleteVertex (frame.graphs.forward graph).val frame.entry) r a ∧
      ¬ (frame.graphs.forward graph).val a frame.entry) := by
  have physicalArcs : ∀ a b, observe graph (frame.physical a) (frame.physical b) ↔
      (frame.graphs.forward graph).val a b := by
    intro a b
    rw [frame.arcs]
    constructor
    · rintro ⟨p, q, sameA, sameB, edge⟩
      exact frame.physical_injective sameA ▸ frame.physical_injective sameB ▸ edge
    · exact fun edge => ⟨a, b, rfl, rfl, edge⟩
  have entryArcs : ∀ a, observe graph (frame.physical a) h ↔
      (frame.graphs.forward graph).val a frame.entry := by
    intro a
    have same := congrArg (observe graph (frame.physical a)) frame.physical_entry
    have hit := physicalArcs a frame.entry
    rw [same] at hit
    exact hit
  constructor
  · constructor
    · intro whole b edge
      exact frame.physical_injective ((whole (frame.physical b) ((physicalArcs r b).mpr edge)).trans frame.physical_entry.symm)
    · intro child b edge
      obtain ⟨p, q, atR, atB, hit⟩ := (frame.arcs graph (frame.physical r) b).mp edge
      have pr : p = r := frame.physical_injective atR
      exact atB.symm.trans ((congrArg frame.physical (child q (pr ▸ hit))).trans frame.physical_entry)
  · intro a
    constructor
    · rintro ⟨only, noEntry⟩
      refine ⟨⟨⟨?_, ?_, (physicalArcs a r).mp only.1.2.2⟩, ?_⟩, ?_⟩
      · intro same
        exact only.1.1 ((congrArg frame.physical same).trans frame.physical_entry)
      · intro same
        exact only.1.2.1 ((congrArg frame.physical same).trans frame.physical_entry)
      · intro b edge
        have ah : frame.physical a ≠ h := only.1.1
        have bh : frame.physical b ≠ h := fun same => edge.2.1 (frame.physical_injective (same.trans frame.physical_entry.symm))
        exact frame.physical_injective (only.2 (frame.physical b) ⟨ah, bh, (physicalArcs a b).mpr edge.2.2⟩)
      · exact fun edge => noEntry ((entryArcs a).mpr edge)
    · rintro ⟨only, noEntry⟩
      have ah : frame.physical a ≠ h := fun same => only.1.1 (frame.physical_injective (same.trans frame.physical_entry.symm))
      have rh : frame.physical r ≠ h := fun same => only.1.2.1 (frame.physical_injective (same.trans frame.physical_entry.symm))
      refine ⟨⟨⟨ah, rh, (physicalArcs a r).mpr only.1.2.2⟩, ?_⟩, ?_⟩
      · intro b edge
        obtain ⟨p, q, atA, atB, hit⟩ := (frame.arcs graph (frame.physical a) b).mp edge.2.2
        have pa : p = a := frame.physical_injective atA
        have qh : q ≠ frame.entry := fun same => edge.2.1 (atB.symm.trans ((congrArg frame.physical same).trans frame.physical_entry))
        exact atB.symm.trans (congrArg frame.physical (only.2 q ⟨only.1.1, qh, pa ▸ hit⟩))
      · exact fun edge => noEntry ((entryArcs a).mp edge)

theorem flat_marked_actual_terminal_core_predicates_BOTH_iff
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (forbidden : V → Prop)
    (graph : (flatMarkedRecursiveRowAvoidance kg c vertices h allocation forbidden).Terminal)
    (r : (flatMarkedActualTerminalCoreFrame kg c vertices h allocation forbidden).Carrier) :
    let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation forbidden
    ((∀ b, flatMarkedTerminalGraphObserver kg c vertices h allocation forbidden graph (frame.physical r) b → b = h) ↔
      ∀ b, (frame.graphs.forward graph).val r b → b = frame.entry) ∧
    (∀ a, (OnlyOutputNeighbor (deleteVertex (flatMarkedTerminalGraphObserver kg c vertices h allocation forbidden graph) h)
      (frame.physical r) (frame.physical a) ∧
        ¬ flatMarkedTerminalGraphObserver kg c vertices h allocation forbidden graph (frame.physical a) h) ↔
      OnlyOutputNeighbor (deleteVertex (frame.graphs.forward graph).val frame.entry) r a ∧
        ¬ (frame.graphs.forward graph).val a frame.entry) :=
  flatMarkedTerminalCoreFramePredicates _ _ graph r


noncomputable def flatMarkedActualCompletedTerminalPayload
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (forbidden : V → Prop) {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation forbidden).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame kg c vertices h allocation forbidden).entry)
    (r : Other) (code : FlatMarkedReturnCoreCode Other r) (bits : FlatMarkedOnlyRBits code.1.val.val r) :
    (flatMarkedRecursiveRowAvoidance kg c vertices h allocation forbidden).Terminal :=
  (flatMarkedActualTerminalCoreFrame kg c vertices h allocation forbidden).graphs.backward
    (flatMarkedTransportFlatStrong labels roots (flatMarkedCompletedReturnCoreGraph interiors r code bits))

theorem flat_marked_actual_completed_terminal_payload_return_bits_FULL_q
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (forbidden : V → Prop) {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation forbidden).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame kg c vertices h allocation forbidden).entry)
    (r : Other) (code : FlatMarkedReturnCoreCode Other r) (bits : FlatMarkedOnlyRBits code.1.val.val r) :
    let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation forbidden
    let payload := flatMarkedActualCompletedTerminalPayload kg c vertices h allocation forbidden interiors labels roots r code bits
    (∀ b, flatMarkedTerminalGraphObserver kg c vertices h allocation forbidden payload
      (frame.physical (labels.forward (some r))) b → b = h) ∧
    (∀ a : {a // OnlyOutputNeighbor code.1.val.val r a},
      (OnlyOutputNeighbor (deleteVertex (flatMarkedTerminalGraphObserver kg c vertices h allocation forbidden payload) h)
        (frame.physical (labels.forward (some r))) (frame.physical (labels.forward (some a.val))) ∧
        ¬ flatMarkedTerminalGraphObserver kg c vertices h allocation forbidden payload
          (frame.physical (labels.forward (some a.val))) h) ↔ ¬ bits a) ∧
    graphInDegree frame.vertices (frame.graphs.forward payload).val (labels.forward (some r)) =
      (flatMarkedReturnCoreCodeKey interiors r code).1 := by
  let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation forbidden
  let full := flatMarkedCompletedReturnCoreGraph interiors r code bits
  let payload := flatMarkedActualCompletedTerminalPayload kg c vertices h allocation forbidden interiors labels roots r code bits
  have decoded : frame.graphs.forward payload = flatMarkedTransportFlatStrong labels roots full :=
    frame.graphs.right_inverse _
  have predicates := flat_marked_actual_terminal_core_predicates_BOTH_iff kg c vertices h allocation forbidden payload (labels.forward (some r))
  dsimp only at predicates
  rw [decoded] at predicates
  let iso := transportedRelationIso labels full.val
  refine ⟨predicates.1.mpr ?_, ?_, ?_⟩
  · intro b edge
    change full.val (labels.backward (labels.forward (some r))) (labels.backward b) at edge
    rw [labels.left_inverse] at edge
    have atEntry := (flat_marked_completed_return_core_only_entry interiors r code bits (labels.backward b)).mp edge
    exact (labels.right_inverse b).symm.trans ((congrArg labels.forward atEntry).trans roots)
  · intro a
    have only := (iso_only_output_neighbor (iso.deleted none) (some r) (some a.val)).mp
      ((flat_marked_completed_core_old_onlyR_iff interiors r code bits a.val).mpr a.property)
    dsimp only [GraphIso.deleted, iso, transportedRelationIso] at only
    change OnlyOutputNeighbor (deleteVertex (transportedRelation labels full.val) (labels.forward none))
      (labels.forward (some r)) (labels.forward (some a.val)) at only
    rw [roots] at only
    have edgeIff := iso.edge_iff (some a.val) none
    change full.val (some a.val) none ↔
      (flatMarkedTransportFlatStrong labels roots full).val (labels.forward (some a.val)) (labels.forward none) at edgeIff
    rw [roots] at edgeIff
    have bitIff := flat_marked_completed_onlyR_return_iff interiors r code bits a
    exact (predicates.2 (labels.forward (some a.val))).trans
      ⟨fun bad bit => bad.2 (edgeIff.mp (bitIff.mpr bit)),
        fun noBit => ⟨only, fun edge => noBit (bitIff.mp (edgeIff.mpr edge))⟩⟩
  · rw [decoded]
    have degree := selection_size_marked_relabel (optionListing interiors) frame.vertices labels
      (fun a => full.val a (some r))
      (fun a => (flatMarkedTransportFlatStrong labels roots full).val a (labels.forward (some r))) (fun a => (iso.edge_iff a (some r)).symm)
    exact degree.symm.trans (flat_marked_completed_return_core_FULL_q interiors r code bits)


theorem flat_marked_actual_completed_terminal_selected_bad_bits_native_count
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (forbidden : V → Prop) {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation forbidden).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame kg c vertices h allocation forbidden).entry)
    (r : Other) (code : FlatMarkedReturnCoreCode Other r)
    (selected : {a // OnlyOutputNeighbor code.1.val.val r a} → Prop) :
    let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation forbidden
    let hit := fun (bits : FlatMarkedOnlyRBits code.1.val.val r) a =>
      let payload := flatMarkedActualCompletedTerminalPayload kg c vertices h allocation forbidden interiors labels roots r code bits
      OnlyOutputNeighbor (deleteVertex (flatMarkedTerminalGraphObserver kg c vertices h allocation forbidden payload) h)
        (frame.physical (labels.forward (some r))) (frame.physical (labels.forward (some a.val))) ∧
        ¬ flatMarkedTerminalGraphObserver kg c vertices h allocation forbidden payload
          (frame.physical (labels.forward (some a.val))) h
    finiteCardinality ⟨subtypeListing (flatMarkedOnlyRBitsListing interiors code.1.val.val r)
      (fun bits => ∀ a, selected a → hit bits a)⟩ =
      2 ^ (graphMonopolyCount interiors code.1.val.val r -
        selectionSize (subtypeListing interiors (OnlyOutputNeighbor code.1.val.val r)).elements selected) := by
  dsimp only
  have each := fun bits => (flat_marked_actual_completed_terminal_payload_return_bits_FULL_q
    kg c vertices h allocation forbidden interiors labels roots r code bits).2.1
  rw [cardinality_bijection _
    ⟨avoidingPredicateListing (subtypeListing interiors (OnlyOutputNeighbor code.1.val.val r)) selected⟩
    (fun bits => ⟨bits.val, fun a chosen => (each bits.val a).mp (bits.property a chosen)⟩)
    (fun bits => ⟨bits.val, fun a chosen => (each bits.val a).mpr (bits.property a chosen)⟩)
    (fun _ => rfl) (fun _ => rfl)]
  exact flat_marked_onlyR_selected_bits_off_count interiors code.1.val.val r selected


end ReducibleFlow.Formal


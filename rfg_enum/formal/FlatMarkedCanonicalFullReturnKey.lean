module
public import FlatMarkedCanonicalRemainingStrongCount

@[expose] public section

/-! FULL physical return indegree is preserved through EVERY actual shell.
A terminal interior return receives no incoming arc from a nonterminal cell. -/
namespace ReducibleFlow.Formal
universe u

public theorem portPrivate_FlatMarkedCanonicalFullReturnKey_flatMarkedInterpreterAssemblyTransport {V : Type u} {h : V}
    {first second : FlatMarkedFrameInterpreter V h} (same : first = second) (code : first.Code) :
    first.assemble code = second.assemble (Eq.mp (congrArg FlatMarkedFrameInterpreter.Code same) code) := by
  cases same
  rfl

public theorem portPrivate_FlatMarkedCanonicalFullReturnKey_flatMarkedTerminalLabelLift {V : Type u} (tag : V → Option Nat)
    (rest : List (Nat × Nat)) (p : FlatMarkedAllocationCore tag)
    (terminal : FlatMarkedTerminalFrameLabel rest (flatMarkedAllocationCoreTag tag) p) :
    FlatMarkedTerminalFrameLabel ((0, 0) :: rest) tag p.val := by
  rcases p.property with empty | ⟨n, high⟩
  · exact Or.inl empty
  · rcases terminal with empty | last
    · change (tag p.val).map (fun n => n - 3) = none at empty
      simp [high] at empty
    · change (tag p.val).map (fun n => n - 3) = some (3 * rest.length) at last
      rw [high] at last
      simp only [Option.map_some, Nat.add_sub_cancel] at last
      have size := Option.some.inj last
      right
      rw [high, size]
      simp only [List.length_cons, Nat.mul_add, Nat.mul_one]


theorem flat_marked_recursive_terminal_interior_incoming_source_terminal
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (r : V) (terminal : FlatMarkedTerminalFrameLabel kg allocation.tag r) (different : r ≠ h)
    (code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code)
    (a : V) (edge : ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val a r) :
    FlatMarkedTerminalFrameLabel kg allocation.tag a := by
  induction kg generalizing V with
  | nil =>
    cases hit : allocation.tag a with
    | none => exact Or.inl hit
    | some n =>
      have bound := flat_marked_root_allocation_tag_bound vertices h (flatMarkedRootLabelGroups [] c) allocation hit
      change n < 1 at bound
      have zero : n = 0 := by omega
      exact Or.inr (hit.trans (congrArg some zero))
  | cons pair rest ih =>
    rcases pair with ⟨k, g⟩
    let remaining := flatMarkedRootLabelGroups rest c
    let chosen := flat_marked_independent_allocation_singleton_portal vertices h (k :: g :: remaining) allocation
    let x : V := Classical.choose chosen
    have firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x := (Classical.choose_spec chosen).2.2
    let cores := subtypeListing vertices
      (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3))
    let entry := flatMarkedFrameEntry allocation
    let tailAllocation := flatMarkedIndependentFrameTailAllocation vertices h k g remaining allocation
    let child := flatMarkedRecursiveFrameInterpreter rest c cores entry tailAllocation
    let portal := flatMarkedFramePortal allocation firstPortal
    have inCore : allocation.tag r = none ∨ ∃ n, allocation.tag r = some (n + 3) := by
      rcases terminal with empty | last
      · exact Or.inl empty
      · exact Or.inr ⟨3 * rest.length, by simpa only [List.length_cons, Nat.mul_add, Nat.mul_one] using last⟩
    let ret : FlatMarkedAllocationCore allocation.tag := ⟨r, inCore⟩
    have childTerminal : FlatMarkedTerminalFrameLabel rest tailAllocation.tag ret := by
      change (allocation.tag r).map (fun n => n - 3) = none ∨
        (allocation.tag r).map (fun n => n - 3) = some (3 * rest.length)
      rcases terminal with empty | last
      · rw [empty]; exact Or.inl rfl
      · rw [last]; right
        simp only [List.length_cons, Nat.mul_add, Nat.mul_one, Option.map_some]
        rfl
    have childDifferent : ret ≠ entry := fun same => different (congrArg Subtype.val same)
    have focusDifferent := flat_marked_recursive_mark_not_terminal_interior rest c cores entry tailAllocation ret childTerminal childDifferent
    let Code := (childCode : child.Code) ×
      FlatMarkedShellFactorCode (FlatMarkedAllocationCone allocation.tag)
        (FlatMarkedAllocationLimbo allocation.tag) (FlatMarkedCorePool (child.assemble childCode) child.mark) portal
    have codes : (flatMarkedRecursiveFrameInterpreter ((k, g) :: rest) c vertices h allocation).Code = Code := by
      rw [flatMarkedRecursiveFrameInterpreter.eq_def ((k, g) :: rest) c vertices h allocation]
      rfl
    let decoded : Code := Eq.mp codes code
    let shell := (flatMarkedFactorToFixedShell (child.assemble decoded.1) (child.valid decoded.1) decoded.2).val
    have assembled := portPrivate_FlatMarkedCanonicalFullReturnKey_flatMarkedInterpreterAssemblyTransport
      (flatMarkedRecursiveFrameInterpreter.eq_def ((k, g) :: rest) c vertices h allocation) code
    change (flatMarkedRecursiveFrameInterpreter ((k, g) :: rest) c vertices h allocation).assemble code =
      flatMarkedPhysicalFrameGraph vertices shell at assembled
    rw [assembled] at edge
    let labels := flatMarkedAllocationShellLabels allocation.tag
    have located := labels.right_inverse a
    have hit := (flat_marked_physical_frame_all_cells shell (labels.backward a) (.inr (.inr ret))).mp
      (located.symm ▸ edge)
    cases source : labels.backward a with
    | inl cone =>
      rw [source] at hit
      exact False.elim (focusDifferent hit.1.symm)
    | inr inner =>
      cases inner with
      | inl limbo =>
        rw [source] at hit
        exact False.elim hit
      | inr coreVertex =>
        rw [source] at hit located
        change coreVertex.val = a at located
        have old := ih cores entry tailAllocation ret childTerminal childDifferent decoded.1 coreVertex hit
        exact located ▸ portPrivate_FlatMarkedCanonicalFullReturnKey_flatMarkedTerminalLabelLift allocation.tag rest coreVertex old

public theorem flatMarkedTerminalFrameObservedDegree {V T : Type u} {h : V}
    (vertices : FiniteListing V) (observe : T → V → V → Prop)
    (frame : FlatMarkedTerminalCoreFrame h T observe) (graph : T) (r : frame.Carrier) :
    graphInDegree vertices (observe graph) (frame.physical r) =
      graphInDegree frame.vertices (frame.graphs.forward graph).val r := by
  let nodes := subtypeListing frame.vertices (fun p => (frame.graphs.forward graph).val p r)
  let physicalNodes := subtypeListing vertices (fun v => observe graph v (frame.physical r))
  let forward : {p // (frame.graphs.forward graph).val p r} → {v // observe graph v (frame.physical r)} :=
    fun p => ⟨frame.physical p.val, (frame.arcs graph (frame.physical p.val) (frame.physical r)).mpr
      ⟨p.val, r, rfl, rfl, p.property⟩⟩
  have injective : ∀ {a b}, forward a = forward b → a = b := by
    intro a b same
    exact Subtype.ext (frame.physical_injective (congrArg Subtype.val same))
  have surjective : ∀ v : {v // observe graph v (frame.physical r)}, ∃ p, forward p = v := by
    intro v
    obtain ⟨p, q, sameV, sameR, edge⟩ := (frame.arcs graph v.val (frame.physical r)).mp v.property
    have atR : q = r := frame.physical_injective sameR
    exact ⟨⟨p, atR ▸ edge⟩, Subtype.ext sameV⟩
  let backward := fun v => Classical.choose (surjective v)
  have counts := cardinality_bijection ⟨nodes⟩ ⟨physicalNodes⟩ forward backward
    (fun p => injective (Classical.choose_spec (surjective (forward p))))
    (fun v => Classical.choose_spec (surjective v))
  rw [cardinality_from_listing ⟨nodes⟩ nodes, cardinality_from_listing ⟨physicalNodes⟩ physicalNodes] at counts
  unfold graphInDegree
  rw [← selection_size_listing vertices (fun v => observe graph v (frame.physical r)),
    ← selection_size_listing frame.vertices (fun p => (frame.graphs.forward graph).val p r)]
  exact counts.symm

theorem flat_marked_canonical_WHOLE_return_FULL_indegree_terminal_getter
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code)
    (r : (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).Carrier)
    (different : (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).physical r ≠ h) :
    let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)
    graphInDegree vertices ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val (frame.physical r) =
      graphInDegree frame.vertices (frame.graphs.forward
        ((flatMarkedRecursiveRowAvoidance kg c vertices h allocation (fun _ => False)).terminal code)).val r := by
  let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)
  let graph := (flatMarkedRecursiveRowAvoidance kg c vertices h allocation (fun _ => False)).terminal code
  have returnTerminal := flat_marked_actual_terminal_core_physical_labels kg c vertices h allocation (fun _ => False) r
  have arcs : (fun a => ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val a (frame.physical r)) =
      (fun a => flatMarkedTerminalGraphObserver kg c vertices h allocation (fun _ => False) graph a (frame.physical r)) := by
    funext a
    apply propext
    constructor
    · intro edge
      have sourceTerminal := flat_marked_recursive_terminal_interior_incoming_source_terminal kg c vertices h allocation
        (frame.physical r) returnTerminal different code a edge
      exact (flat_marked_terminal_graph_getter_original_arcs kg c vertices h allocation (fun _ => False) code
        a (frame.physical r) sourceTerminal returnTerminal).mpr edge
    · intro edge
      have sourceTerminal := (flat_marked_terminal_graph_observer_support kg c vertices h allocation
        (fun _ => False) graph a (frame.physical r) edge).1
      exact (flat_marked_terminal_graph_getter_original_arcs kg c vertices h allocation (fun _ => False) code
        a (frame.physical r) sourceTerminal returnTerminal).mp edge
  have counts := congrArg (selectionSize vertices.elements) arcs
  exact counts.trans (flatMarkedTerminalFrameObservedDegree vertices
    (flatMarkedTerminalGraphObserver kg c vertices h allocation (fun _ => False)) frame graph r)

theorem flat_marked_canonical_WHOLE_return_FULL_q_FSP1_key
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    {Other : Type u} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).entry)
    (r : Other) (core : FlatMarkedReturnCoreCode Other r) (bits : FlatMarkedOnlyRBits core.1.val.val r)
    (code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code)
    (getter : (flatMarkedRecursiveRowAvoidance kg c vertices h allocation (fun _ => False)).terminal code =
      flatMarkedActualCompletedTerminalPayload kg c vertices h allocation (fun _ => False) interiors labels roots r core bits) :
    let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)
    graphInDegree vertices ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val
      (frame.physical (labels.forward (some r))) = (flatMarkedReturnCoreCodeKey interiors r core).1 := by
  let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)
  have different : frame.physical (labels.forward (some r)) ≠ h := by
    intro same
    have atEntry := frame.physical_injective (same.trans frame.physical_entry.symm)
    have atRoot := label_iso_injective labels (atEntry.trans roots.symm)
    cases atRoot
  have whole := flat_marked_canonical_WHOLE_return_FULL_indegree_terminal_getter kg c vertices h allocation
    code (labels.forward (some r)) different
  rw [getter] at whole
  exact whole.trans (flat_marked_actual_completed_terminal_payload_return_bits_FULL_q kg c vertices h allocation
    (fun _ => False) interiors labels roots r core bits).2.2


end ReducibleFlow.Formal


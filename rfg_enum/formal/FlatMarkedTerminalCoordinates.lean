module
public import FlatMarkedCompletedTerminalJointCount

@[expose] public section

/-! ALL forbidden-row choices use one actual physical terminal frame.
The transport preserves payload arcs and the actual code getter. -/
namespace ReducibleFlow.Formal
universe u

structure FlatMarkedTerminalPhysicalFrame (V : Type u) where
  Carrier : Type u
  vertices : FiniteListing Carrier
  entry : Carrier
  physical : Carrier → V

def flatMarkedTerminalPhysicalFrameOf {V T : Type u} {h : V}
    {observe : T → V → V → Prop} (frame : FlatMarkedTerminalCoreFrame h T observe) :
    FlatMarkedTerminalPhysicalFrame V :=
  ⟨frame.Carrier, frame.vertices, frame.entry, frame.physical⟩

public def flatMarkedTerminalPhysicalFrameLift {V : Type u} {S : V → Prop}
    (frame : FlatMarkedTerminalPhysicalFrame {v // S v}) : FlatMarkedTerminalPhysicalFrame V :=
  ⟨frame.Carrier, frame.vertices, frame.entry, fun p => (frame.physical p).val⟩

theorem flat_marked_actual_terminal_physical_frame_forbidden_independent
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (first second : V → Prop) :
    flatMarkedTerminalPhysicalFrameOf (flatMarkedActualTerminalCoreFrame kg c vertices h allocation first) =
      flatMarkedTerminalPhysicalFrameOf (flatMarkedActualTerminalCoreFrame kg c vertices h allocation second) := by
  induction kg generalizing V with
  | nil =>
    rw [flatMarkedActualTerminalCoreFrame.eq_def [] c vertices h allocation first,
      flatMarkedActualTerminalCoreFrame.eq_def [] c vertices h allocation second]
    rfl
  | cons pair rest ih =>
    rcases pair with ⟨k, g⟩
    let remaining := flatMarkedRootLabelGroups rest c
    let cores := subtypeListing vertices
      (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3))
    let entry := flatMarkedFrameEntry allocation
    let tailAllocation := flatMarkedIndependentFrameTailAllocation vertices h k g remaining allocation
    have child := ih cores entry tailAllocation (fun p => first p.val) (fun p => second p.val)
    rw [flatMarkedActualTerminalCoreFrame.eq_def ((k, g) :: rest) c vertices h allocation first,
      flatMarkedActualTerminalCoreFrame.eq_def ((k, g) :: rest) c vertices h allocation second]
    change flatMarkedTerminalPhysicalFrameLift
      (flatMarkedTerminalPhysicalFrameOf (flatMarkedActualTerminalCoreFrame rest c cores entry tailAllocation (fun p => first p.val))) =
      flatMarkedTerminalPhysicalFrameLift
      (flatMarkedTerminalPhysicalFrameOf (flatMarkedActualTerminalCoreFrame rest c cores entry tailAllocation (fun p => second p.val)))
    exact congrArg flatMarkedTerminalPhysicalFrameLift child

public def flatMarkedPhysicalFrameGraphCast {V : Type u}
    {first second : FlatMarkedTerminalPhysicalFrame V} (same : first = second) :
    LabelIso (FlatStrongGraph first.Carrier first.entry) (FlatStrongGraph second.Carrier second.entry) where
  forward := Eq.mp (congrArg (fun frame => FlatStrongGraph frame.Carrier frame.entry) same)
  backward := Eq.mpr (congrArg (fun frame => FlatStrongGraph frame.Carrier frame.entry) same)
  left_inverse := by cases same; exact fun _ => rfl
  right_inverse := by cases same; exact fun _ => rfl

public theorem flatMarkedPhysicalFrameGraphCastArcs {V : Type u}
    {first second : FlatMarkedTerminalPhysicalFrame V} (same : first = second)
    (graph : FlatStrongGraph first.Carrier first.entry) (a b : V) :
    (∃ p q, first.physical p = a ∧ first.physical q = b ∧ graph.val p q) ↔
      ∃ p q, second.physical p = a ∧ second.physical q = b ∧
        ((flatMarkedPhysicalFrameGraphCast same).forward graph).val p q := by
  cases same
  exact Iff.rfl

noncomputable def flatMarkedTerminalCoordinateLabels
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (first second : V → Prop) :
    LabelIso (flatMarkedRecursiveRowAvoidance kg c vertices h allocation first).Terminal
      (flatMarkedRecursiveRowAvoidance kg c vertices h allocation second).Terminal := by
  let one := flatMarkedActualTerminalCoreFrame kg c vertices h allocation first
  let two := flatMarkedActualTerminalCoreFrame kg c vertices h allocation second
  let cast : LabelIso (FlatStrongGraph one.Carrier one.entry) (FlatStrongGraph two.Carrier two.entry) := flatMarkedPhysicalFrameGraphCast
    (flat_marked_actual_terminal_physical_frame_forbidden_independent kg c vertices h allocation first second)
  exact ⟨fun graph => two.graphs.backward (cast.forward (one.graphs.forward graph)),
    fun graph => one.graphs.backward (cast.backward (two.graphs.forward graph)),
    fun graph => by rw [two.graphs.right_inverse, cast.left_inverse, one.graphs.left_inverse],
    fun graph => by rw [one.graphs.right_inverse, cast.right_inverse, two.graphs.left_inverse]⟩

theorem flat_marked_terminal_coordinate_labels_ALL_payload_arcs
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (first second : V → Prop)
    (graph : (flatMarkedRecursiveRowAvoidance kg c vertices h allocation first).Terminal) (a b : V) :
    flatMarkedTerminalGraphObserver kg c vertices h allocation first graph a b ↔
      flatMarkedTerminalGraphObserver kg c vertices h allocation second
        ((flatMarkedTerminalCoordinateLabels kg c vertices h allocation first second).forward graph) a b := by
  let one := flatMarkedActualTerminalCoreFrame kg c vertices h allocation first
  let two := flatMarkedActualTerminalCoreFrame kg c vertices h allocation second
  let same := flat_marked_actual_terminal_physical_frame_forbidden_independent kg c vertices h allocation first second
  let cast : LabelIso (FlatStrongGraph one.Carrier one.entry) (FlatStrongGraph two.Carrier two.entry) := flatMarkedPhysicalFrameGraphCast same
  rw [one.arcs, two.arcs]
  change (∃ p q, one.physical p = a ∧ one.physical q = b ∧ (one.graphs.forward graph).val p q) ↔
    ∃ p q, two.physical p = a ∧ two.physical q = b ∧
      (two.graphs.forward (two.graphs.backward (cast.forward (one.graphs.forward graph)))).val p q
  rw [two.graphs.right_inverse]
  exact flatMarkedPhysicalFrameGraphCastArcs same (one.graphs.forward graph) a b

theorem flat_marked_actual_terminal_getters_forbidden_independent_arcs
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (first second : V → Prop) (code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code)
    (a b : V) :
    flatMarkedTerminalGraphObserver kg c vertices h allocation first
      ((flatMarkedRecursiveRowAvoidance kg c vertices h allocation first).terminal code) a b ↔
      flatMarkedTerminalGraphObserver kg c vertices h allocation second
        ((flatMarkedRecursiveRowAvoidance kg c vertices h allocation second).terminal code) a b := by
  constructor
  · intro edge
    obtain ⟨atA, atB⟩ := flat_marked_terminal_graph_observer_support kg c vertices h allocation first _ a b edge
    exact (flat_marked_terminal_graph_getter_original_arcs kg c vertices h allocation second code a b atA atB).mpr
      ((flat_marked_terminal_graph_getter_original_arcs kg c vertices h allocation first code a b atA atB).mp edge)
  · intro edge
    obtain ⟨atA, atB⟩ := flat_marked_terminal_graph_observer_support kg c vertices h allocation second _ a b edge
    exact (flat_marked_terminal_graph_getter_original_arcs kg c vertices h allocation first code a b atA atB).mpr
      ((flat_marked_terminal_graph_getter_original_arcs kg c vertices h allocation second code a b atA atB).mp edge)

theorem flat_marked_terminal_coordinate_labels_ACTUAL_getter
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (first second : V → Prop) (code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code) :
    (flatMarkedTerminalCoordinateLabels kg c vertices h allocation first second).forward
      ((flatMarkedRecursiveRowAvoidance kg c vertices h allocation first).terminal code) =
      (flatMarkedRecursiveRowAvoidance kg c vertices h allocation second).terminal code := by
  let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation second
  apply label_iso_injective frame.graphs
  apply Subtype.ext
  funext a b
  apply propext
  exact (flat_marked_actual_terminal_core_frame_arcs kg c vertices h allocation second _ a b).symm.trans
    ((flat_marked_terminal_coordinate_labels_ALL_payload_arcs kg c vertices h allocation first second _
      (frame.physical a) (frame.physical b)).symm.trans
      ((flat_marked_actual_terminal_getters_forbidden_independent_arcs kg c vertices h allocation first second code
        (frame.physical a) (frame.physical b)).trans
        (flat_marked_actual_terminal_core_frame_arcs kg c vertices h allocation second _ a b)))

theorem flat_marked_recursive_row_avoidance_ONE_coordinate_WHOLE_terminal_fiber
    (kg : List (Nat × Nat)) (c : Nat) (positive : 0 < c)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (forbidden : V → Prop)
    (terminalLabels : ∀ v, forbidden v → FlatMarkedTerminalFrameLabel kg allocation.tag v)
    (terminal : (flatMarkedRecursiveRowAvoidance kg c vertices h allocation (fun _ => False)).Terminal) :
    finiteCardinality ⟨subtypeListing (flatMarkedRecursiveCodeListing kg c vertices h allocation)
      (fun code => (flatMarkedRecursiveRowAvoidance kg c vertices h allocation (fun _ => False)).terminal code = terminal ∧
        (flatMarkedRecursiveRowAvoidance kg c vertices h allocation forbidden).avoids code)⟩ =
      flatMarkedRecursiveAvoidanceNative kg c (selectionSize vertices.elements forbidden) := by
  let labels := flatMarkedTerminalCoordinateLabels kg c vertices h allocation forbidden (fun _ => False)
  have same : (fun code => (flatMarkedRecursiveRowAvoidance kg c vertices h allocation (fun _ => False)).terminal code = terminal ∧
      (flatMarkedRecursiveRowAvoidance kg c vertices h allocation forbidden).avoids code) =
      (fun code => (flatMarkedRecursiveRowAvoidance kg c vertices h allocation forbidden).terminal code = labels.backward terminal ∧
        (flatMarkedRecursiveRowAvoidance kg c vertices h allocation forbidden).avoids code) := by
    funext code
    apply propext
    constructor
    · rintro ⟨getter, rows⟩
      refine ⟨?_, rows⟩
      apply label_iso_injective labels
      rw [labels.right_inverse, flat_marked_terminal_coordinate_labels_ACTUAL_getter]
      exact getter
    · rintro ⟨getter, rows⟩
      refine ⟨?_, rows⟩
      rw [← flat_marked_terminal_coordinate_labels_ACTUAL_getter kg c vertices h allocation forbidden (fun _ => False) code]
      change labels.forward ((flatMarkedRecursiveRowAvoidance kg c vertices h allocation forbidden).terminal code) = terminal
      rw [getter, labels.right_inverse]
  rw [same]
  exact flat_marked_recursive_row_avoidance_WHOLE_terminal_fiber kg c positive vertices h allocation
    forbidden terminalLabels (labels.backward terminal)

public theorem portPrivate_FlatMarkedTerminalCoordinates_flatMarkedTerminalLabelLift {V : Type u} (tag : V → Option Nat)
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

theorem flat_marked_actual_terminal_core_physical_labels
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (forbidden : V → Prop)
    (p : (flatMarkedActualTerminalCoreFrame kg c vertices h allocation forbidden).Carrier) :
    FlatMarkedTerminalFrameLabel kg allocation.tag
      ((flatMarkedActualTerminalCoreFrame kg c vertices h allocation forbidden).physical p) := by
  induction kg generalizing V with
  | nil =>
    let v := (flatMarkedActualTerminalCoreFrame [] c vertices h allocation forbidden).physical p
    cases hit : allocation.tag v with
    | none => exact Or.inl hit
    | some n =>
      have bound := flat_marked_root_allocation_tag_bound vertices h (flatMarkedRootLabelGroups [] c) allocation hit
      change n < 1 at bound
      have zero : n = 0 := by omega
      exact Or.inr (hit.trans (congrArg some zero))
  | cons pair rest ih =>
    rcases pair with ⟨k, g⟩
    let remaining := flatMarkedRootLabelGroups rest c
    let cores := subtypeListing vertices
      (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3))
    let entry := flatMarkedFrameEntry allocation
    let tailAllocation := flatMarkedIndependentFrameTailAllocation vertices h k g remaining allocation
    revert p
    rw [flatMarkedActualTerminalCoreFrame.eq_def ((k, g) :: rest) c vertices h allocation forbidden]
    intro p
    change FlatMarkedTerminalFrameLabel ((k, g) :: rest) allocation.tag
      ((flatMarkedActualTerminalCoreFrame rest c cores entry tailAllocation (fun p => forbidden p.val)).physical p).val
    exact portPrivate_FlatMarkedTerminalCoordinates_flatMarkedTerminalLabelLift allocation.tag rest
      ((flatMarkedActualTerminalCoreFrame rest c cores entry tailAllocation (fun p => forbidden p.val)).physical p)
      (ih cores entry tailAllocation (fun p => forbidden p.val) p)

theorem flat_marked_actual_terminal_core_population
    (kg : List (Nat × Nat)) (c : Nat) (positive : 0 < c)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (forbidden : V → Prop) :
    (flatMarkedActualTerminalCoreFrame kg c vertices h allocation forbidden).vertices.elements.length = c := by
  induction kg generalizing V with
  | nil =>
    rw [flatMarkedActualTerminalCoreFrame.eq_def [] c vertices h allocation forbidden]
    exact flat_marked_terminal_allocation_population vertices h c positive allocation
  | cons pair rest ih =>
    rcases pair with ⟨k, g⟩
    let remaining := flatMarkedRootLabelGroups rest c
    let cores := subtypeListing vertices
      (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3))
    let entry := flatMarkedFrameEntry allocation
    let tailAllocation := flatMarkedIndependentFrameTailAllocation vertices h k g remaining allocation
    rw [flatMarkedActualTerminalCoreFrame.eq_def ((k, g) :: rest) c vertices h allocation forbidden]
    exact ih cores entry tailAllocation (fun p => forbidden p.val)


end ReducibleFlow.Formal


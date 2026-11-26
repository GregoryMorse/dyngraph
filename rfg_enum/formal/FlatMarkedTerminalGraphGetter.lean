module
public import FlatMarkedRecursiveBadEventRows

@[expose] public section

/-! The retained terminal graph is read on ORIGINAL physical labels.
Outside labels have no arcs in this observer; no Strong claim is made on
the artificially enlarged observer carrier. -/
namespace ReducibleFlow.Formal
universe u

noncomputable def flatMarkedTerminalGraphObserver (kg : List (Nat × Nat)) (c : Nat)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (forbidden : V → Prop) :
    (flatMarkedRecursiveRowAvoidance kg c vertices h allocation forbidden).Terminal → V → V → Prop := by
  cases kg with
  | nil =>
    intro graph a b
    rw [flatMarkedRecursiveRowAvoidance.eq_def [] c vertices h allocation forbidden] at graph
    dsimp only at graph
    exact graph.val a b
  | cons pair rest =>
    rcases pair with ⟨k, g⟩
    let remaining := flatMarkedRootLabelGroups rest c
    let cores := subtypeListing vertices
      (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3))
    let entry := flatMarkedFrameEntry allocation
    let tailAllocation := flatMarkedIndependentFrameTailAllocation vertices h k g remaining allocation
    let child := flatMarkedTerminalGraphObserver rest c cores entry tailAllocation (fun p => forbidden p.val)
    intro graph a b
    rw [flatMarkedRecursiveRowAvoidance.eq_def ((k, g) :: rest) c vertices h allocation forbidden] at graph
    dsimp only at graph
    exact ∃ p q : FlatMarkedAllocationCore allocation.tag,
      p.val = a ∧ q.val = b ∧ child graph p q
termination_by kg.length

public theorem portPrivate_FlatMarkedTerminalGraphGetter_flatMarkedInterpreterAssemblyTransport {V : Type u} {h : V}
    {first second : FlatMarkedFrameInterpreter V h} (same : first = second) (code : first.Code) :
    first.assemble code = second.assemble (Eq.mp (congrArg FlatMarkedFrameInterpreter.Code same) code) := by
  cases same
  rfl

public theorem portPrivate_FlatMarkedTerminalGraphGetter_flatMarkedTerminalGetterTransport {Code : Type u}
    {first second : FlatMarkedRowAvoidanceFrame Code} (same : first = second) (code : Code) :
    Eq.mp (congrArg FlatMarkedRowAvoidanceFrame.Terminal same) (first.terminal code) = second.terminal code := by
  cases same
  rfl

theorem flat_marked_terminal_graph_getter_original_arcs (kg : List (Nat × Nat)) (c : Nat)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (forbidden : V → Prop) (code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code)
    (a b : V) (atA : FlatMarkedTerminalFrameLabel kg allocation.tag a)
    (atB : FlatMarkedTerminalFrameLabel kg allocation.tag b) :
    flatMarkedTerminalGraphObserver kg c vertices h allocation forbidden
      ((flatMarkedRecursiveRowAvoidance kg c vertices h allocation forbidden).terminal code) a b ↔
      ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val a b := by
  induction kg generalizing V with
  | nil =>
    have codes : (flatMarkedRecursiveFrameInterpreter [] c vertices h allocation).Code = FlatStrongGraph V h := by
      rw [flatMarkedRecursiveFrameInterpreter.eq_def]
    have assembled := portPrivate_FlatMarkedTerminalGraphGetter_flatMarkedInterpreterAssemblyTransport
      (flatMarkedRecursiveFrameInterpreter.eq_def [] c vertices h allocation) code
    change (flatMarkedRecursiveFrameInterpreter [] c vertices h allocation).assemble code = Eq.mp codes code at assembled
    have terminalTypes : (flatMarkedRecursiveRowAvoidance [] c vertices h allocation forbidden).Terminal =
        FlatStrongGraph V h := by
      rw [flatMarkedRecursiveRowAvoidance.eq_def]
    have getter := portPrivate_FlatMarkedTerminalGraphGetter_flatMarkedTerminalGetterTransport
      (flatMarkedRecursiveRowAvoidance.eq_def [] c vertices h allocation forbidden) code
    change Eq.mp terminalTypes ((flatMarkedRecursiveRowAvoidance [] c vertices h allocation forbidden).terminal code) =
      Eq.mp codes code at getter
    rw [flatMarkedTerminalGraphObserver.eq_def]
    dsimp only
    change (Eq.mp terminalTypes ((flatMarkedRecursiveRowAvoidance [] c vertices h allocation forbidden).terminal code)).val a b ↔ _
    rw [getter]
    rw [assembled]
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
    have coreMember : ∀ v, FlatMarkedTerminalFrameLabel ((k, g) :: rest) allocation.tag v →
        allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3) := by
      intro v term
      rcases term with empty | last
      · exact Or.inl empty
      · exact Or.inr ⟨3 * rest.length, by
          simpa only [List.length_cons, Nat.mul_add, Nat.mul_one] using last⟩
    let pa : FlatMarkedAllocationCore allocation.tag := ⟨a, coreMember a atA⟩
    let pb : FlatMarkedAllocationCore allocation.tag := ⟨b, coreMember b atB⟩
    have childTerminal : ∀ p : FlatMarkedAllocationCore allocation.tag,
        FlatMarkedTerminalFrameLabel ((k, g) :: rest) allocation.tag p.val →
        FlatMarkedTerminalFrameLabel rest tailAllocation.tag p := by
      intro p term
      change (allocation.tag p.val).map (fun n => n - 3) = none ∨
        (allocation.tag p.val).map (fun n => n - 3) = some (3 * rest.length)
      rcases term with empty | last
      · rw [empty]; exact Or.inl rfl
      · rw [last]; right
        simp only [List.length_cons, Nat.mul_add, Nat.mul_one, Option.map_some]
        rfl
    let Code := (childCode : child.Code) ×
      FlatMarkedShellFactorCode (FlatMarkedAllocationCone allocation.tag)
        (FlatMarkedAllocationLimbo allocation.tag) (FlatMarkedCorePool (child.assemble childCode) child.mark) portal
    have codes : (flatMarkedRecursiveFrameInterpreter ((k, g) :: rest) c vertices h allocation).Code = Code := by
      rw [flatMarkedRecursiveFrameInterpreter.eq_def ((k, g) :: rest) c vertices h allocation]
      rfl
    let decoded : Code := Eq.mp codes code
    let shell := (flatMarkedFactorToFixedShell (child.assemble decoded.1) (child.valid decoded.1) decoded.2).val
    have assembled := portPrivate_FlatMarkedTerminalGraphGetter_flatMarkedInterpreterAssemblyTransport
      (flatMarkedRecursiveFrameInterpreter.eq_def ((k, g) :: rest) c vertices h allocation) code
    change (flatMarkedRecursiveFrameInterpreter ((k, g) :: rest) c vertices h allocation).assemble code =
      flatMarkedPhysicalFrameGraph vertices shell at assembled
    have terminalTypes : (flatMarkedRecursiveRowAvoidance ((k, g) :: rest) c vertices h allocation forbidden).Terminal =
        (flatMarkedRecursiveRowAvoidance rest c cores entry tailAllocation (fun p => forbidden p.val)).Terminal := by
      rw [flatMarkedRecursiveRowAvoidance.eq_def ((k, g) :: rest) c vertices h allocation forbidden]
      rfl
    have getter := portPrivate_FlatMarkedTerminalGraphGetter_flatMarkedTerminalGetterTransport
      (flatMarkedRecursiveRowAvoidance.eq_def ((k, g) :: rest) c vertices h allocation forbidden) code
    change Eq.mp terminalTypes ((flatMarkedRecursiveRowAvoidance ((k, g) :: rest) c vertices h allocation forbidden).terminal code) =
      (flatMarkedRecursiveRowAvoidance rest c cores entry tailAllocation (fun p => forbidden p.val)).terminal decoded.1 at getter
    rw [flatMarkedTerminalGraphObserver.eq_def]
    dsimp only
    change (∃ p q : FlatMarkedAllocationCore allocation.tag, p.val = a ∧ q.val = b ∧
      flatMarkedTerminalGraphObserver rest c cores entry tailAllocation (fun p => forbidden p.val)
        (Eq.mp terminalTypes ((flatMarkedRecursiveRowAvoidance ((k, g) :: rest) c vertices h allocation forbidden).terminal code)) p q) ↔ _
    rw [getter, assembled]
    constructor
    · rintro ⟨p, q, sameA, sameB, edge⟩
      have pA : p = pa := Subtype.ext sameA
      have qB : q = pb := Subtype.ext sameB
      subst p; subst q
      have old := (ih cores entry tailAllocation (fun p => forbidden p.val) decoded.1 pa pb
        (childTerminal pa atA) (childTerminal pb atB)).mp edge
      exact (flat_marked_physical_frame_all_cells shell (.inr (.inr pa)) (.inr (.inr pb))).mpr old
    · intro edge
      have old := (flat_marked_physical_frame_all_cells shell (.inr (.inr pa)) (.inr (.inr pb))).mp edge
      exact ⟨pa, pb, rfl, rfl, (ih cores entry tailAllocation (fun p => forbidden p.val) decoded.1 pa pb
        (childTerminal pa atA) (childTerminal pb atB)).mpr old⟩

public theorem portPrivate_FlatMarkedTerminalGraphGetter_flatMarkedTerminalLabelLift {V : Type u} (tag : V → Option Nat)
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

theorem flat_marked_terminal_graph_observer_support (kg : List (Nat × Nat)) (c : Nat)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (forbidden : V → Prop)
    (graph : (flatMarkedRecursiveRowAvoidance kg c vertices h allocation forbidden).Terminal)
    (a b : V) (edge : flatMarkedTerminalGraphObserver kg c vertices h allocation forbidden graph a b) :
    FlatMarkedTerminalFrameLabel kg allocation.tag a ∧ FlatMarkedTerminalFrameLabel kg allocation.tag b := by
  induction kg generalizing V with
  | nil =>
    have allTerminal : ∀ v : V, FlatMarkedTerminalFrameLabel [] allocation.tag v := by
      intro v
      cases hit : allocation.tag v with
      | none => exact Or.inl hit
      | some n =>
        have bounded := flat_marked_root_allocation_tag_bound vertices h (flatMarkedRootLabelGroups [] c) allocation hit
        simp only [flatMarkedRootLabelGroups, List.flatMap_nil, List.nil_append, List.length_cons, List.length_nil] at bounded
        have zero : n = 0 := by omega
        rw [zero] at hit
        exact Or.inr hit
    exact ⟨allTerminal a, allTerminal b⟩
  | cons pair rest ih =>
    rcases pair with ⟨k, g⟩
    let remaining := flatMarkedRootLabelGroups rest c
    let cores := subtypeListing vertices
      (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3))
    let entry := flatMarkedFrameEntry allocation
    let tailAllocation := flatMarkedIndependentFrameTailAllocation vertices h k g remaining allocation
    have terminalTypes : (flatMarkedRecursiveRowAvoidance ((k, g) :: rest) c vertices h allocation forbidden).Terminal =
        (flatMarkedRecursiveRowAvoidance rest c cores entry tailAllocation (fun p => forbidden p.val)).Terminal := by
      rw [flatMarkedRecursiveRowAvoidance.eq_def ((k, g) :: rest) c vertices h allocation forbidden]
      rfl
    let childGraph := Eq.mp terminalTypes graph
    rw [flatMarkedTerminalGraphObserver.eq_def] at edge
    dsimp only at edge
    change ∃ p q : FlatMarkedAllocationCore allocation.tag, p.val = a ∧ q.val = b ∧
      flatMarkedTerminalGraphObserver rest c cores entry tailAllocation (fun p => forbidden p.val) childGraph p q at edge
    obtain ⟨p, q, sameA, sameB, old⟩ := edge
    have supported := ih cores entry tailAllocation (fun p => forbidden p.val) childGraph p q old
    exact ⟨sameA ▸ portPrivate_FlatMarkedTerminalGraphGetter_flatMarkedTerminalLabelLift allocation.tag rest p supported.1,
      sameB ▸ portPrivate_FlatMarkedTerminalGraphGetter_flatMarkedTerminalLabelLift allocation.tag rest q supported.2⟩

theorem flat_marked_fixed_terminal_fiber_original_arcs (kg : List (Nat × Nat)) (c : Nat)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (forbidden : V → Prop) (code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code)
    (graph : (flatMarkedRecursiveRowAvoidance kg c vertices h allocation forbidden).Terminal)
    (retained : (flatMarkedRecursiveRowAvoidance kg c vertices h allocation forbidden).terminal code = graph)
    (a b : V) (atA : FlatMarkedTerminalFrameLabel kg allocation.tag a)
    (atB : FlatMarkedTerminalFrameLabel kg allocation.tag b) :
    flatMarkedTerminalGraphObserver kg c vertices h allocation forbidden graph a b ↔
      ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val a b := by
  rw [← retained]
  exact flat_marked_terminal_graph_getter_original_arcs kg c vertices h allocation forbidden code a b atA atB

end ReducibleFlow.Formal


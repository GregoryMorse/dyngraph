module
public import FlatMarkedPhysicalForbiddenPools
public import FlatMarkedRecursiveNativeProduct

@[expose] public section

/-! The actual recursive code's terminal graph and ALL-shell row restrictions.
Both portal bits and pool-to-limbo rows are retained in the predicate. -/
namespace ReducibleFlow.Formal
universe u

structure FlatMarkedRowAvoidanceFrame (Code : Type u) where
  Terminal : Type u
  terminal : Code → Terminal
  avoids : Code → Prop

noncomputable def flatMarkedRecursiveRowAvoidance (kg : List (Nat × Nat)) (c : Nat)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (forbidden : V → Prop) :
    FlatMarkedRowAvoidanceFrame (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code := by
  cases kg with
  | nil =>
    refine ⟨FlatStrongGraph V h, ?_, fun _ => True⟩
    intro code
    rw [flatMarkedRecursiveFrameInterpreter.eq_def [] c vertices h allocation] at code
    exact code
  | cons pair rest =>
    rcases pair with ⟨k, g⟩
    let remaining := flatMarkedRootLabelGroups rest c
    change FlatMarkedRootAllocation vertices h (1 :: k :: g :: remaining) at allocation
    let chosen := flat_marked_independent_allocation_singleton_portal vertices h (k :: g :: remaining) allocation
    let x : V := Classical.choose chosen
    have firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x := (Classical.choose_spec chosen).2.2
    let cores := subtypeListing vertices
      (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3))
    let entry := flatMarkedFrameEntry allocation
    let tailAllocation := flatMarkedIndependentFrameTailAllocation vertices h k g remaining allocation
    let child := flatMarkedRecursiveFrameInterpreter rest c cores entry tailAllocation
    let rows := flatMarkedRecursiveRowAvoidance rest c cores entry tailAllocation (fun p => forbidden p.val)
    let portal := flatMarkedFramePortal allocation firstPortal
    let Code := (childCode : child.Code) ×
      FlatMarkedShellFactorCode (FlatMarkedAllocationCone allocation.tag)
        (FlatMarkedAllocationLimbo allocation.tag) (FlatMarkedCorePool (child.assemble childCode) child.mark) portal
    refine ⟨rows.Terminal, ?_, ?_⟩
    · intro code
      rw [flatMarkedRecursiveFrameInterpreter.eq_def ((k, g) :: rest) c vertices h allocation] at code
      change Code at code
      exact rows.terminal code.1
    · intro code
      rw [flatMarkedRecursiveFrameInterpreter.eq_def ((k, g) :: rest) c vertices h allocation] at code
      change Code at code
      exact rows.avoids code.1 ∧ ∀ p, forbidden p.val.val →
        ¬ code.2.2.2.val p ∧ ∀ l, ¬ code.2.2.1.snd.snd.val p l
termination_by kg.length

noncomputable def flatMarkedRecursiveAvoidanceNative (kg : List (Nat × Nat)) (c excluded : Nat) : Nat :=
  match kg with
  | [] => 1
  | (k, g) :: rest => flatMarkedRecursiveAvoidanceNative rest c excluded *
      flatMarkedFixedCoreShellNative (1 + k) g (c + (rest.map Prod.snd).sum - excluded)

theorem flat_marked_terminal_forbidden_child_count {V : Type u}
    (vertices : FiniteListing V) (tag : V → Option Nat) (rest : List (Nat × Nat))
    (forbidden : V → Prop)
    (terminal : ∀ v, forbidden v → FlatMarkedTerminalFrameLabel ((0, 0) :: rest) tag v) :
    selectionSize (subtypeListing vertices
      (fun v => tag v = none ∨ ∃ n, tag v = some (n + 3))).elements
      (fun v => forbidden v.val) = selectionSize vertices.elements forbidden := by
  have core : ∀ v, forbidden v → tag v = none ∨ ∃ n, tag v = some (n + 3) := by
    intro v bad
    rcases terminal v bad with empty | last
    · exact Or.inl empty
    · exact Or.inr ⟨3 * rest.length, by
        simpa only [List.length_cons, Nat.mul_add, Nat.mul_one] using last⟩
  rw [← selection_size_listing, ← selection_size_listing]
  exact bijection_listing_length _ _ (fun v => ⟨v.val.val, v.property⟩)
    (fun v => ⟨⟨v.val, core v.val v.property⟩, v.property⟩)
    (fun _ => rfl) (fun _ => rfl)

public def flatMarkedCastSubsetLabels {A B : Type u} (same : A = B) (chosen : B → Prop) :
    LabelIso {a : A // chosen (Eq.mp same a)} {b : B // chosen b} := by
  cases same
  exact ⟨fun a => a, fun b => b, fun _ => rfl, fun _ => rfl⟩

theorem flat_marked_recursive_row_avoidance_WHOLE_terminal_fiber
    (kg : List (Nat × Nat)) (c : Nat) (positive : 0 < c)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (forbidden : V → Prop)
    (terminalLabels : ∀ v, forbidden v → FlatMarkedTerminalFrameLabel kg allocation.tag v)
    (terminal : (flatMarkedRecursiveRowAvoidance kg c vertices h allocation forbidden).Terminal) :
    finiteCardinality ⟨subtypeListing (flatMarkedRecursiveCodeListing kg c vertices h allocation)
      (fun code => (flatMarkedRecursiveRowAvoidance kg c vertices h allocation forbidden).terminal code = terminal ∧
        (flatMarkedRecursiveRowAvoidance kg c vertices h allocation forbidden).avoids code)⟩ =
      flatMarkedRecursiveAvoidanceNative kg c (selectionSize vertices.elements forbidden) := by
  induction kg generalizing V with
  | nil =>
    revert terminal
    rw [flatMarkedRecursiveRowAvoidance.eq_def [] c vertices h allocation forbidden]
    dsimp only
    intro terminal
    change FlatStrongGraph V h at terminal
    have codes : (flatMarkedRecursiveFrameInterpreter [] c vertices h allocation).Code = FlatStrongGraph V h := by
      rw [flatMarkedRecursiveFrameInterpreter.eq_def]
    let listing := subtypeListing (flatStrongGraphListing vertices h)
      (fun graph => graph = terminal ∧ True)
    let labels := flatMarkedCastSubsetLabels codes (fun graph => graph = terminal ∧ True)
    change finiteCardinality ⟨subtypeListing (flatMarkedRecursiveCodeListing [] c vertices h allocation)
      (fun code => Eq.mp codes code = terminal ∧ True)⟩ = 1
    rw [cardinality_bijection _ ⟨listing⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse,
      cardinality_from_listing ⟨listing⟩ listing,
      finite_listing_unique listing (⟨terminal, rfl, True.intro⟩ : {graph // graph = terminal ∧ True})
        (fun graph => Subtype.ext graph.property.1)]
    rfl
  | cons pair rest ih =>
    rcases pair with ⟨k, g⟩
    let remaining := flatMarkedRootLabelGroups rest c
    change FlatMarkedRootAllocation vertices h (1 :: k :: g :: remaining) at allocation
    let chosen := flat_marked_independent_allocation_singleton_portal vertices h (k :: g :: remaining) allocation
    let x : V := Classical.choose chosen
    have firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x := (Classical.choose_spec chosen).2.2
    let cones := subtypeListing vertices (fun v => allocation.tag v = some 0 ∨ allocation.tag v = some 1)
    let limbos := subtypeListing vertices (fun v => allocation.tag v = some 2)
    let cores := subtypeListing vertices
      (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3))
    let entry := flatMarkedFrameEntry allocation
    let tailAllocation := flatMarkedIndependentFrameTailAllocation vertices h k g remaining allocation
    let child := flatMarkedRecursiveFrameInterpreter rest c cores entry tailAllocation
    let childListing := flatMarkedRecursiveCodeListing rest c cores entry tailAllocation
    let childAvoid := flatMarkedRecursiveRowAvoidance rest c cores entry tailAllocation (fun p => forbidden p.val)
    let portal := flatMarkedFramePortal allocation firstPortal
    have childTerminal : ∀ p, forbidden p.val → FlatMarkedTerminalFrameLabel rest tailAllocation.tag p := by
      intro p bad
      change (allocation.tag p.val).map (fun n => n - 3) = none ∨
        (allocation.tag p.val).map (fun n => n - 3) = some (3 * rest.length)
      rcases terminalLabels p.val bad with empty | last
      · rw [empty]; exact Or.inl rfl
      · rw [last]; right
        simp only [List.length_cons, Nat.mul_add, Nat.mul_one, Option.map_some]
        rfl
    have excludedSame := flat_marked_terminal_forbidden_child_count vertices allocation.tag rest forbidden terminalLabels
    have coneSize := flat_marked_independent_frame_cone_population vertices h x k g remaining allocation firstPortal
    have limboSize := flat_marked_independent_frame_limbo_population vertices h k g remaining allocation
    change FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups ((k, g) :: rest) c) at allocation
    revert terminal
    rw [flatMarkedRecursiveRowAvoidance.eq_def ((k, g) :: rest) c vertices h allocation forbidden]
    dsimp only
    intro terminal
    change childAvoid.Terminal at terminal
    let Code := (childCode : child.Code) ×
      FlatMarkedShellFactorCode (FlatMarkedAllocationCone allocation.tag)
        (FlatMarkedAllocationLimbo allocation.tag) (FlatMarkedCorePool (child.assemble childCode) child.mark) portal
    have codes : (flatMarkedRecursiveFrameInterpreter ((k, g) :: rest) c vertices h allocation).Code = Code := by
      rw [flatMarkedRecursiveFrameInterpreter.eq_def ((k, g) :: rest) c vertices h allocation]
      rfl
    let chosen : Code → Prop := fun code => childAvoid.terminal code.1 = terminal ∧ childAvoid.avoids code.1 ∧
      ∀ p, forbidden p.val.val → ¬ code.2.2.2.val p ∧ ∀ l, ¬ code.2.2.1.snd.snd.val p l
    let labels := flatMarkedCastSubsetLabels codes chosen
    let full := sigmaListing childListing (fun code => flatMarkedShellFactorListing cones limbos
      (subtypeListing cores (fun p => p = entry ∨ ¬ Reach (deleteVertex (child.assemble code).val entry) child.mark p)) portal)
    have transport := cardinality_bijection
      ⟨subtypeListing (flatMarkedRecursiveCodeListing ((k, g) :: rest) c vertices h allocation)
        (fun code => chosen (Eq.mp codes code))⟩ ⟨subtypeListing full chosen⟩
      labels.forward labels.backward labels.left_inverse labels.right_inverse
    change finiteCardinality ⟨subtypeListing (flatMarkedRecursiveCodeListing ((k, g) :: rest) c vertices h allocation)
      (fun code => chosen (Eq.mp codes code))⟩ = _
    rw [transport]
    let children := subtypeListing childListing
      (fun code => childAvoid.terminal code = terminal ∧ childAvoid.avoids code)
    let factors := fun code : {code : child.Code // childAvoid.terminal code = terminal ∧ childAvoid.avoids code} =>
      flatMarkedForbiddenPoolFactorListing cones limbos
        (subtypeListing cores (fun p => p = entry ∨ ¬ Reach (deleteVertex (child.assemble code.val).val entry) child.mark p))
        portal (fun p => forbidden p.val.val)
    have split := cardinality_bijection
      ⟨subtypeListing (sigmaListing childListing (fun code => flatMarkedShellFactorListing cones limbos
        (subtypeListing cores (fun p => p = entry ∨ ¬ Reach (deleteVertex (child.assemble code).val entry) child.mark p)) portal))
        (fun code => childAvoid.terminal code.1 = terminal ∧ childAvoid.avoids code.1 ∧
          ∀ p, forbidden p.val.val → ¬ code.2.2.2.val p ∧ ∀ l, ¬ code.2.2.1.snd.snd.val p l)⟩
      ⟨sigmaListing children factors⟩
      (fun code => ⟨⟨code.val.1, code.property.1, code.property.2.1⟩, ⟨code.val.2, code.property.2.2⟩⟩)
      (fun code => ⟨⟨code.1.val, code.2.val⟩, code.1.property.1, code.1.property.2, code.2.property⟩)
      (fun _ => rfl) (fun _ => rfl)
    rw [split, cardinality_sigma children (fun code => ⟨factors code⟩)]
    have rowCount : ∀ code, finiteCardinality ⟨factors code⟩ =
        flatMarkedFixedCoreShellNative (1 + k) g
          (c + (rest.map Prod.snd).sum - selectionSize vertices.elements forbidden) := by
      intro code
      have counts := flat_marked_recursive_physical_forbidden_pool_counts rest c positive cores entry
        tailAllocation code.val (fun p => forbidden p.val) childTerminal
      let pool := subtypeListing cores (fun p => p = entry ∨
        ¬ Reach (deleteVertex (child.assemble code.val).val entry) child.mark p)
      rw [flat_marked_forbidden_pool_WHOLE_factor_count cones limbos pool portal
        (fun p => forbidden p.val.val),
        flat_marked_physical_shell_factor_native_count cones limbos
          (subtypeListing pool (fun p => ¬ forbidden p.val.val)) portal, coneSize, limboSize]
      rw [counts.2, excludedSame]
    have constant : children.elements.map (fun code => finiteCardinality ⟨factors code⟩) =
        children.elements.map (fun _ => flatMarkedFixedCoreShellNative (1 + k) g
          (c + (rest.map Prod.snd).sum - selectionSize vertices.elements forbidden)) :=
      List.map_congr_left (fun code _ => rowCount code)
    rw [constant, sum_map_constant, ← cardinality_from_listing ⟨children⟩ children,
      ih cores entry tailAllocation (fun p => forbidden p.val) childTerminal terminal, excludedSame]
    rfl

theorem flat_marked_recursive_return_selected_WHOLE_terminal_fiber
    (kg : List (Nat × Nat)) (c : Nat) (positive : 0 < c)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (E : V → V → Prop) (r : V) (sink : Sink E r) (selected : FlatMarkedOnlyRBits E r)
    (returnTerminal : FlatMarkedTerminalFrameLabel kg allocation.tag r)
    (selectedTerminal : ∀ a, selected a → FlatMarkedTerminalFrameLabel kg allocation.tag a.val)
    (terminal : (flatMarkedRecursiveRowAvoidance kg c vertices h allocation
      (FlatMarkedReturnSelectedForbidden E r selected)).Terminal) :
    finiteCardinality ⟨subtypeListing (flatMarkedRecursiveCodeListing kg c vertices h allocation)
      (fun code => (flatMarkedRecursiveRowAvoidance kg c vertices h allocation
          (FlatMarkedReturnSelectedForbidden E r selected)).terminal code = terminal ∧
        (flatMarkedRecursiveRowAvoidance kg c vertices h allocation
          (FlatMarkedReturnSelectedForbidden E r selected)).avoids code)⟩ =
      flatMarkedRecursiveAvoidanceNative kg c
        (1 + selectionSize (subtypeListing vertices (OnlyOutputNeighbor E r)).elements selected) := by
  have terminalLabels : ∀ v, FlatMarkedReturnSelectedForbidden E r selected v →
      FlatMarkedTerminalFrameLabel kg allocation.tag v := by
    rintro v (same | ⟨a, same, picked⟩)
    · exact same.symm ▸ returnTerminal
    · exact same ▸ selectedTerminal a picked
  rw [flat_marked_recursive_row_avoidance_WHOLE_terminal_fiber kg c positive vertices h allocation
    (FlatMarkedReturnSelectedForbidden E r selected) terminalLabels terminal,
    flat_marked_return_selected_forbidden_size vertices E r sink selected]

end ReducibleFlow.Formal


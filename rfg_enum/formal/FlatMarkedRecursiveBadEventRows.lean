module
public import FlatMarkedRecursiveReturnClause

@[expose] public section

/-! Every ACTUAL recursive bad event splits into its retained terminal
onlyR/no-entry event AND the already counted ALL-shell singleton row avoidance. -/
namespace ReducibleFlow.Formal
universe u

noncomputable def flatMarkedRecursiveTerminalBadEvent (kg : List (Nat × Nat)) (c : Nat)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (r : V) (terminal : FlatMarkedTerminalFrameLabel kg allocation.tag r) :
    (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code → V → Prop := by
  cases kg with
  | nil =>
    exact fun code a =>
      OnlyOutputNeighbor (deleteVertex ((flatMarkedRecursiveFrameInterpreter [] c vertices h allocation).assemble code).val h) r a ∧
      ¬ ((flatMarkedRecursiveFrameInterpreter [] c vertices h allocation).assemble code).val a h
  | cons pair rest =>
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
      · exact Or.inr ⟨3 * rest.length, by
          simpa only [List.length_cons, Nat.mul_add, Nat.mul_one] using last⟩
    let ret : FlatMarkedAllocationCore allocation.tag := ⟨r, inCore⟩
    have childTerminal : FlatMarkedTerminalFrameLabel rest tailAllocation.tag ret := by
      change (allocation.tag r).map (fun n => n - 3) = none ∨
        (allocation.tag r).map (fun n => n - 3) = some (3 * rest.length)
      rcases terminal with empty | last
      · rw [empty]; exact Or.inl rfl
      · rw [last]; right
        simp only [List.length_cons, Nat.mul_add, Nat.mul_one, Option.map_some]
        rfl
    let obstructed := flatMarkedRecursiveTerminalBadEvent rest c cores entry tailAllocation ret childTerminal
    let Code := (childCode : child.Code) ×
      FlatMarkedShellFactorCode (FlatMarkedAllocationCone allocation.tag)
        (FlatMarkedAllocationLimbo allocation.tag) (FlatMarkedCorePool (child.assemble childCode) child.mark) portal
    intro code a
    rw [flatMarkedRecursiveFrameInterpreter.eq_def ((k, g) :: rest) c vertices h allocation] at code
    change Code at code
    exact ∃ p : FlatMarkedAllocationCore allocation.tag, p.val = a ∧ obstructed code.1 p

termination_by kg.length

theorem flat_marked_recursive_bad_event_ALL_singleton_rows_BOTH_iff
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (r : V) (terminal : FlatMarkedTerminalFrameLabel kg allocation.tag r)
    (code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code) (a : V) :
    flatMarkedRecursiveUnsavedOnlyR kg c vertices h allocation r terminal code a ↔
      flatMarkedRecursiveTerminalBadEvent kg c vertices h allocation r terminal code a ∧
      (flatMarkedRecursiveRowAvoidance kg c vertices h allocation (fun v => v = a)).avoids code := by
  induction kg generalizing V with
  | nil =>
    rw [flatMarkedRecursiveUnsavedOnlyR.eq_def, flatMarkedRecursiveTerminalBadEvent.eq_def,
      flatMarkedRecursiveRowAvoidance.eq_def]
    simp only [and_true]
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
      · exact Or.inr ⟨3 * rest.length, by
          simpa only [List.length_cons, Nat.mul_add, Nat.mul_one] using last⟩
    let ret : FlatMarkedAllocationCore allocation.tag := ⟨r, inCore⟩
    have childTerminal : FlatMarkedTerminalFrameLabel rest tailAllocation.tag ret := by
      change (allocation.tag r).map (fun n => n - 3) = none ∨
        (allocation.tag r).map (fun n => n - 3) = some (3 * rest.length)
      rcases terminal with empty | last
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
    rw [flatMarkedRecursiveUnsavedOnlyR.eq_def, flatMarkedRecursiveTerminalBadEvent.eq_def,
      flatMarkedRecursiveRowAvoidance.eq_def]
    dsimp only
    change (∃ p : FlatMarkedAllocationCore allocation.tag, p.val = a ∧
      flatMarkedRecursiveUnsavedOnlyR rest c cores entry tailAllocation ret childTerminal decoded.1 p ∧
      ¬ shell.portalHits p ∧ ∀ l, ¬ shell.limbo.snd.snd.val p l) ↔
      (∃ p : FlatMarkedAllocationCore allocation.tag, p.val = a ∧
        flatMarkedRecursiveTerminalBadEvent rest c cores entry tailAllocation ret childTerminal decoded.1 p) ∧
      (flatMarkedRecursiveRowAvoidance rest c cores entry tailAllocation (fun p => p.val = a)).avoids decoded.1 ∧
        ∀ p, p.val.val = a → ¬ decoded.2.2.2.val p ∧ ∀ l, ¬ decoded.2.2.1.snd.snd.val p l
    constructor
    · rintro ⟨p, same, bad, noPortal, noLimbo⟩
      have split := (ih cores entry tailAllocation ret childTerminal decoded.1 p).mp bad
      have predicates : (fun q : FlatMarkedAllocationCore allocation.tag => q.val = a) = (fun q => q = p) := by
        funext q
        exact propext ⟨fun hit => Subtype.ext (hit.trans same.symm),
          fun hit => (congrArg Subtype.val hit).trans same⟩
      refine ⟨⟨p, same, split.1⟩, ?_, ?_⟩
      · rw [predicates]
        exact split.2
      · intro row hit
        have equal : row.val = p := Subtype.ext (hit.trans same.symm)
        refine ⟨fun picked => noPortal ⟨row, equal, picked⟩,
          fun l picked => noLimbo l ⟨row, equal, picked⟩⟩
    · rintro ⟨⟨p, same, terminalBad⟩, childRows, rows⟩
      have predicates : (fun q : FlatMarkedAllocationCore allocation.tag => q.val = a) = (fun q => q = p) := by
        funext q
        exact propext ⟨fun hit => Subtype.ext (hit.trans same.symm),
          fun hit => (congrArg Subtype.val hit).trans same⟩
      rw [predicates] at childRows
      have bad := (ih cores entry tailAllocation ret childTerminal decoded.1 p).mpr ⟨terminalBad, childRows⟩
      refine ⟨p, same, bad, ?_, ?_⟩
      · rintro ⟨row, equal, picked⟩
        exact (rows row ((congrArg Subtype.val equal).trans same)).1 picked
      · rintro l ⟨row, equal, picked⟩
        exact (rows row ((congrArg Subtype.val equal).trans same)).2 l picked

theorem flat_marked_recursive_ALL_rows_pointwise_iff (kg : List (Nat × Nat)) (c : Nat)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (forbidden : V → Prop) (code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code) :
    (flatMarkedRecursiveRowAvoidance kg c vertices h allocation forbidden).avoids code ↔
      ∀ a, forbidden a → (flatMarkedRecursiveRowAvoidance kg c vertices h allocation (fun v => v = a)).avoids code := by
  induction kg generalizing V with
  | nil =>
    simp only [flatMarkedRecursiveRowAvoidance.eq_def [] c vertices h allocation]
    exact ⟨fun _ _ _ => True.intro, fun _ => True.intro⟩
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
    let Code := (childCode : child.Code) ×
      FlatMarkedShellFactorCode (FlatMarkedAllocationCone allocation.tag)
        (FlatMarkedAllocationLimbo allocation.tag) (FlatMarkedCorePool (child.assemble childCode) child.mark) portal
    have codes : (flatMarkedRecursiveFrameInterpreter ((k, g) :: rest) c vertices h allocation).Code = Code := by
      rw [flatMarkedRecursiveFrameInterpreter.eq_def ((k, g) :: rest) c vertices h allocation]
      rfl
    let decoded : Code := Eq.mp codes code
    simp only [flatMarkedRecursiveRowAvoidance.eq_def ((k, g) :: rest) c vertices h allocation]
    change ((flatMarkedRecursiveRowAvoidance rest c cores entry tailAllocation (fun p => forbidden p.val)).avoids decoded.1 ∧
      ∀ p, forbidden p.val.val → ¬ decoded.2.2.2.val p ∧ ∀ l, ¬ decoded.2.2.1.snd.snd.val p l) ↔
      (∀ a, forbidden a →
        (flatMarkedRecursiveRowAvoidance rest c cores entry tailAllocation (fun p => p.val = a)).avoids decoded.1 ∧
        ∀ p, p.val.val = a → ¬ decoded.2.2.2.val p ∧ ∀ l, ¬ decoded.2.2.1.snd.snd.val p l)
    constructor
    · rintro ⟨childRows, rows⟩ a bad
      refine ⟨?_, ?_⟩
      · apply (ih cores entry tailAllocation (fun p => p.val = a) decoded.1).mpr
        intro p same
        exact (ih cores entry tailAllocation (fun p => forbidden p.val) decoded.1).mp childRows p (same.symm ▸ bad)
      · intro p same
        exact rows p (same.symm ▸ bad)
    · intro allRows
      refine ⟨?_, ?_⟩
      · apply (ih cores entry tailAllocation (fun p => forbidden p.val) decoded.1).mpr
        intro p bad
        have childRows := (allRows p.val bad).1
        have predicates : (fun q : FlatMarkedAllocationCore allocation.tag => q.val = p.val) = (fun q => q = p) := by
          funext q
          exact propext ⟨fun same => Subtype.ext same, fun same => congrArg Subtype.val same⟩
        rw [predicates] at childRows
        exact childRows
      · intro p bad
        exact (allRows p.val.val bad).2 p rfl

theorem flat_marked_recursive_selected_bad_events_ALL_rows_BOTH_iff
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (r : V) (terminal : FlatMarkedTerminalFrameLabel kg allocation.tag r)
    (selected : V → Prop) (code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code) :
    (∀ a, selected a → flatMarkedRecursiveUnsavedOnlyR kg c vertices h allocation r terminal code a) ↔
      (∀ a, selected a → flatMarkedRecursiveTerminalBadEvent kg c vertices h allocation r terminal code a) ∧
      (flatMarkedRecursiveRowAvoidance kg c vertices h allocation selected).avoids code := by
  rw [flat_marked_recursive_ALL_rows_pointwise_iff kg c vertices h allocation selected code]
  constructor
  · intro bad
    exact ⟨fun a hit => (flat_marked_recursive_bad_event_ALL_singleton_rows_BOTH_iff kg c vertices h allocation
      r terminal code a).mp (bad a hit) |>.1,
      fun a hit => (flat_marked_recursive_bad_event_ALL_singleton_rows_BOTH_iff kg c vertices h allocation
        r terminal code a).mp (bad a hit) |>.2⟩
  · rintro ⟨terminalEvents, rows⟩ a hit
    exact (flat_marked_recursive_bad_event_ALL_singleton_rows_BOTH_iff kg c vertices h allocation
      r terminal code a).mpr ⟨terminalEvents a hit, rows a hit⟩

theorem flat_marked_recursive_ALL_rows_union_iff (kg : List (Nat × Nat)) (c : Nat)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (first second : V → Prop) (code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code) :
    (flatMarkedRecursiveRowAvoidance kg c vertices h allocation (fun v => first v ∨ second v)).avoids code ↔
      (flatMarkedRecursiveRowAvoidance kg c vertices h allocation first).avoids code ∧
      (flatMarkedRecursiveRowAvoidance kg c vertices h allocation second).avoids code := by
  rw [flat_marked_recursive_ALL_rows_pointwise_iff kg c vertices h allocation (fun v => first v ∨ second v) code,
    flat_marked_recursive_ALL_rows_pointwise_iff kg c vertices h allocation first code,
    flat_marked_recursive_ALL_rows_pointwise_iff kg c vertices h allocation second code]
  exact ⟨fun all => ⟨fun a hit => all a (Or.inl hit), fun a hit => all a (Or.inr hit)⟩,
    fun ⟨one, two⟩ a hit => hit.elim (one a) (two a)⟩

theorem flat_marked_recursive_return_and_selected_bad_events_BOTH_iff
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (r : V) (terminal : FlatMarkedTerminalFrameLabel kg allocation.tag r)
    (selected : V → Prop) (code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code) :
    ((flatMarkedRecursiveRowAvoidance kg c vertices h allocation (fun v => v = r)).avoids code ∧
      ∀ a, selected a → flatMarkedRecursiveUnsavedOnlyR kg c vertices h allocation r terminal code a) ↔
    ((∀ a, selected a → flatMarkedRecursiveTerminalBadEvent kg c vertices h allocation r terminal code a) ∧
      (flatMarkedRecursiveRowAvoidance kg c vertices h allocation (fun v => v = r ∨ selected v)).avoids code) := by
  rw [flat_marked_recursive_selected_bad_events_ALL_rows_BOTH_iff kg c vertices h allocation r terminal selected code,
    flat_marked_recursive_ALL_rows_union_iff kg c vertices h allocation (fun v => v = r) selected code]
  exact ⟨fun ⟨returnRows, events, selectedRows⟩ => ⟨events, returnRows, selectedRows⟩,
    fun ⟨events, returnRows, selectedRows⟩ => ⟨returnRows, events, selectedRows⟩⟩

end ReducibleFlow.Formal


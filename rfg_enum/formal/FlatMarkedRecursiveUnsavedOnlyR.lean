module
public import FlatMarkedPhysicalReturnSave

@[expose] public section

/-! Independent recursive unsaved-onlyR extraction from the ACTUAL code.
Every shell filters the child obstruction by BOTH escape-row populations. -/
namespace ReducibleFlow.Formal
universe u

noncomputable def flatMarkedRecursiveUnsavedOnlyR (kg : List (Nat × Nat)) (c : Nat)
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
    let obstructed := flatMarkedRecursiveUnsavedOnlyR rest c cores entry tailAllocation ret childTerminal
    let Code := (childCode : child.Code) ×
      FlatMarkedShellFactorCode (FlatMarkedAllocationCone allocation.tag)
        (FlatMarkedAllocationLimbo allocation.tag) (FlatMarkedCorePool (child.assemble childCode) child.mark) portal
    intro code a
    rw [flatMarkedRecursiveFrameInterpreter.eq_def ((k, g) :: rest) c vertices h allocation] at code
    change Code at code
    let shell := (flatMarkedFactorToFixedShell (child.assemble code.1) (child.valid code.1) code.2).val
    exact ∃ p : FlatMarkedAllocationCore allocation.tag, p.val = a ∧ obstructed code.1 p ∧
      ¬ shell.portalHits p ∧ ∀ l, ¬ shell.limbo.snd.snd.val p l
termination_by kg.length

public theorem portPrivate_FlatMarkedRecursiveUnsavedOnlyR_flatMarkedInterpreterAssemblyTransport {V : Type u} {h : V}
    {first second : FlatMarkedFrameInterpreter V h} (same : first = second) (code : first.Code) :
    first.assemble code = second.assemble (Eq.mp (congrArg FlatMarkedFrameInterpreter.Code same) code) := by
  cases same
  rfl

theorem flat_marked_recursive_unsaved_onlyR_WHOLE_graph_iff (kg : List (Nat × Nat)) (c : Nat)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (r : V) (terminal : FlatMarkedTerminalFrameLabel kg allocation.tag r) (different : r ≠ h)
    (code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code) (a : V) :
    flatMarkedRecursiveUnsavedOnlyR kg c vertices h allocation r terminal code a ↔
      OnlyOutputNeighbor (deleteVertex ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val h) r a ∧
      ¬ ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val a h := by
  induction kg generalizing V with
  | nil => rw [flatMarkedRecursiveUnsavedOnlyR.eq_def]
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
    have childDifferent : ret ≠ entry := fun same => different (congrArg Subtype.val same)
    have focusDifferent : child.mark ≠ ret :=
      flat_marked_recursive_mark_not_terminal_interior rest c cores entry tailAllocation ret childTerminal childDifferent
    let Code := (childCode : child.Code) ×
      FlatMarkedShellFactorCode (FlatMarkedAllocationCone allocation.tag)
        (FlatMarkedAllocationLimbo allocation.tag) (FlatMarkedCorePool (child.assemble childCode) child.mark) portal
    have codes : (flatMarkedRecursiveFrameInterpreter ((k, g) :: rest) c vertices h allocation).Code = Code := by
      rw [flatMarkedRecursiveFrameInterpreter.eq_def ((k, g) :: rest) c vertices h allocation]
      rfl
    let decoded : Code := Eq.mp codes code
    let shell := (flatMarkedFactorToFixedShell (child.assemble decoded.1) (child.valid decoded.1) decoded.2).val
    have assembled := portPrivate_FlatMarkedRecursiveUnsavedOnlyR_flatMarkedInterpreterAssemblyTransport
      (flatMarkedRecursiveFrameInterpreter.eq_def ((k, g) :: rest) c vertices h allocation) code
    change (flatMarkedRecursiveFrameInterpreter ((k, g) :: rest) c vertices h allocation).assemble code =
      flatMarkedPhysicalFrameGraph vertices shell at assembled
    rw [flatMarkedRecursiveUnsavedOnlyR.eq_def]
    dsimp only
    change (∃ p : FlatMarkedAllocationCore allocation.tag, p.val = a ∧
      flatMarkedRecursiveUnsavedOnlyR rest c cores entry tailAllocation ret childTerminal decoded.1 p ∧
      ¬ shell.portalHits p ∧ ∀ l, ¬ shell.limbo.snd.snd.val p l) ↔ _
    rw [assembled]
    change _ ↔ OnlyOutputNeighbor (deleteVertex (flatMarkedPhysicalFrameRelation shell) h) r a ∧
      ¬ flatMarkedPhysicalFrameRelation shell a h
    rw [flat_marked_physical_frame_old_onlyR_iff shell ret focusDifferent a]
    constructor
    · rintro ⟨p, same, bad, noPortal, noLimbo⟩
      have childBad := (ih cores entry tailAllocation ret childTerminal childDifferent decoded.1 p).mp bad
      refine ⟨⟨p, same, childBad.1, noPortal, noLimbo⟩, ?_⟩
      intro returned
      have atP : flatMarkedPhysicalFrameRelation shell p.val h := same.symm ▸ returned
      have old : (child.assemble decoded.1).val p entry :=
        (flat_marked_physical_frame_all_cells shell (.inr (.inr p)) (.inr (.inr entry))).mp atP
      exact childBad.2 old
    · rintro ⟨⟨p, same, only, noPortal, noLimbo⟩, notReturned⟩
      refine ⟨p, same, (ih cores entry tailAllocation ret childTerminal childDifferent decoded.1 p).mpr
        ⟨only, ?_⟩, noPortal, noLimbo⟩
      intro returned
      have physical := (flat_marked_physical_frame_all_cells shell (.inr (.inr p)) (.inr (.inr entry))).mpr returned
      exact notReturned (same ▸ physical)

theorem flat_marked_recursive_unsaved_onlyR_REMAINING_strong_iff (kg : List (Nat × Nat)) (c : Nat)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (r : V) (terminal : FlatMarkedTerminalFrameLabel kg allocation.tag r) (different : r ≠ h)
    (code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code)
    (onlyEntry : ∀ b, ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val r b → b = h) :
    Strong (inducedRelation ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val
      (fun v => v ≠ r)) ↔ ∀ a, ¬ flatMarkedRecursiveUnsavedOnlyR kg c vertices h allocation r terminal code a := by
  rw [flat_marked_arbitrary_physical_return_remaining_strong_iff vertices
    ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code) (Ne.symm different) onlyEntry]
  constructor
  · intro saved a bad
    have actual := (flat_marked_recursive_unsaved_onlyR_WHOLE_graph_iff kg c vertices h allocation
      r terminal different code a).mp bad
    exact actual.2 (saved a actual.1)
  · intro allSaved a only
    classical
    apply Classical.byContradiction
    intro absent
    exact allSaved a ((flat_marked_recursive_unsaved_onlyR_WHOLE_graph_iff kg c vertices h allocation
      r terminal different code a).mpr ⟨only, absent⟩)

end ReducibleFlow.Formal


module
public import FlatMarkedRecursiveUnsavedOnlyR
public import FlatMarkedRecursiveRowAvoidance

@[expose] public section

/-! Actual terminal return condition plus ALL-shell return-row restrictions
are equivalent to the WHOLE assembled return-shoots-only-entry clause. -/
namespace ReducibleFlow.Formal
universe u

noncomputable def flatMarkedRecursiveTerminalReturnOnlyEntry (kg : List (Nat × Nat)) (c : Nat)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (r : V) (terminal : FlatMarkedTerminalFrameLabel kg allocation.tag r) :
    (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code → Prop := by
  cases kg with
  | nil =>
    exact fun code => ∀ b,
      ((flatMarkedRecursiveFrameInterpreter [] c vertices h allocation).assemble code).val r b → b = h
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
    let obstructed := flatMarkedRecursiveTerminalReturnOnlyEntry rest c cores entry tailAllocation ret childTerminal
    let Code := (childCode : child.Code) ×
      FlatMarkedShellFactorCode (FlatMarkedAllocationCone allocation.tag)
        (FlatMarkedAllocationLimbo allocation.tag) (FlatMarkedCorePool (child.assemble childCode) child.mark) portal
    intro code
    rw [flatMarkedRecursiveFrameInterpreter.eq_def ((k, g) :: rest) c vertices h allocation] at code
    change Code at code
    exact obstructed code.1

termination_by kg.length

public theorem portPrivate_FlatMarkedRecursiveReturnClause_flatMarkedInterpreterAssemblyTransport {V : Type u} {h : V}
    {first second : FlatMarkedFrameInterpreter V h} (same : first = second) (code : first.Code) :
    first.assemble code = second.assemble (Eq.mp (congrArg FlatMarkedFrameInterpreter.Code same) code) := by
  cases same
  rfl

theorem flat_marked_recursive_return_clause_BOTH_iff (kg : List (Nat × Nat)) (c : Nat)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (r : V) (terminal : FlatMarkedTerminalFrameLabel kg allocation.tag r)
    (code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code) :
    (∀ b, ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val r b → b = h) ↔
      flatMarkedRecursiveTerminalReturnOnlyEntry kg c vertices h allocation r terminal code ∧
      (flatMarkedRecursiveRowAvoidance kg c vertices h allocation (fun v => v = r)).avoids code := by
  induction kg generalizing V with
  | nil =>
    rw [flatMarkedRecursiveTerminalReturnOnlyEntry.eq_def, flatMarkedRecursiveRowAvoidance.eq_def]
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
    have assembled := portPrivate_FlatMarkedRecursiveReturnClause_flatMarkedInterpreterAssemblyTransport
      (flatMarkedRecursiveFrameInterpreter.eq_def ((k, g) :: rest) c vertices h allocation) code
    change (flatMarkedRecursiveFrameInterpreter ((k, g) :: rest) c vertices h allocation).assemble code =
      flatMarkedPhysicalFrameGraph vertices shell at assembled
    rw [flatMarkedRecursiveTerminalReturnOnlyEntry.eq_def, flatMarkedRecursiveRowAvoidance.eq_def]
    dsimp only
    change _ ↔ flatMarkedRecursiveTerminalReturnOnlyEntry rest c cores entry tailAllocation ret childTerminal decoded.1 ∧
      (flatMarkedRecursiveRowAvoidance rest c cores entry tailAllocation (fun p => p.val = r)).avoids decoded.1 ∧
        ∀ p, p.val.val = r → ¬ decoded.2.2.2.val p ∧ ∀ l, ¬ decoded.2.2.1.snd.snd.val p l
    have predicates : (fun p : FlatMarkedAllocationCore allocation.tag => p.val = r) = (fun p => p = ret) := by
      funext p
      exact propext ⟨fun same => Subtype.ext same, fun same => congrArg Subtype.val same⟩
    rw [predicates, ← and_assoc, ← ih cores entry tailAllocation ret childTerminal decoded.1, assembled]
    change (∀ b, flatMarkedPhysicalFrameRelation shell r b → b = h) ↔
      (∀ b, (child.assemble decoded.1).val ret b → b = entry) ∧
        ∀ p, p.val.val = r → ¬ decoded.2.2.2.val p ∧ ∀ l, ¬ decoded.2.2.1.snd.snd.val p l
    constructor
    · intro whole
      have noPortal : ¬ shell.portalHits ret := by
        intro hit
        have edge := (flat_marked_physical_frame_all_cells shell (.inr (.inr ret)) (.inl portal)).mpr ⟨rfl, hit⟩
        have same := whole x edge
        exact (Classical.choose_spec chosen).1 same
      have noLimbo : ∀ l, ¬ shell.limbo.snd.snd.val ret l := by
        intro l hit
        have edge := (flat_marked_physical_frame_all_cells shell (.inr (.inr ret)) (.inr (.inl l))).mpr hit
        have same := whole l.val edge
        have empty := (allocation.entry h).mpr rfl
        have tagged := l.property
        rw [same, empty] at tagged
        cases tagged
      refine ⟨?_, ?_⟩
      · intro b edge
        have physical := (flat_marked_physical_frame_all_cells shell (.inr (.inr ret)) (.inr (.inr b))).mpr edge
        exact Subtype.ext (whole b.val physical)
      · intro p same
        have atReturn : p.val = ret := Subtype.ext same
        refine ⟨?_, ?_⟩
        · intro hit
          exact noPortal ⟨p, atReturn, hit⟩
        · intro l hit
          exact noLimbo l ⟨p, atReturn, hit⟩
    · rintro ⟨childReturn, rows⟩
      have noPortal : ¬ shell.portalHits ret := by
        rintro ⟨p, same, hit⟩
        exact (rows p (congrArg Subtype.val same)).1 hit
      have noLimbo : ∀ l, ¬ shell.limbo.snd.snd.val ret l := by
        rintro l ⟨p, same, hit⟩
        exact (rows p (congrArg Subtype.val same)).2 l hit
      let iso := flatMarkedPhysicalFrameGraphIso shell
      intro b edge
      have lifted : flatMarkedShellRelation shell (.inr (.inr ret)) (iso.backward b) :=
        (iso.edge_iff (.inr (.inr ret)) (iso.backward b)).mpr (by rw [iso.right_inverse]; exact edge)
      have same := flat_marked_shell_return_only_entry shell childReturn noPortal noLimbo _ lifted
      have physical := congrArg iso.forward same
      have root : iso.forward (.inr (.inr entry)) = h := rfl
      rw [iso.right_inverse, root] at physical
      exact physical

theorem flat_marked_recursive_remaining_Strong_from_terminal_return_rows_iff
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (r : V) (terminal : FlatMarkedTerminalFrameLabel kg allocation.tag r) (different : r ≠ h)
    (code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code)
    (terminalReturn : flatMarkedRecursiveTerminalReturnOnlyEntry kg c vertices h allocation r terminal code)
    (returnRows : (flatMarkedRecursiveRowAvoidance kg c vertices h allocation (fun v => v = r)).avoids code) :
    Strong (inducedRelation ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val
      (fun v => v ≠ r)) ↔ ∀ a, ¬ flatMarkedRecursiveUnsavedOnlyR kg c vertices h allocation r terminal code a := by
  exact flat_marked_recursive_unsaved_onlyR_REMAINING_strong_iff kg c vertices h allocation r terminal different code
    ((flat_marked_recursive_return_clause_BOTH_iff kg c vertices h allocation r terminal code).mpr
      ⟨terminalReturn, returnRows⟩)

end ReducibleFlow.Formal


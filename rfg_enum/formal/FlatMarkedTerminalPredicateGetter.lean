module
public import FlatMarkedTerminalGraphGetter

@[expose] public section

/-! Retained return/onlyR-no-entry predicates are exact observations of the
ACTUAL counted terminal getter, independently of every shell choice. -/
namespace ReducibleFlow.Formal
universe u

public theorem portPrivate_FlatMarkedTerminalPredicateGetter_flatMarkedInterpreterAssemblyTransport {V : Type u} {h : V}
    {first second : FlatMarkedFrameInterpreter V h} (same : first = second) (code : first.Code) :
    first.assemble code = second.assemble (Eq.mp (congrArg FlatMarkedFrameInterpreter.Code same) code) := by
  cases same
  rfl

public theorem portPrivate_FlatMarkedTerminalPredicateGetter_flatMarkedTerminalGetterTransport {Code : Type u}
    {first second : FlatMarkedRowAvoidanceFrame Code} (same : first = second) (code : Code) :
    Eq.mp (congrArg FlatMarkedRowAvoidanceFrame.Terminal same) (first.terminal code) = second.terminal code := by
  cases same
  rfl

public def flatMarkedExtendTerminal {V : Type u} {S : V → Prop}
    (E : {v // S v} → {v // S v} → Prop) (a b : V) : Prop :=
  ∃ p q, p.val = a ∧ q.val = b ∧ E p q

public theorem flatMarkedExtendTerminalArc {V : Type u} {S : V → Prop}
    (E : {v // S v} → {v // S v} → Prop) (a b : {v // S v}) :
    flatMarkedExtendTerminal E a.val b.val ↔ E a b := by
  constructor
  · rintro ⟨p, q, sameA, sameB, edge⟩
    have pa : p = a := Subtype.ext sameA
    have qb : q = b := Subtype.ext sameB
    exact pa ▸ qb ▸ edge
  · intro edge
    exact ⟨a, b, rfl, rfl, edge⟩

public theorem flatMarkedExtendTerminalReturn {V : Type u} {S : V → Prop}
    (E : {v // S v} → {v // S v} → Prop) (h r : {v // S v}) :
    (∀ b, flatMarkedExtendTerminal E r.val b → b = h.val) ↔
      (∀ b, E r b → b = h) := by
  constructor
  · intro whole b edge
    exact Subtype.ext (whole b.val ⟨r, b, rfl, rfl, edge⟩)
  · rintro child b ⟨p, q, sameR, sameB, edge⟩
    have atReturn : p = r := Subtype.ext sameR
    exact sameB.symm.trans (congrArg Subtype.val (child q (atReturn ▸ edge)))

public theorem flatMarkedExtendTerminalBad {V : Type u} {S : V → Prop}
    (E : {v // S v} → {v // S v} → Prop) (h r : {v // S v}) (a : V) :
    (OnlyOutputNeighbor (deleteVertex (flatMarkedExtendTerminal E) h.val) r.val a ∧
      ¬ flatMarkedExtendTerminal E a h.val) ↔
    ∃ p, p.val = a ∧ OnlyOutputNeighbor (deleteVertex E h) r p ∧ ¬ E p h := by
  constructor
  · rintro ⟨only, noEntry⟩
    obtain ⟨p, q, sameA, sameR, edge⟩ := only.1.2.2
    have atReturn : q = r := Subtype.ext sameR
    have ph : p ≠ h := fun same => only.1.1 ((congrArg Subtype.val same).symm ▸ sameA.symm)
    have rh : r ≠ h := fun same => only.1.2.1 (congrArg Subtype.val same)
    refine ⟨p, sameA, ⟨⟨ph, rh, atReturn ▸ edge⟩, ?_⟩, ?_⟩
    · intro b hit
      have sourceAway : p.val ≠ h.val := fun same => hit.1 (Subtype.ext same)
      have targetAway : b.val ≠ h.val := fun same => hit.2.1 (Subtype.ext same)
      have eq := only.2 b.val ⟨sameA ▸ sourceAway, targetAway, ⟨p, b, sameA, rfl, hit.2.2⟩⟩
      exact Subtype.ext eq
    · intro returned
      exact noEntry ⟨p, h, sameA, rfl, returned⟩
  · rintro ⟨p, sameA, only, noEntry⟩
    refine ⟨⟨⟨?_, ?_, ⟨p, r, sameA, rfl, only.1.2.2⟩⟩, ?_⟩, ?_⟩
    · intro same
      exact only.1.1 (Subtype.ext (sameA.trans same))
    · intro same
      exact only.1.2.1 (Subtype.ext same)
    · rintro b ⟨sourceAway, targetAway, q, t, sameSource, sameTarget, edge⟩
      have atSource : q = p := Subtype.ext (sameSource.trans sameA.symm)
      have th : t ≠ h := fun same => targetAway (sameTarget.symm.trans (congrArg Subtype.val same))
      have eq := only.2 t ⟨only.1.1, th, atSource ▸ edge⟩
      exact sameTarget.symm.trans (congrArg Subtype.val eq)
    · rintro ⟨q, t, sameSource, sameTarget, edge⟩
      have atSource : q = p := Subtype.ext (sameSource.trans sameA.symm)
      have atEntry : t = h := Subtype.ext sameTarget
      exact noEntry (atSource ▸ atEntry ▸ edge)

theorem flat_marked_terminal_predicates_actual_getter_BOTH_iff
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (forbidden : V → Prop) (r : V) (terminal : FlatMarkedTerminalFrameLabel kg allocation.tag r)
    (code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code) :
    (flatMarkedRecursiveTerminalReturnOnlyEntry kg c vertices h allocation r terminal code ↔
      ∀ b, flatMarkedTerminalGraphObserver kg c vertices h allocation forbidden
        ((flatMarkedRecursiveRowAvoidance kg c vertices h allocation forbidden).terminal code) r b → b = h) ∧
    (∀ a, flatMarkedRecursiveTerminalBadEvent kg c vertices h allocation r terminal code a ↔
      OnlyOutputNeighbor (deleteVertex (flatMarkedTerminalGraphObserver kg c vertices h allocation forbidden
        ((flatMarkedRecursiveRowAvoidance kg c vertices h allocation forbidden).terminal code)) h) r a ∧
      ¬ flatMarkedTerminalGraphObserver kg c vertices h allocation forbidden
        ((flatMarkedRecursiveRowAvoidance kg c vertices h allocation forbidden).terminal code) a h) := by
  induction kg generalizing V with
  | nil =>
    have codes : (flatMarkedRecursiveFrameInterpreter [] c vertices h allocation).Code = FlatStrongGraph V h := by
      rw [flatMarkedRecursiveFrameInterpreter.eq_def]
    have terminalTypes : (flatMarkedRecursiveRowAvoidance [] c vertices h allocation forbidden).Terminal = FlatStrongGraph V h := by
      rw [flatMarkedRecursiveRowAvoidance.eq_def]
    have getter := portPrivate_FlatMarkedTerminalPredicateGetter_flatMarkedTerminalGetterTransport
      (flatMarkedRecursiveRowAvoidance.eq_def [] c vertices h allocation forbidden) code
    change Eq.mp terminalTypes ((flatMarkedRecursiveRowAvoidance [] c vertices h allocation forbidden).terminal code) = Eq.mp codes code at getter
    have assembled := portPrivate_FlatMarkedTerminalPredicateGetter_flatMarkedInterpreterAssemblyTransport
      (flatMarkedRecursiveFrameInterpreter.eq_def [] c vertices h allocation) code
    change (flatMarkedRecursiveFrameInterpreter [] c vertices h allocation).assemble code = Eq.mp codes code at assembled
    rw [flatMarkedRecursiveTerminalReturnOnlyEntry.eq_def, flatMarkedRecursiveTerminalBadEvent.eq_def,
      flatMarkedTerminalGraphObserver.eq_def]
    dsimp only
    change ((∀ b, ((flatMarkedRecursiveFrameInterpreter [] c vertices h allocation).assemble code).val r b → b = h) ↔
      ∀ b, (Eq.mp terminalTypes ((flatMarkedRecursiveRowAvoidance [] c vertices h allocation forbidden).terminal code)).val r b → b = h) ∧ _
    rw [getter, assembled]
    exact ⟨Iff.rfl, fun _ => Iff.rfl⟩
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
    have terminalTypes : (flatMarkedRecursiveRowAvoidance ((k, g) :: rest) c vertices h allocation forbidden).Terminal =
        (flatMarkedRecursiveRowAvoidance rest c cores entry tailAllocation (fun p => forbidden p.val)).Terminal := by
      rw [flatMarkedRecursiveRowAvoidance.eq_def ((k, g) :: rest) c vertices h allocation forbidden]
      rfl
    have getter := portPrivate_FlatMarkedTerminalPredicateGetter_flatMarkedTerminalGetterTransport
      (flatMarkedRecursiveRowAvoidance.eq_def ((k, g) :: rest) c vertices h allocation forbidden) code
    change Eq.mp terminalTypes ((flatMarkedRecursiveRowAvoidance ((k, g) :: rest) c vertices h allocation forbidden).terminal code) =
      (flatMarkedRecursiveRowAvoidance rest c cores entry tailAllocation (fun p => forbidden p.val)).terminal decoded.1 at getter
    let E := flatMarkedTerminalGraphObserver rest c cores entry tailAllocation (fun p => forbidden p.val)
      ((flatMarkedRecursiveRowAvoidance rest c cores entry tailAllocation (fun p => forbidden p.val)).terminal decoded.1)
    have childPredicates := ih cores entry tailAllocation (fun p => forbidden p.val) ret childTerminal decoded.1
    rw [flatMarkedRecursiveTerminalReturnOnlyEntry.eq_def, flatMarkedRecursiveTerminalBadEvent.eq_def,
      flatMarkedTerminalGraphObserver.eq_def]
    dsimp only
    change (flatMarkedRecursiveTerminalReturnOnlyEntry rest c cores entry tailAllocation ret childTerminal decoded.1 ↔
      ∀ b, flatMarkedExtendTerminal
        (flatMarkedTerminalGraphObserver rest c cores entry tailAllocation (fun p => forbidden p.val)
          (Eq.mp terminalTypes ((flatMarkedRecursiveRowAvoidance ((k, g) :: rest) c vertices h allocation forbidden).terminal code))) r b → b = h) ∧ _
    rw [getter]
    change (_ ↔ ∀ b, flatMarkedExtendTerminal E ret.val b → b = entry.val) ∧
      (∀ a, (∃ p : FlatMarkedAllocationCore allocation.tag, p.val = a ∧
        flatMarkedRecursiveTerminalBadEvent rest c cores entry tailAllocation ret childTerminal decoded.1 p) ↔
        OnlyOutputNeighbor (deleteVertex (flatMarkedExtendTerminal E) entry.val) ret.val a ∧
          ¬ flatMarkedExtendTerminal E a entry.val)
    rw [flatMarkedExtendTerminalReturn E entry ret, ← childPredicates.1]
    refine ⟨Iff.rfl, ?_⟩
    intro a
    rw [flatMarkedExtendTerminalBad E entry ret a]
    constructor
    · rintro ⟨p, same, bad⟩
      exact ⟨p, same, (childPredicates.2 p).mp bad⟩
    · rintro ⟨p, same, bad⟩
      exact ⟨p, same, (childPredicates.2 p).mpr bad⟩

end ReducibleFlow.Formal


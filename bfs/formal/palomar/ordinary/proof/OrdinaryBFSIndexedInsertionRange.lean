module
public import OrdinaryBFSIndexedInsertionParent
public import OrdinaryBFSPreTailLoop

@[expose] public section

set_option autoImplicit false

/-! BFS:22–25 and BFS:revised:accounting. Count parent visits in the
indexed numbering sweep. The old position is read from the current
numbering, and the next iteration uses the returned tree, queues, sizes,
and numbering. Eight units cover each range step's indexed position
read, index/fuel advancement and control. -/
namespace DynamicLexBFS.OrdinaryBFSIndexedInsertionRange
open OrdinaryBFSIndexedEmission OrdinaryBFSIndexedInsertionRuns OrdinaryBFSIndexedInsertionParent
open OrdinaryBFSParentBody OrdinaryBFSInsertionQueues OrdinaryBFSLiveChildChain
open OrdinaryBFSPreTailLoop OrdinaryBFSCountedParent
open OrdinaryBFSIndexedInsertionQueues
variable {α : Type} [DecidableEq α]

def rangeIndexed (succ : α → List α) (r : α) (lvl : Nat) (track : Bool) :
    Nat → Nat → IndexedBody α → (α → Nat) → Option (Run α)
  | 0, _, s, sizes => some (empty s sizes 1)
  | fuel+1, i, s, sizes => do
    let owner ← s.numbering.read (i+1)
    let first ← parentIndexed succ r owner (lvl+1) track s sizes (sizes owner)
    let tail ← rangeIndexed succ r lvl track fuel (i+1) first.body first.sizes
    return joinRuns first tail 8

def RangeBudget (run : Run α) : Prop :=
  run.units ≤ 81*run.children+48*run.adjacency+51*run.parents+1

omit [DecidableEq α] in
theorem extend_budget (first tail : Run α) (parent : first.parents = 1)
    (firstBudget : first.units ≤ 81*first.children+48*first.adjacency+43)
    (tailBudget : RangeBudget tail) : RangeBudget (joinRuns first tail 8) := by
  unfold RangeBudget at tailBudget ⊢
  simp only [joinRuns]
  omega

omit [DecidableEq α] in
theorem empty_budget (s : IndexedBody α) (sizes : α → Nat) : RangeBudget (empty s sizes 1) := by
  change 1 ≤ 81*0+48*0+51*0+1
  decide

theorem live_range_refines (succ : α → List α) (r : α) (lvl : Nat) (sizes : α → Nat)
    (fuel i : Nat) (s : IndexedBody α) (old : State α) (model : BodyMatch s old) (marked : Marked old.queues)
    (out : CursorResult α) (executed : runRange succ r lvl sizes fuel i old = some out) :
    ∃ run, rangeIndexed succ r lvl false fuel i s sizes = some run ∧
      Matches run out.body ∧ run.sizes = sizes ∧ run.parents = fuel ∧ RangeBudget run ∧
      Pays s.queues run.body.queues run.units := by
  induction fuel generalizing i s old out with
  | zero =>
    have shape : (⟨⟨old,0,0,0⟩,0⟩ : CursorResult α) = out := Option.some.inj executed
    subst out
    exact ⟨empty s sizes 1,rfl,⟨model,marked,rfl,rfl⟩,rfl,rfl,empty_budget s sizes,pays_same _ _⟩
  | succ fuel ih =>
    cases read : old.numbering.read (i+1) with
    | none => simp [runRange,read] at executed
    | some owner =>
      cases head : OrdinaryBFSLiveParent.runLiveParent succ r owner (lvl+1) old (sizes owner) with
      | none => simp [runRange,read,head] at executed
      | some first =>
        cases tail : runRange succ r lvl sizes fuel (i+1) first.body.state with
        | none => simp [runRange,read,head,tail] at executed
        | some rest =>
          have shape : (⟨combine first.body rest.body,first.linkReads+rest.linkReads⟩ : CursorResult α) = out := by
            simpa [runRange,read,head,tail] using executed
          subst out
          obtain ⟨a,ranA,matchA,sizesA,parentsA,budgetA,payA⟩ :=
            live_parent_refines succ r owner (lvl+1) s old model marked sizes (sizes owner) first head
          obtain ⟨b,ranB,matchB,sizesB,parentsB,budgetB,payB⟩ :=
            ih (i+1) a.body first.body.state matchA.model matchA.marked rest tail
          have indexedRead : s.numbering.read (i+1) = some owner := by simpa only [model.numbering] using read
          refine ⟨joinRuns a b 8,?_,join_matches a b first.body rest.body 8 matchA matchB,sizesB,?_,
            extend_budget a b parentsA budgetA budgetB,pays_join payA payB (Nat.le_add_right _ _)⟩
          · simp [rangeIndexed,indexedRead,ranA,sizesA,ranB]
          · change a.parents+b.parents = fuel+1
            omega

theorem counted_range_refines (succ : α → List α) (r : α) (lvl fuel i : Nat)
    (s : IndexedBody α) (old : State α) (model : BodyMatch s old) (marked : Marked old.queues)
    (sizes : α → Nat) (out : CountedCursor α) (executed : runCountedRange succ r lvl fuel i old sizes = some out) :
    ∃ run, rangeIndexed succ r lvl true fuel i s sizes = some run ∧
      Matches run out.cursor.body ∧ run.sizes = out.sizes ∧ run.parents = fuel ∧ RangeBudget run ∧
      Pays s.queues run.body.queues run.units := by
  induction fuel generalizing i s old sizes out with
  | zero =>
    have shape : (⟨⟨⟨old,0,0,0⟩,0⟩,sizes,0⟩ : CountedCursor α) = out := Option.some.inj executed
    subst out
    exact ⟨empty s sizes 1,rfl,⟨model,marked,rfl,rfl⟩,rfl,rfl,empty_budget s sizes,pays_same _ _⟩
  | succ fuel ih =>
    cases read : old.numbering.read (i+1) with
    | none => simp [runCountedRange,read] at executed
    | some owner =>
      cases head : runCountedParent succ r owner (lvl+1) old sizes with
      | none => simp [runCountedRange,read,head] at executed
      | some first =>
        cases tail : runCountedRange succ r lvl fuel (i+1) first.cursor.body.state first.sizes with
        | none => simp [runCountedRange,read,head,tail] at executed
        | some rest =>
          have shape : join first rest = out := by simpa [runCountedRange,read,head,tail] using executed
          subst out
          obtain ⟨a,ranA,matchA,sizesA,parentsA,budgetA,payA⟩ :=
            counted_parent_refines succ r owner (lvl+1) s old model marked sizes first head
          obtain ⟨b,ranB,matchB,sizesB,parentsB,budgetB,payB⟩ :=
            ih (i+1) a.body first.cursor.body.state matchA.model matchA.marked first.sizes rest tail
          have indexedRead : s.numbering.read (i+1) = some owner := by simpa only [model.numbering] using read
          refine ⟨joinRuns a b 8,?_,join_matches a b first.cursor.body rest.cursor.body 8 matchA matchB,sizesB,?_,
            extend_budget a b parentsA budgetA budgetB,pays_join payA payB (Nat.le_add_right _ _)⟩
          · simp [rangeIndexed,indexedRead,ranA,sizesA,ranB]
          · change a.parents+b.parents = fuel+1
            omega

end DynamicLexBFS.OrdinaryBFSIndexedInsertionRange

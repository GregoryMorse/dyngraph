module
public import OrdinaryBFSIndexedInsertionRange
public import OrdinaryBFSFirstLayerExit
public import OrdinaryBFSDeletionCost

@[expose] public section

set_option autoImplicit false

/-! BFS:21–24 and BFS:revised:accounting. Start with the stored numbering
and endpoints, sweep up to the tail, emit its changed child, adjust the
two affected counts and finish the first range. The fixed 48 units cover
window and endpoint reads, initialization control, the old parent lookup,
the child count adjustment and the final endpoint and join. -/
namespace DynamicLexBFS.OrdinaryBFSIndexedFirstLayer
open OrdinaryBFSIndexedEmission OrdinaryBFSIndexedInsertionRuns OrdinaryBFSIndexedInsertionParent
open OrdinaryBFSIndexedInsertionRange OrdinaryBFSIndexedInsertionQueues OrdinaryBFSInsertionQueues
open OrdinaryBFSFirstLayerExit OrdinaryBFSInsertionWindow OrdinaryBFSParentEntry OrdinaryBFSPostTailRows
open OrdinaryBFSLiveChildChain OrdinaryBFSLiveParent OrdinaryBFSPreTailLoop OrdinaryBFSNumberingSweep
open OrdinaryBFSDeletionCost (storedWindow stored_window)
variable {α : Type} [DecidableEq α]

structure FirstLayer (α : Type) where
  run : Run α
  last : Nat

def firstIndexed (succ : α → List α) (r : α) (tree : VirtualTree.State α) (cached : Numbering α)
    (sizes : α → Nat) (ends : Array Nat) (x y : α) (target : Nat) : Option (FirstLayer α) := do
  let w ← storedWindow ends r x target
  let tailRank ← cached.index x
  let seed := startIndexed x y
  let start : IndexedBody α := ⟨tree,{cached with next := w.write},seed.1⟩
  let lead ← rangeIndexed succ r (target-1) false (tailRank-w.first) (w.first-1) start sizes
  let owner ← lead.body.numbering.read tailRank
  let moved ← parentIndexed succ r owner target false lead.body sizes (sizes owner)
  let nextSizes := afterSizes sizes x (VirtualTree.parent r tree y)
  let rest ← rangeIndexed succ r (target-1) false (w.last-tailRank) tailRank moved.body nextSizes
  return ⟨joinRuns lead (joinRuns moved rest 8) (seed.2+48),rest.body.numbering.next-1⟩

theorem first_refines (succ : α → List α) (r : α) (old : OrdinaryBFSState.State α)
    (tree : VirtualTree.State α) (cached : Numbering α) (stored : cached = fromState old cached.next)
    (sizes : α → Nat) (ends : Array Nat) (endsSpec : ∀ k, ends[k]? = old.ends k)
    (x y : α) (target : Nat) (parentSpec : VirtualTree.parent r tree y = old.parent y)
    (w : Window) (interval : window old r x target = some w)
    (tailRank : Nat) (position : old.index x = some tailRank)
    (out : LayerResult α) (executed : runFirstLayer succ r old tree sizes x y target = some out) :
    ∃ run, firstIndexed succ r tree cached sizes ends x y target = some run ∧
      Matches run.run out.run.body ∧ run.last = out.last ∧ run.run.sizes = afterSizes sizes x (old.parent y) ∧
      run.run.parents = tailRank-w.first+1+(w.last-tailRank) ∧
      run.run.units ≤ 81*run.run.children+48*run.run.adjacency+51*run.run.parents+64 ∧
      journalTotal run.run.body.queues ≤ 9+run.run.units := by
  let start := startBody old tree w.write x y
  let seed := startIndexed x y
  let physical : IndexedBody α := ⟨tree,{cached with next := w.write},seed.1⟩
  let nextSizes := afterSizes sizes x (old.parent y)
  have setup : BodyMatch physical start :=
    ⟨rfl,congrArg (fun n : Numbering α => {n with next := w.write}) stored,(start_refines x y).1⟩
  have indexedWindow : storedWindow ends r x target = some w := (stored_window old ends endsSpec r x target).trans interval
  have lookup : cached.index = old.index := congrArg Numbering.index stored
  have indexedPosition : cached.index x = some tailRank := by simpa only [lookup] using position
  cases leading : runRange succ r (target-1) sizes (tailRank-w.first) (w.first-1) start with
  | none =>
    have leadingRun : runRange succ r (target-1) sizes (tailRank-w.first) (w.first-1)
        (startBody old tree w.write x y) = none := leading
    simp [runFirstLayer,interval,position,leadingRun] at executed
  | some lead =>
    have leadingRun : runRange succ r (target-1) sizes (tailRank-w.first) (w.first-1)
        (startBody old tree w.write x y) = some lead := leading
    cases selected : lead.body.state.numbering.read tailRank with
    | none => simp [runFirstLayer,interval,position,leadingRun,selected] at executed
    | some owner =>
      cases atTail : runLiveParent succ r owner target lead.body.state (sizes owner) with
      | none => simp [runFirstLayer,interval,position,leadingRun,selected,atTail] at executed
      | some moved =>
        cases trailing : runRange succ r (target-1) nextSizes (w.last-tailRank) tailRank moved.body.state with
        | none =>
          have finalRun : runRange succ r (target-1) (afterSizes sizes x (old.parent y))
            (w.last-tailRank) tailRank moved.body.state = none := trailing
          simp [runFirstLayer,interval,position,leadingRun,selected,atTail,finalRun] at executed
        | some rest =>
          have finalRun : runRange succ r (target-1) (afterSizes sizes x (old.parent y))
            (w.last-tailRank) tailRank moved.body.state = some rest := trailing
          have shape : (⟨⟨combine lead.body (combine moved.body rest.body),lead.linkReads+moved.linkReads+rest.linkReads⟩,
              rest.body.state.numbering.next-1⟩ : LayerResult α) = out := by
            simpa [runFirstLayer,interval,position,leadingRun,selected,atTail,finalRun] using executed
          subst out
          obtain ⟨a,ranA,matchA,_,parentsA,budgetA,payA⟩ := live_range_refines succ r (target-1) sizes
            (tailRank-w.first) (w.first-1) physical start setup (start_marked x y) lead leading
          obtain ⟨b,ranB,matchB,_,parentsB,budgetB,payB⟩ := live_parent_refines succ r owner target a.body lead.body.state
            matchA.model matchA.marked sizes (sizes owner) moved atTail
          obtain ⟨c,ranC,matchC,sizesC,parentsC,budgetC,payC⟩ := live_range_refines succ r (target-1) nextSizes
            (w.last-tailRank) tailRank b.body moved.body.state matchB.model matchB.marked rest trailing
          have ownerRead : a.body.numbering.read tailRank = some owner := by
            simpa only [matchA.model.numbering] using selected
          have seedUnits : seed.2 = 14 := (start_refines x y).2
          have headBudget := extend_budget b c parentsB budgetB budgetC
          refine ⟨⟨joinRuns a (joinRuns b c 8) (seed.2+48),c.body.numbering.next-1⟩,?_,
            join_matches a (joinRuns b c 8) lead.body (combine moved.body rest.body) (seed.2+48) matchA
              (join_matches b c moved.body rest.body 8 matchB matchC),?_,sizesC,?_,?_,?_⟩
          · have indexedStart : rangeIndexed succ r (target-1) false (tailRank-w.first) (w.first-1)
                ⟨tree,{cached with next := w.write},(startIndexed x y).1⟩ sizes = some a := ranA
            have indexedLast : rangeIndexed succ r (target-1) false (w.last-tailRank) tailRank b.body
                (afterSizes sizes x (old.parent y)) = some c := ranC
            simp [firstIndexed,indexedWindow,indexedPosition,indexedStart,ownerRead,ranB,parentSpec,indexedLast,seed]
          · rw [matchC.model.numbering]
          · change a.parents+(b.parents+c.parents) = tailRank-w.first+1+(w.last-tailRank)
            omega
          · unfold RangeBudget at budgetA headBudget
            change a.units+(joinRuns b c 8).units+(seed.2+48) ≤
              81*(a.children+(joinRuns b c 8).children)+48*(a.adjacency+(joinRuns b c 8).adjacency)+
                51*(a.parents+(joinRuns b c 8).parents)+64
            omega
          · have paidTail : Pays a.body.queues c.body.queues (b.units+c.units+8) :=
              pays_join payB payC (Nat.le_add_right _ _)
            have paidAll : Pays physical.queues c.body.queues (a.units+(b.units+c.units+8)+(seed.2+48)) :=
              pays_join payA paidTail (Nat.le_add_right _ _)
            have seedJournal : journalTotal physical.queues = 9 := start_journal x y
            unfold Pays at paidAll
            rw [seedJournal] at paidAll
            exact paidAll

end DynamicLexBFS.OrdinaryBFSIndexedFirstLayer

module
public import OrdinaryBFSIndexedInsertionRange
public import OrdinaryBFSCountedSecond

@[expose] public section

set_option autoImplicit false

/-! BFS:22–25 and BFS:revised:accounting. After the queue rotation, sweep
to the head with the fixed sizes, dispatch the head with count updates,
and thread the new counts through the rest of the second layer. The 24
units outside the parent ranges charge the two indexed rank reads,
arithmetic on the interval endpoints, and the final joins. The journal
budget starts from the queue supplied after the preceding rotation. -/
namespace DynamicLexBFS.OrdinaryBFSIndexedSecondLayer
open OrdinaryBFSIndexedEmission OrdinaryBFSIndexedInsertionRuns OrdinaryBFSIndexedInsertionParent
open OrdinaryBFSIndexedInsertionRange OrdinaryBFSInsertionQueues OrdinaryBFSPreTailLoop
open OrdinaryBFSCountedParent OrdinaryBFSCountedSecond OrdinaryBFSFirstLayerExit OrdinaryBFSSecondWindow
open OrdinaryBFSIndexedInsertionQueues
variable {α : Type} [DecidableEq α]

def secondIndexed (succ : α → List α) (r y : α) (target previous last : Nat) (s : IndexedBody α)
    (sizes : α → Nat) : Option (Run α) := do
  let headRank ← s.numbering.index y
  let lead ← rangeIndexed succ r target false (headRank-(previous+1)) previous s sizes
  let owner ← lead.body.numbering.read headRank
  let head ← parentIndexed succ r owner (target+1) true lead.body sizes (sizes owner)
  let tail ← rangeIndexed succ r target true (last-headRank) headRank head.body head.sizes
  return joinRuns lead (joinRuns head tail 8) 24

theorem second_refines (succ : α → List α) (r y : α) (target previous : Nat) (first : LayerResult α)
    (s : IndexedBody α) (model : BodyMatch s (rotateState first.run.body.state))
    (marked : Marked (rotateState first.run.body.state).queues) (sizes : α → Nat)
    (out : CountedCursor α) (executed : runCountedSecond succ r y target previous first sizes = some out) :
    ∃ run headRank, secondIndexed succ r y target previous first.last s sizes = some run ∧
      s.numbering.index y = some headRank ∧ Matches run out.cursor.body ∧ run.sizes = out.sizes ∧
      run.parents = headRank-(previous+1)+1+(first.last-headRank) ∧
      run.units ≤ 81*run.children+48*run.adjacency+51*run.parents+26 ∧
      Pays s.queues run.body.queues run.units := by
  let start := rotateState first.run.body.state
  cases position : start.numbering.index y with
  | none =>
    have absent : (rotateState first.run.body.state).numbering.index y = none := position
    simp [runCountedSecond,runCountedToHead,absent] at executed
  | some headRank =>
    let fuel := headRank-(previous+1)
    have looked : (rotateState first.run.body.state).numbering.index y = some headRank := position
    cases leading : runRange succ r target sizes fuel previous start with
    | none =>
      have before : runRange succ r target sizes (headRank-(previous+1)) previous (rotateState first.run.body.state) = none := leading
      simp [runCountedSecond,runCountedToHead,looked,before] at executed
    | some lead =>
      have before : runRange succ r target sizes (headRank-(previous+1)) previous (rotateState first.run.body.state) = some lead := leading
      cases picked : lead.body.state.numbering.read headRank with
      | none => simp [runCountedSecond,runCountedToHead,looked,before,picked] at executed
      | some owner =>
        cases atHead : runCountedParent succ r owner (target+1) lead.body.state sizes with
        | none => simp [runCountedSecond,runCountedToHead,looked,before,picked,atHead] at executed
        | some head =>
          let passed := join ⟨lead,sizes,fuel⟩ head
          have reach : runCountedToHead succ r y target previous first sizes = some ⟨passed,headRank⟩ := by
            simp [runCountedToHead,looked,before,picked,atHead,passed,fuel]
          cases trailing : runCountedRange succ r target (first.last-headRank) headRank head.cursor.body.state head.sizes with
          | none =>
            have stop : runCountedRange succ r target (first.last-headRank) headRank passed.cursor.body.state passed.sizes = none := trailing
            simp [runCountedSecond,reach,stop] at executed
          | some rest =>
            have continued : runCountedRange succ r target (first.last-headRank) headRank passed.cursor.body.state passed.sizes = some rest := trailing
            have shape : join passed rest = out := by simpa [runCountedSecond,reach,continued] using executed
            subst out
            obtain ⟨a,ranA,matchA,_,parentsA,budgetA,payA⟩ := live_range_refines succ r target sizes
              fuel previous s start model marked lead leading
            obtain ⟨b,ranB,matchB,sizesB,parentsB,budgetB,payB⟩ := counted_parent_refines succ r owner (target+1)
              a.body lead.body.state matchA.model matchA.marked sizes head atHead
            obtain ⟨c,ranC,matchC,sizesC,parentsC,budgetC,payC⟩ := counted_range_refines succ r target
              (first.last-headRank) headRank b.body head.cursor.body.state matchB.model matchB.marked head.sizes rest trailing
            have indexedPosition : s.numbering.index y = some headRank := by simpa only [model.numbering] using looked
            have ownerRead : a.body.numbering.read headRank = some owner := by simpa only [matchA.model.numbering] using picked
            have headBudget := extend_budget b c parentsB budgetB budgetC
            refine ⟨joinRuns a (joinRuns b c 8) 24,headRank,?_,indexedPosition,?_,sizesC,?_,?_,?_⟩
            · have leadingIndexed : rangeIndexed succ r target false (headRank-(previous+1)) previous s sizes = some a := ranA
              simp [secondIndexed,indexedPosition,leadingIndexed,ownerRead,ranB,sizesB,ranC]
            · refine ⟨matchC.model,matchC.marked,?_,?_⟩
              · change a.children+(b.children+c.children) = (lead.body.childVisits+head.cursor.body.childVisits)+rest.cursor.body.childVisits
                simp only [matchA.children,matchB.children,matchC.children,Nat.add_assoc]
              · change a.adjacency+(b.adjacency+c.adjacency) = (lead.body.adjacencyVisits+head.cursor.body.adjacencyVisits)+rest.cursor.body.adjacencyVisits
                simp only [matchA.adjacency,matchB.adjacency,matchC.adjacency,Nat.add_assoc]
            · change a.parents+(b.parents+c.parents) = fuel+1+(first.last-headRank)
              omega
            · unfold RangeBudget at budgetA headBudget
              change a.units+(joinRuns b c 8).units+24 ≤
                81*(a.children+(joinRuns b c 8).children)+48*(a.adjacency+(joinRuns b c 8).adjacency)+
                  51*(a.parents+(joinRuns b c 8).parents)+26
              omega
            · have paidTail : Pays a.body.queues c.body.queues (b.units+c.units+8) :=
                pays_join payB payC (Nat.le_add_right _ _)
              exact pays_join payA paidTail (Nat.le_add_right _ _)

end DynamicLexBFS.OrdinaryBFSIndexedSecondLayer

module
public import OrdinaryBFSInsertionReadTrace

@[expose] public section

set_option autoImplicit false

/-! BFS:23-25 and BFS:37. Recover the traversed owners and successor
arcs through the two distinguished passes and all resumed layers.
The owner and arc lists have exactly the previously charged lengths. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionSweepReads
open OrdinaryBFSInsertionReadTrace OrdinaryBFSInsertionFirstSweepSpace OrdinaryBFSInsertionSecondSweepSpace
open OrdinaryBFSInsertionSuffixSpace OrdinaryBFSIndexedInsertionSuffix OrdinaryBFSIndexedActiveInsertion
open OrdinaryBFSIndexedFirstLayer OrdinaryBFSIndexedSecondLayer OrdinaryBFSInsertionWindow
open OrdinaryBFSIndexedInsertionQueues OrdinaryBFSIndexedEmission OrdinaryBFSNumberingSweep
open OrdinaryBFSIndexedInsertionParent OrdinaryBFSIndexedInsertionRuns OrdinaryBFSMixedStep
open OrdinaryBFSPostTailRows (afterSizes)
open OrdinaryBFSDeletionCost (storedWindow)
variable {α : Type} [DecidableEq α]

structure Reads (α : Type) where
  owners : List α
  arcs : List (α × α)

def Reads.append (a b : Reads α) : Reads α := ⟨a.owners ++ b.owners,a.arcs ++ b.arcs⟩

def ReadCounts (reads : Reads α) (run : Run α) : Prop :=
  reads.owners.length = run.parents ∧ reads.arcs.length = run.adjacency

def SplitReads (succ : α → List α) (r owner : α) (lvl first i rank last : Nat) (track : Bool)
    (s : IndexedBody α) (sizes : α → Nat) (after : Run α → α → Nat) (out : Run α) (reads : Reads α) : Prop :=
  ∃ (lead moved : Run α) (a b : Reads α) (arc : List (α × α)),
    RangeReads succ r lvl false i s sizes lead.body a.owners a.arcs ∧ a.owners.length = rank-first ∧
    lead.body.numbering.read rank = some owner ∧
    parentIndexed succ r owner (lvl+1) track lead.body sizes (sizes owner) = some moved ∧
    OwnerReads succ r owner (lvl+1) track lead.body sizes moved arc ∧
    RangeReads succ r lvl track rank moved.body (after moved) out.body b.owners b.arcs ∧ b.owners.length = last-rank ∧
    reads = a.append ((⟨[owner],arc⟩ : Reads α).append b)

theorem first_reads (succ : α → List α) (r x y : α) (c : Certificate α) (target n : Nat) (w : Window)
    (out : FirstLayer α) (fit : FirstSweepFits succ r x y c target n w out)
    (stored : storedWindow c.ends r x target = some w) (ranked : c.view.index x = some (c.view.order.idxOf x+1))
    (ran : firstIndexed succ r c.tree (fromState c.view 1) c.sizes c.ends x y target = some out)
    (positive : 0 < target) :
    let seed : IndexedBody α := ⟨c.tree,{fromState c.view 1 with next := w.write},(startIndexed x y).1⟩
    ∃ reads, SplitReads succ r x (target-1) w.first (w.first-1) (c.view.order.idxOf x+1) w.last false
      seed c.sizes (fun _ => afterSizes c.sizes x (VirtualTree.parent r c.tree y)) out.run reads ∧ ReadCounts reads out.run := by
  have level : target-1+1 = target := by omega
  obtain ⟨lead,moved,tail,ranA,fitA,atOwner,ranB,fitB,ranC,fitC,ends⟩ := fit
  obtain ⟨a,arcsA,left,nA,xA,leftCount⟩ := range_reads succ r (target-1) n false _ _ _ _ lead fitA ranA
  obtain ⟨xB,middle,arcsB,nB⟩ := owner_reads succ r x target n false lead.body c.sizes moved fitB ranB
  obtain ⟨b,arcsC,right,nC,xC,rightCount⟩ := range_reads succ r (target-1) n false _ _ _ _ tail fitC ranC
  have shape : (⟨joinRuns lead (joinRuns moved tail 8) ((startIndexed x y).2+48),tail.body.numbering.next-1⟩ : FirstLayer α) = out := by
    have key : (fromState c.view 1).index x = some (c.view.order.idxOf x+1) := ranked
    simpa [firstIndexed,stored,key,ranA,atOwner,ranB,ranC] using ran
  refine ⟨(Reads.mk a arcsA).append ((Reads.mk [x] xB).append ⟨b,arcsC⟩),?_,?_⟩
  · refine ⟨lead,moved,⟨a,arcsA⟩,⟨b,arcsC⟩,xB,left,nA.trans leftCount,atOwner,?_,?_,?_,nC.trans rightCount,rfl⟩
    · rw [level]; exact ranB
    · rw [level]; exact middle
    · rw [←ends]; exact right
  · rw [←shape]
    simp [ReadCounts,Reads.append,joinRuns,nA,nB,nC,xA,xC,arcsB,Nat.add_comm]

theorem second_reads (succ : α → List α) (r y : α) (target n previous last : Nat) (s : IndexedBody α)
    (sizes : α → Nat) (out : Run α) (fit : SecondSweepFits succ r y target n previous last s sizes out)
    (ran : secondIndexed succ r y target previous last s sizes = some out) :
    ∃ rank reads, s.numbering.index y = some rank ∧
      SplitReads succ r y target (previous+1) previous rank last true s sizes Run.sizes out reads ∧ ReadCounts reads out := by
  obtain ⟨rank,lead,moved,tail,index,ranA,fitA,atOwner,ranB,fitB,ranC,fitC,ends⟩ := fit
  obtain ⟨a,arcsA,left,nA,xA,leftCount⟩ := range_reads succ r target n false _ _ _ _ lead fitA ranA
  obtain ⟨xB,middle,arcsB,nB⟩ := owner_reads succ r y (target+1) n true lead.body sizes moved fitB ranB
  obtain ⟨b,arcsC,right,nC,xC,rightCount⟩ := range_reads succ r target n true _ _ _ _ tail fitC ranC
  have shape : joinRuns lead (joinRuns moved tail 8) 24 = out := by
    simpa [secondIndexed,index,ranA,atOwner,ranB,ranC] using ran
  refine ⟨rank,(Reads.mk a arcsA).append ((Reads.mk [y] xB).append ⟨b,arcsC⟩),index,?_,?_⟩
  · refine ⟨lead,moved,⟨a,arcsA⟩,⟨b,arcsC⟩,xB,left,nA.trans leftCount,atOwner,ranB,middle,?_,nC.trans rightCount,rfl⟩
    rw [←ends]
    exact right
  · rw [←shape]
    simp [ReadCounts,Reads.append,joinRuns,nA,nB,nC,xA,xC,arcsB,Nat.add_comm]

end DynamicLexBFS.OrdinaryBFSInsertionSweepReads

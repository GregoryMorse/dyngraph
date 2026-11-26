module
public import OrdinaryBFSInsertionFirstSweepSpace
public import OrdinaryBFSInsertionSecondSweepSpace
public import OrdinaryBFSInsertionPeak

@[expose] public section

set_option autoImplicit false

/-! BFS:14. Use a single indexed insertion execution for the first
two sweeps, their rotations and boundary edits, and every later layer.
The observed terminal body is the body actually returned by the code. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionActiveSpace
open OrdinaryBFSInsertionFirstSweepSpace OrdinaryBFSInsertionSecondSweepSpace
open OrdinaryBFSInsertionBoundaryCapacity OrdinaryBFSInsertionSuffixSpace OrdinaryBFSInsertionScanSpace
open OrdinaryBFSIndexedFirstLayer OrdinaryBFSIndexedSecondLayer OrdinaryBFSIndexedInsertionSuffix
open OrdinaryBFSIndexedLevelExit OrdinaryBFSIndexedActiveInsertion OrdinaryBFSIndexedInsertionQueues
open OrdinaryBFSIndexedEmission OrdinaryBFSInsertionWindow OrdinaryBFSNumberingSweep OrdinaryBFSMixedStep OrdinaryBFSState
open OrdinaryBFSInsertionBounds OrdinaryBFSInsertionSuffix OrdinaryBFSInsertionSecondExit
open OrdinaryBFSInsertionFirstExit OrdinaryBFSFirstLayerTree OrdinaryBFSVirtualTreeStorage
open OrdinaryBFSDeletionCost (storedWindow stored_window)
variable {α : Type} [DecidableEq α]

def ActiveStorage (succ : α → List α) (r x y : α) (c : Certificate α) (target fuel n : Nat)
    (out : Suffix α) : Prop :=
  let cached := fromState c.view 1
  let newNode := (c.tree.level y).isNone
  ∃ w first a,
    storedWindow c.ends r x target = some w ∧
    firstIndexed succ r c.tree cached c.sizes c.ends x y target = some first ∧
    FirstSweepFits succ r x y c target n w first ∧
    SweepExitFit n c.ends newNode (target-1) ⟨c.tree,{cached with next := w.write},(startIndexed x y).1⟩ ⟨first.run,a⟩ ∧
    ((a.exit.action ≠ .keepGoing ∧ out.run.body = first.run.body) ∨
      (a.exit.action = .keepGoing ∧ RotationFits n first.run.body.queues ∧ ∃ second,
        secondIndexed succ r y target (a.exit.first-1) first.last (rotateBody first.run.body) first.run.sizes = some second.run ∧
        SecondSweepFits succ r y target n (a.exit.first-1) first.last (rotateBody first.run.body) first.run.sizes second.run ∧
        SweepExitFit n a.exit.ends newNode target (rotateBody first.run.body) second ∧
        ((second.boundary.exit.action ≠ .keepGoing ∧ out.run.body = second.run.body) ∨
          (second.boundary.exit.action = .keepGoing ∧ RotationFits n second.run.body.queues ∧
            SuffixStorage succ r newNode n fuel second.boundary.exit.first second.boundary.exit.last
              second.boundary.exit.depth second.boundary.exit.ends (rotateBody second.run.body) second.run.sizes out.run.body))))

theorem active_storage (E : α → α → Bool) (r x y : α) (c : Certificate α)
    (valid : ValidCertificate E r c) (sparse : TreeSupport r c.tree) (target fuel : Nat)
    (begins : ArxivBFSInsertionGuard.start (guardState c.view) x y = .sweep target)
    (succ : α → List α) (successors : ∀ p v, v ∈ succ p ↔ Dynamic.update true E x y p v = true)
    (vertices : List α) (all : ∀ v, v ∈ vertices) (rows : ∀ v, (succ v).Nodup)
    (result : Suffix α)
    (executed : activeIndexed succ r c.tree (fromState c.view 1) c.sizes c.ends x y target fuel = some result) :
    ActiveStorage succ r x y c target fuel vertices.length result ∧ TreeSupport r result.run.body.tree := by
  let cached := fromState c.view 1
  let newNode := (c.tree.level y).isNone
  obtain ⟨w,first,raw,done,a,window,ran,reference,matched,last,sizes,stage,capacity⟩ :=
    indexed_first_boundary E r x y c valid target begins succ successors vertices all
  have interval := (stored_window c.view c.ends valid.endpoints r x target).symm.trans window
  obtain ⟨first',ran',trace,firstSupport⟩ :=
    first_sweep_storage E succ r x y c valid sparse vertices all rows target w begins interval
  have firstEq : first' = first := Option.some.inj (ran'.symm.trans ran)
  subst first'
  have initialExit : finishIndexed c.ends newNode first.run.body.queues.laterPending (target-1)
      {cached with next := w.write} first.run.body.numbering = some a := capacity.1.1
  by_cases keepGoing : a.exit.action = .keepGoing
  · let rolled := rotateBody first.run.body
    have firstRotation := rotation_states _ _ matched.model.queues vertices all
    obtain ⟨second,rawSecond,earlier,written,ranSecond,related,counts,exit,depth,budget,next⟩ :=
      indexed_second_boundary E r x y c valid target begins succ successors vertices all
        w window first raw reference matched last sizes done a.exit stage keepGoing capacity.1.2.2.1
    have rolledModel := rotate_body first.run.body raw.run.body.state matched.model
    obtain ⟨w',second',interval',ranSecond',traceSecond,secondSupport⟩ :=
      second_sweep_storage E succ r c.view valid.view c.tree valid.linked c.sizes valid.cached x y target begins
        (successors y) vertices all rows raw reference rolled rolledModel firstSupport
    have sameWindow : w' = w := Option.some.inj (interval'.symm.trans interval)
    subst w'
    have start : a.exit.first-1 = w.last := by rw [stage.nextRead,Nat.add_sub_cancel]
    rw [←start,←last,←sizes] at ranSecond' traceSecond
    have sameSecond : second' = second.run := Option.some.inj (ranSecond'.symm.trans ranSecond)
    subst second'
    have finalExit : finishIndexed a.exit.ends newNode second.run.body.queues.laterPending target
        first.run.body.numbering second.run.body.numbering = some second.boundary := budget.1.1
    by_cases more : second.boundary.exit.action = .keepGoing
    · let later := rotateBody second.run.body
      obtain ⟨out,ranSuffix,output⟩ : ∃ out,
          suffixIndexed succ r newNode fuel second.boundary.exit.first second.boundary.exit.last second.boundary.exit.depth
            second.boundary.exit.ends later second.run.sizes = some out ∧ out.run.body = result.run.body := by
        cases run : suffixIndexed succ r newNode fuel second.boundary.exit.first second.boundary.exit.last
            second.boundary.exit.depth second.boundary.exit.ends later second.run.sizes with
        | none =>
          simp [activeIndexed,window,ran,initialExit,keepGoing,cached,newNode,continueIndexed,
            ranSecond,finalExit,more,later,run] at executed
        | some out =>
          have shape : payEntry (prependStage first.run a (prependStage second.run second.boundary out)) = result := by
            simpa [activeIndexed,window,ran,initialExit,keepGoing,cached,newNode,continueIndexed,
              ranSecond,finalExit,more,later,run] using executed
          have body := congrArg (fun a : Suffix α => a.run.body) shape
          exact ⟨out,rfl,body⟩
      have inv := next (exit ▸ more)
      have now := rotate_body second.run.body rawSecond.raw.cursor.body.state related.model
      have positive : 0 < (nextFrame rawSecond).ownerDepth := by change 0 < rawSecond.exit.depth; omega
      have past : target ≤ (nextFrame rawSecond).ownerDepth+1 := by change target ≤ rawSecond.exit.depth+1; omega
      have within : (nextFrame rawSecond).ends.size ≤ vertices.length := by
        change rawSecond.exit.ends.size ≤ vertices.length
        rw [←exit]
        exact budget.1.2.2.1
      rw [exit,counts] at ranSuffix
      obtain ⟨tailTrace,supported⟩ := suffix_storage E succ r c.view valid.view x y target w.write newNode begins
        (new_flag r c.view c.tree valid.linked y) successors vertices all rows fuel earlier written
        (OrdinaryBFSAfterHeadRows.headChildren c.view x y raw.run.body.state) (nextFrame rawSecond) inv
        positive past later now secondSupport within out ranSuffix
      change SuffixStorage succ r newNode vertices.length fuel rawSecond.exit.first rawSecond.exit.last
        rawSecond.exit.depth rawSecond.exit.ends later rawSecond.raw.sizes out.run.body at tailTrace
      rw [←exit,←counts,output] at tailTrace
      exact ⟨⟨w,first,a,window,ran,trace,capacity,.inr ⟨keepGoing,firstRotation,second,ranSecond,traceSecond,budget,
        .inr ⟨more,rotation_states _ _ related.model.queues vertices all,tailTrace⟩⟩⟩,output ▸ supported⟩
    · have shape : payEntry (prependStage first.run a (stopStage second.run second.boundary)) = result := by
        simpa [activeIndexed,window,ran,initialExit,keepGoing,cached,newNode,continueIndexed,
          ranSecond,finalExit,more] using executed
      have reached : second.run.body = result.run.body := congrArg (fun a : Suffix α => a.run.body) shape
      exact ⟨⟨w,first,a,window,ran,trace,capacity,.inr ⟨keepGoing,firstRotation,second,ranSecond,traceSecond,budget,
        .inl ⟨more,reached.symm⟩⟩⟩,reached ▸ secondSupport⟩
  · have shape : payEntry (stopStage first.run a) = result := by
      simpa [activeIndexed,window,ran,initialExit,keepGoing,cached,newNode] using executed
    have reached : first.run.body = result.run.body := congrArg (fun a : Suffix α => a.run.body) shape
    exact ⟨⟨w,first,a,window,ran,trace,capacity,.inl ⟨keepGoing,reached.symm⟩⟩,reached ▸ firstSupport⟩

end DynamicLexBFS.OrdinaryBFSInsertionActiveSpace

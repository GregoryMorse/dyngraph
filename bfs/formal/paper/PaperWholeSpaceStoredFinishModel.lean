module
public import PaperWholeSpaceStoredFinish
public import PaperWholeSpaceStoredLogical

@[expose] public section

/-! S02.correct, S02.termination and S04.expectation. Successful fronts
consume distinct remaining vertices. A disabled front ends the search
and is still charged for its inspected rows. -/
namespace DynamicLexBFS.PaperWholeSpaceStoredFinish
open History Completion IndexedCost PaperStoredSearchWork PaperWholeSpaceStoredStep

theorem advance_counters (succ : Nat → List Nat) (state : LeafMachine.State Nat) (cell v time : Nat) :
    let next := advanced succ state cell v time
    next.base.certificate.next≤state.base.certificate.next+2*((succ v).length+1) ∧
      next.base.nextSlot≤state.base.nextSlot+(succ v).length := by
  have same := advanced_fields succ state cell v time
  dsimp only at same ⊢
  rw [same.1.certificate,same.1.slot]
  exact PaperStoredSearchAdvance.counters succ state cell v time

theorem work_positive (succ pred : Nat → List Nat) (r fuel time : Nat) (state : LeafMachine.State Nat) :
    1≤(source succ pred r fuel time state).work := by
  cases fuel with
  | zero => exact Nat.le_refl _
  | succ fuel =>
    simp only [source]
    split
    · exact Nat.le_refl _
    · split <;> simp only [weight] <;> omega

theorem source_correct (E : Nat → Nat → Bool) (succ pred : Nat → List Nat) (r : Nat)
    (V seen : List Nat) (time fuel : Nat) (h : Tree Nat) (state : LeafMachine.State Nat)
    (ha : ∀ v w, w ∈ succ v ↔ E v w=true) (hn : ∀ v, (succ v).Nodup)
    (hp : ∀ v p, p ∈ pred v ↔ E p v=true) (closed : Closed E V)
    (ready : Ready E r V seen h) (logical : LeafMachine.Model state seen h)
    (enough : (remaining V seen).length≤fuel) :
    let out := source succ pred r fuel time state
    Execution.Valid E r seen time out.suffix h ∧
    Ready E r V (seen++out.suffix) (run E time out.suffix h) ∧
    Terminal E r (seen++out.suffix) (run E time out.suffix h) ∧
    (∀ v,Reachable E r v ↔ v ∈ seen++out.suffix) ∧
    LeafMachine.Model out.state (seen++out.suffix) (run E time out.suffix h) ∧
    out.work≤mass (weight succ pred) (remaining V seen)+1 := by
  induction fuel generalizing seen time h state with
  | zero =>
    have remainingEmpty : remaining V seen=[] := List.eq_nil_of_length_eq_zero (by omega)
    have fringeEmpty : fringe h=[] := (ready_empty_fringe E r V seen h ready).mpr remainingEmpty
    have terminal : Terminal E r seen h := Or.inl (by simp [choose,fringeEmpty])
    have charge : 1≤mass (weight succ pred) (remaining V seen)+1 := by omega
    simpa only [source,run,List.append_nil] using
      And.intro (show Execution.Valid E r seen time [] h from True.intro)
        ⟨ready,terminal,stop_covers E r V seen h closed ready terminal,logical,charge⟩
  | succ fuel ih =>
    let machine := StoredMachine.project (LeafMachine.project state)
    have index : IndexedMachine.Model machine seen h := logical.1
    cases found : (IndexedFront.peek state.base.partition).1 with
    | none =>
      have fringeEmpty := IndexedCompletion.model_none machine seen h index found
      have terminal : Terminal E r seen h := Or.inl (by simp [choose,fringeEmpty])
      have charge : 1≤mass (weight succ pred) (remaining V seen)+1 := by omega
      simpa only [source,found,run,List.append_nil] using
        And.intro (show Execution.Valid E r seen time [] h from True.intro)
          ⟨ready,terminal,stop_covers E r V seen h closed ready terminal,logical,charge⟩
    | some pair =>
      rcases pair with ⟨cell,v⟩
      have front := IndexedCompletion.model_front machine seen h cell v index found
      have reach := (IndexedReach.test_correct_cost E pred r state.visited seen v
        (hp v) (IndexedCompletion.model_seen machine seen h index)).1
      have member := ((ready_front E r V seen h ready v).mp front).1
      by_cases passed : (IndexedReach.test pred r state.visited v).1=true
      · have reached := reach.mp passed
        have nextLogical := advanced_model E succ state seen h cell v time logical found (ha v) (hn v)
        have nextReady := ready_step E r V seen h ready v time front reached
        have shorter : (remaining V (seen++[v])).length < (remaining V seen).length := by
          rw [remaining_next,List.length_filter_lt_length_iff_exists]
          exact ⟨v,member,by simp⟩
        have continued := ih (seen:=seen++[v]) (time:=time+1) (h:=History.step E v time h)
          (state:=advanced succ state cell v time) nextReady nextLogical (by omega)
        obtain ⟨valid,readyOut,terminal,covers,model,steps⟩ := continued
        have removed := remove_mass (weight succ pred) (remaining V seen) v member
        rw [←remaining_next] at removed
        simp only [source,found,ite_eq_left passed,Execution.Valid,run]
        refine ⟨⟨front,reached,valid⟩,?_,?_,?_,?_,?_⟩
        · simpa only [List.append_assoc,List.singleton_append] using readyOut
        · simpa only [List.append_assoc,List.singleton_append] using terminal
        · simpa only [List.append_assoc,List.singleton_append] using covers
        · simpa only [List.append_assoc,List.singleton_append] using model
        · omega
      · have failed : ¬Execution.Reached E r seen v := fun reached => passed (reach.mpr reached)
        have covers := CellwiseReplay.front_stop_covers E r V seen h closed ready v front failed
        have terminal := CellwiseReplay.coverage_terminal E r V seen h ready covers
        have charge : weight succ pred v≤mass (weight succ pred) (remaining V seen)+1 := by
          have := member_mass (weight succ pred) (remaining V seen) v member
          omega
        simpa only [source,found,ite_eq_right passed,run,List.append_nil] using
          And.intro (show Execution.Valid E r seen time [] h from True.intro) ⟨ready,terminal,covers,logical,charge⟩

end DynamicLexBFS.PaperWholeSpaceStoredFinish

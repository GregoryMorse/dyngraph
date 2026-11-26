module
public import PaperDoneVisited
public import PaperBankProgram

@[expose] public section

/-! Same-source work observer including full incoming-row materialization,
the successful suffix and the possible final failed candidate. The bound is
derived by removing distinct candidates from the remaining set. -/
namespace DynamicLexBFS.PaperStoredSearchWork
open History Completion IndexedCost

def weight (succ pred : Nat → List Nat) (v : Nat) := (succ v).length+(pred v).length+1

def work (succ pred : Nat → List Nat) (r : Nat) : Nat → Nat → LeafMachine.State Nat → Nat
  | 0,_,_ => 1
  | fuel+1,time,state =>
    match (IndexedFront.peek state.base.partition).1 with
    | none => 1
    | some (source,v) =>
      if (IndexedReach.test pred r state.visited v).1 then
        weight succ pred v+work succ pred r fuel (time+1) (LeafMachine.advance succ state source v time).1
      else weight succ pred v

theorem positive (succ pred : Nat → List Nat) (r fuel time : Nat) (state : LeafMachine.State Nat) :
    1≤work succ pred r fuel time state := by
  cases fuel with
  | zero => exact Nat.le_refl _
  | succ fuel =>
    simp only [work]
    split
    · exact Nat.le_refl _
    · split <;> dsimp only [weight] <;> omega

theorem mass_formula (succ pred : Nat → List Nat) (xs : List Nat) :
    mass (weight succ pred) xs=mass (fun v => (succ v).length) xs+mass (fun v => (pred v).length) xs+xs.length := by
  induction xs with
  | nil => rfl
  | cons v vs ih => simp only [mass,weight,ih,List.length_cons];omega

theorem bound (E : Nat → Nat → Bool) (succ pred : Nat → List Nat) (r : Nat)
    (V seen : List Nat) (fuel time : Nat) (h : Tree Nat) (state : LeafMachine.State Nat)
    (ha : ∀ v w,w∈succ v ↔ E v w=true) (hn : ∀ v,(succ v).Nodup)
    (hp : ∀ v p,p∈pred v ↔ E p v=true) (ready : Ready E r V seen h) (hm : LeafMachine.Model state seen h) :
    work succ pred r fuel time state≤mass (weight succ pred) (remaining V seen)+1 := by
  induction fuel generalizing time state seen h with
  | zero => simp only [work];omega
  | succ fuel ih =>
    cases front : (IndexedFront.peek state.base.partition).1 with
    | none => simp only [work,front];omega
    | some pair =>
      rcases pair with ⟨source,v⟩
      have projected := LeafMachine.model_project state seen h hm
      have hfront := IndexedCompletion.model_front (StoredMachine.project (LeafMachine.project state)) seen h source v projected.1 front
      have hv := ((ready_front E r V seen h ready v).mp hfront).1
      have reach := IndexedReach.test_correct_cost E pred r state.visited seen v (hp v)
        (IndexedCompletion.model_seen (StoredMachine.project (LeafMachine.project state)) seen h projected.1)
      by_cases reached : (IndexedReach.test pred r state.visited v).1=true
      · have advanced := LeafMachine.advance_correct_cost E succ state seen h source v time hm front (ha v) (hn v)
        have nextReady := ready_step E r V seen h ready v time hfront (reach.1.mp reached)
        have tail := ih (seen:=seen++[v]) (time:=time+1) (h:=History.step E v time h)
          (state:=(LeafMachine.advance succ state source v time).1) nextReady advanced.1
        have removed := remove_mass (weight succ pred) (remaining V seen) v hv
        rw [←remaining_next] at removed
        simp only [work,front,ite_eq_left reached]
        omega
      · have member := member_mass (weight succ pred) (remaining V seen) v hv
        simp only [work,front,ite_eq_right reached]
        omega

end DynamicLexBFS.PaperStoredSearchWork

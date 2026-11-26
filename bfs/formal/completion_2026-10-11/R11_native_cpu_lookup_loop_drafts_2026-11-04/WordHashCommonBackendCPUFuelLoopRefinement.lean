module
public import WordHashCommonBackendCPUFuelLoop

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUFuelLoopRefinement

theorem refines {State Reference : Type}
    (step : State → (State × Bool) × Nat) (measure : State → Nat)
    (decreases : ∀ state, ¬(step state).1.2=true → measure (step state).1.1<measure state)
    (more : Reference → Bool) (next finish : Reference → Reference) (visits : Reference → Nat)
    (relation : State → Reference → Prop) (budget : Nat)
    (one : ∀ state reference, relation state reference →
      relation (step state).1.1 (if more reference then next reference else reference) ∧
      (step state).1.2= !more reference ∧ (step state).2≤budget)
    (finish_equation : ∀ reference, finish reference=if more reference then finish (next reference) else reference)
    (visits_equation : ∀ reference, visits reference=if more reference then 1+visits (next reference) else 1)
    (state : State) (reference : Reference) (represented : relation state reference) :
    relation (WordHashCommonBackendCPUFuelLoop.run step measure decreases state).1 (finish reference) ∧
    (WordHashCommonBackendCPUFuelLoop.run step measure decreases state).2≤budget*visits reference := by
  generalize bound : measure state=n
  induction n using Nat.strongRecOn generalizing state reference with
  | ind n ih =>
    subst n
    have actual:=one state reference represented
    rw [WordHashCommonBackendCPUFuelLoop.equation,finish_equation reference,visits_equation reference]
    dsimp only
    cases choice : more reference with
    | false =>
      have stopped : (step state).1.2=true := actual.2.1.trans (by rw [choice];rfl)
      simp only [stopped,ite_true,Bool.false_eq_true,ite_false,Nat.mul_one]
      exact ⟨by simpa only [choice,Bool.false_eq_true,ite_false] using actual.1,actual.2.2⟩
    | true =>
      have running : (step state).1.2=false := actual.2.1.trans (by rw [choice];rfl)
      have continued : relation (step state).1.1 (next reference) := by simpa only [choice,ite_true] using actual.1
      have decreased:=decreases state (by rw [running];decide)
      have returned:=ih _ decreased (step state).1.1 (next reference) continued rfl
      simp only [running,Bool.false_eq_true,ite_false,ite_true]
      refine ⟨returned.1,?_⟩
      rw [Nat.mul_add,Nat.mul_one]
      exact Nat.add_le_add actual.2.2 returned.2

end DynamicLexBFS.WordHashCommonBackendCPUFuelLoopRefinement

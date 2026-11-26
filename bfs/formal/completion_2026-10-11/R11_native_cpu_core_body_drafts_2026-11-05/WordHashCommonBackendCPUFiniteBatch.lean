module
public import WordHashCommonBackendCPUConditional

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUFiniteBatch

def run {S : Type} {P : S→Prop} (check : S→S×Bool) (checked : ∀ state,P state→P (check state).1)
    (move : (state : S)→P state→S) (moved : ∀ state valid,P (move state valid)) : Nat→(state : S)→P state→S
  | 0,state,_ => state
  | remaining+1,state,valid =>
    let next:=check state
    let ready:=checked state valid
    if next.2 then next.1 else run check checked move moved remaining (move next.1 ready) (moved next.1 ready)

def cost {S : Type} {P : S→Prop} (check : S→S×Bool) (checked : ∀ state,P state→P (check state).1)
    (move : (state : S)→P state→S) (moved : ∀ state valid,P (move state valid))
    (checkCost : S→Nat) (moveCost : (state : S)→P state→Nat) : Nat→(state : S)→P state→Nat
  | 0,_,_ => 0
  | remaining+1,state,valid =>
    let next:=check state
    let ready:=checked state valid
    checkCost state+(if next.2 then 0 else moveCost next.1 ready+
      cost check checked move moved checkCost moveCost remaining (move next.1 ready) (moved next.1 ready))

theorem run_zero {S : Type} {P : S→Prop} (check : S→S×Bool) (checked : ∀ state,P state→P (check state).1)
    (move : (state : S)→P state→S) (moved : ∀ state valid,P (move state valid)) (state : S) (valid : P state) :
    run check checked move moved 0 state valid=state := rfl

theorem run_succ {S : Type} {P : S→Prop} (check : S→S×Bool) (checked : ∀ state,P state→P (check state).1)
    (move : (state : S)→P state→S) (moved : ∀ state valid,P (move state valid)) (remaining : Nat) (state : S) (valid : P state) :
    run check checked move moved (remaining+1) state valid=
      let next:=check state
      let ready:=checked state valid
      if next.2 then next.1 else run check checked move moved remaining (move next.1 ready) (moved next.1 ready) := by rw [run]

theorem cost_zero {S : Type} {P : S→Prop} (check : S→S×Bool) (checked : ∀ state,P state→P (check state).1)
    (move : (state : S)→P state→S) (moved : ∀ state valid,P (move state valid))
    (checkCost : S→Nat) (moveCost : (state : S)→P state→Nat) (state : S) (valid : P state) :
    cost check checked move moved checkCost moveCost 0 state valid=0 := rfl

theorem cost_succ {S : Type} {P : S→Prop} (check : S→S×Bool) (checked : ∀ state,P state→P (check state).1)
    (move : (state : S)→P state→S) (moved : ∀ state valid,P (move state valid))
    (checkCost : S→Nat) (moveCost : (state : S)→P state→Nat) (remaining : Nat) (state : S) (valid : P state) :
    cost check checked move moved checkCost moveCost (remaining+1) state valid=
      let next:=check state
      let ready:=checked state valid
      checkCost state+(if next.2 then 0 else moveCost next.1 ready+
        cost check checked move moved checkCost moveCost remaining (move next.1 ready) (moved next.1 ready)) := by rw [cost]

theorem unique {S : Type} {P : S→Prop} (check : S→S×Bool) (checked : ∀ state,P state→P (check state).1)
    (move : (state : S)→P state→S) (moved : ∀ state valid,P (move state valid))
    (candidate : Nat→(state : S)→P state→S) (zero : ∀ state valid,candidate 0 state valid=state)
    (succ : ∀ n state valid,candidate (n+1) state valid=
      let next:=check state
      let ready:=checked state valid
      if next.2 then next.1 else candidate n (move next.1 ready) (moved next.1 ready)) :
    candidate=run check checked move moved := by
  have pointwise : ∀ n state valid,candidate n state valid=run check checked move moved n state valid := by
    intro n
    induction n with
    | zero => intro state valid;rw [zero,run_zero]
    | succ n ih =>
      intro state valid
      rw [succ,run_succ]
      dsimp only
      split
      · rfl
      · exact ih _ _
  funext n state valid
  exact pointwise n state valid

theorem refines {S I R : Type} {P : S→Prop} (relation : S→I→R→Prop)
    (check : S→S×Bool) (checked : ∀ state,P state→P (check state).1)
    (move : (state : S)→P state→S) (moved : ∀ state valid,P (move state valid))
    (checkCost : S→Nat) (moveCost : (state : S)→P state→Nat)
    (empty : R→Bool) (afterInput : I→R→I) (afterState : I→R→R) (checkBound : Nat) (moveBound : I→R→Nat)
    (saved : Nat→I→R→I) (target : Nat→I→R→R) (budget : Nat→I→R→Nat)
    (savedZero : ∀ input physical,saved 0 input physical=input)
    (targetZero : ∀ input physical,target 0 input physical=physical)
    (budgetZero : ∀ input physical,budget 0 input physical=0)
    (savedSucc : ∀ n input physical,saved (n+1) input physical=
      if empty physical then input else saved n (afterInput input physical) (afterState input physical))
    (targetSucc : ∀ n input physical,target (n+1) input physical=
      if empty physical then physical else target n (afterInput input physical) (afterState input physical))
    (budgetSucc : ∀ n input physical,budget (n+1) input physical=checkBound+
      (if empty physical then 0 else moveBound input physical+budget n (afterInput input physical) (afterState input physical)))
    (checkCorrect : ∀ state (_valid : P state) input physical,relation state input physical→
      relation (check state).1 input physical ∧ (check state).2=empty physical ∧ checkCost state≤checkBound)
    (moveCorrect : ∀ state (valid : P state) input physical,relation state input physical→
      relation (move state valid) (afterInput input physical) (afterState input physical) ∧ moveCost state valid≤moveBound input physical) :
    ∀ n state valid input physical,relation state input physical→
      relation (run check checked move moved n state valid) (saved n input physical) (target n input physical) ∧
      cost check checked move moved checkCost moveCost n state valid≤budget n input physical := by
  intro n
  induction n with
  | zero =>
    intro state valid input physical initial
    simpa only [run_zero,cost_zero,savedZero,targetZero,budgetZero] using And.intro initial (Nat.le_refl 0)
  | succ n ih =>
    intro state valid input physical initial
    have first:=checkCorrect state valid input physical initial
    have second:=moveCorrect (check state).1 (checked state valid) input physical first.1
    have rest:=ih (move (check state).1 (checked state valid)) (moved (check state).1 (checked state valid))
      (afterInput input physical) (afterState input physical) second.1
    have selected:=WordHashCommonBackendCPUConditional.compose relation (check state).2 (empty physical)
      (check state).1 (run check checked move moved n (move (check state).1 (checked state valid)) (moved (check state).1 (checked state valid)))
      input (saved n (afterInput input physical) (afterState input physical))
      physical (target n (afterInput input physical) (afterState input physical))
      (checkCost state) 0 (moveCost (check state).1 (checked state valid)+
        cost check checked move moved checkCost moveCost n (move (check state).1 (checked state valid)) (moved (check state).1 (checked state valid)))
      checkBound 0 (moveBound input physical+budget n (afterInput input physical) (afterState input physical))
      first.2.1 first.1 rest.1 first.2.2 (Nat.le_refl 0) (Nat.add_le_add second.2 rest.2)
    simpa only [run_succ,cost_succ,savedSucc,targetSucc,budgetSucc] using selected

end DynamicLexBFS.WordHashCommonBackendCPUFiniteBatch

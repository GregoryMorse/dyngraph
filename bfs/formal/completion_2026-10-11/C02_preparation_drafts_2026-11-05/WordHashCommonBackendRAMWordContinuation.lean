module
public import WordHashCommonBackendRAMProducerProgram

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMWordContinuation
open WordHashCommonBackendRAMWordTransfer (Program profile run)
open WordHashCommonBackendRAMOutputMachine (State)

-- C02-B/B2: fixed-code continuations for the existing word program.
def bind {dataWidth : Nat} : Program dataWidth→Program dataWidth→Program dataWidth→Program dataWidth
  | .stop flag,yes,no => if flag then yes else no
  | .cpu instructions next,yes,no => .cpu instructions (bind next yes no)
  | .atom instruction next,yes,no => .atom instruction (bind next yes no)
  | .moveOutput target field next,yes,no => .moveOutput target field (bind next yes no)
  | .branch comparison left right first second,yes,no =>
    .branch comparison left right (bind first yes no) (bind second yes no)

theorem positive (dataWidth : Nat) (instructions : Program dataWidth) (state : State dataWidth) :
    1≤(profile instructions state).2 := by
  induction instructions generalizing state with
  | stop flag => exact Nat.le_refl 1
  | cpu instructions next ih => exact Nat.le_trans (ih _) (Nat.le_add_left _ _)
  | atom instruction next ih => exact Nat.le_trans (ih _) (Nat.le_add_left _ _)
  | moveOutput target field next ih => exact Nat.le_trans (ih _) (Nat.le_add_left _ _)
  | branch comparison left right first second ihf ihs =>
    simp only [profile]
    split
    · exact Nat.le_trans (ihf _) (Nat.le_add_left _ _)
    · exact Nat.le_trans (ihs _) (Nat.le_add_left _ _)

theorem bind_profile (dataWidth : Nat) (instructions yes no : Program dataWidth) (state : State dataWidth) :
    profile (bind instructions yes no) state=
      let before:=profile instructions state
      let tail:=if before.1.2 then profile yes before.1.1 else profile no before.1.1
      (tail.1,before.2-1+tail.2) := by
  have scalar (first middle tail : Nat) (one : 1≤middle) :
      first+(middle-1+tail)=(first+middle)-1+tail := by omega
  induction instructions generalizing state with
  | stop flag =>
    cases flag <;> simp only [bind,profile,Bool.false_eq_true,ite_false,ite_true,Nat.sub_self,Nat.zero_add]
  | cpu instructions next ih =>
    rw [bind,profile,ih]
    simp only [profile]
    apply Prod.ext
    · rfl
    · exact scalar _ _ _ (positive dataWidth next _)
  | atom instruction next ih =>
    rw [bind,profile,ih]
    simp only [profile]
    apply Prod.ext
    · rfl
    · exact scalar _ _ _ (positive dataWidth next _)
  | moveOutput target field next ih =>
    rw [bind,profile,ih]
    simp only [profile]
    apply Prod.ext
    · rfl
    · exact scalar _ _ _ (positive dataWidth next _)
  | branch comparison left right first second ihf ihs =>
    simp only [bind,profile]
    split
    · rw [ihf]
      dsimp only
      apply Prod.ext
      · rfl
      · exact scalar _ _ _ (positive dataWidth first state)
    · rw [ihs]
      dsimp only
      apply Prod.ext
      · rfl
      · exact scalar _ _ _ (positive dataWidth second state)

theorem bind_run (dataWidth : Nat) (instructions yes no : Program dataWidth) (state : State dataWidth) :
    run (bind instructions yes no) state=
      let before:=run instructions state
      if before.2 then run yes before.1 else run no before.1 := by
  have measured:=congrArg Prod.fst (bind_profile dataWidth instructions yes no state)
  cases flag : (run instructions state).2 <;>
    simpa only [WordHashCommonBackendRAMWordTransfer.erasure,flag,Bool.false_eq_true,ite_false,ite_true] using measured

end DynamicLexBFS.WordHashCommonBackendRAMWordContinuation

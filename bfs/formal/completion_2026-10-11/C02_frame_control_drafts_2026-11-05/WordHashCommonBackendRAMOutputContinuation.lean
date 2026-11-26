module
public import WordHashCommonBackendRAMOutputProgram

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMOutputContinuation
open WordHashCommonBackendRAMOutputMachine (State)
open WordHashCommonBackendRAMOutputProgram (Code run profile)

-- Substitute finite continuations for terminal labels before execution.
-- Payload words stay in the output registers; execution does not decode Option.
def splice {dataWidth : Nat} : Code dataWidth→Code dataWidth→Code dataWidth→Code dataWidth
  | .stop flag,yes,no => if flag then yes else no
  | .cpu program next,yes,no => .cpu program (splice next yes no)
  | .atom instruction next,yes,no => .atom instruction (splice next yes no)
  | .branch comparison left right first second,yes,no =>
    .branch comparison left right (splice first yes no) (splice second yes no)

theorem splice_run (dataWidth : Nat) (code yes no : Code dataWidth) (state : State dataWidth) :
    run (splice code yes no) state=
      let first:=run code state
      if first.2 then run yes first.1 else run no first.1 := by
  induction code generalizing state with
  | stop flag => cases flag <;> rfl
  | cpu program next ih => exact ih _
  | atom instruction next ih => exact ih _
  | branch comparison left right first second ihf ihs =>
    simp only [splice,run]
    split <;> simp only [ihf,ihs]

theorem splice_profile (dataWidth : Nat) (code yes no : Code dataWidth) (state : State dataWidth) :
    profile (splice code yes no) state=
      let first:=profile code state
      let tail:=if first.1.2 then profile yes first.1.1 else profile no first.1.1
      (tail.1,first.2-1+tail.2) := by
  induction code generalizing state with
  | stop flag =>
    cases flag <;> simp only [splice,profile,Bool.false_eq_true,ite_false,ite_true,Nat.sub_self,Nat.zero_add]
  | cpu program next ih =>
    rw [splice,profile,ih]
    have positive:=WordHashCommonBackendRAMOutputProgram.positive dataWidth next
      {state with cpu:=(WordHashCommonBackendCPUTarget.execute program state.cpu).1}
    simp only [profile]
    apply Prod.ext
    · rfl
    · have scalar (first middle tail : Nat) (one : 1≤middle) :
          first+(middle-1+tail)=(first+middle)-1+tail := by omega
      exact scalar _ _ _ positive
  | atom instruction next ih =>
    rw [splice,profile,ih]
    have positive:=WordHashCommonBackendRAMOutputProgram.positive dataWidth next
      (WordHashCommonBackendRAMOutputMachine.atom instruction state)
    simp only [profile]
    apply Prod.ext
    · rfl
    · have scalar (first middle tail : Nat) (one : 1≤middle) :
          first+(middle-1+tail)=(first+middle)-1+tail := by omega
      exact scalar _ _ _ positive
  | branch comparison left right first second ihf ihs =>
    simp only [splice,profile]
    split
    · rw [ihf]
      have positive:=WordHashCommonBackendRAMOutputProgram.positive dataWidth first state
      dsimp only
      apply Prod.ext
      · rfl
      · omega
    · rw [ihs]
      have positive:=WordHashCommonBackendRAMOutputProgram.positive dataWidth second state
      dsimp only
      apply Prod.ext
      · rfl
      · omega

def appendCPU {dataWidth : Nat} (code : Code dataWidth) (after : WordHashCommonBackendCPUTarget.Program dataWidth) : Code dataWidth :=
  splice code (.cpu after (.stop true)) (.cpu after (.stop false))

theorem append_run (dataWidth : Nat) (code : Code dataWidth) (after : WordHashCommonBackendCPUTarget.Program dataWidth)
    (state : State dataWidth) : run (appendCPU code after) state=
      let first:=run code state
      ({first.1 with cpu:=WordHashCommonBackendCPUTargetRuntime.run after first.1.cpu},first.2) := by
  rw [appendCPU,splice_run]
  cases selected : (run code state).2 <;> simp only [selected,Bool.false_eq_true,ite_false,ite_true,run]

theorem append_profile (dataWidth : Nat) (code : Code dataWidth) (after : WordHashCommonBackendCPUTarget.Program dataWidth)
    (state : State dataWidth) : profile (appendCPU code after) state=
      let first:=profile code state
      let moved:=WordHashCommonBackendCPUTarget.execute after first.1.1.cpu
      (({first.1.1 with cpu:=moved.1},first.1.2),first.2+moved.2) := by
  rw [appendCPU,splice_profile]
  have positive:=WordHashCommonBackendRAMOutputProgram.positive dataWidth code state
  cases selected : (profile code state).1.2 <;>
    simp only [selected,Bool.false_eq_true,ite_false,ite_true,profile] <;>
    apply Prod.ext
  · rfl
  · omega
  · rfl
  · omega

end DynamicLexBFS.WordHashCommonBackendRAMOutputContinuation

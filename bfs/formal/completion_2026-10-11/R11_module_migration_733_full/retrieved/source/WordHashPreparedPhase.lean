module
public import WordHashPreparationCatalog
public import WordHashPhysicalLoopCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPreparedPhase
open WordHashLookupPacket
open WordHashInteriorUnlinkCost (Instruction)
open WordHashStackPrimitive (Machine initial atom)
open WordHashPhysicalStack (State)

-- Follow the actual phases. Only the word-block phase invokes compilation;
-- other phases retain their explicit fixed control/action units.
def tickProfile {width : Nat} : Instruction → Nat → Machine width → Machine width × Nat
  | .wordCode code,6,state =>
    let called:=WordHashSourcePreparation.wordProgram code state.core.store
    ({state with core:={state.core with store:=called.1}},called.2+64)
  | instruction,phase,state => (WordHashStackPhase.tick instruction phase state,64)

theorem tick_erasure {width : Nat} (instruction : Instruction) (phase : Nat) (state : Machine width) :
    (tickProfile instruction phase state).1=WordHashStackPhase.tick instruction phase state := by
  cases instruction with
  | wordCode code =>
    by_cases hp : phase=6
    · subst phase
      simp only [tickProfile,WordHashSourcePreparation.word_erasure,WordHashStackPhase.tick,atom]
    · unfold tickProfile
      split
      · contradiction
      · rfl
  | push | pop | rememberCursor | write | decrementFuel => rfl

def profile {width : Nat} (base : Nat) (instruction : Instruction)
    (phase : Word width) (state : Machine width) : Machine width × Nat :=
  if phase.val=0 then (state,4)
  else if WordHashStackPhase.halt base instruction phase.val state then (state,64)
  else
    let first:=tickProfile instruction phase.val state
    let tail:=profile base instruction (word width (phase.val-1)) first.1
    (tail.1,first.2+tail.2)
termination_by phase.val
decreasing_by
  rw [word_value width _ (by have hp:=phase.isLt;omega)]
  omega

theorem profile_erasure {width : Nat} (base : Nat) (instruction : Instruction)
    (phase : Word width) (state : Machine width) :
    (profile base instruction phase state).1=WordHashStackPhase.run base instruction phase state := by
  rw [profile,WordHashStackPhase.run]
  split
  · rfl
  · split
    · rfl
    · simp only [tick_erasure]
      exact profile_erasure base instruction _ _
termination_by phase.val
decreasing_by
  rw [word_value width _ (by have hp:=phase.isLt;omega)]
  omega

theorem profile_zero {width : Nat} (base : Nat) (instruction : Instruction) (state : Machine width) :
    profile base instruction (word width 0) state=(state,4) := by
  rw [profile,word_value width 0 (Nat.two_pow_pos width)]
  rfl

theorem profile_succ {width : Nat} (base : Nat) (instruction : Instruction) (n : Nat)
    (hn : n+1<2^width) (state : Machine width) :
    profile base instruction (word width (n+1)) state=
      if WordHashStackPhase.halt base instruction (n+1) state then (state,64)
      else let first:=tickProfile instruction (n+1) state
           let tail:=profile base instruction (word width n) first.1
           (tail.1,first.2+tail.2) := by
  rw [profile,word_value width (n+1) hn]
  rw [ite_eq_right (by omega),Nat.add_sub_cancel]

def wordProfile {width : Nat} (base : Nat) (code : WordHashWordProgram.Code) (state : State width) : State width × Nat :=
  if 6<2^width then
    let called:=profile base (.wordCode code) (word width 6) (initial state)
    (called.1.core,called.2+6)
  else
    let called:=WordHashSourcePreparation.wordProgram code state.store
    ({state with store:=called.1},called.2+16)

theorem word_erasure {width : Nat} (base : Nat) (code : WordHashWordProgram.Code) (state : State width) :
    (wordProfile base code state).1=WordHashPhysicalStack.execute base (.wordCode code) state := by
  simp only [wordProfile,WordHashPhysicalStack.execute,WordHashStackPhase.execute]
  split
  · simp only [profile_erasure]
  · simp only [WordHashSourcePreparation.word_erasure,WordHashCompiledDispatch.word_erasure,
      WordHashStackPrimitive.execute_erasure,WordHashPhysicalStack.directExecute]

theorem word_work {width : Nat} (base : Nat) (code : WordHashWordProgram.Code) (state : State width)
    (hw : 6<2^width) : (wordProfile base code state).2≤
      WordHashPreparationShape.wordSourceOverhead code+64*WordHashWordProgram.bound code+394 := by
  have hc:=WordHashPreparationShape.word_fixed_source_charge code state.store
  have hb:=Nat.mul_le_mul_left 64 (WordHashInteriorStore.work_bound code state.store)
  simp (disch:=omega) only [wordProfile,hw,ite_true,profile_succ,profile_zero,Nat.reduceAdd,
    WordHashStackPhase.halt,tickProfile,initial,Bool.false_eq_true,ite_false]
  omega

def kernelProfile {width : Nat} (base : Nat) (entry : WordHashBankFootprint.Kernel) (state : State width) : State width × Nat :=
  let called:=wordProfile base (WordHashBankFootprint.code entry) state
  (called.1,called.2+2)

theorem kernel_erasure {width : Nat} (base : Nat) (entry : WordHashBankFootprint.Kernel) (state : State width) :
    (kernelProfile base entry state).1=WordHashUnlinkMachine.kernel base entry state := by
  simp only [kernelProfile,word_erasure,WordHashUnlinkMachine.kernel]

def kernelBudget : Nat := WordHashPreparationCatalog.bankBudget+64*WordHashPhysicalLoopCost.bankBudget+396

-- The put path also executes these two fixed caller bodies. Their full
-- source-preparation costs must enter the enclosing uniform envelope.
def transportBudget : Nat :=
  (WordHashPreparationShape.callerSourceOverhead WordHashCallerIR.saveCode+64*WordHashCallerIR.bound WordHashCallerIR.saveCode+2)+
  (WordHashPreparationShape.callerSourceOverhead WordHashCallerIR.restoreCode+64*WordHashCallerIR.bound WordHashCallerIR.restoreCode+2)

theorem kernel_work {width : Nat} (base : Nat) (entry : WordHashBankFootprint.Kernel) (state : State width)
    (hw : 6<2^width) : (kernelProfile base entry state).2≤kernelBudget := by
  have hc:=WordHashPreparationCatalog.kernel_prepared_charge entry state.store
  have hb:=WordHashInteriorStore.work_bound (WordHashBankFootprint.code entry) state.store
  have hm:=Nat.mul_le_mul_left 64 (Nat.le_trans hb (WordHashPhysicalLoopCost.kernel_budget entry))
  simp (disch:=omega) only [kernelProfile,wordProfile,hw,ite_true,profile_succ,profile_zero,Nat.reduceAdd,
    WordHashStackPhase.halt,tickProfile,initial,Bool.false_eq_true,ite_false]
  unfold kernelBudget
  omega

-- The retained fixed stack-list observers contain no hidden word invocation.
theorem nonword_input_lists :
    WordHashPhysicalStack.codeOnly WordHashInteriorUnlinkCost.pushCode ∧
    WordHashPhysicalStack.codeOnly WordHashInteriorUnlinkCost.popCode ∧
    WordHashPhysicalStack.codeOnly WordHashInteriorUnlinkCost.backCode ∧
    WordHashPhysicalStack.codeOnly WordHashInteriorUnlinkCost.restoreCode ∧
    WordHashPhysicalStack.codeOnly WordHashInteriorKernelCost.overwriteInputsCode ∧
    WordHashPhysicalStack.codeOnly WordHashInteriorKernelCost.putInputsCode ∧
    WordHashPhysicalStack.codeOnly WordHashInteriorKernelCost.rootPushCode ∧
    WordHashPhysicalStack.codeOnly WordHashInteriorKernelCost.headCode ∧
    WordHashPhysicalStack.codeOnly WordHashInteriorEraseCost.originalCode := by
  repeat constructor

end DynamicLexBFS.WordHashPreparedPhase

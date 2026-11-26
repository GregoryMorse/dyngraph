module
public import WordHashCommonBackendCPUOwnedLoadSetup
public import WordHashCommonBackendOwnedTransferWords

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedTransferWords
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

def run (dataWidth : Nat) (state : Live dataWidth) : Live dataWidth :=
  WordHashCommonBackendCPUCoreCallback.run dataWidth (.kernel .recordLoad) (WordHashCommonBackendCPUCoreCallback.run dataWidth .cursor state)

def profile (dataWidth : Nat) (state : Live dataWidth) : Live dataWidth × Nat :=
  (run dataWidth state,(WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.callback .cursor)) state.val).2+
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.callback (.kernel .recordLoad)))
      (WordHashCommonBackendCPUCoreCallback.run dataWidth .cursor state).val).2)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth state) input (WordHashCommonBackendOwnedTransferWords.reference base physical) ∧
      (profile dataWidth state).2≤2*WordHashCommonROMNativeCall.allowance+110 := by
  obtain ⟨middle,b,c,k,s,first⟩:=WordHashCommonBackendCPUFrameLeaves.callback_correct_cost dataWidth .cursor state view physical.core bank control.1 cache
  have cursorReference (target : WordHashPhysicalStack.State dataWidth) : WordHashCommonBackendCPUCoreCallback.expected .cursor target=
      WordHashPhysicalStack.execute base.val (.wordCode WordHashInteriorControlCost.cursorCode) target := by
    as_aux_lemma =>
      unfold WordHashCommonBackendCPUCoreCallback.expected
      rw [WordHashCommonBackendOwnedTransferWords.cursor_store,WordHashPhysicalStack.execute_eq_direct]
      rfl
  rw [cursorReference physical.core] at c
  obtain ⟨following,fb,fc,fk,fs,second⟩:=WordHashCommonBackendCPUFrameLeaves.callback_correct_cost dataWidth (.kernel .recordLoad)
    (WordHashCommonBackendCPUCoreCallback.run dataWidth .cursor state) middle _ b c k
  rw [WordHashCommonBackendCPUCoreCallback.kernel_result dataWidth base] at fc
  change WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashCommonBackendOwnedTransferWords.reference base physical).core at fc
  have result:=WordHashCommonBackendCPUOwnedFrames.lift dataWidth (run dataWidth state) view following input physical _ control owned fb fc fk (fs.trans s)
  have scalar (a b allowance : Nat) (ha : a≤allowance+55) (hb : b≤allowance+55) : a+b≤2*allowance+110 := by as_aux_lemma => omega
  exact ⟨result,scalar _ _ _ first second⟩

theorem valid_after (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth state) := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth (WordHashLookupPacket.word dataWidth 0) state view input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ input _ actual.1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedTransferWords

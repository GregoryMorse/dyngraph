module
public import WordHashCommonBackendPreparation

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendUnlinkEdges
open WordHashLookupPacket (Word)
open WordHashCommonBackendMachine (State Program execute)
open WordHashCommonBackendCore (CoreRep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashInteriorKernelCost (rootPushCode headCode)
open WordHashInteriorUnlinkCost (popCode)

theorem root_supported : WordHashPhysicalStack.codeOnly rootPushCode := by repeat' constructor
theorem head_supported : WordHashPhysicalStack.codeOnly headCode := by repeat' constructor

def entryProgram (dataWidth : Nat) (base : Word dataWidth) : Program dataWidth :=
  .sequence (WordHashCommonBackendStackLists.compile dataWidth base rootPushCode root_supported)
    (WordHashCommonBackendPreparation.program dataWidth false)

def prefixExpected {dataWidth : Nat} (base : Word dataWidth) (physical : WordHashPhysicalStack.State dataWidth) :
    WordHashPhysicalStack.State dataWidth :=
  WordHashPhysicalKernels.prepareUnlink base.val (WordHashPhysicalStack.run base.val rootPushCode physical)

theorem prefix_refines (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state physical) (cache : Cache dataWidth state)
    (hword : 7<2^dataWidth) :
    CoreRep dataWidth (execute (entryProgram dataWidth base) state).1 (prefixExpected base physical) ∧
    Cache dataWidth (execute (entryProgram dataWidth base) state).1 ∧
    (execute (entryProgram dataWidth base) state).2≤WordHashCommonROMNativeCall.allowance+240 := by
  have hr:=WordHashCommonBackendCore.list_refines dataWidth base rootPushCode root_supported state physical h cache
  have hp:=WordHashCommonBackendPreparation.program_refines dataWidth base false _ _ hr.1 hr.2 hword
  have hc:=WordHashCommonBackendStackLists.compile_count dataWidth base rootPushCode root_supported state
  change (execute (WordHashCommonBackendStackLists.compile dataWidth base rootPushCode root_supported) state).2≤224 at hc
  refine ⟨?_,?_,?_⟩
  · rw [entryProgram,WordHashCommonBackendMachine.sequence_state];exact hp.1
  · rw [entryProgram,WordHashCommonBackendMachine.sequence_state];exact hp.2.1
  · rw [entryProgram,WordHashCommonBackendMachine.sequence_count]
    have hf:=hp.2.2
    simp only [Bool.false_eq_true,ite_false] at hf
    omega

def suffix (dataWidth : Nat) (base : Word dataWidth) : Program dataWidth :=
  .sequence (WordHashCommonBackendStackLists.compile dataWidth base popCode WordHashCommonBackendUnlinkLocal.pop_supported)
    (.sequence (WordHashCommonBackendStackLists.compile dataWidth base headCode head_supported) (.callback (.kernel .headWrite)))

def suffixExpected {dataWidth : Nat} (base : Word dataWidth) (physical : WordHashPhysicalStack.State dataWidth) :
    WordHashPhysicalStack.State dataWidth :=
  WordHashPhysicalLoops.kernelRaw base.val .headWrite
    (WordHashPhysicalStack.run base.val headCode (WordHashPhysicalStack.run base.val popCode physical))

theorem suffix_refines (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state physical) (cache : Cache dataWidth state) :
    CoreRep dataWidth (execute (suffix dataWidth base) state).1 (suffixExpected base physical) ∧
    Cache dataWidth (execute (suffix dataWidth base) state).1 ∧
    (execute (suffix dataWidth base) state).2≤WordHashCommonROMNativeCall.allowance+392 := by
  have hp:=WordHashCommonBackendCore.list_refines dataWidth base popCode WordHashCommonBackendUnlinkLocal.pop_supported state physical h cache
  have hh:=WordHashCommonBackendCore.list_refines dataWidth base headCode head_supported _ _ hp.1 hp.2
  have hw:=WordHashCommonBackendLookupStep.kernel_refines dataWidth base .headWrite _ _ hh.1 hh.2
  have hc:=WordHashCommonBackendStackLists.compile_count dataWidth base popCode WordHashCommonBackendUnlinkLocal.pop_supported state
  have ht:=WordHashCommonBackendStackLists.compile_count dataWidth base headCode head_supported
    (execute (WordHashCommonBackendStackLists.compile dataWidth base popCode WordHashCommonBackendUnlinkLocal.pop_supported) state).1
  change (execute (WordHashCommonBackendStackLists.compile dataWidth base popCode WordHashCommonBackendUnlinkLocal.pop_supported) state).2≤224 at hc
  change (execute (WordHashCommonBackendStackLists.compile dataWidth base headCode head_supported) _).2≤168 at ht
  refine ⟨?_,?_,?_⟩
  · rw [suffix,WordHashCommonBackendMachine.sequence_state,WordHashCommonBackendMachine.sequence_state];exact hw.1
  · rw [suffix,WordHashCommonBackendMachine.sequence_state,WordHashCommonBackendMachine.sequence_state];exact hw.2.1
  · rw [suffix,WordHashCommonBackendMachine.sequence_count,WordHashCommonBackendMachine.sequence_count]
    have hf:=hw.2.2
    omega

end DynamicLexBFS.WordHashCommonBackendUnlinkEdges

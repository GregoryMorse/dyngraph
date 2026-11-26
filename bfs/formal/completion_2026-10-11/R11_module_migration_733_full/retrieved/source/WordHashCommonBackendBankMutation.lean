module
public import WordHashCommonBackendBankGuard
public import WordHashCommonBackendBankFixed

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendBankMutation
open WordHashLookupPacket (Word)
open WordHashCommonBackendBankState (Live)
open WordHashCommonBackendCore (CoreRep)
open WordHashInteriorUnlinkCost (Instruction)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance WordHashCommonBackendLookup.factor

theorem list_ready (dataWidth : Nat) (base : Word dataWidth) (code : List Instruction)
    (supported : WordHashPhysicalStack.codeOnly code) (state : Live dataWidth) :
    WordHashCommonBackendCore.Ready dataWidth
      (WordHashCommonBackendMachine.execute (WordHashCommonBackendStackLists.compile dataWidth base code supported) state.val.backend).1 := by
  obtain ⟨cache,physical,h⟩:=WordHashCommonBackendBankState.backend_ready state
  have hp:=WordHashCommonBackendCore.list_refines dataWidth base code supported state.val.backend physical h cache
  exact ⟨hp.2,WordHashPhysicalStack.run base.val code physical,hp.1⟩

def runList (dataWidth : Nat) (base : Word dataWidth) (code : List Instruction)
    (supported : WordHashPhysicalStack.codeOnly code) (state : Live dataWidth) : Live dataWidth × Nat :=
  WordHashCommonBackendBankState.lift dataWidth state
    (WordHashCommonBackendMachine.execute (WordHashCommonBackendStackLists.compile dataWidth base code supported) state.val.backend)
    (list_ready dataWidth base code supported state)

theorem list_refines (dataWidth : Nat) (base : Word dataWidth) (code : List Instruction)
    (supported : WordHashPhysicalStack.codeOnly code) (state : Live dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.val.backend physical) :
    CoreRep dataWidth (runList dataWidth base code supported state).1.val.backend (WordHashPhysicalStack.run base.val code physical) ∧
    (runList dataWidth base code supported state).2≤56*code.length := by
  have hp:=WordHashCommonBackendCore.list_refines dataWidth base code supported state.val.backend physical h state.property.1
  have hc:=WordHashCommonBackendStackLists.compile_count dataWidth base code supported state.val.backend
  exact WordHashCommonBackendBankState.lift_correct_count dataWidth state _ _ _ hp.1 _ hc

theorem overwrite_supported : WordHashPhysicalStack.codeOnly WordHashInteriorKernelCost.overwriteInputsCode := by repeat' constructor
theorem insert_supported : WordHashPhysicalStack.codeOnly WordHashInteriorKernelCost.putInputsCode := by repeat' constructor

def overwrite (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) : Live dataWidth × Nat :=
  let searched:=WordHashCommonBackendBankState.lookup dataWidth base state hword
  let inputs:=runList dataWidth base WordHashInteriorKernelCost.overwriteInputsCode overwrite_supported searched.1
  let written:=WordHashCommonBackendBankState.call dataWidth (.kernel .overwrite) inputs.1
  (written.1,searched.2+inputs.2+written.2)

def overwriteRun (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) : Live dataWidth :=
  let searched:=WordHashCommonBackendBankState.lookupRun dataWidth base state hword
  let inputs:=runList dataWidth base WordHashInteriorKernelCost.overwriteInputsCode overwrite_supported searched
  (WordHashCommonBackendBankState.call dataWidth (.kernel .overwrite) inputs.1).1

theorem overwrite_erasure (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) :
    overwriteRun dataWidth base state hword=(overwrite dataWidth base state hword).1 := by
  unfold overwriteRun overwrite
  rw [WordHashCommonBackendBankState.lookup_erasure]

theorem overwrite_refines (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.val.backend physical) :
    CoreRep dataWidth (overwrite dataWidth base state hword).1.val.backend (WordHashPhysicalKernels.overwrite base.val physical) ∧
    (overwrite dataWidth base state hword).2≤
      (WordHashCommonROMNativeCall.allowance+30+WordHashCommonBackendLookup.factor*
        (WordHashInteriorLookup.profile (WordHashPhysicalKernels.prepareQuery base.val physical).store).2)+
      56*WordHashInteriorKernelCost.overwriteInputsCode.length+WordHashCommonROMNativeCall.allowance := by
  have hq:=WordHashCommonBackendBankState.lookup_refines dataWidth base state hword physical h
  have hi:=list_refines dataWidth base WordHashInteriorKernelCost.overwriteInputsCode overwrite_supported _ _ hq.1
  have hw:=WordHashCommonBackendBankFixed.kernel_refines dataWidth base .overwrite _ _ hi.1
  exact ⟨hw.1,Nat.add_le_add (Nat.add_le_add hq.2 hi.2) hw.2⟩

def insert (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth × Nat :=
  let restored:=WordHashCommonBackendBankState.call dataWidth (.caller .restore) state
  let inputs:=runList dataWidth base WordHashInteriorKernelCost.putInputsCode insert_supported restored.1
  let planted:=WordHashCommonBackendBankState.call dataWidth (.kernel .insert) inputs.1
  let flagged:=WordHashCommonBackendBankState.call dataWidth (.kernel .flag) planted.1
  (flagged.1,restored.2+inputs.2+planted.2+flagged.2)

theorem insert_refines (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.val.backend physical) :
    CoreRep dataWidth (insert dataWidth base state).1.val.backend
      (WordHashPhysicalLoops.kernelRaw base.val .flag
        (WordHashPhysicalLoops.kernelRaw base.val .insert
          (WordHashPhysicalStack.run base.val WordHashInteriorKernelCost.putInputsCode
            (WordHashPhysicalCaller.raw WordHashCallerIR.restoreCode physical)))) ∧
    (insert dataWidth base state).2≤WordHashCommonROMNativeCall.allowance+
      56*WordHashInteriorKernelCost.putInputsCode.length+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance := by
  have hr:=WordHashCommonBackendBankState.caller_refines dataWidth .restore state physical h
  have hi:=list_refines dataWidth base WordHashInteriorKernelCost.putInputsCode insert_supported _ _ hr.1
  have ha:=WordHashCommonBackendBankFixed.kernel_refines dataWidth base .insert _ _ hi.1
  have hf:=WordHashCommonBackendBankFixed.kernel_refines dataWidth base .flag _ _ ha.1
  exact ⟨hf.1,Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hr.2 hi.2) ha.2) hf.2⟩

end DynamicLexBFS.WordHashCommonBackendBankMutation

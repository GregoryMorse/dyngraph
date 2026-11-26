module
public import WordHashCommonBackendCPUFixedFront

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUFixedBank
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedFixed (Operation)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUBankEntry (Incoming)
open WordHashCommonBackendOwnedCaller (State)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPUUnlinkLeaves (Stable)

def kernel : Operation→WordHashBankFootprint.Kernel
  | .plant _ _ _ => .plant
  | .close => .close

def run (dataWidth : Nat) (destination : Bool) (operation : Operation) (state : Live dataWidth) (incoming : Incoming dataWidth state) : Live dataWidth :=
  WordHashCommonBackendCPUCoreCallback.run dataWidth (.caller .bankReturn)
    (WordHashCommonBackendCPUCoreCallback.run dataWidth (.kernel (kernel operation))
      (WordHashCommonBackendCPUFixedFront.run dataWidth destination operation state incoming))

def charge (dataWidth : Nat) (destination : Bool) (operation : Operation) (state : Live dataWidth) (incoming : Incoming dataWidth state) : Nat :=
  let front:=WordHashCommonBackendCPUFixedFront.run dataWidth destination operation state incoming
  let changed:=WordHashCommonBackendCPUCoreCallback.run dataWidth (.kernel (kernel operation)) front
  WordHashCommonBackendCPUFixedFront.charge dataWidth destination operation state incoming+
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.callback (.kernel (kernel operation)))) front.val).2+
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.callback (.caller .bankReturn))) changed.val).2

def bound (operation : Operation) : Nat :=
  WordHashCommonBackendCPUFixedFront.bound operation+(WordHashCommonROMNativeCall.allowance+55)+(WordHashCommonROMNativeCall.allowance+55)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUUnlinkLeaves.frame

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (operation : Operation) (state : Live dataWidth) (incoming : Incoming dataWidth state)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (seen : WordHashCommonBackendCPUIngress.InputRep dataWidth state.val (WordHashCommonBackendOwnedFixed.bodyInput destination operation input physical))
    (logical : State dataWidth) (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) physical.core) (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following,Rep dataWidth (run dataWidth destination operation state incoming).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashCommonBackendOwnedFixed.bodyCore base destination operation input physical) ∧
      Cache dataWidth (backend dataWidth following) ∧ Stable dataWidth logical following ∧ charge dataWidth destination operation state incoming≤bound operation := by
  obtain ⟨frontView,b,c,k,s,frontBound⟩:=WordHashCommonBackendCPUFixedFront.correct_cost dataWidth destination operation state incoming
    (WordHashCommonBackendOwnedFixed.bodyInput destination operation input physical) seen logical physical.core bank core cache
  obtain ⟨middle,mb,mc,mk,ms,kernelBound⟩:=WordHashCommonBackendCPUUnlinkLeaves.kernel_correct_cost dataWidth base (kernel operation)
    (WordHashCommonBackendCPUFixedFront.run dataWidth destination operation state incoming) frontView _ b c k
  rw [←WordHashCommonBackendUnlinkAdvanceProof.kernel_eq dataWidth base] at mc
  obtain ⟨following,fb,fc,fk,fs,returnBound⟩:=WordHashCommonBackendCPUFrameLeaves.callback_correct_cost dataWidth (.caller .bankReturn)
    (WordHashCommonBackendCPUCoreCallback.run dataWidth (.kernel (kernel operation))
      (WordHashCommonBackendCPUFixedFront.run dataWidth destination operation state incoming)) middle _ mb mc mk
  rw [WordHashCommonBackendCPUCoreCallback.caller_result] at fc
  have sameReference : (fun target : WordHashPhysicalControl.State dataWidth=>WordHashPhysicalCaller.raw (WordHashCommonFamily.callerCode .bankReturn)
      (WordHashPhysicalLoops.kernelRaw base.val (kernel operation)
        (WordHashCommonBackendCPUFixedFront.expected destination operation (WordHashCommonBackendOwnedFixed.bodyInput destination operation input target) target.core)))=
      (fun target=>WordHashCommonBackendOwnedFixed.bodyCore base destination operation input target) := by
    as_aux_lemma => cases operation <;> cases destination <;> rfl
  rw [congrFun sameReference physical] at fc
  refine ⟨following,fb,fc,fk,fs.trans (ms.trans s),?_⟩
  exact Nat.add_le_add (Nat.add_le_add frontBound kernelBound) returnBound

end DynamicLexBFS.WordHashCommonBackendCPUFixedBank

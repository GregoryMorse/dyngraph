module
public import WordHashCommonBackendCPUBirth
public import WordHashCommonBackendCPUReadyTail
public import WordHashCommonBackendOwnedReadyResume

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUReadyResume
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

attribute [local irreducible] WordHashCommonBackendCPURawCaller.run WordHashCommonBackendCPUFrameRead.run WordHashCommonBackendCPUBirth.run WordHashCommonBackendCPUReadyTail.run
def normalized (dataWidth : Nat) (state : Live dataWidth) := WordHashCommonBackendCPURawCaller.run dataWidth .normalize state
def read (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUFrameRead.run dataWidth (normalized dataWidth state) (WordHashCommonBackendCPURawCaller.valid_after dataWidth .normalize state valid)
def born (dataWidth : Nat) (base : Word dataWidth) (prepared : Option (Frame dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUBirth.run dataWidth base (read dataWidth state valid).2 prepared (read dataWidth state valid).1
    (WordHashCommonBackendCPUFrameRead.valid_after dataWidth (normalized dataWidth state) (WordHashCommonBackendCPURawCaller.valid_after dataWidth .normalize state valid))
def run (dataWidth : Nat) (base : Word dataWidth) (made : Option (WordHashResidentProducer.Made dataWidth)) (prepared : Option (Frame dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUReadyTail.run dataWidth base made prepared (born dataWidth base prepared state valid).2 (born dataWidth base prepared state valid).1
    (WordHashCommonBackendCPUBirth.valid_after dataWidth base (read dataWidth state valid).2 prepared (read dataWidth state valid).1
      (WordHashCommonBackendCPUFrameRead.valid_after dataWidth (normalized dataWidth state) (WordHashCommonBackendCPURawCaller.valid_after dataWidth .normalize state valid)))
def charge (dataWidth : Nat) (base : Word dataWidth) (made : Option (WordHashResidentProducer.Made dataWidth)) (prepared : Option (Frame dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPURawCaller.charge dataWidth .normalize state+
    WordHashCommonBackendCPUFrameRead.charge dataWidth (normalized dataWidth state) (WordHashCommonBackendCPURawCaller.valid_after dataWidth .normalize state valid)+
    WordHashCommonBackendCPUBirth.charge dataWidth base (read dataWidth state valid).2 prepared (read dataWidth state valid).1
      (WordHashCommonBackendCPUFrameRead.valid_after dataWidth (normalized dataWidth state) (WordHashCommonBackendCPURawCaller.valid_after dataWidth .normalize state valid))+
    WordHashCommonBackendCPUReadyTail.charge dataWidth base made prepared (born dataWidth base prepared state valid).2 (born dataWidth base prepared state valid).1
      (WordHashCommonBackendCPUBirth.valid_after dataWidth base (read dataWidth state valid).2 prepared (read dataWidth state valid).1
        (WordHashCommonBackendCPUFrameRead.valid_after dataWidth (normalized dataWidth state) (WordHashCommonBackendCPURawCaller.valid_after dataWidth .normalize state valid)))
def bound : Nat := WordHashCommonROMNativeCall.allowance+55+600+WordHashCommonBackendCPUBirth.bound+WordHashCommonBackendCPUReadyTail.bound


theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (made : Option (WordHashResidentProducer.Made dataWidth)) (prepared : Option (Frame dataWidth))
    (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) (hword : 7<2^dataWidth) :
    Result dataWidth (run dataWidth base made prepared state valid).1 (input) (WordHashCommonBackendOwnedReadyResume.reference base made prepared physical).1 ∧
      (run dataWidth base made prepared state valid).2=(WordHashCommonBackendOwnedReadyResume.reference base made prepared physical).2 ∧ charge dataWidth base made prepared state valid≤bound := by
  have hn:=WordHashCommonBackendCPURawCaller.correct_cost dataWidth .normalize state view input physical bank control cache owned
  obtain ⟨first,b,c,k,o⟩:=hn.1
  have hr:=WordHashCommonBackendCPUFrameRead.correct_cost dataWidth (normalized dataWidth state) (WordHashCommonBackendCPURawCaller.valid_after dataWidth .normalize state valid)
    first input (WordHashCommonBackendOwnedReadyResume.normalizedReference physical) b c k o
  obtain ⟨second,sb,sc,sk,so⟩:=hr.1
  have hb:=WordHashCommonBackendCPUBirth.correct_cost dataWidth base (read dataWidth state valid).2 prepared (read dataWidth state valid).1
    (WordHashCommonBackendCPUFrameRead.valid_after dataWidth (normalized dataWidth state) (WordHashCommonBackendCPURawCaller.valid_after dataWidth .normalize state valid))
    second input (WordHashCommonBackendOwnedReadyResume.normalizedReference physical) sb sc sk so hword
  have readValue : (read dataWidth state valid).2=(WordHashFlatABI.view (WordHashCommonBackendOwnedReadyResume.normalizedReference physical).core.store).frame := hr.2.1
  have sameBorn : WordHashCommonBackendOwnedBirth.reference base (read dataWidth state valid).2 prepared (WordHashCommonBackendOwnedReadyResume.normalizedReference physical)=
      WordHashCommonBackendOwnedReadyResume.bornReference base prepared physical := by rw [readValue];rfl
  rw [sameBorn] at hb
  obtain ⟨third,tb,tc,tk,to⟩:=hb.1
  have ht:=WordHashCommonBackendCPUReadyTail.correct_cost dataWidth base made prepared (born dataWidth base prepared state valid).2 (born dataWidth base prepared state valid).1
    (WordHashCommonBackendCPUBirth.valid_after dataWidth base (read dataWidth state valid).2 prepared (read dataWidth state valid).1
      (WordHashCommonBackendCPUFrameRead.valid_after dataWidth (normalized dataWidth state) (WordHashCommonBackendCPURawCaller.valid_after dataWidth .normalize state valid)))
    third input (WordHashCommonBackendOwnedReadyResume.bornReference base prepared physical).1 tb tc tk to
  have bornValue : (born dataWidth base prepared state valid).2=(WordHashCommonBackendOwnedReadyResume.bornReference base prepared physical).2 := hb.2.1
  have sameTail : WordHashCommonBackendOwnedReadyTail.reference base made prepared (born dataWidth base prepared state valid).2 (WordHashCommonBackendOwnedReadyResume.bornReference base prepared physical).1=
      WordHashCommonBackendOwnedReadyResume.reference base made prepared physical := by rw [bornValue];rfl
  rw [sameTail] at ht
  exact ⟨ht.1,ht.2.1,Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hn.2 hr.2.2) hb.2.2) ht.2.2⟩

theorem valid_after (dataWidth : Nat) (base : Word dataWidth) (made : Option (WordHashResidentProducer.Made dataWidth)) (prepared : Option (Frame dataWidth))
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Valid dataWidth (run dataWidth base made prepared state valid).1 := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ (input) (WordHashCommonBackendOwnedReadyResume.reference base made prepared physical).1
    (correct_cost dataWidth base made prepared state ⟨view,bank,cache,input,physical,control,owned⟩ view input physical bank control cache owned hword).1

end DynamicLexBFS.WordHashCommonBackendCPUReadyResume

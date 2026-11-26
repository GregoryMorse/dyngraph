module
public import WordHashCommonBackendCPUCompleteStep

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUCompleteCall
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedCoreSpec (Spec)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUCompleteStep.run WordHashCommonBackendCPUFrameRead.run

def stepped (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth)
    (edit : WordHashResizeMode.Edit dataWidth) (raw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :=
  WordHashCommonBackendCPUCompleteStep.run dataWidth base limit frame scratch edit raw state valid hword

def copied (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth)
    (edit : WordHashResizeMode.Edit dataWidth) (raw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :=
  WordHashCommonBackendCPUFrameRead.run dataWidth (stepped dataWidth base limit frame scratch edit raw state valid hword).1
    (WordHashCommonBackendCPUCompleteStep.valid_after dataWidth base limit frame scratch edit raw state valid hword)

def run (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth)
    (edit : WordHashResizeMode.Edit dataWidth) (raw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :=
  ((copied dataWidth base limit frame scratch edit raw state valid hword).1,
    ((copied dataWidth base limit frame scratch edit raw state valid hword).2,(stepped dataWidth base limit frame scratch edit raw state valid hword).2))

def asStep {dataWidth : Nat} (actual : Live dataWidth × (Frame dataWidth × Bool)) : Live dataWidth × Bool := (actual.1,actual.2.2)

def charge (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth)
    (edit : WordHashResizeMode.Edit dataWidth) (raw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :=
  WordHashCommonBackendCPUCompleteStep.charge dataWidth base limit frame scratch edit raw state valid hword+
    WordHashCommonBackendCPUFrameRead.charge dataWidth (stepped dataWidth base limit frame scratch edit raw state valid hword).1
      (WordHashCommonBackendCPUCompleteStep.valid_after dataWidth base limit frame scratch edit raw state valid hword)

def bound (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth)
    (edit : WordHashResizeMode.Edit dataWidth) (raw : Word dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :=
  WordHashCommonBackendCPUCompleteStep.bound dataWidth base limit frame scratch edit raw physical+600

theorem reference_published (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth)
    (edit : WordHashResizeMode.Edit dataWidth) (raw : Word dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    (WordHashCommonBackendOwnedNativeStep.reference base limit frame scratch edit raw physical).frame=
      (WordHashFlatABI.view (WordHashCommonBackendOwnedNativeStep.reference base limit frame scratch edit raw physical).core.store).frame := by
  unfold WordHashCommonBackendOwnedNativeStep.reference WordHashCommonBackendOwnedDispatch.reference
  dsimp only
  split <;> rfl

theorem correct_cost (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth)
    (edit : WordHashResizeMode.Edit dataWidth) (raw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Spec dataWidth (asStep (run dataWidth base limit frame scratch edit raw state valid hword))
      (WordHashCommonBackendOwnedNativeStep.reference base limit frame scratch edit raw physical)
      (WordHashCommonBackendOwnedNativeStep.outputInput base limit frame scratch edit raw physical) ∧
      (run dataWidth base limit frame scratch edit raw state valid hword).2.1=
        (WordHashCommonBackendOwnedNativeStep.reference base limit frame scratch edit raw physical).frame ∧
      charge dataWidth base limit frame scratch edit raw state valid hword≤bound dataWidth base limit frame scratch edit raw physical := by
  have hs:=WordHashCommonBackendCPUCompleteStep.correct_cost dataWidth base limit frame scratch edit raw state valid hword view input physical bank control cache owned
  obtain ⟨nextPhysical,represented,core⟩:=hs.1.represented
  obtain ⟨nextView,b,c,k,o⟩:=represented
  have hr:=WordHashCommonBackendCPUFrameRead.correct_cost dataWidth (stepped dataWidth base limit frame scratch edit raw state valid hword).1
    (WordHashCommonBackendCPUCompleteStep.valid_after dataWidth base limit frame scratch edit raw state valid hword)
    nextView (WordHashCommonBackendOwnedNativeStep.outputInput base limit frame scratch edit raw physical) nextPhysical b c k o
  have outFrame:=hr.2.1.trans ((congrArg (fun value : WordHashPhysicalStack.State dataWidth=>(WordHashFlatABI.view value.store).frame) core).trans
    (reference_published dataWidth base limit frame scratch edit raw physical).symm)
  have generic (width : Nat) (prior : Live width×Bool) (copied : Live width×Frame width)
      (expected : WordHashPhysicalCore.Outcome width) (saved : Input width) (next : WordHashPhysicalControl.State width)
      (represented : WordHashCommonBackendCPUOwnedFrames.Result width copied.1 saved next) (core : next.core=expected.core)
      (before : Spec width prior expected saved) (frame : copied.2=expected.frame)
      (a b ca cb : Nat) (ha : a≤ca) (hb : b≤cb) :
      Spec width (asStep (copied.1,(copied.2,prior.2))) expected saved ∧
        (copied.1,(copied.2,prior.2)).2.1=expected.frame ∧ a+b≤ca+cb := by
    as_aux_lemma => exact ⟨WordHashCommonBackendCPUOwnedCoreSpec.of_result width _ _ _ next represented core before.frame before.heap before.accepted,frame,Nat.add_le_add ha hb⟩
  exact generic dataWidth (stepped dataWidth base limit frame scratch edit raw state valid hword)
    (copied dataWidth base limit frame scratch edit raw state valid hword) _ _ nextPhysical hr.1 core hs.1 outFrame _ _ _ _ hs.2 hr.2.2

theorem valid_after (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth)
    (edit : WordHashResizeMode.Edit dataWidth) (raw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :
    Valid dataWidth (run dataWidth base limit frame scratch edit raw state valid hword).1 :=
  WordHashCommonBackendCPUFrameRead.valid_after dataWidth (stepped dataWidth base limit frame scratch edit raw state valid hword).1
    (WordHashCommonBackendCPUCompleteStep.valid_after dataWidth base limit frame scratch edit raw state valid hword)

end DynamicLexBFS.WordHashCommonBackendCPUCompleteCall

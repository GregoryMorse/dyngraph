module
public import WordHashCommonBackendOwnedMetadataInput

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedInitializeInput
open WordHashLookupPacket (Word word)
open WordHashFlatControl (Frame)
open WordHashCallerIngress (Input Source)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Operand meaning)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)

def params {width : Nat} (physical : WordHashPhysicalControl.State width) : WordHashSeedMetadata.Params width :=
  ⟨word width 2,physical.core.store.registers (.parameter .salt)⟩

def context {width : Nat} (physical : WordHashPhysicalControl.State width) :=
  WordHashCommonBackendOwnedMetadataInput.context (params physical)

def plan {width : Nat} (frame : Frame width) : Source→Operand
  | .frame field => .current (.literal (WordHashFrameReadProgram.get frame field).val)
  | .packet .control => .current (.literal 2)
  | .packet .fuel => .current (.register (.parameter .salt))
  | .packet .cursor | .packet .query => .current (.literal 0)
  | source => .stored source

def callInput {width : Nat} (frame : Frame width) (input : Input width) (physical : WordHashPhysicalControl.State width) : Input width :=
  WordHashCommonBackendOwnedMetadataInput.callInput frame (params physical) input

theorem plan_meaning (width : Nat) (frame : Frame width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (source : Source) :
    meaning (plan frame source) input physical=WordHashCallerIngress.read (callInput frame input physical) source := by
  cases source with
  | frame field =>
    change word width (WordHashFrameReadProgram.get frame field).val=WordHashFrameReadProgram.get frame field
    exact WordHashCommonBackendOwnedCandidateCode.word_eta width _
  | argument field => cases field <;> rfl
  | packet field => cases field <;> rfl

theorem ingress_exact (width : Nat) (frame : Frame width) (input : Input width) (physical : WordHashPhysicalControl.State width) :
    WordHashPhysicalCaller.ingress (callInput frame input physical) WordHashInteriorFrame.loadCode physical.core=
      WordHashPhysicalFrame.load frame (context physical) physical.core :=
  WordHashCommonBackendOwnedMetadataInput.ingress_exact width frame (params physical) input physical

theorem input_refines (width : Nat) (frame : Frame width) (state : State width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (WordHashCommonBackendOwnedInput.produce width (plan frame) state).1.current.control physical ∧
    Cache width (WordHashCommonBackendOwnedInput.produce width (plan frame) state).1.current.control.bank.bank.backend ∧
    OwnedRep (WordHashCommonBackendOwnedInput.produce width (plan frame) state).1 input ∧
    WordHashCommonBackendIngress.InputRep (WordHashCommonBackendOwnedInput.produce width (plan frame) state).1.current.control.bank.bank
      (callInput frame input physical) ∧
    (WordHashCommonBackendOwnedInput.produce width (plan frame) state).2≤174 := by
  have result:=WordHashCommonBackendOwnedInput.initialized_values width (plan frame) state input physical h cache owned
  refine ⟨result.1,result.2.1,result.2.2.1,?_,result.2.2.2.2⟩
  intro source
  exact (result.2.2.2.1 source).trans
    (congrArg (WordHashCommonRAM.data (WordHashCommonROMLayout.layout width WordHashCommonROMLayout.budget))
      (plan_meaning width frame input physical source))
end DynamicLexBFS.WordHashCommonBackendOwnedInitializeInput

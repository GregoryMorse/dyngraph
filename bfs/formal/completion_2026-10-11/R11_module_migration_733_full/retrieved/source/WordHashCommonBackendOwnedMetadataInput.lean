module
public import WordHashCommonBackendOwnedFrameInput
public import WordHashCommonBackendOwnedCandidateCode
public import WordHashPhysicalLifecycle

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedMetadataInput
open WordHashLookupPacket (Word word)
open WordHashFlatControl (Frame)
open WordHashCallerIngress (Input Source)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Operand meaning)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)

def context {width : Nat} (params : WordHashSeedMetadata.Params width) : WordHashWordProgram.Context width :=
  ⟨params.bits,params.salt,word width 0,word width 0⟩

def plan {width : Nat} (frame : Frame width) (params : WordHashSeedMetadata.Params width) : Source→Operand
  | .frame field => .current (.literal (WordHashFrameReadProgram.get frame field).val)
  | .packet .control => .current (.literal params.bits.val)
  | .packet .fuel => .current (.literal params.salt.val)
  | .packet .cursor | .packet .query => .current (.literal 0)
  | source => .stored source

def callInput {width : Nat} (frame : Frame width) (params : WordHashSeedMetadata.Params width) (input : Input width) : Input width :=
  {input with frame:=frame,packet:={input.packet with pc:=params.bits,fuel:=params.salt,cursor:=word width 0,query:=word width 0}}

theorem plan_meaning (width : Nat) (frame : Frame width) (params : WordHashSeedMetadata.Params width)
    (input : Input width) (physical : WordHashPhysicalControl.State width) (source : Source) :
    meaning (plan frame params source) input physical=WordHashCallerIngress.read (callInput frame params input) source := by
  cases source with
  | frame field =>
    change word width (WordHashFrameReadProgram.get frame field).val=WordHashFrameReadProgram.get frame field
    exact WordHashCommonBackendOwnedCandidateCode.word_eta width _
  | argument field => cases field <;> rfl
  | packet field =>
    cases field <;> first | rfl | exact WordHashCommonBackendOwnedCandidateCode.word_eta width _

theorem load_input_agree (width : Nat) (frame : Frame width) (params : WordHashSeedMetadata.Params width)
    (input : Input width) (physical : WordHashPhysicalControl.State width) (instruction : WordHashCallerIngress.Instruction)
    (member : instruction∈WordHashInteriorFrame.loadCode) :
    WordHashCallerIngress.read (callInput frame params input) instruction.2=
      WordHashCallerIngress.read (WordHashInteriorFrame.source frame (context params) physical.core.store) instruction.2 := by
  unfold WordHashInteriorFrame.loadCode at member
  obtain ⟨location,locationMember,rfl⟩:=List.mem_map.mp member
  unfold WordHashInteriorFrame.locations at locationMember
  rcases List.mem_append.mp locationMember with frameMember|ctx
  · obtain ⟨field,_,rfl⟩:=List.mem_map.mp frameMember
    cases field <;> rfl
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at ctx
    rcases ctx with rfl|rfl|rfl|rfl <;> rfl

theorem ingress_exact (width : Nat) (frame : Frame width) (params : WordHashSeedMetadata.Params width)
    (input : Input width) (physical : WordHashPhysicalControl.State width) :
    WordHashPhysicalCaller.ingress (callInput frame params input) WordHashInteriorFrame.loadCode physical.core=
      WordHashPhysicalFrame.load frame (context params) physical.core :=
  WordHashCommonBackendOwnedFrameInput.ingress_agree width _ _ _
    (load_input_agree width frame params input physical) physical.core

theorem input_refines (width : Nat) (frame : Frame width) (params : WordHashSeedMetadata.Params width)
    (state : State width) (input : Input width) (physical : WordHashPhysicalControl.State width)
    (h : Rep state.current.control physical) (cache : Cache width state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    Rep (WordHashCommonBackendOwnedInput.produce width (plan frame params) state).1.current.control physical ∧
    Cache width (WordHashCommonBackendOwnedInput.produce width (plan frame params) state).1.current.control.bank.bank.backend ∧
    OwnedRep (WordHashCommonBackendOwnedInput.produce width (plan frame params) state).1 input ∧
    WordHashCommonBackendIngress.InputRep (WordHashCommonBackendOwnedInput.produce width (plan frame params) state).1.current.control.bank.bank
      (callInput frame params input) ∧
    (WordHashCommonBackendOwnedInput.produce width (plan frame params) state).2≤174 := by
  have result:=WordHashCommonBackendOwnedInput.initialized_values width (plan frame params) state input physical h cache owned
  refine ⟨result.1,result.2.1,result.2.2.1,?_,result.2.2.2.2⟩
  intro source
  exact (result.2.2.2.1 source).trans
    (congrArg (WordHashCommonRAM.data (WordHashCommonROMLayout.layout width WordHashCommonROMLayout.budget))
      (plan_meaning width frame params input physical source))

end DynamicLexBFS.WordHashCommonBackendOwnedMetadataInput

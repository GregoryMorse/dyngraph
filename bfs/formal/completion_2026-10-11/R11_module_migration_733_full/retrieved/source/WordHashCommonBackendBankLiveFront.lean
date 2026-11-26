module
public import WordHashCommonBackendBankState

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendBankLiveFront
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashCommonBackendBankState (Live Ready lift)
open WordHashCommonBackendIngress (InputRep)
open WordHashCommonBackendCore (CoreRep)

def front (dataWidth : Nat) (destination refresh : Bool) (state : Live dataWidth) : Live dataWidth × Nat :=
  let result:=WordHashCommonBackendBankFront.front dataWidth destination refresh state.val
  let valid : Ready dataWidth result.1 := by
    obtain ⟨cache,physical,input,h,hi⟩:=state.property
    have hf:=WordHashCommonBackendBankFront.front_refines dataWidth destination refresh state.val input physical h cache hi
    have hin:=WordHashCommonBackendBankFront.front_input dataWidth destination refresh state.val input hi
    exact ⟨hf.2.1,WordHashCommonBackendBankFront.expected destination refresh input physical,input,hf.1,hin⟩
  (⟨result.1,valid⟩,result.2)

theorem front_refines (dataWidth : Nat) (destination refresh : Bool) (state : Live dataWidth)
    (input : WordHashCallerIngress.Input dataWidth) (physical : WordHashPhysicalStack.State dataWidth)
    (h : CoreRep dataWidth state.val.backend physical) (hi : InputRep state.val input) :
    CoreRep dataWidth (front dataWidth destination refresh state).1.val.backend
      (WordHashCommonBackendBankFront.expected destination refresh input physical) ∧
    (front dataWidth destination refresh state).2≤474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance := by
  have hp:=WordHashCommonBackendBankFront.front_refines dataWidth destination refresh state.val input physical h state.property.1 hi
  exact ⟨hp.1,hp.2.2⟩

theorem front_input (dataWidth : Nat) (destination refresh : Bool) (state : Live dataWidth)
    (input : WordHashCallerIngress.Input dataWidth) (hi : InputRep state.val input) :
    InputRep (front dataWidth destination refresh state).1.val input :=
  WordHashCommonBackendBankFront.front_input dataWidth destination refresh state.val input hi

theorem hash_ready (dataWidth : Nat) (reg : WordHashScalarLanguage.Reg) (state : Live dataWidth) :
    WordHashCommonBackendCore.Ready dataWidth (WordHashCommonBackendHash.profile dataWidth reg state.val.backend).1 := by
  obtain ⟨cache,physical,h⟩:=WordHashCommonBackendBankState.backend_ready state
  have hp:=WordHashCommonBackendHash.run_correct_cost dataWidth reg state.val.backend physical h cache
  exact ⟨hp.2.1,WordHashPhysicalABI.hash reg physical,hp.1⟩

def hash (dataWidth : Nat) (reg : WordHashScalarLanguage.Reg) (state : Live dataWidth) : Live dataWidth × Nat :=
  lift dataWidth state (WordHashCommonBackendHash.profile dataWidth reg state.val.backend) (hash_ready dataWidth reg state)

theorem hash_refines (dataWidth : Nat) (reg : WordHashScalarLanguage.Reg) (state : Live dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.val.backend physical) :
    CoreRep dataWidth (hash dataWidth reg state).1.val.backend (WordHashPhysicalABI.hash reg physical) ∧
    (hash dataWidth reg state).2≤57 := by
  have hp:=WordHashCommonBackendHash.run_correct_cost dataWidth reg state.val.backend physical h state.property.1
  exact WordHashCommonBackendBankState.lift_correct_count dataWidth state _ _ _ hp.1 57 hp.2.2

def hashed (dataWidth : Nat) (destination : Bool) (reg : WordHashScalarLanguage.Reg)
    (state : Live dataWidth) : Live dataWidth × Nat :=
  let prepared:=front dataWidth destination false state
  let result:=hash dataWidth reg prepared.1
  (result.1,prepared.2+result.2)

theorem hashed_refines (dataWidth : Nat) (limit : Word dataWidth) (frame : Frame dataWidth) (destination : Bool)
    (scratch : Packet dataWidth) (fuel value next : Word dataWidth) (reg : WordHashScalarLanguage.Reg) (state : Live dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.val.backend physical)
    (hi : InputRep state.val (WordHashMaterializedSetup.source limit frame physical.store.heap scratch fuel value next)) :
    CoreRep dataWidth (hashed dataWidth destination reg state).1.val.backend
      (WordHashPhysicalBank.hashed limit frame destination scratch fuel value next reg physical) ∧
    (hashed dataWidth destination reg state).2≤(474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance)+57 := by
  have hp:=front_refines dataWidth destination false state _ physical h hi
  have hh:=hash_refines dataWidth reg _ _ hp.1
  exact ⟨hh.1,Nat.add_le_add hp.2 hh.2⟩

end DynamicLexBFS.WordHashCommonBackendBankLiveFront

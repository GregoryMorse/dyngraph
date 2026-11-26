module
public import WordHashCommonBackendCPUOwnedArithmetic
public import WordHashCommonBackendOwnedWordRead

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUWordRead
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashInteriorUnlinkCost (Source)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend register)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

def program (dataWidth : Nat) (source : Source) := WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendActions.source dataWidth source)

def raw (dataWidth : Nat) (source : Source) (state : Live dataWidth) := WordHashCommonBackendCPUTargetRuntime.run (program dataWidth source) state.val

def profile (dataWidth : Nat) (source : Source) (state : Live dataWidth) := WordHashCommonBackendCPUTarget.execute (program dataWidth source) state.val

def value (dataWidth : Nat) (source : Source) (state : Live dataWidth) : Word dataWidth :=
  WordHashCommonWord.lower dataWidth ((raw dataWidth source state).core.memory (WordHashCommonBackendCPUStorage.address dataWidth (register (.extra .value))))

theorem profile_correct_cost (dataWidth : Nat) (source : Source) (state : Live dataWidth) (view : State dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (bank : Rep dataWidth state.val.core.memory view)
    (control : WordHashCommonBackendControlState.Rep view.current.control physical) (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    let following:=(WordHashCommonBackendOwnedWordRead.run dataWidth source view).1.1
    Rep dataWidth (profile dataWidth source state).1.core.memory following ∧ WordHashCommonBackendControlState.Rep following.current.control physical ∧
      Cache dataWidth (backend dataWidth following) ∧ OwnedRep following input ∧ (profile dataWidth source state).2≤40 := by
  have actual:=WordHashCommonBackendCPUActionSetup.source_correct_cost dataWidth source state.val view bank cache
  have specification:=WordHashCommonBackendOwnedWordRead.run_correct_cost dataWidth source view input physical control cache owned
  exact ⟨actual.1,specification.1,specification.2.1,specification.2.2.1,actual.2⟩

theorem erasure (dataWidth : Nat) (source : Source) (state : Live dataWidth) : (profile dataWidth source state).1=raw dataWidth source state :=
  WordHashCommonBackendCPUTargetRuntime.erasure _ _

theorem ready (dataWidth : Nat) (source : Source) (state : Live dataWidth) (valid : Valid dataWidth state) :
    WordHashCommonBackendCPULookupRound.Ready dataWidth (raw dataWidth source state) := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=profile_correct_cost dataWidth source state view input physical bank control cache owned
  rw [erasure] at actual
  exact ⟨(WordHashCommonBackendOwnedWordRead.run dataWidth source view).1.1,physical.core,actual.1,actual.2.1.1,actual.2.2.1⟩

def run (dataWidth : Nat) (source : Source) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth × Word dataWidth :=
  (⟨raw dataWidth source state,ready dataWidth source state valid⟩,value dataWidth source state)

def charge (dataWidth : Nat) (source : Source) (state : Live dataWidth) : Nat := (profile dataWidth source state).2

theorem correct_cost (dataWidth : Nat) (source : Source) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth source state valid).1 input physical ∧
      (run dataWidth source state valid).2=WordHashCommonBackendPairGuard.meaning source physical.core ∧ charge dataWidth source state≤40 := by
  have actual:=profile_correct_cost dataWidth source state view input physical bank control cache owned
  rw [erasure] at actual
  have specification:=WordHashCommonBackendOwnedWordRead.run_correct_cost dataWidth source view input physical control cache owned
  have decoded : value dataWidth source state=(WordHashCommonBackendOwnedWordRead.run dataWidth source view).1.2 := by
    unfold value
    rw [actual.1.bank,WordHashCommonBackendCPUFields.get_backend]
    rfl
  exact ⟨⟨_,actual.1,actual.2.1,actual.2.2.1,actual.2.2.2.1⟩,decoded.trans specification.2.2.2.1,actual.2.2.2.2⟩

theorem valid_after (dataWidth : Nat) (source : Source) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth source state valid).1 := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ input physical
    (correct_cost dataWidth source state ⟨view,bank,cache,input,physical,control,owned⟩ view input physical bank control cache owned).1

end DynamicLexBFS.WordHashCommonBackendCPUWordRead

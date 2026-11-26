module
public import WordHashCommonBackendOwnedStack

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedCoreStack
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendCore (CoreRep)
open WordHashCommonBackendRepresentation (Cache)

theorem profile_correct_cost (dataWidth : Nat) (base : Word dataWidth)
    (code : List WordHashInteriorUnlinkCost.Instruction) (supported : WordHashPhysicalStack.codeOnly code)
    (state : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalStack.State dataWidth)
    (h : CoreRep dataWidth state.current.control.bank.bank.backend physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    CoreRep dataWidth (WordHashCommonBackendOwnedStack.profile dataWidth base code supported state).1.current.control.bank.bank.backend
      (WordHashPhysicalStack.run base.val code physical) ∧
    Cache dataWidth (WordHashCommonBackendOwnedStack.profile dataWidth base code supported state).1.current.control.bank.bank.backend ∧
    OwnedRep (WordHashCommonBackendOwnedStack.profile dataWidth base code supported state).1 input ∧
    (WordHashCommonBackendOwnedStack.profile dataWidth base code supported state).2≤56*code.length := by
  have result:=WordHashCommonBackendCore.list_refines dataWidth base code supported
    state.current.control.bank.bank.backend physical h cache
  exact ⟨result.1,result.2,owned,
    WordHashCommonBackendStackLists.compile_count dataWidth base code supported state.current.control.bank.bank.backend⟩

end DynamicLexBFS.WordHashCommonBackendOwnedCoreStack

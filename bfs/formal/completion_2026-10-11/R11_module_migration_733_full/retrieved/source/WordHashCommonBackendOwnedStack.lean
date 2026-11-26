module
public import WordHashCommonBackendOwnedInput
public import WordHashCommonBackendEraseStages

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedStack
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)

def reference {dataWidth : Nat} (base : Word dataWidth) (code : List WordHashInteriorUnlinkCost.Instruction)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  {physical with core:=WordHashPhysicalStack.run base.val code physical.core}

def profile (dataWidth : Nat) (base : Word dataWidth) (code : List WordHashInteriorUnlinkCost.Instruction)
    (supported : WordHashPhysicalStack.codeOnly code) (state : State dataWidth) : State dataWidth×Nat :=
  let result:=WordHashCommonBackendMachine.execute
    (WordHashCommonBackendStackLists.compile dataWidth base code supported) state.current.control.bank.bank.backend
  (WordHashCommonBackendOwnedInput.withBackend dataWidth state result.1,result.2)

theorem profile_correct_cost (dataWidth : Nat) (base : Word dataWidth) (code : List WordHashInteriorUnlinkCost.Instruction)
    (supported : WordHashPhysicalStack.codeOnly code) (state : State dataWidth)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    Rep (profile dataWidth base code supported state).1.current.control (reference base code physical) ∧
    Cache dataWidth (profile dataWidth base code supported state).1.current.control.bank.bank.backend ∧
    OwnedRep (profile dataWidth base code supported state).1 input ∧
    (profile dataWidth base code supported state).2≤56*code.length := by
  have hp:=WordHashCommonBackendCore.list_refines dataWidth base code supported
    state.current.control.bank.bank.backend physical.core h.1 cache
  exact ⟨⟨hp.1,h.2⟩,hp.2,owned,
    WordHashCommonBackendStackLists.compile_count dataWidth base code supported state.current.control.bank.bank.backend⟩

theorem profile_depth (dataWidth : Nat) (base : Word dataWidth) (code : List WordHashInteriorUnlinkCost.Instruction)
    (supported : WordHashPhysicalStack.codeOnly code) (state : State dataWidth) :
    (profile dataWidth base code supported state).1.current.control.bank.depth=state.current.control.bank.depth := rfl

theorem profile_ready (dataWidth : Nat) (base : Word dataWidth) (code : List WordHashInteriorUnlinkCost.Instruction)
    (supported : WordHashPhysicalStack.codeOnly code) (state : State dataWidth) (ready : Ready dataWidth state) :
    Ready dataWidth (profile dataWidth base code supported state).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=profile_correct_cost dataWidth base code supported state input physical h cache owned
  exact ⟨hp.2.1,input,reference base code physical,hp.1,hp.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedStack

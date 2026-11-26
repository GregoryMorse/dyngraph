module
public import WordHashCommonBackendOwnedMarshal
public import WordHashCommonBackendOwnedCore

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedMarshalInput
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedArguments (Arguments)

def reconstruct {dataWidth : Nat} (state : WordHashCallerIR.State dataWidth) : Input dataWidth :=
  ⟨state.arguments.live,state.active.frame,state.active.heap,state.active.packet,
    state.arguments.start,state.arguments.capacity,state.arguments.initialized⟩

theorem input_eq (dataWidth : Nat) (args : Arguments dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonBackendIncomingBuild.input (WordHashCommonBackendOwnedMarshal.reference args physical).core=
      WordHashCommonBackendOwnedArguments.input args physical.core.store.heap := by
  have initialized:=WordHashCallerIngress.initialize_output
    (WordHashCommonBackendOwnedArguments.input args physical.core.store.heap) false physical.core.store.registers
  exact congrArg reconstruct initialized

def edit {dataWidth : Nat} (kind : WordHashCommonBackendOwnedMigrating.Edit) (args : Arguments dataWidth) :
    WordHashResizeMode.Edit dataWidth :=
  match kind with
  | .put => .put args.value args.next
  | .erase => .erase args.value

theorem core_reference (dataWidth : Nat) (base : Word dataWidth) (kind : WordHashCommonBackendOwnedMigrating.Edit)
    (args : Arguments dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonBackendOwnedCore.reference base kind (WordHashCommonBackendOwnedMarshal.reference args physical).core=
      WordHashPhysicalCore.execute base.val args.limit args.frame args.packet (edit kind args)
        (WordHashCommonBackendOwnedMarshal.reference args physical).core := by
  unfold WordHashCommonBackendOwnedCore.reference
  rw [input_eq dataWidth args physical]
  cases kind <;> rfl

end DynamicLexBFS.WordHashCommonBackendOwnedMarshalInput

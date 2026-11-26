module
public import WordHashCommonBackendIngress

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendBankFront
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashCommonBackendIngress (State InputRep)
open WordHashCommonBackendCore (CoreRep)
open WordHashCommonBackendRepresentation (Cache)

-- Both fronts run the same physical incoming-word transfer before callbacks.
def front (dataWidth : Nat) (destination refresh : Bool) (state : State dataWidth) : State dataWidth × Nat :=
  let entered:=WordHashCommonBackendIngress.profile dataWidth WordHashCallerIngress.program state
  let loaded:=WordHashCommonBackendMachine.execute
    (.callback (.caller (if refresh then .portsLoad else .argument))) entered.1.backend
  let prepared:=WordHashCommonBackendMachine.execute
    (.callback (if refresh then .refresh destination else .setup destination)) loaded.1
  ({entered.1 with backend:=prepared.1},entered.2+loaded.2+prepared.2)

def expected {dataWidth : Nat} (destination refresh : Bool) (input : WordHashCallerIngress.Input dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) : WordHashPhysicalStack.State dataWidth :=
  WordHashPhysicalABI.raw
    (if refresh then WordHashABIBank.refreshCode destination else WordHashABICallSetup.program destination)
    (WordHashPhysicalCaller.raw
      (WordHashCommonFamily.callerCode (if refresh then .portsLoad else .argument))
      (WordHashPhysicalCaller.ingress input WordHashCallerIngress.program physical))

theorem front_input (dataWidth : Nat) (destination refresh : Bool) (state : State dataWidth)
    (input : WordHashCallerIngress.Input dataWidth) (hi : InputRep state input) :
    InputRep (front dataWidth destination refresh state).1 input := by
  have same (code : List WordHashCallerIngress.Instruction) (current : State dataWidth) :
      (WordHashCommonBackendIngress.profile dataWidth code current).1.incoming=current.incoming := by
    induction code generalizing current with
    | nil => rfl
    | cons first rest ih => exact ih (WordHashCommonBackendIngress.instruction dataWidth first current).1
  unfold InputRep
  intro source
  change (WordHashCommonBackendIngress.profile dataWidth WordHashCallerIngress.program state).1.incoming source=_
  rw [same]
  exact hi source

theorem front_refines (dataWidth : Nat) (destination refresh : Bool) (state : State dataWidth)
    (input : WordHashCallerIngress.Input dataWidth) (physical : WordHashPhysicalStack.State dataWidth)
    (h : CoreRep dataWidth state.backend physical) (cache : Cache dataWidth state.backend) (hi : InputRep state input) :
    CoreRep dataWidth (front dataWidth destination refresh state).1.backend (expected destination refresh input physical) ∧
    Cache dataWidth (front dataWidth destination refresh state).1.backend ∧
    (front dataWidth destination refresh state).2≤474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance := by
  have he:=WordHashCommonBackendIngress.whole_correct_cost dataWidth state input physical h cache hi
  rw [WordHashCommonBackendIngress.run_eq_profile] at he
  have hl:=WordHashCommonBackendCaller.caller_refines dataWidth (if refresh then .portsLoad else .argument) _ _ he.1 he.2.1
  have source_eq : WordHashCommonFamily.source (if refresh then .refresh destination else .setup destination)=
      WordHashCommonSource.Source.ABI
        (if refresh then WordHashABIBank.refreshCode destination else WordHashABICallSetup.program destination) := by
    cases refresh <;> rfl
  have hp:=WordHashCommonBackendCaller.ABI_refines dataWidth _ _ source_eq _ _ hl.1 hl.2.1
  exact ⟨hp.1,hp.2.1,Nat.add_le_add (Nat.add_le_add he.2.2.2 hl.2.2) hp.2.2⟩

theorem setup_refines (dataWidth : Nat) (limit : Word dataWidth) (frame : Frame dataWidth) (destination : Bool)
    (scratch : Packet dataWidth) (fuel value next : Word dataWidth) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.backend physical) (cache : Cache dataWidth state.backend)
    (hi : InputRep state (WordHashMaterializedSetup.source limit frame physical.store.heap scratch fuel value next)) :
    CoreRep dataWidth (front dataWidth destination false state).1.backend
      (WordHashPhysicalBank.setup limit frame destination scratch fuel value next physical) ∧
    Cache dataWidth (front dataWidth destination false state).1.backend ∧
    (front dataWidth destination false state).2≤474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance :=
  front_refines dataWidth destination false state _ physical h cache hi

theorem refresh_refines (dataWidth : Nat) (frame : Frame dataWidth) (destination : Bool)
    (headCount liveCount : Word dataWidth) (scratch : Packet dataWidth) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.backend physical) (cache : Cache dataWidth state.backend)
    (hi : InputRep state (WordHashInteriorPorts.source frame ⟨physical.store.heap,headCount,liveCount⟩ scratch)) :
    CoreRep dataWidth (front dataWidth destination true state).1.backend
      (WordHashPhysicalBank.refresh frame destination headCount liveCount scratch physical) ∧
    Cache dataWidth (front dataWidth destination true state).1.backend ∧
    (front dataWidth destination true state).2≤474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance :=
  front_refines dataWidth destination true state _ physical h cache hi

def hashPrepared (dataWidth : Nat) (reg : WordHashScalarLanguage.Reg)
    (prepared : State dataWidth × Nat) : State dataWidth × Nat :=
  let result:=WordHashCommonBackendHash.profile dataWidth reg prepared.1.backend
  ({prepared.1 with backend:=result.1},prepared.2+result.2)

theorem hash_prepared_input (dataWidth : Nat) (reg : WordHashScalarLanguage.Reg)
    (prepared : State dataWidth × Nat) (input : WordHashCallerIngress.Input dataWidth) (hi : InputRep prepared.1 input) :
    InputRep (hashPrepared dataWidth reg prepared).1 input := hi

def hashed (dataWidth : Nat) (destination : Bool) (reg : WordHashScalarLanguage.Reg)
    (state : State dataWidth) : State dataWidth × Nat :=
  hashPrepared dataWidth reg (front dataWidth destination false state)

theorem hashed_input (dataWidth : Nat) (destination : Bool) (reg : WordHashScalarLanguage.Reg)
    (state : State dataWidth) (input : WordHashCallerIngress.Input dataWidth) (hi : InputRep state input) :
    InputRep (hashed dataWidth destination reg state).1 input :=
  hash_prepared_input dataWidth reg (front dataWidth destination false state) input
    (front_input dataWidth destination false state input hi)

theorem hashed_refines (dataWidth : Nat) (limit : Word dataWidth) (frame : Frame dataWidth) (destination : Bool)
    (scratch : Packet dataWidth) (fuel value next : Word dataWidth) (reg : WordHashScalarLanguage.Reg) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.backend physical) (cache : Cache dataWidth state.backend)
    (hi : InputRep state (WordHashMaterializedSetup.source limit frame physical.store.heap scratch fuel value next)) :
    CoreRep dataWidth (hashed dataWidth destination reg state).1.backend
      (WordHashPhysicalBank.hashed limit frame destination scratch fuel value next reg physical) ∧
    Cache dataWidth (hashed dataWidth destination reg state).1.backend ∧
    (hashed dataWidth destination reg state).2≤(474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance)+57 := by
  have hp:=setup_refines dataWidth limit frame destination scratch fuel value next state physical h cache hi
  have hh:=WordHashCommonBackendHash.run_correct_cost dataWidth reg _ _ hp.1 hp.2.1
  exact ⟨hh.1,hh.2.1,Nat.add_le_add hp.2.2 hh.2.2⟩

end DynamicLexBFS.WordHashCommonBackendBankFront

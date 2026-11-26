module
public import WordHashPreparationCatalog
public import WordHashPhysicalBankCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPreparedBankFront
open WordHashLookupPacket WordHashFlatControl
open WordHashPhysicalStack (State)

-- This is actual bank setup with the preparation-inclusive caller/ABI
-- observers, not a constant multiple assigned to the old setup observer.
def setupProfile {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (fuel value next : Word width) (state : State width) : State width × Nat :=
  let input:=WordHashMaterializedSetup.source limit frame state.store.heap scratch fuel value next
  let incoming:=WordHashCallerIngress.charged input WordHashCallerIngress.program state.store
  let loaded:=WordHashSourcePreparation.caller WordHashCallerIR.argumentCode incoming.1
  let staged:=WordHashSourcePreparation.ABI (WordHashABICallSetup.program destination) loaded.1
  ({state with store:=staged.1},incoming.2+loaded.2+staged.2+16)

theorem setup_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (fuel value next : Word width) (state : State width) :
    (setupProfile limit frame destination scratch fuel value next state).1=
      WordHashPhysicalBank.setup limit frame destination scratch fuel value next state := by
  simp only [setupProfile,WordHashPhysicalBank.setup,WordHashPhysicalCaller.ingress,WordHashPhysicalCaller.raw,
    WordHashPhysicalABI.raw,WordHashSourcePreparation.caller_erasure,WordHashSourcePreparation.ABI_erasure,
    ←WordHashCallerIngress.run_erasure]

def allowance (destination : Bool) : Nat :=
  238+(WordHashPreparationShape.callerSourceOverhead WordHashCallerIR.argumentCode+
      64*WordHashCallerIR.bound WordHashCallerIR.argumentCode)+
    (WordHashPreparationShape.sourceOverhead (WordHashABICallSetup.program destination)+
      64*WordHashMachineABI.bound (WordHashABICallSetup.program destination))+16

theorem setup_charge {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (fuel value next : Word width) (state : State width) :
    (setupProfile limit frame destination scratch fuel value next state).2≤allowance destination := by
  let input:=WordHashMaterializedSetup.source limit frame state.store.heap scratch fuel value next
  let incoming:=WordHashCallerIngress.charged input WordHashCallerIngress.program state.store
  let loaded:=WordHashSourcePreparation.caller WordHashCallerIR.argumentCode incoming.1
  have hi:=WordHashCallerIngress.initialize_work input state.store
  have hl:=WordHashPreparationShape.caller_fixed_source_charge WordHashCallerIR.argumentCode incoming.1
  have hb:=WordHashFlatCaller.work_bound WordHashCallerIR.argumentCode incoming.1
  have hs:=WordHashPreparationShape.ABI_fixed_source_charge (WordHashABICallSetup.program destination) loaded.1
  have ht:=WordHashFlatABI.work_bound (WordHashABICallSetup.program destination) loaded.1
  have hbl:=Nat.mul_le_mul_left 64 hb
  have hbs:=Nat.mul_le_mul_left 64 ht
  change incoming.2+loaded.2+(WordHashSourcePreparation.ABI (WordHashABICallSetup.program destination) loaded.1).2+16≤_
  change incoming.2=238 at hi
  change loaded.2≤_ at hl
  unfold allowance
  omega

def unit : Nat := allowance false+allowance true

theorem allowance_unit (destination : Bool) : allowance destination≤unit := by
  cases destination <;> unfold unit <;> omega

theorem setup_uniform_charge {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (fuel value next : Word width) (state : State width) :
    (setupProfile limit frame destination scratch fuel value next state).2≤unit :=
  Nat.le_trans (setup_charge _ _ _ _ _ _ _ _) (allowance_unit destination)

end DynamicLexBFS.WordHashPreparedBankFront

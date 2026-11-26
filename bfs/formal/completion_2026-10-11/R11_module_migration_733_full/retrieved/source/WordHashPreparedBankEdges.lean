module
public import WordHashPreparedBankFront

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPreparedBankEdges
open WordHashLookupPacket WordHashFlatControl
open WordHashPhysicalStack (State)

def hashedProfile {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (fuel value next : Word width) (reg : WordHashScalarLanguage.Reg) (state : State width) : State width × Nat :=
  let ready:=WordHashPreparedBankFront.setupProfile limit frame destination scratch fuel value next state
  let out:=WordHashInteriorHash.charged (WordHashInteriorHash.program reg) ready.1.store
  ({ready.1 with store:=out.1},ready.2+out.2+6)

theorem hashed_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (fuel value next : Word width) (reg : WordHashScalarLanguage.Reg) (state : State width) :
    (hashedProfile limit frame destination scratch fuel value next reg state).1=
      WordHashPhysicalBank.hashed limit frame destination scratch fuel value next reg state := by
  simp only [hashedProfile,WordHashPreparedBankFront.setup_erasure,←WordHashInteriorHash.run_erasure,
    WordHashPhysicalBank.hashed,WordHashPhysicalABI.hash,WordHashInteriorHash.prepare]

theorem hashed_charge {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (fuel value next : Word width) (reg : WordHashScalarLanguage.Reg) (state : State width) :
    (hashedProfile limit frame destination scratch fuel value next reg state).2≤WordHashPreparedBankFront.unit+23 := by
  have h:=WordHashPreparedBankFront.setup_uniform_charge limit frame destination scratch fuel value next state
  simp only [hashedProfile,WordHashInteriorHash.program_work]
  omega

def returnProfile {width : Nat} (state : State width) : State width × Nat :=
  let out:=WordHashSourcePreparation.caller WordHashInteriorBankCost.returnCode state.store
  ({state with store:=out.1},out.2+8)

theorem return_erasure {width : Nat} (state : State width) :
    (returnProfile state).1=WordHashPhysicalBank.returned state := by
  simp only [returnProfile,WordHashSourcePreparation.caller_erasure,WordHashPhysicalBank.returned,WordHashPhysicalCaller.raw]

def returnAllowance : Nat := WordHashPreparationShape.callerSourceOverhead WordHashInteriorBankCost.returnCode+
  64*WordHashCallerIR.bound WordHashInteriorBankCost.returnCode+8

theorem return_charge {width : Nat} (state : State width) : (returnProfile state).2≤returnAllowance := by
  have h:=WordHashPreparationShape.caller_fixed_source_charge WordHashInteriorBankCost.returnCode state.store
  have hb:=Nat.mul_le_mul_left 64 (WordHashFlatCaller.work_bound WordHashInteriorBankCost.returnCode state.store)
  change (WordHashSourcePreparation.caller WordHashInteriorBankCost.returnCode state.store).2+8≤_
  unfold returnAllowance
  omega

def refreshProfile {width : Nat} (frame : Frame width) (destination : Bool) (headCount liveCount : Word width)
    (scratch : Packet width) (state : State width) : State width × Nat :=
  let bank : WordHashHeapPut.State width:=⟨state.store.heap,headCount,liveCount⟩
  let input:=WordHashInteriorPorts.source frame bank scratch
  let incoming:=WordHashCallerIngress.charged input WordHashCallerIngress.program state.store
  let loaded:=WordHashSourcePreparation.caller WordHashInteriorPorts.loadCode incoming.1
  let out:=WordHashSourcePreparation.ABI (WordHashABIBank.refreshCode destination) loaded.1
  ({state with store:=out.1},incoming.2+loaded.2+out.2+16)

theorem refresh_erasure {width : Nat} (frame : Frame width) (destination : Bool) (headCount liveCount : Word width)
    (scratch : Packet width) (state : State width) :
    (refreshProfile frame destination headCount liveCount scratch state).1=
      WordHashPhysicalBank.refresh frame destination headCount liveCount scratch state := by
  simp only [refreshProfile,WordHashPhysicalBank.refresh,WordHashPhysicalCaller.ingress,WordHashPhysicalCaller.raw,
    WordHashPhysicalABI.raw,WordHashSourcePreparation.caller_erasure,WordHashSourcePreparation.ABI_erasure,
    ←WordHashCallerIngress.run_erasure]

def refreshAllowance (destination : Bool) : Nat :=
  238+(WordHashPreparationShape.callerSourceOverhead WordHashInteriorPorts.loadCode+
      64*WordHashCallerIR.bound WordHashInteriorPorts.loadCode)+
    (WordHashPreparationShape.sourceOverhead (WordHashABIBank.refreshCode destination)+
      64*WordHashMachineABI.bound (WordHashABIBank.refreshCode destination))+16

theorem refresh_charge {width : Nat} (frame : Frame width) (destination : Bool) (headCount liveCount : Word width)
    (scratch : Packet width) (state : State width) :
    (refreshProfile frame destination headCount liveCount scratch state).2≤refreshAllowance destination := by
  let input:=WordHashInteriorPorts.source frame (⟨state.store.heap,headCount,liveCount⟩ : WordHashHeapPut.State width) scratch
  let incoming:=WordHashCallerIngress.charged input WordHashCallerIngress.program state.store
  let loaded:=WordHashSourcePreparation.caller WordHashInteriorPorts.loadCode incoming.1
  have hi:=WordHashCallerIngress.initialize_work input state.store
  have hl:=WordHashPreparationShape.caller_fixed_source_charge WordHashInteriorPorts.loadCode incoming.1
  have hb:=Nat.mul_le_mul_left 64 (WordHashFlatCaller.work_bound WordHashInteriorPorts.loadCode incoming.1)
  have hs:=WordHashPreparationShape.ABI_fixed_source_charge (WordHashABIBank.refreshCode destination) loaded.1
  have ht:=Nat.mul_le_mul_left 64 (WordHashFlatABI.work_bound (WordHashABIBank.refreshCode destination) loaded.1)
  change incoming.2+loaded.2+(WordHashSourcePreparation.ABI (WordHashABIBank.refreshCode destination) loaded.1).2+16≤_
  change incoming.2=238 at hi
  change loaded.2≤_ at hl
  unfold refreshAllowance
  omega

def unit : Nat := WordHashPreparedBankFront.unit+23+returnAllowance+refreshAllowance false+refreshAllowance true

theorem unit_bounds : WordHashPreparedBankFront.unit+23≤unit ∧ returnAllowance≤unit ∧
    (∀ destination,refreshAllowance destination≤unit) := by
  unfold unit
  constructor
  · omega
  · constructor
    · omega
    · intro destination; cases destination <;> omega

theorem hashed_uniform_charge {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (fuel value next : Word width) (reg : WordHashScalarLanguage.Reg) (state : State width) :
    (hashedProfile limit frame destination scratch fuel value next reg state).2≤unit :=
  Nat.le_trans (hashed_charge _ _ _ _ _ _ _ _ _) unit_bounds.1

theorem return_uniform_charge {width : Nat} (state : State width) : (returnProfile state).2≤unit :=
  Nat.le_trans (return_charge _) unit_bounds.2.1

theorem refresh_uniform_charge {width : Nat} (frame : Frame width) (destination : Bool) (headCount liveCount : Word width)
    (scratch : Packet width) (state : State width) :
    (refreshProfile frame destination headCount liveCount scratch state).2≤unit :=
  Nat.le_trans (refresh_charge _ _ _ _ _ _) (unit_bounds.2.2 destination)

end DynamicLexBFS.WordHashPreparedBankEdges

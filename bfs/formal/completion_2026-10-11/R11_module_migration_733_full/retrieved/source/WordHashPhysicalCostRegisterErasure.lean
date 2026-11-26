module
public import WordHashPhysicalRegisterErasure
public import WordHashPhysicalBankCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPhysicalCostRegisterErasure
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashPhysicalStack (State)
open WordHashPhysicalRegisterErasure (withRegisters)

theorem ingress (width : Nat) (input : WordHashCallerIngress.Input width)
    (replacement : WordHashCallerLayout.Registers width) (state : WordHashFlatCaller.Store width) :
    WordHashCallerIngress.charged input WordHashCallerIngress.program {state with registers:=replacement}=
      WordHashCallerIngress.charged input WordHashCallerIngress.program state := by
  apply Prod.ext
  · simp only [←WordHashCallerIngress.run_erasure,WordHashCommonBackendStagingErasure.store_override]
  · rw [WordHashCallerIngress.initialize_work,WordHashCallerIngress.initialize_work]

theorem setup (width : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (fuel value next : Word width)
    (replacement : WordHashCallerLayout.Registers width) (state : State width) :
    WordHashPhysicalBankCost.setupProfile limit frame destination scratch fuel value next (withRegisters replacement state)=
      WordHashPhysicalBankCost.setupProfile limit frame destination scratch fuel value next state := by
  unfold WordHashPhysicalBankCost.setupProfile
  dsimp only [withRegisters]
  rw [ingress]

theorem hashed (width : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (fuel value next : Word width) (reg : WordHashScalarLanguage.Reg)
    (replacement : WordHashCallerLayout.Registers width) (state : State width) :
    WordHashPhysicalBankCost.hashedProfile limit frame destination scratch fuel value next reg (withRegisters replacement state)=
      WordHashPhysicalBankCost.hashedProfile limit frame destination scratch fuel value next reg state := by
  simp only [WordHashPhysicalBankCost.hashedProfile,setup]

theorem unlink (width : Nat) (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (key : Word width)
    (replacement : WordHashCallerLayout.Registers width) (state : State width) :
    WordHashPhysicalBankCost.unlinkProfile base limit frame destination scratch key (withRegisters replacement state)=
      WordHashPhysicalBankCost.unlinkProfile base limit frame destination scratch key state := by
  simp only [WordHashPhysicalBankCost.unlinkProfile,hashed]

theorem plant (width : Nat) (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (location key value : Word width)
    (replacement : WordHashCallerLayout.Registers width) (state : State width) :
    WordHashPhysicalBankCost.plantProfile base limit frame destination scratch location key value (withRegisters replacement state)=
      WordHashPhysicalBankCost.plantProfile base limit frame destination scratch location key value state := by
  simp only [WordHashPhysicalBankCost.plantProfile,hashed]

theorem close (width : Nat) (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (replacement : WordHashCallerLayout.Registers width) (state : State width) :
    WordHashPhysicalBankCost.closeProfile base limit frame destination scratch (withRegisters replacement state)=
      WordHashPhysicalBankCost.closeProfile base limit frame destination scratch state := by
  simp only [WordHashPhysicalBankCost.closeProfile,setup]
end DynamicLexBFS.WordHashPhysicalCostRegisterErasure

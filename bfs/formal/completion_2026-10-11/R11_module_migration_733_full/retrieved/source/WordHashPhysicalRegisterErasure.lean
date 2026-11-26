module
public import WordHashCommonBackendStagingErasure

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPhysicalRegisterErasure
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashPhysicalStack (State)

-- A proof comparison of prior register contents, not an executed replacement.
def withRegisters {dataWidth : Nat} (replacement : WordHashCallerLayout.Registers dataWidth)
    (state : State dataWidth) : State dataWidth :=
  {state with store:={state.store with registers:=replacement}}

theorem ingress (dataWidth : Nat) (input : WordHashCallerIngress.Input dataWidth)
    (replacement : WordHashCallerLayout.Registers dataWidth) (state : State dataWidth) :
    WordHashPhysicalCaller.ingress input WordHashCallerIngress.program (withRegisters replacement state)=
      WordHashPhysicalCaller.ingress input WordHashCallerIngress.program state := by
  unfold WordHashPhysicalCaller.ingress withRegisters
  rw [WordHashCommonBackendStagingErasure.store_override,WordHashCommonBackendStagingErasure.store_override]

theorem setup (dataWidth : Nat) (limit : Word dataWidth) (frame : Frame dataWidth) (destination : Bool)
    (scratch : Packet dataWidth) (fuel value next : Word dataWidth)
    (replacement : WordHashCallerLayout.Registers dataWidth) (state : State dataWidth) :
    WordHashPhysicalBank.setup limit frame destination scratch fuel value next (withRegisters replacement state)=
      WordHashPhysicalBank.setup limit frame destination scratch fuel value next state := by
  have heapSame : (withRegisters replacement state).store.heap=state.store.heap := rfl
  simp only [WordHashPhysicalBank.setup,heapSame,ingress]

theorem hashed (dataWidth : Nat) (limit : Word dataWidth) (frame : Frame dataWidth) (destination : Bool)
    (scratch : Packet dataWidth) (fuel value next : Word dataWidth) (reg : WordHashScalarLanguage.Reg)
    (replacement : WordHashCallerLayout.Registers dataWidth) (state : State dataWidth) :
    WordHashPhysicalBank.hashed limit frame destination scratch fuel value next reg (withRegisters replacement state)=
      WordHashPhysicalBank.hashed limit frame destination scratch fuel value next reg state := by
  simp only [WordHashPhysicalBank.hashed,setup]

theorem query (dataWidth : Nat) (base : Nat) (limit : Word dataWidth) (frame : Frame dataWidth) (destination : Bool)
    (scratch : Packet dataWidth) (key : Word dataWidth)
    (replacement : WordHashCallerLayout.Registers dataWidth) (state : State dataWidth) :
    WordHashPhysicalBank.query base limit frame destination scratch key (withRegisters replacement state)=
      WordHashPhysicalBank.query base limit frame destination scratch key state := by
  simp only [WordHashPhysicalBank.query,hashed]

theorem put (dataWidth : Nat) (base : Nat) (limit : Word dataWidth) (frame : Frame dataWidth) (destination : Bool)
    (scratch : Packet dataWidth) (key value : Word dataWidth)
    (replacement : WordHashCallerLayout.Registers dataWidth) (state : State dataWidth) :
    WordHashPhysicalBank.put base limit frame destination scratch key value (withRegisters replacement state)=
      WordHashPhysicalBank.put base limit frame destination scratch key value state := by
  simp only [WordHashPhysicalBank.put,hashed]

theorem unlink (dataWidth : Nat) (base : Nat) (limit : Word dataWidth) (frame : Frame dataWidth) (destination : Bool)
    (scratch : Packet dataWidth) (key : Word dataWidth)
    (replacement : WordHashCallerLayout.Registers dataWidth) (state : State dataWidth) :
    WordHashPhysicalBank.unlink base limit frame destination scratch key (withRegisters replacement state)=
      WordHashPhysicalBank.unlink base limit frame destination scratch key state := by
  simp only [WordHashPhysicalBank.unlink,hashed]

theorem plant (dataWidth : Nat) (base : Nat) (limit : Word dataWidth) (frame : Frame dataWidth) (destination : Bool)
    (scratch : Packet dataWidth) (location key value : Word dataWidth)
    (replacement : WordHashCallerLayout.Registers dataWidth) (state : State dataWidth) :
    WordHashPhysicalBank.plant base limit frame destination scratch location key value (withRegisters replacement state)=
      WordHashPhysicalBank.plant base limit frame destination scratch location key value state := by
  simp only [WordHashPhysicalBank.plant,hashed]

theorem close (dataWidth : Nat) (base : Nat) (limit : Word dataWidth) (frame : Frame dataWidth) (destination : Bool)
    (scratch : Packet dataWidth)
    (replacement : WordHashCallerLayout.Registers dataWidth) (state : State dataWidth) :
    WordHashPhysicalBank.close base limit frame destination scratch (withRegisters replacement state)=
      WordHashPhysicalBank.close base limit frame destination scratch state := by
  simp only [WordHashPhysicalBank.close,setup]

end DynamicLexBFS.WordHashPhysicalRegisterErasure

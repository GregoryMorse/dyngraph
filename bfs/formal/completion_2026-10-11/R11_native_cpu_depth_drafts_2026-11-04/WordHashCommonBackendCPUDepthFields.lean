module
public import WordHashCommonBackendCPUUnlinkRound
public import WordHashCommonBackendDepthTest

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUDepthFields
open WordHashLookupPacket (Word)
open WordHashCommonLayout (width)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUPrimitive (ordinary)
open WordHashCommonBackendOwnedCaller (State CPURegister)

def register : CPURegister := .existing (.existing (.existing .depth))

def project (dataWidth : Nat) (state : State dataWidth) : WordHashCommonBackendDepth.State dataWidth :=
  ⟨backend dataWidth state,state.current.control.bank.depth⟩

def lift (dataWidth : Nat) (state : State dataWidth) (next : WordHashCommonBackendDepth.State dataWidth) : State dataWidth :=
  let replaced:=WordHashCommonBackendCPUFields.lift dataWidth state next.backend
  {replaced with current:={replaced.current with control:={replaced.current.control with
    bank:={replaced.current.control.bank with depth:=next.depth}}}}

def frame (dataWidth : Nat) (state : State dataWidth) :=
  (state.current.limit,state.current.control.counters,state.current.control.bank.bank.incoming,state.owned)

def readCode (dataWidth : Nat) (destination : WordHashCommonPrimitive.Register) : WordHashCommonBackendCPUProgram.Program dataWidth :=
  .instruction (.move (ordinary destination) register)

def captureCode (dataWidth : Nat) (source : WordHashCommonPrimitive.Register) : WordHashCommonBackendCPUProgram.Program dataWidth :=
  .instruction (.move register (ordinary source))

theorem get_depth (dataWidth : Nat) (state : State dataWidth) :
    WordHashCommonBackendCPULenses.get state register=(project dataWidth state).depth := rfl

theorem project_lift (dataWidth : Nat) (state : State dataWidth) (next : WordHashCommonBackendDepth.State dataWidth) :
    project dataWidth (lift dataWidth state next)=next := rfl

theorem lift_project (dataWidth : Nat) (state : State dataWidth) : lift dataWidth state (project dataWidth state)=state := rfl

theorem frame_lift (dataWidth : Nat) (state : State dataWidth) (next : WordHashCommonBackendDepth.State dataWidth) :
    frame dataWidth (lift dataWidth state next)=frame dataWidth state := rfl

theorem backend_lift (dataWidth : Nat) (state : State dataWidth) (next : WordHashCommonBackendDepth.State dataWidth) :
    backend dataWidth (lift dataWidth state next)=next.backend := rfl

theorem read_effect (dataWidth : Nat) (destination : WordHashCommonPrimitive.Register) (state : State dataWidth) :
    (WordHashCommonBackendCPUProgram.logical (readCode dataWidth destination) state).1=
      lift dataWidth state (WordHashCommonBackendDepth.execute (.read destination) (project dataWidth state)).1 := rfl

theorem capture_effect (dataWidth : Nat) (source : WordHashCommonPrimitive.Register) (state : State dataWidth) :
    (WordHashCommonBackendCPUProgram.logical (captureCode dataWidth source) state).1=
      lift dataWidth state (WordHashCommonBackendDepth.execute (.capture source) (project dataWidth state)).1 := rfl

def Typed (dataWidth : Nat) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (depth : Word dataWidth) : Prop :=
  physical.core.memory (WordHashCommonBackendCPUStorage.address dataWidth register)=WordHashCommonRAM.data (layout dataWidth budget) depth

theorem typed_iff (dataWidth : Nat) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : State dataWidth) (depth : Word dataWidth)
    (bank : WordHashCommonBackendCPUInstructions.Rep dataWidth physical.core.memory logical) :
    Typed dataWidth physical depth ↔ (project dataWidth logical).depth=WordHashCommonRAM.data (layout dataWidth budget) depth := by
  unfold Typed
  rw [bank.bank register,get_depth]

end DynamicLexBFS.WordHashCommonBackendCPUDepthFields

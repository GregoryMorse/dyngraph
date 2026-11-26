module
public import WordHashCommonBackendArgumentStage

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendStagingErasure
open WordHashLookupPacket (Word Packet)
open WordHashCommonBackendArgumentStage (reference)

theorem store_override {dataWidth : Nat} (input : WordHashCallerIngress.Input dataWidth)
    (state : WordHashFlatCaller.Store dataWidth) :
    WordHashCallerIngress.run input WordHashCallerIngress.program state=
      ⟨fun location=>WordHashCallerIngress.read input (WordHashCallerIngress.sourceFor location),state.heap⟩ := by
  have hr : (WordHashCallerIngress.run input WordHashCallerIngress.program state).registers=
      fun location=>WordHashCallerIngress.read input (WordHashCallerIngress.sourceFor location) := by
    funext location
    simp only [WordHashCallerIngress.program,WordHashCallerIngress.register_output,
      ite_eq_left (WordHashCallerLayout.locations_complete location)]
  change WordHashFlatCaller.Store.mk
    (WordHashCallerIngress.run input WordHashCallerIngress.program state).registers
    (WordHashCallerIngress.run input WordHashCallerIngress.program state).heap=_
  rw [hr,WordHashCallerIngress.heap_output]

theorem ingress_reference {dataWidth : Nat} (destination : Bool) (input : WordHashCallerIngress.Input dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) :
    WordHashPhysicalCaller.ingress input WordHashCallerIngress.program (reference destination physical)=
      WordHashPhysicalCaller.ingress input WordHashCallerIngress.program physical := by
  unfold WordHashPhysicalCaller.ingress
  rw [store_override,store_override] <;> rfl

theorem setup_reference {dataWidth : Nat} (limit : Word dataWidth) (frame : WordHashFlatControl.Frame dataWidth)
    (destination stagedDestination : Bool) (scratch : Packet dataWidth) (fuel value next : Word dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) :
    WordHashPhysicalBank.setup limit frame destination scratch fuel value next (reference stagedDestination physical)=
      WordHashPhysicalBank.setup limit frame destination scratch fuel value next physical := by
  have hh : (reference stagedDestination physical).store.heap=physical.store.heap := rfl
  simp only [WordHashPhysicalBank.setup,ingress_reference,hh]

theorem hashed_reference {dataWidth : Nat} (limit : Word dataWidth) (frame : WordHashFlatControl.Frame dataWidth)
    (destination stagedDestination : Bool) (scratch : Packet dataWidth) (fuel value next : Word dataWidth)
    (reg : WordHashScalarLanguage.Reg) (physical : WordHashPhysicalStack.State dataWidth) :
    WordHashPhysicalBank.hashed limit frame destination scratch fuel value next reg (reference stagedDestination physical)=
      WordHashPhysicalBank.hashed limit frame destination scratch fuel value next reg physical := by
  simp only [WordHashPhysicalBank.hashed,setup_reference]

theorem query_reference {dataWidth : Nat} (base : Nat) (limit : Word dataWidth) (frame : WordHashFlatControl.Frame dataWidth)
    (destination stagedDestination : Bool) (scratch : Packet dataWidth) (key : Word dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) :
    WordHashPhysicalBank.query base limit frame destination scratch key (reference stagedDestination physical)=
      WordHashPhysicalBank.query base limit frame destination scratch key physical := by
  simp only [WordHashPhysicalBank.query,hashed_reference]

theorem put_reference {dataWidth : Nat} (base : Nat) (limit : Word dataWidth) (frame : WordHashFlatControl.Frame dataWidth)
    (destination stagedDestination : Bool) (scratch : Packet dataWidth) (key value : Word dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) :
    WordHashPhysicalBank.put base limit frame destination scratch key value (reference stagedDestination physical)=
      WordHashPhysicalBank.put base limit frame destination scratch key value physical := by
  simp only [WordHashPhysicalBank.put,hashed_reference]

theorem unlink_reference {dataWidth : Nat} (base : Nat) (limit : Word dataWidth) (frame : WordHashFlatControl.Frame dataWidth)
    (destination stagedDestination : Bool) (scratch : Packet dataWidth) (key : Word dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) :
    WordHashPhysicalBank.unlink base limit frame destination scratch key (reference stagedDestination physical)=
      WordHashPhysicalBank.unlink base limit frame destination scratch key physical := by
  simp only [WordHashPhysicalBank.unlink,hashed_reference]

theorem plant_reference {dataWidth : Nat} (base : Nat) (limit : Word dataWidth) (frame : WordHashFlatControl.Frame dataWidth)
    (destination stagedDestination : Bool) (scratch : Packet dataWidth) (location key value : Word dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) :
    WordHashPhysicalBank.plant base limit frame destination scratch location key value (reference stagedDestination physical)=
      WordHashPhysicalBank.plant base limit frame destination scratch location key value physical := by
  simp only [WordHashPhysicalBank.plant,hashed_reference]

theorem close_reference {dataWidth : Nat} (base : Nat) (limit : Word dataWidth) (frame : WordHashFlatControl.Frame dataWidth)
    (destination stagedDestination : Bool) (scratch : Packet dataWidth) (physical : WordHashPhysicalStack.State dataWidth) :
    WordHashPhysicalBank.close base limit frame destination scratch (reference stagedDestination physical)=
      WordHashPhysicalBank.close base limit frame destination scratch physical := by
  simp only [WordHashPhysicalBank.close,setup_reference]

end DynamicLexBFS.WordHashCommonBackendStagingErasure

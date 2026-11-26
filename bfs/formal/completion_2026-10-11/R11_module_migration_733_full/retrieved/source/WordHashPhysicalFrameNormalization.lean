module
public import WordHashPhysicalRegisterErasure
public import WordHashCommonBackendOwnedEraseUnlink

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPhysicalFrameNormalization
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashPhysicalStack (State)
open WordHashPhysicalRegisterErasure (withRegisters)

attribute [local irreducible] WordHashPhysicalBank.unlink WordHashPhysicalBank.plant WordHashPhysicalBank.close

theorem current_frame (dataWidth : Nat) (frame : Frame dataWidth) (destination : Bool)
    (heads lives : Word dataWidth) (scratch : Packet dataWidth) (state : State dataWidth) :
    (WordHashFlatABI.view (WordHashPhysicalBank.refresh frame destination heads lives scratch state).store).frame=
      WordHashFrameCounters.update frame destination ⟨state.store.heap,heads,lives⟩ := by
  rw [WordHashCommonBackendRetainedBinding.refresh_store]
  change WordHashInteriorPorts.refresh frame destination ⟨state.store.heap,heads,lives⟩ scratch=_
  rw [WordHashInteriorPorts.refresh_equal,WordHashMaterializedBank.refresh_erasure]
  exact (WordHashABIBank.refresh_refinement frame destination ⟨state.store.heap,heads,lives⟩ scratch).1

theorem refresh_heap (dataWidth : Nat) (frame : Frame dataWidth) (destination : Bool)
    (heads lives : Word dataWidth) (scratch : Packet dataWidth) (state : State dataWidth) :
    (WordHashPhysicalBank.refresh frame destination heads lives scratch state).store.heap=state.store.heap := by
  rw [WordHashCommonBackendRetainedBinding.refresh_store]
  exact WordHashInteriorPorts.heap_preserved frame destination ⟨state.store.heap,heads,lives⟩ scratch

theorem refresh_comparison (dataWidth : Nat) (frame other : Frame dataWidth) (destination : Bool)
    (heads lives : Word dataWidth) (scratch : Packet dataWidth) (state : State dataWidth) :
    WordHashPhysicalBank.refresh frame destination heads lives scratch state=
      withRegisters (WordHashPhysicalBank.refresh frame destination heads lives scratch state).store.registers
        (WordHashPhysicalBank.refresh other destination heads lives scratch state) := by
  change State.mk
      ⟨(WordHashPhysicalBank.refresh frame destination heads lives scratch state).store.registers,
        (WordHashPhysicalBank.refresh frame destination heads lives scratch state).store.heap⟩ state.sp state.saved state.cursor=
    State.mk
      ⟨(WordHashPhysicalBank.refresh frame destination heads lives scratch state).store.registers,
        (WordHashPhysicalBank.refresh other destination heads lives scratch state).store.heap⟩ state.sp state.saved state.cursor
  exact congrArg (fun heap=>State.mk
    ⟨(WordHashPhysicalBank.refresh frame destination heads lives scratch state).store.registers,heap⟩
    state.sp state.saved state.cursor)
    ((refresh_heap dataWidth frame destination heads lives scratch state).trans
      (refresh_heap dataWidth other destination heads lives scratch state).symm)

theorem refreshed_frame_update (dataWidth : Nat) (frame : Frame dataWidth) (destination : Bool)
    (prior : WordHashHeapPut.State dataWidth) (heads lives : Word dataWidth) (scratch : Packet dataWidth)
    (state : State dataWidth) :
    (WordHashFlatABI.view (WordHashPhysicalBank.refresh (WordHashFrameCounters.update frame destination prior)
      destination heads lives scratch state).store).frame=
    (WordHashFlatABI.view (WordHashPhysicalBank.refresh frame destination heads lives scratch state).store).frame := by
  rw [current_frame,current_frame]
  cases destination <;> rfl

theorem unlink_frame_update (dataWidth : Nat) (base : Nat) (limit : Word dataWidth)
    (frame : Frame dataWidth) (destination : Bool) (prior : WordHashHeapPut.State dataWidth)
    (heads lives : Word dataWidth) (scratch : Packet dataWidth) (key : Word dataWidth) (state : State dataWidth) :
    WordHashPhysicalErase.unlink base limit (WordHashFrameCounters.update frame destination prior)
      destination heads lives scratch key state=
    WordHashPhysicalErase.unlink base limit frame destination heads lives scratch key state := by
  unfold WordHashPhysicalErase.unlink
  dsimp only
  rw [refreshed_frame_update]
  rw [refresh_comparison dataWidth (WordHashFrameCounters.update frame destination prior) frame
    destination heads lives scratch state]
  exact WordHashPhysicalRegisterErasure.unlink dataWidth base limit _ destination scratch key _ _

theorem plant_frame_update (dataWidth : Nat) (base : Nat) (limit : Word dataWidth)
    (frame : Frame dataWidth) (destination : Bool) (prior : WordHashHeapPut.State dataWidth)
    (heads lives : Word dataWidth) (scratch : Packet dataWidth) (location key value : Word dataWidth)
    (state : State dataWidth) :
    WordHashPhysicalErase.plant base limit (WordHashFrameCounters.update frame destination prior)
      destination heads lives scratch location key value state=
    WordHashPhysicalErase.plant base limit frame destination heads lives scratch location key value state := by
  unfold WordHashPhysicalErase.plant
  dsimp only
  rw [refreshed_frame_update]
  rw [refresh_comparison dataWidth (WordHashFrameCounters.update frame destination prior) frame
    destination heads lives scratch state]
  exact WordHashPhysicalRegisterErasure.plant dataWidth base limit _ destination scratch location key value _ _

theorem close_frame_update (dataWidth : Nat) (base : Nat) (limit : Word dataWidth)
    (frame : Frame dataWidth) (destination : Bool) (prior : WordHashHeapPut.State dataWidth)
    (heads lives : Word dataWidth) (scratch : Packet dataWidth) (state : State dataWidth) :
    WordHashPhysicalErase.close base limit (WordHashFrameCounters.update frame destination prior)
      destination heads lives scratch state=
    WordHashPhysicalErase.close base limit frame destination heads lives scratch state := by
  unfold WordHashPhysicalErase.close
  dsimp only
  rw [refreshed_frame_update]
  rw [refresh_comparison dataWidth (WordHashFrameCounters.update frame destination prior) frame
    destination heads lives scratch state]
  exact WordHashPhysicalRegisterErasure.close dataWidth base limit _ destination scratch _ _

theorem protected_frame_update (dataWidth : Nat) (again : Bool) (base : Nat) (limit : Word dataWidth)
    (frame : Frame dataWidth) (destination : Bool) (prior : WordHashHeapPut.State dataWidth)
    (heads lives : Word dataWidth) (scratch : Packet dataWidth) (key : Word dataWidth) (state : State dataWidth) :
    WordHashPhysicalErase.protectedCall again base limit (WordHashFrameCounters.update frame destination prior)
      destination heads lives scratch key state=
    WordHashPhysicalErase.protectedCall again base limit frame destination heads lives scratch key state := by
  simp only [WordHashPhysicalErase.protectedCall,unlink_frame_update]

theorem found_frame_update (dataWidth : Nat) (last : Bool) (base : Nat) (limit : Word dataWidth)
    (frame : Frame dataWidth) (destination : Bool) (prior : WordHashHeapPut.State dataWidth)
    (heads lives : Word dataWidth) (scratch : Packet dataWidth) (state : State dataWidth) :
    WordHashPhysicalErase.found last base limit (WordHashFrameCounters.update frame destination prior)
      destination heads lives scratch state=
    WordHashPhysicalErase.found last base limit frame destination heads lives scratch state := by
  simp only [WordHashPhysicalErase.found,protected_frame_update,plant_frame_update,close_frame_update]

theorem inside_frame_update (dataWidth : Nat) (base : Nat) (limit : Word dataWidth)
    (frame : Frame dataWidth) (destination : Bool) (prior : WordHashHeapPut.State dataWidth)
    (scratch : Packet dataWidth) (state : State dataWidth) :
    WordHashPhysicalErase.inside base limit (WordHashFrameCounters.update frame destination prior) destination scratch state=
      WordHashPhysicalErase.inside base limit frame destination scratch state := by
  simp only [WordHashPhysicalErase.inside,found_frame_update]

theorem inside_outcome_frame_update (dataWidth : Nat) (base : Nat) (limit : Word dataWidth)
    (frame : Frame dataWidth) (destination : Bool) (prior : WordHashHeapPut.State dataWidth)
    (scratch : Packet dataWidth) (state : State dataWidth) :
    WordHashPhysicalErase.insideOutcome base limit (WordHashFrameCounters.update frame destination prior) destination scratch state=
      WordHashPhysicalErase.insideOutcome base limit frame destination scratch state := by
  simp only [WordHashPhysicalErase.insideOutcome,found_frame_update]

end DynamicLexBFS.WordHashPhysicalFrameNormalization

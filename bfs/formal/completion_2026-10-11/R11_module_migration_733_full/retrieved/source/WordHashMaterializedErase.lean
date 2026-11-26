module
public import WordHashMaterializedBank
public import WordHashABIErase

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashMaterializedErase
open WordHashLookupPacket WordHashFlatControl
open WordHashWordProgram (Context Machine)
open WordHashControlFrames (live)
attribute [local irreducible] WordHashABIBank.refresh
def unlink {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) : WordHashHeapPut.State width :=
  WordHashMaterializedBank.unlink limit (WordHashMaterializedBank.refresh frame destination bank scratch) destination bank.memory scratch key
theorem unlink_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) :
    unlink limit frame destination bank scratch key=(WordHashABIErase.unlink limit frame destination bank scratch key).bank := by
  simp only [unlink,WordHashABIErase.unlink,WordHashABIErase.withCounters,
    WordHashMaterializedBank.refresh_erasure,WordHashMaterializedBank.unlink_erasure]
def plant {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (location key value : Word width) : WordHashHeapPut.State width :=
  WordHashMaterializedBank.plant limit (WordHashMaterializedBank.refresh frame destination bank scratch) destination bank.memory scratch location key value
theorem plant_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (location key value : Word width) :
    plant limit frame destination bank scratch location key value=(WordHashABIErase.plant limit frame destination bank scratch location key value).bank := by
  simp only [plant,WordHashABIErase.plant,WordHashABIErase.withCounters,
    WordHashMaterializedBank.refresh_erasure,WordHashMaterializedBank.plant_erasure]
def close {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) : WordHashHeapPut.State width :=
  WordHashMaterializedBank.close limit (WordHashMaterializedBank.refresh frame destination bank scratch) destination bank.memory scratch
theorem close_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) :
    close limit frame destination bank scratch=(WordHashABIErase.close limit frame destination bank scratch).bank := by
  simp only [close,WordHashABIErase.close,WordHashABIErase.withCounters,
    WordHashMaterializedBank.refresh_erasure,WordHashMaterializedBank.close_erasure]
def inside {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (scratch : Packet width)
    (ctx : Context width) (state : Machine width) : WordHashHeapPut.State width :=
  let bank : WordHashHeapPut.State width:=⟨state.memory,ctx.initialized,ctx.live⟩
  let searched:=WordHashErasedKernels.query ctx state
  if WordHashErasedWordProgram.test ctx searched.1 WordHashWordErase.missing then bank else
    let tailInput : Machine width:={searched.1 with packet:={searched.1.packet with cursor:=ctx.live}}
    let loaded:=WordHashErasedWordProgram.run ctx WordHashWordRecordLoad.loadCode tailInput
    if WordHashErasedWordProgram.test ctx loaded WordHashWordErase.loadMissing then bank else
      let location:=WordHashErasedWordProgram.evaluate ctx searched.1 (.subtract (.register .cursor) (.literal 1))
      let lastSlot:=WordHashErasedWordProgram.evaluate ctx loaded (.subtract (.metadata .live) (.literal 1))
      let first:=unlink limit frame destination bank scratch state.packet.value
      if location.val=lastSlot.val then close limit frame destination first scratch else
        let second:=unlink limit frame destination first scratch loaded.packet.key
        let planted:=plant limit frame destination second scratch location loaded.packet.key loaded.packet.value
        close limit frame destination planted scratch
theorem inside_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (scratch : Packet width)
    (ctx : Context width) (state : Machine width) :
    inside limit frame destination scratch ctx state=(WordHashABIErase.inside limit frame destination scratch ctx state).1.bank := by
  simp only [inside,WordHashABIErase.inside,WordHashErasedKernels.query_erasure,
    WordHashErasedWordProgram.test_erasure,WordHashErasedWordProgram.run_erasure,WordHashErasedWordProgram.evaluate_erasure,
    unlink_erasure,plant_erasure,close_erasure]
  split
  · rfl
  · split
    · rfl
    · split <;> rfl
def erase {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) : WordHashHeapPut.State width :=
  let ready:=WordHashMaterializedBank.hashed limit frame destination heap scratch (live frame destination) key (word width 0) .value
  inside limit frame destination scratch ready.context ready.machine
theorem erase_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) :
    erase limit frame destination heap scratch key=(WordHashABIErase.erase limit frame destination heap scratch key).1.bank := by
  have h:=WordHashMaterializedBank.hashed_erasure limit frame destination heap scratch (live frame destination) key (word width 0) .value
  simp only [erase,WordHashABIErase.erase,h.1,h.2,inside_erasure]
end DynamicLexBFS.WordHashMaterializedErase

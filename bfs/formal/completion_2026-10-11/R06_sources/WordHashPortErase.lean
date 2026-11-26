import WordHashPortBank
import WordHashCallerErase
set_option autoImplicit false
namespace DynamicLexBFS.WordHashPortErase
open WordHashLookupPacket WordHashFlatControl
open WordHashWordProgram (Context Machine)
open WordHashControlFrames (live)
open WordHashPortBank (Call)
def unlink {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) : WordHashHeapPut.State width × List (Call width) :=
  WordHashPortBank.unlink limit (WordHashCallerBank.refresh frame destination bank scratch) destination bank.memory scratch key
theorem unlink_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) :
    (unlink limit frame destination bank scratch key).1=WordHashCallerErase.unlink limit frame destination bank scratch key ∧
      (unlink limit frame destination bank scratch key).2.length=1 := by
  exact WordHashPortBank.unlink_erasure limit (WordHashCallerBank.refresh frame destination bank scratch) destination bank.memory scratch key
def plant {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (location key value : Word width) : WordHashHeapPut.State width × List (Call width) :=
  WordHashPortBank.plant limit (WordHashCallerBank.refresh frame destination bank scratch) destination bank.memory scratch location key value
theorem plant_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (location key value : Word width) :
    (plant limit frame destination bank scratch location key value).1=WordHashCallerErase.plant limit frame destination bank scratch location key value ∧
      (plant limit frame destination bank scratch location key value).2.length=1 := by
  exact WordHashPortBank.plant_erasure limit (WordHashCallerBank.refresh frame destination bank scratch) destination bank.memory scratch location key value
def close {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) : WordHashHeapPut.State width × List (Call width) :=
  WordHashPortBank.close limit (WordHashCallerBank.refresh frame destination bank scratch) destination bank.memory scratch
theorem close_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) :
    (close limit frame destination bank scratch).1=WordHashCallerErase.close limit frame destination bank scratch ∧
      (close limit frame destination bank scratch).2.length=1 := by
  exact WordHashPortBank.close_erasure limit (WordHashCallerBank.refresh frame destination bank scratch) destination bank.memory scratch
def inside {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (scratch : Packet width)
    (ctx : Context width) (state : Machine width) : WordHashHeapPut.State width × List (Call width) :=
  let bank : WordHashHeapPut.State width:=⟨state.memory,ctx.initialized,ctx.live⟩
  let searched:=WordHashErasedKernels.query ctx state
  if WordHashErasedWordProgram.test ctx searched.1 WordHashWordErase.missing then (bank,[]) else
    let loaded:=WordHashErasedWordProgram.run ctx WordHashWordRecordLoad.loadCode
      {searched.1 with packet:={searched.1.packet with cursor:=ctx.live}}
    if WordHashErasedWordProgram.test ctx loaded WordHashWordErase.loadMissing then (bank,[]) else
      let location:=WordHashErasedWordProgram.evaluate ctx searched.1 (.subtract (.register .cursor) (.literal 1))
      let lastSlot:=WordHashErasedWordProgram.evaluate ctx loaded (.subtract (.metadata .live) (.literal 1))
      let first:=unlink limit frame destination bank scratch state.packet.value
      if location.val=lastSlot.val then
        let closed:=close limit frame destination first.1 scratch
        (closed.1,first.2++closed.2)
      else
        let second:=unlink limit frame destination first.1 scratch loaded.packet.key
        let planted:=plant limit frame destination second.1 scratch location loaded.packet.key loaded.packet.value
        let closed:=close limit frame destination planted.1 scratch
        (closed.1,first.2++second.2++planted.2++closed.2)
theorem inside_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (scratch : Packet width)
    (ctx : Context width) (state : Machine width) :
    (inside limit frame destination scratch ctx state).1=WordHashCallerErase.inside limit frame destination scratch ctx state := by
  simp only [inside,WordHashCallerErase.inside,
    (fun bank key=>(unlink_erasure limit frame destination bank scratch key).1),
    (fun bank location key value=>(plant_erasure limit frame destination bank scratch location key value).1),
    (fun bank=>(close_erasure limit frame destination bank scratch).1)]
  repeat' first | rfl | (split <;> try simp_all only [])
theorem inside_trace_bound {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (scratch : Packet width)
    (ctx : Context width) (state : Machine width) :
    (inside limit frame destination scratch ctx state).2.length+1≤
      2*((WordHashABIErase.inside limit frame destination scratch ctx state).2+1) := by
  simp only [inside,WordHashABIErase.inside,WordHashErasedKernels.query_erasure,
    WordHashErasedWordProgram.test_erasure,WordHashErasedWordProgram.run_erasure,WordHashErasedWordProgram.evaluate_erasure]
  split
  · change 1≤2;omega
  · split
    · change 1≤2;omega
    · split <;>
        simp only [List.length_append,
          (fun bank key=>(unlink_erasure limit frame destination bank scratch key).2),
          (fun bank location key value=>(plant_erasure limit frame destination bank scratch location key value).2),
          (fun bank=>(close_erasure limit frame destination bank scratch).2)] <;> omega

def erase {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) : WordHashHeapPut.State width × List (Call width) :=
  let ready:=WordHashPortBank.hashed limit frame destination heap scratch (live frame destination) key (word width 0) .value
  let out:=inside limit frame destination scratch ready.1.context ready.1.machine
  (out.1,ready.2++out.2)
theorem erase_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) :
    (erase limit frame destination heap scratch key).1=WordHashCallerErase.erase limit frame destination heap scratch key := by
  have h:=WordHashPortBank.hashed_erasure limit frame destination heap scratch (live frame destination) key (word width 0) .value
  simp only [erase,WordHashCallerErase.erase,h.1,inside_erasure]
theorem erase_trace_bound {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) :
    (erase limit frame destination heap scratch key).2.length≤
      2*(WordHashABIErase.erase limit frame destination heap scratch key).2 := by
  let ready:=WordHashPortBank.hashed limit frame destination heap scratch (live frame destination) key (word width 0) .value
  have hp:=WordHashPortBank.hashed_erasure limit frame destination heap scratch (live frame destination) key (word width 0) .value
  have hc:=WordHashCallerBank.hashed_erasure limit frame destination heap scratch (live frame destination) key (word width 0) .value
  have hi:=inside_trace_bound limit frame destination scratch ready.1.context ready.1.machine
  dsimp only [ready] at hi
  rw [hp.1,hc.1,hc.2] at hi
  unfold erase WordHashABIErase.erase
  dsimp only
  rw [List.length_append,hp.2,hp.1,hc.1,hc.2]
  omega
end DynamicLexBFS.WordHashPortErase

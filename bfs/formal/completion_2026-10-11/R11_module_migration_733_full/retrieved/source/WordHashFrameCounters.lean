module
public import WordHashFramedBank

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashFrameCounters
open WordHashLookupPacket WordHashWordProgram WordHashControlFrames WordHashFlatControl

def update {width : Nat} (frame : Frame width) (destination : Bool) (bank : WordHashHeapPut.State width) : Frame width :=
  if destination then {frame with otherHead:=bank.headCount,otherCount:=bank.liveCount}
  else {frame with head:=bank.headCount,count:=bank.liveCount}

def code (destination : Bool) : Code :=
  .sequence (.store (.literal (if destination then 9 else 7)) (.metadata .start))
    (.store (.literal (if destination then 10 else 8)) (.metadata .capacity))

def snapshot {width : Nat} (view : Word width → Word width) : Frame width :=
  ⟨view (word width 0),view (word width 1),view (word width 2),view (word width 3),view (word width 4),
    view (word width 5),view (word width 6),view (word width 7),view (word width 8),view (word width 9),
    view (word width 10),view (word width 11),view (word width 12),view (word width 13),view (word width 14)⟩

theorem program_refinement {width : Nat} (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (hw : 14<2^width) :
    let out:=run (⟨bank.headCount,bank.liveCount,word width 0,word width 0⟩ : Context width)
      (code destination) ⟨scratch,memory frame⟩
    out.1.packet=scratch ∧ snapshot out.1.memory=update frame destination bank ∧ out.2=7 := by
  cases destination <;>
    simp (disch:=omega) [code,update,snapshot,run,evaluate,contextGet,WordHashHeapSlices.write,
      memory,pack,List.getElem?_cons_zero,word_value,Fin.ext_iff]

def refresh {width : Nat} (frame : Frame width) (destination : Bool) (bank : WordHashHeapPut.State width)
    (scratch : Packet width) : Frame width × Nat :=
  let out:=run (⟨bank.headCount,bank.liveCount,word width 0,word width 0⟩ : Context width)
    (code destination) ⟨scratch,memory frame⟩
  (snapshot out.1.memory,out.2+1)

theorem refresh_refinement {width : Nat} (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (hw : 14<2^width) :
    (refresh frame destination bank scratch).1=update frame destination bank ∧
      (refresh frame destination bank scratch).2=8 := by
  have h:=program_refinement frame destination bank scratch hw
  dsimp only at h
  unfold refresh
  dsimp only
  rw [h.2.1,h.2.2]
  exact ⟨rfl,rfl⟩

theorem static_fields {width : Nat} (frame : Frame width) (destination query : Bool) (bank : WordHashHeapPut.State width) :
    slot (update frame destination bank) query=slot frame query ∧
      capacity (update frame destination bank) query=capacity frame query ∧
      metadata (update frame destination bank) query=metadata frame query := by
  cases destination <;> cases query <;> exact ⟨rfl,rfl,rfl⟩

theorem bank_updated {width : Nat} (frame : Frame width) (destination : Bool) (bank : WordHashHeapPut.State width) :
    WordHashControlFrames.bank (update frame destination bank) destination bank.memory=bank := by
  cases destination <;> cases bank <;> rfl

end DynamicLexBFS.WordHashFrameCounters

module
public import WordHashABIBank
public import WordHashBankBackend

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashABIErase
open WordHashLookupPacket WordHashWordProgram WordHashWordFields WordHashControlFrames WordHashFlatControl WordHashFrameCounters
open WordHashSeedMetadata (DescriptorRep)

def withCounters {width : Nat} (frame : Frame width) (destination : Bool) (bank : WordHashHeapPut.State width)
    (scratch : Packet width) (execute : Frame width → WordHashWordErase.Outcome width) : WordHashWordErase.Outcome width :=
  let current:=WordHashABIBank.refresh frame destination bank scratch
  let out:=execute current.1
  {out with work:=out.work+current.2}

theorem counter_call {width : Nat} (frame : Frame width) (destination : Bool) (bank : WordHashHeapPut.State width)
    (scratch : Packet width) (execute : Frame width → WordHashWordErase.Outcome width)
    (reference : WordHashWordErase.Outcome width) (charge : Frame width → Nat) (bound : Nat)
    (_hw : 14<2^width)
    (he : execute (update frame destination bank)={reference with work:=reference.work+charge (update frame destination bank)})
    (hb : charge (update frame destination bank)≤bound) :
    withCounters frame destination bank scratch execute=
      {reference with work:=reference.work+(charge (update frame destination bank)+5)} ∧
      charge (update frame destination bank)+5≤bound+5 := by
  have hr:=WordHashABIBank.refresh_refinement frame destination bank scratch
  unfold withCounters
  dsimp only
  rw [hr.1,hr.2,he]
  simp only [Nat.add_assoc]
  exact ⟨True.intro,by omega⟩

def unlinkCharge {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) : Nat :=
  (WordHashABIBank.hashed limit frame destination bank.memory scratch (live frame destination) key (word width 0) .value).work

def plantCharge {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (location key value : Word width) : Nat :=
  (WordHashABIBank.hashed limit frame destination bank.memory scratch key value location .fuel).work

def closeCharge {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) : Nat :=
  (WordHashABICallSetup.assemble limit frame destination bank.memory scratch (live frame destination) (word width 0) (word width 0)).work

def unlink {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) : WordHashWordErase.Outcome width :=
  withCounters frame destination bank scratch (fun current=>WordHashABIBank.unlink limit current destination bank.memory scratch key)

theorem unlink_refinement {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) (cap : Nat) (bucketHash : Word width → Fin cap)
    (hw : 14<2^width) (hb : 1+7*limit.val<2^width) (hc : (capacity frame destination).val=cap)
    (hm : DescriptorRep (metadata frame destination) cap bucketHash) :
    unlink limit frame destination bank scratch key=
      {WordHashWordErase.unlink (WordHashABIBank.start limit frame destination) cap bucketHash bank key with
        work:=(WordHashWordErase.unlink (WordHashABIBank.start limit frame destination) cap bucketHash bank key).work+
          (unlinkCharge limit (update frame destination bank) destination bank scratch key+5)} ∧
      unlinkCharge limit (update frame destination bank) destination bank scratch key+5≤115 := by
  have hs:=static_fields frame destination destination bank
  have hp:=WordHashABIBank.unlink_refinement limit (update frame destination bank) destination bank.memory scratch key cap bucketHash
    hw hb (by rw [hs.2.1];exact hc) (by rw [hs.2.2];exact hm)
  have hstart : WordHashABIBank.start limit (update frame destination bank) destination=WordHashABIBank.start limit frame destination:=by
    unfold WordHashABIBank.start;rw [hs.1]
  rw [hstart,bank_updated] at hp
  have he:=congrArg WordHashWordErase.Outcome.work hp.1
  dsimp only at he
  apply counter_call frame destination bank scratch _ _ (fun current=>unlinkCharge limit current destination bank scratch key) 110 hw hp.1
  have h:=hp.2
  exact (by dsimp only [unlinkCharge];omega)

def plant {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (location key value : Word width) : WordHashWordErase.Outcome width :=
  withCounters frame destination bank scratch (fun current=>WordHashABIBank.plant limit current destination bank.memory scratch location key value)

theorem plant_refinement {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (location key value : Word width) (cap : Nat) (bucketHash : Word width → Fin cap)
    (hw : 14<2^width) (hb : 1+7*limit.val<2^width) (hc : (capacity frame destination).val=cap)
    (hm : DescriptorRep (metadata frame destination) cap bucketHash) :
    plant limit frame destination bank scratch location key value=
      {WordHashWordErase.plant (WordHashABIBank.start limit frame destination) cap bucketHash bank location key value with
        work:=(WordHashWordErase.plant (WordHashABIBank.start limit frame destination) cap bucketHash bank location key value).work+
          (plantCharge limit (update frame destination bank) destination bank scratch location key value+5)} ∧
      plantCharge limit (update frame destination bank) destination bank scratch location key value+5≤115 := by
  have hs:=static_fields frame destination destination bank
  have hp:=WordHashABIBank.plant_refinement limit (update frame destination bank) destination bank.memory scratch location key value cap bucketHash
    hw hb (by rw [hs.2.1];exact hc) (by rw [hs.2.2];exact hm)
  have hstart : WordHashABIBank.start limit (update frame destination bank) destination=WordHashABIBank.start limit frame destination:=by
    unfold WordHashABIBank.start;rw [hs.1]
  rw [hstart,bank_updated] at hp
  have he:=congrArg WordHashWordErase.Outcome.work hp.1
  dsimp only at he
  apply counter_call frame destination bank scratch _ _ (fun current=>plantCharge limit current destination bank scratch location key value) 110 hw hp.1
  have h:=hp.2
  exact (by dsimp only [plantCharge];omega)

def close {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) : WordHashWordErase.Outcome width :=
  withCounters frame destination bank scratch (fun current=>WordHashABIBank.close limit current destination bank.memory scratch)

attribute [local irreducible] WordHashABICallSetup.assemble WordHashABIBank.refresh

theorem close_refinement {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (cap : Nat)
    (hw : 14<2^width) (hb : 1+7*limit.val<2^width) (hc : (capacity frame destination).val=cap) :
    close limit frame destination bank scratch=
      {WordHashWordErase.close (WordHashABIBank.start limit frame destination) cap bank with
        work:=(WordHashWordErase.close (WordHashABIBank.start limit frame destination) cap bank).work+
          (closeCharge limit (update frame destination bank) destination bank scratch+5)} ∧
      closeCharge limit (update frame destination bank) destination bank scratch+5≤103 := by
  have hs:=static_fields frame destination destination bank
  have hp:=WordHashABIBank.close_refinement limit (update frame destination bank) destination bank.memory scratch hw hb
  have hstart : WordHashABIBank.start limit (update frame destination bank) destination=WordHashABIBank.start limit frame destination:=by
    unfold WordHashABIBank.start;rw [hs.1]
  rw [hstart,bank_updated,hs.2.1,hc] at hp
  have he:=congrArg WordHashWordErase.Outcome.work hp.1
  dsimp only at he
  apply counter_call frame destination bank scratch _ _ (fun current=>closeCharge limit current destination bank scratch) 98 hw hp.1
  have h:=hp.2
  exact (by dsimp only [closeCharge];omega)

def inside {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (scratch : Packet width)
    (ctx : Context width) (state : Machine width) : WordHashWordErase.Outcome width × Nat :=
  let bank : WordHashHeapPut.State width:=⟨state.memory,ctx.initialized,ctx.live⟩
  let searched:=WordHashWordQueryProgram.execute ctx state
  let checked:=test ctx searched.machine WordHashWordErase.missing
  let common:=searched.work+2+checked.2+1
  if checked.1 then (⟨bank,common+4,1+searched.frames,0⟩,0) else
    let tailInput : Machine width:={searched.machine with packet:={searched.machine.packet with cursor:=ctx.live}}
    let loaded:=run ctx WordHashWordRecordLoad.loadCode tailInput
    let checkedTail:=test ctx loaded.1 WordHashWordErase.loadMissing
    let tailBase:=common+2+2+loaded.2+checkedTail.2+1
    if checkedTail.1 then (⟨bank,tailBase+4,1+searched.frames,0⟩,0) else
      let location:=evaluate ctx searched.machine (.subtract (.register .cursor) (.literal 1))
      let lastSlot:=evaluate ctx loaded.1 (.subtract (.metadata .live) (.literal 1))
      let foundBase:=tailBase+location.2+lastSlot.2+4+8
      let first:=unlink limit frame destination bank scratch state.packet.value
      if location.1.val=lastSlot.1.val then
        let closed:=close limit frame destination first.bank scratch
        (⟨closed.bank,foundBase+first.work+2+closed.work+2+4,1+max searched.frames first.frames,first.visits⟩,1)
      else
        let second:=unlink limit frame destination first.bank scratch loaded.1.packet.key
        let planted:=plant limit frame destination second.bank scratch location.1 loaded.1.packet.key loaded.1.packet.value
        let closed:=close limit frame destination planted.bank scratch
        (⟨closed.bank,foundBase+first.work+2+second.work+2+planted.work+2+closed.work+2+4,
          1+max searched.frames (max first.frames second.frames),first.visits+second.visits⟩,3)

theorem inside_sites {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (scratch : Packet width)
    (ctx : Context width) (state : Machine width) (cap : Nat) (bucketHash : Word width → Fin cap)
    (hctx : ctx=environment width (WordHashABIBank.start limit frame destination) cap (head frame destination) (live frame destination)) :
    (inside limit frame destination scratch ctx state).2+1=
      (WordHashWordEraseSites.events (WordHashABIBank.start limit frame destination) cap
        (head frame destination) (live frame destination) bucketHash state).length := by
  rw [hctx]
  unfold inside WordHashWordEraseSites.events
  dsimp only [environment]
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem inside_refinement {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (scratch : Packet width)
    (ctx : Context width) (state : Machine width) (cap : Nat) (bucketHash : Word width → Fin cap)
    (hw : 14<2^width) (hb : 1+7*limit.val<2^width) (hc : (capacity frame destination).val=cap)
    (hm : DescriptorRep (metadata frame destination) cap bucketHash)
    (hctx : ctx=environment width (WordHashABIBank.start limit frame destination) cap (head frame destination) (live frame destination)) :
    let actual:=inside limit frame destination scratch ctx state
    let old:=WordHashWordErase.execute (WordHashABIBank.start limit frame destination) cap
      (head frame destination) (live frame destination) bucketHash state
    actual.1.bank=old.bank ∧ actual.1.frames=old.frames ∧ actual.1.visits=old.visits ∧
      actual.1.work+110≤old.work+192*(actual.2+1) := by
  have hu:=fun bank key=>unlink_refinement limit frame destination bank scratch key cap bucketHash hw hb hc hm
  have hp:=fun bank location key value=>plant_refinement limit frame destination bank scratch location key value cap bucketHash hw hb hc hm
  have he:=fun bank=>close_refinement limit frame destination bank scratch cap hw hb hc
  let c0:=environment width (WordHashABIBank.start limit frame destination) cap (head frame destination) (live frame destination)
  let b0 : WordHashHeapPut.State width:=⟨state.memory,head frame destination,live frame destination⟩
  let q:=WordHashWordQueryProgram.execute c0 state
  let l:=run c0 WordHashWordRecordLoad.loadCode {q.machine with packet:={q.machine.packet with cursor:=live frame destination}}
  let loc:=(evaluate c0 q.machine (.subtract (.register .cursor) (.literal 1))).1
  let first:=WordHashWordErase.unlink (WordHashABIBank.start limit frame destination) cap bucketHash b0 state.packet.value
  let second:=WordHashWordErase.unlink (WordHashABIBank.start limit frame destination) cap bucketHash first.bank l.1.packet.key
  let planted:=WordHashWordErase.plant (WordHashABIBank.start limit frame destination) cap bucketHash second.bank loc l.1.packet.key l.1.packet.value
  have hb1:=(hu b0 state.packet.value).2
  have hb2:=(hu first.bank l.1.packet.key).2
  have hb3:=(hp second.bank loc l.1.packet.key l.1.packet.value).2
  have hb4:=(he first.bank).2
  have hb5:=(he planted.bank).2
  dsimp only [c0,b0,q,l,loc,first,second,planted,environment] at hb1 hb2 hb3 hb4 hb5
  rw [hctx]
  unfold inside WordHashWordErase.execute
  dsimp only [environment]
  simp only [(fun bank key=>(hu bank key).1),(fun bank location key value=>(hp bank location key value).1),
    (fun bank=>(he bank).1)]
  split
  · simp only [true_and];omega
  · split
    · simp only [true_and];omega
    · split
      · simp only [true_and];omega
      · simp only [true_and];omega

def erase {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) : WordHashWordErase.Outcome width × Nat :=
  let ready:=WordHashABIBank.hashed limit frame destination heap scratch (live frame destination) key (word width 0) .value
  let out:=inside limit frame destination scratch ready.context ready.machine
  ({out.1 with work:=out.1.work+ready.work},out.2+1)

theorem erase_refinement {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) (cap : Nat) (bucketHash : Word width → Fin cap)
    (hw : 14<2^width) (hb : 1+7*limit.val<2^width) (hc : (capacity frame destination).val=cap)
    (hm : DescriptorRep (metadata frame destination) cap bucketHash) :
    let actual:=erase limit frame destination heap scratch key
    let old:=WordHashWordSlotTrace.erase (WordHashABIBank.start limit frame destination) cap (bank frame destination heap) bucketHash key
    actual.1.bank=old.bank ∧ actual.1.frames=old.frames ∧ actual.1.visits=old.visits ∧
      actual.1.work≤old.work+192*actual.2 ∧
      actual.2=(WordHashWordEraseSites.events (WordHashABIBank.start limit frame destination) cap
        (head frame destination) (live frame destination) bucketHash
        (WordHashWordErase.entry (bank frame destination heap) (word width (bucketHash key).val) (live frame destination) key (word width 0))).length := by
  have hp:=WordHashABIBank.hashed_refinement limit frame destination heap scratch (live frame destination) key (word width 0) .value
    cap bucketHash key hw hb hc hm rfl
  let input:=WordHashWordErase.entry (bank frame destination heap) (word width (bucketHash key).val) (live frame destination) key (word width 0)
  let ctx:=environment width (WordHashABIBank.start limit frame destination) cap (head frame destination) (live frame destination)
  have hi:=inside_refinement limit frame destination scratch ctx input cap bucketHash hw hb hc hm rfl
  have hs:=inside_sites limit frame destination scratch ctx input cap bucketHash rfl
  unfold erase WordHashWordSlotTrace.erase
  dsimp only
  rw [hp.1,hp.2.1]
  dsimp only [input,ctx,bank] at hi hs ⊢
  exact ⟨hi.1,hi.2.1,hi.2.2.1,by have h:=hi.2.2.2;have h':=hp.2.2.2;omega,hs⟩

-- This concrete Program really invokes the ABI-entry erase above.
def program (width : Nat) : WordHashBankBackend.Program width :=
  ⟨WordHashABIBank.put,erase⟩

theorem program_law (width : Nat) : WordHashBankBackend.Law (program width) 192 := by
  intro limit frame destination heap scratch key value cap bucketHash hw hb hc hm
  have hp:=WordHashABIBank.put_refinement limit frame destination heap scratch key value cap bucketHash hw hb hc hm
  have he:=erase_refinement limit frame destination heap scratch key cap bucketHash hw hb hc hm
  have hpm:=congrArg WordHashWordLookupLoop.Outcome.machine hp.1
  have hpr:=congrArg WordHashWordLookupLoop.Outcome.remaining hp.1
  have hpf:=congrArg WordHashWordLookupLoop.Outcome.frames hp.1
  dsimp only [WordHashBankBackend.At,program]
  exact ⟨⟨hpm,hpr,hpf,by have h:=hp.2; dsimp only [WordHashABIBank.start,WordHashFramedBank.start] at h ⊢; omega⟩,he⟩

end DynamicLexBFS.WordHashABIErase

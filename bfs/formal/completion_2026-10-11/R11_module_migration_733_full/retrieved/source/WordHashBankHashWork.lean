module
public import WordHashHashWork

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashBankHashWork
open WordHashLookupPacket WordHashWordProgram WordHashWordFields WordHashSeedMetadata

def put {width : Nat} (start cap : Nat) (metadata : Params width) (bank : WordHashHeapPut.State width)
    (key value : Word width) : WordHashWordLookupLoop.Outcome width :=
  let prepared:=WordHashHashWork.prepare metadata .value (WordHashWordErase.entry bank (word width 0) bank.liveCount key (word width 0))
  let out:=WordHashWordPut.execute (environment width start cap bank.headCount bank.liveCount) value prepared.1
  {out with work:=out.work+prepared.2}

theorem put_refinement {width : Nat} (start cap : Nat) (metadata : Params width) (bank : WordHashHeapPut.State width)
    (bucketHash : Word width → Fin cap) (key value : Word width) (hr : DescriptorRep metadata cap bucketHash) :
    put start cap metadata bank key value={WordHashWordSlotPut.execute start cap bank bucketHash key value with
      work:=(WordHashWordSlotPut.execute start cap bank bucketHash key value).work+12} := by
  have hp:=WordHashHashWork.entry_value metadata bank bank.liveCount key (word width 0) cap bucketHash hr
  unfold put WordHashWordSlotPut.execute
  dsimp only
  rw [hp.1,hp.2]

def unlink {width : Nat} (start cap : Nat) (metadata : Params width) (bank : WordHashHeapPut.State width)
    (key : Word width) : WordHashWordErase.Outcome width :=
  let prepared:=WordHashHashWork.prepare metadata .value (WordHashWordErase.entry bank (word width 0) bank.liveCount key (word width 0))
  let out:=WordHashWordUnlinkBound.executeChain (environment width start cap bank.headCount bank.liveCount) prepared.1
  ⟨WordHashWordInsert.result out.machine,out.work+34+prepared.2,1+out.frames,out.frames-1⟩

theorem unlink_refinement {width : Nat} (start cap : Nat) (metadata : Params width) (bank : WordHashHeapPut.State width)
    (bucketHash : Word width → Fin cap) (key : Word width) (hr : DescriptorRep metadata cap bucketHash) :
    unlink start cap metadata bank key={WordHashWordErase.unlink start cap bucketHash bank key with
      work:=(WordHashWordErase.unlink start cap bucketHash bank key).work+12} := by
  have hp:=WordHashHashWork.entry_value metadata bank bank.liveCount key (word width 0) cap bucketHash hr
  unfold unlink WordHashWordErase.unlink
  dsimp only
  rw [hp.1,hp.2]

def plant {width : Nat} (start cap : Nat) (metadata : Params width) (bank : WordHashHeapPut.State width)
    (slot key value : Word width) : WordHashWordErase.Outcome width :=
  let prepared:=WordHashHashWork.prepare metadata .fuel (WordHashWordErase.entry bank (word width 0) key value slot)
  let out:=run (environment width start cap bank.headCount bank.liveCount) WordHashWordPlant.code prepared.1
  ⟨WordHashWordInsert.result out.1,out.2+34+prepared.2,2,0⟩

theorem plant_refinement {width : Nat} (start cap : Nat) (metadata : Params width) (bank : WordHashHeapPut.State width)
    (bucketHash : Word width → Fin cap) (slot key value : Word width) (hr : DescriptorRep metadata cap bucketHash) :
    plant start cap metadata bank slot key value={WordHashWordErase.plant start cap bucketHash bank slot key value with
      work:=(WordHashWordErase.plant start cap bucketHash bank slot key value).work+12} := by
  have hp:=WordHashHashWork.entry_fuel metadata bank key value slot cap bucketHash hr
  unfold plant WordHashWordErase.plant
  dsimp only
  rw [hp.1,hp.2]

def eraseInside {width : Nat} (start cap : Nat) (metadata : Params width) (initialized live : Word width)
    (state : Machine width) : WordHashWordErase.Outcome width × Nat :=
  let bank : WordHashHeapPut.State width:=⟨state.memory,initialized,live⟩
  let searched:=WordHashWordQueryProgram.execute (environment width start cap initialized live) state
  let checked:=test (environment width start cap initialized live) searched.machine WordHashWordErase.missing
  let common:=searched.work+2+checked.2+1
  if checked.1 then (⟨bank,common+4,1+searched.frames,0⟩,0) else
    let tailInput : Machine width:={searched.machine with packet:={searched.machine.packet with cursor:=live}}
    let loaded:=run (environment width start cap initialized live) WordHashWordRecordLoad.loadCode tailInput
    let checkedTail:=test (environment width start cap initialized live) loaded.1 WordHashWordErase.loadMissing
    let tailBase:=common+2+2+loaded.2+checkedTail.2+1
    if checkedTail.1 then (⟨bank,tailBase+4,1+searched.frames,0⟩,0) else
      let slot:=evaluate (environment width start cap initialized live) searched.machine (.subtract (.register .cursor) (.literal 1))
      let lastSlot:=evaluate (environment width start cap initialized live) loaded.1 (.subtract (.metadata .live) (.literal 1))
      let foundBase:=tailBase+slot.2+lastSlot.2+4+8
      let first:=unlink start cap metadata bank state.packet.value
      if slot.1.val=lastSlot.1.val then
        let closed:=WordHashWordErase.close start cap first.bank
        (⟨closed.bank,foundBase+first.work+2+closed.work+2+4,1+max searched.frames first.frames,first.visits⟩,1)
      else
        let second:=unlink start cap metadata first.bank loaded.1.packet.key
        let planted:=plant start cap metadata second.bank slot.1 loaded.1.packet.key loaded.1.packet.value
        let closed:=WordHashWordErase.close start cap planted.bank
        (⟨closed.bank,foundBase+first.work+2+second.work+2+planted.work+2+closed.work+2+4,
          1+max searched.frames (max first.frames second.frames),first.visits+second.visits⟩,3)

theorem inside_sites {width : Nat} (start cap : Nat) (metadata : Params width) (initialized live : Word width)
    (bucketHash : Word width → Fin cap) (state : Machine width) :
    (eraseInside start cap metadata initialized live state).2+1=
      (WordHashWordEraseSites.events start cap initialized live bucketHash state).length := by
  unfold eraseInside WordHashWordEraseSites.events
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem inside_refinement {width : Nat} (start cap : Nat) (metadata : Params width) (initialized live : Word width)
    (bucketHash : Word width → Fin cap) (state : Machine width) (hr : DescriptorRep metadata cap bucketHash) :
    let actual:=eraseInside start cap metadata initialized live state
    let old:=WordHashWordErase.execute start cap initialized live bucketHash state
    actual.1.bank=old.bank ∧ actual.1.frames=old.frames ∧ actual.1.visits=old.visits ∧
      actual.1.work=old.work+12*actual.2 := by
  have hu : ∀ bank key,unlink start cap metadata bank key={WordHashWordErase.unlink start cap bucketHash bank key with
      work:=(WordHashWordErase.unlink start cap bucketHash bank key).work+12}:=fun bank key=>unlink_refinement start cap metadata bank bucketHash key hr
  have hp : ∀ bank slot key value,plant start cap metadata bank slot key value={WordHashWordErase.plant start cap bucketHash bank slot key value with
      work:=(WordHashWordErase.plant start cap bucketHash bank slot key value).work+12}:=fun bank slot key value=>plant_refinement start cap metadata bank bucketHash slot key value hr
  unfold eraseInside WordHashWordErase.execute
  dsimp only
  simp only [hu,hp]
  split
  · simp_all only [Nat.mul_zero,Nat.add_zero,and_true]
  · split
    · simp_all only [Nat.mul_zero,Nat.add_zero,and_true]
    · split
      · simp_all only [Nat.mul_one,true_and] <;> omega
      · simp_all only [true_and] <;> omega

def erase {width : Nat} (start cap : Nat) (metadata : Params width) (bank : WordHashHeapPut.State width)
    (key : Word width) : WordHashWordErase.Outcome width × Nat :=
  let prepared:=WordHashHashWork.prepare metadata .value (WordHashWordErase.entry bank (word width 0) bank.liveCount key (word width 0))
  let out:=eraseInside start cap metadata bank.headCount bank.liveCount prepared.1
  ({out.1 with work:=out.1.work+prepared.2},out.2+1)

theorem erase_refinement {width : Nat} (start cap : Nat) (metadata : Params width) (bank : WordHashHeapPut.State width)
    (bucketHash : Word width → Fin cap) (key : Word width) (hr : DescriptorRep metadata cap bucketHash) :
    let actual:=erase start cap metadata bank key
    let old:=WordHashWordSlotTrace.erase start cap bank bucketHash key
    actual.1.bank=old.bank ∧ actual.1.frames=old.frames ∧ actual.1.visits=old.visits ∧
      actual.1.work=old.work+12*actual.2 ∧
      actual.2=(WordHashWordEraseSites.events start cap bank.headCount bank.liveCount bucketHash
        (WordHashWordErase.entry bank (word width (bucketHash key).val) bank.liveCount key (word width 0))).length := by
  have hp:=WordHashHashWork.entry_value metadata bank bank.liveCount key (word width 0) cap bucketHash hr
  have hi:=inside_refinement start cap metadata bank.headCount bank.liveCount bucketHash
    (WordHashWordErase.entry bank (word width (bucketHash key).val) bank.liveCount key (word width 0)) hr
  have hs:=inside_sites start cap metadata bank.headCount bank.liveCount bucketHash
    (WordHashWordErase.entry bank (word width (bucketHash key).val) bank.liveCount key (word width 0))
  dsimp only at hi
  unfold erase WordHashWordSlotTrace.erase
  dsimp only
  rw [hp.1,hp.2]
  exact ⟨hi.1,hi.2.1,hi.2.2.1,by have h:=hi.2.2.2;omega,hs⟩

theorem erase_work_bound {width : Nat} (start cap : Nat) (metadata : Params width) (bank : WordHashHeapPut.State width)
    (bucketHash : Word width → Fin cap) (key : Word width) (hr : DescriptorRep metadata cap bucketHash) :
    (erase start cap metadata bank key).2≤4 ∧
      (erase start cap metadata bank key).1.work≤(WordHashWordSlotTrace.erase start cap bank bucketHash key).work+48 := by
  have h:=erase_refinement start cap metadata bank bucketHash key hr
  have hl:=WordHashWordEraseSites.events_length start cap bank.headCount bank.liveCount bucketHash
    (WordHashWordErase.entry bank (word width (bucketHash key).val) bank.liveCount key (word width 0))
  dsimp only at h
  exact ⟨by rw [h.2.2.2.2];exact hl,by have hw:=h.2.2.2.1;have hn:=h.2.2.2.2;omega⟩

end DynamicLexBFS.WordHashBankHashWork

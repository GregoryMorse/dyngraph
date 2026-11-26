module
public import WordHashHeapHeads

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashHeapBank
open WordHashLookupPacket WordHashHeapFields

def project {width : Nat} (memory : Word width → Word width) (start cap : Nat) (headCount liveCount : Word width) :
    WordHashLazyBank.State width :=
  ⟨WordHashHeapHeads.heads memory start cap headCount,window memory start cap .data,liveCount⟩

theorem arena_image {width : Nat} (limit cap : Nat) (slot : Bool) (memory : Word width → Word width)
    (headCount liveCount : Word width) :
    project memory (WordHashArena.base limit slot) cap headCount liveCount=
      WordHashArenaSupply.bank limit memory slot cap headCount liveCount := rfl

def load {width : Nat} (memory : Word width → Word width) (start cap : Nat) (liveCount address : Word width) :
    Option (WordHashLookupPacketExec.Record width) :=
  if liveCount.val<address.val then none else
    if address.val=0 ∨ cap<address.val then none else
      let first:=(word width (4*(address.val-1))).val
      let tag:=read memory start cap .data first
      if tag.val=0 then none else
        some ⟨read memory start cap .data (word width (first+1)).val,
          read memory start cap .data (word width (first+2)).val,
          read memory start cap .data (word width (first+3)).val⟩

theorem load_refinement {width : Nat} (memory : Word width → Word width) (start cap : Nat)
    (headCount liveCount address : Word width) :
    load memory start cap liveCount address=WordHashLazyBank.load (project memory start cap headCount liveCount) address := by
  simp only [load,WordHashLazyBank.load,project,WordHashPackedArray.read,read_refinement,
    WordHashLazyHeads.cell,window,WordHashArenaSupply.slice,Array.size_ofFn,span,
    Nat.mul_div_cancel_left _ (by decide : 0<4)]
  rfl

def lookup {width : Nat} (memory : Word width → Word width) (start cap : Nat) (headCount liveCount : Word width)
    (hash : Word width → Fin cap) (key : Word width) : Packet width :=
  WordHashLookupPacketExec.run (word width (5*(liveCount.val+1)+1)).val (load memory start cap liveCount)
    (encode width (WordHashLookupMachine.initial (word width (liveCount.val+1)).val
      (WordHashHeapHeads.readHead memory start cap headCount (word width (hash key).val)).val key.val))

theorem lookup_refinement {width : Nat} (memory : Word width → Word width) (start cap : Nat) (headCount liveCount : Word width)
    (hash : Word width → Fin cap) (key : Word width) :
    lookup memory start cap headCount liveCount hash key=WordHashLazyBank.lookup (project memory start cap headCount liveCount) hash key := by
  have hl : load memory start cap liveCount=WordHashLazyBank.load (project memory start cap headCount liveCount) := by
    funext address;exact load_refinement memory start cap headCount liveCount address
  simp only [lookup,WordHashLazyBank.lookup,WordHashHeapHeads.read_refinement,hl,project]

theorem query {width : Nat} (memory : Word width → Word width) (start cap : Nat) (headCount liveCount : Word width)
    (hash : Word width → Fin cap) (records : List (WordHashGlobalBuild.Entry width))
    (hr : WordHashLazyAPI.Rep hash cap records (project memory start cap headCount liveCount)) (key : Word width) :
    (decode (lookup memory start cap headCount liveCount hash key)).answer=WordHashBoundedMap.view records key.val := by
  rw [lookup_refinement]
  exact WordHashLazyAPI.query cap hash records _ hr key

theorem store_data_project {width : Nat} (memory : Word width → Word width) (start cap : Nat)
    (headCount liveCount : Word width) (index : Nat) (value : Word width) (hw : start+7*cap≤2^width) :
    project (store memory start cap .data index value) start cap headCount liveCount=
      {project memory start cap headCount liveCount with
        data:=(project memory start cap headCount liveCount).data.setIfInBounds index value} := by
  unfold project
  rw [WordHashHeapHeads.store_heads memory start cap headCount .data index value hw,
    store_window memory start cap .data .data index value hw,ite_eq_left rfl]
  rfl

def writeRecord {width : Nat} (memory : Word width → Word width) (start cap : Nat) (index : Word width)
    (record : Option (WordHashLookupPacketExec.Record width)) : Word width → Word width :=
  let first:=(word width (4*index.val)).val
  let tagged:=store memory start cap .data first (WordHashPackedArray.field width record 0)
  let keyed:=store tagged start cap .data (word width (first+1)).val (WordHashPackedArray.field width record 1)
  let valued:=store keyed start cap .data (word width (first+2)).val (WordHashPackedArray.field width record 2)
  store valued start cap .data (word width (first+3)).val (WordHashPackedArray.field width record 3)

theorem write_record_refinement {width : Nat} (memory : Word width → Word width) (start cap : Nat)
    (headCount liveCount index : Word width) (record : Option (WordHashLookupPacketExec.Record width))
    (hw : start+7*cap≤2^width) :
    project (writeRecord memory start cap index record) start cap headCount liveCount=
      {project memory start cap headCount liveCount with
        data:=WordHashPackedWrite.write width (project memory start cap headCount liveCount).data index record} := by
  unfold writeRecord
  rw [store_data_project _ start cap headCount liveCount _ _ hw,
    store_data_project _ start cap headCount liveCount _ _ hw,
    store_data_project _ start cap headCount liveCount _ _ hw,
    store_data_project memory start cap headCount liveCount _ _ hw]
  rfl

theorem fresh_data_frame {width : Nat} (memory : Word width → Word width) (start cap : Nat)
    (count key value : Word width) (hw : start+7*cap≤2^width) :
    window (WordHashHeapHeads.fresh memory start cap count key value).1 start cap .data=window memory start cap .data := by
  unfold WordHashHeapHeads.fresh
  rw [store_window _ start cap .directory .data _ _ hw,
    store_window _ start cap .owners .data _ _ hw,
    store_window memory start cap .values .data _ _ hw]
  rfl

theorem write_head_data_frame {width : Nat} (memory : Word width → Word width) (start cap : Nat)
    (count key value : Word width) (hw : start+7*cap≤2^width) :
    window (WordHashHeapHeads.writeHead memory start cap count key value).1 start cap .data=window memory start cap .data := by
  by_cases hk : key.val<cap
  · by_cases hm : WordHashHeapHeads.Marked memory start cap count key
    · simp only [WordHashHeapHeads.writeHead,ite_eq_left hk,ite_eq_left hm]
      rw [store_window memory start cap .values .data _ _ hw];rfl
    · by_cases hc : count.val<cap
      · simp only [WordHashHeapHeads.writeHead,ite_eq_left hk,ite_eq_right hm,ite_eq_left hc]
        exact fresh_data_frame memory start cap count key value hw
      · simp only [WordHashHeapHeads.writeHead,ite_eq_left hk,ite_eq_right hm,ite_eq_right hc]
  · simp only [WordHashHeapHeads.writeHead,ite_eq_right hk]

theorem write_head_refinement {width : Nat} (memory : Word width → Word width) (start cap : Nat)
    (headCount liveCount key value : Word width) (hw : start+7*cap≤2^width) :
    let changed:=WordHashHeapHeads.writeHead memory start cap headCount key value
    project changed.1 start cap changed.2 liveCount=
      {project memory start cap headCount liveCount with
        heads:=WordHashLazyHeads.write (project memory start cap headCount liveCount).heads key value} := by
  unfold project
  dsimp only
  rw [WordHashHeapHeads.write_refinement memory start cap headCount key value hw,
    write_head_data_frame memory start cap headCount key value hw]

end DynamicLexBFS.WordHashHeapBank

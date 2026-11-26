module
public import WordHashChainValue

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashValueStore
open WordHashLookupPacket

def overwrite {width buckets : Nat} (stored : WordHashGlobalTable.Table width)
    (hash : Word width → Fin buckets) (key value : Word width) : WordHashGlobalTable.Table width :=
  let packet := WordHashReservedLookup.lookup stored hash key
  if packet.answerTag.val=0 then stored else
    match WordHashPackedArray.read width stored.data packet.cursor with
    | none => stored
    | some record => {stored with data:=(WordHashPackedWrite.write width stored.data
        (word width (packet.cursor.val-1)) (some {record with value:=value}))}

theorem metadata (width buckets : Nat) (stored : WordHashGlobalTable.Table width)
    (hash : Word width → Fin buckets) (key value : Word width) :
    (overwrite stored hash key value).heads=stored.heads ∧
      (overwrite stored hash key value).count=stored.count ∧
      (overwrite stored hash key value).data.size=stored.data.size := by
  dsimp only [overwrite]
  split
  · exact ⟨rfl,rfl,rfl⟩
  · split
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,by simp only [WordHashPackedWrite.write,Array.size_setIfInBounds]⟩

theorem miss (width buckets : Nat) (stored : WordHashGlobalTable.Table width)
    (hash : Word width → Fin buckets) (key value : Word width)
    (ha : (decode (WordHashReservedLookup.lookup stored hash key)).answer=none) :
    overwrite stored hash key value=stored := by
  by_cases hz : (WordHashReservedLookup.lookup stored hash key).answerTag.val=0
  · simp only [overwrite,hz,ite_true]
  · simp only [decode,hz,ite_false] at ha;cases ha

theorem hit (width buckets : Nat) (stored : WordHashGlobalTable.Table width)
    (hash : Word width → Fin buckets) (key value : Word width) (previous : Nat)
    (record : WordHashLookupPacketExec.Record width)
    (ha : (decode (WordHashReservedLookup.lookup stored hash key)).answer=some previous)
    (hr : WordHashPackedArray.read width stored.data
      (WordHashReservedLookup.lookup stored hash key).cursor=some record) :
    overwrite stored hash key value={stored with data:=(WordHashPackedWrite.write width stored.data
      (word width ((WordHashReservedLookup.lookup stored hash key).cursor.val-1)) (some {record with value:=value}))} := by
  have hn : (WordHashReservedLookup.lookup stored hash key).answerTag.val≠0 := by
    intro hz
    simp only [decode,hz,ite_true] at ha
    cases ha
  dsimp only [overwrite]
  rw [ite_eq_right hn,hr]

theorem image (width buckets : Nat) (source : WordHashGlobalBuild.State width)
    (hash : Word width → Fin buckets) (key value : Word width) (previous : Nat)
    (record : WordHashLookupPacketExec.Record width) (hw : 1<2^width) (hc : 4*source.data.size<2^width)
    (ha : (decode (WordHashReservedLookup.lookup (WordHashGlobalTable.finish width source) hash key)).answer=some previous)
    (hr : WordHashPackedArray.read width (WordHashGlobalTable.finish width source).data
      (WordHashReservedLookup.lookup (WordHashGlobalTable.finish width source) hash key).cursor=some record) :
    let index := (WordHashReservedLookup.lookup (WordHashGlobalTable.finish width source) hash key).cursor.val-1
    index<source.data.size ∧ (source.data[index]?).getD none=some record ∧
      overwrite (WordHashGlobalTable.finish width source) hash key value=
        WordHashGlobalTable.finish width {source with data:=source.data.setIfInBounds index (some {record with value:=value})} := by
  let packet := WordHashReservedLookup.lookup (WordHashGlobalTable.finish width source) hash key
  have hb := WordHashHitCursor.cursor_valid width (WordHashGlobalTable.finish width source).data packet.cursor record hr
  change 0<packet.cursor.val ∧ packet.cursor.val≤(WordHashPackedArray.pack width source.data).size/4 at hb
  rw [WordHashPackedArray.size,Nat.mul_div_cancel_left _ (by decide : 0<4)] at hb
  have hi : packet.cursor.val-1<source.data.size := by omega
  have hn : packet.cursor.val≠0 := by omega
  have hs := (WordHashPackedArray.read_pack width source.data packet.cursor hw hc).symm.trans hr
  simp only [WordHashLookupArray.read,hn,ite_false] at hs
  have hv : (word width (packet.cursor.val-1)).val=packet.cursor.val-1 :=
    word_value width _ (by have h:=packet.cursor.isLt;omega)
  have hp := WordHashPackedWrite.word_refinement width source.data (word width (packet.cursor.val-1))
    (some {record with value:=value}) (by rw [hv];exact hi) hc
  rw [hv] at hp
  dsimp only
  refine ⟨hi,hs,?_⟩
  rw [hit width buckets _ hash key value previous record ha hr]
  change WordHashGlobalTable.Table.mk source.heads
    (WordHashPackedWrite.write width (WordHashPackedArray.pack width source.data)
      (word width (packet.cursor.val-1)) (some {record with value:=value}))
    (word width source.count)=_
  rw [hp]
  rfl

theorem heap_change (width : Nat) (data : Array (Option (WordHashLookupPacketExec.Record width)))
    (index : Nat) (record : WordHashLookupPacketExec.Record width) (value : Word width) (hi : index<data.size) :
    WordHashSharedHeap.heap (data.setIfInBounds index (some {record with value:=value}))=
      WordHashChainValue.overwrite (WordHashSharedHeap.heap data) (index+1) (WordHashSharedHeap.node record) value.val := by
  rw [WordHashSharedHeap.write width data index {record with value:=value} hi]
  rfl

end DynamicLexBFS.WordHashValueStore

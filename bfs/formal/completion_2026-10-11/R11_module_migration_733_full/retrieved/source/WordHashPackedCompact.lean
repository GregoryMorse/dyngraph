module
public import WordHashDenseCompact

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashPackedCompact
open WordHashLookupPacket WordHashGlobalBuild

def unlink {width buckets : Nat} (stored : WordHashGlobalTable.Table width)
    (hash : Word width → Fin buckets) (key : Word width) : WordHashGlobalTable.Table width :=
  let bucket:=hash key
  let head:=(stored.heads[bucket.val]?).getD (word width 0)
  let changed:=WordHashPackedErase.packed (stored.count.val+1) stored.data head key
  {stored with heads:=stored.heads.setIfInBounds bucket.val changed.1,data:=changed.2}

theorem unlink_equivalent (width buckets : Nat) (hash : Word width → Fin buckets)
    (state : State width) (key : Word width) (hn : state.count<2^width)
    (hw : 1<2^width) (hc : 4*state.data.size<2^width) :
    unlink (WordHashGlobalTable.finish width state) hash key=
      WordHashGlobalTable.finish width (WordHashEraseState.unlink hash state key) := by
  simp only [unlink,WordHashGlobalTable.finish,word_value width state.count hn]
  have he:=WordHashPackedErase.refinement width (state.count+1) state.data (head state (hash key)) key hw hc
  simp only [head] at he
  rw [he]
  rfl

def putAt {width buckets : Nat} (stored : WordHashGlobalTable.Table width)
    (hash : Word width → Fin buckets) (cursor : Word width)
    (last : WordHashLookupPacketExec.Record width) : WordHashGlobalTable.Table width :=
  let head:=(stored.heads[(hash last.key).val]?).getD (word width 0)
  {stored with heads:=stored.heads.setIfInBounds (hash last.key).val cursor,data:=WordHashPackedWrite.write width stored.data (word width (cursor.val-1)) (some {last with next:=head})}

theorem put_equivalent (width buckets : Nat) (hash : Word width → Fin buckets)
    (state : State width) (slot : Nat) (last : WordHashLookupPacketExec.Record width)
    (hi : slot<state.data.size) (hc : 4*state.data.size<2^width) :
    putAt (WordHashGlobalTable.finish width state) hash (word width (slot+1)) last=
      WordHashGlobalTable.finish width (WordHashDenseCompact.plant hash state slot (last.key,last.value)) := by
  have hslot : slot<2^width := by omega
  have hcursor : slot+1<2^width := by omega
  simp only [putAt,WordHashGlobalTable.finish,word_value width _ hcursor,Nat.add_sub_cancel]
  have he:=WordHashPackedWrite.word_refinement width state.data (word width slot)
    (some {last with next:=head state (hash last.key)}) (by rw [word_value width slot hslot];exact hi) hc
  simp only [head] at he
  rw [he]
  simp only [word_value width slot hslot]
  rfl

-- The dense-bank invariant must prove that the hit cursor and last read exist.
-- Defensive fallbacks below are outside a successful represented hit, and
-- cannot be used as assumed preservation of a malformed table.
def erase {width buckets : Nat} (stored : WordHashGlobalTable.Table width)
    (hash : Word width → Fin buckets) (key : Word width) : WordHashGlobalTable.Table width :=
  let hit:=WordHashReservedLookup.lookup stored hash key
  if hit.answerTag.val=0 then stored else
    match WordHashPackedArray.read width stored.data stored.count with
    | none => stored
    | some last =>
      let removed:=unlink stored hash key
      if hit.cursor.val=stored.count.val then
        {removed with count:=word width (stored.count.val-1)}
      else
        let detached:=unlink removed hash last.key
        let inserted:=putAt detached hash hit.cursor last
        {inserted with count:=word width (stored.count.val-1)}

def sourceHit {width buckets : Nat} (stored : WordHashGlobalTable.Table width)
    (hash : Word width → Fin buckets) (key : Word width) : Option Nat :=
  let packet:=WordHashReservedLookup.lookup stored hash key
  if packet.answerTag.val=0 then none else some (packet.cursor.val-1)

theorem lookup_valid (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (Entry width)) (state : State width)
    (hm : Model hash capacity records state)
    (hw : 18<2^width) (hp : 5*(capacity+1)+1<2^width) (key : Word width) :
    WordHashDenseCompact.ValidHit records state key
      (sourceHit (WordHashGlobalTable.finish width state) hash key) := by
  let stored:=WordHashGlobalTable.finish width state
  let packet:=WordHashReservedLookup.lookup stored hash key
  have hc : state.count<2^width := by have ht:=hm.count_le;omega
  have hdata : 4*state.data.size<2^width := by rw [hm.data_size];omega
  have hcount : stored.count.val=state.count := word_value width _ hc
  have hbudget : 5*(stored.count.val+1)+1<2^width := by rw [hcount];have ht:=hm.count_le;omega
  have hcap : stored.data.size/4<2^width := by
    change (WordHashPackedArray.pack width state.data).size/4<2^width
    rw [WordHashPackedArray.size,Nat.mul_div_cancel_left _ (by decide : 0<4)];omega
  have result:=WordHashModelQuery.result width capacity buckets hash records state hm key hw hp
  change (decode packet).answer=WordHashBucketLookup.lookup (WordHashLogicalRecords.logical records) key.val ∧ _ at result
  by_cases hz : packet.answerTag.val=0
  · have answer : (decode packet).answer=none := by simp only [decode,hz,ite_true]
    have missing:=WordHashTypedValue.lookup_none _ key.val (result.1.symm.trans answer)
    change WordHashDenseCompact.ValidHit records state key (if packet.answerTag.val=0 then none else some (packet.cursor.val-1))
    rw [ite_eq_left hz];exact missing
  · have answer : (decode packet).answer=some packet.answer.val := by simp only [decode,hz,ite_false]
    obtain ⟨record,hread,hkey,_⟩:=WordHashHitCursor.stored_hit width buckets stored hash key packet.answer.val hw hbudget hcap answer
    have positive:= (WordHashHitCursor.cursor_valid width stored.data packet.cursor record hread).1
    have source : WordHashLookupArray.read state.data packet.cursor=some record := by
      rw [←WordHashPackedArray.read_pack width state.data packet.cursor (by omega) hdata];exact hread
    have row : (state.data[packet.cursor.val-1]?).getD none=some record := by
      simpa only [WordHashLookupArray.read,show packet.cursor.val≠0 by omega,ite_false] using source
    change WordHashDenseCompact.ValidHit records state key (if packet.answerTag.val=0 then none else some (packet.cursor.val-1))
    rw [ite_eq_right hz]
    exact ⟨record,row,congrArg Fin.val hkey⟩

theorem hit_positive (width buckets : Nat) (stored : WordHashGlobalTable.Table width)
    (hash : Word width → Fin buckets) (key : Word width)
    (hw : 18<2^width) (hc : 5*(stored.count.val+1)+1<2^width)
    (hp : stored.data.size/4<2^width)
    (hz : (WordHashReservedLookup.lookup stored hash key).answerTag.val≠0) :
    0<(WordHashReservedLookup.lookup stored hash key).cursor.val := by
  have answer : (decode (WordHashReservedLookup.lookup stored hash key)).answer=
      some (WordHashReservedLookup.lookup stored hash key).answer.val := by simp only [decode,hz,ite_false]
  obtain ⟨record,hr,_,_⟩:=WordHashHitCursor.stored_hit width buckets stored hash key _ hw hc hp answer
  exact (WordHashHitCursor.cursor_valid width stored.data _ record hr).1

theorem erase_equivalent (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (Entry width)) (state : State width) (key : Word width)
    (hm : Model hash capacity records state) (hn : (WordHashArrayKeys.keys records).Nodup)
    (hw : 18<2^width) (hp : 5*(capacity+1)+1<2^width) :
    erase (WordHashGlobalTable.finish width state) hash key=
      WordHashGlobalTable.finish width (WordHashDenseCompact.eraseAt hash state key
        (sourceHit (WordHashGlobalTable.finish width state) hash key)) := by
  let stored:=WordHashGlobalTable.finish width state
  let packet:=WordHashReservedLookup.lookup stored hash key
  have hc : state.count<2^width := by have ht:=hm.count_le;omega
  have hcount : stored.count.val=state.count := word_value width _ hc
  have hdata : 4*state.data.size<2^width := by rw [hm.data_size];omega
  have hu:=unlink_equivalent width buckets hash state key hc (by omega) hdata
  by_cases hz : packet.answerTag.val=0
  · change erase stored hash key=WordHashGlobalTable.finish width (WordHashDenseCompact.eraseAt hash state key (sourceHit stored hash key))
    simp only [erase,sourceHit,show (WordHashReservedLookup.lookup stored hash key).answerTag.val=0 from hz,ite_true,WordHashDenseCompact.eraseAt]
    rfl
  · have hbudget : 5*(stored.count.val+1)+1<2^width := by rw [hcount];have ht:=hm.count_le;omega
    have hcap : stored.data.size/4<2^width := by
      change (WordHashPackedArray.pack width state.data).size/4<2^width
      rw [WordHashPackedArray.size,Nat.mul_div_cancel_left _ (by decide : 0<4)];omega
    have positive:=hit_positive width buckets stored hash key hw hbudget hcap hz
    change 0<packet.cursor.val at positive
    have valid:=lookup_valid width capacity buckets hash records state hm hw hp key
    change WordHashDenseCompact.ValidHit records state key (if packet.answerTag.val=0 then none else some (packet.cursor.val-1)) at valid
    rw [ite_eq_right hz] at valid
    obtain ⟨victim,hvictim,_⟩:=valid
    have hslot : packet.cursor.val-1<state.count := by
      by_cases hi : packet.cursor.val-1<state.count
      · exact hi
      · have he:=hm.unused (packet.cursor.val-1) (by omega);rw [hvictim] at he;cases he
    obtain ⟨last,hlast⟩:=WordHashDenseOccupancy.last width capacity buckets hash records state hm hn (by omega)
    have readlast : WordHashPackedArray.read width stored.data stored.count=some last := by
      change WordHashPackedArray.read width (WordHashPackedArray.pack width state.data) stored.count=some last
      rw [WordHashPackedArray.read_pack width state.data stored.count (by omega) hdata]
      simp only [WordHashLookupArray.read,hcount,show state.count≠0 by omega,ite_false]
      exact hlast
    change erase stored hash key=WordHashGlobalTable.finish width (WordHashDenseCompact.eraseAt hash state key (sourceHit stored hash key))
    simp only [erase,sourceHit,show (WordHashReservedLookup.lookup stored hash key).answerTag.val≠0 from hz,ite_false,readlast,
      WordHashDenseCompact.eraseAt,hlast]
    by_cases he : packet.cursor.val=state.count
    · have hs : packet.cursor.val-1=state.count-1 := by omega
      rw [hcount,ite_eq_left he,ite_eq_left hs,hu]
      rfl
    · have hs : packet.cursor.val-1≠state.count-1 := by omega
      rw [hcount,ite_eq_right he,ite_eq_right hs,hu]
      let first:=WordHashEraseState.unlink hash state key
      let second:=WordHashEraseState.unlink hash first last.key
      have hfirst : 4*first.data.size<2^width := by
        change 4*(WordHashPackedErase.typed (state.count+1) state.data (head state (hash key)) key).2.size<2^width
        rw [WordHashPackedErase.typed_size];exact hdata
      have hsecond : 4*second.data.size<2^width := by
        change 4*(WordHashPackedErase.typed (first.count+1) first.data (head first (hash last.key)) last.key).2.size<2^width
        rw [WordHashPackedErase.typed_size];exact hfirst
      have hu2:=unlink_equivalent width buckets hash first last.key hc (by omega) hfirst
      rw [hu2]
      have hsize : second.data.size=state.data.size := by
        change (WordHashPackedErase.typed (first.count+1) first.data (head first (hash last.key)) last.key).2.size=state.data.size
        rw [WordHashPackedErase.typed_size]
        change (WordHashPackedErase.typed (state.count+1) state.data (head state (hash key)) key).2.size=state.data.size
        exact WordHashPackedErase.typed_size _ _ _ _ _
      have hi : packet.cursor.val-1<second.data.size := by rw [hsize,hm.data_size];have ht:=hm.count_le;omega
      have hword : word width (packet.cursor.val-1+1)=packet.cursor := by
        apply Fin.ext
        rw [word_value width _ (by have ht:=packet.cursor.isLt;omega)]
        omega
      have put:=put_equivalent width buckets hash second (packet.cursor.val-1) last hi hsecond
      rw [hword] at put
      rw [put]
      rfl

theorem erase_rep (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (Entry width)) (stored : WordHashGlobalTable.Table width)
    (hr : WordHashDenseBank.Rep hash capacity records stored) (key : Word width) :
    ∃ changed,WordHashDenseBank.Rep hash capacity changed (erase stored hash key) ∧
      ∀ query,WordHashBucketLookup.lookup (WordHashLogicalRecords.logical changed) query=
        if query=key.val then none else WordHashBucketLookup.lookup (WordHashLogicalRecords.logical records) query := by
  rcases hr with ⟨hw,hp,hn,state,he,hm,hk⟩
  rw [he]
  have valid:=lookup_valid width capacity buckets hash records state hm hw hp key
  obtain ⟨changed,hrep,hmap⟩:=WordHashDenseCompact.erase_at_rep width capacity buckets hash records state key _ hm hn hk valid hw hp
  rw [erase_equivalent width capacity buckets hash records state key hm hn hw hp]
  exact ⟨changed,hrep,hmap⟩

theorem erase_query (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (Entry width)) (stored : WordHashGlobalTable.Table width)
    (hr : WordHashDenseBank.Rep hash capacity records stored) (key query : Word width) :
    (decode (WordHashReservedLookup.lookup (erase stored hash key) hash query)).answer=
      (if query.val=key.val then none else WordHashBucketLookup.lookup (WordHashLogicalRecords.logical records) query.val) ∧
    (decode (WordHashReservedLookup.lookup (erase stored hash key) hash query)).pc=.done := by
  obtain ⟨changed,hrep,hmap⟩:=erase_rep width capacity buckets hash records stored hr key
  have result:=WordHashDenseBank.query width capacity buckets hash changed _ hrep query
  rw [hmap query.val] at result
  exact result

end DynamicLexBFS.WordHashPackedCompact

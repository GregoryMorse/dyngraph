module
public import WordHashEraseHistory

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashMigration
open WordHashLookupPacket WordHashGlobalBuild WordHashBoundedMap

structure Banks (width : Nat) where
  old : WordHashGlobalTable.Table width
  new : WordHashGlobalTable.Table width

def unionView {width : Nat} (old new : List (Entry width)) (key : Nat) : Option Nat :=
  match view new key with | some value => some value | none => view old key

def Rep {width oldBuckets newBuckets : Nat}
    (oldHash : Word width → Fin oldBuckets) (newHash : Word width → Fin newBuckets)
    (oldCapacity newCapacity : Nat) (old new : List (Entry width)) (banks : Banks width) : Prop :=
  WordHashDenseBank.Rep oldHash oldCapacity old banks.old ∧
  WordHashDenseBank.Rep newHash newCapacity new banks.new ∧
  ∀ key,view old key=none ∨ view new key=none

-- Move the last actual record, so source compaction can never invalidate an
-- enumerated migration cursor. A rejected destination write leaves both banks.
def transfer {width oldBuckets newBuckets : Nat} (oldHash : Word width → Fin oldBuckets)
    (newHash : Word width → Fin newBuckets) (banks : Banks width) : Banks width :=
  match WordHashPackedArray.read width banks.old.data banks.old.count with
  | none => banks
  | some record =>
    match WordHashBoundedAPI.putNat banks.new newHash record.key.val record.value.val with
    | .error _ => banks
    | .ok changed => ⟨(WordHashEraseAPI.eraseNat banks.old oldHash record.key.val).2,changed⟩

theorem tail_pair (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (Entry width)) (stored : WordHashGlobalTable.Table width)
    (hr : WordHashDenseBank.Rep hash capacity records stored)
    (record : WordHashLookupPacketExec.Record width)
    (hs : WordHashPackedArray.read width stored.data stored.count=some record) :
    (record.key,record.value)∈records := by
  rcases hr with ⟨hw,hp,_,state,he,hm,hk⟩
  have hdata : 4*state.data.size<2^width := by rw [hm.data_size];omega
  rw [he] at hs
  change WordHashPackedArray.read width (WordHashPackedArray.pack width state.data)
    (WordHashGlobalTable.finish width state).count=some record at hs
  rw [WordHashPackedArray.read_pack width state.data _ (by omega) hdata] at hs
  have positive: (WordHashGlobalTable.finish width state).count.val≠0 := by
    intro hz;simp only [WordHashLookupArray.read,hz,ite_true] at hs;cases hs
  have count : (WordHashGlobalTable.finish width state).count.val=state.count :=
    word_value width _ (by have hc:=hm.count_le;omega)
  have nonzero : state.count≠0 := by rw [←count];exact positive
  have row : (state.data[state.count-1]?).getD none=some record := by
    simpa only [WordHashLookupArray.read,count,nonzero,ite_false] using hs
  exact WordHashDenseCompact.stored_pair width capacity buckets hash records state hm hk _ record row

theorem transfer_hit (width oldCapacity newCapacity oldBuckets newBuckets : Nat)
    (oldHash : Word width → Fin oldBuckets) (newHash : Word width → Fin newBuckets)
    (old new : List (Entry width)) (banks : Banks width)
    (hr : Rep oldHash newHash oldCapacity newCapacity old new banks)
    (record : WordHashLookupPacketExec.Record width)
    (hs : WordHashPackedArray.read width banks.old.data banks.old.count=some record)
    (room : new.length<newCapacity) :
    ∃ changedOld changedNew,
      Rep oldHash newHash oldCapacity newCapacity changedOld changedNew (transfer oldHash newHash banks) ∧
      unionView changedOld changedNew=unionView old new := by
  have pair:=tail_pair width oldCapacity oldBuckets oldHash old banks.old hr.1 record hs
  have pairmem : (record.key.val,record.value.val)∈WordHashLogicalRecords.logical old := List.mem_map.mpr ⟨_,pair,rfl⟩
  have oldHit : view old record.key.val=some record.value.val :=
    (WordHashLogicalRecords.lookup_member _ record.key.val record.value.val hr.1.2.2.1).mpr pairmem
  have newMiss : view new record.key.val=none := by
    rcases hr.2.2 record.key.val with he | he
    · rw [oldHit] at he;cases he
    · exact he
  obtain ⟨updated,hput,hnew,hnewMap⟩:=WordHashBoundedAPI.correct width newCapacity newBuckets newHash new banks.new hr.2.1
    record.key.val record.value.val ⟨record.key.isLt,record.value.isLt,Or.inr room⟩
  obtain ⟨changedOld,hold,_,holdMap⟩:=WordHashEraseAPI.admitted width oldCapacity oldBuckets oldHash old banks.old hr.1 record.key.val record.key.isLt
  let changedNew:=putRecords new (word width record.key.val) (word width record.value.val)
  have oldView : view changedOld=CertificateCellMap.put (view old) record.key.val none := by
    have query : WordHashBoundedAPI.lookupNat (WordHashEraseAPI.eraseNat banks.old oldHash record.key.val).2 oldHash=view changedOld := by
      funext key;exact WordHashBoundedAPI.query width oldCapacity oldBuckets oldHash changedOld _ hold key
    exact query.symm.trans holdMap
  have newView : view changedNew=CertificateCellMap.put (view new) record.key.val (some record.value.val) := by
    funext key
    have he:=put_effect width new (word width record.key.val) (word width record.value.val) key
    rw [word_value width _ record.key.isLt,word_value width _ record.value.isLt] at he
    exact he
  have actual : transfer oldHash newHash banks=
      Banks.mk (WordHashEraseAPI.eraseNat banks.old oldHash record.key.val).2 updated := by
    simp only [transfer,hs,hput]
  rw [actual]
  refine ⟨changedOld,changedNew,⟨hold,hnew,?_⟩,?_⟩
  · intro key
    rw [oldView,newView]
    by_cases he : key=record.key.val
    · exact Or.inl (by simp only [CertificateCellMap.put,he,ite_true])
    · simpa only [CertificateCellMap.put,he,ite_false] using hr.2.2 key
  · funext key
    change (match view changedNew key with | some value => some value | none => view changedOld key)=
      match view new key with | some value => some value | none => view old key
    rw [oldView,newView]
    by_cases he : key=record.key.val
    · subst key
      simp only [CertificateCellMap.put,ite_true,newMiss,oldHit]
    · simp only [CertificateCellMap.put,he,ite_false]

theorem transfer_no_record (width oldBuckets newBuckets : Nat)
    (oldHash : Word width → Fin oldBuckets) (newHash : Word width → Fin newBuckets)
    (banks : Banks width)
    (hs : WordHashPackedArray.read width banks.old.data banks.old.count=none) :
    transfer oldHash newHash banks=banks := by simp only [transfer,hs]

theorem tail_exists (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (Entry width)) (stored : WordHashGlobalTable.Table width)
    (hr : WordHashDenseBank.Rep hash capacity records stored) (hp : 0<stored.count.val) :
    ∃ record,WordHashPackedArray.read width stored.data stored.count=some record := by
  rcases hr with ⟨hw,hwords,hn,state,he,hm,_⟩
  have hcount : (WordHashGlobalTable.finish width state).count.val=state.count :=
    word_value width _ (by have hc:=hm.count_le;omega)
  rw [he,hcount] at hp
  obtain ⟨record,hrecord⟩:=WordHashDenseOccupancy.last width capacity buckets hash records state hm hn hp
  refine ⟨record,?_⟩
  rw [he]
  change WordHashPackedArray.read width (WordHashPackedArray.pack width state.data) (WordHashGlobalTable.finish width state).count=some record
  rw [WordHashPackedArray.read_pack width state.data _ (by omega)
    (by rw [hm.data_size];omega)]
  simp only [WordHashLookupArray.read,hcount,show state.count≠0 by omega,ite_false]
  exact hrecord

theorem tail_views (width oldCapacity newCapacity oldBuckets newBuckets : Nat)
    (oldHash : Word width → Fin oldBuckets) (newHash : Word width → Fin newBuckets)
    (old new : List (Entry width)) (banks : Banks width)
    (hr : Rep oldHash newHash oldCapacity newCapacity old new banks)
    (record : WordHashLookupPacketExec.Record width)
    (hs : WordHashPackedArray.read width banks.old.data banks.old.count=some record) :
    view old record.key.val=some record.value.val ∧ view new record.key.val=none := by
  have pair:=tail_pair width oldCapacity oldBuckets oldHash old banks.old hr.1 record hs
  have hp : (record.key.val,record.value.val)∈WordHashLogicalRecords.logical old := List.mem_map.mpr ⟨_,pair,rfl⟩
  have hit : view old record.key.val=some record.value.val :=
    (WordHashLogicalRecords.lookup_member _ record.key.val record.value.val hr.1.2.2.1).mpr hp
  refine ⟨hit,?_⟩
  rcases hr.2.2 record.key.val with he | he
  · rw [hit] at he;cases he
  · exact he

theorem transfer_counts (width oldCapacity newCapacity oldBuckets newBuckets : Nat)
    (oldHash : Word width → Fin oldBuckets) (newHash : Word width → Fin newBuckets)
    (old new : List (Entry width)) (banks : Banks width)
    (hr : Rep oldHash newHash oldCapacity newCapacity old new banks)
    (record : WordHashLookupPacketExec.Record width)
    (hs : WordHashPackedArray.read width banks.old.data banks.old.count=some record)
    (room : new.length<newCapacity) :
    (transfer oldHash newHash banks).old.count.val+1=banks.old.count.val ∧
    (transfer oldHash newHash banks).new.count.val=banks.new.count.val+1 ∧
    (transfer oldHash newHash banks).old.count.val+(transfer oldHash newHash banks).new.count.val=
      banks.old.count.val+banks.new.count.val := by
  have views:=tail_views width oldCapacity newCapacity oldBuckets newBuckets oldHash newHash old new banks hr record hs
  obtain ⟨updated,hput,hnew,_⟩:=WordHashBoundedAPI.correct width newCapacity newBuckets newHash new banks.new hr.2.1
    record.key.val record.value.val ⟨record.key.isLt,record.value.isLt,Or.inr room⟩
  have oldHit : view old record.key.val≠none := by rw [views.1];intro he;cases he
  have erase:=WordHashEraseHistory.erase_room width oldCapacity oldBuckets oldHash old banks.old hr.1 record.key.val record.key.isLt oldHit
  have oldLayout:=WordHashBoundedAPI.layout width newCapacity newBuckets newHash new banks.new hr.2.1
  have layout:=WordHashBoundedAPI.layout width newCapacity newBuckets newHash _ updated hnew
  have hl : (putRecords new (word width record.key.val) (word width record.value.val)).length=new.length+1 := by
    simp only [putRecords,word_value width _ record.key.isLt,views.2,List.length_cons]
  have fresh : updated.count.val=banks.new.count.val+1 := by rw [layout.1,hl,oldLayout.1]
  simp only [transfer,hs,hput]
  refine ⟨erase.1,fresh,?_⟩
  have hc:=erase.1;omega

theorem transfer_preserves (width oldCapacity newCapacity oldBuckets newBuckets : Nat)
    (oldHash : Word width → Fin oldBuckets) (newHash : Word width → Fin newBuckets)
    (old new : List (Entry width)) (banks : Banks width)
    (hr : Rep oldHash newHash oldCapacity newCapacity old new banks) :
    ∃ changedOld changedNew,
      Rep oldHash newHash oldCapacity newCapacity changedOld changedNew (transfer oldHash newHash banks) ∧
      unionView changedOld changedNew=unionView old new := by
  cases hs : WordHashPackedArray.read width banks.old.data banks.old.count with
  | none => rw [transfer_no_record width oldBuckets newBuckets oldHash newHash banks hs];exact ⟨old,new,hr,rfl⟩
  | some record =>
    by_cases room : new.length<newCapacity
    · exact transfer_hit width oldCapacity newCapacity oldBuckets newBuckets oldHash newHash old new banks hr record hs room
    · have views:=tail_views width oldCapacity newCapacity oldBuckets newBuckets oldHash newHash old new banks hr record hs
      have layout:=WordHashBoundedAPI.layout width newCapacity newBuckets newHash new banks.new hr.2.1
      have full : new.length=newCapacity := by have hb:=layout.2.2;omega
      have rejected:=WordHashBoundedAPI.full width newCapacity newBuckets newHash new banks.new hr.2.1
        (word width record.key.val) (word width record.value.val)
        (by rw [word_value width _ record.key.isLt];exact views.2) full
      have hput : WordHashBoundedAPI.putNat banks.new newHash record.key.val record.value.val=.error .full := by
        simp only [WordHashBoundedAPI.putNat,record.key.isLt,record.value.isLt,and_self,ite_true]
        exact rejected
      simp only [transfer,hs,hput];exact ⟨old,new,hr,rfl⟩

theorem transfer_progress (width oldCapacity newCapacity oldBuckets newBuckets : Nat)
    (oldHash : Word width → Fin oldBuckets) (newHash : Word width → Fin newBuckets)
    (old new : List (Entry width)) (banks : Banks width)
    (hr : Rep oldHash newHash oldCapacity newCapacity old new banks)
    (positive : 0<banks.old.count.val)
    (fits : banks.old.count.val+banks.new.count.val≤newCapacity) :
    (transfer oldHash newHash banks).old.count.val+1=banks.old.count.val ∧
    (transfer oldHash newHash banks).new.count.val=banks.new.count.val+1 ∧
    (transfer oldHash newHash banks).old.count.val+(transfer oldHash newHash banks).new.count.val=
      banks.old.count.val+banks.new.count.val := by
  obtain ⟨record,hrecord⟩:=tail_exists width oldCapacity oldBuckets oldHash old banks.old hr.1 positive
  have layout:=WordHashBoundedAPI.layout width newCapacity newBuckets newHash new banks.new hr.2.1
  have room : new.length<newCapacity := by rw [←layout.1];omega
  exact transfer_counts width oldCapacity newCapacity oldBuckets newBuckets oldHash newHash old new banks hr record hrecord room

end DynamicLexBFS.WordHashMigration

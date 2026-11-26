module
public import WordHashLazyInsert

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashLazyOverwrite
open WordHashLookupPacket
open WordHashLazyBank (State project load lookup)

def store {width : Nat} (state : State width) (index : Word width)
    (record : WordHashLookupPacketExec.Record width) : State width :=
  {state with data := WordHashPackedWrite.write width state.data index (some record)}

theorem store_load {width : Nat} (capacity : Nat) (state : State width)
    (index address : Word width) (record : WordHashLookupPacketExec.Record width)
    (hd : state.data.size=4*capacity) (hc : state.count.val≤capacity)
    (hi : index.val<state.count.val) (hw : 4*capacity<2^width) (hone : 1<2^width) :
    load (store state index record) address =
      if address.val=index.val+1 then some record else load state address := by
  have hp : index.val<capacity := by omega
  simp only [load,store]
  rw [WordHashLazyBank.packed_write_read capacity state.data index address (some record) hd hp hw hone]
  by_cases he : address.val=index.val+1
  · have hn : ¬state.count.val<address.val := by omega
    simp only [he,ite_true]
    simpa only [he] using (ite_eq_right hn : (if state.count.val<address.val then none else some record)=some record)
  · simp only [he,ite_false]

theorem store_project {width : Nat} (capacity buckets : Nat) (state : State width)
    (index : Word width) (record : WordHashLookupPacketExec.Record width)
    (hd : state.data.size=4*capacity) (hc : state.count.val≤capacity)
    (hi : index.val<state.count.val) (hw : 4*capacity<2^width) (hone : 1<2^width) :
    project buckets (store state index record) =
      {(project buckets state) with data := (project buckets state).data.setIfInBounds index.val (some record)} := by
  have hp : index.val<capacity := by omega
  have hraw : (store state index record).data.size=state.data.size := by
    simp only [store,WordHashLazyBank.packed_write_raw capacity state.data index _ hp hw,WordHashPackedWrite.size]
  have hsize : (project buckets state).data.size=capacity := by
    simp only [project,Array.size_ofFn,hd,Nat.mul_div_cancel_left _ (by decide : 0<4)]
  have hdata : (project buckets (store state index record)).data =
      (project buckets state).data.setIfInBounds index.val (some record) := by
    apply Array.ext
    · simp only [project,Array.size_ofFn,Array.size_setIfInBounds,hraw]
    · intro query hl hr
      have hq : query<capacity := by rw [Array.size_setIfInBounds,hsize] at hr;exact hr
      have hv : (word width (query+1)).val=query+1 := word_value width _ (by omega)
      have hleft:=WordHashLazyBank.data_cell buckets (store state index record) query
        (by rw [hraw,hd,Nat.mul_div_cancel_left _ (by decide : 0<4)];exact hq)
      rw [store_load capacity state index _ record hd hc hi hw hone,hv] at hleft
      have hold:=WordHashLazyBank.data_cell buckets state query
        (by rw [hd,Nat.mul_div_cancel_left _ (by decide : 0<4)];exact hq)
      have hin : index.val<(project buckets state).data.size := by rw [hsize];exact hp
      have hright : (((project buckets state).data.setIfInBounds index.val (some record))[query]?).getD none =
          if query=index.val then some record else load state (word width (query+1)) := by
        by_cases he : query=index.val
        · subst query
          simp only [Array.getElem?_setIfInBounds_self_of_lt hin,Option.getD_some,ite_true]
        · simp only [Array.getElem?_setIfInBounds_ne (Ne.symm he),he,ite_false,hold]
      have he : query+1=index.val+1 ↔ query=index.val := by omega
      have heq := hleft.trans (by simpa only [he] using hright.symm)
      simpa only [Array.getElem?_eq_getElem hl,Array.getElem?_eq_getElem hr,Option.getD_some] using heq
  change WordHashGlobalBuild.State.mk (project buckets state).heads
    (project buckets (store state index record)).data (project buckets state).count = _
  rw [hdata]

def overwrite {width buckets : Nat} (state : State width) (hash : Word width → Fin buckets)
    (key value : Word width) : State width :=
  let packet := lookup state hash key
  if packet.answerTag.val=0 then state else
    match load state packet.cursor with
    | none => state
    | some record => store state (word width (packet.cursor.val-1)) {record with value := value}

theorem miss {width buckets : Nat} (state : State width) (hash : Word width → Fin buckets)
    (key value : Word width) (ha : (decode (lookup state hash key)).answer=none) :
    overwrite state hash key value=state := by
  by_cases hz : (lookup state hash key).answerTag.val=0
  · simp only [overwrite,hz,ite_true]
  · simp only [decode,hz,ite_false] at ha;cases ha

theorem hit_record {width : Nat} (capacity buckets : Nat) (state : State width)
    (hash : Word width → Fin buckets) (records : List (WordHashGlobalBuild.Entry width))
    (hm : WordHashGlobalBuild.Model hash capacity records (project buckets state))
    (hd : state.data.size=4*capacity) (key value : Word width) (previous : Nat)
    (ha : (decode (lookup state hash key)).answer=some previous)
    (hw : 18<2^width) (hp : 5*(capacity+1)+1<2^width) :
    ∃ record,load state (lookup state hash key).cursor=some record ∧ record.key=key ∧
      ((project buckets state).data[(lookup state hash key).cursor.val-1]?).getD none=some record ∧
      (lookup state hash key).cursor.val-1<state.count.val := by
  let source:=project buckets state
  let table:=WordHashGlobalTable.finish width source
  have hlookup:=WordHashLazyBank.lookup_refinement capacity buckets state hash key hd hw (by omega)
  have haold : (decode (WordHashReservedLookup.lookup table hash key)).answer=some previous := by
    rw [←hlookup];exact ha
  have hcount : table.count.val=state.count.val := by
    exact word_value width _ state.count.isLt
  have hcap : source.data.size=capacity := hm.data_size
  have hbound : state.count.val≤capacity := hm.count_le
  have hsize : table.data.size/4<2^width := by
    simp only [table,WordHashGlobalTable.finish,WordHashPackedArray.size,hcap,
      Nat.mul_div_cancel_left _ (by decide : 0<4)];omega
  obtain ⟨record,hr,hkey,_⟩:=WordHashHitCursor.stored_hit width buckets table hash key previous hw
    (by rw [hcount];omega) hsize haold
  obtain ⟨_,hcell,_⟩:=WordHashValueStore.image width buckets source hash key value previous record
    (by omega) (by rw [hcap];omega) haold hr
  have hload : load state (WordHashReservedLookup.lookup table hash key).cursor=some record := by
    rw [WordHashLazyBank.load_refinement buckets state]
    exact (WordHashPackedArray.read_pack width source.data _ (by omega) (by rw [hcap];omega)).symm.trans hr
  have hindex:=WordHashValueInvariant.slot_lt_count width capacity buckets hash records source hm _ record hcell
  rw [←hlookup] at hcell hload hindex
  exact ⟨record,hload,hkey,hcell,hindex⟩

theorem correct {width : Nat} (capacity buckets : Nat) (state : State width)
    (hash : Word width → Fin buckets) (records : List (WordHashGlobalBuild.Entry width))
    (hm : WordHashGlobalBuild.Model hash capacity records (project buckets state))
    (hk : WordHashArrayKeys.Model (project buckets state) (WordHashArrayKeys.keys records))
    (hd : state.data.size=4*capacity) (key value : Word width)
    (hw : 18<2^width) (hp : 5*(capacity+1)+1<2^width) :
    WordHashGlobalBuild.Model hash capacity (records.map (WordHashTypedValue.replace key value))
      (project buckets (overwrite state hash key value)) ∧
    WordHashArrayKeys.Model (project buckets (overwrite state hash key value))
      (WordHashArrayKeys.keys (records.map (WordHashTypedValue.replace key value))) := by
  have hquery:=WordHashLazyBank.query_correct capacity buckets state hash records hm hd key hw hp
  cases ha : WordHashBucketLookup.lookup (WordHashLogicalRecords.logical records) key.val with
  | none =>
    have hmissing:=WordHashTypedValue.lookup_none (WordHashLogicalRecords.logical records) key.val ha
    rw [miss state hash key value (hquery.1.trans ha),WordHashTypedValue.miss width key value records hmissing]
    exact ⟨hm,hk⟩
  | some previous =>
    obtain ⟨record,hr,hkey,hcell,hindex⟩:=hit_record capacity buckets state hash records hm hd key value previous
      (hquery.1.trans ha) hw hp
    have htag : (lookup state hash key).answerTag.val≠0 := by
      intro hz
      have hn:=hquery.1.trans ha
      simp only [decode,hz,ite_true] at hn;cases hn
    have hword : (word width ((lookup state hash key).cursor.val-1)).val=(lookup state hash key).cursor.val-1 :=
      word_value width _ (by have h:=(lookup state hash key).cursor.isLt;omega)
    simp only [overwrite,htag,ite_false,hr]
    rw [store_project capacity buckets state _ _ hd hm.count_le (by rw [hword];exact hindex) (by omega) (by omega),hword]
    exact WordHashValueInvariant.model width capacity buckets hash records _ _ record key value hm hk hcell hkey

theorem metadata {width buckets : Nat} (state : State width) (hash : Word width → Fin buckets)
    (key value : Word width) :
    (overwrite state hash key value).heads=state.heads ∧
      (overwrite state hash key value).count=state.count ∧
      (overwrite state hash key value).data.size=state.data.size := by
  dsimp only [overwrite]
  split
  · exact ⟨rfl,rfl,rfl⟩
  · split
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,by simp only [store,WordHashPackedWrite.write,Array.size_setIfInBounds]⟩

theorem head_shape {width : Nat} (buckets : Nat) (state : State width)
    (hash : Word width → Fin buckets) (key value : Word width)
    (hs : WordHashLazyHeads.Shape buckets state.heads) :
    WordHashLazyHeads.Shape buckets (overwrite state hash key value).heads := by
  rw [(metadata state hash key value).1]
  exact hs

theorem queries {width : Nat} (capacity buckets : Nat) (state : State width)
    (hash : Word width → Fin buckets) (records : List (WordHashGlobalBuild.Entry width))
    (hm : WordHashGlobalBuild.Model hash capacity records (project buckets state))
    (hk : WordHashArrayKeys.Model (project buckets state) (WordHashArrayKeys.keys records))
    (hd : state.data.size=4*capacity) (key value query : Word width)
    (hw : 18<2^width) (hp : 5*(capacity+1)+1<2^width) :
    (decode (lookup (overwrite state hash key value) hash query)).answer=
        (WordHashBucketLookup.lookup (WordHashLogicalRecords.logical records) query.val).map
          (fun old => if query.val=key.val then value.val else old) ∧
      (decode (lookup (overwrite state hash key value) hash query)).pc=.done := by
  have hnew:=correct capacity buckets state hash records hm hk hd key value hw hp
  have hdata:=(metadata state hash key value).2.2.trans hd
  have hq:=WordHashLazyBank.query_correct capacity buckets _ hash _ hnew.1 hdata query hw hp
  rw [WordHashTypedValue.logical,WordHashChainValue.lookup] at hq
  exact hq

end DynamicLexBFS.WordHashLazyOverwrite

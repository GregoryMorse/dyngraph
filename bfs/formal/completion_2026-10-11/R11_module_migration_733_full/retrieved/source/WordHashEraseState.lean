module
public import WordHashDenseOccupancy

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashEraseState
open WordHashLookupPacket WordHashGlobalBuild WordHashLinkedLookup

def eraseRecords {width : Nat} (key : Word width) (records : List (Entry width)) :=
  records.filter fun entry => decide (entry.1.val≠key.val)

-- During the two unlinks count is an unchanged high-water mark. The public
-- compact operation must restore count_eq and the original DenseBank.Rep.
structure Shape {width buckets : Nat} (hash : Word width → Fin buckets) (capacity : Nat)
    (records : List (Entry width)) (state : State width) : Prop where
  heads_size : state.heads.size=buckets
  data_size : state.data.size=capacity
  live_le : records.length≤state.count
  count_le : state.count≤capacity
  heads_bound : ∀ index : Fin buckets,(head state index).val≤state.count
  unused : ∀ index,state.count≤index → (state.data[index]?).getD none=none
  chains : ∀ index : Fin buckets,Chain (WordHashSharedHeap.heap state.data)
    (head state index).val (bucket hash records index)

def unlink {width buckets : Nat} (hash : Word width → Fin buckets)
    (state : State width) (key : Word width) : State width :=
  let result:=WordHashPackedErase.typed (state.count+1) state.data (head state (hash key)) key
  {state with heads:=state.heads.setIfInBounds (hash key).val result.1,data:=result.2}

theorem initial_shape (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (Entry width)) (state : State width) (hm : Model hash capacity records state) :
    Shape hash capacity records state :=
  ⟨hm.heads_size,hm.data_size,by rw [hm.count_eq];exact Nat.le_refl _,hm.count_le,hm.heads_bound,hm.unused,hm.chains⟩

theorem filter_missing (key : Nat) (records : List WordHashBucketLookup.Entry)
    (hm : key ∉ records.map Prod.fst) :
    records.filter (fun entry => decide (entry.1≠key))=records := by
  induction records with
  | nil => rfl
  | cons entry rest ih =>
    have he : entry.1≠key := by
      intro he;exact hm (List.mem_cons.mpr (Or.inl he.symm))
    have hr : key ∉ rest.map Prod.fst := by intro hr;exact hm (List.mem_cons_of_mem _ hr)
    rw [List.filter_cons,show decide (entry.1≠key)=true by simp [he]]
    change entry::rest.filter (fun item => decide (item.1≠key))=entry::rest
    rw [ih hr]

theorem remove_filter (key : Nat) (records : List WordHashBucketLookup.Entry)
    (hn : (records.map Prod.fst).Nodup) :
    WordHashChainErase.remove key records=records.filter (fun entry => decide (entry.1≠key)) := by
  induction records with
  | nil => rfl
  | cons entry rest ih =>
    have hp:=List.nodup_cons.mp hn
    by_cases he : entry.1=key
    · have hr : key ∉ rest.map Prod.fst := by rw [←he];exact hp.1
      rw [WordHashChainErase.remove,ite_eq_left he,List.filter_cons,
        show decide (entry.1≠key)=false by simp [he]]
      change rest=rest.filter (fun item => decide (item.1≠key))
      exact (filter_missing key rest hr).symm
    · rw [WordHashChainErase.remove,ite_eq_right he,List.filter_cons,
        show decide (entry.1≠key)=true by simp [he]]
      change entry::WordHashChainErase.remove key rest=entry::rest.filter (fun item => decide (item.1≠key))
      rw [ih hp.2]

theorem bucket_erase (width buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (Entry width)) (key : Word width) (index : Fin buckets) :
    bucket hash (eraseRecords key records) index=
      (bucket hash records index).filter (fun entry => decide (entry.1≠key.val)) := by
  induction records with
  | nil => rfl
  | cons entry rest ih =>
    dsimp only [eraseRecords] at ih
    simp only [decide_not] at ih
    by_cases hk : entry.1.val=key.val <;> by_cases hb : hash entry.1=index <;>
      simp [eraseRecords,bucket_cons,hk,hb,ih]

theorem bucket_nodup (width buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (Entry width)) (index : Fin buckets)
    (hn : (WordHashArrayKeys.keys records).Nodup) :
    ((bucket hash records index).map Prod.fst).Nodup := by
  have hs : List.Sublist
      ((records.filter (fun entry => decide (hash entry.1=index))).map (fun entry => entry.1.val))
      (records.map (fun entry => entry.1.val)) := List.Sublist.map _ List.filter_sublist
  have hn' : (records.map (fun entry => entry.1.val)).Nodup := by
    simpa only [WordHashArrayKeys.keys,WordHashLogicalRecords.logical,List.map_map,Function.comp_def] using hn
  simpa only [bucket,List.map_map,Function.comp_def] using List.Nodup.sublist hs hn'

theorem bucket_origin (width buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (Entry width)) (index : Fin buckets) (key : Nat)
    (hm : key ∈ (bucket hash records index).map Prod.fst) :
    ∃ entry ∈ records,entry.1.val=key ∧ hash entry.1=index := by
  have hm' : key ∈ (records.filter (fun entry => decide (hash entry.1=index))).map (fun entry => entry.1.val) := by
    simpa only [bucket,List.map_map,Function.comp_def] using hm
  obtain ⟨entry,he,hkey⟩:=List.mem_map.mp hm'
  have hp:=List.mem_filter.mp he
  exact ⟨entry,hp.1,hkey,of_decide_eq_true hp.2⟩

theorem bucket_disjoint (width buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (Entry width)) (left right : Fin buckets) (key : Nat)
    (hl : key ∈ (bucket hash records left).map Prod.fst)
    (hr : key ∈ (bucket hash records right).map Prod.fst) : left=right := by
  obtain ⟨le,_,hkl,hi⟩:=bucket_origin width buckets hash records left key hl
  obtain ⟨re,_,hkr,hj⟩:=bucket_origin width buckets hash records right key hr
  have he : le.1=re.1 := Fin.ext (hkl.trans hkr.symm)
  exact hi.symm.trans ((congrArg hash he).trans hj)

theorem missing_other (width buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (Entry width)) (index : Fin buckets) (key : Word width)
    (hi : hash key≠index) : key.val ∉ (bucket hash records index).map Prod.fst := by
  intro hm
  obtain ⟨entry,_,hk,hb⟩:=bucket_origin width buckets hash records index key.val hm
  have he : entry.1=key := Fin.ext hk
  rw [he] at hb;exact hi hb

theorem unlink_head (width buckets : Nat) (hash : Word width → Fin buckets)
    (state : State width) (key : Word width) (index : Fin buckets) (hs : state.heads.size=buckets) :
    head (unlink hash state key) index=
      if hash key=index then (WordHashPackedErase.typed (state.count+1) state.data (head state (hash key)) key).1
      else head state index := by
  have hb : (hash key).val<state.heads.size := by rw [hs];exact (hash key).isLt
  by_cases he : hash key=index
  · subst index
    simp only [head,unlink,Array.getElem?_setIfInBounds_self_of_lt hb,Option.getD_some,ite_true]
  · have hn : (hash key).val≠index.val := by intro hn;exact he (Fin.ext hn)
    simp only [head,unlink,Array.getElem?_setIfInBounds_ne hn,he,ite_false]

theorem heap_none_slot (width : Nat)
    (data : Array (Option (WordHashLookupPacketExec.Record width))) (index : Nat)
    (hn : WordHashSharedHeap.heap data (index+1)=none) : (data[index]?).getD none=none := by
  have hp : index+1≠0 := by omega
  simp only [WordHashSharedHeap.heap,hp,ite_false,Nat.add_sub_cancel] at hn
  cases hs : (data[index]?).getD none with
  | none => rfl
  | some record => rw [hs] at hn;cases hn

theorem head_bound (width : Nat) (state : State width) (address : Nat)
    (records : List WordHashBucketLookup.Entry)
    (hc : Chain (WordHashSharedHeap.heap state.data) address records)
    (hu : ∀ index,state.count≤index → (state.data[index]?).getD none=none) : address≤state.count := by
  cases hc with
  | nil => exact Nat.zero_le _
  | cons address node rest hn hs ht =>
    by_cases hb : address≤state.count
    · exact hb
    · have hi : state.count≤address-1 := by omega
      simp only [WordHashSharedHeap.heap,hn,ite_false,hu (address-1) hi,Option.map_none] at hs
      cases hs

theorem unlink_shape (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (Entry width)) (state : State width) (key : Word width)
    (hm : Shape hash capacity records state) (hn : (WordHashArrayKeys.keys records).Nodup) :
    Shape hash capacity (eraseRecords key records) (unlink hash state key) := by
  let result:=WordHashPackedErase.typed (state.count+1) state.data (head state (hash key)) key
  have hc:=hm.chains (hash key)
  have hf : (bucket hash records (hash key)).length≤state.count+1 := by
    have hl:=bucket_length width buckets hash records (hash key)
    have hb:=hm.live_le;omega
  have hv:=WordHashPackedErase.typed_view width (state.count+1) state.data (head state (hash key)) key
  have he : WordHashSharedHeap.heap (unlink hash state key).data=
      (WordHashChainErase.erase (state.count+1) (WordHashSharedHeap.heap state.data)
        (head state (hash key)).val key.val).2 := congrArg Prod.snd hv
  have unused : ∀ index,(unlink hash state key).count≤index →
      ((unlink hash state key).data[index]?).getD none=none := by
    intro index hi
    have hi' : state.count≤index := hi
    have hold : WordHashSharedHeap.heap state.data (index+1)=none := by
      have hp : index+1≠0 := by omega
      simp only [WordHashSharedHeap.heap,hp,ite_false,Nat.add_sub_cancel,hm.unused index hi',Option.map_none]
    apply heap_none_slot width _ index
    rw [he,WordHashChainErase.untouched _ _ _ key.val (state.count+1) (index+1) hc hf]
    · exact hold
    · intro node hs;rw [hold] at hs;cases hs
  have chains : ∀ index : Fin buckets,Chain (WordHashSharedHeap.heap (unlink hash state key).data)
      (head (unlink hash state key) index).val (bucket hash (eraseRecords key records) index) := by
    intro index
    rw [unlink_head width buckets hash state key index hm.heads_size,bucket_erase]
    by_cases hi : hash key=index
    · subst index
      simp only [ite_true]
      rw [←remove_filter key.val _ (bucket_nodup width buckets hash records (hash key) hn)]
      have h:=WordHashChainErase.chain _ _ _ key.val (state.count+1) hc hf
        (bucket_nodup width buckets hash records (hash key) hn)
      rw [←hv] at h
      exact h
    · simp only [hi,ite_false,filter_missing key.val _ (missing_other width buckets hash records index key hi)]
      apply WordHashChainErase.transfer _ _ _ _ (hm.chains index)
      intro cursor node hread hmem
      rw [he,WordHashChainErase.untouched _ _ _ key.val (state.count+1) cursor hc hf]
      · exact hread
      · intro stored hs htarget
        have hnode:=Option.some.inj (hs.symm.trans hread)
        subst stored
        exact hi (bucket_disjoint width buckets hash records (hash key) index node.key htarget hmem)
  refine ⟨?_,?_,?_,hm.count_le,?_,unused,chains⟩
  · simp only [unlink,Array.size_setIfInBounds,hm.heads_size]
  · exact (WordHashPackedErase.typed_size width (state.count+1) state.data (head state (hash key)) key).trans hm.data_size
  · have hl:=List.length_filter_le (fun entry : Entry width => decide (entry.1.val≠key.val)) records
    exact Nat.le_trans hl hm.live_le
  · intro index
    exact head_bound width (unlink hash state key) _ _ (chains index) unused

theorem key_mem_erase (width : Nat) (records : List (Entry width)) (key : Word width) (name : Nat) :
    name ∈ WordHashArrayKeys.keys (eraseRecords key records) ↔
      name ∈ WordHashArrayKeys.keys records ∧ name≠key.val := by
  have old : WordHashArrayKeys.keys records=records.map (fun entry => entry.1.val) := by
    simp only [WordHashArrayKeys.keys,WordHashLogicalRecords.logical,List.map_map,Function.comp_def]
  have changed : WordHashArrayKeys.keys (eraseRecords key records)=
      (eraseRecords key records).map (fun entry => entry.1.val) := by
    simp only [WordHashArrayKeys.keys,WordHashLogicalRecords.logical,List.map_map,Function.comp_def]
  rw [old,changed]
  constructor
  · intro hm
    obtain ⟨entry,he,hname⟩:=List.mem_map.mp hm
    have hp:=List.mem_filter.mp he
    have hn : entry.1.val≠key.val := of_decide_eq_true hp.2
    exact ⟨List.mem_map.mpr ⟨entry,hp.1,hname⟩,hname ▸ hn⟩
  · rintro ⟨hm,hn⟩
    obtain ⟨entry,he,hname⟩:=List.mem_map.mp hm
    apply List.mem_map.mpr
    refine ⟨entry,List.mem_filter.mpr ⟨he,?_⟩,hname⟩
    have hk : entry.1.val≠key.val := hname ▸ hn
    change decide (entry.1.val≠key.val)=true
    exact decide_eq_true hk

theorem own_bucket_mem (width buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (Entry width)) (key : Word width)
    (hm : key.val ∈ WordHashArrayKeys.keys records) :
    key.val ∈ (bucket hash records (hash key)).map Prod.fst := by
  have hm' : key.val ∈ records.map (fun entry => entry.1.val) := by
    simpa only [WordHashArrayKeys.keys,WordHashLogicalRecords.logical,List.map_map,Function.comp_def] using hm
  obtain ⟨entry,he,hkey⟩:=List.mem_map.mp hm'
  have hw : entry.1=key := Fin.ext hkey
  apply List.mem_map.mpr
  refine ⟨(entry.1.val,entry.2.val),List.mem_map.mpr ⟨entry,?_,rfl⟩,hkey⟩
  exact List.mem_filter.mpr ⟨he,by simp [hw]⟩

theorem typed_key_image (width fuel : Nat)
    (data : Array (Option (WordHashLookupPacketExec.Record width))) (address key : Word width)
    (row : Nat) (current : WordHashLookupPacketExec.Record width)
    (hc : ((WordHashPackedErase.typed fuel data address key).2[row]?).getD none=some current) :
    ∃ old,(data[row]?).getD none=some old ∧ current.key.val=old.key.val := by
  induction fuel generalizing data address with
  | zero => exact ⟨current,hc,rfl⟩
  | succ fuel ih =>
    by_cases hz : address.val=0
    · simp only [WordHashPackedErase.typed,hz,ite_true] at hc
      exact ⟨current,hc,rfl⟩
    · cases hs : WordHashLookupArray.read data address with
      | none =>
        simp only [WordHashPackedErase.typed,hz,ite_false,hs] at hc
        exact ⟨current,hc,rfl⟩
      | some node =>
        have hb:=WordHashPackedErase.read_some width data address node hs
        have ho : (data[address.val-1]?).getD none=some node := by
          simpa only [WordHashLookupArray.read,hz,ite_false] using hs
        by_cases he : node.key.val=key.val
        · simp only [WordHashPackedErase.typed,hz,ite_false,hs,he,ite_true] at hc
          by_cases hr : row=address.val-1
          · subst row
            rw [Array.getElem?_setIfInBounds_self_of_lt hb.2,Option.getD_some] at hc
            cases hc
          · rw [Array.getElem?_setIfInBounds_ne (Ne.symm hr)] at hc
            exact ⟨current,hc,rfl⟩
        · by_cases ht : (WordHashPackedErase.typed fuel data node.next key).1.val=node.next.val
          · simp only [WordHashPackedErase.typed,hz,ite_false,hs,he,ht,ite_true] at hc
            exact ih data node.next hc
          · simp only [WordHashPackedErase.typed,hz,ite_false,hs,he,ht,ite_false] at hc
            by_cases hr : row=address.val-1
            · subst row
              have hi : address.val-1<(WordHashPackedErase.typed fuel data node.next key).2.size := by
                rw [WordHashPackedErase.typed_size];exact hb.2
              rw [Array.getElem?_setIfInBounds_self_of_lt hi,Option.getD_some] at hc
              have hv:=Option.some.inj hc
              subst current
              exact ⟨node,ho,rfl⟩
            · rw [Array.getElem?_setIfInBounds_ne (Ne.symm hr)] at hc
              exact ih data node.next hc

theorem clear_target (heap : Heap) (address : Nat) (records : List WordHashBucketLookup.Entry)
    (hc : Chain heap address records) (hu : WordHashChainValue.Unique heap)
    (query fuel cursor : Nat) (stored : Node) (hf : records.length≤fuel)
    (hm : query ∈ records.map Prod.fst) (hs : heap cursor=some stored) (hk : stored.key=query) :
    (WordHashChainErase.erase fuel heap address query).2 cursor=none := by
  induction hc generalizing fuel with
  | nil => cases hm
  | cons address node rest hn hread ht ih =>
    cases fuel with
    | zero => simp only [List.length_cons] at hf;omega
    | succ fuel =>
      have hl : rest.length≤fuel := by simp only [List.length_cons] at hf;omega
      by_cases he : node.key=query
      · have ha : address=cursor := hu address cursor node stored hread hs (he.trans hk.symm)
        subst cursor
        simp only [WordHashChainErase.erase,hn,ite_false,hread,he,ite_true,WordHashChainErase.clear]
      · have hr : query ∈ rest.map Prod.fst := by
          rcases List.mem_cons.mp hm with hm | hm
          · exact False.elim (he hm.symm)
          · exact hm
        have ha : cursor≠address := by
          intro ha
          rw [ha] at hs
          have hv:=Option.some.inj (hread.symm.trans hs)
          exact he ((congrArg Node.key hv).trans hk)
        have htail:=ih fuel hl hr
        simp only [WordHashChainErase.erase,hn,ite_false,hread,he]
        split
        · exact htail
        · simp only [WordHashLinkedBuild.write,ha,ite_false];exact htail

theorem unlink_keys (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (Entry width)) (state : State width) (key : Word width)
    (hm : Shape hash capacity records state)
    (hk : WordHashArrayKeys.Model state (WordHashArrayKeys.keys records)) :
    WordHashArrayKeys.Model (unlink hash state key) (WordHashArrayKeys.keys (eraseRecords key records)) := by
  have hc:=hm.chains (hash key)
  have hf : (bucket hash records (hash key)).length≤state.count+1 := by
    have hl:=bucket_length width buckets hash records (hash key)
    have hb:=hm.live_le;omega
  have hu : WordHashChainValue.Unique (WordHashSharedHeap.heap state.data) :=
    WordHashArrayKeys.heap_unique width state _ hk
  have hv:=WordHashPackedErase.typed_view width (state.count+1) state.data (head state (hash key)) key
  have image : ∀ (row : Nat) (current : WordHashLookupPacketExec.Record width),
      ((unlink hash state key).data[row]?).getD none=some current →
      ∃ old : WordHashLookupPacketExec.Record width,
        (state.data[row]?).getD none=some old ∧ current.key.val=old.key.val :=
    fun row current hread => typed_key_image width (state.count+1) state.data (head state (hash key)) key row current hread
  constructor
  · intro row current hread
    obtain ⟨old,hold,hkey⟩:=image row current hread
    have hname : current.key.val ∈ WordHashArrayKeys.keys records := hkey ▸ hk.present row old hold
    apply (key_mem_erase width records key current.key.val).mpr
    refine ⟨hname,?_⟩
    intro he
    have hp : key.val ∈ WordHashArrayKeys.keys records := he ▸ hname
    have hcursor : WordHashSharedHeap.heap state.data (row+1)=some (WordHashSharedHeap.node old) := by
      have hn : row+1≠0 := by omega
      simp only [WordHashSharedHeap.heap,hn,ite_false,Nat.add_sub_cancel,hold,Option.map_some]
    have erased:=clear_target _ _ _ hc hu key.val (state.count+1) (row+1)
      (WordHashSharedHeap.node old) hf (own_bucket_mem width buckets hash records key hp) hcursor
      (hkey.symm.trans he)
    rw [←hv] at erased
    change WordHashSharedHeap.heap (unlink hash state key).data (row+1)=none at erased
    have hn : row+1≠0 := by omega
    simp only [WordHashSharedHeap.heap,hn,ite_false,Nat.add_sub_cancel,hread,Option.map_some] at erased
    cases erased
  · intro first second left right hl hr he
    obtain ⟨oldLeft,hleft,hkl⟩:=image first left hl
    obtain ⟨oldRight,hright,hkr⟩:=image second right hr
    exact hk.unique first second oldLeft oldRight hleft hright (hkl.symm.trans (he.trans hkr))

end DynamicLexBFS.WordHashEraseState

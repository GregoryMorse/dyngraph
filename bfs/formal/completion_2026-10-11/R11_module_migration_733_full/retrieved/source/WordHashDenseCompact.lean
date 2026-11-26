module
public import WordHashEraseState

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashDenseCompact
open WordHashLookupPacket WordHashGlobalBuild WordHashLinkedLookup WordHashEraseState

-- A constant number of source array writes into a reclaimed slot. The list
-- used by the proofs is a ghost witness; this operation does not traverse it.
def plant {width buckets : Nat} (hash : Word width → Fin buckets)
    (state : State width) (slot : Nat) (entry : Entry width) : State width :=
  let record : WordHashLookupPacketExec.Record width := ⟨entry.1,entry.2,head state (hash entry.1)⟩
  {state with heads:=state.heads.setIfInBounds (hash entry.1).val (word width (slot+1)),data:=state.data.setIfInBounds slot (some record)}

theorem plant_head (width buckets : Nat) (hash : Word width → Fin buckets)
    (state : State width) (slot : Nat) (entry : Entry width) (index : Fin buckets)
    (hs : state.heads.size=buckets) :
    head (plant hash state slot entry) index=
      if hash entry.1=index then word width (slot+1) else head state index := by
  have hi : (hash entry.1).val<state.heads.size := by rw [hs];exact (hash entry.1).isLt
  by_cases he : hash entry.1=index
  · subst index
    simp only [head,plant,Array.getElem?_setIfInBounds_self_of_lt hi,Option.getD_some,ite_true]
  · have hn : (hash entry.1).val≠index.val := by intro hv;exact he (Fin.ext hv)
    simp only [head,plant,Array.getElem?_setIfInBounds_ne hn,he,ite_false]

theorem plant_shape (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (Entry width)) (state : State width) (slot : Nat) (entry : Entry width)
    (hm : Shape hash capacity records state) (hi : slot<state.count)
    (hl : records.length<state.count) (hw : capacity+1<2^width)
    (hf : (state.data[slot]?).getD none=none) :
    Shape hash capacity (entry::records) (plant hash state slot entry) := by
  have hid : slot<state.data.size := by rw [hm.data_size];have hc:=hm.count_le;omega
  have ha : slot+1<2^width := by have hc:=hm.count_le;omega
  have hp : slot+1≠0 := by omega
  let stored : WordHashLookupPacketExec.Record width := ⟨entry.1,entry.2,head state (hash entry.1)⟩
  have he : WordHashSharedHeap.heap (plant hash state slot entry).data=
      WordHashLinkedBuild.write (WordHashSharedHeap.heap state.data) (slot+1) (WordHashSharedHeap.node stored) :=
    WordHashSharedHeap.write width state.data slot stored hid
  have hn : WordHashSharedHeap.heap state.data (slot+1)=none := by
    simp only [WordHashSharedHeap.heap,hp,ite_false,Nat.add_sub_cancel,hf,Option.map_none]
  refine ⟨?_,?_,?_,hm.count_le,?_,?_,?_⟩
  · simp only [plant,Array.size_setIfInBounds,hm.heads_size]
  · simp only [plant,Array.size_setIfInBounds,hm.data_size]
  · change (entry::records).length≤state.count;simp only [List.length_cons];omega
  · intro index
    rw [plant_head width buckets hash state slot entry index hm.heads_size]
    split
    · rw [word_value width _ ha];change slot+1≤state.count;omega
    · exact hm.heads_bound index
  · intro index hindex
    change state.count≤index at hindex
    have hne : slot≠index := by omega
    simp only [plant,Array.getElem?_setIfInBounds_ne hne,hm.unused index hindex]
  · intro index
    have ht:=WordHashLinkedBuild.chain_write_fresh _ _ _ (hm.chains index) (slot+1)
      (WordHashSharedHeap.node stored) hn
    rw [←he] at ht
    rw [plant_head width buckets hash state slot entry index hm.heads_size,
      bucket_cons width buckets hash entry records index]
    by_cases hb : hash entry.1=index
    · simp only [hb,ite_true,word_value width _ ha]
      have hh : WordHashSharedHeap.heap (plant hash state slot entry).data (slot+1)=some (WordHashSharedHeap.node stored) := by
        rw [he];simp only [WordHashLinkedBuild.write,ite_true]
      have htail : Chain (WordHashSharedHeap.heap (plant hash state slot entry).data)
          (WordHashSharedHeap.node stored).next (bucket hash records index) := by
        simpa only [stored,WordHashSharedHeap.node,hb] using ht
      exact Chain.cons (slot+1) (WordHashSharedHeap.node stored) _ hp hh htail
    · simp only [hb,ite_false];exact ht

theorem plant_keys (width buckets : Nat) (hash : Word width → Fin buckets)
    (state : State width) (slot : Nat) (entry : Entry width) (names : List Nat)
    (hm : WordHashArrayKeys.Model state names) (hi : slot<state.data.size)
    (hf : entry.1.val∉names) :
    WordHashArrayKeys.Model (plant hash state slot entry) (entry.1.val::names) := by
  let added : WordHashLookupPacketExec.Record width := ⟨entry.1,entry.2,head state (hash entry.1)⟩
  constructor
  · intro index record hs
    change ((state.data.setIfInBounds slot (some added))[index]?).getD none=some record at hs
    by_cases he : index=slot
    · subst index
      rw [Array.getElem?_setIfInBounds_self_of_lt hi,Option.getD_some] at hs
      have hv:=Option.some.inj hs;subst record;exact List.mem_cons_self
    · rw [Array.getElem?_setIfInBounds_ne (Ne.symm he)] at hs
      exact List.mem_cons_of_mem _ (hm.present index record hs)
  · intro first second left right hl hr he
    change ((state.data.setIfInBounds slot (some added))[first]?).getD none=some left at hl
    change ((state.data.setIfInBounds slot (some added))[second]?).getD none=some right at hr
    by_cases hfirst : first=slot
    · subst first
      by_cases hsecond : second=slot
      · exact hsecond.symm
      · rw [Array.getElem?_setIfInBounds_self_of_lt hi,Option.getD_some] at hl
        rw [Array.getElem?_setIfInBounds_ne (Ne.symm hsecond)] at hr
        have hv:=Option.some.inj hl;subst left
        exact False.elim (hf (he.symm ▸ hm.present second right hr))
    · rw [Array.getElem?_setIfInBounds_ne (Ne.symm hfirst)] at hl
      by_cases hsecond : second=slot
      · subst second
        rw [Array.getElem?_setIfInBounds_self_of_lt hi,Option.getD_some] at hr
        have hv:=Option.some.inj hr;subst right
        exact False.elim (hf (he ▸ hm.present first left hl))
      · rw [Array.getElem?_setIfInBounds_ne (Ne.symm hsecond)] at hr
        exact hm.unique first second left right hl hr he

-- Closing a temporary high-water Shape changes only count. Its tail-vacancy
-- premise is an obligation of the composed erase, not an assumed new Model.
def closeCount {width : Nat} (state : State width) (count : Nat) : State width :=
  {state with count:=count}

theorem seal_model (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (Entry width)) (state : State width)
    (hm : Shape hash capacity records state)
    (hu : ∀ index,records.length≤index → (state.data[index]?).getD none=none) :
    Model hash capacity records (closeCount state records.length) := by
  refine ⟨hm.heads_size,hm.data_size,rfl,Nat.le_trans hm.live_le hm.count_le,?_,hu,hm.chains⟩
  intro index
  exact head_bound width (closeCount state records.length) _ _ (hm.chains index) hu

theorem erase_nodup (width : Nat) (records : List (Entry width)) (key : Word width)
    (hn : (WordHashArrayKeys.keys records).Nodup) :
    (WordHashArrayKeys.keys (eraseRecords key records)).Nodup := by
  have hs : List.Sublist ((eraseRecords key records).map (fun entry => entry.1.val))
      (records.map (fun entry => entry.1.val)) := List.Sublist.map _ List.filter_sublist
  have old : (records.map (fun entry => entry.1.val)).Nodup := by
    simpa only [WordHashArrayKeys.keys,WordHashLogicalRecords.logical,List.map_map,Function.comp_def] using hn
  simpa only [WordHashArrayKeys.keys,WordHashLogicalRecords.logical,List.map_map,Function.comp_def] using List.Nodup.sublist hs old

theorem erase_absent (width : Nat) (records : List (Entry width)) (key : Word width) :
    key.val∉WordHashArrayKeys.keys (eraseRecords key records) := by
  intro he
  exact ((key_mem_erase width records key key.val).mp he).2 rfl

theorem erase_length (width : Nat) (records : List (Entry width)) (key : Word width)
    (hn : (WordHashArrayKeys.keys records).Nodup)
    (hk : key.val∈WordHashArrayKeys.keys records) :
    (eraseRecords key records).length+1=records.length := by
  have hn' : (records.map (fun entry => entry.1.val)).Nodup := by
    simpa only [WordHashArrayKeys.keys,WordHashLogicalRecords.logical,List.map_map,Function.comp_def] using hn
  have hk' : key.val∈records.map (fun entry => entry.1.val) := by
    simpa only [WordHashArrayKeys.keys,WordHashLogicalRecords.logical,List.map_map,Function.comp_def] using hk
  clear hn hk
  induction records with
  | nil => cases hk'
  | cons entry rest ih =>
    have hp:=List.nodup_cons.mp hn'
    by_cases he : entry.1.val=key.val
    · have hr : rest.filter (fun item => decide (item.1.val≠key.val))=rest := by
        apply List.filter_eq_self.mpr
        intro item hm
        have hne : item.1.val≠key.val := by
          intro hne
          apply hp.1
          change entry.1.val∈rest.map (fun item => item.1.val)
          rw [he]
          exact List.mem_map.mpr ⟨item,hm,hne⟩
        exact decide_eq_true hne
      simp only [eraseRecords,List.filter_cons,he,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false,List.length_cons]
      rw [hr]
    · have hm : key.val∈rest.map (fun item => item.1.val) := by
        rcases List.mem_cons.mp hk' with hm | hm
        · exact False.elim (he hm.symm)
        · exact hm
      have ht:=ih hp.2 hm
      have hb : decide (entry.1.val≠key.val)=true := decide_eq_true he
      simp only [eraseRecords,List.filter_cons,hb,ite_true,List.length_cons] at *
      omega

theorem unlink_cleared (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (Entry width)) (state : State width) (key : Word width)
    (hm : Shape hash capacity records state)
    (hk : WordHashArrayKeys.Model state (WordHashArrayKeys.keys records))
    (slot : Nat) (record : WordHashLookupPacketExec.Record width)
    (hs : (state.data[slot]?).getD none=some record) (he : record.key.val=key.val) :
    ((unlink hash state key).data[slot]?).getD none=none := by
  have hn : slot+1≠0 := by omega
  have old : WordHashSharedHeap.heap state.data (slot+1)=some (WordHashSharedHeap.node record) := by
    simp only [WordHashSharedHeap.heap,hn,ite_false,Nat.add_sub_cancel,hs,Option.map_some]
  have hmkey : key.val∈WordHashArrayKeys.keys records := he ▸ hk.present slot record hs
  have hl:=bucket_length width buckets hash records (hash key)
  have hf : (bucket hash records (hash key)).length≤state.count+1 := by have hc:=hm.live_le;omega
  have hclear:=clear_target _ _ _ (hm.chains (hash key))
    (WordHashArrayKeys.heap_unique width state _ hk) key.val (state.count+1) (slot+1)
    (WordHashSharedHeap.node record) hf (own_bucket_mem width buckets hash records key hmkey) old he
  rw [←WordHashPackedErase.typed_view width (state.count+1) state.data (head state (hash key)) key] at hclear
  exact heap_none_slot width (unlink hash state key).data slot hclear

theorem unlink_vacant (width buckets : Nat) (hash : Word width → Fin buckets)
    (state : State width) (key : Word width) (slot : Nat)
    (hf : (state.data[slot]?).getD none=none) :
    ((unlink hash state key).data[slot]?).getD none=none := by
  cases hs : ((unlink hash state key).data[slot]?).getD none with
  | none => rfl
  | some current =>
    obtain ⟨old,ho,_⟩:=typed_key_image width (state.count+1) state.data (head state (hash key)) key slot current hs
    rw [hf] at ho;cases ho

theorem unlink_survives (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (Entry width)) (state : State width) (key : Word width)
    (hm : Shape hash capacity records state) (hn : (WordHashArrayKeys.keys records).Nodup)
    (hk : WordHashArrayKeys.Model state (WordHashArrayKeys.keys records))
    (slot : Nat) (old : WordHashLookupPacketExec.Record width)
    (hs : (state.data[slot]?).getD none=some old) (he : old.key.val≠key.val) :
    ∃ current,((unlink hash state key).data[slot]?).getD none=some current ∧ current.key.val=old.key.val := by
  have hmkey:=hk.present slot old hs
  have newkey: old.key.val∈WordHashArrayKeys.keys (eraseRecords key records) :=
    (key_mem_erase width records key old.key.val).mpr ⟨hmkey,he⟩
  have shape:=unlink_shape width capacity buckets hash records state key hm hn
  obtain ⟨cursor,node,hread,hkey⟩:=WordHashDenseOccupancy.chain_member _ _ _ (shape.chains (hash old.key))
    old.key.val (own_bucket_mem width buckets hash (eraseRecords key records) old.key newkey)
  have hz : cursor≠0 := by
    intro hz;subst cursor;simp only [WordHashSharedHeap.heap,ite_true] at hread;cases hread
  simp only [WordHashSharedHeap.heap,hz,ite_false] at hread
  cases hc : ((unlink hash state key).data[cursor-1]?).getD none with
  | none => simp only [hc,Option.map_none] at hread;cases hread
  | some current =>
    simp only [hc,Option.map_some] at hread
    have hv:=Option.some.inj hread
    have hcurrent : current.key.val=old.key.val := (congrArg Node.key hv).trans hkey
    obtain ⟨previous,hprevious,hpreviouskey⟩:=typed_key_image width (state.count+1) state.data
      (head state (hash key)) key (cursor-1) current hc
    have hindex : cursor-1=slot := hk.unique _ _ previous old hprevious hs (hpreviouskey.symm.trans hcurrent)
    rw [hindex] at hc
    exact ⟨current,hc,hcurrent⟩

def relocatedRecords {width : Nat} (records : List (Entry width)) (key : Word width)
    (last : WordHashLookupPacketExec.Record width) : List (Entry width) :=
  (last.key,last.value)::eraseRecords last.key (eraseRecords key records)

def relocate {width buckets : Nat} (hash : Word width → Fin buckets)
    (state : State width) (key : Word width) (slot : Nat)
    (last : WordHashLookupPacketExec.Record width) : State width :=
  closeCount (plant hash (unlink hash (unlink hash state key) last.key) slot (last.key,last.value)) (state.count-1)

-- All premises concern the OLD state and its actual reads. No validity of
-- any intermediate/output state is supplied by the caller.
theorem relocate_model (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (Entry width)) (state : State width) (key : Word width) (slot : Nat)
    (victim last : WordHashLookupPacketExec.Record width)
    (hm : Model hash capacity records state) (hn : (WordHashArrayKeys.keys records).Nodup)
    (hk : WordHashArrayKeys.Model state (WordHashArrayKeys.keys records))
    (hv : (state.data[slot]?).getD none=some victim) (hkey : victim.key.val=key.val)
    (hlast : (state.data[state.count-1]?).getD none=some last)
    (hi : slot<state.count-1) (hw : capacity+1<2^width) :
    Model hash capacity (relocatedRecords records key last) (relocate hash state key slot last) ∧
    WordHashArrayKeys.Model (relocate hash state key slot last)
      (WordHashArrayKeys.keys (relocatedRecords records key last)) ∧
    (WordHashArrayKeys.keys (relocatedRecords records key last)).Nodup := by
  let first:=unlink hash state key
  let second:=unlink hash first last.key
  let rest:=eraseRecords last.key (eraseRecords key records)
  have old:=initial_shape width capacity buckets hash records state hm
  have different : last.key.val≠key.val := by
    intro he
    have heq:=hk.unique (state.count-1) slot last victim hlast hv (he.trans hkey.symm)
    omega
  have keymem : key.val∈WordHashArrayKeys.keys records := hkey ▸ hk.present slot victim hv
  have lastmem : last.key.val∈WordHashArrayKeys.keys (eraseRecords key records) :=
    (key_mem_erase width records key last.key.val).mpr ⟨hk.present _ last hlast,different⟩
  have shape1:=unlink_shape width capacity buckets hash records state key old hn
  have keys1:=unlink_keys width capacity buckets hash records state key old hk
  have nodup1:=erase_nodup width records key hn
  have shape2:=unlink_shape width capacity buckets hash (eraseRecords key records) first last.key shape1 nodup1
  have keys2:=unlink_keys width capacity buckets hash (eraseRecords key records) first last.key shape1 keys1
  have nodup2:=erase_nodup width (eraseRecords key records) last.key nodup1
  have len1:=erase_length width records key hn keymem
  have len2:=erase_length width (eraseRecords key records) last.key nodup1 lastmem
  have len : (relocatedRecords records key last).length=state.count-1 := by
    change rest.length+1=state.count-1
    have hc:=hm.count_eq;dsimp only [rest];omega
  have slotclear:=unlink_cleared width capacity buckets hash records state key old hk slot victim hv hkey
  have slotfree:=unlink_vacant width buckets hash first last.key slot slotclear
  obtain ⟨current,hcurrent,hcurrentkey⟩:=unlink_survives width capacity buckets hash records state key old hn hk (state.count-1) last hlast different
  have tailfree:=unlink_cleared width capacity buckets hash (eraseRecords key records) first last.key shape1 keys1
    (state.count-1) current hcurrent hcurrentkey
  have live : rest.length<second.count := by
    change rest.length<state.count
    dsimp only [rest];have hc:=hm.count_eq;omega
  have slotbound : slot<second.count := by change slot<state.count;omega
  have planted:=plant_shape width capacity buckets hash rest second slot (last.key,last.value) shape2 slotbound live hw slotfree
  have hdata : slot<second.data.size := by rw [shape2.data_size];have hc:=hm.count_le;omega
  have absent : last.key.val∉WordHashArrayKeys.keys rest := erase_absent width (eraseRecords key records) last.key
  have plantedkeys:=plant_keys width buckets hash second slot (last.key,last.value) _ keys2 hdata absent
  have upper : ∀ index,(relocatedRecords records key last).length≤index →
      ((plant hash second slot (last.key,last.value)).data[index]?).getD none=none := by
    intro index hindex
    rw [len] at hindex
    have hs : slot≠index := by omega
    simp only [plant,Array.getElem?_setIfInBounds_ne hs]
    by_cases he : index=state.count-1
    · subst index;exact tailfree
    · have hc : second.count≤index := by change state.count≤index;omega
      exact shape2.unused index hc
  have final:=seal_model width capacity buckets hash (relocatedRecords records key last)
    (plant hash second slot (last.key,last.value)) planted upper
  have hcount : closeCount (plant hash second slot (last.key,last.value))
      (relocatedRecords records key last).length=relocate hash state key slot last := by rw [len];rfl
  rw [hcount] at final
  refine ⟨final,⟨plantedkeys.present,plantedkeys.unique⟩,?_⟩
  change (last.key.val::WordHashArrayKeys.keys rest).Nodup
  exact List.nodup_cons.mpr ⟨absent,nodup2⟩

theorem chain_pair (heap : Heap) (address : Nat) (records : List WordHashBucketLookup.Entry)
    (hc : Chain heap address records) (pair : WordHashBucketLookup.Entry) (hp : pair∈records) :
    ∃ cursor node,heap cursor=some node ∧ node.key=pair.1 ∧ node.value=pair.2 := by
  induction hc with
  | nil => cases hp
  | cons address node rest hn hs ht ih =>
    rcases List.mem_cons.mp hp with hp | hp
    · subst pair;exact ⟨address,node,hs,rfl,rfl⟩
    · exact ih hp

theorem stored_pair (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (Entry width)) (state : State width)
    (hm : Model hash capacity records state)
    (hk : WordHashArrayKeys.Model state (WordHashArrayKeys.keys records))
    (slot : Nat) (stored : WordHashLookupPacketExec.Record width)
    (hs : (state.data[slot]?).getD none=some stored) : (stored.key,stored.value)∈records := by
  have hmem:=hk.present slot stored hs
  have mapped : stored.key.val∈records.map (fun entry => entry.1.val) := by
    simpa only [WordHashArrayKeys.keys,WordHashLogicalRecords.logical,List.map_map,Function.comp_def] using hmem
  obtain ⟨entry,he,hkey⟩:=List.mem_map.mp mapped
  have hb : (entry.1.val,entry.2.val)∈bucket hash records (hash entry.1) :=
    List.mem_map.mpr ⟨entry,List.mem_filter.mpr ⟨he,by simp⟩,rfl⟩
  obtain ⟨cursor,node,hread,hnodekey,hnodevalue⟩:=chain_pair _ _ _ (hm.chains (hash entry.1)) _ hb
  have hn : slot+1≠0 := by omega
  have old : WordHashSharedHeap.heap state.data (slot+1)=some (WordHashSharedHeap.node stored) := by
    simp only [WordHashSharedHeap.heap,hn,ite_false,Nat.add_sub_cancel,hs,Option.map_some]
  have hcursor : cursor=slot+1 := (WordHashArrayKeys.heap_unique width state _ hk)
    cursor (slot+1) node (WordHashSharedHeap.node stored) hread old (hnodekey.trans hkey)
  rw [hcursor,old] at hread
  have hv:=Option.some.inj hread
  have keyeq : stored.key=entry.1 := Fin.ext hkey.symm
  have valeq : stored.value=entry.2 := Fin.ext ((congrArg Node.value hv).trans hnodevalue)
  rw [keyeq,valeq];exact he

theorem lookup_erase (width : Nat) (records : List (Entry width)) (key : Word width) (query : Nat) :
    WordHashBucketLookup.lookup (WordHashLogicalRecords.logical (eraseRecords key records)) query=
      if query=key.val then none else WordHashBucketLookup.lookup (WordHashLogicalRecords.logical records) query := by
  induction records with
  | nil => simp [eraseRecords,WordHashLogicalRecords.logical,WordHashBucketLookup.lookup]
  | cons entry rest ih =>
    have hc : eraseRecords key (entry::rest)=
        if entry.1.val=key.val then eraseRecords key rest else entry::eraseRecords key rest := by
      by_cases he : entry.1.val=key.val <;> simp [eraseRecords,he]
    rw [hc]
    by_cases he : entry.1.val=key.val
    · rw [ite_eq_left he,ih]
      change (if query=key.val then none else WordHashBucketLookup.lookup (WordHashLogicalRecords.logical rest) query)=
        if query=key.val then none else (if entry.1.val=query then some entry.2.val else WordHashBucketLookup.lookup (WordHashLogicalRecords.logical rest) query)
      by_cases hq : query=key.val
      · simp only [hq,ite_true]
      · have hne : entry.1.val≠query := by rw [he];exact Ne.symm hq
        simp only [hq,hne,ite_false]
    · rw [ite_eq_right he]
      change (if entry.1.val=query then some entry.2.val else WordHashBucketLookup.lookup (WordHashLogicalRecords.logical (eraseRecords key rest)) query)=
        if query=key.val then none else (if entry.1.val=query then some entry.2.val else WordHashBucketLookup.lookup (WordHashLogicalRecords.logical rest) query)
      rw [ih]
      by_cases hq : query=key.val
      · simp only [hq,he,ite_true,ite_false]
      · simp only [hq,ite_false]

theorem relocate_map (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (Entry width)) (state : State width) (key : Word width) (slot : Nat)
    (victim last : WordHashLookupPacketExec.Record width)
    (hm : Model hash capacity records state) (hn : (WordHashArrayKeys.keys records).Nodup)
    (hk : WordHashArrayKeys.Model state (WordHashArrayKeys.keys records))
    (hv : (state.data[slot]?).getD none=some victim) (hkey : victim.key.val=key.val)
    (hlast : (state.data[state.count-1]?).getD none=some last) (hi : slot<state.count-1) :
    ∀ query,WordHashBucketLookup.lookup (WordHashLogicalRecords.logical (relocatedRecords records key last)) query=
      if query=key.val then none else WordHashBucketLookup.lookup (WordHashLogicalRecords.logical records) query := by
  have different : last.key.val≠key.val := by
    intro he
    have heq:=hk.unique (state.count-1) slot last victim hlast hv (he.trans hkey.symm);omega
  have hp:=stored_pair width capacity buckets hash records state hm hk _ last hlast
  have kept : (last.key,last.value)∈eraseRecords key records :=
    List.mem_filter.mpr ⟨hp,decide_eq_true different⟩
  have pairmem : (last.key.val,last.value.val)∈WordHashLogicalRecords.logical (eraseRecords key records) :=
    List.mem_map.mpr ⟨_,kept,rfl⟩
  have hnodup:=erase_nodup width records key hn
  have hlookup:= (WordHashLogicalRecords.lookup_member _ last.key.val last.value.val hnodup).mpr pairmem
  intro query
  change (if last.key.val=query then some last.value.val else
    WordHashBucketLookup.lookup (WordHashLogicalRecords.logical (eraseRecords last.key (eraseRecords key records))) query)=_
  by_cases he : last.key.val=query
  · rw [ite_eq_left he]
    rw [←lookup_erase width records key query]
    rw [←he];exact hlookup.symm
  · rw [ite_eq_right he,lookup_erase width (eraseRecords key records) last.key query,
      ite_eq_right (Ne.symm he),lookup_erase width records key query]

def dropLast {width buckets : Nat} (hash : Word width → Fin buckets)
    (state : State width) (key : Word width) : State width := closeCount (unlink hash state key) (state.count-1)

theorem drop_last_model (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (Entry width)) (state : State width) (key : Word width)
    (last : WordHashLookupPacketExec.Record width)
    (hm : Model hash capacity records state) (hn : (WordHashArrayKeys.keys records).Nodup)
    (hk : WordHashArrayKeys.Model state (WordHashArrayKeys.keys records))
    (hlast : (state.data[state.count-1]?).getD none=some last) (hkey : last.key.val=key.val) :
    Model hash capacity (eraseRecords key records) (dropLast hash state key) ∧
    WordHashArrayKeys.Model (dropLast hash state key) (WordHashArrayKeys.keys (eraseRecords key records)) ∧
    (WordHashArrayKeys.keys (eraseRecords key records)).Nodup := by
  have old:=initial_shape width capacity buckets hash records state hm
  have shape:=unlink_shape width capacity buckets hash records state key old hn
  have keys:=unlink_keys width capacity buckets hash records state key old hk
  have keymem : key.val∈WordHashArrayKeys.keys records := hkey ▸ hk.present _ last hlast
  have hl:=erase_length width records key hn keymem
  have len : (eraseRecords key records).length=state.count-1 := by have hc:=hm.count_eq;omega
  have tailfree:=unlink_cleared width capacity buckets hash records state key old hk _ last hlast hkey
  have upper : ∀ index,(eraseRecords key records).length≤index → ((unlink hash state key).data[index]?).getD none=none := by
    intro index hindex
    rw [len] at hindex
    by_cases he : index=state.count-1
    · subst index;exact tailfree
    · exact shape.unused index (by change state.count≤index;omega)
  have final:=seal_model width capacity buckets hash (eraseRecords key records) (unlink hash state key) shape upper
  rw [len] at final
  exact ⟨final,⟨keys.present,keys.unique⟩,erase_nodup width records key hn⟩

theorem erase_missing (width : Nat) (records : List (Entry width)) (key : Word width)
    (hm : key.val∉WordHashArrayKeys.keys records) : eraseRecords key records=records := by
  apply List.filter_eq_self.mpr
  intro entry he
  have hne : entry.1.val≠key.val := by
    intro hkey
    apply hm
    simp only [WordHashArrayKeys.keys,WordHashLogicalRecords.logical,List.map_map,Function.comp_def]
    exact List.mem_map.mpr ⟨entry,he,hkey⟩
  exact decide_eq_true hne

-- Input fidelity must be discharged by the actual packed lookup. This is
-- an OLD-state lookup specification, never an output validity assumption.
def ValidHit {width : Nat} (records : List (Entry width)) (state : State width)
    (key : Word width) (hit : Option Nat) : Prop :=
  match hit with
  | none => key.val∉WordHashArrayKeys.keys records
  | some slot => ∃ victim,(state.data[slot]?).getD none=some victim ∧ victim.key.val=key.val

def eraseAt {width buckets : Nat} (hash : Word width → Fin buckets)
    (state : State width) (key : Word width) (hit : Option Nat) : State width :=
  match hit with
  | none => state
  | some slot =>
    match (state.data[state.count-1]?).getD none with
    | none => state
    | some last => if slot=state.count-1 then dropLast hash state key else relocate hash state key slot last

theorem erase_at_correct (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (Entry width)) (state : State width) (key : Word width) (hit : Option Nat)
    (hm : Model hash capacity records state) (hn : (WordHashArrayKeys.keys records).Nodup)
    (hk : WordHashArrayKeys.Model state (WordHashArrayKeys.keys records))
    (hh : ValidHit records state key hit) (hw : capacity+1<2^width) :
    ∃ changed,Model hash capacity changed (eraseAt hash state key hit) ∧
      WordHashArrayKeys.Model (eraseAt hash state key hit) (WordHashArrayKeys.keys changed) ∧
      (WordHashArrayKeys.keys changed).Nodup ∧
      ∀ query,WordHashBucketLookup.lookup (WordHashLogicalRecords.logical changed) query=
        if query=key.val then none else WordHashBucketLookup.lookup (WordHashLogicalRecords.logical records) query := by
  cases hit with
  | none =>
    refine ⟨records,hm,hk,hn,?_⟩
    intro query
    have he:=lookup_erase width records key query
    rw [erase_missing width records key hh] at he
    exact he
  | some slot =>
    obtain ⟨victim,hvictim,hkey⟩:=hh
    have hslot : slot<state.count := by
      by_cases hi : slot<state.count
      · exact hi
      · have he:=hm.unused slot (by omega)
        rw [hvictim] at he;cases he
    obtain ⟨last,hlast⟩:=WordHashDenseOccupancy.last width capacity buckets hash records state hm hn (by omega)
    simp only [eraseAt,hlast]
    by_cases he : slot=state.count-1
    · rw [ite_eq_left he]
      have hlastkey : last.key.val=key.val := by
        rw [he,hlast] at hvictim
        have hv:=Option.some.inj hvictim
        exact (congrArg (fun record => record.key.val) hv).trans hkey
      have final:=drop_last_model width capacity buckets hash records state key last hm hn hk hlast hlastkey
      exact ⟨eraseRecords key records,final.1,final.2.1,final.2.2,lookup_erase width records key⟩
    · rw [ite_eq_right he]
      have hi : slot<state.count-1 := by omega
      have final:=relocate_model width capacity buckets hash records state key slot victim last hm hn hk hvictim hkey hlast hi hw
      exact ⟨relocatedRecords records key last,final.1,final.2.1,final.2.2,
        relocate_map width capacity buckets hash records state key slot victim last hm hn hk hvictim hkey hlast hi⟩

theorem erase_at_rep (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (Entry width)) (state : State width) (key : Word width) (hit : Option Nat)
    (hm : Model hash capacity records state) (hn : (WordHashArrayKeys.keys records).Nodup)
    (hk : WordHashArrayKeys.Model state (WordHashArrayKeys.keys records))
    (hh : ValidHit records state key hit) (hw : 18<2^width) (hp : 5*(capacity+1)+1<2^width) :
    ∃ changed,WordHashDenseBank.Rep hash capacity changed
        (WordHashGlobalTable.finish width (eraseAt hash state key hit)) ∧
      ∀ query,WordHashBucketLookup.lookup (WordHashLogicalRecords.logical changed) query=
        if query=key.val then none else WordHashBucketLookup.lookup (WordHashLogicalRecords.logical records) query := by
  obtain ⟨changed,hmodel,hkeys,hnames,hmap⟩:=erase_at_correct width capacity buckets hash records state key hit hm hn hk hh (by omega)
  exact ⟨changed,⟨hw,hp,hnames,eraseAt hash state key hit,rfl,hmodel,hkeys⟩,hmap⟩

end DynamicLexBFS.WordHashDenseCompact

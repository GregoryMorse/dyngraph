module
public import WordHashLazyOverwrite
public import WordHashEraseState

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashLazyUnlink
open WordHashLookupPacket
open WordHashLazyBank (State project load)

def store {width : Nat} (state : State width) (index : Word width)
    (record : Option (WordHashLookupPacketExec.Record width)) : State width :=
  {state with data := WordHashPackedWrite.write width state.data index (record)}

theorem store_load {width : Nat} (capacity : Nat) (state : State width)
    (index address : Word width) (record : Option (WordHashLookupPacketExec.Record width))
    (hd : state.data.size=4*capacity) (hc : state.count.val≤capacity)
    (hi : index.val<state.count.val) (hw : 4*capacity<2^width) (hone : 1<2^width) :
    load (store state index record) address =
      if address.val=index.val+1 then record else load state address := by
  have hp : index.val<capacity := by omega
  simp only [load,store]
  rw [WordHashLazyBank.packed_write_read capacity state.data index address (record) hd hp hw hone]
  by_cases he : address.val=index.val+1
  · have hn : ¬state.count.val<address.val := by omega
    simp only [he,ite_true]
    simpa only [he] using (ite_eq_right hn : (if state.count.val<address.val then none else record)=record)
  · simp only [he,ite_false]

theorem store_project {width : Nat} (capacity buckets : Nat) (state : State width)
    (index : Word width) (record : Option (WordHashLookupPacketExec.Record width))
    (hd : state.data.size=4*capacity) (hc : state.count.val≤capacity)
    (hi : index.val<state.count.val) (hw : 4*capacity<2^width) (hone : 1<2^width) :
    project buckets (store state index record) =
      {(project buckets state) with data := (project buckets state).data.setIfInBounds index.val (record)} := by
  have hp : index.val<capacity := by omega
  have hraw : (store state index record).data.size=state.data.size := by
    simp only [store,WordHashLazyBank.packed_write_raw capacity state.data index _ hp hw,WordHashPackedWrite.size]
  have hsize : (project buckets state).data.size=capacity := by
    simp only [project,Array.size_ofFn,hd,Nat.mul_div_cancel_left _ (by decide : 0<4)]
  have hdata : (project buckets (store state index record)).data =
      (project buckets state).data.setIfInBounds index.val (record) := by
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
      have hright : (((project buckets state).data.setIfInBounds index.val (record))[query]?).getD none =
          if query=index.val then record else load state (word width (query+1)) := by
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


theorem store_metadata {width : Nat} (state : State width) (index : Word width)
    (record : Option (WordHashLookupPacketExec.Record width)) :
    (store state index record).heads=state.heads ∧ (store state index record).count=state.count ∧
      (store state index record).data.size=state.data.size := by
  exact ⟨rfl,rfl,by simp only [store,WordHashPackedWrite.write,Array.size_setIfInBounds]⟩

def unlink {width : Nat} : Nat → State width → Word width → Word width → Word width × State width
  | 0,state,address,_ => (address,state)
  | fuel+1,state,address,key =>
    if address.val=0 then (address,state) else
      match load state address with
      | none => (address,state)
      | some node =>
        if node.key.val=key.val then (node.next,store state (word width (address.val-1)) none) else
          let tail:=unlink fuel state node.next key
          if tail.1.val=node.next.val then (address,tail.2)
          else (address,store tail.2 (word width (address.val-1)) (some {node with next:=tail.1}))

theorem unlink_metadata {width : Nat} (fuel : Nat) (state : State width) (address key : Word width) :
    (unlink fuel state address key).2.heads=state.heads ∧
      (unlink fuel state address key).2.count=state.count ∧
      (unlink fuel state address key).2.data.size=state.data.size := by
  induction fuel generalizing state address with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ fuel ih =>
    by_cases hz : address.val=0
    · simp [unlink,hz]
    · simp only [unlink,hz,ite_false]
      cases hr : load state address with
      | none => exact ⟨rfl,rfl,rfl⟩
      | some node =>
        by_cases hk : node.key.val=key.val
        · simp only [hk,ite_true];exact store_metadata state _ none
        · simp only [hk,ite_false]
          have ht:=ih state node.next
          by_cases he : (unlink fuel state node.next key).1.val=node.next.val
          · simp only [he,ite_true];exact ht
          · simp only [he,ite_false]
            have hs:=store_metadata (unlink fuel state node.next key).2 (word width (address.val-1))
              (some {node with next:=(unlink fuel state node.next key).1})
            exact ⟨hs.1.trans ht.1,hs.2.1.trans ht.2.1,hs.2.2.trans ht.2.2⟩

theorem loaded_index {width : Nat} (state : State width) (address : Word width)
    (node : WordHashLookupPacketExec.Record width) (hr : load state address=some node) :
    address.val-1<state.count.val := by
  by_cases hc : state.count.val<address.val
  · simp only [load,hc,ite_true] at hr;cases hr
  · have hread : WordHashPackedArray.read width state.data address=some node := by
      simpa only [load,hc,ite_false] using hr
    have hb:=WordHashHitCursor.cursor_valid width state.data address node hread
    omega

theorem unlink_refinement {width : Nat} (capacity buckets fuel : Nat) (state : State width)
    (address key : Word width) (hd : state.data.size=4*capacity) (hc : state.count.val≤capacity)
    (hw : 4*capacity<2^width) (hone : 1<2^width) :
    ((unlink fuel state address key).1,(project buckets (unlink fuel state address key).2).data) =
      WordHashPackedErase.typed fuel (project buckets state).data address key := by
  induction fuel generalizing state address with
  | zero => rfl
  | succ fuel ih =>
    by_cases hz : address.val=0
    · simp only [unlink,WordHashPackedErase.typed,hz,ite_true]
    · simp only [unlink,WordHashPackedErase.typed,hz,ite_false]
      have hload:=congrFun (WordHashLazyBank.load_refinement buckets state) address
      cases hr : load state address with
      | none =>
        have ht : WordHashLookupArray.read (project buckets state).data address=none := hload.symm.trans hr
        simp only [ht]
      | some node =>
        have ht : WordHashLookupArray.read (project buckets state).data address=some node := hload.symm.trans hr
        simp only [ht]
        have hindex:=loaded_index state address node hr
        have hword : (word width (address.val-1)).val=address.val-1 :=
          word_value width _ (by have h:=address.isLt;omega)
        by_cases hk : node.key.val=key.val
        · simp only [hk,ite_true]
          have hp:=congrArg WordHashGlobalBuild.State.data
            (store_project capacity buckets state (word width (address.val-1)) none hd hc
              (by rw [hword];exact hindex) hw hone)
          rw [hp,hword]
        · simp only [hk,ite_false]
          have htail:=ih state node.next hd hc
          rw [←htail]
          by_cases he : (unlink fuel state node.next key).1.val=node.next.val
          · simp only [he,ite_true]
          · simp only [he,ite_false]
            have hm:=unlink_metadata fuel state node.next key
            have hp:=congrArg WordHashGlobalBuild.State.data
              (store_project capacity buckets (unlink fuel state node.next key).2
                (word width (address.val-1)) (some {node with next:=(unlink fuel state node.next key).1})
                (hm.2.2.trans hd) (by rw [hm.2.1];exact hc)
                (by rw [hword,hm.2.1];exact hindex) hw hone)
            rw [hp,hword]

def eraseChain {width buckets : Nat} (hash : Word width → Fin buckets) (state : State width)
    (key : Word width) : State width :=
  let result:=unlink (state.count.val+1) state
    (WordHashLazyHeads.read state.heads (word width (hash key).val)) key
  WordHashLazyInsert.setHead result.2 (hash key) result.1

theorem chain_refinement {width : Nat} (capacity buckets : Nat) (hash : Word width → Fin buckets)
    (state : State width) (key : Word width) (hs : WordHashLazyHeads.Shape buckets state.heads)
    (hd : state.data.size=4*capacity) (hc : state.count.val≤capacity)
    (hw : 4*capacity<2^width) (hone : 1<2^width) :
    project buckets (eraseChain hash state key)=WordHashEraseState.unlink hash (project buckets state) key := by
  let address:=WordHashLazyHeads.read state.heads (word width (hash key).val)
  let result:=unlink (state.count.val+1) state address key
  have hm:=unlink_metadata (state.count.val+1) state address key
  have hr:=unlink_refinement capacity buckets (state.count.val+1) state address key hd hc hw hone
  have hfirst:=congrArg Prod.fst hr
  have hdata:=congrArg Prod.snd hr
  have hshape : WordHashLazyHeads.Shape buckets result.2.heads := by rw [hm.1];exact hs
  have hh:=WordHashLazyInsert.head_projection buckets result.2 hshape (hash key) result.1
  have hheads : (project buckets result.2).heads=(project buckets state).heads := by
    change (Array.ofFn fun index : Fin buckets => WordHashLazyHeads.read result.2.heads (word width index.val)) = _
    rw [hm.1];rfl
  rw [hheads] at hh
  have hleftheads : (project buckets (eraseChain hash state key)).heads =
      (WordHashEraseState.unlink hash (project buckets state) key).heads := by
    calc
      (project buckets (eraseChain hash state key)).heads =
          (project buckets state).heads.setIfInBounds (hash key).val result.1 := hh
      _ = (WordHashEraseState.unlink hash (project buckets state) key).heads := by
        simp only [WordHashEraseState.unlink,WordHashLazyBank.project_head]
        change (project buckets state).heads.setIfInBounds (hash key).val result.1 =
          (project buckets state).heads.setIfInBounds (hash key).val
            (WordHashPackedErase.typed (state.count.val+1) (project buckets state).data address key).1
        rw [hfirst]
  have hleftdata : (project buckets (eraseChain hash state key)).data =
      (WordHashEraseState.unlink hash (project buckets state) key).data := by
    simp only [WordHashEraseState.unlink,WordHashLazyBank.project_head]
    change (project buckets result.2).data =
      (WordHashPackedErase.typed (state.count.val+1) (project buckets state).data address key).2
    exact hdata
  have hleftcount : (project buckets (eraseChain hash state key)).count =
      (WordHashEraseState.unlink hash (project buckets state) key).count := by
    exact congrArg Fin.val hm.2.1
  change WordHashGlobalBuild.State.mk (project buckets (eraseChain hash state key)).heads
    (project buckets (eraseChain hash state key)).data (project buckets (eraseChain hash state key)).count = _
  rw [hleftheads,hleftdata,hleftcount]

theorem chain_layout {width buckets : Nat} (hash : Word width → Fin buckets) (state : State width)
    (key : Word width) :
    (eraseChain hash state key).count=state.count ∧ (eraseChain hash state key).data.size=state.data.size := by
  have h:=unlink_metadata (state.count.val+1) state
    (WordHashLazyHeads.read state.heads (word width (hash key).val)) key
  exact ⟨h.2.1,h.2.2⟩

theorem chain_head_shape {width : Nat} (buckets : Nat) (hash : Word width → Fin buckets)
    (state : State width) (key : Word width) (hs : WordHashLazyHeads.Shape buckets state.heads) :
    WordHashLazyHeads.Shape buckets (eraseChain hash state key).heads := by
  have hm:=unlink_metadata (state.count.val+1) state
    (WordHashLazyHeads.read state.heads (word width (hash key).val)) key
  apply WordHashLazyHeads.write_shape buckets _ (by rw [hm.1];exact hs)
  rw [word_value width _ (by have hb:=hs.word_bound;have hi:=(hash key).isLt;omega)]
  exact (hash key).isLt

theorem chain_shape {width : Nat} (capacity buckets : Nat) (hash : Word width → Fin buckets)
    (state : State width) (records : List (WordHashGlobalBuild.Entry width)) (key : Word width)
    (hs : WordHashLazyHeads.Shape buckets state.heads)
    (hm : WordHashEraseState.Shape hash capacity records (project buckets state))
    (hn : (WordHashArrayKeys.keys records).Nodup) (hd : state.data.size=4*capacity)
    (hw : 4*capacity<2^width) (hone : 1<2^width) :
    WordHashEraseState.Shape hash capacity (WordHashEraseState.eraseRecords key records)
      (project buckets (eraseChain hash state key)) := by
  rw [chain_refinement capacity buckets hash state key hs hd hm.count_le hw hone]
  exact WordHashEraseState.unlink_shape width capacity buckets hash records _ key hm hn

theorem chain_keys {width : Nat} (capacity buckets : Nat) (hash : Word width → Fin buckets)
    (state : State width) (records : List (WordHashGlobalBuild.Entry width)) (key : Word width)
    (hs : WordHashLazyHeads.Shape buckets state.heads)
    (hm : WordHashEraseState.Shape hash capacity records (project buckets state))
    (hk : WordHashArrayKeys.Model (project buckets state) (WordHashArrayKeys.keys records))
    (hd : state.data.size=4*capacity) (hw : 4*capacity<2^width) (hone : 1<2^width) :
    WordHashArrayKeys.Model (project buckets (eraseChain hash state key))
      (WordHashArrayKeys.keys (WordHashEraseState.eraseRecords key records)) := by
  rw [chain_refinement capacity buckets hash state key hs hd hm.count_le hw hone]
  exact WordHashEraseState.unlink_keys width capacity buckets hash records _ key hm hk

end DynamicLexBFS.WordHashLazyUnlink

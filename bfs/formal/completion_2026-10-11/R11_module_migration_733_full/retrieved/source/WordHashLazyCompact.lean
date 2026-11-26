module
public import WordHashLazyUnlink
public import WordHashDenseCompact

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashLazyCompact
open WordHashLookupPacket
open WordHashLazyBank (State project load)

def plant {width buckets : Nat} (hash : Word width → Fin buckets) (state : State width)
    (slot : Word width) (entry : WordHashGlobalBuild.Entry width) : State width :=
  let node : WordHashLookupPacketExec.Record width :=
    ⟨entry.1,entry.2,WordHashLazyHeads.read state.heads (word width (hash entry.1).val)⟩
  WordHashLazyInsert.setHead (WordHashLazyUnlink.store state slot (some node)) (hash entry.1)
    (word width (slot.val+1))

theorem plant_refinement {width : Nat} (capacity buckets : Nat) (hash : Word width → Fin buckets)
    (state : State width) (slot : Word width) (entry : WordHashGlobalBuild.Entry width)
    (hs : WordHashLazyHeads.Shape buckets state.heads) (hd : state.data.size=4*capacity)
    (hc : state.count.val≤capacity) (hi : slot.val<state.count.val)
    (hw : 4*capacity<2^width) (hone : 1<2^width) :
    project buckets (plant hash state slot entry)=WordHashDenseCompact.plant hash (project buckets state) slot.val entry := by
  let node : WordHashLookupPacketExec.Record width :=
    ⟨entry.1,entry.2,WordHashLazyHeads.read state.heads (word width (hash entry.1).val)⟩
  have hh:=WordHashLazyInsert.head_projection buckets (WordHashLazyUnlink.store state slot (some node)) hs
    (hash entry.1) (word width (slot.val+1))
  have hp:=WordHashLazyUnlink.store_project capacity buckets state slot (some node) hd hc hi hw hone
  have hheads : (project buckets (plant hash state slot entry)).heads =
      (project buckets state).heads.setIfInBounds (hash entry.1).val (word width (slot.val+1)) := hh
  have hdata : (project buckets (plant hash state slot entry)).data =
      (project buckets state).data.setIfInBounds slot.val
        (some ⟨entry.1,entry.2,WordHashGlobalBuild.head (project buckets state) (hash entry.1)⟩) := by
    rw [WordHashLazyBank.project_head]
    exact congrArg WordHashGlobalBuild.State.data hp
  change WordHashGlobalBuild.State.mk (project buckets (plant hash state slot entry)).heads
    (project buckets (plant hash state slot entry)).data (project buckets state).count = _
  rw [hheads,hdata] <;> rfl

theorem plant_layout {width buckets : Nat} (hash : Word width → Fin buckets) (state : State width)
    (slot : Word width) (entry : WordHashGlobalBuild.Entry width) :
    (plant hash state slot entry).count=state.count ∧ (plant hash state slot entry).data.size=state.data.size := by
  have h:=WordHashLazyUnlink.store_metadata state slot
    (some (WordHashLookupPacketExec.Record.mk entry.1 entry.2
      (WordHashLazyHeads.read state.heads (word width (hash entry.1).val))))
  exact ⟨h.2.1,h.2.2⟩

theorem plant_head_shape {width : Nat} (buckets : Nat) (hash : Word width → Fin buckets)
    (state : State width) (slot : Word width) (entry : WordHashGlobalBuild.Entry width)
    (hs : WordHashLazyHeads.Shape buckets state.heads) :
    WordHashLazyHeads.Shape buckets (plant hash state slot entry).heads := by
  apply WordHashLazyHeads.write_shape buckets state.heads hs
  rw [word_value width _ (by have hb:=hs.word_bound;have hi:=(hash entry.1).isLt;omega)]
  exact (hash entry.1).isLt

def closeCount {width : Nat} (state : State width) (count : Word width) : State width :=
  {state with count:=count}

theorem close_load {width : Nat} (buckets : Nat) (state : State width) (count address : Word width)
    (hc : count.val≤state.count.val)
    (hu : ∀ index,count.val≤index → ((project buckets state).data[index]?).getD none=none) :
    load (closeCount state count) address=load state address := by
  by_cases ha : count.val<address.val
  · have hz : address.val≠0 := by omega
    have hnone : load state address=none := by
      rw [WordHashLazyBank.load_refinement buckets state]
      simp only [WordHashLookupArray.read,hz,ite_false]
      exact hu (address.val-1) (by omega)
    simp only [load,closeCount,ha,ite_true]
    exact hnone.symm
  · have ho : ¬state.count.val<address.val := by omega
    simp only [load,closeCount,ha,ho,ite_false]

theorem close_refinement {width : Nat} (buckets : Nat) (state : State width) (count : Word width)
    (hc : count.val≤state.count.val)
    (hu : ∀ index,count.val≤index → ((project buckets state).data[index]?).getD none=none) :
    project buckets (closeCount state count)=WordHashDenseCompact.closeCount (project buckets state) count.val := by
  have hload : load (closeCount state count)=load state := by
    funext address;exact close_load buckets state count address hc hu
  have hdata : (project buckets (closeCount state count)).data=(project buckets state).data := by
    change (Array.ofFn fun index : Fin (state.data.size/4) => load (closeCount state count) (word width (index.val+1))) = _
    rw [hload];rfl
  change WordHashGlobalBuild.State.mk (project buckets state).heads
    (project buckets (closeCount state count)).data count.val = _
  rw [hdata] <;> rfl

theorem close_model {width : Nat} (capacity buckets : Nat) (hash : Word width → Fin buckets)
    (state : State width) (records : List (WordHashGlobalBuild.Entry width)) (count : Word width)
    (hm : WordHashEraseState.Shape hash capacity records (project buckets state))
    (hlen : count.val=records.length)
    (hu : ∀ index,records.length≤index → ((project buckets state).data[index]?).getD none=none) :
    WordHashGlobalBuild.Model hash capacity records (project buckets (closeCount state count)) := by
  rw [close_refinement buckets state count (by rw [hlen];exact hm.live_le) (by rw [hlen];exact hu),hlen]
  exact WordHashDenseCompact.seal_model width capacity buckets hash records _ hm hu

def dropLast {width buckets : Nat} (hash : Word width → Fin buckets) (state : State width)
    (key : Word width) : State width :=
  closeCount (WordHashLazyUnlink.eraseChain hash state key) (word width (state.count.val-1))

theorem tail_free {width : Nat} (capacity buckets : Nat) (hash : Word width → Fin buckets)
    (state : State width) (records : List (WordHashGlobalBuild.Entry width)) (key : Word width)
    (last : WordHashLookupPacketExec.Record width)
    (hs : WordHashLazyHeads.Shape buckets state.heads)
    (hm : WordHashGlobalBuild.Model hash capacity records (project buckets state))
    (hn : (WordHashArrayKeys.keys records).Nodup)
    (hk : WordHashArrayKeys.Model (project buckets state) (WordHashArrayKeys.keys records))
    (hlast : ((project buckets state).data[state.count.val-1]?).getD none=some last)
    (hkey : last.key.val=key.val) (hd : state.data.size=4*capacity)
    (hw : 4*capacity<2^width) (hone : 1<2^width) :
    ∀ index,state.count.val-1≤index →
      ((project buckets (WordHashLazyUnlink.eraseChain hash state key)).data[index]?).getD none=none := by
  rw [WordHashLazyUnlink.chain_refinement capacity buckets hash state key hs hd hm.count_le hw hone]
  have old:=WordHashEraseState.initial_shape width capacity buckets hash records _ hm
  have shape:=WordHashEraseState.unlink_shape width capacity buckets hash records _ key old hn
  have cleared:=WordHashDenseCompact.unlink_cleared width capacity buckets hash records _ key old hk
    (state.count.val-1) last hlast hkey
  intro index hi
  by_cases he : index=state.count.val-1
  · subst index;exact cleared
  · exact shape.unused index (by change state.count.val≤index;omega)

theorem drop_refinement {width : Nat} (capacity buckets : Nat) (hash : Word width → Fin buckets)
    (state : State width) (records : List (WordHashGlobalBuild.Entry width)) (key : Word width)
    (last : WordHashLookupPacketExec.Record width)
    (hs : WordHashLazyHeads.Shape buckets state.heads)
    (hm : WordHashGlobalBuild.Model hash capacity records (project buckets state))
    (hn : (WordHashArrayKeys.keys records).Nodup)
    (hk : WordHashArrayKeys.Model (project buckets state) (WordHashArrayKeys.keys records))
    (hlast : ((project buckets state).data[state.count.val-1]?).getD none=some last)
    (hkey : last.key.val=key.val) (hd : state.data.size=4*capacity)
    (hw : 4*capacity<2^width) (hone : 1<2^width) :
    project buckets (dropLast hash state key)=WordHashDenseCompact.dropLast hash (project buckets state) key := by
  have hv : (word width (state.count.val-1)).val=state.count.val-1 :=
    word_value width _ (by have h:=state.count.isLt;omega)
  have hl:=WordHashLazyUnlink.chain_layout hash state key
  have hu:=tail_free capacity buckets hash state records key last hs hm hn hk hlast hkey hd hw hone
  unfold dropLast
  rw [close_refinement buckets _ _ (by rw [hv,hl.1];omega) (by rw [hv];exact hu),hv,
    WordHashLazyUnlink.chain_refinement capacity buckets hash state key hs hd hm.count_le hw hone]
  rfl

theorem drop_correct {width : Nat} (capacity buckets : Nat) (hash : Word width → Fin buckets)
    (state : State width) (records : List (WordHashGlobalBuild.Entry width)) (key : Word width)
    (last : WordHashLookupPacketExec.Record width)
    (hs : WordHashLazyHeads.Shape buckets state.heads)
    (hm : WordHashGlobalBuild.Model hash capacity records (project buckets state))
    (hn : (WordHashArrayKeys.keys records).Nodup)
    (hk : WordHashArrayKeys.Model (project buckets state) (WordHashArrayKeys.keys records))
    (hlast : ((project buckets state).data[state.count.val-1]?).getD none=some last)
    (hkey : last.key.val=key.val) (hd : state.data.size=4*capacity)
    (hw : 4*capacity<2^width) (hone : 1<2^width) :
    WordHashGlobalBuild.Model hash capacity (WordHashEraseState.eraseRecords key records)
        (project buckets (dropLast hash state key)) ∧
      WordHashArrayKeys.Model (project buckets (dropLast hash state key))
        (WordHashArrayKeys.keys (WordHashEraseState.eraseRecords key records)) ∧
      (WordHashArrayKeys.keys (WordHashEraseState.eraseRecords key records)).Nodup := by
  rw [drop_refinement capacity buckets hash state records key last hs hm hn hk hlast hkey hd hw hone]
  exact WordHashDenseCompact.drop_last_model width capacity buckets hash records _ key last hm hn hk hlast hkey

theorem drop_head_shape {width : Nat} (buckets : Nat) (hash : Word width → Fin buckets)
    (state : State width) (key : Word width) (hs : WordHashLazyHeads.Shape buckets state.heads) :
    WordHashLazyHeads.Shape buckets (dropLast hash state key).heads :=
  WordHashLazyUnlink.chain_head_shape buckets hash state key hs

theorem drop_queries {width : Nat} (capacity buckets : Nat) (hash : Word width → Fin buckets)
    (state : State width) (records : List (WordHashGlobalBuild.Entry width)) (key query : Word width)
    (last : WordHashLookupPacketExec.Record width)
    (hs : WordHashLazyHeads.Shape buckets state.heads)
    (hm : WordHashGlobalBuild.Model hash capacity records (project buckets state))
    (hn : (WordHashArrayKeys.keys records).Nodup)
    (hk : WordHashArrayKeys.Model (project buckets state) (WordHashArrayKeys.keys records))
    (hlast : ((project buckets state).data[state.count.val-1]?).getD none=some last)
    (hkey : last.key.val=key.val) (hd : state.data.size=4*capacity)
    (hw : 18<2^width) (hp : 5*(capacity+1)+1<2^width) :
    (decode (WordHashLazyBank.lookup (dropLast hash state key) hash query)).answer=
        (if query.val=key.val then none else WordHashBucketLookup.lookup (WordHashLogicalRecords.logical records) query.val) ∧
      (decode (WordHashLazyBank.lookup (dropLast hash state key) hash query)).pc=.done := by
  have hnew:=drop_correct capacity buckets hash state records key last hs hm hn hk hlast hkey hd (by omega) (by omega)
  have hdata : (dropLast hash state key).data.size=4*capacity :=
    (WordHashLazyUnlink.chain_layout hash state key).2.trans hd
  have hq:=WordHashLazyBank.query_correct capacity buckets _ hash _ hnew.1 hdata query hw hp
  rw [WordHashDenseCompact.lookup_erase] at hq
  exact hq

end DynamicLexBFS.WordHashLazyCompact

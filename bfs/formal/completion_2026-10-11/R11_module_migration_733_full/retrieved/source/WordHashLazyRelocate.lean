module
public import WordHashLazyCompact

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashLazyRelocate
open WordHashLookupPacket
open WordHashLazyBank (State project)

def staged {width buckets : Nat} (hash : Word width → Fin buckets) (state : State width)
    (key slot : Word width) (last : WordHashLookupPacketExec.Record width) : State width :=
  WordHashLazyCompact.plant hash
    (WordHashLazyUnlink.eraseChain hash (WordHashLazyUnlink.eraseChain hash state key) last.key)
    slot (last.key,last.value)

def relocate {width buckets : Nat} (hash : Word width → Fin buckets) (state : State width)
    (key slot : Word width) (last : WordHashLookupPacketExec.Record width) : State width :=
  WordHashLazyCompact.closeCount (staged hash state key slot last) (word width (state.count.val-1))

theorem prefix_structure {width : Nat} (buckets : Nat) (hash : Word width → Fin buckets)
    (state : State width) (key slot : Word width) (last : WordHashLookupPacketExec.Record width)
    (hs : WordHashLazyHeads.Shape buckets state.heads) :
    (staged hash state key slot last).count=state.count ∧
      (staged hash state key slot last).data.size=state.data.size ∧
      WordHashLazyHeads.Shape buckets (staged hash state key slot last).heads := by
  have first:=WordHashLazyUnlink.chain_layout hash state key
  have second:=WordHashLazyUnlink.chain_layout hash (WordHashLazyUnlink.eraseChain hash state key) last.key
  have planted:=WordHashLazyCompact.plant_layout hash
    (WordHashLazyUnlink.eraseChain hash (WordHashLazyUnlink.eraseChain hash state key) last.key) slot (last.key,last.value)
  refine ⟨planted.1.trans (second.1.trans first.1),planted.2.trans (second.2.trans first.2),?_⟩
  exact WordHashLazyCompact.plant_head_shape buckets hash _ slot _
    (WordHashLazyUnlink.chain_head_shape buckets hash _ last.key
      (WordHashLazyUnlink.chain_head_shape buckets hash state key hs))

theorem prefix_refinement {width : Nat} (capacity buckets : Nat) (hash : Word width → Fin buckets)
    (state : State width) (key slot : Word width) (last : WordHashLookupPacketExec.Record width)
    (hs : WordHashLazyHeads.Shape buckets state.heads) (hd : state.data.size=4*capacity)
    (hc : state.count.val≤capacity) (hi : slot.val<state.count.val)
    (hw : 4*capacity<2^width) (hone : 1<2^width) :
    project buckets (staged hash state key slot last)=
      WordHashDenseCompact.plant hash
        (WordHashEraseState.unlink hash (WordHashEraseState.unlink hash (project buckets state) key) last.key)
        slot.val (last.key,last.value) := by
  let first:=WordHashLazyUnlink.eraseChain hash state key
  let second:=WordHashLazyUnlink.eraseChain hash first last.key
  have hfirst:=WordHashLazyUnlink.chain_layout hash state key
  have hsecond:=WordHashLazyUnlink.chain_layout hash first last.key
  have hsfirst:=WordHashLazyUnlink.chain_head_shape buckets hash state key hs
  have hssecond:=WordHashLazyUnlink.chain_head_shape buckets hash first last.key hsfirst
  have hdsecond : second.data.size=4*capacity := hsecond.2.trans (hfirst.2.trans hd)
  have hcsecond : second.count.val=state.count.val := congrArg Fin.val (hsecond.1.trans hfirst.1)
  unfold staged
  rw [WordHashLazyCompact.plant_refinement capacity buckets hash second slot _ hssecond hdsecond
    (by rw [hcsecond];exact hc) (by rw [hcsecond];exact hi) hw hone]
  rw [WordHashLazyUnlink.chain_refinement capacity buckets hash first last.key hsfirst
    (hfirst.2.trans hd) (by rw [hfirst.1];exact hc) hw hone,
    WordHashLazyUnlink.chain_refinement capacity buckets hash state key hs hd hc hw hone]

theorem refinement {width : Nat} (capacity buckets : Nat) (hash : Word width → Fin buckets)
    (state : State width) (records : List (WordHashGlobalBuild.Entry width)) (key slot : Word width)
    (victim last : WordHashLookupPacketExec.Record width)
    (hs : WordHashLazyHeads.Shape buckets state.heads)
    (hm : WordHashGlobalBuild.Model hash capacity records (project buckets state))
    (hn : (WordHashArrayKeys.keys records).Nodup)
    (hk : WordHashArrayKeys.Model (project buckets state) (WordHashArrayKeys.keys records))
    (hvictim : ((project buckets state).data[slot.val]?).getD none=some victim)
    (hkey : victim.key.val=key.val)
    (hlast : ((project buckets state).data[state.count.val-1]?).getD none=some last)
    (hi : slot.val<state.count.val-1) (hd : state.data.size=4*capacity)
    (hw : 4*capacity<2^width) (hone : 1<2^width) :
    project buckets (relocate hash state key slot last)=
      WordHashDenseCompact.relocate hash (project buckets state) key slot.val last := by
  have hprefix:=prefix_refinement capacity buckets hash state key slot last hs hd hm.count_le (by omega) hw hone
  have hstructure:=prefix_structure buckets hash state key slot last hs
  have old:=WordHashDenseCompact.relocate_model width capacity buckets hash records (project buckets state)
    key slot.val victim last hm hn hk hvictim hkey hlast hi (by omega)
  have hu : ∀ index,state.count.val-1≤index →
      ((project buckets (staged hash state key slot last)).data[index]?).getD none=none := by
    rw [hprefix]
    intro index hindex
    exact old.1.unused index hindex
  have hword : (word width (state.count.val-1)).val=state.count.val-1 :=
    word_value width _ (by have h:=state.count.isLt;omega)
  unfold relocate
  rw [WordHashLazyCompact.close_refinement buckets _ _
    (by rw [hword,hstructure.1];omega) (by rw [hword];exact hu),hword,hprefix]
  rfl

theorem correct {width : Nat} (capacity buckets : Nat) (hash : Word width → Fin buckets)
    (state : State width) (records : List (WordHashGlobalBuild.Entry width)) (key slot : Word width)
    (victim last : WordHashLookupPacketExec.Record width)
    (hs : WordHashLazyHeads.Shape buckets state.heads)
    (hm : WordHashGlobalBuild.Model hash capacity records (project buckets state))
    (hn : (WordHashArrayKeys.keys records).Nodup)
    (hk : WordHashArrayKeys.Model (project buckets state) (WordHashArrayKeys.keys records))
    (hvictim : ((project buckets state).data[slot.val]?).getD none=some victim)
    (hkey : victim.key.val=key.val)
    (hlast : ((project buckets state).data[state.count.val-1]?).getD none=some last)
    (hi : slot.val<state.count.val-1) (hd : state.data.size=4*capacity)
    (hw : 4*capacity<2^width) (hone : 1<2^width) :
    WordHashGlobalBuild.Model hash capacity (WordHashDenseCompact.relocatedRecords records key last)
        (project buckets (relocate hash state key slot last)) ∧
      WordHashArrayKeys.Model (project buckets (relocate hash state key slot last))
        (WordHashArrayKeys.keys (WordHashDenseCompact.relocatedRecords records key last)) ∧
      (WordHashArrayKeys.keys (WordHashDenseCompact.relocatedRecords records key last)).Nodup := by
  rw [refinement capacity buckets hash state records key slot victim last hs hm hn hk hvictim hkey hlast hi hd hw hone]
  exact WordHashDenseCompact.relocate_model width capacity buckets hash records _ key slot.val victim last hm hn hk
    hvictim hkey hlast hi (by omega)

theorem close_metadata {width : Nat} (state : State width) (count : Word width) :
    (WordHashLazyCompact.closeCount state count).count=count ∧
      (WordHashLazyCompact.closeCount state count).data=state.data ∧
      (WordHashLazyCompact.closeCount state count).heads=state.heads := ⟨rfl,rfl,rfl⟩

theorem layout {width : Nat} (buckets : Nat) (hash : Word width → Fin buckets)
    (state : State width) (key slot : Word width) (last : WordHashLookupPacketExec.Record width)
    (hs : WordHashLazyHeads.Shape buckets state.heads) :
    (relocate hash state key slot last).count.val=state.count.val-1 ∧
      (relocate hash state key slot last).data.size=state.data.size ∧
      WordHashLazyHeads.Shape buckets (relocate hash state key slot last).heads := by
  have hp:=prefix_structure buckets hash state key slot last hs
  have hm:=close_metadata (staged hash state key slot last) (word width (state.count.val-1))
  unfold relocate
  rw [hm.1,hm.2.1,hm.2.2]
  exact ⟨word_value width _ (by have h:=state.count.isLt;omega),hp.2.1,hp.2.2⟩

theorem queries {width : Nat} (capacity buckets : Nat) (hash : Word width → Fin buckets)
    (state : State width) (records : List (WordHashGlobalBuild.Entry width)) (key slot query : Word width)
    (victim last : WordHashLookupPacketExec.Record width)
    (hs : WordHashLazyHeads.Shape buckets state.heads)
    (hm : WordHashGlobalBuild.Model hash capacity records (project buckets state))
    (hn : (WordHashArrayKeys.keys records).Nodup)
    (hk : WordHashArrayKeys.Model (project buckets state) (WordHashArrayKeys.keys records))
    (hvictim : ((project buckets state).data[slot.val]?).getD none=some victim)
    (hkey : victim.key.val=key.val)
    (hlast : ((project buckets state).data[state.count.val-1]?).getD none=some last)
    (hi : slot.val<state.count.val-1) (hd : state.data.size=4*capacity)
    (hw : 18<2^width) (hp : 5*(capacity+1)+1<2^width) :
    (decode (WordHashLazyBank.lookup (relocate hash state key slot last) hash query)).answer=
        (if query.val=key.val then none else WordHashBucketLookup.lookup (WordHashLogicalRecords.logical records) query.val) ∧
      (decode (WordHashLazyBank.lookup (relocate hash state key slot last) hash query)).pc=.done := by
  have hnew:=correct capacity buckets hash state records key slot victim last hs hm hn hk hvictim hkey hlast hi hd (by omega) (by omega)
  have hdata:=((layout buckets hash state key slot last hs).2.1).trans hd
  have hq:=WordHashLazyBank.query_correct capacity buckets _ hash _ hnew.1 hdata query hw hp
  rw [WordHashDenseCompact.relocate_map width capacity buckets hash records (project buckets state) key slot.val victim last
    hm hn hk hvictim hkey hlast hi] at hq
  exact hq

end DynamicLexBFS.WordHashLazyRelocate

module
public import WordHashWordUnlinkBound

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordHoleChain
open WordHashLookupPacket WordHashWordProgram WordHashWordFields WordHashWordUnlinkBound

theorem chain_run {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (hash : Word width → Fin cap) (hhash : state.packet.query=word width (hash state.packet.value).val)
    (hf : start+7*cap<2^width) (hw : 7<2^width) (hb : live.val+1<2^width) :
    let out:=executeChain (environment width start cap initialized live) state
    let count:=WordHashWordUnlink.visits start cap live (live.val+1) state.memory
      (WordHashHeapHeads.readHead state.memory start cap initialized (word width (hash state.packet.value).val)) state.packet.value
    WordHashWordInsert.result out.machine=
      WordHashHeapUnlink.eraseChain start cap ⟨state.memory,initialized,live⟩ hash state.packet.value ∧
    out.work≤256+512*count ∧ out.frames=1+count := by
  have h1:=word_value width 1 (by omega)
  have hv:=word_value width (live.val+1) hb
  let first:=started start cap initialized state
  let tail:=WordHashWordUnlink.execute (environment width start cap initialized live) (word width (live.val+1)) first
  have hu:=WordHashWordUnlink.execution start cap initialized live (word width (live.val+1)) first hf hw
  dsimp only at hu
  rw [hv] at hu
  have hq : first.packet.query=state.packet.value :=rfl
  have hmem : first.memory=state.memory :=rfl
  have haddr : first.packet.cursor=WordHashHeapHeads.readHead state.memory start cap initialized state.packet.query :=rfl
  rw [hq,hmem,haddr,hhash] at hu
  dsimp only [first] at hu
  have hwrite:=WordHashWordHeadWrite.write_refinement start cap initialized live
    (headInputs (environment width start cap initialized live) state.packet.query tail.machine) hf (by omega)
  have hframe:=WordHashWordInsert.fuel_frame (environment width start cap initialized live) WordHashWordHeadWrite.writeHeadCode
    (headInputs (environment width start cap initialized live) state.packet.query tail.machine)
    (by simp only [WordHashWordHeadWrite.writeHeadCode,WordHashWordHeads.markedCode,WordHashWordHeadWrite.freshCode,
      WordHashWordHeadWrite.block,storeCode,readCode,WordHashWordInsert.keepsFuel,and_self])
  have hsetupWork : (run (environment width start cap initialized live) setupCode state).2≤80 :=
    Nat.le_trans (work_bound _ setupCode state) (by decide)
  have hheadWork:=WordHashWordHeadWrite.write_work (environment width start cap initialized live)
    (headInputs (environment width start cap initialized live) state.packet.query tail.machine)
  have hm:=congrArg Prod.fst hwrite
  have ht:=congrArg Prod.snd hwrite
  dsimp only [tail,first] at hm ht hframe hheadWork
  have hcounts:=reference_counts start cap (live.val+1) ⟨state.memory,initialized,live⟩
    (WordHashHeapHeads.readHead state.memory start cap initialized (word width (hash state.packet.value).val)) state.packet.value
  dsimp only [executeChain]
  rw [setup_refinement start cap initialized live state hf hw]
  have hbudget : ∀ machine : Machine width,
      evaluate (environment width start cap initialized live) machine (.add (.metadata .live) (.literal 1))=
      (word width (live.val+1),3) :=by
    intro machine
    simp only [evaluate,contextGet,environment,h1]
  rw [hbudget]
  dsimp only
  refine ⟨?_,?_,?_⟩
  · dsimp only [WordHashWordInsert.result]
    rw [hm,ht,hframe]
    have hlive : (environment width start cap initialized live).live=live :=rfl
    simp only [headInputs,hlive]
    rw [hu.1,hu.2.1]
    simp only [WordHashHeapUnlink.eraseChain,WordHashHeapUnlink.setHead,hcounts.1,hcounts.2,hhash]
  · have hwork:=hu.2.2.1
    omega
  · have hframes:=hu.2.2.2
    omega

theorem shape_chain {width : Nat} (start cap : Nat) (initialized live : Word width)
    (memory : Word width → Word width) (hash : Word width → Fin cap) (records : List (WordHashGlobalBuild.Entry width))
    (hr : WordHashEraseState.Shape hash cap records
      (WordHashLazyBank.project cap (WordHashHeapBank.project memory start cap initialized live))) (query : Word width) :
    WordHashLinkedLookup.Chain (WordHashLookupPacketExec.heapView (WordHashHeapBank.load memory start cap live))
      (WordHashHeapHeads.readHead memory start cap initialized (word width (hash query).val)).val
      (WordHashGlobalBuild.bucket hash records (hash query)) := by
  let bank:=WordHashHeapBank.project memory start cap initialized live
  let model:=WordHashLazyBank.project cap bank
  have hl : WordHashHeapBank.load memory start cap live=WordHashLookupArray.read model.data :=by
    have he : WordHashHeapBank.load memory start cap live=WordHashLazyBank.load bank :=by
      funext address
      exact WordHashHeapBank.load_refinement memory start cap initialized live address
    exact he.trans (WordHashLazyBank.load_refinement cap bank)
  have hh : WordHashGlobalBuild.head model (hash query)=
      (WordHashHeapHeads.readHead memory start cap initialized (word width (hash query).val)).val :=by
    rw [WordHashLazyBank.project_head,WordHashHeapHeads.read_refinement]
    rfl
  apply WordHashLookupArray.chain_transport width (WordHashSharedHeap.heap model.data) _ _ _
    (WordHashSharedHeap.heap_fits width model.data) (WordHashHeapHeads.readHead memory start cap initialized _).isLt
  · intro address ha
    rw [hl]
    exact WordHashSharedHeap.heap_word width model.data address ha
  · rw [←hh]
    exact hr.chains (hash query)

theorem shape_bound {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (hash : Word width → Fin cap) (records : List (WordHashGlobalBuild.Entry width))
    (hr : WordHashEraseState.Shape hash cap records
      (WordHashLazyBank.project cap (WordHashHeapBank.project state.memory start cap initialized live)))
    (hhash : state.packet.query=word width (hash state.packet.value).val)
    (hf : start+7*cap<2^width) (hw : 7<2^width) (hb : live.val+1<2^width) :
    let out:=executeChain (environment width start cap initialized live) state
    out.work≤256+512*(12*WordHashBucketLookup.examined (WordHashGlobalBuild.bucket hash records (hash state.packet.value)) state.packet.value.val+8) ∧
    out.frames≤1+(12*WordHashBucketLookup.examined (WordHashGlobalBuild.bucket hash records (hash state.packet.value)) state.packet.value.val+8) := by
  have he:=chain_run start cap initialized live state hash hhash hf hw hb
  have hc:=shape_chain start cap initialized live state.memory hash records hr state.packet.value
  have hlength:=WordHashGlobalBuild.bucket_length width cap hash records (hash state.packet.value)
  have hl : records.length≤live.val :=hr.live_le
  have ht:=WordHashLinkedLookup.length_bound _ _ _ state.packet.value.val (live.val+1) hc (by omega)
  have hv:=trace_bridge start cap live state.memory (live.val+1)
    (WordHashHeapHeads.readHead state.memory start cap initialized (word width (hash state.packet.value).val)) state.packet.value
  dsimp only at he ⊢
  exact ⟨by have h:=he.2.1;omega,by have h:=he.2.2;omega⟩

theorem post_shape {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (hash : Word width → Fin cap) (records : List (WordHashGlobalBuild.Entry width))
    (hs : WordHashLazyHeads.Shape cap (WordHashHeapBank.project state.memory start cap initialized live).heads)
    (hr : WordHashEraseState.Shape hash cap records
      (WordHashLazyBank.project cap (WordHashHeapBank.project state.memory start cap initialized live)))
    (hn : (WordHashArrayKeys.keys records).Nodup)
    (hhash : state.packet.query=word width (hash state.packet.value).val)
    (hf : start+7*cap<2^width) (hw : 7<2^width) (hb : live.val+1<2^width) :
    let bank:=WordHashWordInsert.result (executeChain (environment width start cap initialized live) state).machine
    WordHashEraseState.Shape hash cap (WordHashEraseState.eraseRecords state.packet.value records)
      (WordHashLazyBank.project cap (WordHashHeapPut.view start cap bank)) ∧
    WordHashLazyHeads.Shape cap (WordHashHeapPut.view start cap bank).heads ∧
    (WordHashHeapPut.view start cap bank).data.size=4*cap ∧ bank.liveCount=live ∧
    (WordHashArrayKeys.keys (WordHashEraseState.eraseRecords state.packet.value records)).Nodup := by
  have he:=(chain_run start cap initialized live state hash hhash hf hw hb).1
  have hv:=WordHashHeapUnlink.chain_refinement start cap ⟨state.memory,initialized,live⟩ hash state.packet.value (by omega)
  have hd : (WordHashHeapBank.project state.memory start cap initialized live).data.size=4*cap :=by
    simp only [WordHashHeapBank.project,WordHashHeapFields.window,WordHashArenaSupply.slice,Array.size_ofFn,WordHashHeapFields.span]
  have hc : (WordHashHeapUnlink.eraseChain start cap ⟨state.memory,initialized,live⟩ hash state.packet.value).liveCount=live :=by
    exact (reference_counts start cap (live.val+1) ⟨state.memory,initialized,live⟩
      (WordHashHeapHeads.readHead state.memory start cap initialized (word width (hash state.packet.value).val)) state.packet.value).2
  dsimp only
  rw [he]
  refine ⟨?_,?_,?_,hc,WordHashDenseCompact.erase_nodup width records state.packet.value hn⟩
  · rw [hv]
    exact WordHashLazyUnlink.chain_shape cap cap hash _ records state.packet.value hs hr hn hd (by omega) (by omega)
  · rw [hv]
    exact WordHashLazyUnlink.chain_head_shape cap hash _ state.packet.value hs
  · rw [hv]
    exact (WordHashLazyUnlink.chain_layout hash _ state.packet.value).2.trans hd

end DynamicLexBFS.WordHashWordHoleChain

module
public import WordHashWordPlant

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordErase
open WordHashLookupPacket WordHashWordProgram WordHashWordFields

structure Outcome (width : Nat) where
  bank : WordHashHeapPut.State width
  work : Nat
  frames : Nat
  visits : Nat

def entry {width : Nat} (bank : WordHashHeapPut.State width) (bucket fuel value next : Word width) : Machine width :=
  ⟨⟨word width 0,fuel,word width 0,bucket,bank.headCount,word width 0,value,next,word width 0,word width 0⟩,bank.memory⟩

-- Metadata copies (8), ten register copies/writes (20), call/return (2), returned counters (4).
def unlink {width : Nat} (start cap : Nat) (hash : Word width → Fin cap) (bank : WordHashHeapPut.State width)
    (key : Word width) : Outcome width :=
  let out:=WordHashWordUnlinkBound.executeChain (environment width start cap bank.headCount bank.liveCount)
    (entry bank (word width (hash key).val) bank.liveCount key (word width 0))
  ⟨WordHashWordInsert.result out.machine,out.work+34,1+out.frames,out.frames-1⟩

def plant {width : Nat} (start cap : Nat) (hash : Word width → Fin cap) (bank : WordHashHeapPut.State width)
    (slot key value : Word width) : Outcome width :=
  let out:=run (environment width start cap bank.headCount bank.liveCount) WordHashWordPlant.code
    (entry bank (word width (hash key).val) key value slot)
  ⟨WordHashWordInsert.result out.1,out.2+34,2,0⟩

def close {width : Nat} (start cap : Nat) (bank : WordHashHeapPut.State width) : Outcome width :=
  let out:=run (environment width start cap bank.headCount bank.liveCount) WordHashWordPlant.closeCode
    (entry bank (word width 0) bank.liveCount (word width 0) (word width 0))
  ⟨WordHashWordInsert.result out.1,out.2+34,2,0⟩

theorem unlink_refinement {width : Nat} (start cap : Nat) (hash : Word width → Fin cap)
    (bank : WordHashHeapPut.State width) (key : Word width)
    (hf : start+7*cap<2^width) (hw : 7<2^width) (hb : bank.liveCount.val+1<2^width) :
    (unlink start cap hash bank key).bank=WordHashHeapUnlink.eraseChain start cap bank hash key ∧
    (unlink start cap hash bank key).work≤290+512*(unlink start cap hash bank key).visits ∧
    (unlink start cap hash bank key).frames=2+(unlink start cap hash bank key).visits ∧
    (unlink start cap hash bank key).bank.liveCount=bank.liveCount := by
  have he:=WordHashWordHoleChain.chain_run start cap bank.headCount bank.liveCount
    (entry bank (word width (hash key).val) bank.liveCount key (word width 0)) hash rfl hf hw hb
  dsimp only [entry] at he
  dsimp only [unlink,entry]
  refine ⟨he.1,?_,?_,?_⟩
  · have h:=he.2.1
    have hframes:=he.2.2
    omega
  · have hframes:=he.2.2
    omega
  · rw [he.1]
    exact (WordHashWordUnlinkBound.reference_counts start cap (bank.liveCount.val+1) bank
      (WordHashHeapHeads.readHead bank.memory start cap bank.headCount (word width (hash key).val)) key).2

theorem plant_refinement {width : Nat} (start cap : Nat) (hash : Word width → Fin cap)
    (bank : WordHashHeapPut.State width) (slot key value : Word width)
    (hf : start+7*cap<2^width) (hw : 7<2^width) :
    (plant start cap hash bank slot key value).bank=WordHashHeapErase.plant start cap bank hash slot key value ∧
    (plant start cap hash bank slot key value).work≤482 ∧
    (plant start cap hash bank slot key value).bank.liveCount=bank.liveCount := by
  have he:=WordHashWordPlant.plant_refinement start cap bank.headCount bank.liveCount
    (entry bank (word width (hash key).val) key value slot) hash rfl hf hw
  have hb:=WordHashWordPlant.plant_work (environment width start cap bank.headCount bank.liveCount)
    (entry bank (word width (hash key).val) key value slot)
  dsimp only [entry] at he hb
  dsimp only [plant,entry]
  refine ⟨he,by omega,?_⟩
  rw [he]
  rfl

theorem close_refinement {width : Nat} (start cap : Nat) (bank : WordHashHeapPut.State width) (hw : 7<2^width) :
    (close start cap bank).bank=WordHashHeapErase.closeCount bank (word width (bank.liveCount.val-1)) ∧
    (close start cap bank).work=39 := by
  have he:=WordHashWordPlant.close_refinement start cap bank.headCount bank.liveCount
    (entry bank (word width 0) bank.liveCount (word width 0) (word width 0)) hw
  dsimp only [close]
  rw [he.1,he.2]
  exact ⟨rfl,rfl⟩

def missing : Test := .equal (.register .answerTag) (.literal 0)
def loadMissing : Test := .equal (.register .nodeTag) (.literal 0)

def execute {width : Nat} (start cap : Nat) (initialized live : Word width) (hash : Word width → Fin cap)
    (state : Machine width) : Outcome width :=
  let bank : WordHashHeapPut.State width:=⟨state.memory,initialized,live⟩
  let searched:=WordHashWordQueryProgram.execute (environment width start cap initialized live) state
  let checked:=test (environment width start cap initialized live) searched.machine missing
  let common:=searched.work+2+checked.2+1
  if checked.1 then ⟨bank,common+4,1+searched.frames,0⟩ else
    let tailInput : Machine width:={searched.machine with packet:={searched.machine.packet with cursor:=live}}
    let loaded:=run (environment width start cap initialized live) WordHashWordRecordLoad.loadCode tailInput
    let checkedTail:=test (environment width start cap initialized live) loaded.1 loadMissing
    let tailBase:=common+2+2+loaded.2+checkedTail.2+1
    if checkedTail.1 then ⟨bank,tailBase+4,1+searched.frames,0⟩ else
      let slot:=evaluate (environment width start cap initialized live) searched.machine (.subtract (.register .cursor) (.literal 1))
      let lastSlot:=evaluate (environment width start cap initialized live) loaded.1 (.subtract (.metadata .live) (.literal 1))
      let foundBase:=tailBase+slot.2+lastSlot.2+4+8
      let first:=unlink start cap hash bank state.packet.value
      if slot.1.val=lastSlot.1.val then
        let closed:=close start cap first.bank
        ⟨closed.bank,foundBase+first.work+2+closed.work+2+4,1+max searched.frames first.frames,first.visits⟩
      else
        let second:=unlink start cap hash first.bank loaded.1.packet.key
        let planted:=plant start cap hash second.bank slot.1 loaded.1.packet.key loaded.1.packet.value
        let closed:=close start cap planted.bank
        ⟨closed.bank,foundBase+first.work+2+second.work+2+planted.work+2+closed.work+2+4,
          1+max searched.frames (max first.frames second.frames),first.visits+second.visits⟩

theorem refinement {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (hash : Word width → Fin cap) (records : List (WordHashGlobalBuild.Entry width))
    (hr : WordHashLazyAPI.Rep hash cap records (WordHashHeapBank.project state.memory start cap initialized live))
    (hhash : state.packet.query=word width (hash state.packet.value).val) (hf : start+7*cap<2^width) :
    let out:=execute start cap initialized live hash state
    out.bank=WordHashHeapErase.erase start cap ⟨state.memory,initialized,live⟩ hash state.packet.value ∧
    out.work≤2000+145*(5*WordHashBucketLookup.examined (WordHashGlobalBuild.bucket hash records (hash state.packet.value)) state.packet.value.val+3)+512*out.visits ∧
    out.frames≤10+(5*WordHashBucketLookup.examined (WordHashGlobalBuild.bucket hash records (hash state.packet.value)) state.packet.value.val+3)+out.visits := by
  have hw:=hr.width_bound
  have hp:=hr.capacity_bound
  have hc : live.val≤cap :=hr.model.count_le
  have hb : live.val+1<2^width :=by omega
  have h0:=word_value width 0 (Nat.two_pow_pos width)
  have h1:=word_value width 1 (by omega)
  have hpred:=word_value width (live.val-1) (by have h:=live.isLt;omega)
  have hquery:=WordHashWordQueryProgram.represented_query start cap initialized live state hash records hr hhash hf
  dsimp only at hquery ⊢
  let input : Machine width:=
    {(WordHashWordQueryProgram.execute (environment width start cap initialized live) state).machine with
      packet:={(WordHashWordQueryProgram.execute (environment width start cap initialized live) state).machine.packet with cursor:=live}}
  have himem : input.memory=state.memory :=hquery.2.2.2.1
  have hicursor : input.packet.cursor=live :=rfl
  have hload:=WordHashWordRecordLoad.load_refinement start cap initialized live input hf (by omega)
  dsimp only [WordHashWordRecordLoad.expected] at hload
  rw [himem,hicursor] at hload
  have hloadWork:=WordHashWordRecordLoad.load_work (environment width start cap initialized live) input
  dsimp only [input] at hload hloadWork
  have ht : test (environment width start cap initialized live)
      (WordHashWordQueryProgram.execute (environment width start cap initialized live) state).machine missing=
      (decide ((WordHashHeapBank.lookup state.memory start cap initialized live hash state.packet.value).answerTag.val=0),3) :=by
    simp only [missing,test,evaluate,WordHashScalarLanguage.get,h0,hquery.1]
  have hslot : evaluate (environment width start cap initialized live)
      (WordHashWordQueryProgram.execute (environment width start cap initialized live) state).machine
      (.subtract (.register .cursor) (.literal 1))=
      (word width ((WordHashHeapBank.lookup state.memory start cap initialized live hash state.packet.value).cursor.val-1),4) :=by
    simp only [evaluate,WordHashScalarLanguage.get,h1,hquery.1]
  have hlast : ∀ machine : Machine width,evaluate (environment width start cap initialized live) machine
      (.subtract (.metadata .live) (.literal 1))=(word width (live.val-1),4) :=by
    intro machine
    simp only [evaluate,contextGet,environment,h1]
  have hslotVal:=word_value width ((WordHashHeapBank.lookup state.memory start cap initialized live hash state.packet.value).cursor.val-1)
    (by have h:=(WordHashHeapBank.lookup state.memory start cap initialized live hash state.packet.value).cursor.isLt;omega)
  have hfirst:=unlink_refinement start cap hash ⟨state.memory,initialized,live⟩ state.packet.value hf (by omega) hb
  dsimp only [execute]
  rw [ht]
  by_cases hz : (WordHashHeapBank.lookup state.memory start cap initialized live hash state.packet.value).answerTag.val=0
  · simp only [hz,decide_true,ite_true,WordHashHeapErase.erase,WordHashHeapErase.hit]
    refine ⟨True.intro,?_,?_⟩
    · have hq:=hquery.2.2.2.2.1;omega
    · have hq:=hquery.2.2.2.2.2;omega
  · simp only [hz,decide_false,Bool.false_eq_true,ite_false]
    cases hl : WordHashHeapBank.load state.memory start cap live live with
    | none =>
      rw [hl] at hload
      dsimp only at hload
      have hmissing : test (environment width start cap initialized live)
          (run (environment width start cap initialized live) WordHashWordRecordLoad.loadCode input).1 loadMissing=(true,3) :=by
        dsimp only [input]
        simp only [hload,loadMissing,test,evaluate,WordHashScalarLanguage.get,h0,decide_true]
      dsimp only [input] at hmissing
      simp only [hmissing,ite_true,WordHashHeapErase.erase,WordHashHeapErase.hit,hz,ite_false,WordHashHeapUnlink.load,hl]
      refine ⟨True.intro,?_,?_⟩
      · have hq:=hquery.2.2.2.2.1;omega
      · have hq:=hquery.2.2.2.2.2;omega
    | some node =>
      rw [hl] at hload
      dsimp only at hload
      have hmissing : test (environment width start cap initialized live)
          (run (environment width start cap initialized live) WordHashWordRecordLoad.loadCode input).1 loadMissing=(false,3) :=by
        dsimp only [input]
        simp only [hload,loadMissing,test,evaluate,WordHashScalarLanguage.get,h0,h1,Nat.one_ne_zero,decide_false]
      dsimp only [input] at hmissing
      simp only [hmissing,Bool.false_eq_true,ite_false]
      by_cases hs : (WordHashHeapBank.lookup state.memory start cap initialized live hash state.packet.value).cursor.val-1=live.val-1
      · have he : (evaluate (environment width start cap initialized live)
            (WordHashWordQueryProgram.execute (environment width start cap initialized live) state).machine
            (.subtract (.register .cursor) (.literal 1))).1.val=
            (evaluate (environment width start cap initialized live)
              (run (environment width start cap initialized live) WordHashWordRecordLoad.loadCode input).1
              (.subtract (.metadata .live) (.literal 1))).1.val :=by
          simp only [hslot,hlast,hpred,hs]
        dsimp only [input] at he
        simp only [ite_eq_left he]
        rw [hslot,hlast]
        dsimp only
        have hclose:=close_refinement start cap (unlink start cap hash ⟨state.memory,initialized,live⟩ state.packet.value).bank (by omega)
        refine ⟨?_,?_,?_⟩
        · rw [hclose.1,hfirst.2.2.2,hfirst.1]
          simp only [WordHashHeapErase.erase,WordHashHeapErase.hit,hz,ite_false,WordHashHeapUnlink.load,hl,hs,ite_true,WordHashHeapErase.dropLast]
        · have hq:=hquery.2.2.2.2.1
          have hu:=hfirst.2.1
          rw [hclose.2]
          omega
        · have hq:=hquery.2.2.2.2.2
          have hu:=hfirst.2.2.1
          omega
      · have he : ¬(evaluate (environment width start cap initialized live)
            (WordHashWordQueryProgram.execute (environment width start cap initialized live) state).machine
            (.subtract (.register .cursor) (.literal 1))).1.val=
            (evaluate (environment width start cap initialized live)
              (run (environment width start cap initialized live) WordHashWordRecordLoad.loadCode input).1
              (.subtract (.metadata .live) (.literal 1))).1.val :=by
          simpa only [hslot,hlast,hslotVal,hpred] using hs
        dsimp only [input] at he
        simp only [ite_eq_right he]
        rw [hslot,hlast,hload]
        dsimp only
        let first:=unlink start cap hash ⟨state.memory,initialized,live⟩ state.packet.value
        let second:=unlink start cap hash first.bank node.key
        let planted:=plant start cap hash second.bank
          (word width ((WordHashHeapBank.lookup state.memory start cap initialized live hash state.packet.value).cursor.val-1)) node.key node.value
        have hsecond:=unlink_refinement start cap hash first.bank node.key hf (by omega) (by rw [hfirst.2.2.2];exact hb)
        have hplant:=plant_refinement start cap hash second.bank
          (word width ((WordHashHeapBank.lookup state.memory start cap initialized live hash state.packet.value).cursor.val-1)) node.key node.value hf (by omega)
        have hclose:=close_refinement start cap planted.bank (by omega)
        have hcount : planted.bank.liveCount=live :=hplant.2.2.trans (hsecond.2.2.2.trans hfirst.2.2.2)
        dsimp only [first,second,planted] at hsecond hplant hclose hcount
        refine ⟨?_,?_,?_⟩
        · rw [hclose.1,hcount,hplant.1,hsecond.1,hfirst.1]
          simp only [WordHashHeapErase.erase,WordHashHeapErase.hit,hz,ite_false,WordHashHeapUnlink.load,hl,hs,
            WordHashHeapErase.relocate,WordHashHeapErase.staged]
        · have hq:=hquery.2.2.2.2.1
          have hu:=hfirst.2.1
          have hv:=hsecond.2.1
          have hp:=hplant.2.1
          rw [hclose.2]
          omega
        · have hq:=hquery.2.2.2.2.2
          have hu:=hfirst.2.2.1
          have hv:=hsecond.2.2.1
          omega

theorem correct {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (hash : Word width → Fin cap) (records : List (WordHashGlobalBuild.Entry width))
    (hr : WordHashLazyAPI.Rep hash cap records (WordHashHeapBank.project state.memory start cap initialized live))
    (hhash : state.packet.query=word width (hash state.packet.value).val) (hf : start+7*cap<2^width) :
    let out:=execute start cap initialized live hash state
    ∃ changed,WordHashLazyAPI.Rep hash cap changed (WordHashHeapPut.view start cap out.bank) ∧
      (∀ query,(decode (WordHashHeapBank.lookup out.bank.memory start cap out.bank.headCount out.bank.liveCount hash query)).answer=
        CertificateCellMap.put (WordHashBoundedMap.view records) state.packet.value.val none query.val) ∧
      out.bank.liveCount.val=(if WordHashBoundedMap.view records state.packet.value.val=none then live.val else live.val-1) := by
  have he:=refinement start cap initialized live state hash records hr hhash hf
  dsimp only
  rw [he.1]
  obtain ⟨changed,hrep,hqueries⟩:=WordHashHeapErase.erase_correct start cap ⟨state.memory,initialized,live⟩ hash records hr state.packet.value (by omega)
  exact ⟨changed,hrep,hqueries,WordHashHeapErase.erase_count start cap ⟨state.memory,initialized,live⟩ hash records hr state.packet.value (by omega)⟩

theorem unlink_shape {width : Nat} (start cap : Nat) (hash : Word width → Fin cap)
    (bank : WordHashHeapPut.State width) (records : List (WordHashGlobalBuild.Entry width)) (key : Word width)
    (hs : WordHashLazyHeads.Shape cap (WordHashHeapPut.view start cap bank).heads)
    (hm : WordHashEraseState.Shape hash cap records (WordHashLazyBank.project cap (WordHashHeapPut.view start cap bank)))
    (hn : (WordHashArrayKeys.keys records).Nodup) (hf : start+7*cap<2^width) (hw : 7<2^width) :
    let next:=(unlink start cap hash bank key).bank
    WordHashEraseState.Shape hash cap (WordHashEraseState.eraseRecords key records)
      (WordHashLazyBank.project cap (WordHashHeapPut.view start cap next)) ∧
    WordHashLazyHeads.Shape cap (WordHashHeapPut.view start cap next).heads ∧
    (WordHashHeapPut.view start cap next).data.size=4*cap ∧ next.liveCount=bank.liveCount ∧
    (WordHashArrayKeys.keys (WordHashEraseState.eraseRecords key records)).Nodup := by
  have hc : bank.liveCount.val≤cap :=hm.count_le
  have he:=WordHashWordHoleChain.post_shape start cap bank.headCount bank.liveCount
    (entry bank (word width (hash key).val) bank.liveCount key (word width 0)) hash records hs hm hn rfl hf hw (by omega)
  dsimp only [entry] at he
  dsimp only [unlink,entry]
  exact he

theorem unlink_shape_work {width : Nat} (start cap : Nat) (hash : Word width → Fin cap)
    (bank : WordHashHeapPut.State width) (records : List (WordHashGlobalBuild.Entry width)) (key : Word width)
    (hm : WordHashEraseState.Shape hash cap records (WordHashLazyBank.project cap (WordHashHeapPut.view start cap bank)))
    (hf : start+7*cap<2^width) (hw : 7<2^width) :
    let out:=unlink start cap hash bank key
    out.work≤290+512*(12*WordHashBucketLookup.examined (WordHashGlobalBuild.bucket hash records (hash key)) key.val+8) ∧
    out.visits≤12*WordHashBucketLookup.examined (WordHashGlobalBuild.bucket hash records (hash key)) key.val+8 ∧
    out.frames≤2+(12*WordHashBucketLookup.examined (WordHashGlobalBuild.bucket hash records (hash key)) key.val+8) := by
  have hc : bank.liveCount.val≤cap :=hm.count_le
  have he:=WordHashWordHoleChain.shape_bound start cap bank.headCount bank.liveCount
    (entry bank (word width (hash key).val) bank.liveCount key (word width 0)) hash records hm rfl hf hw (by omega)
  dsimp only [entry] at he
  dsimp only [unlink,entry]
  refine ⟨?_,?_,?_⟩ <;> first | (have h:=he.1;omega) | (have h:=he.2;omega)

theorem two_unlink_work {width : Nat} (start cap : Nat) (hash : Word width → Fin cap)
    (bank : WordHashHeapPut.State width) (records : List (WordHashGlobalBuild.Entry width)) (key lastKey : Word width)
    (hr : WordHashLazyAPI.Rep hash cap records (WordHashHeapPut.view start cap bank))
    (hf : start+7*cap<2^width) :
    let first:=unlink start cap hash bank key
    let second:=unlink start cap hash first.bank lastKey
    let charge:=(12*WordHashBucketLookup.examined (WordHashGlobalBuild.bucket hash records (hash key)) key.val+8)+
      (12*WordHashBucketLookup.examined (WordHashGlobalBuild.bucket hash (WordHashEraseState.eraseRecords key records) (hash lastKey)) lastKey.val+8)
    first.work+second.work≤580+512*charge ∧ first.visits+second.visits≤charge := by
  have hw:=hr.width_bound
  have hm:=WordHashEraseState.initial_shape width cap cap hash records _ hr.model
  have hp:=unlink_shape start cap hash bank records key hr.heads hm hr.nodup hf (by omega)
  dsimp only at hp
  have hfirst:=unlink_shape_work start cap hash bank records key hm hf (by omega)
  have hsecond:=unlink_shape_work start cap hash (unlink start cap hash bank key).bank
    (WordHashEraseState.eraseRecords key records) lastKey hp.1 hf (by omega)
  dsimp only at hfirst hsecond ⊢
  exact ⟨by have h:=hfirst.1;have h':=hsecond.1;omega,
    by have h:=hfirst.2.1;have h':=hsecond.2.1;omega⟩

end DynamicLexBFS.WordHashWordErase

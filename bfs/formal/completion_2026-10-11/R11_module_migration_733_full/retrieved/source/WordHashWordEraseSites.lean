module
public import WordHashArenaSlotController

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordEraseSites
open WordHashLookupPacket WordHashWordProgram WordHashWordFields
open WordHashSlotPayload

inductive Kind where
  | lookup | unlink | plant | put
  deriving DecidableEq

structure Site (width : Nat) where
  kind : Kind
  key : Word width
  deriving DecidableEq

structure Event (width : Nat) where
  site : Site width
  work : Nat

-- Observe the existing word calls and branch/register values. No state is returned.
def events {width : Nat} (start cap : Nat) (initialized live : Word width)
    (hash : Word width → Fin cap) (state : Machine width) : List (Event width) :=
  let context:=environment width start cap initialized live
  let bank : WordHashHeapPut.State width:=⟨state.memory,initialized,live⟩
  let searched:=WordHashWordQueryProgram.execute context state
  let firstEvent : Event width:=⟨⟨.lookup,state.packet.value⟩,searched.work⟩
  if (test context searched.machine WordHashWordErase.missing).1 then [firstEvent] else
    let tailInput : Machine width:={searched.machine with packet:={searched.machine.packet with cursor:=live}}
    let loaded:=run context WordHashWordRecordLoad.loadCode tailInput
    if (test context loaded.1 WordHashWordErase.loadMissing).1 then [firstEvent] else
      let slot:=evaluate context searched.machine (.subtract (.register .cursor) (.literal 1))
      let lastSlot:=evaluate context loaded.1 (.subtract (.metadata .live) (.literal 1))
      let first:=WordHashWordErase.unlink start cap hash bank state.packet.value
      let firstUnlink : Event width:=⟨⟨.unlink,state.packet.value⟩,first.work⟩
      if slot.1.val=lastSlot.1.val then [firstEvent,firstUnlink] else
        let second:=WordHashWordErase.unlink start cap hash first.bank loaded.1.packet.key
        let planted:=WordHashWordErase.plant start cap hash second.bank slot.1 loaded.1.packet.key loaded.1.packet.value
        [firstEvent,firstUnlink,⟨⟨.unlink,loaded.1.packet.key⟩,second.work⟩,
          ⟨⟨.plant,loaded.1.packet.key⟩,planted.work⟩]

def charge {width : Nat} (trace : List (Event width)) : Nat := (trace.map Event.work).sum

theorem events_length {width : Nat} (start cap : Nat) (initialized live : Word width)
    (hash : Word width → Fin cap) (state : Machine width) :
    (events start cap initialized live hash state).length≤4 := by
  unfold events
  dsimp only
  split
  · change 1≤4;decide
  · split
    · change 1≤4;decide
    · split
      · change 2≤4;decide
      · change 4≤4;decide

theorem work_covered {width : Nat} (start cap : Nat) (initialized live : Word width)
    (hash : Word width → Fin cap) (state : Machine width) (hw : 7<2^width) :
    (WordHashWordErase.execute start cap initialized live hash state).work≤
      256+charge (events start cap initialized live hash state) := by
  have hload:=WordHashWordRecordLoad.load_work (environment width start cap initialized live)
    ({(WordHashWordQueryProgram.execute (environment width start cap initialized live) state).machine with
      packet:={(WordHashWordQueryProgram.execute (environment width start cap initialized live) state).machine.packet with cursor:=live}})
  dsimp only at hload
  have hclose : ∀ bank : WordHashHeapPut.State width,(WordHashWordErase.close start cap bank).work=39 :=
    fun bank=>(WordHashWordErase.close_refinement start cap bank hw).2
  have htest : ∀ context : Context width,∀ machine : Machine width,
      (test context machine WordHashWordErase.missing).2=3 ∧
      (test context machine WordHashWordErase.loadMissing).2=3 :=by intros;exact ⟨rfl,rfl⟩
  have heval : ∀ context : Context width,∀ machine : Machine width,
      (evaluate context machine (.subtract (.register .cursor) (.literal 1))).2=4 ∧
      (evaluate context machine (.subtract (.metadata .live) (.literal 1))).2=4 :=by intros;exact ⟨rfl,rfl⟩
  unfold WordHashWordErase.execute events
  dsimp only
  by_cases hz : (test (environment width start cap initialized live)
      (WordHashWordQueryProgram.execute (environment width start cap initialized live) state).machine
      WordHashWordErase.missing).1=true
  · simp only [hz,ite_true,charge,List.map,List.sum_cons,List.sum_nil,htest]
    omega
  · simp only [hz,Bool.false_eq_true,ite_false]
    by_cases ht : (test (environment width start cap initialized live)
        (run (environment width start cap initialized live) WordHashWordRecordLoad.loadCode
          {(WordHashWordQueryProgram.execute (environment width start cap initialized live) state).machine with
            packet:={(WordHashWordQueryProgram.execute (environment width start cap initialized live) state).machine.packet with cursor:=live}}).1
        WordHashWordErase.loadMissing).1=true
    · simp only [ht,ite_true,charge,List.map,List.sum_cons,List.sum_nil,htest]
      omega
    · simp only [ht,Bool.false_eq_true,ite_false]
      split <;> simp_all only [charge,List.map,List.sum_cons,List.sum_nil] <;> omega

def selected {width : Nat} (key : Word width) (count : Nat) (hit : Option Nat)
    (tail : Option (WordHashGlobalBuild.Entry width)) : List (Site width) :=
  ⟨.lookup,key⟩ :: match hit,tail with
  | some slot,some last =>
    if slot=count-1 then [⟨.unlink,key⟩]
    else [⟨.unlink,key⟩,⟨.unlink,last.1⟩,⟨.plant,last.1⟩]
  | _,_ => []

def planned {width : Nat} (start cap : Nat) (bank : WordHashHeapPut.State width)
    (hash : Word width → Fin cap) (key : Word width) : List (Site width) :=
  selected key bank.liveCount.val (WordHashHeapErase.hit start cap bank hash key)
    ((WordHashHeapBank.load bank.memory start cap bank.liveCount bank.liveCount).map payload)

theorem observed_sites {width : Nat} (start cap : Nat) (initialized live : Word width)
    (hash : Word width → Fin cap) (records : List (WordHashGlobalBuild.Entry width)) (state : Machine width)
    (hr : WordHashLazyAPI.Rep hash cap records (WordHashHeapBank.project state.memory start cap initialized live))
    (hhash : state.packet.query=word width (hash state.packet.value).val) (hf : start+7*cap<2^width) :
    (events start cap initialized live hash state).map Event.site=
      planned start cap ⟨state.memory,initialized,live⟩ hash state.packet.value := by
  have hw:=hr.width_bound
  have h0:=word_value width 0 (Nat.two_pow_pos width)
  have h1:=word_value width 1 (by omega)
  have hpred:=word_value width (live.val-1) (by have h:=live.isLt;omega)
  have hquery:=WordHashWordQueryProgram.represented_query start cap initialized live state hash records hr hhash hf
  dsimp only at hquery
  let input : Machine width:=
    {(WordHashWordQueryProgram.execute (environment width start cap initialized live) state).machine with
      packet:={(WordHashWordQueryProgram.execute (environment width start cap initialized live) state).machine.packet with cursor:=live}}
  have himem : input.memory=state.memory:=hquery.2.2.2.1
  have hicursor : input.packet.cursor=live:=rfl
  have hload:=WordHashWordRecordLoad.load_refinement start cap initialized live input hf (by omega)
  dsimp only [WordHashWordRecordLoad.expected] at hload
  rw [himem,hicursor] at hload
  have ht : test (environment width start cap initialized live)
      (WordHashWordQueryProgram.execute (environment width start cap initialized live) state).machine WordHashWordErase.missing=
      (decide ((WordHashHeapBank.lookup state.memory start cap initialized live hash state.packet.value).answerTag.val=0),3) :=by
    simp only [WordHashWordErase.missing,test,evaluate,WordHashScalarLanguage.get,h0,hquery.1]
  have hslot : evaluate (environment width start cap initialized live)
      (WordHashWordQueryProgram.execute (environment width start cap initialized live) state).machine
      (.subtract (.register .cursor) (.literal 1))=
      (word width ((WordHashHeapBank.lookup state.memory start cap initialized live hash state.packet.value).cursor.val-1),4) :=by
    simp only [evaluate,WordHashScalarLanguage.get,h1,hquery.1]
  have hlast : ∀ machine : Machine width,evaluate (environment width start cap initialized live) machine
      (.subtract (.metadata .live) (.literal 1))=(word width (live.val-1),4) :=by
    intro machine;simp only [evaluate,contextGet,environment,h1]
  have hslotVal:=word_value width ((WordHashHeapBank.lookup state.memory start cap initialized live hash state.packet.value).cursor.val-1)
    (by have h:=(WordHashHeapBank.lookup state.memory start cap initialized live hash state.packet.value).cursor.isLt;omega)
  unfold events planned WordHashHeapErase.hit
  dsimp only
  rw [ht]
  by_cases hz : (WordHashHeapBank.lookup state.memory start cap initialized live hash state.packet.value).answerTag.val=0
  · simp only [hz,decide_true,ite_true,selected,List.map]
  · simp only [hz,decide_false,Bool.false_eq_true,ite_false]
    cases hl : WordHashHeapBank.load state.memory start cap live live with
    | none =>
      rw [hl] at hload
      dsimp only at hload
      have hmissing : test (environment width start cap initialized live)
          (run (environment width start cap initialized live) WordHashWordRecordLoad.loadCode input).1 WordHashWordErase.loadMissing=(true,3) :=by
        simp only [hload,WordHashWordErase.loadMissing,test,evaluate,WordHashScalarLanguage.get,h0,decide_true]
      dsimp only [input] at hmissing
      simp only [hmissing,ite_true,Option.map_none,selected,List.map]
    | some node =>
      rw [hl] at hload
      dsimp only at hload
      have hmissing : test (environment width start cap initialized live)
          (run (environment width start cap initialized live) WordHashWordRecordLoad.loadCode input).1 WordHashWordErase.loadMissing=(false,3) :=by
        simp only [hload,WordHashWordErase.loadMissing,test,evaluate,WordHashScalarLanguage.get,h0,h1,Nat.one_ne_zero,decide_false]
      dsimp only [input] at hmissing
      dsimp only [input] at hload
      simp only [hmissing,Bool.false_eq_true,ite_false,hslot,hlast,hslotVal,hpred,
        Option.map_some,selected,payload]
      split <;> simp only [List.map,hload]

theorem planned_coupled {width : Nat} (leftStart rightStart cap : Nat)
    (left right : WordHashHeapPut.State width) (leftHash rightHash : Word width → Fin cap)
    (leftNames rightNames : List (WordHashGlobalBuild.Entry width)) (key : Word width)
    (hl : WordHashLazyAPI.Rep leftHash cap leftNames (WordHashHeapPut.view leftStart cap left))
    (hr : WordHashLazyAPI.Rep rightHash cap rightNames (WordHashHeapPut.view rightStart cap right))
    (hc : Coupled (WordHashLazyBank.project cap (WordHashHeapPut.view leftStart cap left))
      (WordHashLazyBank.project cap (WordHashHeapPut.view rightStart cap right))) :
    planned leftStart cap left leftHash key=planned rightStart cap right rightHash key := by
  have hh:=WordHashWordSlotTrace.lazy_hit_equal cap leftHash rightHash leftNames rightNames
    (WordHashHeapPut.view leftStart cap left) (WordHashHeapPut.view rightStart cap right) key hl hr hc
  have ht:=WordHashWordSlotTrace.heap_tail_equal leftStart rightStart cap left right leftHash rightHash leftNames rightNames hl hr hc
  have hn : left.liveCount.val=right.liveCount.val:=hc.1
  unfold planned
  rw [WordHashHeapErase.hit_refinement,WordHashHeapErase.hit_refinement,hh,ht,hn]

theorem events_coupled {width : Nat} (leftStart rightStart cap : Nat)
    (left right : WordHashHeapPut.State width) (leftHash rightHash : Word width → Fin cap)
    (leftNames rightNames : List (WordHashGlobalBuild.Entry width)) (key : Word width)
    (hl : WordHashLazyAPI.Rep leftHash cap leftNames (WordHashHeapPut.view leftStart cap left))
    (hr : WordHashLazyAPI.Rep rightHash cap rightNames (WordHashHeapPut.view rightStart cap right))
    (hc : Coupled (WordHashLazyBank.project cap (WordHashHeapPut.view leftStart cap left))
      (WordHashLazyBank.project cap (WordHashHeapPut.view rightStart cap right)))
    (hf : leftStart+7*cap<2^width) (hg : rightStart+7*cap<2^width) :
    (events leftStart cap left.headCount left.liveCount leftHash
      (WordHashWordErase.entry left (word width (leftHash key).val) left.liveCount key (word width 0))).map Event.site=
    (events rightStart cap right.headCount right.liveCount rightHash
      (WordHashWordErase.entry right (word width (rightHash key).val) right.liveCount key (word width 0))).map Event.site := by
  rw [observed_sites leftStart cap left.headCount left.liveCount leftHash leftNames
      (WordHashWordErase.entry left (word width (leftHash key).val) left.liveCount key (word width 0)) hl rfl hf,
    observed_sites rightStart cap right.headCount right.liveCount rightHash rightNames
      (WordHashWordErase.entry right (word width (rightHash key).val) right.liveCount key (word width 0)) hr rfl hg]
  exact planned_coupled leftStart rightStart cap left right leftHash rightHash leftNames rightNames key hl hr hc

theorem planned_view {width : Nat} (start cap : Nat) (left right : WordHashHeapPut.State width)
    (hash : Word width → Fin cap) (key : Word width)
    (hv : WordHashHeapPut.view start cap left=WordHashHeapPut.view start cap right) :
    planned start cap left hash key=planned start cap right hash key := by
  unfold planned
  rw [WordHashHeapErase.hit_refinement,WordHashHeapErase.hit_refinement,
    WordHashHeapBank.load_refinement left.memory start cap left.headCount left.liveCount,
    WordHashHeapBank.load_refinement right.memory start cap right.headCount right.liveCount]
  change selected key (WordHashHeapPut.view start cap left).count.val
      (WordHashLazyErase.hit (WordHashHeapPut.view start cap left) hash key)
      ((WordHashLazyBank.load (WordHashHeapPut.view start cap left) (WordHashHeapPut.view start cap left).count).map payload)=
    selected key (WordHashHeapPut.view start cap right).count.val
      (WordHashLazyErase.hit (WordHashHeapPut.view start cap right) hash key)
      ((WordHashLazyBank.load (WordHashHeapPut.view start cap right) (WordHashHeapPut.view start cap right).count).map payload)
  rw [hv]

end DynamicLexBFS.WordHashWordEraseSites

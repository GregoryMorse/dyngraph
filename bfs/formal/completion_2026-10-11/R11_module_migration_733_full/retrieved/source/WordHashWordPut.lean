module
public import WordHashWordInsert

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordPut
open WordHashLookupPacket WordHashWordProgram WordHashWordFields
open WordHashWordHeadWrite (block)

def finishCode (accepted : Bool) : Code := block [
  .assign .fuel (.metadata .live),.assign .nodeTag (.metadata .initialized),
  .assign .answerTag (.literal (if accepted then 1 else 0))]

theorem finish_refinement {width : Nat} (start cap : Nat) (initialized live : Word width)
    (state : Machine width) (accepted : Bool) :
    (run (environment width start cap initialized live) (finishCode accepted) state).1=
      {state with packet:={state.packet with fuel:=live,nodeTag:=initialized,answerTag:=word width (if accepted then 1 else 0)}} := by
  simp only [finishCode,block,run,evaluate,contextGet,environment,WordHashScalarLanguage.put]

theorem finish_work {width : Nat} (context : Context width) (state : Machine width) (accepted : Bool) :
    (run context (finishCode accepted) state).2=10 := by
  simp only [finishCode,block,run,evaluate]

def missing : Test := .equal (.register .answerTag) (.literal 0)
def room : Test := .less (.metadata .live) (.metadata .capacity)

-- Two saved caller-word reads and two packet-register writes (4).
def install {width : Nat} (replacement : Word width) (state : Machine width) : Machine width :=
  {state with packet:={state.packet with fuel:=state.packet.value,value:=replacement}}

def execute {width : Nat} (context : Context width) (replacement : Word width) (state : Machine width) :
    WordHashWordLookupLoop.Outcome width :=
  let searched:=WordHashWordQueryProgram.execute context state
  let checked:=test context searched.machine missing
  let common:=searched.work+2+checked.2+1
  if checked.1 then
    let checkedRoom:=test context state room
    if checkedRoom.1 then
      let added:=run context WordHashWordInsert.code (install replacement state)
      let flagged:=run context (.assign .answerTag (.literal 1)) added.1
      ⟨flagged.1,searched.remaining,common+checkedRoom.2+1+4+added.2+2+flagged.2+1,1+searched.frames⟩
    else
      let rejected:=run context (finishCode false) searched.machine
      ⟨rejected.1,searched.remaining,common+checkedRoom.2+1+rejected.2+1,1+searched.frames⟩
  else
    let changed:=WordHashWordOverwrite.execute context replacement state
    let returned:=run context (finishCode true) changed.machine
    ⟨returned.1,changed.remaining,common+changed.work+2+returned.2+1,1+max searched.frames changed.frames⟩

def value {width : Nat} (out : WordHashWordLookupLoop.Outcome width) : Option (WordHashHeapPut.State width) :=
  if out.machine.packet.answerTag.val=0 then none else some (WordHashWordInsert.result out.machine)

theorem refinement {width : Nat} (start cap : Nat) (initialized live replacement : Word width)
    (state : Machine width) (hash : Word width → Fin cap) (records : List (WordHashGlobalBuild.Entry width))
    (hr : WordHashLazyAPI.Rep hash cap records (WordHashHeapBank.project state.memory start cap initialized live))
    (hhash : state.packet.query=word width (hash state.packet.value).val) (hf : start+7*cap<2^width) :
    let out:=execute (environment width start cap initialized live) replacement state
    value out=WordHashHeapPut.put start cap ⟨state.memory,initialized,live⟩ hash state.packet.value replacement ∧
    out.work≤640+290*(5*WordHashBucketLookup.examined (WordHashGlobalBuild.bucket hash records (hash state.packet.value)) state.packet.value.val+3) ∧
    out.frames≤3+(5*WordHashBucketLookup.examined (WordHashGlobalBuild.bucket hash records (hash state.packet.value)) state.packet.value.val+3) := by
  have hw:=hr.width_bound
  have h0:=word_value width 0 (Nat.two_pow_pos width)
  have h1:=word_value width 1 (by omega)
  have hcap:=word_value width cap (by omega)
  have hquery:=WordHashWordQueryProgram.represented_query start cap initialized live state hash records hr hhash hf
  have hwrite:=WordHashWordOverwrite.represented_overwrite start cap initialized live replacement state hash records hr hhash hf
  dsimp only at hquery hwrite ⊢
  have ht : test (environment width start cap initialized live)
      (WordHashWordQueryProgram.execute (environment width start cap initialized live) state).machine missing=
      (decide ((WordHashHeapBank.lookup state.memory start cap initialized live hash state.packet.value).answerTag.val=0),3) :=by
    simp only [missing,test,evaluate,WordHashScalarLanguage.get,h0,hquery.1]
  have hroom : test (environment width start cap initialized live) state room=(decide (live.val<cap),3) :=by
    simp only [room,test,evaluate,contextGet,environment,hcap]
  have hins:=WordHashWordInsert.add_refinement start cap initialized live (install replacement state) hash hhash hf (by omega)
  have hiwork:=WordHashWordInsert.insertion_work (environment width start cap initialized live) (install replacement state)
  dsimp only [execute]
  rw [ht,hroom]
  by_cases hz : (WordHashHeapBank.lookup state.memory start cap initialized live hash state.packet.value).answerTag.val=0
  · simp only [hz,decide_true,ite_true]
    by_cases hc : live.val<cap
    · simp only [hc,decide_true,ite_true]
      refine ⟨?_,?_,?_⟩
      · simp only [value,run,evaluate,WordHashScalarLanguage.put,h1,Nat.one_ne_zero,ite_false]
        change some (WordHashWordInsert.result (run (environment width start cap initialized live)
          WordHashWordInsert.code (install replacement state)).1)=_
        rw [hins]
        simp only [install,WordHashHeapPut.put,decode,hz,ite_true,hc]
      · have hq:=hquery.2.2.2.2.1
        simp only [run,evaluate]
        omega
      · have hq:=hquery.2.2.2.2.2
        omega
    · simp only [hc,decide_false,Bool.false_eq_true,ite_false]
      refine ⟨?_,?_,?_⟩
      · simp only [value,finish_refinement,Bool.false_eq_true,h0,ite_true,WordHashHeapPut.put,decode,hz,hc,ite_false]
      · have hq:=hquery.2.2.2.2.1
        rw [finish_work]
        omega
      · have hq:=hquery.2.2.2.2.2
        omega
  · simp only [hz,decide_false,Bool.false_eq_true,ite_false]
    refine ⟨?_,?_,?_⟩
    · simp only [value,finish_refinement,ite_true,h1,Nat.one_ne_zero,ite_false,WordHashWordInsert.result,hwrite.1,
        WordHashHeapPut.put,decode,hz]
      have hm : (WordHashHeapPut.overwrite start cap ⟨state.memory,initialized,live⟩ hash state.packet.value replacement).headCount=initialized ∧
          (WordHashHeapPut.overwrite start cap ⟨state.memory,initialized,live⟩ hash state.packet.value replacement).liveCount=live :=by
        simp only [WordHashHeapPut.overwrite]
        split
        · exact ⟨rfl,rfl⟩
        · split <;> exact ⟨rfl,rfl⟩
      have he : WordHashHeapPut.State.mk
          (WordHashHeapPut.overwrite start cap ⟨state.memory,initialized,live⟩ hash state.packet.value replacement).memory initialized live=
          WordHashHeapPut.overwrite start cap ⟨state.memory,initialized,live⟩ hash state.packet.value replacement :=by
        have eta : WordHashHeapPut.State.mk
            (WordHashHeapPut.overwrite start cap ⟨state.memory,initialized,live⟩ hash state.packet.value replacement).memory
            (WordHashHeapPut.overwrite start cap ⟨state.memory,initialized,live⟩ hash state.packet.value replacement).headCount
            (WordHashHeapPut.overwrite start cap ⟨state.memory,initialized,live⟩ hash state.packet.value replacement).liveCount=
            WordHashHeapPut.overwrite start cap ⟨state.memory,initialized,live⟩ hash state.packet.value replacement :=rfl
        simpa only [hm.1,hm.2] using eta
      exact congrArg some he
    · have hq:=hquery.2.2.2.2.1
      have ho:=hwrite.2.2.1
      rw [finish_work]
      omega
    · have hq:=hquery.2.2.2.2.2
      have ho:=hwrite.2.2.2
      omega

theorem correct {width : Nat} (start cap : Nat) (initialized live replacement : Word width)
    (state : Machine width) (hash : Word width → Fin cap) (records : List (WordHashGlobalBuild.Entry width))
    (hr : WordHashLazyAPI.Rep hash cap records (WordHashHeapBank.project state.memory start cap initialized live))
    (hhash : state.packet.query=word width (hash state.packet.value).val) (hf : start+7*cap<2^width)
    (ha : WordHashBoundedMap.view records state.packet.value.val≠none ∨ records.length<cap) :
    ∃ next,value (execute (environment width start cap initialized live) replacement state)=some next ∧
      WordHashLazyAPI.Rep hash cap (WordHashBoundedMap.putRecords records state.packet.value replacement) (WordHashHeapPut.view start cap next) ∧
      ∀ query,(decode (WordHashHeapBank.lookup next.memory start cap next.headCount next.liveCount hash query)).answer=
        CertificateCellMap.put (WordHashBoundedMap.view records) state.packet.value.val (some replacement.val) query.val := by
  have he:=refinement start cap initialized live replacement state hash records hr hhash hf
  obtain ⟨next,hp,hrep,hqueries⟩:=WordHashHeapPut.put_correct start cap ⟨state.memory,initialized,live⟩ hash records hr
    state.packet.value replacement (by omega) ha
  exact ⟨next,he.1.trans hp,hrep,hqueries⟩

theorem reject_preserves {width : Nat} (start cap : Nat) (initialized live replacement : Word width)
    (state : Machine width) (hash : Word width → Fin cap) (records : List (WordHashGlobalBuild.Entry width))
    (hr : WordHashLazyAPI.Rep hash cap records (WordHashHeapBank.project state.memory start cap initialized live))
    (hhash : state.packet.query=word width (hash state.packet.value).val) (hf : start+7*cap<2^width)
    (hreject : value (execute (environment width start cap initialized live) replacement state)=none) :
    WordHashWordInsert.result (execute (environment width start cap initialized live) replacement state).machine=
      ⟨state.memory,initialized,live⟩ := by
  have he:=refinement start cap initialized live replacement state hash records hr hhash hf
  have hn : WordHashHeapPut.put start cap ⟨state.memory,initialized,live⟩ hash state.packet.value replacement=none :=
    he.1.symm.trans hreject
  have hz : (WordHashHeapBank.lookup state.memory start cap initialized live hash state.packet.value).answerTag.val=0 :=by
    by_cases hz : (WordHashHeapBank.lookup state.memory start cap initialized live hash state.packet.value).answerTag.val=0
    · exact hz
    · simp only [WordHashHeapPut.put,decode,hz,ite_false] at hn
      cases hn
  have hc : ¬live.val<cap :=by
    intro hc
    simp only [WordHashHeapPut.put,decode,hz,ite_true,hc] at hn
    cases hn
  have hquery:=WordHashWordQueryProgram.represented_query start cap initialized live state hash records hr hhash hf
  dsimp only at hquery
  have h0:=word_value width 0 (Nat.two_pow_pos width)
  have hcap:=word_value width cap (by omega)
  have ht : test (environment width start cap initialized live)
      (WordHashWordQueryProgram.execute (environment width start cap initialized live) state).machine missing=(true,3) :=by
    simp only [missing,test,evaluate,WordHashScalarLanguage.get,h0,hquery.1,hz,decide_true]
  have hroom : test (environment width start cap initialized live) state room=(false,3) :=by
    simp only [room,test,evaluate,contextGet,environment,hcap,hc,decide_false]
  dsimp only [execute]
  rw [ht,hroom]
  simp only [Bool.false_eq_true,ite_true,ite_false,finish_refinement,WordHashWordInsert.result,hquery.2.2.2.1]

end DynamicLexBFS.WordHashWordPut

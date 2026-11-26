module
public import WordHashWordQueryProgram

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordOverwrite
open WordHashLookupPacket WordHashWordProgram WordHashWordFields WordHashWordHeads
open WordHashWordHeadWrite (block)

def writeCode : Code := block [
  .assign .cursor (.subtract (.register .cursor) (.literal 1)),
  .assign .value (.register .query),WordHashWordRecordStore.storeCode]

def suffixCode : Code := .branch (.equal (.register .answerTag) (.literal 0)) .skip
  (.sequence WordHashWordRecordLoad.loadCode
    (.branch (.equal (.register .nodeTag) (.literal 0)) .skip writeCode))

def suffixMemory {width : Nat} (start cap : Nat) (live : Word width) (state : Machine width) : Word width → Word width :=
  if state.packet.answerTag.val=0 then state.memory else
    match WordHashHeapBank.load state.memory start cap live state.packet.cursor with
    | none => state.memory
    | some node => WordHashHeapBank.writeRecord state.memory start cap (word width (state.packet.cursor.val-1))
        (some {node with value:=state.packet.query})

theorem suffix_refinement {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (hf : start+7*cap<2^width) (hw : 7<2^width) :
    (run (environment width start cap initialized live) suffixCode state).1.memory=suffixMemory start cap live state := by
  have h0:=word_value width 0 (Nat.two_pow_pos width)
  have h1:=word_value width 1 (by omega)
  have stores:=WordHashWordRecordStore.store_refinement start cap initialized live
  simp only [suffixCode,branch_state,test,evaluate,WordHashScalarLanguage.get,h0]
  by_cases ht : state.packet.answerTag.val=0
  · simp only [ht,decide_true,ite_true,run,suffixMemory]
  · simp only [ht,decide_false,Bool.false_eq_true,ite_false,sequence_state,
      WordHashWordRecordLoad.load_refinement start cap initialized live state hf hw,
      WordHashWordRecordLoad.expected,suffixMemory]
    cases hl : WordHashHeapBank.load state.memory start cap live state.packet.cursor with
    | none =>
      simp only [test,evaluate,WordHashScalarLanguage.get,h0,decide_true,ite_true,run]
    | some node =>
      simp only [test,evaluate,WordHashScalarLanguage.get,h0,h1,Nat.one_ne_zero,decide_false,
        Bool.false_eq_true,ite_false,writeCode,block,WordHashScalarLanguage.put,
        stores _ hf hw,run,WordHashWordRecordStore.record,evaluate]

theorem suffix_work {width : Nat} (context : Context width) (state : Machine width) :
    (run context suffixCode state).2≤320 := Nat.le_trans (work_bound context suffixCode state) (by decide)

-- Read the saved finite-word caller argument and write the packet register (2).
def install {width : Nat} (replacement : Word width) (state : Machine width) : Machine width :=
  {state with packet:={state.packet with query:=replacement}}

def execute {width : Nat} (context : Context width) (replacement : Word width) (state : Machine width) :
    WordHashWordLookupLoop.Outcome width :=
  let searched:=WordHashWordQueryProgram.execute context state
  let changed:=run context suffixCode (install replacement searched.machine)
  ⟨changed.1,searched.remaining,searched.work+2+changed.2+2,1+searched.frames⟩

theorem represented_overwrite {width : Nat} (start cap : Nat) (initialized live replacement : Word width)
    (state : Machine width) (hash : Word width → Fin cap) (records : List (WordHashGlobalBuild.Entry width))
    (hr : WordHashLazyAPI.Rep hash cap records (WordHashHeapBank.project state.memory start cap initialized live))
    (hhash : state.packet.query=word width (hash state.packet.value).val) (hf : start+7*cap<2^width) :
    let out:=execute (environment width start cap initialized live) replacement state
    out.machine.memory=(WordHashHeapPut.overwrite start cap ⟨state.memory,initialized,live⟩ hash state.packet.value replacement).memory ∧
    WordHashHeapBank.project out.machine.memory start cap initialized live=
      WordHashLazyOverwrite.overwrite (WordHashHeapBank.project state.memory start cap initialized live) hash state.packet.value replacement ∧
    out.work≤446+145*(5*WordHashBucketLookup.examined (WordHashGlobalBuild.bucket hash records (hash state.packet.value)) state.packet.value.val+3) ∧
    out.frames≤2+(5*WordHashBucketLookup.examined (WordHashGlobalBuild.bucket hash records (hash state.packet.value)) state.packet.value.val+3) := by
  have hquery:=WordHashWordQueryProgram.represented_query start cap initialized live state hash records hr hhash hf
  dsimp only at hquery ⊢
  have hs:=suffix_refinement start cap initialized live
    (install replacement (WordHashWordQueryProgram.execute (environment width start cap initialized live) state).machine) hf
    (by have h:=hr.width_bound;omega)
  have hwork:=suffix_work (environment width start cap initialized live)
    (install replacement (WordHashWordQueryProgram.execute (environment width start cap initialized live) state).machine)
  have he : (execute (environment width start cap initialized live) replacement state).machine.memory=
      (WordHashHeapPut.overwrite start cap ⟨state.memory,initialized,live⟩ hash state.packet.value replacement).memory :=by
    dsimp only [execute]
    rw [hs]
    simp only [suffixMemory,install,hquery.1,hquery.2.2.2.1,WordHashHeapPut.overwrite]
    split
    · rfl
    · cases WordHashHeapBank.load state.memory start cap live
        (WordHashHeapBank.lookup state.memory start cap initialized live hash state.packet.value).cursor <;> rfl
  refine ⟨he,?_,?_,?_⟩
  · rw [he]
    have hm : (WordHashHeapPut.overwrite start cap ⟨state.memory,initialized,live⟩ hash state.packet.value replacement).headCount=initialized ∧
        (WordHashHeapPut.overwrite start cap ⟨state.memory,initialized,live⟩ hash state.packet.value replacement).liveCount=live :=by
      simp only [WordHashHeapPut.overwrite]
      split
      · exact ⟨rfl,rfl⟩
      · split <;> exact ⟨rfl,rfl⟩
    have hv:=WordHashHeapPut.overwrite_refinement start cap ⟨state.memory,initialized,live⟩ hash state.packet.value replacement (by omega)
    simpa only [WordHashHeapPut.view,hm.1,hm.2] using hv
  · have hq:=hquery.2.2.2.2.1
    dsimp only [execute]
    omega
  · have hq:=hquery.2.2.2.2.2
    dsimp only [execute]
    omega

theorem overwrite_queries {width : Nat} (start cap : Nat) (initialized live replacement : Word width)
    (state : Machine width) (hash : Word width → Fin cap) (records : List (WordHashGlobalBuild.Entry width))
    (hr : WordHashLazyAPI.Rep hash cap records (WordHashHeapBank.project state.memory start cap initialized live))
    (hhash : state.packet.query=word width (hash state.packet.value).val) (hf : start+7*cap<2^width)
    (query : Word width) :
    let out:=execute (environment width start cap initialized live) replacement state
    (decode (WordHashHeapBank.lookup out.machine.memory start cap initialized live hash query)).answer=
      (WordHashBoundedMap.view records query.val).map
        (fun old=>if query.val=state.packet.value.val then replacement.val else old) ∧
    (decode (WordHashHeapBank.lookup out.machine.memory start cap initialized live hash query)).pc=.done := by
  have he:=represented_overwrite start cap initialized live replacement state hash records hr hhash hf
  have hq:=WordHashLazyOverwrite.queries cap cap (WordHashHeapBank.project state.memory start cap initialized live)
    hash records hr.model hr.keys hr.data_size state.packet.value replacement query hr.width_bound hr.capacity_bound
  dsimp only at he ⊢
  rw [WordHashHeapBank.lookup_refinement,he.2.1]
  exact hq

theorem overwrite_rep {width : Nat} (start cap : Nat) (initialized live replacement : Word width)
    (state : Machine width) (hash : Word width → Fin cap) (records : List (WordHashGlobalBuild.Entry width))
    (hr : WordHashLazyAPI.Rep hash cap records (WordHashHeapBank.project state.memory start cap initialized live))
    (hhash : state.packet.query=word width (hash state.packet.value).val) (hf : start+7*cap<2^width) :
    WordHashLazyAPI.Rep hash cap (records.map (WordHashTypedValue.replace state.packet.value replacement))
      (WordHashHeapBank.project (execute (environment width start cap initialized live) replacement state).machine.memory
        start cap initialized live) := by
  have he:=represented_overwrite start cap initialized live replacement state hash records hr hhash hf
  dsimp only at he
  rw [he.2.1]
  have hm:=WordHashLazyOverwrite.correct cap cap (WordHashHeapBank.project state.memory start cap initialized live)
    hash records hr.model hr.keys hr.data_size state.packet.value replacement hr.width_bound hr.capacity_bound
  exact ⟨hr.width_bound,hr.capacity_bound,
    WordHashLazyOverwrite.head_shape cap _ hash state.packet.value replacement hr.heads,
    (WordHashLazyOverwrite.metadata _ hash state.packet.value replacement).2.2.trans hr.data_size,
    hm.1,hm.2,by rw [WordHashTypedValue.keys];exact hr.nodup⟩

end DynamicLexBFS.WordHashWordOverwrite

module
public import WordHashWordLookupLoop

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordQueryProgram
open WordHashLookupPacket WordHashWordProgram WordHashWordFields WordHashWordHeads
open WordHashWordHeadWrite (block)

theorem head_preserves_value {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (hf : start+7*cap<2^width) (hw : 5<2^width) :
    (run (environment width start cap initialized live) readHeadCode state).1.packet.value=state.packet.value := by
  have h0:=word_value width 0 (Nat.two_pow_pos width)
  have h1:=word_value width 1 (by omega)
  have reads:=fun (machine : Machine width) (field : WordHashHeapFields.Field)=>
    WordHashWordFields.read_refinement start cap initialized live machine field hf hw
  simp only [readHeadCode,sequence_state,marked_refinement start cap initialized live state hf hw,branch_state,
    markedResult,test,evaluate,WordHashScalarLanguage.get]
  by_cases hm : WordHashHeapHeads.Marked state.memory start cap initialized state.packet.query
  · simp only [ite_eq_left hm,h1,decide_true,ite_true,reads]
  · have hne : (0:Nat)≠1 :=by decide
    simp only [ite_eq_right hm,h0,h1,hne,decide_false,Bool.false_eq_true,ite_false,
      assign_state,evaluate,WordHashScalarLanguage.put]

def initializeCode : Code := block [
  .assign .cursor (.register .answer), .assign .query (.register .value),
  .assign .fuel (.add (.metadata .live) (.literal 1)),
  .assign .control (.literal 0), .assign .nodeTag (.literal 0), .assign .key (.literal 0),
  .assign .value (.literal 0), .assign .next (.literal 0),
  .assign .answerTag (.literal 0), .assign .answer (.literal 0)]

def setupCode : Code := .sequence readHeadCode initializeCode

theorem initial_packet {width : Nat} (fuel address query : Word width) :
    encode width (WordHashLookupMachine.initial fuel.val address.val query.val)=
      ⟨word width 0,fuel,address,query,word width 0,word width 0,word width 0,word width 0,word width 0,word width 0⟩ := by
  simp only [encode,WordHashLookupMachine.initial,WordHashLookupMachineMetrics.pcWord,
    Option.isSome_none,Option.map_none,Option.getD_none,Bool.false_eq_true,ite_false,
    WordHashLookupPacketExec.cursor_word]

theorem setup_refinement {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (hf : start+7*cap<2^width) (hw : 7<2^width) :
    (run (environment width start cap initialized live) setupCode state).1=
      {state with packet:=(encode width (WordHashLookupMachine.initial (word width (live.val+1)).val
        (WordHashHeapHeads.readHead state.memory start cap initialized state.packet.query).val state.packet.value.val))} := by
  have hr:=head_read_refinement start cap initialized live state hf (by omega)
  have hv:=head_preserves_value start cap initialized live state hf (by omega)
  have h1:=word_value width 1 (by omega)
  rw [setupCode,sequence_state,initial_packet]
  generalize he : (run (environment width start cap initialized live) readHeadCode state).1=head at hr hv ⊢
  simp only [initializeCode,block,run,evaluate,contextGet,environment,WordHashScalarLanguage.get,
    WordHashScalarLanguage.put,h1,hr.1,hr.2,hv]

theorem setup_work {width : Nat} (context : Context width) (state : Machine width) :
    (run context setupCode state).2≤112 := Nat.le_trans (work_bound context setupCode state) (by decide)

def budgetCode : Expr := .add (.multiply (.literal 5) (.add (.metadata .live) (.literal 1))) (.literal 1)

theorem budget_value {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (hw : 7<2^width) (hb : 5*(live.val+1)+1<2^width) :
    evaluate (environment width start cap initialized live) state budgetCode=
      (word width (5*(live.val+1)+1),7) := by
  have h1:=word_value width 1 (by omega)
  have h5:=word_value width 5 (by omega)
  have hl:=word_value width (live.val+1) (by omega)
  have hm:=word_value width (5*(live.val+1)) (by omega)
  simp only [budgetCode,evaluate,contextGet,environment,h1,h5,hl,hm]

-- Counter write (1), root call/return (2); the query caller has one active frame.
def execute {width : Nat} (context : Context width) (state : Machine width) : WordHashWordLookupLoop.Outcome width :=
  let prepared:=run context setupCode state
  let budget:=evaluate context prepared.1 budgetCode
  let out:=WordHashWordLookupLoop.execute context budget.1 prepared.1
  ⟨out.machine,out.remaining,prepared.2+budget.2+1+2+out.work,1+out.frames⟩

theorem represented_query {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (hash : Word width → Fin cap) (records : List (WordHashGlobalBuild.Entry width))
    (hr : WordHashLazyAPI.Rep hash cap records (WordHashHeapBank.project state.memory start cap initialized live))
    (hhash : state.packet.query=word width (hash state.packet.value).val) (hf : start+7*cap<2^width) :
    let out:=execute (environment width start cap initialized live) state
    out.machine.packet=WordHashHeapBank.lookup state.memory start cap initialized live hash state.packet.value ∧
    (decode out.machine.packet).answer=WordHashBoundedMap.view records state.packet.value.val ∧
    (decode out.machine.packet).pc=.done ∧ out.machine.memory=state.memory ∧
    out.work≤122+145*(5*WordHashBucketLookup.examined (WordHashGlobalBuild.bucket hash records (hash state.packet.value)) state.packet.value.val+3) ∧
    out.frames≤1+(5*WordHashBucketLookup.examined (WordHashGlobalBuild.bucket hash records (hash state.packet.value)) state.packet.value.val+3) := by
  have hw:=hr.width_bound
  have hp:=hr.capacity_bound
  have hc : live.val≤cap :=hr.model.count_le
  have hb : 5*(live.val+1)+1<2^width :=by omega
  have hs:=setup_refinement start cap initialized live state hf (by omega)
  have hwork:=setup_work (environment width start cap initialized live) state
  have hloop:=WordHashWordLookupLoop.represented_query start cap initialized live state.memory hash records hr state.packet.value hf
  dsimp only at hloop
  dsimp only [execute]
  rw [hs]
  rw [budget_value start cap initialized live _ (by omega) hb,hhash]
  dsimp only
  refine ⟨hloop.1,hloop.2.1,hloop.2.2.1,hloop.2.2.2.1,?_,?_⟩
  · have hl:=hloop.2.2.2.2.1
    omega
  · have hl:=hloop.2.2.2.2.2
    omega

end DynamicLexBFS.WordHashWordQueryProgram

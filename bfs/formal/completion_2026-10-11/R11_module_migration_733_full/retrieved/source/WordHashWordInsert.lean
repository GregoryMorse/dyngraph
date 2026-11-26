module
public import WordHashWordOverwrite

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordInsert
open WordHashLookupPacket WordHashWordProgram WordHashWordFields WordHashWordHeads
open WordHashWordHeadWrite (block writeHeadCode)

def keepsFuel : Code → Prop
  | .assign .fuel _ => False
  | .assign _ _ | .store _ _ | .skip => True
  | .sequence first second | .branch _ first second => keepsFuel first ∧ keepsFuel second

theorem fuel_frame {width : Nat} (context : Context width) (code : Code) (state : Machine width)
    (hk : keepsFuel code) : (run context code state).1.packet.fuel=state.packet.fuel := by
  induction code generalizing state with
  | skip | store => rfl
  | assign reg expression => cases reg <;> first | rfl | exact False.elim hk
  | sequence first second ihf ihs =>
    rw [sequence_state]
    exact (ihs _ hk.2).trans (ihf _ hk.1)
  | branch condition yes no ihy ihn =>
    rw [branch_state]
    split
    · exact ihy _ hk.1
    · exact ihn _ hk.2

def headResult {width : Nat} (start cap : Nat) (initialized : Word width) (state : Machine width) : Machine width :=
  let marked:=markedResult start cap initialized state
  {marked with packet:={marked.packet with answer:=WordHashHeapHeads.readHead state.memory start cap initialized state.packet.query}}

theorem head_read_full {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (hf : start+7*cap<2^width) (hw : 7<2^width) :
    (run (environment width start cap initialized live) readHeadCode state).1=headResult start cap initialized state := by
  have h0:=word_value width 0 (Nat.two_pow_pos width)
  have h1:=word_value width 1 (by omega)
  have reads:=fun (machine : Machine width) (field : WordHashHeapFields.Field)=>
    WordHashWordFields.read_refinement start cap initialized live machine field hf (by omega)
  simp only [readHeadCode,sequence_state,marked_refinement start cap initialized live state hf (by omega),
    branch_state,markedResult,test,evaluate,WordHashScalarLanguage.get,headResult]
  by_cases hm : WordHashHeapHeads.Marked state.memory start cap initialized state.packet.query
  · simp only [ite_eq_left hm,h1,decide_true,ite_true,reads,WordHashHeapHeads.readHead]
  · have hne : (0:Nat)≠1 :=by decide
    simp only [ite_eq_right hm,h0,h1,hne,decide_false,Bool.false_eq_true,ite_false,assign_state,evaluate,
      WordHashScalarLanguage.put,WordHashHeapHeads.readHead]

def appendCode : Code := block [
  .assign .next (.register .answer), .assign .key (.register .fuel),
  .assign .cursor (.metadata .live), .assign .nodeTag (.literal 1),WordHashWordRecordStore.storeCode,
  .assign .fuel (.add (.metadata .live) (.literal 1)), .assign .value (.register .fuel)]

def appended {width : Nat} (start cap : Nat) (live : Word width) (state : Machine width) : Machine width :=
  {state with packet:=({state.packet with next:=state.packet.answer,key:=state.packet.fuel,cursor:=live,nodeTag:=word width 1,fuel:=word width (live.val+1),value:=word width (live.val+1)}),memory:=(WordHashHeapBank.writeRecord state.memory start cap live (some ⟨state.packet.fuel,state.packet.value,state.packet.answer⟩))}

theorem append_refinement {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (hf : start+7*cap<2^width) (hw : 7<2^width) :
    (run (environment width start cap initialized live) appendCode state).1=appended start cap live state := by
  have h1:=word_value width 1 (by omega)
  have stores:=WordHashWordRecordStore.store_refinement start cap initialized live
  have hl : contextGet (environment width start cap initialized live) .live=live :=rfl
  simp only [appendCode,block,stores _ hf hw,run,evaluate,hl,
    WordHashScalarLanguage.get,WordHashScalarLanguage.put,WordHashWordRecordStore.record,h1,Nat.one_ne_zero,ite_false,appended]

def code : Code := .sequence readHeadCode (.sequence appendCode writeHeadCode)

def result {width : Nat} (state : Machine width) : WordHashHeapPut.State width :=
  ⟨state.memory,state.packet.nodeTag,state.packet.fuel⟩

theorem add_refinement {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (hash : Word width → Fin cap) (hhash : state.packet.query=word width (hash state.packet.fuel).val)
    (hf : start+7*cap<2^width) (hw : 7<2^width) :
    result (run (environment width start cap initialized live) code state).1=
      WordHashHeapPut.add start cap ⟨state.memory,initialized,live⟩ hash state.packet.fuel state.packet.value := by
  have hs:=WordHashWordHeadWrite.write_refinement start cap initialized live
    (appended start cap live (headResult start cap initialized state)) hf (by omega)
  have hframe:=fuel_frame (environment width start cap initialized live) writeHeadCode
    (appended start cap live (headResult start cap initialized state))
    (by simp only [writeHeadCode,markedCode,WordHashWordHeadWrite.freshCode,block,storeCode,readCode,keepsFuel,and_self])
  rw [code,sequence_state,head_read_full start cap initialized live state hf hw,sequence_state,
    append_refinement start cap initialized live _ hf hw]
  have hm:=congrArg Prod.fst hs
  have ht:=congrArg Prod.snd hs
  dsimp only at hm ht
  dsimp only [result]
  rw [hm,ht,hframe]
  simp only [appended,headResult,markedResult,WordHashHeapPut.add,WordHashHeapPut.append,hhash]

theorem insertion_work {width : Nat} (context : Context width) (state : Machine width) :
    (run context code state).2≤384 := Nat.le_trans (work_bound context code state) (by decide)

end DynamicLexBFS.WordHashWordInsert

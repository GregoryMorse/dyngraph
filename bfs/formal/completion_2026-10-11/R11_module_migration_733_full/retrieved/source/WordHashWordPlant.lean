module
public import WordHashWordHoleChain

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordPlant
open WordHashLookupPacket WordHashWordProgram WordHashWordFields WordHashWordHeads
open WordHashWordHeadWrite (block writeHeadCode)

def recordCode : Code := block [
  .assign .cursor (.register .next),.assign .next (.register .answer),.assign .key (.register .fuel),
  .assign .nodeTag (.literal 1),WordHashWordRecordStore.storeCode,
  .assign .value (.add (.register .cursor) (.literal 1)),.assign .fuel (.metadata .live)]

def planted {width : Nat} (start cap : Nat) (live : Word width) (state : Machine width) : Machine width :=
  {state with packet:=({state.packet with cursor:=state.packet.next,next:=state.packet.answer,key:=state.packet.fuel,nodeTag:=word width 1,value:=word width (state.packet.next.val+1),fuel:=live}),memory:=(WordHashHeapBank.writeRecord state.memory start cap state.packet.next (some ⟨state.packet.fuel,state.packet.value,state.packet.answer⟩))}

theorem record_refinement {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (hf : start+7*cap<2^width) (hw : 7<2^width) :
    (run (environment width start cap initialized live) recordCode state).1=planted start cap live state := by
  have h1:=word_value width 1 (by omega)
  have stores:=WordHashWordRecordStore.store_refinement start cap initialized live
  have hl : contextGet (environment width start cap initialized live) .live=live :=rfl
  simp only [recordCode,block,stores _ hf hw,run,evaluate,hl,WordHashScalarLanguage.get,
    WordHashScalarLanguage.put,WordHashWordRecordStore.record,h1,Nat.one_ne_zero,ite_false,planted]

def code : Code := .sequence readHeadCode (.sequence recordCode writeHeadCode)

theorem plant_refinement {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (hash : Word width → Fin cap) (hhash : state.packet.query=word width (hash state.packet.fuel).val)
    (hf : start+7*cap<2^width) (hw : 7<2^width) :
    WordHashWordInsert.result (run (environment width start cap initialized live) code state).1=
      WordHashHeapErase.plant start cap ⟨state.memory,initialized,live⟩ hash state.packet.next state.packet.fuel state.packet.value := by
  have hs:=WordHashWordHeadWrite.write_refinement start cap initialized live
    (planted start cap live (WordHashWordInsert.headResult start cap initialized state)) hf (by omega)
  have hframe:=WordHashWordInsert.fuel_frame (environment width start cap initialized live) writeHeadCode
    (planted start cap live (WordHashWordInsert.headResult start cap initialized state))
    (by simp only [writeHeadCode,markedCode,WordHashWordHeadWrite.freshCode,block,storeCode,readCode,WordHashWordInsert.keepsFuel,and_self])
  rw [code,sequence_state,WordHashWordInsert.head_read_full start cap initialized live state hf hw,sequence_state,
    record_refinement start cap initialized live _ hf hw]
  have hm:=congrArg Prod.fst hs
  have ht:=congrArg Prod.snd hs
  dsimp only at hm ht
  dsimp only [WordHashWordInsert.result]
  rw [hm,ht,hframe]
  simp only [planted,WordHashWordInsert.headResult,markedResult,WordHashHeapErase.plant,
    WordHashHeapUnlink.setHead,WordHashHeapUnlink.store,hhash]

theorem plant_work {width : Nat} (context : Context width) (state : Machine width) :
    (run context code state).2≤448 := Nat.le_trans (work_bound context code state) (by decide)

def closeCode : Code := .assign .fuel (.subtract (.metadata .live) (.literal 1))

theorem close_refinement {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (hw : 7<2^width) :
    (run (environment width start cap initialized live) closeCode state).1=
      {state with packet:={state.packet with fuel:=word width (live.val-1)}} ∧
    (run (environment width start cap initialized live) closeCode state).2=5 := by
  have h1:=word_value width 1 (by omega)
  simp only [closeCode,run,evaluate,contextGet,environment,WordHashScalarLanguage.put,h1]
  exact ⟨True.intro,True.intro⟩

end DynamicLexBFS.WordHashWordPlant

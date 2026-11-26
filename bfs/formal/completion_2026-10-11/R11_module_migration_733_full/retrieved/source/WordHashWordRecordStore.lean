module
public import WordHashWordRecordLoad

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordRecordStore
open WordHashLookupPacket WordHashWordProgram WordHashWordFields WordHashWordHeads
open WordHashWordHeadWrite (block)

def recordIndex (offset : Nat) : Expr :=
  .add (.multiply (.literal 4) (.register .cursor)) (.literal offset)

theorem index_value {width : Nat} (context : Context width) (state : Machine width) (offset : Nat)
    (ho : offset<4) (hw : 7<2^width) :
    (evaluate context state (recordIndex offset)).1=
      word width ((word width (4*state.packet.cursor.val)).val+offset) := by
  have h4:=word_value width 4 (by omega)
  have hoff:=word_value width offset (by omega)
  simp only [recordIndex,evaluate,WordHashScalarLanguage.get,h4,hoff]

def fields (tag key value next : Expr) : Code := block [
  WordHashWordRecordAccess.storeAt (recordIndex 0) tag,
  WordHashWordRecordAccess.storeAt (recordIndex 1) key,
  WordHashWordRecordAccess.storeAt (recordIndex 2) value,
  WordHashWordRecordAccess.storeAt (recordIndex 3) next]

def storeCode : Code := .branch (.equal (.register .nodeTag) (.literal 0))
  (fields (.literal 0) (.literal 0) (.literal 0) (.literal 0))
  (fields (.literal 1) (.register .key) (.register .value) (.register .next))

def record {width : Nat} (state : Machine width) : Option (WordHashLookupPacketExec.Record width) :=
  if state.packet.nodeTag.val=0 then none else
    some {key:=state.packet.key,value:=state.packet.value,next:=state.packet.next}

theorem store_refinement {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (hf : start+7*cap<2^width) (hw : 7<2^width) :
    (run (environment width start cap initialized live) storeCode state).1=
      {state with memory:=WordHashHeapBank.writeRecord state.memory start cap state.packet.cursor (record state)} := by
  have stores := WordHashWordRecordAccess.store_refinement start cap initialized live
  have indices : ∀ (machine : Machine width) (offset : Nat), offset<4 →
      (evaluate (environment width start cap initialized live) machine (recordIndex offset)).1=
        word width ((word width (4*machine.packet.cursor.val)).val+offset) := by
    intro machine offset ho
    exact index_value _ machine offset ho hw
  have h0:=word_value width 0 (Nat.two_pow_pos width)
  simp only [storeCode,branch_state,test,evaluate,WordHashScalarLanguage.get,h0]
  by_cases ht : state.packet.nodeTag.val=0
  all_goals simp only [ht,decide_true,decide_false,ite_true,Bool.false_eq_true,ite_false,
    fields,block,stores _ _ _ hf hw,run,indices,Nat.reduceLT,evaluate,
    WordHashScalarLanguage.get,record,WordHashHeapBank.writeRecord,WordHashPackedArray.field,
    Nat.add_zero,word_value width _ (word width _).isLt]

theorem store_work {width : Nat} (context : Context width) (state : Machine width) :
    (run context storeCode state).2≤160 := Nat.le_trans (work_bound context storeCode state) (by decide)

end DynamicLexBFS.WordHashWordRecordStore

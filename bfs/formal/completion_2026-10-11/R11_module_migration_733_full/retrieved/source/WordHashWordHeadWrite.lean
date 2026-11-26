module
public import WordHashWordHeads

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordHeadWrite
open WordHashLookupPacket WordHashWordProgram WordHashWordFields WordHashWordHeads

def block : List Code → Code
  | [] => .skip
  | first::rest => .sequence first (block rest)

def freshCode : Code := block [storeCode .values,
  .assign .query (.metadata .initialized),.assign .value (.register .cursor),storeCode .owners,
  .assign .query (.register .cursor),.assign .value (.metadata .initialized),storeCode .directory,
  .assign .nodeTag (.add (.metadata .initialized) (.literal 1))]

def freshResult {width : Nat} (start cap : Nat) (initialized : Word width) (state : Machine width) : Machine width :=
  {state with packet:={state.packet with query:=state.packet.cursor,value:=initialized,nodeTag:=word width (initialized.val+1)},memory:=(WordHashHeapHeads.fresh state.memory start cap initialized state.packet.cursor state.packet.value).1}

theorem fresh_refinement {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (hf : start+7*cap<2^width) (hw : 5<2^width) (hc : state.packet.cursor=state.packet.query) :
    (run (environment width start cap initialized live) freshCode state).1=freshResult start cap initialized state := by
  have stores :=fun (machine : Machine width) (field : WordHashHeapFields.Field)=>
    WordHashWordFields.store_refinement start cap initialized live machine field hf hw
  have hone:=word_value width 1 (by omega)
  simp only [freshCode,block,sequence_state,assign_state,stores,evaluate,contextGet,WordHashScalarLanguage.get,
    WordHashScalarLanguage.put,freshResult,WordHashHeapHeads.fresh,hc,hone]
  rfl

def writeHeadCode : Code :=
  .sequence (.assign .nodeTag (.metadata .initialized))
    (.branch (.less (.register .query) (.metadata .capacity))
      (.sequence markedCode (.branch (.equal (.register .answerTag) (.literal 1)) (storeCode .values)
        (.branch (.less (.metadata .initialized) (.metadata .capacity)) freshCode .skip))) .skip)

theorem write_refinement {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (hf : start+7*cap<2^width) (hw : 5<2^width) :
    ((run (environment width start cap initialized live) writeHeadCode state).1.memory,
      (run (environment width start cap initialized live) writeHeadCode state).1.packet.nodeTag)=
        WordHashHeapHeads.writeHead state.memory start cap initialized state.packet.query state.packet.value := by
  have hcap:=word_value width cap (by omega)
  have hzero:=word_value width 0 (Nat.two_pow_pos width)
  have hone:=word_value width 1 (by omega)
  have marked :=fun (machine : Machine width)=>marked_refinement start cap initialized live machine hf hw
  have stores :=fun (machine : Machine width) (field : WordHashHeapFields.Field)=>
    WordHashWordFields.store_refinement start cap initialized live machine field hf hw
  simp only [writeHeadCode,sequence_state,assign_state,branch_state,test,evaluate,contextGet,
    WordHashScalarLanguage.get,WordHashScalarLanguage.put,marked,markedResult]
  simp only [environment,hcap]
  by_cases hk : state.packet.query.val<cap
  · simp only [hk,decide_true,ite_true]
    by_cases hm : WordHashHeapHeads.Marked state.memory start cap initialized state.packet.query
    · have hs :=WordHashWordFields.store_refinement start cap initialized live
        (markedResult start cap initialized {state with packet:={state.packet with nodeTag:=initialized}}) .values hf hw
      simp only [environment,markedResult,ite_eq_left hm] at hs
      simp only [ite_eq_left hm,hone,decide_true,ite_true,hs,WordHashHeapHeads.writeHead,ite_eq_left hk]
    · have hne : (0:Nat)≠1 :=by decide
      simp only [ite_eq_right hm,hzero,hone,hne,decide_false,Bool.false_eq_true,ite_false]
      by_cases hc : initialized.val<cap
      · simp only [hc,decide_true,ite_true]
        have hfr:=fresh_refinement start cap initialized live
          (markedResult start cap initialized {state with packet:={state.packet with nodeTag:=initialized}}) hf hw rfl
        simp only [environment,markedResult,ite_eq_right hm] at hfr
        rw [hfr]
        simp only [freshResult,WordHashHeapHeads.writeHead,ite_eq_left hk,ite_eq_right hm,ite_eq_left hc]
        rfl
      · simp only [hc,decide_false,Bool.false_eq_true,ite_false,run,WordHashHeapHeads.writeHead,
          ite_eq_left hk,ite_eq_right hm]
  · simp only [hk,decide_false,Bool.false_eq_true,ite_false,run,WordHashHeapHeads.writeHead]

theorem fresh_work {width : Nat} (context : Context width) (state : Machine width) :
    (run context freshCode state).2≤56 :=
  Nat.le_trans (work_bound context freshCode state) (by decide)

theorem write_work {width : Nat} (context : Context width) (state : Machine width) :
    (run context writeHeadCode state).2≤128 :=
  Nat.le_trans (work_bound context writeHeadCode state) (by decide)

end DynamicLexBFS.WordHashWordHeadWrite

module
public import WordHashWordRecordAccess

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordRecordLoad
open WordHashLookupPacket WordHashWordProgram WordHashWordFields WordHashWordHeads
open WordHashWordHeadWrite (block)

def recordBase : Expr := .multiply (.literal 4) (.subtract (.register .cursor) (.literal 1))
def recordIndex (offset : Nat) : Expr := .add recordBase (.literal offset)
def cell (offset : Nat) : Expr := .load (WordHashWordRecordAccess.address (recordIndex offset))

theorem index_value {width : Nat} (context : Context width) (state : Machine width) (offset : Nat)
    (ho : offset<4) (hw : 7<2^width) :
    (evaluate context state (recordIndex offset)).1=word width ((word width (4*(state.packet.cursor.val-1))).val+offset) := by
  have h1:=word_value width 1 (by omega)
  have h4:=word_value width 4 (by omega)
  have hof:=word_value width offset (by omega)
  have hp:=word_value width (state.packet.cursor.val-1) (by have h:=state.packet.cursor.isLt;omega)
  simp only [recordIndex,recordBase,evaluate,WordHashScalarLanguage.get,h1,h4,hof,hp]

theorem cell_value {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (offset : Nat) (ho : offset<4) (hf : start+7*cap<2^width) (hw : 7<2^width)
    (hp : 0<state.packet.cursor.val) (hc : state.packet.cursor.val≤cap) :
    (evaluate (environment width start cap initialized live) state (cell offset)).1=
      WordHashHeapFields.read state.memory start cap .data (word width ((word width (4*(state.packet.cursor.val-1))).val+offset)).val := by
  have hb:=word_value width (4*(state.packet.cursor.val-1)) (by omega)
  have hi:=index_value (environment width start cap initialized live) state offset ho hw
  have hbound : (evaluate (environment width start cap initialized live) state (recordIndex offset)).1.val<4*cap :=by
    rw [hi,hb,word_value width _ (by omega)];omega
  have hr:=WordHashWordRecordAccess.load_value start cap initialized live state (recordIndex offset) hf hw hbound
  rw [hi] at hr
  exact hr

def missing : Code := block [.assign .control (.literal 6),.assign .nodeTag (.literal 0)]

def hitCode : Code := block [.assign .control (.literal 3),.assign .nodeTag (.literal 1),
  .assign .key (cell 1),.assign .value (cell 2),.assign .next (cell 3)]

def loadCode : Code :=
  .branch (.less (.metadata .live) (.register .cursor)) missing
    (.branch (.equal (.register .cursor) (.literal 0)) missing
      (.branch (.less (.metadata .capacity) (.register .cursor)) missing
        (.branch (.equal (cell 0) (.literal 0)) missing hitCode)))

def expected {width : Nat} (start cap : Nat) (live : Word width) (state : Machine width) : Machine width :=
  match WordHashHeapBank.load state.memory start cap live state.packet.cursor with
  | none => {state with packet:={state.packet with pc:=word width 6,nodeTag:=word width 0}}
  | some node => {state with packet:={state.packet with pc:=word width 3,nodeTag:=word width 1,key:=node.key,value:=node.value,next:=node.next}}

theorem load_refinement {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (hf : start+7*cap<2^width) (hw : 7<2^width) :
    (run (environment width start cap initialized live) loadCode state).1=expected start cap live state := by
  have hcap:=word_value width cap (by omega)
  have h0:=word_value width 0 (Nat.two_pow_pos width)
  simp only [loadCode,branch_state,test,evaluate,contextGet,WordHashScalarLanguage.get]
  by_cases hl : live.val<state.packet.cursor.val
  · simp only [environment,hl,h0,decide_true,ite_true,missing,block,evaluate,run,
      WordHashScalarLanguage.put,expected,WordHashHeapBank.load]
  · by_cases hz : state.packet.cursor.val=0
    · simp only [environment,hz,h0,decide_false,decide_true,Bool.false_eq_true,ite_false,ite_true,missing,block,
        evaluate,run,WordHashScalarLanguage.put,expected,WordHashHeapBank.load,true_or,Nat.not_lt_zero,ite_self]
    · by_cases hc : cap<state.packet.cursor.val
      · simp only [environment,hl,hz,hc,hcap,h0,decide_false,decide_true,Bool.false_eq_true,ite_false,ite_true,missing,
          block,evaluate,run,WordHashScalarLanguage.put,expected,WordHashHeapBank.load,or_true]
      · have hp : 0<state.packet.cursor.val :=by omega
        have hle : state.packet.cursor.val≤cap :=by omega
        have cells : ∀ (machine : Machine width) (offset : Nat),machine.packet.cursor=state.packet.cursor →
            machine.memory=state.memory → offset<4 →
            (evaluate {start:=word width start,capacity:=word width cap,initialized:=initialized,live:=live} machine (cell offset)).1=
              WordHashHeapFields.read state.memory start cap .data
                (word width ((word width (4*(state.packet.cursor.val-1))).val+offset)).val :=by
          intro machine offset hcursor hmemory hoff
          have hv:=cell_value start cap initialized live machine offset hoff hf hw (by rw [hcursor];exact hp) (by rw [hcursor];exact hle)
          simpa only [environment,hcursor,hmemory] using hv
        simp only [environment,hcap,h0,hl,hz,hc,decide_false,Bool.false_eq_true,ite_false,
          hitCode,missing,block,evaluate,WordHashScalarLanguage.put,run]
        simp only [cells, Nat.reduceLT]
        simp only [expected,WordHashHeapBank.load,ite_eq_right hl,hz,hc,false_or,ite_false]
        have hb : (word width ((word width (4*(state.packet.cursor.val-1))).val+0)).val=
            (word width (4*(state.packet.cursor.val-1))).val := by simp only [Nat.add_zero,word_value width _ (word width _).isLt]
        rw [hb]
        by_cases ht : (WordHashHeapFields.read state.memory start cap .data (word width (4*(state.packet.cursor.val-1))).val).val=0
        all_goals simp only [ht,decide_true,decide_false,ite_true,Bool.false_eq_true,ite_false]

theorem load_work {width : Nat} (context : Context width) (state : Machine width) :
    (run context loadCode state).2≤96 := Nat.le_trans (work_bound context loadCode state) (by decide)

end DynamicLexBFS.WordHashWordRecordLoad

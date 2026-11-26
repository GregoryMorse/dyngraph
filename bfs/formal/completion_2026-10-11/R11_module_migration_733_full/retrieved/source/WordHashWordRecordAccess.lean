module
public import WordHashWordHeadWrite

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordRecordAccess
open WordHashLookupPacket WordHashWordProgram WordHashWordFields WordHashWordHeads

def address (index : Expr) : Expr := .add (.add (.metadata .start) (offsetCode .data)) index

def storeAt (index value : Expr) : Code :=
  .branch (.less index (spanCode .data)) (.store (address index) value) .skip

theorem address_value {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (index : Expr) (hf : start+7*cap<2^width) (hw : 7<2^width) :
    (evaluate (environment width start cap initialized live) state (address index)).1=
      word width (start+3*cap+(evaluate (environment width start cap initialized live) state index).1.val) := by
  have ho:=WordHashWordFields.offset_value start cap initialized live state .data (by omega) (by omega)
  have hs:=word_value width start (by omega)
  have hd:=word_value width (3*cap) (by omega)
  have hb:=word_value width (start+3*cap) (by omega)
  simp only [address,evaluate,ho,contextGet,WordHashHeapFields.offset]
  change word width ((word width ((word width start).val+(word width (3*cap)).val)).val+
    (evaluate (environment width start cap initialized live) state index).1.val)=_
  rw [hs,hd,hb]

theorem load_value {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (index : Expr) (hf : start+7*cap<2^width) (hw : 7<2^width)
    (hi : (evaluate (environment width start cap initialized live) state index).1.val<4*cap) :
    (evaluate (environment width start cap initialized live) state (.load (address index))).1=
      WordHashHeapFields.read state.memory start cap .data
        (evaluate (environment width start cap initialized live) state index).1.val := by
  have ha:=address_value start cap initialized live state index hf hw
  have hi' : (evaluate (environment width start cap initialized live) state index).1.val<WordHashHeapFields.span cap .data :=hi
  simp only [evaluate,ha]
  rw [WordHashHeapFields.read,ite_eq_left hi']
  rfl

theorem store_refinement {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (index value : Expr) (hf : start+7*cap<2^width) (hw : 7<2^width) :
    (run (environment width start cap initialized live) (storeAt index value) state).1=
      {state with memory:=(WordHashHeapFields.store state.memory start cap .data
        (evaluate (environment width start cap initialized live) state index).1.val
        (evaluate (environment width start cap initialized live) state value).1)} := by
  have hs:=span_value start cap initialized live state .data (by omega) (by omega)
  have hv:=word_value width (4*cap) (by omega)
  have ht : (test (environment width start cap initialized live) state (.less index (spanCode .data))).1=
      decide ((evaluate (environment width start cap initialized live) state index).1.val<4*cap) :=by
    simp only [test,hs,WordHashHeapFields.span,hv]
  rw [storeAt,branch_state]
  by_cases hi : (evaluate (environment width start cap initialized live) state index).1.val<4*cap
  · have ha:=address_value start cap initialized live state index hf hw
    simp only [ht,hi,decide_true,ite_true,run,ha,WordHashHeapFields.store,WordHashHeapFields.span,
      WordHashHeapFields.offset]
  · simp only [ht,hi,decide_false,Bool.false_eq_true,ite_false,run,WordHashHeapFields.store,
      WordHashHeapFields.span]

end DynamicLexBFS.WordHashWordRecordAccess

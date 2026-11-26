module
public import WordHashWordProgram

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordFields
open WordHashLookupPacket WordHashWordProgram
open WordHashHeapFields (Field offset span)

def environment (width start cap : Nat) (initialized live : Word width) : Context width :=
  ⟨word width start,word width cap,initialized,live⟩

def offsetCode : Field → Expr
  | .values => .literal 0
  | .owners => .metadata .capacity
  | .directory => .multiply (.literal 2) (.metadata .capacity)
  | .data => .multiply (.literal 3) (.metadata .capacity)

def spanCode : Field → Expr
  | .data => .multiply (.literal 4) (.metadata .capacity)
  | _ => .metadata .capacity

def addressCode (field : Field) : Expr :=
  .add (.add (.metadata .start) (offsetCode field)) (.register .query)

def guardCode (field : Field) : Test := .less (.register .query) (spanCode field)

def readCode (field : Field) : Code :=
  .branch (guardCode field) (.assign .answer (.load (addressCode field))) (.assign .answer (.literal 0))

def storeCode (field : Field) : Code :=
  .branch (guardCode field) (.store (addressCode field) (.register .value)) .skip

theorem offset_value {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (field : Field) (hc : cap<2^width) (hw : 5<2^width) :
    (evaluate (environment width start cap initialized live) state (offsetCode field)).1=word width (offset cap field) := by
  have hcap:=word_value width cap hc
  have htwo:=word_value width 2 (by omega)
  have hthree:=word_value width 3 (by omega)
  cases field <;> simp only [offsetCode,offset,evaluate,environment,contextGet,hcap,htwo,hthree]

theorem span_value {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (field : Field) (hc : cap<2^width) (hw : 5<2^width) :
    (evaluate (environment width start cap initialized live) state (spanCode field)).1=word width (span cap field) := by
  have hcap:=word_value width cap hc
  have hfour:=word_value width 4 (by omega)
  cases field <;> simp only [spanCode,span,evaluate,environment,contextGet,hcap,hfour]

theorem address_value {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (field : Field) (hf : start+7*cap<2^width) (hw : 5<2^width) (hi : state.packet.query.val<span cap field) :
    (evaluate (environment width start cap initialized live) state (addressCode field)).1=
      word width (start+offset cap field+state.packet.query.val) := by
  have he:=WordHashHeapFields.field_end cap field
  have hs:=word_value width start (by omega)
  have ho:=word_value width (offset cap field) (by omega)
  have hp:=word_value width (start+offset cap field) (by omega)
  have hv:=offset_value start cap initialized live state field (by omega) hw
  simp only [addressCode,evaluate,hv,contextGet,WordHashScalarLanguage.get]
  change word width ((word width ((word width start).val+(word width (offset cap field)).val)).val+state.packet.query.val)=_
  rw [hs,ho,hp]

theorem guard_value {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (field : Field) (hf : start+7*cap<2^width) (hw : 5<2^width) :
    (test (environment width start cap initialized live) state (guardCode field)).1=decide (state.packet.query.val<span cap field) := by
  have he:=WordHashHeapFields.field_end cap field
  have hv:=span_value start cap initialized live state field (by omega) hw
  have hs:=word_value width (span cap field) (by omega)
  simp only [guardCode,test,evaluate,hv,hs,WordHashScalarLanguage.get]

theorem read_refinement {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (field : Field) (hf : start+7*cap<2^width) (hw : 5<2^width) :
    (run (environment width start cap initialized live) (readCode field) state).1=
      {state with packet:={state.packet with answer:=WordHashHeapFields.read state.memory start cap field state.packet.query.val}} := by
  have hg:=guard_value start cap initialized live state field hf hw
  by_cases hi : state.packet.query.val<span cap field
  · have ht : (test (environment width start cap initialized live) state (guardCode field)).1=true := by rw [hg];simp only [hi,decide_true]
    have ha:=address_value start cap initialized live state field hf hw hi
    simp only [readCode,run,ht,ite_true,evaluate,ha,WordHashScalarLanguage.put,WordHashHeapFields.read,ite_eq_left hi]
  · have ht : (test (environment width start cap initialized live) state (guardCode field)).1=false := by rw [hg];simp only [hi,decide_false]
    simp only [readCode,run,ht,Bool.false_eq_true,ite_false,evaluate,WordHashScalarLanguage.put,
      WordHashHeapFields.read,ite_eq_right hi]

theorem store_refinement {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (field : Field) (hf : start+7*cap<2^width) (hw : 5<2^width) :
    (run (environment width start cap initialized live) (storeCode field) state).1=
      {state with memory:=WordHashHeapFields.store state.memory start cap field state.packet.query.val state.packet.value} := by
  have hg:=guard_value start cap initialized live state field hf hw
  by_cases hi : state.packet.query.val<span cap field
  · have ht : (test (environment width start cap initialized live) state (guardCode field)).1=true := by rw [hg];simp only [hi,decide_true]
    have ha:=address_value start cap initialized live state field hf hw hi
    simp only [storeCode,run,ht,ite_true,evaluate,ha,WordHashScalarLanguage.get,WordHashHeapFields.store,ite_eq_left hi]
  · have ht : (test (environment width start cap initialized live) state (guardCode field)).1=false := by rw [hg];simp only [hi,decide_false]
    simp only [storeCode,run,ht,Bool.false_eq_true,ite_false,WordHashHeapFields.store,ite_eq_right hi]

theorem read_work {width : Nat} (context : Context width) (state : Machine width) (field : Field) :
    (run context (readCode field) state).2≤15 := by
  exact Nat.le_trans (work_bound context (readCode field) state) (by cases field <;> decide)

theorem store_work {width : Nat} (context : Context width) (state : Machine width) (field : Field) :
    (run context (storeCode field) state).2≤15 := by
  exact Nat.le_trans (work_bound context (storeCode field) state) (by cases field <;> decide)

end DynamicLexBFS.WordHashWordFields

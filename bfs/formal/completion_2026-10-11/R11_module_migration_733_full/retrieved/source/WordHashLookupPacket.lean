module
public import WordHashLookupMachineMetrics

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashLookupPacket
open WordHashLinkedLookup WordHashLookupMachine

abbrev Word (width : Nat) := Fin (2^width)

structure Packet (width : Nat) where
  pc : Word width
  fuel : Word width
  cursor : Word width
  query : Word width
  nodeTag : Word width
  key : Word width
  value : Word width
  next : Word width
  answerTag : Word width
  answer : Word width

def word (width value : Nat) : Word width :=
  ⟨value%(2^width),Nat.mod_lt _ (Nat.two_pow_pos width)⟩

theorem word_value (width value : Nat) (hb : value<2^width) : (word width value).val=value := Nat.mod_eq_of_lt hb

def pc (code : Nat) : PC :=
  if code=0 then .fuel else if code=1 then .null else if code=2 then .load else
    if code=3 then .compare else if code=4 then .value else if code=5 then .next else .done

def encode (width : Nat) (state : Registers) : Packet width :=
  ⟨word width (WordHashLookupMachineMetrics.pcWord state.pc),word width state.fuel,
   word width state.cursor,word width state.query,word width (if state.node.isSome then 1 else 0),
   word width ((state.node.map Node.key).getD 0),word width ((state.node.map Node.value).getD 0),
   word width ((state.node.map Node.next).getD 0),word width (if state.answer.isSome then 1 else 0),
   word width (state.answer.getD 0)⟩

def decode {width : Nat} (state : Packet width) : Registers :=
  ⟨pc state.pc.val,state.fuel.val,state.cursor.val,state.query.val,
   if state.nodeTag.val=0 then none else some ⟨state.key.val,state.value.val,state.next.val⟩,
   if state.answerTag.val=0 then none else some state.answer.val⟩

theorem decode_fits (width : Nat) (state : Packet width) : Fits width (decode state) := by
  refine ⟨state.fuel.isLt,state.cursor.isLt,state.query.isLt,?_,?_⟩
  · intro node hs
    dsimp only [decode] at hs
    split at hs
    · cases hs
    · have he := Option.some.inj hs;subst node
      exact ⟨state.key.isLt,state.value.isLt,state.next.isLt⟩
  · intro value hs
    dsimp only [decode] at hs
    split at hs
    · cases hs
    · have he := Option.some.inj hs;subst value;exact state.answer.isLt

theorem decode_encode (width : Nat) (state : Registers) (hw : 7<2^width) (hs : Fits width state) :
    decode (encode width state)=state := by
  have hzero : 0<2^width := by omega
  have hone : 1<2^width := by omega
  have htwo : 2<2^width := by omega
  have hthree : 3<2^width := by omega
  have hfour : 4<2^width := by omega
  have hfive : 5<2^width := by omega
  have hsix : 6<2^width := by omega
  rcases hs with ⟨hf,hc,hq,hn,ha⟩
  cases state with
  | mk control fuel cursor query stored answer =>
    cases hm : stored with
    | none =>
      cases hr : answer with
      | none =>
        cases control <;> simp [encode,decode,word_value,WordHashLookupMachineMetrics.pcWord,pc,
          hf,hc,hq,hzero,hone,htwo,hthree,hfour,hfive,hsix]
      | some value =>
        have hv := ha value hr
        cases control <;> simp [encode,decode,word_value,WordHashLookupMachineMetrics.pcWord,pc,
          hf,hc,hq,hv,hzero,hone,htwo,hthree,hfour,hfive,hsix]
    | some node =>
      obtain ⟨hk,hv,ht⟩ := hn node hm
      cases node with
      | mk key value next =>
        cases hr : answer with
        | none =>
          cases control <;> simp [encode,decode,word_value,WordHashLookupMachineMetrics.pcWord,pc,
            hf,hc,hq,hk,hv,ht,hzero,hone,htwo,hthree,hfour,hfive,hsix]
        | some returned =>
          have hv' := ha returned hr
          cases control <;> simp [encode,decode,word_value,WordHashLookupMachineMetrics.pcWord,pc,
            hf,hc,hq,hk,hv,ht,hv',hzero,hone,htwo,hthree,hfour,hfive,hsix]

def step {width : Nat} (heap : Heap) (state : Packet width) : Packet width :=
  encode width (WordHashLookupMachine.step heap (decode state))

theorem step_refinement (width : Nat) (heap : Heap) (state : Packet width)
    (hw : 7<2^width) (hh : HeapFits width heap) :
    decode (step heap state)=WordHashLookupMachine.step heap (decode state) :=
  decode_encode width _ hw (WordHashLookupMachine.step_fits width heap (decode state) hh (decode_fits width state))

end DynamicLexBFS.WordHashLookupPacket

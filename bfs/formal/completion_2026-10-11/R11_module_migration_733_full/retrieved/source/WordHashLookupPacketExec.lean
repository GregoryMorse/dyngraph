module
public import WordHashLookupPacketRun

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashLookupPacketExec
open WordHashLookupPacket WordHashLookupMachine

structure Record (width : Nat) where
  key : Word width
  value : Word width
  next : Word width

abbrev Heap (width : Nat) := Word width → Option (Record width)

def heapView {width : Nat} (heap : Heap width) : WordHashLinkedLookup.Heap :=
  fun address => (heap (word width address)).map (fun node => ⟨node.key.val,node.value.val,node.next.val⟩)

def step {width : Nat} (heap : Heap width) (state : Packet width) : Packet width :=
  match pc state.pc.val with
  | .done => state
  | .fuel => if state.fuel.val=0 then {state with pc:=word width 6} else {state with pc:=word width 1}
  | .null => if state.cursor.val=0 then {state with pc:=word width 6} else {state with pc:=word width 2}
  | .load =>
      match heap state.cursor with
      | none => {state with pc:=word width 6,nodeTag:=word width 0}
      | some node => {state with pc:=word width 3,nodeTag:=word width 1,key:=node.key,value:=node.value,next:=node.next}
  | .compare =>
      if state.nodeTag.val=0 then {state with pc:=word width 6}
      else if state.key.val=state.query.val then {state with pc:=word width 4} else {state with pc:=word width 5}
  | .value =>
      if state.nodeTag.val=0 then {state with pc:=word width 6,answerTag:=word width 0}
      else {state with pc:=word width 6,answerTag:=word width 1,answer:=state.value}
  | .next =>
      if state.nodeTag.val=0 then {state with pc:=word width 6}
      else {state with pc:=word width 0,fuel:=word width (state.fuel.val-1),cursor:=state.next,nodeTag:=word width 0}

theorem heap_fits (width : Nat) (heap : Heap width) : HeapFits width (heapView heap) := by
  intro address node hs
  cases hh : heap (word width address) with
  | none => simp only [heapView,hh,Option.map_none] at hs;cases hs
  | some stored =>
    simp only [heapView,hh,Option.map_some] at hs
    have he := Option.some.inj hs;subst node
    exact ⟨stored.key.isLt,stored.value.isLt,stored.next.isLt⟩

theorem cursor_word (width : Nat) (cursor : Word width) : word width cursor.val=cursor := by
  apply Fin.ext
  exact word_value width cursor.val cursor.isLt

theorem step_refinement (width : Nat) (heap : Heap width) (state : Packet width) (hw : 7<2^width) :
    decode (step heap state)=WordHashLookupMachine.step (heapView heap) (decode state) := by
  have hzero : 0<2^width := by omega
  have hone : 1<2^width := by omega
  have htwo : 2<2^width := by omega
  have hthree : 3<2^width := by omega
  have hfour : 4<2^width := by omega
  have hfive : 5<2^width := by omega
  have hsix : 6<2^width := by omega
  have hpred : state.fuel.val-1<2^width := by have h := state.fuel.isLt;omega
  have hd : (decode state).pc=pc state.pc.val := rfl
  cases hp : pc state.pc.val <;> simp only [WordHashLookupMachine.step,hd,hp]
  case done => simp only [step,hp]
  case fuel =>
    simp only [step,hp]
    by_cases hf : state.fuel.val=0
    · simp [decode,hf,pc,word_value,hsix]
    · simp [decode,hf,pc,word_value,hone]
  case null =>
    simp only [step,hp]
    by_cases hc : state.cursor.val=0
    · simp [decode,hc,pc,word_value,hsix]
    · simp [decode,hc,pc,word_value,htwo]
  case load =>
    simp only [step,hp]
    cases hh : heap state.cursor with
    | none | some node =>
      simp [hh,decode,heapView,cursor_word,
        pc,word_value,hzero,hone,hthree,hsix]
  case compare =>
    simp only [step,hp]
    by_cases hn : state.nodeTag.val=0
    · simp [hn,decode,pc,word_value,hsix]
    · by_cases he : state.key.val=state.query.val
      · simp [hn,he,decode,pc,word_value,hfour]
      · simp [hn,he,decode,pc,word_value,hfive]
  case value =>
    simp only [step,hp]
    by_cases hn : state.nodeTag.val=0
    · simp [hn,decode,pc,word_value,hzero,hsix]
    · simp [hn,decode,pc,word_value,hone,hsix]
  case next =>
    simp only [step,hp]
    by_cases hn : state.nodeTag.val=0
    · simp [hn,decode,pc,word_value,hsix]
    · simp [hn,decode,pc,word_value,hzero,hpred]

def run {width : Nat} : Nat → Heap width → Packet width → Packet width
  | 0,_,state => state
  | budget+1,heap,state =>
      if pc state.pc.val=.done then state else run budget heap (step heap state)

def states {width : Nat} : Nat → Heap width → Packet width → List (Packet width)
  | 0,_,state => [state]
  | budget+1,heap,state =>
      if pc state.pc.val=.done then [state] else state::states budget heap (step heap state)

theorem refinement (width budget : Nat) (heap : Heap width) (state : Packet width) (hw : 7<2^width) :
    decode (run budget heap state)=WordHashLookupMachine.run budget (heapView heap) (decode state) := by
  induction budget generalizing state with
  | zero => rfl
  | succ budget ih =>
    by_cases hd : pc state.pc.val=.done
    · simp only [run,decode,WordHashLookupMachine.run,hd,ite_true]
    · change decode (if pc state.pc.val=.done then state else run budget heap (step heap state))=
        (if pc state.pc.val=.done then decode state else WordHashLookupMachine.run budget (heapView heap)
          (WordHashLookupMachine.step (heapView heap) (decode state)))
      simp only [hd,ite_false,ih,step_refinement width heap state hw]

theorem states_refinement (width budget : Nat) (heap : Heap width) (state : Packet width) (hw : 7<2^width) :
    (states budget heap state).map decode=WordHashLookupMachine.states budget (heapView heap) (decode state) := by
  induction budget generalizing state with
  | zero => rfl
  | succ budget ih =>
    by_cases hd : pc state.pc.val=.done
    · simp only [states,decode,WordHashLookupMachine.states,hd,ite_true,List.map_cons,List.map_nil]
    · change (if pc state.pc.val=.done then [state] else state::states budget heap (step heap state)).map decode=
        (if pc state.pc.val=.done then [decode state] else decode state::WordHashLookupMachine.states budget
          (heapView heap) (WordHashLookupMachine.step (heapView heap) (decode state)))
      simp only [hd,ite_false,List.map_cons,ih,step_refinement width heap state hw]

theorem result (width : Nat) (heap : Heap width) (fuel address query : Word width) (hw : 7<2^width) :
    let packet := run (5*fuel.val+1) heap (encode width (initial fuel.val address.val query.val))
    (decode packet).answer=WordHashLinkedLookup.exec fuel.val (heapView heap) address.val query.val ∧
      (decode packet).pc=.done := by
  have hs : Fits width (initial fuel.val address.val query.val) :=
    ⟨fuel.isLt,address.isLt,query.isLt,(by intro node he;cases he),(by intro value he;cases he)⟩
  dsimp only
  rw [refinement width _ heap _ hw,decode_encode width _ hw hs]
  exact WordHashLookupMachine.result (heapView heap) address.val query.val fuel.val

theorem length_bound (width : Nat) (heap : Heap width) (fuel address query : Word width)
    (records : List WordHashBucketLookup.Entry) (hw : 7<2^width)
    (hc : WordHashLinkedLookup.Chain (heapView heap) address.val records) (hf : records.length≤fuel.val) :
    (states (5*fuel.val+1) heap (encode width (initial fuel.val address.val query.val))).length≤
      5*WordHashBucketLookup.examined records query.val+3 := by
  have hs : Fits width (initial fuel.val address.val query.val) :=
    ⟨fuel.isLt,address.isLt,query.isLt,(by intro node he;cases he),(by intro value he;cases he)⟩
  have h := congrArg List.length (states_refinement width (5*fuel.val+1) heap
    (encode width (initial fuel.val address.val query.val)) hw)
  rw [List.length_map,decode_encode width _ hw hs] at h
  rw [h]
  exact WordHashLookupMachineMetrics.length_bound (heapView heap) address.val records query.val fuel.val hc hf

end DynamicLexBFS.WordHashLookupPacketExec

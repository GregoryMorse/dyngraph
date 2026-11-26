module
public import WordHashLinkedLookup

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashLookupMachine
open WordHashBucketLookup WordHashLinkedLookup

inductive PC where
  | fuel | null | load | compare | value | next | done
  deriving DecidableEq

structure Registers where
  pc : PC
  fuel : Nat
  cursor : Nat
  query : Nat
  node : Option Node
  answer : Option Nat

def initial (fuel address query : Nat) : Registers := ⟨.fuel,fuel,address,query,none,none⟩

def step (heap : Heap) (state : Registers) : Registers :=
  match state.pc with
  | .done => state
  | .fuel => if state.fuel=0 then {state with pc:=.done} else {state with pc:=.null}
  | .null => if state.cursor=0 then {state with pc:=.done} else {state with pc:=.load}
  | .load =>
      match heap state.cursor with
      | none => {state with pc:=.done,node:=none}
      | some node => {state with pc:=.compare,node:=some node}
  | .compare =>
      match state.node with
      | none => {state with pc:=.done}
      | some node => if node.key=state.query then {state with pc:=.value} else {state with pc:=.next}
  | .value => {state with pc:=.done,answer:=state.node.map Node.value}
  | .next =>
      match state.node with
      | none => {state with pc:=.done}
      | some node => ⟨.fuel,state.fuel-1,node.next,state.query,none,state.answer⟩

def run : Nat → Heap → Registers → Registers
  | 0,_,state => state
  | budget+1,heap,state => if state.pc=.done then state else run budget heap (step heap state)

def states : Nat → Heap → Registers → List Registers
  | 0,_,state => [state]
  | budget+1,heap,state => if state.pc=.done then [state] else state::states budget heap (step heap state)

theorem run_done (budget : Nat) (heap : Heap) (state : Registers) (hd : state.pc=.done) : run budget heap state=state := by
  cases budget <;> simp only [run,hd,ite_true]

theorem run_add (first second : Nat) (heap : Heap) (state : Registers) :
    run (first+second) heap state=run second heap (run first heap state) := by
  induction first generalizing state with
  | zero => simp only [Nat.zero_add,run]
  | succ first ih =>
    by_cases hd : state.pc=.done
    · rw [run_done (first+1+second) heap state hd,run_done (first+1) heap state hd,run_done second heap state hd]
    · simp only [Nat.succ_add,run,hd,ite_false,ih]

theorem result (heap : Heap) (address query fuel : Nat) :
    (run (5*fuel+1) heap (initial fuel address query)).answer=WordHashLinkedLookup.exec fuel heap address query ∧
      (run (5*fuel+1) heap (initial fuel address query)).pc=.done := by
  induction fuel generalizing address with
  | zero => simp [run,initial,step,WordHashLinkedLookup.exec]
  | succ fuel ih =>
    have hbudget : 5*(fuel+1)+1=5+(5*fuel+1) := by omega
    rw [hbudget,run_add]
    by_cases ha : address=0
    · subst address
      simp [run,initial,step,WordHashLinkedLookup.exec]
    · cases hh : heap address with
      | none => simp [run,initial,step,WordHashLinkedLookup.exec,ha,hh]
      | some node =>
        by_cases he : node.key=query
        · simp [run,initial,step,WordHashLinkedLookup.exec,ha,hh,he]
        · have hblock : run 5 heap (initial (fuel+1) address query)=initial fuel node.next query := by
            simp [run,initial,step,ha,hh,he]
          rw [hblock]
          simpa only [WordHashLinkedLookup.exec,ha,hh,he,ite_false] using ih node.next

def Fits (width : Nat) (state : Registers) : Prop :=
  state.fuel<2^width ∧ state.cursor<2^width ∧ state.query<2^width ∧
    (∀ node,state.node=some node → node.key<2^width ∧ node.value<2^width ∧ node.next<2^width) ∧
    (∀ value,state.answer=some value → value<2^width)

def HeapFits (width : Nat) (heap : Heap) : Prop :=
  ∀ address node,heap address=some node → node.key<2^width ∧ node.value<2^width ∧ node.next<2^width

theorem step_fits (width : Nat) (heap : Heap) (state : Registers)
    (hh : HeapFits width heap) (hs : Fits width state) : Fits width (step heap state) := by
  rcases hs with ⟨hf,hc,hq,hn,ha⟩
  have hold : Fits width state := ⟨hf,hc,hq,hn,ha⟩
  cases hp : state.pc with
  | done => simpa only [step,hp] using hold
  | fuel | null => simp only [step,hp];split <;> exact ⟨hf,hc,hq,hn,ha⟩
  | load =>
    cases hm : heap state.cursor with
    | none =>
      simp only [step,hp,hm,Fits]
      refine ⟨hf,hc,hq,?_,ha⟩
      intro node he;cases he
    | some node =>
      simp only [step,hp,hm,Fits]
      refine ⟨hf,hc,hq,?_,ha⟩
      intro other he;cases he;exact hh state.cursor node hm
  | compare =>
    cases hm : state.node with
    | none => simp only [step,hp,hm];simpa only [Fits,hm] using hold
    | some node => simp only [step,hp,hm];split <;> simpa only [Fits,hm] using hold
  | value =>
    simp only [step,hp,Fits]
    refine ⟨hf,hc,hq,hn,?_⟩
    intro value he
    cases hm : state.node with
    | none => simp only [hm,Option.map_none] at he;cases he
    | some node =>
      simp only [hm,Option.map_some] at he
      have hv := Option.some.inj he
      rw [←hv]
      exact (hn node hm).2.1
  | next =>
    cases hm : state.node with
    | none => simp only [step,hp,hm];simpa only [Fits,hm] using hold
    | some node =>
      simp only [step,hp,hm,Fits]
      refine ⟨?_,(hn node hm).2.2,hq,?_,ha⟩
      · omega
      · intro other he;cases he

theorem states_fit (width budget : Nat) (heap : Heap) (state : Registers)
    (hh : HeapFits width heap) (hs : Fits width state) :
    ∀ middle,middle∈states budget heap state → Fits width middle := by
  induction budget generalizing state with
  | zero => intro middle hm;have he : middle=state := List.mem_singleton.mp hm;exact he ▸ hs
  | succ budget ih =>
    by_cases hd : state.pc=.done
    · simp only [states,hd,ite_true];intro middle hm;have he : middle=state := List.mem_singleton.mp hm;exact he ▸ hs
    · simp only [states,hd,ite_false]
      intro middle hm
      rcases List.mem_cons.mp hm with he | ht
      · exact he ▸ hs
      · exact ih (step heap state) (step_fits width heap state hh hs) middle ht

end DynamicLexBFS.WordHashLookupMachine

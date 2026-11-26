module
public import SparseAccessProgram

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.SparseAccessTrace
open SparseIntervalPool SparseAccessProgram
variable {β : Type}

inductive Event where
  | head (value : Nat)
  | capacity (value : Nat)
  | live (key : Nat) (value : Bool)
  | range (key : Nat) (value : Option Range)
  | endpoint (key : Nat) (value : Option Nat)
  | write (action : SparseMetadataWriteProgram.Write)
  | equal (left right : Nat) (value : Bool)
  | successor (input output : Nat)
  | predecessor (input output : Nat)
  | control
  | pack

def step (state : State) : Event → State
  | .write action => SparseMetadataWriteProgram.apply state action
  | _ => state

def trace : Program β → State → List Event
  | .ret _,_ => []
  | .head cont,state => .head state.first::trace (cont state.first) state
  | .capacity cont,state => .capacity state.capacity::trace (cont state.capacity) state
  | .live key cont,state => .live key (state.live key)::trace (cont (state.live key)) state
  | .range key cont,state => .range key (state.ranges key)::trace (cont (state.ranges key)) state
  | .endpoint key cont,state => .endpoint key (state.ends key)::trace (cont (state.ends key)) state
  | .write action cont,state => .write action::trace cont (SparseMetadataWriteProgram.apply state action)
  | .equal left right yes no,state =>
      if left=right then .equal left right true::trace yes state
      else .equal left right false::trace no state
  | .successor value cont,state => .successor value (value+1)::trace (cont (value+1)) state
  | .predecessor value cont,state => .predecessor value (value-1)::trace (cont (value-1)) state
  | .control cont,state => .control::trace cont state
  | .pack cont,state => .pack::trace cont state

def execute : State → List Event → State
  | state,[] => state
  | state,event::rest => execute (step state event) rest

def states : State → List Event → List State
  | state,[] => [state]
  | state,event::rest => state::states (step state event) rest

def Correct (state : State) : Event → Prop
  | .head value => value=state.first
  | .capacity value => value=state.capacity
  | .live key value => value=state.live key
  | .range key value => value=state.ranges key
  | .endpoint key value => value=state.ends key
  | .equal left right value => value=decide (left=right)
  | .successor input output => output=input+1
  | .predecessor input output => output=input-1
  | .write _ | .control | .pack => True

def Faithful : State → List Event → Prop
  | _,[] => True
  | state,event::rest => Correct state event ∧ Faithful (step state event) rest

theorem replay (program : Program β) (state : State) :
    execute state (trace program state)=(run program state).2.1 := by
  induction program generalizing state with
  | equal left right yes no ihy ihn =>
      by_cases h : left=right
      · simp only [trace,run,ite_eq_left h,execute,step,ihy]
      · simp only [trace,run,ite_eq_right h,execute,step,ihn]
  | live key next ih =>
      cases h : state.live key
      · simp only [trace,run,h,execute,step,ih false]
      · simp only [trace,run,h,execute,step,ih true]
  | _ => simp_all only [trace,run,execute,step]

theorem length (program : Program β) (state : State) :
    (trace program state).length=(run program state).2.2 := by
  induction program generalizing state with
  | equal left right yes no ihy ihn =>
      by_cases h : left=right
      · simp only [trace,run,ite_eq_left h,List.length_cons,ihy]
      · simp only [trace,run,ite_eq_right h,List.length_cons,ihn]
  | live key next ih =>
      cases h : state.live key
      · simp only [trace,run,h,List.length_cons,ih false]
      · simp only [trace,run,h,List.length_cons,ih true]
  | _ => simp_all only [trace,run,List.length_nil,List.length_cons]

theorem faithful (program : Program β) (state : State) : Faithful state (trace program state) := by
  induction program generalizing state with
  | equal left right yes no ihy ihn =>
      by_cases h : left=right
      · simp only [trace,ite_eq_left h,Faithful,Correct,decide_eq_true h,step]
        exact ⟨True.intro,ihy state⟩
      · simp only [trace,ite_eq_right h,Faithful,Correct,decide_eq_false h,step]
        exact ⟨True.intro,ihn state⟩
  | live key next ih =>
      cases h : state.live key
      · exact ⟨rfl,by simpa only [h,step] using ih false state⟩
      · exact ⟨rfl,by simpa only [h,step] using ih true state⟩
  | _ => simp_all only [trace,Faithful,Correct,step,and_self]

theorem discard (program : Program β) (state : State) :
    trace (SparseAccessProgram.bind program (fun _ => .ret ())) state=trace program state := by
  induction program generalizing state with
  | equal left right yes no ihy ihn =>
    by_cases h : left=right
    · simp only [SparseAccessProgram.bind,trace,ite_eq_left h,ihy]
    · simp only [SparseAccessProgram.bind,trace,ite_eq_right h,ihn]
  | live key next ih =>
    simp only [SparseAccessProgram.bind,trace,ih]
  | _ => simp_all only [SparseAccessProgram.bind,trace]

end DynamicLexBFS.SparseAccessTrace

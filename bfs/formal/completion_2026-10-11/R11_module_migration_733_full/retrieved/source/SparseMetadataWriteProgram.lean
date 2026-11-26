module
public import SparseIntervalPool

@[expose] public section


set_option autoImplicit false

/-! Proof-side write sequences expose individual metadata writes of the
    executed allocator. They do not add trace allocation to the runtime.
    Reads, control and arithmetic instruction accounting are separate. -/
namespace DynamicLexBFS.SparseMetadataWriteProgram
open SparseIntervalPool

inductive Write where
  | capacity (value : Nat)
  | first (value : Nat)
  | live (key : Nat) (value : Bool)
  | range (key : Nat) (value : Option Range)
  | endpoint (key : Nat) (value : Option Nat)

def apply (state : State) : Write → State
  | .capacity value => {state with capacity:=value}
  | .first value => {state with first:=value}
  | .live key value => {state with live:=set state.live key value}
  | .range key value => {state with ranges:=set state.ranges key value}
  | .endpoint key value => {state with ends:=set state.ends key value}

def execute : State → List Write → State
  | state,[] => state
  | state,write::rest => execute (apply state write) rest

def states : State → List Write → List State
  | state,[] => [state]
  | state,write::rest => state::states (apply state write) rest

theorem execute_append (state : State) (first rest : List Write) :
    execute state (first++rest)=execute (execute state first) rest := by
  induction first generalizing state with
  | nil => rfl
  | cons write tail ih => exact ih (apply state write)

def modify (state : State) (key : Nat) (f : Range → Range) : List Write :=
  if key=0 then [] else
    match state.ranges key with
    | none => []
    | some range => [.range key (some (f range))]

theorem modify_result (state : State) (key : Nat) (f : Range → Range) :
    execute state (modify state key f)=(SparseIntervalPool.modify state key f).1 := by
  by_cases hz : key=0
  · simp only [modify,SparseIntervalPool.modify,ite_eq_left hz,execute]
  · cases hr : state.ranges key <;> simp only [modify,SparseIntervalPool.modify,ite_eq_right hz,hr,execute,apply]

def unlink (state : State) (key : Nat) (range : Range) : List Write :=
  let left := SparseIntervalPool.modify state range.previous (fun node => {node with following:=range.following})
  modify state range.previous (fun node => {node with following:=range.following})++
    modify left.1 range.following (fun node => {node with previous:=range.previous})++
    [.first (if range.previous=0 then range.following else state.first),.range key none,.endpoint range.upper none]

theorem unlink_result (state : State) (key : Nat) (range : Range) :
    execute state (unlink state key range)=(SparseIntervalPool.unlink state key range).1 := by
  simp only [unlink,execute_append,modify_result]
  rfl

def shift (state : State) (old new : Nat) (range : Range) : List Write :=
  let left := SparseIntervalPool.modify state range.previous (fun node => {node with following:=new})
  modify state range.previous (fun node => {node with following:=new})++
    modify left.1 range.following (fun node => {node with previous:=new})++
    [.first (if range.previous=0 then new else state.first),.range old none,.range new (some range),.endpoint range.upper (some new)]

theorem shift_result (state : State) (old new : Nat) (range : Range) :
    execute state (shift state old new range)=(SparseIntervalPool.shift state old new range).1 := by
  simp only [shift,execute_append,modify_result]
  rfl

def allocate (state : State) : List Write :=
  if state.first=0 then [.capacity (state.capacity+1),.live (state.capacity+1) true] else
    match state.ranges state.first with
    | none => []
    | some range =>
      (if state.first=range.upper then unlink state state.first range
        else shift state state.first (state.first+1) range)++[.live state.first true]

theorem allocate_result (state : State) :
    execute state (allocate state)=(SparseIntervalPool.allocate state).state := by
  by_cases hz : state.first=0
  · simp only [allocate,SparseIntervalPool.allocate,ite_eq_left hz,execute,apply]
  · cases hr : state.ranges state.first with
    | none => simp only [allocate,SparseIntervalPool.allocate,ite_eq_right hz,hr,execute]
    | some range =>
      by_cases he : state.first=range.upper
      · simp only [allocate,SparseIntervalPool.allocate,ite_eq_right hz,hr,ite_eq_left he,execute_append,unlink_result]
        rfl
      · simp only [allocate,SparseIntervalPool.allocate,ite_eq_right hz,hr,ite_eq_right he,execute_append,shift_result]
        rfl

theorem modify_length (state : State) (key : Nat) (f : Range → Range) : (modify state key f).length≤1 := by
  by_cases hz : key=0
  · simp only [modify,ite_eq_left hz,List.length_nil];omega
  · cases hr : state.ranges key <;> simp only [modify,ite_eq_right hz,hr,List.length_cons,List.length_nil] <;> omega

theorem unlink_length (state : State) (key : Nat) (range : Range) : (unlink state key range).length≤5 := by
  have hl := modify_length state range.previous (fun node => {node with following:=range.following})
  have hr := modify_length (SparseIntervalPool.modify state range.previous (fun node => {node with following:=range.following})).1
    range.following (fun node => {node with previous:=range.previous})
  simp only [unlink,List.length_append,List.length_cons,List.length_nil]
  omega

theorem shift_length (state : State) (old new : Nat) (range : Range) : (shift state old new range).length≤6 := by
  have hl := modify_length state range.previous (fun node => {node with following:=new})
  have hr := modify_length (SparseIntervalPool.modify state range.previous (fun node => {node with following:=new})).1
    range.following (fun node => {node with previous:=new})
  simp only [shift,List.length_append,List.length_cons,List.length_nil]
  omega

theorem allocate_length (state : State) : (allocate state).length≤7 := by
  by_cases hz : state.first=0
  · simp only [allocate,ite_eq_left hz,List.length_cons,List.length_nil];omega
  · cases hr : state.ranges state.first with
    | none => simp only [allocate,ite_eq_right hz,hr,List.length_nil];omega
    | some range =>
      by_cases he : state.first=range.upper
      · have h := unlink_length state state.first range
        simp only [allocate,ite_eq_right hz,hr,ite_eq_left he,List.length_append,List.length_cons,List.length_nil];omega
      · have h := shift_length state state.first (state.first+1) range
        simp only [allocate,ite_eq_right hz,hr,ite_eq_right he,List.length_append,List.length_cons,List.length_nil];omega

end DynamicLexBFS.SparseMetadataWriteProgram

module
public import SparseMetadataWriteProgram

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.SparseAccessProgram
open SparseIntervalPool

inductive Program (β : Type) where
  | ret : β → Program β
  | head : (Nat → Program β) → Program β
  | capacity : (Nat → Program β) → Program β
  | live : Nat → (Bool → Program β) → Program β
  | range : Nat → (Option Range → Program β) → Program β
  | endpoint : Nat → (Option Nat → Program β) → Program β
  | write : SparseMetadataWriteProgram.Write → Program β → Program β
  | equal : Nat → Nat → Program β → Program β → Program β
  | successor : Nat → (Nat → Program β) → Program β
  | predecessor : Nat → (Nat → Program β) → Program β
  | control : Program β → Program β
  | pack : Program β → Program β

def run {β : Type} : Program β → State → β × State × Nat
  | .ret value,state => (value,state,0)
  | .head cont,state => let out := run (cont state.first) state; (out.1,out.2.1,out.2.2+1)
  | .capacity cont,state => let out := run (cont state.capacity) state; (out.1,out.2.1,out.2.2+1)
  | .live key cont,state => let out := run (cont (state.live key)) state; (out.1,out.2.1,out.2.2+1)
  | .range key cont,state => let out := run (cont (state.ranges key)) state; (out.1,out.2.1,out.2.2+1)
  | .endpoint key cont,state => let out := run (cont (state.ends key)) state; (out.1,out.2.1,out.2.2+1)
  | .write action cont,state =>
      let out := run cont (SparseMetadataWriteProgram.apply state action); (out.1,out.2.1,out.2.2+1)
  | .equal left right yes no,state =>
      if left=right then let out := run yes state; (out.1,out.2.1,out.2.2+1)
      else let out := run no state; (out.1,out.2.1,out.2.2+1)
  | .successor value cont,state => let out := run (cont (value+1)) state; (out.1,out.2.1,out.2.2+1)
  | .predecessor value cont,state => let out := run (cont (value-1)) state; (out.1,out.2.1,out.2.2+1)
  | .control cont,state => let out := run cont state; (out.1,out.2.1,out.2.2+1)
  | .pack cont,state => let out := run cont state; (out.1,out.2.1,out.2.2+1)

def bind {β γ : Type} (program : Program β) (cont : β → Program γ) : Program γ :=
  match program with
  | .ret value => cont value
  | .head next => .head (fun value => bind (next value) cont)
  | .capacity next => .capacity (fun value => bind (next value) cont)
  | .live key next => .live key (fun value => bind (next value) cont)
  | .range key next => .range key (fun value => bind (next value) cont)
  | .endpoint key next => .endpoint key (fun value => bind (next value) cont)
  | .write action next => .write action (bind next cont)
  | .equal left right yes no => .equal left right (bind yes cont) (bind no cont)
  | .successor value next => .successor value (fun out => bind (next out) cont)
  | .predecessor value next => .predecessor value (fun out => bind (next out) cont)
  | .control next => .control (bind next cont)
  | .pack next => .pack (bind next cont)

theorem run_bind {β γ : Type} (program : Program β) (cont : β → Program γ) (state : State) :
    run (bind program cont) state =
      let first := run program state
      let second := run (cont first.1) first.2.1
      (second.1,second.2.1,first.2.2+second.2.2) := by
  induction program generalizing state with
  | equal left right yes no ihy ihn =>
      by_cases h : left=right
      · simp only [bind,run,ite_eq_left h,ihy]; simp [Nat.add_assoc,Nat.add_comm]
      · simp only [bind,run,ite_eq_right h,ihn]; simp [Nat.add_assoc,Nat.add_comm]
  | live key next ih =>
      cases h : state.live key
      · simp only [bind,run,h,ih false]; simp [Nat.add_assoc,Nat.add_comm]
      · simp only [bind,run,h,ih true]; simp [Nat.add_assoc,Nat.add_comm]
  | _ => simp_all [bind,run,Nat.add_assoc,Nat.add_comm]

end DynamicLexBFS.SparseAccessProgram

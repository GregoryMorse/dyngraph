module
public import PaperPointerModel
public import CircularAppend
public import CircularRemove

@[expose] public section

/-! Closed pointer procedures for S01.model/S03.maintenance. Their first-order
code does not read the represented row or contain arbitrary callbacks. Store
and selected-field-count refinement allow the existing graph client to retain
its semantics; word budgets additionally pay for scalar/control work here. -/
namespace DynamicLexBFS.PaperPointerOps
open PaperPointerModel

def headAddress : Address := .fallback .head .arg

def clear : Code :=
  .step (.writeField .next .arg .none)
    (.step (.writeField .prev .arg .none) .done)

def append : Code :=
  .step (.readHead .head)
    (.testNone .head
      (.step (.writeField .next .arg (.pointer .arg))
        (.step (.writeField .prev .arg (.pointer .arg))
          (.step (.writeHead (.pointer .arg)) .done)))
      (.step (.readField .prev headAddress .prev)
        (.step (.writeField .next .arg (.cached .head))
          (.step (.writeField .prev .arg (.cached .prev))
            (.step (.writeField .next (.fallback .prev headAddress) (.pointer .arg))
              (.step (.writeField .prev headAddress (.pointer .arg)) .done))))))

def erase : Code :=
  .step (.readHead .head)
    (.testNone .head .done
      (.step (.readField .next headAddress .next)
        (.testEq (.cached .next) (.cached .head)
          (.step (.writeHead .none) clear)
          (.step (.readField .prev .arg .prev)
            (.step (.readField .next .arg .next)
              (.step (.writeField .next (.fallback .prev .arg) (.cached .next))
                (.step (.writeField .prev (.fallback .next .arg) (.cached .prev))
                  (.testEq (.cached .head) (.pointer .arg)
                    (.step (.writeHead (.cached .next)) clear) clear))))))))

variable {κ : Type} [DecidableEq κ]

def execute (code : Code) (v : κ) (state : CircularStore.State κ) : Result κ :=
  let out := code.run v (Frame.start state)
  ⟨out.frame,out.words+8,out.fields⟩

/-- Six scratch-word initializations, argument binding and entry control are
paid once per call. The heap is the existing mutable store, not a copy. -/
inductive CallExecutes (v : κ) (code : Code) (state : CircularStore.State κ) : Frame κ → Nat → Nat → Prop where
  | intro (final words fields)
      (steps : Executes v code (Frame.start state) final words fields) :
      CallExecutes v code state final (words+8) fields

theorem execute_words_le_budget (code : Code) (v : κ) (state : CircularStore.State κ) :
    (execute code v state).words ≤ code.budget+8 :=
  Nat.add_le_add_right (run_words_le_budget v code (Frame.start state)) 8

theorem clear_budget : clear.budget = 17 := by decide
theorem append_budget : append.budget = 67 := by decide
theorem erase_budget : erase.budget = 101 := by decide

theorem clear_refines (v : κ) (state : CircularStore.State κ) :
    legacy (execute clear v state) = CircularProgram.run (CircularProgram.clear v) state := by
  rfl

theorem append_refines (v : κ) (state : CircularStore.State κ) :
    legacy (execute append v state) = CircularProgram.run (CircularProgram.append v) state := by
  cases hh : state.head with
  | none =>
    simp [legacy,execute,append,Code.run,Action.execute,Frame.start,Vars.get,Vars.set,
      Address.eval,Value.eval,CircularProgram.append,CircularProgram.run,hh]
  | some h =>
    simp [legacy,execute,append,headAddress,Code.run,Action.execute,Frame.start,Vars.get,Vars.set,
      Address.eval,Value.eval,CircularProgram.append,CircularProgram.run,hh,
      CircularStore.readField]

theorem erase_refines (v : κ) (state : CircularStore.State κ) :
    legacy (execute erase v state) = CircularProgram.run (CircularProgram.erase v) state := by
  cases hh : state.head with
  | none =>
    simp [legacy,execute,erase,Code.run,Action.execute,Frame.start,Vars.get,Vars.set,
      CircularProgram.erase,CircularProgram.run,hh]
  | some h =>
    by_cases hs : state.heap.next h = some h
    · simp [legacy,execute,erase,clear,headAddress,Code.run,Action.execute,Frame.start,Vars.get,Vars.set,
        Address.eval,Value.eval,CircularProgram.erase,CircularProgram.clear,CircularProgram.run,
        CircularStore.readField,hh,hs]
    · by_cases he : h = v
      · subst v
        simp [legacy,execute,erase,clear,headAddress,Code.run,Action.execute,Frame.start,Vars.get,Vars.set,
          Address.eval,Value.eval,CircularProgram.erase,CircularProgram.clear,CircularProgram.run,
          CircularStore.readField,hh,hs]
      · simp [legacy,execute,erase,clear,headAddress,Code.run,Action.execute,Frame.start,Vars.get,Vars.set,
          Address.eval,Value.eval,CircularProgram.erase,CircularProgram.clear,CircularProgram.run,
          CircularStore.readField,hh,hs,he]

theorem clear_word_bound (v : κ) (state : CircularStore.State κ) :
    (execute clear v state).words ≤ 25 := by
  simpa only [clear_budget] using execute_words_le_budget clear v state

theorem append_word_bound (v : κ) (state : CircularStore.State κ) :
    (execute append v state).words ≤ 75 := by
  simpa only [append_budget] using execute_words_le_budget append v state

theorem erase_word_bound (v : κ) (state : CircularStore.State κ) :
    (execute erase v state).words ≤ 109 := by
  simpa only [erase_budget] using execute_words_le_budget erase v state

theorem append_correct_words (state : CircularStore.State κ) (xs : List κ) (v : κ)
    (hm : CircularStore.Model state xs) (hv : v ∉ xs) :
    CircularStore.Model (execute append v state).frame.store (xs ++ [v]) ∧
      (execute append v state).words ≤ 75 := by
  have hs := congrArg (fun out : Unit × CircularStore.State κ × Nat => out.2.1) (append_refines v state)
  change (execute append v state).frame.store = _ at hs
  refine ⟨?_,append_word_bound v state⟩
  rw [hs]
  exact (CircularAppend.correct_cost state xs v hm hv).1

theorem erase_correct_words (state : CircularStore.State κ) (v : κ) (pre post : List κ)
    (hm : CircularStore.Model state (pre ++ v :: post)) :
    CircularStore.Model (execute erase v state).frame.store (pre ++ post) ∧
      ((execute erase v state).frame.store.heap.next v = none ∧
        (execute erase v state).frame.store.heap.prev v = none) ∧
      (execute erase v state).words ≤ 109 := by
  have hs := congrArg (fun out : Unit × CircularStore.State κ × Nat => out.2.1) (erase_refines v state)
  change (execute erase v state).frame.store = _ at hs
  have h := CircularRemove.correct_cost state v pre post hm
  refine ⟨?_,?_,erase_word_bound v state⟩ <;> rw [hs]
  · exact h.1
  · exact h.2.1

theorem clear_charge_refines (state : CircularStore.State κ) (v : κ) :
    legacy (execute clear v state) = CircularProgram.run (CircularProgram.clear v) state ∧
      (execute clear v state).words ≤ 128 * (CircularProgram.run (CircularProgram.clear v) state).2.2 := by
  refine ⟨clear_refines v state,?_⟩
  have hw := clear_word_bound v state
  rw [CircularProgram.clear_run]
  change (execute clear v state).words ≤ 256
  omega

theorem append_charge_refines (state : CircularStore.State κ) (v : κ) :
    legacy (execute append v state) = CircularProgram.run (CircularProgram.append v) state ∧
      (execute append v state).words ≤ 128 * (CircularProgram.run (CircularProgram.append v) state).2.2 := by
  refine ⟨append_refines v state,?_⟩
  have hw := append_word_bound v state
  cases hh : state.head with
  | none =>
    rw [CircularProgram.append_empty_run state v hh]
    change (execute append v state).words ≤ 512
    omega
  | some h =>
    rw [CircularProgram.append_nonempty_run state h v hh]
    change (execute append v state).words ≤ 768
    omega

theorem erase_charge_refines (state : CircularStore.State κ) (v : κ) :
    legacy (execute erase v state) = CircularProgram.run (CircularProgram.erase v) state ∧
      (execute erase v state).words ≤ 128 * (CircularProgram.run (CircularProgram.erase v) state).2.2 := by
  refine ⟨erase_refines v state,?_⟩
  have hw := erase_word_bound v state
  cases hh : state.head with
  | none =>
    rw [CircularProgram.erase_empty_run state v hh]
    change (execute erase v state).words ≤ 128
    omega
  | some h =>
    by_cases hs : state.heap.next h = some h
    · rw [CircularProgram.erase_singleton_run state h v hh hs]
      change (execute erase v state).words ≤ 640
      omega
    · by_cases he : h = v
      · subst v
        rw [CircularProgram.erase_head_run state h hh hs]
        change (execute erase h state).words ≤ 1152
        omega
      · rw [CircularProgram.erase_other_run state h v hh hs he]
        change (execute erase v state).words ≤ 1024
        omega

theorem append_terminates (state : CircularStore.State κ) (v : κ) :
    CallExecutes v append state (execute append v state).frame
      (execute append v state).words (execute append v state).fields :=
  .intro _ _ _ (run_executes v append (Frame.start state))

theorem erase_terminates (state : CircularStore.State κ) (v : κ) :
    CallExecutes v erase state (execute erase v state).frame
      (execute erase v state).words (execute erase v state).fields :=
  .intro _ _ _ (run_executes v erase (Frame.start state))

end DynamicLexBFS.PaperPointerOps

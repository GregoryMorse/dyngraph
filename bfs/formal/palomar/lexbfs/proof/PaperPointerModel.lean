module
public import CircularProgram

@[expose] public section

/-! S01.model / S03.maintenance, for LEX:extra:child_index and
LEX:thm:complexity. A first-order pointer/record-RAM fragment: there are no
function-valued expressions or uncosted continuation callbacks. Handles are
atomic machine pointers; the finite Handle instance gives bounded identifiers.
Optional pointers occupy two words. Costs include field addressing, word
copies, tag/equality tests and control. They are model operation budgets, not
claims about a host interpreter, an ABI or machine-code instruction timing. -/
namespace DynamicLexBFS.PaperPointerModel

inductive Slot where
  | head | prev | next
  deriving DecidableEq

structure Vars (κ : Type) where
  head : Option κ
  prev : Option κ
  next : Option κ

def Vars.get {κ : Type} (vars : Vars κ) : Slot → Option κ
  | .head => vars.head
  | .prev => vars.prev
  | .next => vars.next

def Vars.set {κ : Type} (vars : Vars κ) : Slot → Option κ → Vars κ
  | .head, value => ⟨value,vars.prev,vars.next⟩
  | .prev, value => ⟨vars.head,value,vars.next⟩
  | .next, value => ⟨vars.head,vars.prev,value⟩

inductive Address where
  | arg
  | fallback : Slot → Address → Address

def Address.eval {κ : Type} (arg : κ) (vars : Vars κ) : Address → κ
  | .arg => arg
  | .fallback slot other => (vars.get slot).getD (other.eval arg vars)

/-- A default expression is paid even when its value is not selected. -/
def Address.words : Address → Nat
  | .arg => 1
  | .fallback _ other => other.words + 4

inductive Value where
  | none
  | pointer : Address → Value
  | cached : Slot → Value

def Value.eval {κ : Type} (arg : κ) (vars : Vars κ) : Value → Option κ
  | .none => Option.none
  | .pointer address => some (address.eval arg vars)
  | .cached slot => vars.get slot

def Value.words : Value → Nat
  | .none => 2
  | .pointer address => address.words + 2
  | .cached _ => 2

structure Frame (κ : Type) where
  store : CircularStore.State κ
  vars : Vars κ

def Frame.start {κ : Type} (store : CircularStore.State κ) : Frame κ :=
  ⟨store,⟨none,none,none⟩⟩

inductive Action where
  | readField : IndexedLinks.Field → Address → Slot → Action
  | writeField : IndexedLinks.Field → Address → Value → Action
  | readHead : Slot → Action
  | writeHead : Value → Action

def Action.execute {κ : Type} [DecidableEq κ] (arg : κ) (frame : Frame κ) : Action → Frame κ
  | .readField field address slot =>
      ⟨frame.store,frame.vars.set slot
        (CircularStore.readField frame.store.heap field (address.eval arg frame.vars))⟩
  | .writeField field address value =>
      ⟨⟨CircularStore.setField frame.store.heap field (address.eval arg frame.vars)
        (value.eval arg frame.vars),frame.store.head⟩,frame.vars⟩
  | .readHead slot => ⟨frame.store,frame.vars.set slot frame.store.head⟩
  | .writeHead value => ⟨⟨frame.store.heap,value.eval arg frame.vars⟩,frame.vars⟩

def Action.words : Action → Nat
  | .readField _ address _ => address.words + 6
  | .writeField _ address value => address.words + value.words + 4
  | .readHead _ => 4
  | .writeHead value => value.words + 2

inductive Code where
  | done
  | step : Action → Code → Code
  | testNone : Slot → Code → Code → Code
  | testEq : Value → Value → Code → Code → Code

structure Result (κ : Type) where
  frame : Frame κ
  words : Nat
  fields : Nat

def Code.run {κ : Type} [DecidableEq κ] (arg : κ) : Code → Frame κ → Result κ
  | .done, frame => ⟨frame,1,0⟩
  | .step action rest, frame =>
      let out := rest.run arg (action.execute arg frame)
      ⟨out.frame,out.words+action.words+1,out.fields+1⟩
  | .testNone slot yes no, frame =>
      let out := match frame.vars.get slot with
        | none => yes.run arg frame
        | some _ => no.run arg frame
      ⟨out.frame,out.words+3,out.fields⟩
  | .testEq left right yes no, frame =>
      let out := if left.eval arg frame.vars = right.eval arg frame.vars then
        yes.run arg frame else no.run arg frame
      ⟨out.frame,out.words+left.words+right.words+5,out.fields⟩

def Code.budget : Code → Nat
  | .done => 1
  | .step action rest => rest.budget + action.words + 1
  | .testNone _ yes no => max yes.budget no.budget + 3
  | .testEq left right yes no => max yes.budget no.budget + left.words + right.words + 5

/-- A costed big-step semantics independent of the executable evaluator. -/
inductive Executes {κ : Type} [DecidableEq κ] (arg : κ) : Code → Frame κ → Frame κ → Nat → Nat → Prop where
  | done (frame) : Executes arg .done frame frame 1 0
  | step (action rest frame final words fields)
      (tail : Executes arg rest (action.execute arg frame) final words fields) :
      Executes arg (.step action rest) frame final (words+action.words+1) (fields+1)
  | noneBranch (slot yes no frame final words fields)
      (test : frame.vars.get slot = none)
      (tail : Executes arg yes frame final words fields) :
      Executes arg (.testNone slot yes no) frame final (words+3) fields
  | someBranch (slot yes no frame final words fields value)
      (test : frame.vars.get slot = some value)
      (tail : Executes arg no frame final words fields) :
      Executes arg (.testNone slot yes no) frame final (words+3) fields
  | equalBranch (left right yes no frame final words fields)
      (test : left.eval arg frame.vars = right.eval arg frame.vars)
      (tail : Executes arg yes frame final words fields) :
      Executes arg (.testEq left right yes no) frame final (words+left.words+right.words+5) fields
  | differentBranch (left right yes no frame final words fields)
      (test : left.eval arg frame.vars ≠ right.eval arg frame.vars)
      (tail : Executes arg no frame final words fields) :
      Executes arg (.testEq left right yes no) frame final (words+left.words+right.words+5) fields

variable {κ : Type} [DecidableEq κ]

theorem run_executes (arg : κ) (code : Code) (frame : Frame κ) :
    Executes arg code frame (code.run arg frame).frame (code.run arg frame).words (code.run arg frame).fields := by
  induction code generalizing frame with
  | done => exact .done frame
  | step action rest ih => exact .step action rest frame _ _ _ (ih _)
  | testNone slot yes no ihy ihn =>
    cases hs : frame.vars.get slot with
    | none => simpa only [Code.run,hs] using Executes.noneBranch slot yes no frame _ _ _ hs (ihy frame)
    | some value => simpa only [Code.run,hs] using Executes.someBranch slot yes no frame _ _ _ value hs (ihn frame)
  | testEq left right yes no ihy ihn =>
    by_cases he : left.eval arg frame.vars = right.eval arg frame.vars
    · simpa only [Code.run,ite_eq_left he] using Executes.equalBranch left right yes no frame _ _ _ he (ihy frame)
    · simpa only [Code.run,ite_eq_right he] using Executes.differentBranch left right yes no frame _ _ _ he (ihn frame)

theorem executes_eq_run (arg : κ) (code : Code) (frame final : Frame κ) (words fields : Nat)
    (execution : Executes arg code frame final words fields) : code.run arg frame = ⟨final,words,fields⟩ := by
  induction execution with
  | done frame => rfl
  | step action rest frame final words fields tail ih => simp only [Code.run,ih]
  | noneBranch slot yes no frame final words fields test tail ih => simp only [Code.run,test,ih]
  | someBranch slot yes no frame final words fields value test tail ih => simp only [Code.run,test,ih]
  | equalBranch left right yes no frame final words fields test tail ih => simp only [Code.run,ite_eq_left test,ih]
  | differentBranch left right yes no frame final words fields test tail ih => simp only [Code.run,ite_eq_right test,ih]

theorem run_words_le_budget (arg : κ) (code : Code) (frame : Frame κ) :
    (code.run arg frame).words ≤ code.budget := by
  induction code generalizing frame with
  | done => exact Nat.le_refl 1
  | step action rest ih =>
    have h := ih (action.execute arg frame)
    simp only [Code.run,Code.budget]
    omega
  | testNone slot yes no ihy ihn =>
    have hy := ihy frame
    have hn := ihn frame
    cases hs : frame.vars.get slot <;> simp only [Code.run,hs,Code.budget] <;> omega
  | testEq left right yes no ihy ihn =>
    have hy := ihy frame
    have hn := ihn frame
    by_cases he : left.eval arg frame.vars = right.eval arg frame.vars
    · simp only [Code.run,ite_eq_left he,Code.budget]; omega
    · simp only [Code.run,ite_eq_right he,Code.budget]; omega

def legacy (out : Result κ) : Unit × CircularStore.State κ × Nat :=
  ((),out.frame.store,out.fields)

/-- A logical footprint observer, not a list constructed by the procedure. -/
def Action.touched (arg : κ) (frame : Frame κ) : Action → List κ
  | .readField _ address _ => [address.eval arg frame.vars]
  | .writeField _ address _ => [address.eval arg frame.vars]
  | .readHead _ | .writeHead _ => []

def Code.touched (arg : κ) : Code → Frame κ → List κ
  | .done, _ => []
  | .step action rest, frame =>
      action.touched arg frame ++ rest.touched arg (action.execute arg frame)
  | .testNone slot yes no, frame => match frame.vars.get slot with
      | none => yes.touched arg frame
      | some _ => no.touched arg frame
  | .testEq left right yes no, frame =>
      if left.eval arg frame.vars = right.eval arg frame.vars then yes.touched arg frame
      else no.touched arg frame

omit [DecidableEq κ] in
theorem action_touched_length (arg : κ) (frame : Frame κ) (action : Action) :
    (action.touched arg frame).length ≤ 1 := by
  cases action <;> simp [Action.touched]

theorem action_frame (arg : κ) (frame : Frame κ) (action : Action) (key : κ)
    (hf : key ∉ action.touched arg frame) :
    (action.execute arg frame).store.heap.next key = frame.store.heap.next key ∧
      (action.execute arg frame).store.heap.prev key = frame.store.heap.prev key := by
  cases action with
  | readField field address slot => exact ⟨rfl,rfl⟩
  | readHead slot => exact ⟨rfl,rfl⟩
  | writeHead value => exact ⟨rfl,rfl⟩
  | writeField field address value =>
    have hk : key ≠ address.eval arg frame.vars := by
      simpa only [Action.touched,List.mem_singleton] using hf
    cases field <;> simp [Action.execute,CircularStore.setField,CircularStore.write,hk]

theorem touched_length_le_fields (arg : κ) (code : Code) (frame : Frame κ) :
    (code.touched arg frame).length ≤ (code.run arg frame).fields := by
  induction code generalizing frame with
  | done => exact Nat.le_refl 0
  | step action rest ih =>
    have ha := action_touched_length arg frame action
    have ht := ih (action.execute arg frame)
    simp only [Code.touched,List.length_append,Code.run]
    omega
  | testNone slot yes no ihy ihn =>
    have hy := ihy frame
    have hn := ihn frame
    cases hs : frame.vars.get slot <;> simp only [Code.touched,Code.run,hs] <;> assumption
  | testEq left right yes no ihy ihn =>
    have hy := ihy frame
    have hn := ihn frame
    by_cases he : left.eval arg frame.vars = right.eval arg frame.vars
    · simpa only [Code.touched,Code.run,ite_eq_left he] using hy
    · simpa only [Code.touched,Code.run,ite_eq_right he] using hn

theorem run_frame (arg : κ) (code : Code) (frame : Frame κ) (key : κ)
    (hf : key ∉ code.touched arg frame) :
    (code.run arg frame).frame.store.heap.next key = frame.store.heap.next key ∧
      (code.run arg frame).frame.store.heap.prev key = frame.store.heap.prev key := by
  induction code generalizing frame with
  | done => exact ⟨rfl,rfl⟩
  | step action rest ih =>
    have hsplit : key ∉ action.touched arg frame ∧
        key ∉ rest.touched arg (action.execute arg frame) := by
      simpa only [Code.touched,List.mem_append,not_or] using hf
    have ha := action_frame arg frame action key hsplit.1
    have ht := ih (action.execute arg frame) hsplit.2
    exact ⟨ht.1.trans ha.1,ht.2.trans ha.2⟩
  | testNone slot yes no ihy ihn =>
    cases hs : frame.vars.get slot with
    | none =>
      have hi := ihy frame (by simpa only [Code.touched,hs] using hf)
      simpa only [Code.run,hs] using hi
    | some value =>
      have hi := ihn frame (by simpa only [Code.touched,hs] using hf)
      simpa only [Code.run,hs] using hi
  | testEq left right yes no ihy ihn =>
    by_cases he : left.eval arg frame.vars = right.eval arg frame.vars
    · have hi := ihy frame (by simpa only [Code.touched,ite_eq_left he] using hf)
      simpa only [Code.run,ite_eq_left he] using hi
    · have hi := ihn frame (by simpa only [Code.touched,ite_eq_right he] using hf)
      simpa only [Code.run,ite_eq_right he] using hi

/-- The bounded-handle instance uses identifiers 0 through capacity. It does
not truncate an arbitrary Nat heap or assume the graph's capacity bound. -/
abbrev Handle (capacity : Nat) := Fin (capacity+1)

end DynamicLexBFS.PaperPointerModel

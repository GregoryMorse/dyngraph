module
public import PaperCachedFrontend
public import PaperRegisteredSequence

@[expose] public section

/-! S02.correct/S02.termination / LEX:thm:correct and mixed_sequences.
Actual initialization, indexed registration and cached all-case updates
compose through arbitrary finite actions on the original vertex labels.
Input laws describe adjacency data only, never a desired next invariant. -/
namespace DynamicLexBFS.PaperGrowingSequence
open Completion PaperGraphSupport PaperEndpointRegistration PaperCachedFrontend
variable {α : Type} [DecidableEq α]

structure Outcome (α : Type) where
  state : PaperStoredRegistration.State α
  charge : Nat

def arcStep (ins : Bool) (E : α → α → Bool) (r x y : α) (V order : List α)
    (state : PaperStoredRegistration.State α) (hm : PaperStoredRegistration.Model E r V order state)
    (hr : r ∈ V) (hn : V.Nodup) (hs : Support E V) (succ pred : α → List α) : Outcome α :=
  let prepared := prepare ins state x y
  let hp := (prepare_correct ins E r x y V order state hm hr hn hs).1
  let changed := dispatch ins E r x y (preparedVertices ins V x y) order prepared.1 hp succ pred
  let guard := PaperFrontend.probe ins (E x y) prepared.1.base.base.base.core.globalOrder.position x y
  ⟨stateAfter prepared.1 changed,prepared.2+guard.words+32+(match changed with | none => 0 | some out => out.charge)⟩

theorem arc_step_correct (ins : Bool) (E : α → α → Bool) (r x y : α) (V order : List α)
    (state : PaperStoredRegistration.State α) (hm : PaperStoredRegistration.Model E r V order state)
    (hr : r ∈ V) (hn : V.Nodup) (hs : Support E V) (succ pred : α → List α)
    (hsucc : ∀ v w, w ∈ succ v ↔ Dynamic.update ins E x y v w = true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ Dynamic.update ins E x y p v = true) :
    ∃ selected, PaperStoredRegistration.Model (Dynamic.update ins E x y) r (preparedVertices ins V x y) selected
      (arcStep ins E r x y V order state hm hr hn hs succ pred).state ∧
      r ∈ preparedVertices ins V x y ∧ (preparedVertices ins V x y).Nodup ∧ Support (Dynamic.update ins E x y) (preparedVertices ins V x y) := by
  have hp := prepare_correct ins E r x y V order state hm hr hn hs
  obtain ⟨selected,hnew⟩ := dispatch_preserves ins E r x y (preparedVertices ins V x y) order
    (prepare ins state x y).1 hp.1 succ pred hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hsucc hsn hpred
  exact ⟨selected,hnew,hp.2.1,hp.2.2.1,support_after ins E x y V _ hs hp.2.2.2.2.2.1 hp.2.2.2.2.1⟩

inductive Action (α : Type) where
  | register (v : α)
  | arc (edit : PaperRegisteredSequence.Edit α)

def nextGraph (E : α → α → Bool) : Action α → α → α → Bool
  | .register _ => E
  | .arc edit => PaperRegisteredSequence.after E edit

def nextUniverse (V : List α) : Action α → List α
  | .register v => includeVertex V v
  | .arc edit => preparedVertices edit.ins V edit.x edit.y

structure AdjacencyInput (E : α → α → Bool) (edit : PaperRegisteredSequence.Edit α) : Prop where
  successors : ∀ v w, w ∈ edit.succ v ↔ PaperRegisteredSequence.after E edit v w = true
  successorUnique : ∀ v, (edit.succ v).Nodup
  predecessors : ∀ v p, p ∈ edit.pred v ↔ PaperRegisteredSequence.after E edit p v = true

def Input (E : α → α → Bool) : Action α → Prop
  | .register _ => True
  | .arc edit => AdjacencyInput E edit

def ValidStream : (α → α → Bool) → List (Action α) → Prop
  | _, [] => True
  | E, action :: rest => Input E action ∧ ValidStream (nextGraph E action) rest

def finalGraph : (α → α → Bool) → List (Action α) → α → α → Bool
  | E, [] => E
  | E, action :: rest => finalGraph (nextGraph E action) rest

def finalUniverse : List α → List (Action α) → List α
  | V, [] => V
  | V, action :: rest => finalUniverse (nextUniverse V action) rest

def step (action : Action α) (E : α → α → Bool) (r : α) (V order : List α)
    (state : PaperStoredRegistration.State α) (hm : PaperStoredRegistration.Model E r V order state)
    (hr : r ∈ V) (hn : V.Nodup) (hs : Support E V) : Outcome α :=
  match action with
  | .register v => let added := ensure state v; ⟨added.1,added.2⟩
  | .arc edit => arcStep edit.ins E r edit.x edit.y V order state hm hr hn hs edit.succ edit.pred

theorem step_independent_order (action : Action α) (E : α → α → Bool) (r : α)
    (V left right : List α) (state : PaperStoredRegistration.State α)
    (hl : PaperStoredRegistration.Model E r V left state) (hm : PaperStoredRegistration.Model E r V right state)
    (hr : r ∈ V) (hn : V.Nodup) (hs : Support E V) :
    step action E r V left state hl hr hn hs = step action E r V right state hm hr hn hs := rfl

theorem step_independent_universe (action : Action α) (E : α → α → Bool) (r : α)
    (left right order : List α) (state : PaperStoredRegistration.State α)
    (hl : PaperStoredRegistration.Model E r left order state) (hm : PaperStoredRegistration.Model E r right order state)
    (hrl : r ∈ left) (hrr : r ∈ right) (hnl : left.Nodup) (hnr : right.Nodup)
    (hsl : Support E left) (hsr : Support E right) :
    step action E r left order state hl hrl hnl hsl = step action E r right order state hm hrr hnr hsr := rfl

theorem step_correct (action : Action α) (E : α → α → Bool) (r : α) (V order : List α)
    (state : PaperStoredRegistration.State α) (hm : PaperStoredRegistration.Model E r V order state)
    (hr : r ∈ V) (hn : V.Nodup) (hs : Support E V) (hi : Input E action) :
    ∃ selected, PaperStoredRegistration.Model (nextGraph E action) r (nextUniverse V action) selected
      (step action E r V order state hm hr hn hs).state ∧
      r ∈ nextUniverse V action ∧ (nextUniverse V action).Nodup ∧ Support (nextGraph E action) (nextUniverse V action) := by
  cases action with
  | register v =>
    have hg := ensure_correct E r V order state v hm hr hn hs
    exact ⟨order,hg.1,include_subset V v hr,include_unique V v hn,support_mono E V _ hs (include_subset V v)⟩
  | arc edit =>
    exact arc_step_correct edit.ins E r edit.x edit.y V order state hm hr hn hs edit.succ edit.pred
      hi.successors hi.successorUnique hi.predecessors

inductive Runs (r : α) : (α → α → Bool) → List α → PaperStoredRegistration.State α →
    List (Action α) → PaperStoredRegistration.State α → Prop where
  | nil (E V state) : Runs r E V state [] state
  | cons (E V state order) (hm : PaperStoredRegistration.Model E r V order state)
      (hr : r ∈ V) (hn : V.Nodup) (hs : Support E V) (action : Action α)
      (rest : List (Action α)) (final : PaperStoredRegistration.State α)
      (tail : Runs r (nextGraph E action) (nextUniverse V action)
        (step action E r V order state hm hr hn hs).state rest final) :
      Runs r E V state (action :: rest) final

theorem run_exists (r : α) (E : α → α → Bool) (V order : List α) (state : PaperStoredRegistration.State α)
    (hm : PaperStoredRegistration.Model E r V order state) (hr : r ∈ V) (hn : V.Nodup) (hs : Support E V)
    (actions : List (Action α)) (hv : ValidStream E actions) :
    ∃ final, Runs r E V state actions final ∧ ∃ selected,
      PaperStoredRegistration.Model (finalGraph E actions) r (finalUniverse V actions) selected final ∧
      Support (finalGraph E actions) (finalUniverse V actions) ∧
      r ∈ finalUniverse V actions ∧ (finalUniverse V actions).Nodup := by
  induction actions generalizing E V state order with
  | nil => exact ⟨state,.nil E V state,order,hm,hs,hr,hn⟩
  | cons action rest ih =>
    obtain ⟨nextOrder,hmodel,hroot,hunique,hsupport⟩ := step_correct action E r V order state hm hr hn hs hv.1
    obtain ⟨final,htail,selected,hfinal,hsfinal,hrfinal,hnfinal⟩ := ih (nextGraph E action) (nextUniverse V action)
      nextOrder (step action E r V order state hm hr hn hs).state hmodel hroot hunique hsupport hv.2
    exact ⟨final,.cons E V state order hm hr hn hs action rest final htail,selected,hfinal,hsfinal,hrfinal,hnfinal⟩

theorem run_unique (r : α) (E : α → α → Bool) (V : List α) (state : PaperStoredRegistration.State α)
    (actions : List (Action α)) (left right : PaperStoredRegistration.State α)
    (hl : Runs r E V state actions left) (hr : Runs r E V state actions right) : left = right := by
  induction hl generalizing right with
  | nil E V state => cases hr; rfl
  | cons E V state order hm hroot hunique hsupport action rest final tail ih =>
    cases hr with
    | cons _ _ _ otherOrder otherModel otherRoot otherUnique otherSupport _ _ _ otherTail => exact ih _ otherTail

theorem run_sound (r : α) (E : α → α → Bool) (V order : List α) (state : PaperStoredRegistration.State α)
    (hm : PaperStoredRegistration.Model E r V order state) (hr : r ∈ V) (hn : V.Nodup) (hs : Support E V)
    (actions : List (Action α)) (hv : ValidStream E actions) (final : PaperStoredRegistration.State α)
    (execution : Runs r E V state actions final) :
    ∃ selected, PaperStoredRegistration.Model (finalGraph E actions) r (finalUniverse V actions) selected final ∧
      Support (finalGraph E actions) (finalUniverse V actions) := by
  obtain ⟨good,hgood,selected,hmodel,hsupport,_,_⟩ := run_exists r E V order state hm hr hn hs actions hv
  have he := run_unique r E V state actions good final hgood execution
  rw [← he]
  exact ⟨selected,hmodel,hsupport⟩

theorem initialized_run (E : α → α → Bool) (initialSucc initialPred : α → List α) (r : α) (V : List α)
    (actions : List (Action α)) (hs : Support E V) (hr : r ∈ V) (hn : V.Nodup)
    (hsucc : ∀ v w, w ∈ initialSucc v ↔ E v w = true) (hsn : ∀ v, (initialSucc v).Nodup)
    (hpred : ∀ v p, p ∈ initialPred v ↔ E p v = true) (hv : ValidStream E actions) :
    ∃ final, Runs r E V (PaperCachedInitialize.create initialSucc initialPred r V).state actions final ∧
      (∀ other, Runs r E V (PaperCachedInitialize.create initialSucc initialPred r V).state actions other → other = final) ∧
      ∃ selected, PaperStoredRegistration.Model (finalGraph E actions) r (finalUniverse V actions) selected final ∧
        Support (finalGraph E actions) (finalUniverse V actions) := by
  have hi := PaperCachedInitialize.create_correct E initialSucc initialPred r V hsucc hsn hpred (support_closed E V hs) hr hn
  obtain ⟨final,hexec,selected,hmodel,hsupport,_,_⟩ := run_exists r E V _ _ hi.1 hr hn hs actions hv
  exact ⟨final,hexec,(fun other ho => run_unique r E V _ actions other final ho hexec),selected,hmodel,hsupport⟩

theorem initialized_correct (E : α → α → Bool) (initialSucc initialPred : α → List α) (r : α) (V : List α)
    (actions : List (Action α)) (hs : Support E V) (hr : r ∈ V) (hn : V.Nodup)
    (hsucc : ∀ v w, w ∈ initialSucc v ↔ E v w = true) (hsn : ∀ v, (initialSucc v).Nodup)
    (hpred : ∀ v p, p ∈ initialPred v ↔ E p v = true) (hv : ValidStream E actions)
    (final : PaperStoredRegistration.State α)
    (execution : Runs r E V (PaperCachedInitialize.create initialSucc initialPred r V).state actions final) :
    ∃ selected, PaperStoredRegistration.Model (finalGraph E actions) r (finalUniverse V actions) selected final ∧
      Support (finalGraph E actions) (finalUniverse V actions) := by
  have hi := PaperCachedInitialize.create_correct E initialSucc initialPred r V hsucc hsn hpred (support_closed E V hs) hr hn
  exact run_sound r E V _ _ hi.1 hr hn hs actions hv final execution

end DynamicLexBFS.PaperGrowingSequence

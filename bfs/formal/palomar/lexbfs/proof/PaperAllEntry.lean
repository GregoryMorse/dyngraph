module
public import PaperEntryProgram
public import PaperInitialization
public import PaperGraphRead

@[expose] public section

/-! Same-result all-entry growing clients and their finite executions.
Only graph input laws and the OLD representation are supplied. Next models,
executions and summed client bounds are derived, including initialization. -/
namespace DynamicLexBFS.PaperAllEntry
open PaperVerifierMeter Completion PaperGraphSupport PaperEndpointRegistration PaperGrowingSequence
variable {α : Type} [DecidableEq α]

def arcStep (ins : Bool) (E : α → α → Bool) (r x y : α) (V order : List α)
    (state : PaperStoredRegistration.State α) (hm : PaperStoredRegistration.Model E r V order state)
    (hr : r ∈ V) (hn : V.Nodup) (hs : Support E V) (succ pred : α → List α) : Result (PaperStoredRegistration.State α) :=
  let prepared := PaperRegistrationProgram.prepare ins state x y
  let hp : PaperStoredRegistration.Model E r (preparedVertices ins V x y) order prepared.value := by
    rw [(PaperRegistrationProgram.prepare_refines ins state x y).1]
    exact (PaperEndpointRegistration.prepare_correct ins E r x y V order state hm hr hn hs).1
  let out := PaperEntryProgram.dispatch ins E r x y (preparedVertices ins V x y) order prepared.value hp succ pred
  ⟨out.value,prepared.words+out.words+64,prepared.requests+out.requests⟩

def arcBudget (ins : Bool) (E : α → α → Bool) (x y : α) (V order : List α)
    (state : PaperStoredRegistration.State α) (succ pred : α → List α) : Nat :=
  1+PaperEntryProgram.budget ins E x y (preparedVertices ins V x y) order
    (PaperEndpointRegistration.prepare ins state x y).1.base.base.base.core.globalOrder.position succ pred

theorem arc_refines (ins : Bool) (E : α → α → Bool) (r x y : α) (V order : List α)
    (state : PaperStoredRegistration.State α) (hm : PaperStoredRegistration.Model E r V order state)
    (hr : r ∈ V) (hn : V.Nodup) (hs : Support E V) (succ pred : α → List α) :
    (arcStep ins E r x y V order state hm hr hn hs succ pred).value=
      (PaperGrowingSequence.arcStep ins E r x y V order state hm hr hn hs succ pred).state := by
  simp only [arcStep,(PaperRegistrationProgram.prepare_refines ins state x y).1,
    PaperEntryProgram.dispatch_refines,PaperGrowingSequence.arcStep]

theorem arc_correct_client (ins : Bool) (E : α → α → Bool) (r x y : α) (V order : List α)
    (state : PaperStoredRegistration.State α) (hm : PaperStoredRegistration.Model E r V order state)
    (hr : r ∈ V) (hn : V.Nodup) (hs : Support E V) (succ pred : α → List α)
    (hsucc : ∀ v w, w ∈ succ v ↔ Dynamic.update ins E x y v w=true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ Dynamic.update ins E x y p v=true) :
    (∃ selected, PaperStoredRegistration.Model (Dynamic.update ins E x y) r (preparedVertices ins V x y) selected
      (arcStep ins E r x y V order state hm hr hn hs succ pred).value ∧
      r ∈ preparedVertices ins V x y ∧ (preparedVertices ins V x y).Nodup ∧
      Support (Dynamic.update ins E x y) (preparedVertices ins V x y)) ∧
    units (arcStep ins E r x y V order state hm hr hn hs succ pred) ≤
      288230376151711744*arcBudget ins E x y V order state succ pred := by
  have he := arc_refines ins E r x y V order state hm hr hn hs succ pred
  have hc := PaperGrowingSequence.arc_step_correct ins E r x y V order state hm hr hn hs succ pred hsucc hsn hpred
  refine ⟨by rw [he]; exact hc,?_⟩
  have hp := PaperEndpointRegistration.prepare_correct ins E r x y V order state hm hr hn hs
  have hrp := PaperRegistrationProgram.prepare_refines ins state x y
  have hb := PaperEntryProgram.correct_client_bound ins E r x y (preparedVertices ins V x y) order
    (PaperEndpointRegistration.prepare ins state x y).1 hp.1 succ pred hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hsucc hsn hpred
  simp only [arcStep,hrp.1,units,arcBudget]
  simp only [units] at hrp hb
  omega

def step (action : Action α) (E : α → α → Bool) (r : α) (V order : List α)
    (state : PaperStoredRegistration.State α) (hm : PaperStoredRegistration.Model E r V order state)
    (hr : r ∈ V) (hn : V.Nodup) (hs : Support E V) : Result (PaperStoredRegistration.State α) :=
  match action with
  | .register v => PaperRegistrationProgram.ensure state v
  | .arc edit => arcStep edit.ins E r edit.x edit.y V order state hm hr hn hs edit.succ edit.pred

def stepBudget (action : Action α) (E : α → α → Bool) (V order : List α) (state : PaperStoredRegistration.State α) : Nat :=
  match action with
  | .register _ => 1
  | .arc edit => arcBudget edit.ins E edit.x edit.y V order state edit.succ edit.pred

theorem step_refines (action : Action α) (E : α → α → Bool) (r : α) (V order : List α)
    (state : PaperStoredRegistration.State α) (hm : PaperStoredRegistration.Model E r V order state)
    (hr : r ∈ V) (hn : V.Nodup) (hs : Support E V) :
    (step action E r V order state hm hr hn hs).value=(PaperGrowingSequence.step action E r V order state hm hr hn hs).state := by
  cases action with
  | register v => exact (PaperRegistrationProgram.ensure_refines state v).1
  | arc edit => exact arc_refines edit.ins E r edit.x edit.y V order state hm hr hn hs edit.succ edit.pred

theorem step_independent_order (action : Action α) (E : α → α → Bool) (r : α) (V left right : List α)
    (state : PaperStoredRegistration.State α)
    (hl : PaperStoredRegistration.Model E r V left state) (hright : PaperStoredRegistration.Model E r V right state)
    (hr : r ∈ V) (hn : V.Nodup) (hs : Support E V) :
    step action E r V left state hl hr hn hs=step action E r V right state hright hr hn hs := by
  cases action with
  | register v => rfl
  | arc change =>
    unfold step arcStep PaperEntryProgram.dispatch PaperEntryProgram.active
    with_reducible rfl

theorem step_correct_client (action : Action α) (E : α → α → Bool) (r : α) (V order : List α)
    (state : PaperStoredRegistration.State α) (hm : PaperStoredRegistration.Model E r V order state)
    (hr : r ∈ V) (hn : V.Nodup) (hs : Support E V) (hi : Input E action) :
    (∃ selected, PaperStoredRegistration.Model (nextGraph E action) r (nextUniverse V action) selected
      (step action E r V order state hm hr hn hs).value ∧
      r ∈ nextUniverse V action ∧ (nextUniverse V action).Nodup ∧ Support (nextGraph E action) (nextUniverse V action)) ∧
    units (step action E r V order state hm hr hn hs) ≤ 576460752303423488*stepBudget action E V order state := by
  have he := step_refines action E r V order state hm hr hn hs
  have hc := PaperGrowingSequence.step_correct action E r V order state hm hr hn hs hi
  refine ⟨by rw [he]; exact hc,?_⟩
  cases action with
  | register v => exact Nat.le_trans (PaperRegistrationProgram.ensure_refines state v).2 (by change (16384 : Nat) ≤ 576460752303423488; decide)
  | arc edit =>
    have h := (arc_correct_client edit.ins E r edit.x edit.y V order state hm hr hn hs edit.succ edit.pred
      hi.successors hi.successorUnique hi.predecessors).2
    change units (arcStep edit.ins E r edit.x edit.y V order state hm hr hn hs edit.succ edit.pred) ≤ _
    change _ ≤ 576460752303423488*arcBudget edit.ins E edit.x edit.y V order state edit.succ edit.pred
    omega

inductive Run (r : α) : (α → α → Bool) → List α → List α → PaperStoredRegistration.State α →
    List (Action α) → PaperStoredRegistration.State α → Nat → Nat → Prop where
  | nil {E V order state} (hm : PaperStoredRegistration.Model E r V order state) : Run r E V order state [] state 0 0
  | cons {E V order state action rest final cost work nextOrder}
      (hm : PaperStoredRegistration.Model E r V order state) (hr : r ∈ V) (hn : V.Nodup) (hs : Support E V)
      (hi : Input E action)
      (hnext : PaperStoredRegistration.Model (nextGraph E action) r (nextUniverse V action) nextOrder
        (step action E r V order state hm hr hn hs).value)
      (tail : Run r (nextGraph E action) (nextUniverse V action) nextOrder
        (step action E r V order state hm hr hn hs).value rest final cost work) :
      Run r E V order state (action::rest) final (units (step action E r V order state hm hr hn hs)+cost)
        (stepBudget action E V order state+work)

theorem run_exists (r : α) (actions : List (Action α)) (E : α → α → Bool) (V order : List α)
    (state : PaperStoredRegistration.State α) (hm : PaperStoredRegistration.Model E r V order state)
    (hr : r ∈ V) (hn : V.Nodup) (hs : Support E V) (hv : ValidStream E actions) :
    ∃ final cost work, Run r E V order state actions final cost work := by
  induction actions generalizing E V order state with
  | nil => exact ⟨state,0,0,.nil hm⟩
  | cons action rest ih =>
    obtain ⟨selected,hmnext,hrnext,hnnext,hsnext⟩ := (step_correct_client action E r V order state hm hr hn hs hv.1).1
    obtain ⟨final,cost,work,ht⟩ := ih (nextGraph E action) (nextUniverse V action) selected _ hmnext hrnext hnnext hsnext hv.2
    exact ⟨final,_,_,.cons hm hr hn hs hv.1 hmnext ht⟩

theorem run_sound_cost (r : α) (E : α → α → Bool) (V order : List α) (state : PaperStoredRegistration.State α)
    (actions : List (Action α)) (final : PaperStoredRegistration.State α) (cost work : Nat)
    (h : Run r E V order state actions final cost work) :
    (∃ selected, PaperStoredRegistration.Model (finalGraph E actions) r (finalUniverse V actions) selected final) ∧
    cost ≤ 576460752303423488*work := by
  induction h with
  | nil hm => exact ⟨⟨_,hm⟩,Nat.le_refl 0⟩
  | @cons E V order state action rest final cost work nextOrder hm hr hn hs hi hnext tail ih =>
    have hc := (step_correct_client action E r V order state hm hr hn hs hi).2
    exact ⟨ih.1,by omega⟩

theorem initialized_run (r : α) (V : List α) (E : α → α → Bool) (succ pred : α → List α) (actions : List (Action α))
    (hsucc : ∀ v w, w ∈ succ v ↔ E v w=true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ E p v=true) (hs : Support E V) (hr : r ∈ V) (hn : V.Nodup)
    (hv : ValidStream E actions) :
    let init := PaperInitialization.create succ pred r V
    ∃ final cost work, Run r E V init.value.1 init.value.2 actions final cost work ∧
      (∃ selected, PaperStoredRegistration.Model (finalGraph E actions) r (finalUniverse V actions) selected final) ∧
      units init+cost ≤ 1152921504606846976*(PaperLexCore.initialWork succ pred V+work) := by
  have hi := PaperInitialization.correct_client_bound E succ pred r V hsucc hsn hpred (support_closed E V hs) hr hn
  obtain ⟨final,cost,work,hex⟩ := run_exists r actions E V _ _ hi.1 hr hn hs hv
  have hc := run_sound_cost r E V _ _ actions final cost work hex
  exact ⟨final,cost,work,hex,hc.1,by omega⟩

def graphArc (ins : Bool) (E : α → α → Bool) (r x y : α) (V order : List α)
    (graph : PaperGraphIndex.State α) (state : PaperStoredRegistration.State α)
    (hm : PaperStoredRegistration.Model E r V order state) (hr : r ∈ V) (hn : V.Nodup) (hs : Support E V)
    (succ pred : α → List α) : Result (PaperGraphIndex.State α × PaperStoredRegistration.State α) :=
  let changed := PaperGraphIndex.edit ins graph x y
  let client := arcStep ins E r x y V order state hm hr hn hs succ pred
  ⟨(changed.value,client.value),changed.words+client.words+64,changed.requests+client.requests⟩

theorem graph_arc_correct_client (ins : Bool) (E : α → α → Bool) (r x y : α) (V order : List α)
    (graph : PaperGraphIndex.State α) (state : PaperStoredRegistration.State α)
    (hg : PaperGraphIndex.Model E graph) (hm : PaperStoredRegistration.Model E r V order state)
    (hr : r ∈ V) (hn : V.Nodup) (hs : Support E V) (succ pred : α → List α)
    (hsucc : ∀ v w, w ∈ succ v ↔ Dynamic.update ins E x y v w=true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ Dynamic.update ins E x y p v=true) :
    let out := graphArc ins E r x y V order graph state hm hr hn hs succ pred
    PaperGraphIndex.Model (Dynamic.update ins E x y) out.value.1 ∧
    (∃ selected, PaperStoredRegistration.Model (Dynamic.update ins E x y) r (preparedVertices ins V x y) selected out.value.2) ∧
    units out ≤ 576460752303423488*arcBudget ins E x y V order state succ pred := by
  have hgraph := PaperGraphIndex.edit_correct_bound ins graph E x y hg
  have hclient := arc_correct_client ins E r x y V order state hm hr hn hs succ pred hsucc hsn hpred
  have hp : 1 ≤ arcBudget ins E x y V order state succ pred := by unfold arcBudget; omega
  obtain ⟨selected,hmnext,_,_,_⟩ := hclient.1
  refine ⟨hgraph.1,⟨selected,hmnext⟩,?_⟩
  simp only [graphArc,units]; simp only [units] at hgraph hclient; omega

theorem step_budget_positive (action : Action α) (E : α → α → Bool) (V order : List α)
    (state : PaperStoredRegistration.State α) : 1 ≤ stepBudget action E V order state := by
  cases action with
  | register v => exact Nat.le_refl 1
  | arc change => change 1 ≤ 1+_; omega

theorem run_length_le_work (r : α) (E : α → α → Bool) (V order : List α) (state : PaperStoredRegistration.State α)
    (todo : List (Action α)) (final : PaperStoredRegistration.State α) (cost work : Nat)
    (h : Run r E V order state todo final cost work) : todo.length ≤ work := by
  induction h with
  | nil hm => exact Nat.le_refl 0
  | @cons E V order state action rest final cost work nextOrder hm hr hn hs hi hnext tail ih =>
    have hp := step_budget_positive action E V order state
    simp only [List.length_cons]; omega

theorem initialized_joint_run (r : α) (V : List α) (E : α → α → Bool) (succ pred : α → List α)
    (graph : PaperGraphIndex.State α) (actions : List (Action α)) (hg : PaperGraphIndex.Model E graph)
    (hsucc : ∀ v w, w ∈ succ v ↔ E v w=true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ E p v=true) (hs : Support E V) (hr : r ∈ V) (hn : V.Nodup)
    (hv : ValidStream E actions) :
    let init := PaperInitialization.create succ pred r V
    let graphs := PaperGraphIndex.actions graph actions
    ∃ final cost work, Run r E V init.value.1 init.value.2 actions final cost work ∧
      PaperGraphIndex.Model (finalGraph E actions) graphs.value ∧
      (∃ selected, PaperStoredRegistration.Model (finalGraph E actions) r (finalUniverse V actions) selected final) ∧
      units init+cost+units graphs ≤ 2305843009213693952*(PaperLexCore.initialWork succ pred V+work+1) := by
  obtain ⟨final,cost,work,hex,hm,hcost⟩ := initialized_run r V E succ pred actions hsucc hsn hpred hs hr hn hv
  have hgraph := PaperGraphIndex.actions_correct_bound graph E actions hg
  have hlen := run_length_le_work r E V _ _ actions final cost work hex
  exact ⟨final,cost,work,hex,hgraph.1,hm,by omega⟩

end DynamicLexBFS.PaperAllEntry

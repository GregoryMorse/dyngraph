module
public import PaperGrowingStored

@[expose] public section

/-! D3 / S02.termination, S03.cost: actual initialized finite API histories.
Every finite action list has an execution; next models, graph support and
budgets are derived. Expected dictionary time and model space stay open. -/
namespace DynamicLexBFS.PaperStoredHistory
open PaperVerifierMeter PaperGrowingStored PaperGraphSupport Completion
variable {α : Type} [DecidableEq α]

def finalGraph : (α → α → Bool) → List (Action α) → α → α → Bool
  | E,[] => E
  | E,a::rest => finalGraph (nextGraph E a) rest

def finalUniverse : List α → List (Action α) → List α
  | V,[] => V
  | V,a::rest => finalUniverse (nextUniverse V a) rest

inductive Run (r : α) : (α → α → Bool) → List α → State α → List (Action α) → State α → Nat → Nat → Prop where
  | nil {E V order state} (hm : Model E r V order state) : Run r E V state [] state 0 0
  | cons {E V order state action rest final cost work nextOrder}
      (hm : Model E r V order state) (hr : r∈V) (hn : V.Nodup) (hs : Support E V)
      (hnext : Model (nextGraph E action) r (nextUniverse V action) nextOrder (step action E r V order state hm hr hn hs).value)
      (tail : Run r (nextGraph E action) (nextUniverse V action)
        (step action E r V order state hm hr hn hs).value rest final cost work) :
      Run r E V state (action::rest) final
        (units (step action E r V order state hm hr hn hs)+cost) (stepBudget action E V order state+work)

theorem run_exists (r : α) (E : α → α → Bool) (V order : List α) (state : State α)
    (hm : Model E r V order state) (hr : r∈V) (hn : V.Nodup) (hs : Support E V) (actions : List (Action α)) :
    ∃ final cost work,Run r E V state actions final cost work := by
  induction actions generalizing E V order state with
  | nil => exact ⟨state,0,0,.nil hm⟩
  | cons action rest ih =>
    obtain ⟨nextOrder,hnext,hrnext,hnnext,hsnext⟩ := (step_correct_bound action E r V order state hm hr hn hs).1
    obtain ⟨final,cost,work,tail⟩ := ih (nextGraph E action) (nextUniverse V action) nextOrder
      (step action E r V order state hm hr hn hs).value hnext hrnext hnnext hsnext
    exact ⟨final,_,_,.cons hm hr hn hs hnext tail⟩

theorem run_sound_cost (r : α) (E : α → α → Bool) (V : List α) (state : State α)
    (actions : List (Action α)) (final : State α) (cost work : Nat) (h : Run r E V state actions final cost work) :
    (∃ selected,Model (finalGraph E actions) r (finalUniverse V actions) selected final) ∧
    cost≤4611686018427387904*work := by
  induction h with
  | nil hm => exact ⟨⟨_,hm⟩,Nat.le_refl 0⟩
  | @cons E V order state action rest final cost work nextOrder hm hr hn hs hnext tail ih =>
    have hc := (step_correct_bound action E r V order state hm hr hn hs).2
    exact ⟨ih.1,by have ht:=ih.2;omega⟩

theorem run_unique (r : α) (E : α → α → Bool) (V : List α) (state : State α)
    (actions : List (Action α)) (left right : State α) (lc lw rc rw : Nat)
    (hl : Run r E V state actions left lc lw) (hr : Run r E V state actions right rc rw) : left=right := by
  induction hl generalizing right rc rw with
  | nil hm => cases hr;rfl
  | @cons E V order state action rest final cost work nextOrder hm hroot hn hs hnext tail ih =>
    cases hr with
    | @cons _ _ otherOrder _ _ _ _ _ _ _ other root unique support next otherTail =>
      have he := step_independent_order action E r V order otherOrder state hm other hroot hn hs
      have hv := congrArg (fun out : Result (State α) => out.value) he
      rw [←hv] at otherTail
      exact ih _ _ _ otherTail

def «initialize» (graph : PaperGraphIndex.State α) (r : α) (V : List α) : Result (List α × State α) :=
  let built := PaperInitialization.create (PaperFirstHitPass.neighbors graph.outgoing) (PaperFirstHitPass.neighbors graph.incoming) r V
  ⟨(built.value.1,⟨graph,built.value.2⟩),built.words+64,built.requests⟩

theorem initialized_run (graph : PaperGraphIndex.State α) (E : α → α → Bool) (r : α) (V : List α)
    (hg : PaperGraphIndex.Model E graph) (hs : Support E V) (hr : r∈V) (hn : V.Nodup) (actions : List (Action α)) :
    let init := «initialize» graph r V
    ∃ final cost work,Run r E V init.value.2 actions final cost work ∧
      (∃ selected,Model (finalGraph E actions) r (finalUniverse V actions) selected final) ∧
      units init+cost≤18446744073709551616*
        (PaperLexCore.initialWork (PaperFirstHitPass.neighbors graph.outgoing) (PaperFirstHitPass.neighbors graph.incoming) V+work+1) := by
  have inputs := PaperGraphRead.row_inputs graph E hg
  have hi := PaperInitialization.correct_client_bound E (PaperFirstHitPass.neighbors graph.outgoing)
    (PaperFirstHitPass.neighbors graph.incoming) r V inputs.1 inputs.2.1 inputs.2.2 (support_closed E V hs) hr hn
  have hm : Model E r V («initialize» graph r V).value.1 («initialize» graph r V).value.2 := ⟨hg,hi.1⟩
  obtain ⟨final,cost,work,hexec⟩ := run_exists r E V _ _ hm hr hn hs actions
  have hc := run_sound_cost r E V _ actions final cost work hexec
  refine ⟨final,cost,work,hexec,hc.1,?_⟩
  simp only [«initialize»,units];simp only [units] at hi
  have hb:=hc.2;omega

end DynamicLexBFS.PaperStoredHistory

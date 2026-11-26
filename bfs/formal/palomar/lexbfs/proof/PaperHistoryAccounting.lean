module
public import PaperStoredHistory

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D3: split the established SAME execution's scalar and dictionary
counts. This is a trace relation for the existing calls, not a replacement
algorithm or a supplied next invariant. Every trace is constructed from an
accepted run, and conversely erases to that same operational run. -/
namespace DynamicLexBFS.PaperHistoryAccounting
open PaperVerifierMeter PaperGrowingStored PaperGraphSupport

inductive Trace (r : Nat) : (Nat → Nat → Bool) → List Nat → State Nat → List (Action Nat) →
    State Nat → Nat → Nat → Nat → Prop where
  | nil {E V order state} (hm : Model E r V order state) : Trace r E V state [] state 0 0 0
  | cons {E V order state action rest final words requests work nextOrder}
      (hm : Model E r V order state) (hr : r∈V) (hn : V.Nodup) (hs : Support E V)
      (hnext : Model (nextGraph E action) r (nextUniverse V action) nextOrder (step action E r V order state hm hr hn hs).value)
      (tail : Trace r (nextGraph E action) (nextUniverse V action)
        (step action E r V order state hm hr hn hs).value rest final words requests work) :
      Trace r E V state (action::rest) final
        ((step action E r V order state hm hr hn hs).words+words)
        ((step action E r V order state hm hr hn hs).requests+requests)
        (stepBudget action E V order state+work)

theorem from_run (r : Nat) (E : Nat → Nat → Bool) (V : List Nat) (state : State Nat)
    (actions : List (Action Nat)) (final : State Nat) (cost work : Nat)
    (execution : PaperStoredHistory.Run r E V state actions final cost work) :
    ∃ words requests,Trace r E V state actions final words requests work ∧ words+requests=cost := by
  induction execution with
  | nil hm => exact ⟨0,0,.nil hm,rfl⟩
  | @cons E V order state action rest final cost work nextOrder hm hr hn hs hnext tail ih =>
    obtain ⟨words,requests,traced,equal⟩ := ih
    refine ⟨_,_,.cons hm hr hn hs hnext traced,?_⟩
    simp only [units];omega

theorem to_run (r : Nat) (E : Nat → Nat → Bool) (V : List Nat) (state : State Nat)
    (actions : List (Action Nat)) (final : State Nat) (words requests work : Nat)
    (execution : Trace r E V state actions final words requests work) :
    PaperStoredHistory.Run r E V state actions final (words+requests) work := by
  induction execution with
  | nil hm => exact .nil hm
  | @cons E V order state action rest final words requests work nextOrder hm hr hn hs hnext tail ih =>
    have actual := PaperStoredHistory.Run.cons hm hr hn hs hnext ih
    have equal : units (step action E r V order state hm hr hn hs)+(words+requests)=
        (step action E r V order state hm hr hn hs).words+words+
          ((step action E r V order state hm hr hn hs).requests+requests) := by simp only [units];omega
    rw [equal] at actual
    exact actual

theorem registration_work (r : Nat) (E : Nat → Nat → Bool) (V : List Nat) (state : State Nat)
    (vertices : List Nat) (final : State Nat) (words requests work : Nat)
    (execution : Trace r E V state (vertices.map Action.register) final words requests work) : work=vertices.length := by
  induction vertices generalizing E V state words requests work with
  | nil => cases execution;rfl
  | cons v rest ih =>
    cases execution with
    | cons hm hr hn hs hnext tail =>
      have paid := ih _ _ _ _ _ _ tail
      simp only [stepBudget,List.length_cons];omega

theorem registration_graph (E : Nat → Nat → Bool) (vertices : List Nat) :
    PaperStoredHistory.finalGraph E (vertices.map Action.register)=E := by
  induction vertices with
  | nil => rfl
  | cons v rest ih => exact ih

end DynamicLexBFS.PaperHistoryAccounting

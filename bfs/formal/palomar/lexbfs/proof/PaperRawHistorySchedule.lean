module
public import PaperRawHistoryModel

@[expose] public section

/-! Necessary logical presentation repair: Run is a proposition, so its
proof cannot compute a new proposition by recursive inspection. Schedule
has the same fields and indices in Type; both directions below connect it
to the EXISTING Run. Neither runtime nor mathematical cost model changes. -/
namespace DynamicLexBFS.PaperRawHistorySchedule
open PaperGrowingStored PaperRawHistoryModel

theorem erase {r : Nat} {E : Nat → Nat → Bool} {V : List Nat} {source : State Nat}
    {actions : List (Action Nat)} {final : State Nat} {cost work : Nat}
    (schedule : Schedule r E V source actions final cost work) : PaperStoredHistory.Run r E V source actions final cost work := by
  induction schedule with
  | nil model => exact .nil model
  | @cons E V order source action rest final cost work nextOrder hm hr hn hs hnext tail ih =>
    exact .cons hm hr hn hs hnext ih

theorem of_run (r : Nat) (E : Nat → Nat → Bool) (V : List Nat) (source : State Nat)
    (actions : List (Action Nat)) (final : State Nat) (cost work : Nat)
    (execution : PaperStoredHistory.Run r E V source actions final cost work) :
    ∃ schedule : Schedule r E V source actions final cost work,erase schedule=execution := by
  induction execution with
  | nil model => exact ⟨.nil model,rfl⟩
  | @cons E V order source action rest final cost work nextOrder hm hr hn hs hnext tail ih =>
    obtain ⟨schedule,_⟩ := ih
    exact ⟨.cons hm hr hn hs hnext schedule,Subsingleton.elim _ _⟩

theorem fits_cons (width bits r : Nat) (foot : Footprint) (E : Nat → Nat → Bool) (V order : List Nat)
    (source : State Nat) (action : Action Nat) (rest : List (Action Nat)) (final : State Nat) (cost work : Nat)
    (nextOrder : List Nat) (hm : Model E r V order source) (hr : r∈V) (hn : V.Nodup) (hs : PaperGraphSupport.Support E V)
    (hnext : Model (nextGraph E action) r (nextUniverse V action) nextOrder (step action E r V order source hm hr hn hs).value)
    (tail : Schedule r (nextGraph E action) (nextUniverse V action) (step action E r V order source hm hr hn hs).value rest final cost work) :
    Fits width bits foot (Schedule.cons hm hr hn hs hnext tail) ↔
      EntryRoom width bits action V order source foot ∧
        Fits width bits (advance foot (PaperRawEntryModel.budget action V order source)) tail := Iff.rfl

theorem calls_cons {width : Nat} (bits r : Nat) (bounds : Nat → Option Nat)
    (old : PaperAffineHash.Seed width → PaperRawEntryProgram.State)
    (E : Nat → Nat → Bool) (V order : List Nat) (source : State Nat) (action : Action Nat) (rest : List (Action Nat))
    (final : State Nat) (cost work : Nat) (nextOrder : List Nat) (hm : Model E r V order source)
    (hr : r∈V) (hn : V.Nodup) (hs : PaperGraphSupport.Support E V)
    (hnext : Model (nextGraph E action) r (nextUniverse V action) nextOrder (step action E r V order source hm hr hn hs).value)
    (tail : Schedule r (nextGraph E action) (nextUniverse V action) (step action E r V order source hm hr hn hs).value rest final cost work) :
    CallTree bits r bounds old (Schedule.cons hm hr hn hs hnext tail) ↔
      (∃ data,Invariant bits V source data bounds ∧ ∀ seed,Represented bits seed data (old seed) source bounds) ∧
        PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (PaperRawEntryProgram.step bits r action seed (old seed)))≤
          2305843009213693952*stepBudget action E V order source*PaperAffineHash.samples width ∧
        CallTree bits r bounds (fun seed => (PaperRawEntryProgram.step bits r action seed (old seed)).value) tail := Iff.rfl

end DynamicLexBFS.PaperRawHistorySchedule

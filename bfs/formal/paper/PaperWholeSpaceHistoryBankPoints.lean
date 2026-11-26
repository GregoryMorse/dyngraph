module
public import PaperWholeSpaceHistoryCalls
public import PaperWholeSpaceActiveBankPoints

@[expose] public section

/-! LEX:complexity:certificate_space. Attach the edited graph size to
every dictionary observation of the actual history, including each
registration prefix. The tail observes exactly the state returned by
the previous update. These proof lists are never materialized. -/
namespace DynamicLexBFS.PaperWholeSpaceHistoryCalls
open PaperGrowingStored

structure BankPoint where
  graphSize : Nat
  words : Nat

def historyBankPoints {width : Nat} (bits r : Nat) (seed : PaperAffineHash.Seed width) :
    (Nat → Nat → Bool) → List Nat → List (Action Nat) → PaperRawEntryProgram.State → List BankPoint
  | _,_,[],_ => []
  | E,V,action::rest,old =>
    let next := PaperWholeSpaceDispatch.step bits r action seed old
    let F := nextGraph E action
    let W := nextUniverse V action
    let G := PaperTimeClausesModel.graphSize F W
    (PaperWholeSpaceDispatch.stepBankPoints bits r action seed old).map (fun words => ⟨G,words⟩) ++
      historyBankPoints bits r seed F W rest next.value

theorem history_bank_points_append {width : Nat} (bits r : Nat) (seed : PaperAffineHash.Seed width)
    (E : Nat → Nat → Bool) (V : List Nat) (first last : List (Action Nat)) (old : PaperRawEntryProgram.State) :
    historyBankPoints bits r seed E V (first++last) old =
      historyBankPoints bits r seed E V first old ++
      historyBankPoints bits r seed (PaperStoredHistory.finalGraph E first)
        (PaperStoredHistory.finalUniverse V first) last (run bits r seed first old).value := by
  induction first generalizing E V old with
  | nil => rfl
  | cons action rest ih =>
    let next := PaperWholeSpaceDispatch.step bits r action seed old
    let F := nextGraph E action
    let W := nextUniverse V action
    let localPoints := (PaperWholeSpaceDispatch.stepBankPoints bits r action seed old).map
      (fun words => (⟨PaperTimeClausesModel.graphSize F W,words⟩ : BankPoint))
    change localPoints ++ historyBankPoints bits r seed F W (rest++last) next.value =
      (localPoints ++ historyBankPoints bits r seed F W rest next.value) ++
      historyBankPoints bits r seed (PaperStoredHistory.finalGraph F rest)
        (PaperStoredHistory.finalUniverse W rest) last (run bits r seed rest next.value).value
    rw [ih F W next.value,List.append_assoc]

end DynamicLexBFS.PaperWholeSpaceHistoryCalls

module
public import WordHashCommonBackendCPUSequence

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUBranchSequence

theorem compose {State View Reference : Type}
    (bank : State → View → Prop) (core : View → Reference → Prop) (cached : View → Prop)
    (first second : State → State × Bool) (insert refuse overwrite : State → State)
    (firstCharge secondCharge insertCharge refuseCharge overwriteCharge : State → Nat)
    (missing room : Reference → Bool) (inserted refused overwritten : Reference → Reference)
    (firstBound secondBound insertBound refuseBound overwriteBound : Reference → Nat)
    (first_correct : ∀ state view target, bank state view → core view target → cached view →
      ∃ following, bank (first state).1 following ∧ core following target ∧ cached following ∧
        (first state).2=missing target ∧ firstCharge state≤firstBound target)
    (second_correct : ∀ state view target, bank state view → core view target → cached view →
      ∃ following, bank (second state).1 following ∧ core following target ∧ cached following ∧
        (second state).2=room target ∧ secondCharge state≤secondBound target)
    (insert_correct : ∀ state view target, bank state view → core view target → cached view →
      ∃ following, bank (insert state) following ∧ core following (inserted target) ∧ cached following ∧ insertCharge state≤insertBound target)
    (refuse_correct : ∀ state view target, bank state view → core view target → cached view →
      ∃ following, bank (refuse state) following ∧ core following (refused target) ∧ cached following ∧ refuseCharge state≤refuseBound target)
    (overwrite_correct : ∀ state view target, bank state view → core view target → cached view →
      ∃ following, bank (overwrite state) following ∧ core following (overwritten target) ∧ cached following ∧ overwriteCharge state≤overwriteBound target)
    (state : State) (view : View) (target : Reference) (represented : bank state view)
    (original : core view target) (cache : cached view) :
    let checked:=first state
    ∃ following,
      bank (if checked.2 then let sized:=second checked.1; if sized.2 then insert sized.1 else refuse sized.1
        else overwrite checked.1) following ∧
      core following (if missing target then if room target then inserted target else refused target else overwritten target) ∧
      cached following ∧
      (if checked.2 then let sized:=second checked.1
          if sized.2 then firstCharge state+secondCharge checked.1+insertCharge sized.1
          else firstCharge state+secondCharge checked.1+refuseCharge sized.1
        else firstCharge state+overwriteCharge checked.1)≤
      (if missing target then
          if room target then firstBound target+secondBound target+insertBound target
          else firstBound target+secondBound target+refuseBound target
        else firstBound target+overwriteBound target) := by
  obtain ⟨firstView,firstBank,firstCore,firstCache,firstOutcome,firstCost⟩:=first_correct state view target represented original cache
  dsimp only
  rw [firstOutcome]
  cases missingFlag : missing target with
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    obtain ⟨following,bank,core,cached,bounded⟩:=overwrite_correct (first state).1 firstView target firstBank firstCore firstCache
    exact ⟨following,bank,core,cached,Nat.add_le_add firstCost bounded⟩
  | true =>
    simp only [ite_true]
    obtain ⟨secondView,secondBank,secondCore,secondCache,secondOutcome,secondCost⟩:=second_correct (first state).1 firstView target firstBank firstCore firstCache
    rw [secondOutcome]
    cases roomFlag : room target with
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      obtain ⟨following,bank,core,cached,bounded⟩:=refuse_correct (second (first state).1).1 secondView target secondBank secondCore secondCache
      exact ⟨following,bank,core,cached,Nat.add_le_add (Nat.add_le_add firstCost secondCost) bounded⟩
    | true =>
      simp only [ite_true]
      obtain ⟨following,bank,core,cached,bounded⟩:=insert_correct (second (first state).1).1 secondView target secondBank secondCore secondCache
      exact ⟨following,bank,core,cached,Nat.add_le_add (Nat.add_le_add firstCost secondCost) bounded⟩

end DynamicLexBFS.WordHashCommonBackendCPUBranchSequence

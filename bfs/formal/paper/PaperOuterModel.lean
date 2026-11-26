module
public import PaperStoredComposition
public import PaperPointerOps
public import PaperPositionOps

@[expose] public section

/-! S03.cost/maintenance, LEX:thm:complexity: normalization of the already
checked rank-array and position clients. Array memory words and dictionary
requests remain distinct. Counts are ghost observations, not executed code. -/
namespace DynamicLexBFS.PaperOuterModel
open PaperVerifierMeter
variable {α : Type} [DecidableEq α]

def positionWrite (state : PositionStore.Store α) (time : Nat) (xs : List α) :
    Result (PositionStore.Store α) :=
  let out := PaperPositionOps.write state time xs
  ⟨out.cells,out.words,out.sets+out.erases⟩

theorem positionWrite_refines (state : PositionStore.Store α) (time : Nat) (xs : List α) :
    (positionWrite state time xs).value=(PositionStore.writeFrom state time xs).1 ∧
    units (positionWrite state time xs) ≤ 32*(PositionStore.writeFrom state time xs).2+64 := by
  have he := congrArg Prod.fst (PaperPositionOps.write_refines state time xs)
  have hm := PaperPositionOps.write_metrics state time xs
  have hc := PositionStore.write_charge state time xs
  exact ⟨he,by simp only [positionWrite,units]; omega⟩

def positionClear (state : PositionStore.Store α) (xs : List α) : Result (PositionStore.Store α) :=
  let out := PaperPositionOps.clear state xs
  ⟨out.cells,out.words,out.sets+out.erases⟩

theorem positionClear_refines (state : PositionStore.Store α) (xs : List α) :
    (positionClear state xs).value=(PositionStore.clear state xs).1 ∧
    units (positionClear state xs) ≤ 32*(PositionStore.clear state xs).2+64 := by
  have he := congrArg Prod.fst (PaperPositionOps.clear_refines state xs)
  have hm := PaperPositionOps.clear_metrics state xs
  have hc := PositionStore.clear_charge state xs
  exact ⟨he,by simp only [positionClear,units]; omega⟩

def rankWrite (state : RankStore.Store α) (time : Nat) (xs : List α) : Result (RankStore.Store α) :=
  let out := PaperRankOps.write state time xs
  ⟨out.cells,out.words,0⟩

omit [DecidableEq α] in
theorem rankWrite_refines (state : RankStore.Store α) (time : Nat) (xs : List α) :
    (rankWrite state time xs).value=(RankStore.writeFrom state time xs).1 ∧
    units (rankWrite state time xs) ≤ 32*(RankStore.writeFrom state time xs).2+64 := by
  have he := congrArg Prod.fst (PaperRankOps.write_refines state time xs)
  have hw := PaperRankOps.write_words state time xs
  have hc := RankStore.write_charge state time xs
  exact ⟨he,by simp only [rankWrite,units]; omega⟩

def rankClear (state : RankStore.Store α) (time count : Nat) : Result (RankStore.Store α) :=
  let out := PaperRankOps.clear state time count
  ⟨out.cells,out.words,0⟩

omit [DecidableEq α] in
theorem rankClear_refines (state : RankStore.Store α) (time count : Nat) :
    (rankClear state time count).value=(RankStore.clearFrom state time count).1 ∧
    units (rankClear state time count) ≤ 32*(RankStore.clearFrom state time count).2+64 := by
  have he := congrArg Prod.fst (PaperRankOps.clear_refines state time count)
  have hw := PaperRankOps.clear_words state time count
  have hc := RankStore.clear_charge state time count
  exact ⟨he,by simp only [rankClear,units]; omega⟩

def rankReplace (state : RankStore.Store α) (T oldEnd : Nat) (xs : List α) : Result (RankStore.Store α) :=
  let erased := rankClear state (T+1) (oldEnd-T)
  let written := rankWrite erased.value (T+1) xs
  ⟨written.value,erased.words+written.words+64,erased.requests+written.requests⟩

omit [DecidableEq α] in
theorem rankReplace_refines (state : RankStore.Store α) (T oldEnd : Nat) (xs : List α) :
    (rankReplace state T oldEnd xs).value=(RankStore.replace state T oldEnd xs).1 ∧
    units (rankReplace state T oldEnd xs) ≤ 128*((RankStore.replace state T oldEnd xs).2+1) := by
  have he := rankClear_refines state (T+1) (oldEnd-T)
  have hw := rankWrite_refines (RankStore.clearFrom state (T+1) (oldEnd-T)).1 (T+1) xs
  refine ⟨by simp only [rankReplace,he.1,hw.1,RankStore.replace],?_⟩
  simp only [rankReplace,he.1,RankStore.replace,units]
  simp only [units] at he hw
  omega

/-- Nested row, parent/root-index and prefix-view clients use at most four
plain dictionary requests and 64 scalar words per logical request. Concrete
read/write realizations are supplied by the indexed and visited-view modules;
this pessimistically substitutes that allowance for every request. -/
def lift {β : Type} (out : Result β) : Result β :=
  ⟨out.value,out.words+64*out.requests,4*out.requests⟩

theorem lift_volume {β : Type} (out : Result β) :
    (lift out).value=out.value ∧ units (lift out) ≤ 68*units out := by
  refine ⟨rfl,?_⟩
  simp only [lift,units]
  omega

end DynamicLexBFS.PaperOuterModel

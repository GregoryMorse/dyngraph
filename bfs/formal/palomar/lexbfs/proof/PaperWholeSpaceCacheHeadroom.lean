module
public import PaperWholeSpaceStoredFinishModel
public import PaperStoredSearchMean
public import PaperCacheEvents

@[expose] public section

/-! D4.2 / LEX:extra:cache. Derive the capacity for cache maintenance
from the initial numeric margins and the actual correction and suffix.
These bounds concern word addresses, not the number of live records. -/
namespace DynamicLexBFS.PaperWholeSpaceStoredFinish
open PaperWholeSpaceStoredStep PaperStoredSearchWork

theorem source_slots (succ pred : Nat → List Nat) (r fuel time : Nat) (state : LeafMachine.State Nat) :
    let result := source succ pred r fuel time state
    result.state.base.nextSlot≤state.base.nextSlot+result.work := by
  induction fuel generalizing time state with
  | zero => exact Nat.le_succ _
  | succ fuel ih =>
    cases front : (IndexedFront.peek state.base.partition).1 with
    | none => simpa only [source,front] using Nat.le_succ state.base.nextSlot
    | some pair =>
      obtain ⟨cell,v⟩ := pair
      by_cases enabled : (IndexedReach.test pred r state.visited v).1=true
      · let next := advanced succ state cell v time
        let tail := source succ pred r fuel (time+1) next
        have advance := (advance_counters succ state cell v time).2
        have continuation : tail.state.base.nextSlot≤next.base.nextSlot+tail.work := ih (time+1) next
        have bounded : tail.state.base.nextSlot≤state.base.nextSlot+(weight succ pred v+tail.work) := by
          change next.base.nextSlot≤state.base.nextSlot+(succ v).length at advance
          unfold weight
          omega
        simpa only [source,front,ite_eq_left enabled] using bounded
      · simp only [source,front,ite_eq_right enabled]
        omega


theorem source_suffix (succ pred : Nat → List Nat) (r fuel time : Nat) (state : LeafMachine.State Nat) :
    let result := source succ pred r fuel time state
    result.suffix.length+1≤result.work := by
  induction fuel generalizing time state with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    cases front : (IndexedFront.peek state.base.partition).1 with
    | none => simpa only [source,front,List.length_nil,Nat.zero_add] using (Nat.le_refl 1)
    | some pair =>
      obtain ⟨cell,v⟩ := pair
      by_cases enabled : (IndexedReach.test pred r state.visited v).1=true
      · let tail := source succ pred r fuel (time+1) (advanced succ state cell v time)
        have budget : tail.suffix.length+1≤tail.work := ih _ _
        have positive : 1≤weight succ pred v := by unfold weight; omega
        have fits : (v::tail.suffix).length+1≤weight succ pred v+tail.work := by
          simp only [List.length_cons]
          omega
        simpa only [source,front,ite_eq_left enabled] using fits
      · simp only [source,front,ite_eq_right enabled,List.length_nil,weight]
        omega

end DynamicLexBFS.PaperWholeSpaceStoredFinish

namespace DynamicLexBFS.PaperWholeSpaceBoundaryProgram
open History Completion IndexedCost

theorem cache_reply_room (width bits keptSlots inputLength oldSize correctedSize outputSize correction work suffix : Nat)
    (slot : PaperMemberWordModel.Cell bits (keptSlots+inputLength+work+4))
    (size : oldSize+65536*(work+correction)<2^(width-2)) (nonempty : 1≤correction)
    (corrected : correctedSize≤oldSize+4096*correction)
    (released : outputSize≤correctedSize+1152*work) (suffixFits : suffix+1≤work) :
    PaperMemberWordModel.Cell bits (keptSlots+inputLength+work+3) ∧
      outputSize+7*(suffix+2)+16<2^(width-2) := by
  exact ⟨PaperMachineWordLoop.cell_mono bits _ _ (by omega) slot,by omega⟩

end DynamicLexBFS.PaperWholeSpaceBoundaryProgram

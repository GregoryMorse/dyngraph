module
public import WordHashPhysicalMutationCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendLookupPhysicalCharge
open WordHashLookupPacket (Word word word_value)
open WordHashPhysicalStack (State)
open WordHashInteriorLookup (fuel)

def factor : Nat := 128+WordHashWordProgram.testWork WordHashWordLookupLoop.active+20

theorem factor_bounds : 1≤factor ∧
    4+WordHashWordProgram.testWork WordHashWordLookupLoop.active+1+5+1+2+128≤factor := by
  unfold factor
  omega

theorem lookup_charge {width : Nat} (base : Nat) (state : State width) :
    (WordHashInteriorLookup.profile state.store).2≤factor*(WordHashPhysicalLoopCost.lookupProfile base state).2 := by
  have scaled (value : Nat) : value≤factor*value := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right value factor_bounds.1
  have combine (head tail first last : Nat) (headBound : head≤factor) (firstPositive : 1≤first)
      (tailBound : tail≤factor*last) : head+tail≤factor*(first+last) := by
    have firstBound : head≤factor*first := Nat.le_trans headBound (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left factor firstPositive)
    exact Nat.le_trans (Nat.add_le_add firstBound tailBound) (Nat.le_of_eq (Nat.mul_add factor first last).symm)
  generalize hn : (fuel state.store).val=n
  induction n using Nat.strongRecOn generalizing state with
  | ind n ih =>
    subst n
    by_cases hz : (fuel state.store).val=0
    · rw [WordHashInteriorLookup.profile,WordHashPhysicalLoopCost.lookupProfile]
      simp only [hz,dite_true]
      exact scaled 4
    · have hd : (fuel (WordHashPhysicalLoops.stepRaw base state).store).val<(fuel state.store).val := by
        rw [WordHashPhysicalLoops.step_fuel,word_value width _ (by have bound:=(fuel state.store).isLt;omega)]
        omega
      have tailBound:=ih _ hd (WordHashPhysicalLoops.stepRaw base state) rfl
      rw [WordHashPhysicalLoopCost.step_store] at tailBound
      rw [WordHashInteriorLookup.profile,WordHashPhysicalLoopCost.lookupProfile]
      simp only [hz,dite_false,WordHashPhysicalLoopCost.step_erasure]
      split
      · have packetBound : (WordHashInteriorStore.charged WordHashWordPacketStep.code state.store).2≤128 := by
          rw [WordHashInteriorStore.exact_work]
          exact WordHashWordPacketStep.step_work _ _
        have headBound : 4+WordHashWordProgram.testWork WordHashWordLookupLoop.active+1+5+1+2+
            (WordHashInteriorStore.charged WordHashWordPacketStep.code state.store).2≤factor := by
          have maximum:=factor_bounds.2
          omega
        have joined:=combine _ _
          (4+WordHashWordProgram.testWork WordHashWordLookupLoop.active+1+(WordHashPhysicalLoopCost.stepProfile base state).2+4)
          (WordHashPhysicalLoopCost.lookupProfile base (WordHashPhysicalLoops.stepRaw base state)).2 headBound (by omega) tailBound
        exact Nat.le_trans joined (Nat.le_of_eq (congrArg (fun value=>factor*value) (by omega)))
      · exact scaled _

theorem query_charge {width : Nat} (base : Nat) (state : State width) :
    (WordHashInteriorLookup.profile (WordHashPhysicalKernels.prepareQuery base state).store).2≤
      factor*(WordHashPhysicalLoopCost.queryProfile base state).2 := by
  have core:=lookup_charge base (WordHashPhysicalLoopCost.prepareQueryProfile base state).1
  have same:=congrArg (fun value : State width=>(WordHashInteriorLookup.profile value.store).2)
    (WordHashPhysicalLoopCost.prepare_query_erasure base state)
  rw [same] at core
  refine Nat.le_trans core (Nat.mul_le_mul_left factor ?_)
  change (WordHashPhysicalLoopCost.lookupProfile base (WordHashPhysicalLoopCost.prepareQueryProfile base state).1).2≤
    (WordHashPhysicalLoopCost.prepareQueryProfile base state).2+
      (WordHashPhysicalLoopCost.lookupProfile base (WordHashPhysicalLoopCost.prepareQueryProfile base state).1).2+2
  omega

theorem query_positive {width : Nat} (base : Nat) (state : State width) :
    1≤(WordHashPhysicalLoopCost.queryProfile base state).2 := by
  change 1≤(WordHashPhysicalLoopCost.prepareQueryProfile base state).2+
    (WordHashPhysicalLoopCost.lookupProfile base (WordHashPhysicalLoopCost.prepareQueryProfile base state).1).2+2
  omega
end DynamicLexBFS.WordHashCommonBackendLookupPhysicalCharge
